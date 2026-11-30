#!/usr/bin/env python3
"""Check the documents against docs/style.md.

Reads prose only. It skips code inside a fenced block, and it blanks every
inline code span, because an identifier is exempt from the vocabulary rules
(docs/style.md, rule 11). Run it from the repository root:

    python3 scripts/style-check.py            # report
    python3 scripts/style-check.py --count    # one line per rule

A line that carries `ste-exception(<n>)` is exempt from rule <n>, and from the
rule on the line below it (docs/style.md, rule 0b).
"""

import re
import sys
from pathlib import Path

RUST = sorted(Path("src").rglob("*.rs")) + sorted(Path("derive/src").rglob("*.rs")) + sorted(
    Path("plan/src").rglob("*.rs")
)
MARKDOWN = [Path(p) for p in ("README.md", "HAZARDS.md", "CHANGELOG.md")] + sorted(
    Path("docs").glob("*.md")
)
SKIP_MARKDOWN = {Path("docs/style.md")}  # it quotes the words it bans

RULES = {
    5: ("tense: will/shall/would/could/should", re.compile(r"\b(will|shall|would|could|should)\b", re.I)),
    4: ("passive with a named actor", re.compile(r"\b(is|are|was|were|be|been)\s+\w+(ed|en)\b\s+by\b", re.I)),
    12: ("abbreviation for a phrase", re.compile(r"\b(i\.e\.|e\.g\.|etc\.|vs\.?)\b", re.I)),
    13: ("hedge or filler", re.compile(r"\b(simply|obviously|basically|essentially|roughly|arguably)\b", re.I)),
    18: ("relative cross-reference", re.compile(r"\bsee (above|below)\b", re.I)),
    14: ("American spelling", re.compile(r"\b(behavior|behaviors|canceled|normalize[ds]?|normalizing)\b", re.I)),
    10: (
        "metaphor in prose",
        re.compile(r"\b(eats|eaten|eating|pumps|pumped|pumping|faucets?|seams?|husks?|doppelg\w+|heartbeats?)\b", re.I),
    ),
    1: ("sentence over 25 words", None),  # handled separately
}


def prose_lines(path: Path):
    """Yield (lineno, prose) for documentation prose only."""
    rust = path.suffix == ".rs"
    inside_fence = False
    for n, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if rust:
            s = raw.lstrip()
            if not (s.startswith("///") or s.startswith("//!")):
                continue
            body = s[3:]
            body = body[1:] if body.startswith(" ") else body
        else:
            body = raw
        if body.lstrip().startswith("```"):
            inside_fence = not inside_fence
            continue
        if inside_fence:
            continue
        yield n, re.sub(r"`[^`]*`", "CODE", body), body


def exceptions(path: Path):
    """Line numbers exempted, and the rule each is exempted from."""
    out = {}
    for n, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        m = re.search(r"ste-exception\((?:rule\s*)?(\d+)\)", raw)
        if m:
            rule = int(m.group(1))
            out.setdefault(n, set()).add(rule)
            out.setdefault(n + 1, set()).add(rule)
            out.setdefault(n + 2, set()).add(rule)
    return out


def sentences(text: str):
    return re.split(r"(?<=[.!?])\s+(?=[A-Z(\[*])", text)


def main() -> int:
    counts = {k: 0 for k in RULES}
    findings = []
    files = [p for p in RUST + MARKDOWN if p.exists() and p not in SKIP_MARKDOWN]

    for path in files:
        exempt = exceptions(path)
        buffer = []
        for n, prose, raw_body in prose_lines(path):
            for rule, (label, pat) in RULES.items():
                if pat is None:
                    continue
                if rule in exempt.get(n, set()):
                    continue
                m = pat.search(prose)
                if m:
                    counts[rule] += 1
                    findings.append((rule, f"{path}:{n}", label, m.group(0), prose.strip()[:88]))
            buffer.append((n, raw_body))

        # Measure sentences per paragraph. A table row, a heading and a bullet
        # label carry no full stop, so joining them would make one long
        # pseudo-sentence out of a list.
        para, start = [], None
        for n, prose in buffer + [(0, "")]:
            s = prose.strip()
            structural = (
                not s
                or s.startswith("|")
                or s.startswith("#")
                or s.startswith("* ")
                or s.startswith("- ")
                or re.match(r"^\d+\.\s", s)
                or s.startswith("[^")
                or s.startswith("<!--")
                or s.startswith("<")
            )
            if structural:
                if para:
                    text = re.sub(r"`[^`]*`", "CODE", " ".join(para))
                    for sent in sentences(text):
                        words = len(sent.split())
                        if words > 25 and 1 not in exempt.get(start, set()):
                            counts[1] += 1
                            findings.append(
                                (1, f"{path}:{start}", RULES[1][0], f"{words} words", sent.strip()[:88])
                            )
                    para, start = [], None
                continue
            if start is None:
                start = n
            para.append(s)

    if "--count" in sys.argv:
        for rule in sorted(counts):
            print(f"rule {rule:2}  {counts[rule]:5}  {RULES[rule][0]}")
    else:
        for rule, where, label, hit, line in sorted(findings, key=lambda f: (f[0], f[1])):
            print(f"rule {rule:2} {where}: [{hit}] {line}")
    total = sum(counts.values())
    print(f"\n{total} findings over {len(files)} files", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
