#!/usr/bin/env python3
"""Check the documents against docs/style.md.

Reads prose only. Run it from the repository root:

    python3 scripts/style-check.py                  # one line per finding
    python3 scripts/style-check.py --count          # one line per rule
    python3 scripts/style-check.py --rule 1         # findings of rule 1 only
    python3 scripts/style-check.py --files README.md src/iter.rs
    python3 scripts/style-check.py --self-test      # run the built-in cases

What it reads, and how (docs/style.md, section 6, says the same):

* Rust: the `///` and `//!` lines of src/, derive/src/ and plan/src/; the
  `///`, `//!` and whole-line `//` comments of examples/, tests/ and benches/.
  A `//` line that looks like code, and a banner line (`// ---- name ----`),
  is not prose.
* Markdown: README.md, HAZARDS.md, CHANGELOG.md, derive/README.md,
  plan/README.md and docs/*.md, except docs/style.md, which quotes the words
  it bans.

It skips fenced code blocks, HTML comments and HTML lines, and link reference
definitions (`[name]: path`). It builds units: a paragraph, a list item with
its continuation lines, a table cell, a heading, a footnote. A unit ends at a
blank line, a fence line, a non-comment Rust line, and a change between `//!`,
`///` and `//`. It joins each unit's lines, and then blanks every inline code
span (an identifier is exempt from the vocabulary rules, rule 11) and every
link target. Every rule reads that joined, blanked text.

Rule 1: a sentence holds 25 words or fewer; a sentence that starts with an
imperative verb is an instruction and holds 20 or fewer. A code span counts as
one word. A token with no letter and no digit is not a word.

A marker `ste-exception(<n>)` exempts one sentence from rule <n>: the sentence
that starts on the marker's own line, or on the line directly after the marker.
A marker can run over several `//` lines; it ends at the first line that ends in
a full stop. A marker directly above a table covers every cell of that table.
"""

import argparse
import re
import sys
from pathlib import Path

# ---------------------------------------------------------------- the files


def default_files():
    rust = []
    for root in ("src", "derive/src", "plan/src"):
        rust += sorted(Path(root).rglob("*.rs"))
    for root in ("examples", "tests", "benches"):
        rust += sorted(Path(root).glob("*.rs"))
    markdown = [
        Path(p)
        for p in ("README.md", "HAZARDS.md", "CHANGELOG.md", "derive/README.md", "plan/README.md")
    ]
    markdown += sorted(Path("docs").glob("*.md"))
    return [p for p in rust + markdown if p.exists() and p not in SKIP_MARKDOWN]


SKIP_MARKDOWN = {Path("docs/style.md")}  # it quotes the words it bans
COMMENT_PROSE_DIRS = {"examples", "tests", "benches"}  # whole-line `//` is prose there


def comments_are_prose(path: Path) -> bool:
    path = Path(path)
    try:
        path = path.resolve().relative_to(Path.cwd().resolve())
    except ValueError:
        pass
    parts = path.parts
    return bool(parts) and parts[0] in COMMENT_PROSE_DIRS


# ---------------------------------------------------------------- the rules

SPELLING_WORDS = re.compile(
    r"\b(behaviors?|canceled|canceling|[A-Za-z]+(?:iz|yz)(?:e|es|ed|ing|er|ers|ation|ations|ational|able))\b"
)
NOT_AMERICAN = re.compile(r"(?:si|pri|sei|mai|bai)z(?:e|es|ed|ing|er|ers|able)$", re.I)  # size, prize, seize


class Spelling:
    """Rule 14: British spelling. Flags -ize, -ization, -yze and a few words."""

    def finditer(self, text):
        for m in SPELLING_WORDS.finditer(text):
            if not NOT_AMERICAN.search(m.group(0)):
                yield m


# rule: (label, pattern). Rule 1 is measured, not matched.
RULES = {
    1: ("sentence over 25 words, or instruction over 20", None),
    4: ("passive with a named actor", re.compile(r"\b(is|are|was|were|be|been)\s+\w+(ed|en)\b\s+by\b", re.I)),
    5: ("tense: will/shall/would/could/should", re.compile(r"\b(will|shall|would|could|should)\b", re.I)),
    9: ("vocabulary (section 4)", re.compile(r"\b(promis(?:e|es|ed|ing)|walls?)\b", re.I)),
    10: (
        "metaphor in prose",
        re.compile(r"\b(eats|eaten|eating|pumps|pumped|pumping|faucets?|seams?|husks?|doppelg\w+|heartbeats?)\b", re.I),
    ),
    12: ("abbreviation for a phrase", re.compile(r"\b(i\.e\.|e\.g\.|etc\.|vs\.?)(?=\W|$)", re.I)),
    13: ("hedge or filler", re.compile(r"\b(simply|obviously|basically|essentially|roughly|arguably)\b", re.I)),
    14: ("American spelling", Spelling()),
    18: ("relative cross-reference", re.compile(r"\bsee (above|below)\b", re.I)),
}

# A word that section 4's table bans is a rule 9 defect as well as a rule 10 one,
# so a marker for either rule exempts it.
TABLE_WORDS = re.compile(r"^(eats|eaten|eating|seams?|doppelg\w+)$", re.I)


def exempting_rules(rule, word):
    if rule == 10 and TABLE_WORDS.match(word):
        return {9, 10}
    return {rule}


SENTENCE_LIMIT = 25
INSTRUCTION_LIMIT = 20
IMPERATIVES = set(
    """Add Use Read Run Write Do Don't Put Take Copy Call Give Keep Make Name Point Turn
    Import Replace Remove Delete Change Set Check Test Fold Collect Sort Declare Implement
    Pass Return Wrap Start Stop Open See Look Choose Prefer Avoid Never Always Pick Install
    Enable Disable Define Build Apply Move Mark Note Drop Ask Drive""".split()
)

# ---------------------------------------------------------------- markers

MARKER = re.compile(r"ste-exception\((?:rule\s*)?(\d+)\)")
ENDS_SENTENCE = re.compile(r"[.!?][\"')\]”’]*\s*$")


def markers(lines):
    """Map rule -> set of line numbers. A sentence that starts on one of them is exempt.

    Also return the set of lines that belong to a marker comment, which are not prose.
    """
    covered, marker_lines = {}, set()
    for i, raw in enumerate(lines):
        m = MARKER.search(raw)
        if not m:
            continue
        n = i + 1
        rule = int(m.group(1))
        s = raw.lstrip()
        end = n
        if "<!--" in raw:
            j = i
            while j < len(lines) and "-->" not in lines[j]:
                j += 1
            end = min(j, len(lines) - 1) + 1
        elif s.startswith("//") and not s.startswith("///") and not s.startswith("//!"):
            j = i
            while (
                not ENDS_SENTENCE.search(lines[j])
                and j + 1 < len(lines)
                and re.match(r"\s*//(?![/!])", lines[j + 1])
                and not MARKER.search(lines[j + 1])
            ):
                j += 1
            end = j + 1
            marker_lines.update(range(n, end + 1))
        lines_covered = covered.setdefault(rule, set())
        lines_covered.update(range(n, end + 1))
        lines_covered.add(end + 1)
    return covered, marker_lines


# ---------------------------------------------------------------- lines

FENCE = re.compile(r"^\s*(`{3,}|~{3,})")
BANNER = re.compile(r"^\s*(?:[-=~*#─═━]{3,}|[─═━]+\s)")
CODE_START = re.compile(r"^(let |fn |use |pub |impl |struct |enum |match |mod |const |static |error\[|\||=|-->|\.|#\[|<)")
CODE_END = re.compile(r"[;{}]$|\);| // ")


def rust_lines(lines, comment_prose, marker_lines):
    """Yield ("line", n, body, kind) and ("break", n). kind is "///", "//!" or "//"."""
    fence = {}  # kind -> the open fence, per kind of comment
    prev = None
    for n, raw in enumerate(lines, 1):
        s = raw.lstrip()
        if n in marker_lines:
            yield ("break", n)
            prev = None
            continue
        if s.startswith("///") and not s.startswith("////"):
            kind = "///"
        elif s.startswith("//!"):
            kind = "//!"
        elif comment_prose and s.startswith("//") and not fence.get("///") and not fence.get("//!"):
            kind = "//"  # a `//` line inside a doc example is part of the example
        else:
            yield ("break", n)
            prev = None
            if s and not s.startswith("//") and not s.startswith("#"):
                fence = {}  # a doc comment ends at its item, and so does any fence in it
            continue
        if prev is not None and kind != prev:
            yield ("break", n)
        prev = kind
        body = s[len(kind):]
        body = body[1:] if body.startswith(" ") else body
        open_fence = fence.get(kind)
        fm = FENCE.match(body)
        if fm:
            mark = fm.group(1)
            if open_fence is None:
                fence[kind] = mark
            elif mark[0] == open_fence[0] and len(mark) >= len(open_fence) and not body.strip()[len(mark):].strip():
                fence[kind] = None
            yield ("break", n)
            continue
        if open_fence is not None:
            continue
        if kind == "//":
            t = body.strip()
            if not t or BANNER.match(t) or CODE_START.match(t) or CODE_END.search(t):
                yield ("break", n)
                continue
        yield ("line", n, body, kind)


def markdown_lines(lines, marker_lines):
    fence = None
    in_comment = False
    for n, raw in enumerate(lines, 1):
        if in_comment:
            if "-->" in raw:
                in_comment = False
            yield ("break", n)
            continue
        fm = FENCE.match(raw)
        if fm:
            mark = fm.group(1)
            if fence is None:
                fence = mark
            elif mark[0] == fence[0] and len(mark) >= len(fence) and not raw.strip()[len(mark):].strip():
                fence = None
            yield ("break", n)
            continue
        if fence is not None:
            continue
        s = raw.strip()
        if s.startswith("<!--"):
            if "-->" not in s:
                in_comment = True
            yield ("break", n)
            continue
        yield ("line", n, raw, "md")


# ---------------------------------------------------------------- units

LIST_ITEM = re.compile(r"^(?:[*+-]|\d+[.)])\s+(.*)$")
FOOTNOTE = re.compile(r"^\[\^[^\]]+\]:\s*(.*)$")
LINK_DEF = re.compile(r"^\[[^\]^][^\]]*\]:\s*\S")
HEADING = re.compile(r"^#{1,6}(?:\s+(.*?))?\s*#*\s*$")
TABLE_SEPARATOR = re.compile(r"^\|?[\s:|-]+\|?$")
THEMATIC = re.compile(r"^(?:[-*_]\s*){3,}$")


class Unit:
    def __init__(self, kind, n, text, anchor=None):
        self.kind = kind
        self.segments = [(n, text)]
        self.anchor = anchor  # a table's first line, for a marker above the table


def split_cells(row):
    """Split a table row on `|` outside code spans and escapes. Yield (offset, cell)."""
    s = row.strip()
    if s.startswith("|"):
        s = s[1:]
    cells, cur, i = [], "", 0
    while i < len(s):
        c = s[i]
        if c == "\\" and i + 1 < len(s):
            cur += s[i : i + 2]
            i += 2
            continue
        if c == "`":
            run = len(s[i:]) - len(s[i:].lstrip("`"))
            close = s.find("`" * run, i + run)
            while close != -1 and close + run < len(s) and s[close + run] == "`":
                close = s.find("`" * run, close + run + 1)
            if close != -1:
                cur += s[i : close + run]
                i = close + run
                continue
            cur += s[i : i + run]
            i += run
            continue
        if c == "|":
            cells.append(cur)
            cur = ""
            i += 1
            continue
        cur += c
        i += 1
    if cur.strip():
        cells.append(cur)
    return [c.strip() for c in cells if c.strip()]


def units(events):
    cur = None
    table_start = None
    prev_table = False
    for ev in events:
        if ev[0] == "break":
            if cur:
                yield cur
            cur, prev_table = None, False
            continue
        _, n, body, kind = ev
        body = re.sub(r"<!--.*?-->", " ", body)
        indent = len(body) - len(body.lstrip(" "))
        s = body.strip()
        while s.startswith(">"):
            s = s[1:].strip()
        is_table = s.startswith("|")
        if not s or is_table or HEADING.match(s) or LINK_DEF.match(s) or FOOTNOTE.match(s) or THEMATIC.match(s) \
                or LIST_ITEM.match(s) or (kind != "//" and s.startswith("<")):
            if cur:
                yield cur
            cur = None
        if not s:
            prev_table = False
            continue
        if is_table:
            if not prev_table:
                table_start = n
            prev_table = True
            if TABLE_SEPARATOR.match(s):
                continue
            for cell in split_cells(s):
                yield Unit("cell", n, cell, anchor=table_start)
            continue
        prev_table = False
        h = HEADING.match(s)
        if h:
            if h.group(1):
                yield Unit("heading", n, h.group(1))
            continue
        f = FOOTNOTE.match(s)
        if f:
            cur = Unit("item", n, f.group(1))
            continue
        if LINK_DEF.match(s) or THEMATIC.match(s) or (kind != "//" and s.startswith("<")):
            continue
        li = LIST_ITEM.match(s)
        if li:
            cur = Unit("item", n, li.group(1))
            continue
        if kind == "//" and indent >= 2 and (cur is None or cur.kind != "item"):
            # An indented `//` line outside a list item is quoted output or code.
            if cur:
                yield cur
            cur = None
            continue
        if cur is None:
            cur = Unit("para", n, s)
        else:
            cur.segments.append((n, s))
    if cur:
        yield cur


# ---------------------------------------------------------------- text


def join(unit):
    """Join a unit's lines; return (text, line of each character)."""
    text, pos = "", []
    for n, t in unit.segments:
        if text:
            text += " "
            pos.append(n)
        text += t
        pos += [n] * len(t)
    return text, pos


def blank(text, pos):
    """Blank code spans (to CODE) and link targets; keep the line map in step."""
    out, opos, i = [], [], 0
    while i < len(text):
        c = text[i]
        if c == "`":
            run = len(text[i:]) - len(text[i:].lstrip("`"))
            j = text.find("`" * run, i + run)
            while j != -1 and j + run < len(text) and text[j + run] == "`":
                j = text.find("`" * run, j + run + 1)
            if j != -1:
                out.append("CODE")
                opos += [pos[i]] * 4
                i = j + run
                continue
            out.append(text[i : i + run])
            opos += pos[i : i + run]
            i += run
            continue
        if c == "]" and text.startswith("](", i):
            j = text.find(")", i)
            if j != -1 and " " not in text[i:j]:
                out.append("]")
                opos.append(pos[i])
                i = j + 1
                continue
        if c == "<" and re.match(r"<https?://[^>\s]*>", text[i:]):
            j = text.find(">", i)
            out.append("LINK")
            opos += [pos[i]] * 4
            i = j + 1
            continue
        out.append(c)
        opos.append(pos[i])
        i += 1
    return "".join(out), opos


ABBREVIATION = re.compile(r"(?:^|[\s(\[\"'])(?:e\.g|i\.e|etc|vs|cf|viz)\.$", re.I)
SENTENCE_END = re.compile(r"(?<=[.!?])([)\"'”’*_\]]*)\s+")


def sentences(text):
    """Return (start, end) offsets of each sentence."""
    out, start = [], 0
    for m in SENTENCE_END.finditer(text):
        piece = text[start : m.start()]
        if ABBREVIATION.search(piece):
            continue
        closers = m.group(1)
        after = text[m.end() : m.end() + 1]
        if any(q in closers for q in "\"'”’") and after.islower():
            continue  # a quotation inside a sentence: `asks "why?" and`
        out.append((start, m.start() + len(closers)))
        start = m.end()
    if start < len(text) and text[start:].strip():
        out.append((start, len(text)))
    return out


def words(sentence):
    return [t for t in sentence.split() if re.search(r"[A-Za-z0-9]", t)]


def is_instruction(sentence):
    toks = words(sentence)
    if not toks:
        return False
    first = re.sub(r"^[^A-Za-z]+|[^A-Za-z']+$", "", toks[0])
    if first == "Do" and len(toks) > 1 and toks[1].strip("*_").lower() == "not":
        return True
    return first in IMPERATIVES


# ---------------------------------------------------------------- the check


def check_text(path, content, only=None):
    """Return findings: (rule, path, line, label, hit, excerpt)."""
    path = Path(path)
    lines = content.splitlines()
    covered, marker_lines = markers(lines)
    if path.suffix == ".rs":
        events = rust_lines(lines, comments_are_prose(path), marker_lines)
    else:
        events = markdown_lines(lines, marker_lines)

    def exempt(rules, line, unit):
        for r in rules:
            lines_ok = covered.get(r, set())
            if line in lines_ok or (unit.anchor is not None and unit.anchor in lines_ok):
                return True
        return False

    findings, seen = [], set()
    for unit in units(events):
        text, pos = blank(*join(unit))
        spans = sentences(text)
        for a, b in spans:
            sent = text[a:b]
            line = pos[a]
            n = len(words(sent))
            instruction = is_instruction(sent)
            limit = INSTRUCTION_LIMIT if instruction else SENTENCE_LIMIT
            if n > limit and (only is None or 1 in only) and not exempt({1}, line, unit):
                label = f"instruction over {limit} words" if instruction else f"sentence over {limit} words"
                findings.append((1, str(path), line, label, f"{n} words", " ".join(sent.split())[:88]))
        for rule, (label, pat) in RULES.items():
            if pat is None or (only is not None and rule not in only):
                continue
            for m in pat.finditer(text):
                line = pos[m.start()]
                a, b = next(((a, b) for a, b in spans if a <= m.start() < b), (m.start(), m.end()))
                if (rule, line) in seen or exempt(exempting_rules(rule, m.group(0)), pos[a], unit):
                    continue
                seen.add((rule, line))
                findings.append((rule, str(path), line, label, m.group(0), " ".join(text[a:b].split())[:88]))
    return findings


# ---------------------------------------------------------------- self-test

# Each case: (name, path, text, {rule: count}, [(rule, line), ...] that must be found).
# One case per checker defect that an adversarial review reproduced.
LONG = "and it goes on and on with more words, far past the limit that the standard sets for one sentence in prose"
A = "This first sentence holds fourteen words, and the next one holds fourteen words too"
B = "the next sentence holds fourteen words, and it follows the end of the first one"
SELF_TESTS = [
    (
        "1: a fence line ends a paragraph",
        "src/a.rs",
        "/// The example below shows the fold over a tree of numbers, written out with each step:\n"
        "/// ```\n/// let x = 1;\n/// ```\n"
        "/// it prints the total of the tree, which is the sum of every leaf in the tree\n"
        "pub fn f() {}\n",
        {1: 0},
        [],
    ),
    (
        "2: a code line, and a switch between //! and ///, end a paragraph",
        "src/a.rs",
        "/// The first field holds the count of items that the machine has taken so far, as a number\n"
        "pub a: u32,\n"
        "/// and the second field holds the count of items that it has given back to the caller\n"
        "pub b: u32,\n"
        "//! The module documentation ends here without a full stop, which is a defect of its own\n"
        "/// but this item documentation is a separate paragraph, and the two do not join here\n",
        {1: 0},
        [],
    ),
    (
        "3: sentence ends after .) .\" .** ?** and before lowercase, digit, quote, {",
        "docs/a.md",
        f"{A} (as here.) Then {B}.\n\n"
        f"{A}, \"as here.\" Then {B}.\n\n"
        f"**{A}.** Then {B}.\n\n"
        f"**{A}?** Then {B}.\n\n"
        f"{A}. std's {B}.\n\n"
        f"{A}. 32 {B}.\n\n"
        f"{A}. \"Stop\" {B}.\n\n"
        f"{A}. {{x}} {B}.\n\n"
        f"{A}, e.g. this one, and {B}.\n",
        {1: 1, 12: 1},
        [(1, 17)],
    ),
    (
        "4: a token with no letter or digit is not a word",
        "docs/a.md",
        "This sentence has twenty-four real words in it — = — = — and the symbols in it do not count as words here at all, not one.\n",
        {1: 0},
        [],
    ),
    (
        "5: each list item is measured, at its own line, with its continuation lines",
        "docs/a.md",
        "* This list item is one long sentence, " + LONG + ".\n"
        "* A short item.\n"
        "1. This numbered item is short at first,\n"
        "   " + LONG + ".\n",
        {1: 2},
        [(1, 1), (1, 3)],
    ),
    (
        "6: each table cell is measured",
        "docs/a.md",
        "| Column | Meaning |\n|---|---|\n| short | This cell holds one long sentence, " + LONG + ". |\n",
        {1: 1},
        [(1, 3)],
    ),
    (
        "7: an instruction holds 20 words or fewer",
        "docs/a.md",
        "Run the checker from the repository root before each commit, and read each finding, and then fix the prose that it names.\n\n"
        "The checker runs from the repository root before each commit, and it reads each file, and then it reports what it finds.\n",
        {1: 1},
        [(1, 1)],
    ),
    (
        "8: a finding names the line where the sentence starts",
        "docs/a.md",
        "This short sentence comes first.\nThis second sentence is long, " + LONG + ".\n",
        {1: 1},
        [(1, 2)],
    ),
    (
        "9: an exception covers its own sentence only",
        "src/lib.rs",
        "// ste-exception(1): only the first sentence needs this.\n"
        "/// This first sentence carries the recorded exception, and it is far longer than twenty-five words, because it goes on and on and on, as it must.\n"
        "/// This second sentence has no exception, and it too is far longer than twenty-five words, because it goes on and on and on, and it is hidden.\n"
        "pub a: u32,\n",
        {1: 1},
        [(1, 3)],
    ),
    (
        "10: link reference definitions are skipped; a code span over two lines stays one span",
        "src/a.rs",
        "//! [`pump_into`]: Faucet::pump_into\n//!\n//! The type `Faucet\n//! ` keeps its own name here.\n",
        {10: 0, 1: 0},
        [],
    ),
    (
        "coverage: an example's // comments are prose; code and banners are not",
        "examples/a.rs",
        "// ---- the part that does the work, with a long banner that has many words in it, more than twenty-five ----\n"
        "// This comment is one long sentence in an example,\n"
        "// " + LONG + ".\n"
        "// let total = items.iter().map(|x| x * 2).fold(0, |a, b| a + b).with_more_words(here);\n"
        "fn main() {}\n",
        {1: 1},
        [(1, 2)],
    ),
    (
        "coverage: a // comment in src/ is not prose",
        "src/a.rs",
        "// This comment is one long sentence in the library, " + LONG + ".\nfn main() {}\n",
        {1: 0},
        [],
    ),
    (
        "vocabulary: section 4 words and British spelling",
        "docs/a.md",
        "The stream promises an order.\n\nThe fold hits a wall.\n\nThe behavior is normalized.\n\n"
        "The specialization is here.\n\nThe tree is defunctionalized.\n\n"
        "The size, the prize and the citizen are on the horizon.\n",
        {9: 2, 14: 3},
        [(9, 1), (9, 3), (14, 5), (14, 7), (14, 9)],
    ),
    (
        "markers: a marker above a table covers its cells; rule 9 covers a section 4 word",
        "docs/a.md",
        "<!-- ste-exception(9): the column quotes rustc. -->\n| error |\n|---|\n| it eats a value |\n\n| it eats a value |\n",
        {10: 1},
        [(10, 6)],
    ),
]


def self_test():
    failed = 0
    for name, path, text, expect, must in SELF_TESTS:
        found = check_text(path, text)
        got = {r: sum(1 for f in found if f[0] == r) for r in expect}
        lines = {(f[0], f[2]) for f in found}
        missing = [m for m in must if m not in lines]
        ok = got == expect and not missing
        failed += not ok
        print(f"{'ok  ' if ok else 'FAIL'} {name}")
        if not ok:
            print(f"     expected {expect}, got {got}; missing {missing}")
            for f in found:
                print(f"     rule {f[0]} line {f[2]}: [{f[4]}] {f[5]}")
    print(f"\n{len(SELF_TESTS) - failed} of {len(SELF_TESTS)} cases pass")
    return 1 if failed else 0


# ---------------------------------------------------------------- the command


def expand(paths):
    out = []
    for p in map(Path, paths):
        if p.is_dir():
            out += sorted(q for q in p.rglob("*") if q.suffix in (".rs", ".md"))
        elif p.exists():
            out.append(p)
        else:
            print(f"no such file: {p}", file=sys.stderr)
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Check the documents against docs/style.md.")
    ap.add_argument("--count", action="store_true", help="print one line per rule")
    ap.add_argument("--rule", type=int, action="append", help="report this rule only (repeatable)")
    ap.add_argument("--files", nargs="+", metavar="PATH", help="check these files or directories only")
    ap.add_argument("--self-test", action="store_true", help="run the built-in cases")
    args = ap.parse_args()

    if args.self_test:
        return self_test()

    only = set(args.rule) if args.rule else None
    files = expand(args.files) if args.files else default_files()
    findings = []
    for path in files:
        findings += check_text(path, path.read_text(encoding="utf-8"), only)

    if args.count:
        for rule in sorted(RULES):
            if only is not None and rule not in only:
                continue
            hits = [f for f in findings if f[0] == rule]
            label = RULES[rule][0]
            if rule == 1:
                label += f" ({sum(1 for f in hits if f[3].startswith('instruction'))} instructions)"
            print(f"rule {rule:2}  {len(hits):5}  {label}")
    else:
        for rule, path, line, label, hit, text in sorted(findings, key=lambda f: (f[0], f[1], f[2])):
            tag = f"{label}, " if rule == 1 else ""
            print(f"rule {rule:2} {path}:{line}: [{tag}{hit}] {text}")
    print(f"\n{len(findings)} findings over {len(files)} files", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
