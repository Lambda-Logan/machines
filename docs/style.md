# The writing standard

Every doc comment, Markdown file and example comment in this repository follows
this standard. It is ASD-STE100 (Simplified Technical English), adapted for Rust
documentation. This document follows its own rules.

## 0. Two rules that override the rest

**Rule 0a — the algebra is the subject, not decoration.** This library's claims
rest on algebra: a contract is a set of equations on sequences, a state is a
monoid action, a machine is a Mealy machine, a tree fold is a catamorphism. Never
delete an algebraic statement to simplify a page. State it, and gloss it.

Every concept gets two statements, in this order:

1. The plain statement. What a reader does, or what goes wrong without it.
2. The algebraic statement. What is true, named exactly, with its proof cited.

The plain statement comes first because a reader who does not need the second one
can stop. The second one is not optional, and it is not an appendix: a reader who
asks "why is that sound?" must find the answer on the same page.

**Rule 0b — STE unless barbarous.** Apply every rule below until a rule would
damage the meaning or produce prose no engineer would write. Then stop, and keep
the precise form. A technical term is not a vocabulary violation: write "free
commutative monoid", not "a kind of adding-up structure". Do not paraphrase a
name away. Gloss it instead, once, at first use.

When a rule is set aside, record it on the line above, with the rule number and
the reason:

```
// ste-exception(1): the four clause names cannot be split without changing the claim.
```

An exception with no number or no reason is a defect. "It reads better" is not a
reason. "The paraphrase is false" is a reason.

## 1. Sentences

1. A descriptive sentence holds 25 words or fewer. An instruction holds 20 or
   fewer. An inline code span counts as one word, whatever its length.
2. One sentence states one fact. One instruction sentence gives one instruction.
3. A paragraph holds six sentences or fewer.
4. Use the active voice, and name the actor. "The compiler rejects the pair", not
   "the pair is rejected".
5. Use the simple present tense. Do not write "will", "would", "should" or
   "could". "May" is allowed for a stream's possible behaviour: "the stream may
   repeat an item".
6. Write complete sentences and keep every article. Do not drop words to be
   terse. "No loops." is a defect; "This crate replaces loops with folds." is not.
7. Do not use an -ing word as the subject of a sentence.
8. A noun cluster holds three words or fewer.

## 2. Words

9. One word carries one meaning, and one meaning uses one word. Section 4 fixes
   the vocabulary.
10. Do not use metaphor, personification, analogy or wordplay. A stream does not
    "say" anything, a state does not "eat", and a faucet does not "pump".
11. A type name is a proper name. `Faucet` and `Sink` keep their names, in
    backticks. The prose around them does not extend the figure.
12. Do not write "i.e.", "e.g.", "etc." or "vs". Write "that is", "for example",
    "and so on", "against".
13. Do not write "simply", "just", "obviously", "of course" or "roughly".
14. Use British spelling in prose. An identifier keeps its own spelling.
15. Do not use capitals or italics for emphasis.

## 3. Structure

16. A warning states the loss, then the action, then the test, in that order,
    each in its own sentence. It comes before the step it governs.
17. Define a term before its first use, or link to where it is defined.
18. Do not write "see above" or "see below". Name the section, or link the item.
19. Rustdoc's summary line keeps Rust's convention: a verb-first fragment in the
    third person, ending in a full stop. "Returns the number of items." Rule 6
    governs every line after it.
20. Item documentation uses these headings, in this order, omitting any that do
    not apply: `# Examples`, `# Panics`, `# Errors`, `# Safety`, `# Contract`,
    `# Laws`, `# Hazard`.

## 4. The vocabulary

One word per concept. A word in the right column is a defect outside backticks.

| Use | Not |
|---|---|
| contract | promise, guarantee, what a stream says |
| clause | property, dimension, axis, corner |
| declares | promises, says, states, asserts |
| claim (a declaration the compiler cannot check) | unchecked promise, trust |
| requires | needs, wants, asks for, demands |
| stream | feed, input, source (when the sequence is meant) |
| item | element, entry, datum |
| state (a value that takes items one at a time) | accumulator, acc |
| takes | eats, consumes, swallows |
| answer | result, output, what it gives |
| fold | reduce, accumulate, collapse |
| running fold | streaming fold, incremental fold |
| machine | processor, transducer |
| final value | footnote, residue |
| limit | wall, ceiling, barrier |
| unchecked boundary | seam, soft spot |
| replacement type | doppelgänger, shadow type |
| rejects | refuses (pick one; this is the word rustc prints) |

Terms that stay, with the gloss required at first use:

| Term | Gloss |
|---|---|
| affine | Rust is affine: a value may be dropped, and it may not be copied for free. |
| `Comonoid` | A `Comonoid` type can copy a value on purpose. |
| free monoid, free commutative monoid, free semilattice | The free monoid is the list, the free commutative monoid is the bag, the free semilattice is the set. |
| monoid action | A state is a monoid action: folding two streams in turn equals folding their chain. |
| Mealy machine | A Mealy machine takes one item, changes its state, and gives one output. |
| catamorphism | A catamorphism is one fold over a whole tree: each node's value comes from its children's values. |
| Galois connection | An adapter's output contract and its input requirement determine each other. |
| Moore comonad | A running fold reads the fold after every item. |
| graded functor | A functor is graded by how many times it calls the closure. |

## 5. Naming the crate, the module and the concept

| Thing | Write |
|---|---|
| the crate | the `machines` crate |
| the module | the `machines` module, or `crate::machines` |
| the concept | a machine, machines (lowercase, no backticks) |
| the trait | `Machine` |

Backticked `machines` is always followed by "crate" or "module", or is part of a
path. The old name `affine-cat` appears only in `CHANGELOG.md`, in the README's
installation note, in this section, and in `reports/`, which is a historical
record. One exception is justified, and it is marked: the migration table in
`src/push_based.rs` names `affine-cat` 0.3.0, because that release's
documentation holds the old names.

## 6. Checks

Run the checker from the repository root. It reads files only, and it needs no
build:

```sh
python3 scripts/style-check.py                 # one line per finding
python3 scripts/style-check.py --count         # one line per rule
python3 scripts/style-check.py --rule 1        # the findings of one rule
python3 scripts/style-check.py --files README.md src/iter.rs
python3 scripts/style-check.py --self-test     # the checker's own test cases
```

The checker reads these files:

* the `///` and `//!` lines of `src/`, `derive/src/` and `plan/src/`;
* the `///` and `//!` lines and the whole-line `//` comments of `examples/`,
  `tests/` and `benches/`, one level deep;
* `README.md`, `HAZARDS.md`, `CHANGELOG.md`, `derive/README.md`,
  `plan/README.md` and `docs/*.md`, except this file, which quotes the words it
  bans.

In those files, the checker reads prose only. It skips fenced code blocks, HTML
comments, lines that start with `<`, and link reference definitions
(`[name]: path`). A `//` comment line is code, not prose, when it ends in `;`,
`{` or `}`, or when it contains `);` or ` // `. A `//` comment line is also code
when it starts with `let `, `fn `, `use `, `pub `, `impl `, `error[`, `|`, `=`,
`-->`, `.`, `#[` or `<`. A banner such as `// ---- name ----` is not prose. An
indented `//` line outside a list item is quoted output, not prose.

The checker divides prose into units. A unit is a paragraph, a list item with
its continuation lines, one table cell, a heading or a footnote. A unit ends at a
blank line, at a fence line, or at a Rust line that is not a comment. It also
ends where `//!`, `///` and `//` change. The checker joins the lines of each
unit. Then it blanks every inline code span and every link target, because an
identifier is exempt from the vocabulary rules. A code span broken across two
lines is still one span. Every rule reads this joined, blanked text.

For rule 1, the checker divides each unit into sentences. A sentence ends at
`.`, `!` or `?`, after any closing `)`, `"`, `*`, `_` or `]`, and before
whitespace. The next sentence can start with any character. The abbreviations
of rule 12, "cf." and "viz." do not end a sentence. A quotation that ends in
`.`, `!` or `?` and continues in lowercase does not end a sentence. A code span
is one word. A token with no letter and no digit, such as `—` or `=`, is not a
word. A sentence that starts with an imperative verb from the checker's list
(`IMPERATIVES`) is an instruction, and its limit is 20 words. The limit of every
other sentence is 25 words. A finding gives the line where the sentence starts.

The checker also matches words for rules 4, 5, 9, 10, 12, 13, 14 and 18. Rule 9
checks only "promise" and "wall" from the table in section 4. Rule 14 checks
"-ize", "-ization" and "-yze" words, and "behavior" and "canceled". It does not
check "size", "prize" or "seize".

A marker `ste-exception(<n>)` exempts one sentence from rule `<n>`. The marker
covers the sentence that starts on the marker's line or on the line directly
after the marker. A `//` marker can continue on the next `//` lines, and it ends
at the first line that ends in a full stop. A marker directly above a table
covers every cell of that table. A rule 9 marker also covers a section 4 word
that the checker reports under rule 10, such as "eats".

The checker does not cover these:

* rules 2, 3, 6, 7, 8, 11, 15, 16, 17, 19 and 20;
* the words of section 4, except "promise", "wall", "eats", "seam" and
  "doppelgänger";
* "just" and "of course" (rule 13);
* `//` comments in `src/`, `derive/` and `plan/`, a `//` comment after code on
  the same line, and the `src/` files of a test crate;
* indented code blocks with no fence, and Markdown files outside the list above.

Do not check this by grep alone. A one-line grep over doc comments reports the
`Faucet` trait, the `eat` method and every `use` line inside a doc example. None
of these is a defect. The first version of this section did exactly that, and 30
of its 31 reports were wrong.

The greps below find the words the checker keys on. They are a starting point
for a new rule, not the check itself.

```sh
# Rule 5: tense
rg -n '\b(will|shall|would|could|should)\b' --glob 'src/**/*.rs' --glob 'docs/*.md' README.md HAZARDS.md

# Rule 4: passive voice
rg -n '\b(is|are|was|were|be|been)\s+\w+(ed|en)\b\s+by\b' --glob '**/*.rs' --glob '**/*.md'

# Rule 12: abbreviations
rg -n '\b(i\.e\.|e\.g\.|etc\.|vs\.?)\b' --glob '**/*.rs' --glob '**/*.md'

# Rule 13: hedges
rg -niw 'simply|obviously|basically|essentially|roughly' --glob '**/*.rs' --glob '**/*.md'

# Rule 18: relative cross-references
rg -n 'see (above|below)' --glob '**/*.rs' --glob '**/*.md'

# Rule 14: spelling
rg -niw 'behaviors?|canceled|\w+(iz|yz)(e|es|ed|ing|ation|ations)' --glob 'src/**/*.rs' --glob 'docs/*.md'

# Rule 9: the vocabulary of section 4 that the checker keys on
rg -niw 'promis(e|es|ed|ing)|walls?' --glob '**/*.rs' --glob '**/*.md'

# Rule 10: metaphor (identifiers are exempt, so blank code spans first)
rg -N --no-filename '^\s*//[!/]' src/ | sed 's/`[^`]*`/CODE/g' \
  | rg -niw 'eats?|pumps?|faucets?|seams?|husks?|doppelg\w+|heartbeats?'

# Rule 5 of section 5: the crate name must carry a head noun
rg -nP '`machines`(?!\s+(crate|module))' --glob '**/*.rs' --glob '**/*.md'
```

Every edit must keep `cargo test --workspace --features lint` and
`cargo test --workspace --features experimental,lint --release` passing.
