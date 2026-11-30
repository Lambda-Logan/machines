//! # `lint` — the loops in a crate
//!
//! Application code written against [`crate::mtd`] runs machines over streams with
//! contracts. Such code holds no loops. A loop is control flow that no contract sees.
//! Clippy refuses std's iterator methods and interior mutability, with the settings in
//! `clippy.toml` at the repository root. Clippy carries no lint for a loop, so this module
//! finds them.
//!
//! The module finds every `for`, `while`, `while let` and `loop`. It reads code, macro
//! invocations, `macro_rules!` bodies, and the Rust examples of doc comments and Markdown
//! files.
//!
//! The `machines-lint` binary runs this module. Run it from the repository root, with one
//! path or more on the command line:
//!
//! ```text
//! cargo run --features lint --bin machines-lint -- <path>
//! ```
//!
//! The binary reads the Rust and Markdown files under each path, and it defaults to the
//! current directory. It fails on a loop that no marker allows. Its `--allowed` flag lists
//! the loops that a marker does allow, with their reasons.
//!
//! ## What counts as a Rust example
//!
//! A Rust example is what rustdoc compiles. A fence with no language is Rust in a doc
//! comment. It is Rust as well in a Markdown file that a `.rs` file includes as docs
//! (`#[doc = include_str!("README.md")]`). In any other Markdown file a fence with no
//! language is not Rust. There, a fence is Rust when it carries the tag `rust`, or
//! rustdoc's own words alone: `ignore`, `no_run`, `compile_fail`, `should_panic`,
//! `edition2021`, and so on.
//!
//! ## Marking a loop as allowed
//!
//! Some loops are necessary. Library code that drives a stream holds one. Mark such a loop
//! on its own line, or in the comment directly above it. Give the reason in the marker.
//!
//! ```text
//! // allow(loop): the one driver; every fold reads through it.
//! while let Some(t) = it.next() {
//! ```
//!
//! A marker without a reason is not a marker.
//!
//! ## Limits
//!
//! The module cannot see three kinds of loop. The first is a loop that a macro builds
//! from pieces. The module reads a `macro_rules!` body as tokens, so it misses a `for`
//! whose `in` arrives as an argument. The second is a loop in a proc-macro's output. The
//! module reads the source and not the expansion. The third is a loop in a dependency.
//!
//! Inside macro tokens a `for` counts as a loop when an `in` follows it before the next
//! block. That test tells `for x in xs {}` from `impl Trait for T {}` and from `for<'a>`.

// A tool over syn's trees and the file system, read with std's iterators and kept in std's
// collections (syn's and std::fs's own types); it has no loops.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]

// This module was its own crate and had std's prelude. As a module of a `no_std`
// crate it must name what it uses. The `lint` feature turns `std` on.
use ::std::string::{String, ToString};
use ::std::vec::Vec;
use ::std::{format, vec};

use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};
use syn::visit::{self, Visit};

/// A loop: where it is, its keyword, and its reason if it is marked as allowed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Loop {
    /// The line, counted from 1.
    pub line: usize,
    /// The column, counted from 1. In a doc example, the column within the example.
    pub column: usize,
    /// `for`, `while`, `while let` or `loop`.
    pub keyword: &'static str,
    /// The reason after the marker, for a loop marked as allowed.
    pub allowed: Option<String>,
}

/// What one file holds: its loops, and the parts the tool cannot read. The tool checks
/// nothing it cannot read, so an unread part counts as a failure.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Report {
    /// Every loop, allowed or not, in the order of the file.
    pub loops: Vec<Loop>,
    /// The line and the error, for a file or a piece of code the tool cannot read.
    pub unread: Vec<(usize, String)>,
    /// The first line and the parse error of each Rust example the tool cannot read.
    pub unread_examples: Vec<(usize, String)>,
}

impl Report {
    /// The loops not marked as allowed.
    pub fn refused(&self) -> Vec<&Loop> {
        self.loops.iter().filter(|l| l.allowed.is_none()).collect()
    }
    /// The loops marked as allowed.
    pub fn allowed(&self) -> Vec<&Loop> {
        self.loops.iter().filter(|l| l.allowed.is_some()).collect()
    }
    /// The line and keyword of each loop not marked as allowed.
    pub fn refused_lines(&self) -> Vec<(usize, &'static str)> {
        self.refused().iter().map(|l| (l.line, l.keyword)).collect()
    }
    fn with(mut self, other: Report) -> Report {
        self.loops.extend(other.loops);
        self.unread.extend(other.unread);
        self.unread_examples.extend(other.unread_examples);
        self
    }
}

/// The marker that allows a loop.
const MARKER: &str = "allow(loop):";

/// Check a Rust source file: its code, and the Rust examples in its doc comments.
pub fn check_rust(text: &str) -> Report {
    let lines: Vec<&str> = text.lines().collect();
    let code = match syn::parse_file(text) {
        Ok(file) => {
            let mut finder = Finder::new(&lines, 0);
            finder.visit_file(&file);
            finder.report()
        }
        Err(e) => Report {
            unread: vec![(e.span().start().line, e.to_string())],
            ..Report::default()
        },
    };
    let docs = doc_comments(&lines)
        .iter()
        .map(|comment| check_blocks(&lines, &fenced(comment), Untagged::Rust))
        .fold(Report::default(), Report::with);
    let mut report = code.with(docs);
    report.loops.sort_by_key(|l| (l.line, l.column));
    report
}

/// Check a Markdown file that no `.rs` file includes as docs: the examples tagged as Rust
/// in it. A fence with no language is not Rust here; rustdoc never compiles it.
pub fn check_markdown(text: &str) -> Report {
    markdown(text, Untagged::NotRust)
}

/// Check a Markdown file that a `.rs` file includes as docs ([`doc_includes`]). Its Rust
/// examples are those of a doc comment. A fence with no language is one of them.
pub fn check_included_markdown(text: &str) -> Report {
    markdown(text, Untagged::Rust)
}

fn markdown(text: &str, untagged: Untagged) -> Report {
    let lines: Vec<&str> = text.lines().collect();
    let numbered: Vec<(usize, String)> = lines
        .iter()
        .enumerate()
        .map(|(i, l)| (i + 1, l.to_string()))
        .collect();
    check_blocks(&lines, &fenced(&numbered), untagged)
}

/// A file a `.rs` file includes as docs, as its `include_str!` names it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Include {
    /// A path from the directory of the `.rs` file: `include_str!("../README.md")`.
    Relative(String),
    /// A path from the crate's root:
    /// `include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/README.md"))`.
    Manifest(String),
}

/// The files a Rust source file includes as docs: each `include_str!` inside a `doc`
/// attribute (`#[doc = ...]`, `#![doc = ...]`, or in a `cfg_attr`). A file that does not
/// parse includes nothing.
pub fn doc_includes(text: &str) -> Vec<Include> {
    struct Includes(Vec<Include>);
    impl<'ast> Visit<'ast> for Includes {
        fn visit_attribute(&mut self, a: &'ast syn::Attribute) {
            let tokens = match &a.meta {
                syn::Meta::NameValue(nv) if nv.path.is_ident("doc") => match &nv.value {
                    syn::Expr::Macro(m) => macro_includes(&m.mac),
                    _ => Vec::new(),
                },
                syn::Meta::List(l) if l.path.is_ident("cfg_attr") => {
                    included(l.tokens.clone(), false)
                }
                _ => Vec::new(),
            };
            self.0.extend(tokens);
        }
    }
    syn::parse_file(text)
        .map(|file| {
            let mut found = Includes(Vec::new());
            found.visit_file(&file);
            found.0
        })
        .unwrap_or_default()
}

/// The includes of a macro in a `doc` attribute: `include_str!(...)` itself, or one inside
/// another macro (`concat!`).
fn macro_includes(m: &syn::Macro) -> Vec<Include> {
    let named = m
        .path
        .segments
        .last()
        .is_some_and(|s| s.ident == "include_str");
    match named {
        true => include(m.tokens.clone()).into_iter().collect(),
        false => included(m.tokens.clone(), true),
    }
}

/// The includes among tokens: each `include_str!(...)` after a `doc` (or anywhere, if
/// `in_doc`).
fn included(tokens: TokenStream, in_doc: bool) -> Vec<Include> {
    let trees: Vec<TokenTree> = tokens.into_iter().collect();
    let (_, found) =
        trees
            .iter()
            .enumerate()
            .fold((in_doc, Vec::new()), |(doc, mut found), (i, tree)| {
                match (tree, trees.get(i + 1), trees.get(i + 2)) {
                    (TokenTree::Ident(id), _, _) if id == "doc" => return (true, found),
                    (
                        TokenTree::Ident(id),
                        Some(TokenTree::Punct(p)),
                        Some(TokenTree::Group(g)),
                    ) if doc && id == "include_str" && p.as_char() == '!' => {
                        found.extend(include(g.stream()))
                    }
                    (TokenTree::Group(g), _, _) => found.extend(included(g.stream(), doc)),
                    _ => {}
                }
                (doc, found)
            });
    found
}

/// The path an `include_str!` names: its string literals joined, from the crate's root if
/// one of them is `CARGO_MANIFEST_DIR` (`env!("CARGO_MANIFEST_DIR")`).
fn include(tokens: TokenStream) -> Option<Include> {
    fn strings(tokens: TokenStream) -> Vec<String> {
        tokens
            .into_iter()
            .flat_map(|t| match t {
                TokenTree::Group(g) => strings(g.stream()),
                TokenTree::Literal(l) => match syn::Lit::new(l) {
                    syn::Lit::Str(s) => vec![s.value()],
                    _ => Vec::new(),
                },
                _ => Vec::new(),
            })
            .collect()
    }
    let parts = strings(tokens);
    let manifest = parts.iter().any(|s| s == "CARGO_MANIFEST_DIR");
    let path: String = parts
        .into_iter()
        .filter(|s| s != "CARGO_MANIFEST_DIR")
        .collect();
    match (path.is_empty(), manifest) {
        (true, _) => None,
        (false, true) => Some(Include::Manifest(path.trim_start_matches('/').to_string())),
        (false, false) => Some(Include::Relative(path)),
    }
}

/// A fenced code block: the line of its first line of code, its info string and its code,
/// one line per entry.
struct Block {
    first_line: usize,
    info: String,
    code: Vec<String>,
}

/// The runs of doc comment lines (`///` or `//!`), each line with its number and its text
/// after the prefix.
fn doc_comments(lines: &[&str]) -> Vec<Vec<(usize, String)>> {
    let doc = |l: &str| -> Option<String> {
        let t = l.trim_start();
        ["///", "//!"]
            .iter()
            .find(|p| t.starts_with(**p) && !t.starts_with("////"))
            .map(|p| {
                let rest = &t[p.len()..];
                rest.strip_prefix(' ').unwrap_or(rest).to_string()
            })
    };
    lines
        .iter()
        .enumerate()
        .fold(Vec::new(), |mut runs: Vec<Vec<(usize, String)>>, (i, l)| {
            match (doc(l), runs.last_mut()) {
                (Some(text), Some(run)) if run.last().map(|(n, _)| *n) == Some(i) => {
                    run.push((i + 1, text))
                }
                (Some(text), _) => runs.push(vec![(i + 1, text)]),
                (None, _) => {}
            }
            runs
        })
}

/// The fenced code blocks among numbered lines of Markdown.
fn fenced(lines: &[(usize, String)]) -> Vec<Block> {
    let (blocks, _) = lines.iter().fold(
        (Vec::new(), None::<Block>),
        |(mut blocks, open), (n, line)| {
            let fence = line.trim_start().starts_with("```");
            match (open, fence) {
                (None, true) => {
                    let info = line.trim_start().trim_start_matches('`').trim().to_string();
                    let block = Block {
                        first_line: n + 1,
                        info,
                        code: Vec::new(),
                    };
                    (blocks, Some(block))
                }
                (None, false) => (blocks, None),
                (Some(block), true) => {
                    blocks.push(block);
                    (blocks, None)
                }
                (Some(mut block), false) => {
                    block.code.push(line.clone());
                    (blocks, Some(block))
                }
            }
        },
    );
    blocks
}

/// Whether a fence with no language is Rust: it is where rustdoc compiles it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Untagged {
    Rust,
    NotRust,
}

/// The words of an info string that make a block Rust (what rustdoc reads), and the ones
/// whose code may not parse.
fn rust_block(info: &str, untagged: Untagged) -> Option<bool> {
    let words: Vec<&str> = info
        .split(|c: char| c == ',' || c.is_whitespace())
        .filter(|w| !w.is_empty())
        .collect();
    let tagged = !words.is_empty() || untagged == Untagged::Rust;
    let rust = tagged
        && words.iter().all(|w| {
            matches!(
                *w,
                "rust" | "ignore" | "should_panic" | "no_run" | "compile_fail" | "test_harness"
            ) || w.starts_with("edition")
                || (w.len() == 5
                    && w.starts_with('E')
                    && w[1..].chars().all(|c| c.is_ascii_digit()))
        });
    let may_not_parse = words
        .iter()
        .any(|w| matches!(*w, "compile_fail" | "ignore"));
    rust.then_some(may_not_parse)
}

/// A doctest's hidden lines (`# `) are code too.
fn unhide(line: &str) -> String {
    let t = line.trim_start();
    match () {
        _ if t == "#" => String::new(),
        _ if t.starts_with("##") => line.replacen("##", "#", 1),
        _ if t.starts_with("# ") => t[2..].to_string(),
        _ => line.to_string(),
    }
}

/// Check the Rust blocks among `blocks`; a block's line numbers are those of `lines`.
fn check_blocks(lines: &[&str], blocks: &[Block], untagged: Untagged) -> Report {
    blocks
        .iter()
        .filter_map(|b| rust_block(&b.info, untagged).map(|may_not_parse| (b, may_not_parse)))
        .map(|(b, may_not_parse)| {
            let code: Vec<String> = b.code.iter().map(|l| unhide(l)).collect();
            let code = code.join("\n");
            let offset = b.first_line as isize - 1;
            let wrapped = format!("fn __doc_example() {{\n{code}\n}}");
            match (syn::parse_file(&code), syn::parse_file(&wrapped)) {
                (Ok(file), _) => {
                    let mut finder = Finder::new(lines, offset);
                    finder.visit_file(&file);
                    finder.report()
                }
                (Err(_), Ok(file)) => {
                    let mut finder = Finder::new(lines, offset - 1);
                    finder.visit_file(&file);
                    finder.report()
                }
                (Err(_), Err(_)) if may_not_parse => Report::default(),
                (Err(e), Err(_)) => Report {
                    unread_examples: vec![(b.first_line, e.to_string())],
                    ..Report::default()
                },
            }
        })
        .fold(Report::default(), Report::with)
}

/// Finds the loops of one parsed piece. `offset` is added to a span's line to give the
/// line in `lines`, the file the markers are read from.
struct Finder<'a> {
    lines: &'a [&'a str],
    offset: isize,
    loops: Vec<Loop>,
}

impl<'a> Finder<'a> {
    fn new(lines: &'a [&'a str], offset: isize) -> Self {
        Finder {
            lines,
            offset,
            loops: Vec::new(),
        }
    }
    fn report(self) -> Report {
        Report {
            loops: self.loops,
            ..Report::default()
        }
    }
    fn record(&mut self, span: Span, keyword: &'static str) {
        let at = span.start();
        let line = (at.line as isize + self.offset).max(1) as usize;
        let allowed = marker(self.lines, line);
        self.loops.push(Loop {
            line,
            column: at.column + 1,
            keyword,
            allowed,
        });
    }
    /// The loops in a macro's tokens. A `while` and a `loop` are loops wherever they are.
    /// A `for` is one when an `in` follows it before the next block.
    fn scan(&mut self, tokens: TokenStream) {
        let trees: Vec<TokenTree> = tokens.into_iter().collect();
        trees.iter().enumerate().for_each(|(i, tree)| match tree {
            TokenTree::Group(g) => self.scan(g.stream()),
            TokenTree::Ident(id) if id == "while" => self.record(id.span(), "while"),
            TokenTree::Ident(id) if id == "loop" => self.record(id.span(), "loop"),
            TokenTree::Ident(id) if id == "for" && for_loop(&trees[i + 1..]) => {
                self.record(id.span(), "for")
            }
            _ => {}
        });
    }
}

/// Whether the tokens after a `for` make it a loop: not `for<'a>`, and an `in` before the
/// next block.
fn for_loop(rest: &[TokenTree]) -> bool {
    let higher_ranked = matches!(rest.first(), Some(TokenTree::Punct(p)) if p.as_char() == '<');
    let before_block = rest
        .iter()
        .take_while(|t| !matches!(t, TokenTree::Group(g) if g.delimiter() == Delimiter::Brace));
    !higher_ranked
        && before_block
            .into_iter()
            .any(|t| matches!(t, TokenTree::Ident(i) if i == "in"))
}

/// The reason a loop on `line` is allowed: a marker on that line, or in the comment lines
/// directly above it. Doc comment prefixes and hidden-line marks are read through.
fn marker(lines: &[&str], line: usize) -> Option<String> {
    let comment = |l: &str| -> String {
        let t = l.trim_start();
        let t = ["///", "//!"]
            .iter()
            .find_map(|p| t.strip_prefix(*p))
            .unwrap_or(t)
            .trim_start();
        t.strip_prefix("# ").unwrap_or(t).trim_start().to_string()
    };
    let reason = |l: &str| -> Option<String> {
        let text = l.find("//").map(|at| &l[at + 2..])?;
        let after = text.trim_start().strip_prefix(MARKER)?.trim();
        (!after.is_empty()).then(|| after.to_string())
    };
    let own = lines.get(line.checked_sub(1)?).and_then(|l| reason(l));
    // A marker above may run on over the comment lines below it, up to the loop.
    let above = || {
        let block: Vec<String> = lines[..line - 1]
            .iter()
            .rev()
            .map(|l| comment(l))
            .take_while(|l| l.starts_with("//"))
            .collect();
        let at = block.iter().position(|l| reason(l).is_some())?;
        let rest = block[..at]
            .iter()
            .rev()
            .map(|l| l.trim_start_matches('/').trim().to_string());
        let mut why = reason(&block[at])?;
        why.extend(rest.filter(|l| !l.is_empty()).map(|l| format!(" {l}")));
        Some(why)
    };
    own.or_else(above)
}

impl<'ast> Visit<'ast> for Finder<'_> {
    fn visit_expr_for_loop(&mut self, e: &'ast syn::ExprForLoop) {
        self.record(e.for_token.span, "for");
        visit::visit_expr_for_loop(self, e);
    }
    fn visit_expr_while(&mut self, e: &'ast syn::ExprWhile) {
        let keyword = match *e.cond {
            syn::Expr::Let(_) => "while let",
            _ => "while",
        };
        self.record(e.while_token.span, keyword);
        visit::visit_expr_while(self, e);
    }
    fn visit_expr_loop(&mut self, e: &'ast syn::ExprLoop) {
        self.record(e.loop_token.span, "loop");
        visit::visit_expr_loop(self, e);
    }
    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        self.scan(m.tokens.clone());
        visit::visit_macro(self, m);
    }
}

// The tests are application code: the lints the tool is exempt from apply to them.
#[cfg(test)]
#[warn(clippy::disallowed_methods, clippy::disallowed_types)]
mod tests {
    use super::*;

    #[test]
    fn every_kind_of_loop_is_found() {
        let src = "fn f(xs: &[u8]) {\n    for x in xs {}\n    while true {}\n    \
                   while let Some(_) = None::<u8> {}\n    loop { break }\n}\n";
        assert_eq!(
            check_rust(src).refused_lines(),
            [(2, "for"), (3, "while"), (4, "while let"), (5, "loop")]
        );
    }

    #[test]
    fn a_marker_with_a_reason_allows_a_loop() {
        let src = "fn f() {\n    // allow(loop): the driver.\n    loop { break }\n    \
                   loop { break } // allow(loop): another.\n    // allow(loop):\n    loop { break }\n}\n";
        let report = check_rust(src);
        assert_eq!(report.refused_lines(), [(6, "loop")]);
        assert_eq!(
            report.allowed()[0].allowed,
            Some(String::from("the driver."))
        );
    }

    #[test]
    fn loops_in_macros_are_found_and_impls_are_not() {
        let src =
            "macro_rules! m { ($t:ty) => { impl X for $t { fn f() { for _ in 0..1 {} } } }; }\n\
                   fn g() { assert!({ let mut n = 0; while n < 1 { n += 1 } n } == 1); }\n\
                   fn h<F: for<'a> Fn(&'a u8)>(_: F) {}\n";
        assert_eq!(check_rust(src).refused_lines(), [(1, "for"), (2, "while")]);
    }

    #[test]
    fn doc_examples_are_checked_where_they_are() {
        let src = "/// Sums.\n/// ```\n/// let mut n = 0;\n/// for x in [1, 2] { n += x; }\n/// \
                   ```\n/// ```text\n/// for x in y\n/// ```\n/// ```compile_fail\n/// for {\n/// ```\npub fn f() {}\n";
        assert_eq!(check_rust(src).refused_lines(), [(4, "for")]);
    }

    #[test]
    fn markdown_examples_are_checked() {
        let md = "# Title\n\n```rust\nfn main() {\n    loop {}\n}\n```\n\n```toml\nloop = 1\n```\n";
        assert_eq!(check_markdown(md).refused_lines(), [(5, "loop")]);
    }

    #[test]
    fn an_untagged_fence_in_a_doc_comment_is_rust() {
        let src = "/// ```\n/// loop { break }\n/// ```\npub fn f() {}\n";
        assert_eq!(check_rust(src).refused_lines(), [(2, "loop")]);
    }

    #[test]
    fn an_untagged_fence_in_markdown_is_not_rust() {
        let md = "Pasted:\n\n```\nerror[E0308]: mismatched types\n  for x in xs {\n```\n\n\
                  ```\nloop {}\n```\n";
        let report = check_markdown(md);
        assert_eq!(report.refused_lines(), []);
        assert_eq!(report.unread_examples, []);
    }

    #[test]
    fn an_untagged_fence_in_markdown_included_as_docs_is_rust() {
        let md = "# Crate\n\n```\nloop {}\n```\n\n```text\nloop {}\n```\n";
        assert_eq!(check_included_markdown(md).refused_lines(), [(4, "loop")]);
    }

    #[test]
    fn markdown_fences_tagged_for_rustdoc_are_rust() {
        let tags = [
            "rust",
            "rust,no_run",
            "rust, ignore",
            "compile_fail",
            "should_panic",
            "no_run",
            "ignore",
            "edition2021",
        ];
        let md = |tag: &str| format!("```{tag}\nloop {{}}\n```\n");
        assert_eq!(check_markdown(&md(tags[0])).refused_lines(), [(2, "loop")]);
        assert_eq!(check_markdown(&md(tags[1])).refused_lines(), [(2, "loop")]);
        assert_eq!(check_markdown(&md(tags[2])).refused_lines(), [(2, "loop")]);
        assert_eq!(check_markdown(&md(tags[3])).refused_lines(), [(2, "loop")]);
        assert_eq!(check_markdown(&md(tags[4])).refused_lines(), [(2, "loop")]);
        assert_eq!(check_markdown(&md(tags[5])).refused_lines(), [(2, "loop")]);
        assert_eq!(check_markdown(&md(tags[6])).refused_lines(), [(2, "loop")]);
        assert_eq!(check_markdown(&md(tags[7])).refused_lines(), [(2, "loop")]);
        assert_eq!(check_markdown(&md("text")).refused_lines(), []);
        assert_eq!(check_markdown(&md("rust,text")).refused_lines(), []);
    }

    #[test]
    fn doc_includes_are_found_in_doc_attributes_only() {
        let src = "#![doc = include_str!(\"../README.md\")]\n\
                   #[doc = include_str!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/docs/a.md\"))]\n\
                   pub mod a {}\n\
                   #[cfg_attr(docsrs, doc = include_str!(\"b.md\"))]\n\
                   pub mod b {}\n\
                   pub const DATA: &str = include_str!(\"data.md\");\n";
        assert_eq!(
            doc_includes(src),
            [
                Include::Relative(String::from("../README.md")),
                Include::Manifest(String::from("docs/a.md")),
                Include::Relative(String::from("b.md")),
            ]
        );
    }

    #[test]
    fn what_cannot_be_read_is_reported() {
        assert_eq!(check_rust("fn f( {").unread.len(), 1);
        let example = check_markdown("```rust\nfn f( {\n```\n");
        assert_eq!(
            (example.unread.len(), example.unread_examples.len()),
            (0, 1)
        );
        assert_eq!(example.loops, []);
        let doc = check_rust("/// ```\n/// fn f( {\n/// ```\npub fn f() {}\n");
        assert_eq!((doc.unread.len(), doc.unread_examples.len()), (0, 1));
    }
}
