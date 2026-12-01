//! `machines-lint [--allowed] [PATH ...]`: the loops in the Rust and Markdown files under each
//! path (the current directory by default), skipping `target` and hidden directories. It
//! fails when a loop is not marked as allowed, or a file or a Rust example cannot be read.
//! `--allowed` lists the loops that are marked, with their reasons.
//!
//! The tool reads a Markdown file as docs when a `.rs` file includes it as docs. In docs, a
//! fence with no language is Rust. The including file is one under the paths, or one in the
//! crate that holds the Markdown file. That crate is the nearest directory above the file
//! with a `Cargo.toml`.

// A tool over the file system, read with std's iterators and kept in std's collections; it
// has no loops.
#![allow(clippy::disallowed_methods, clippy::disallowed_types)]

use machines::lint::{
    check_included_markdown, check_markdown, check_rust, doc_includes, Include, Report,
};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let list_allowed = args.iter().any(|a| a == "--allowed");
    let roots: Vec<PathBuf> = match args
        .iter()
        .filter(|a| *a != "--allowed")
        .collect::<Vec<_>>()
    {
        paths if paths.is_empty() => vec![PathBuf::from(".")],
        paths => paths.into_iter().map(PathBuf::from).collect(),
    };
    let files = match roots
        .iter()
        .map(|r| walk(r))
        .collect::<std::io::Result<Vec<_>>>()
    {
        Ok(found) => found.concat(),
        Err(e) => {
            eprintln!("machines-lint: {e}");
            return ExitCode::from(2);
        }
    };
    let docs = included_as_docs(&files);
    let reports: Vec<(PathBuf, Report)> = files
        .into_iter()
        .map(|file| {
            let markdown = file.extension().is_some_and(|e| e == "md");
            let report = match std::fs::read_to_string(&file) {
                Ok(text) if markdown && docs.contains(&canonical(&file)) => {
                    check_included_markdown(&text)
                }
                Ok(text) if markdown => check_markdown(&text),
                Ok(text) => check_rust(&text),
                Err(e) => Report {
                    unread: vec![(0, e.to_string())],
                    ..Report::default()
                },
            };
            (file, report)
        })
        .collect();
    let loops: Vec<String> = reports
        .iter()
        .flat_map(|(file, r)| {
            r.refused().into_iter().map(move |l| {
                let what = match l.keyword {
                    "loop" => String::from("a `loop`"),
                    keyword => format!("a `{keyword}` loop"),
                };
                format!("{}:{}:{}: {what}", file.display(), l.line, l.column)
            })
        })
        .collect();
    let examples: Vec<String> = reports
        .iter()
        .flat_map(|(file, r)| {
            r.unread_examples.iter().map(move |(line, e)| {
                format!(
                    "{}:{line}: a Rust example that could not be read: {e}",
                    file.display()
                )
            })
        })
        .collect();
    let unread: Vec<String> = reports
        .iter()
        .flat_map(|(file, r)| {
            r.unread
                .iter()
                .map(move |(line, e)| format!("{}:{line}: not checked: {e}", file.display()))
        })
        .collect();
    let allowed: Vec<String> = reports
        .iter()
        .flat_map(|(file, r)| {
            r.allowed().into_iter().map(move |l| {
                let why = l.allowed.as_deref().unwrap_or_default();
                format!("{}:{}: `{}`: {why}", file.display(), l.line, l.keyword)
            })
        })
        .collect();
    if list_allowed {
        println!("{}", allowed.join("\n"));
    }
    if loops.is_empty() && examples.is_empty() && unread.is_empty() {
        println!(
            "machines-lint: {} files, no unmarked loops; {} marked as allowed (`--allowed` lists them)",
            reports.len(),
            allowed.len()
        );
        return ExitCode::SUCCESS;
    }
    let found = [&loops, &examples, &unread]
        .into_iter()
        .flat_map(|lines| lines.iter().cloned())
        .collect::<Vec<_>>();
    eprintln!("{}", found.join("\n"));
    let summary = [
        (!loops.is_empty()).then(|| {
            format!(
                "{}. Drive a machine over the stream instead; a loop that is necessary is \
                 marked `// allow(loop): <why>` on its line or the line above.",
                counted(loops.len(), "unmarked loop", "unmarked loops")
            )
        }),
        (!examples.is_empty()).then(|| {
            format!(
                "{} could not be read, so {} not checked. Fix the code, or tag the fence: \
                 `text` for what is not Rust, `ignore` or `compile_fail` for what is not meant \
                 to compile.",
                counted(examples.len(), "example", "examples"),
                if examples.len() == 1 {
                    "it was"
                } else {
                    "they were"
                }
            )
        }),
        (!unread.is_empty()).then(|| {
            format!(
                "{} could not be read, so not checked.",
                counted(unread.len(), "file", "files")
            )
        }),
    ];
    summary
        .into_iter()
        .flatten()
        .for_each(|line| eprintln!("machines-lint: {line}"));
    ExitCode::FAILURE
}

/// `n` and the noun for it.
fn counted(n: usize, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
}

/// The path with links and `..` resolved, or as given if it does not exist.
fn canonical(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// The nearest directory above `file` with a `Cargo.toml`: its crate's root.
fn crate_root(file: &Path) -> Option<PathBuf> {
    canonical(file)
        .ancestors()
        .skip(1)
        .find(|dir| dir.join("Cargo.toml").is_file())
        .map(Path::to_path_buf)
}

/// The Markdown files that a `.rs` file includes as docs: one among `files`, or one in the
/// crate of a Markdown file among them. A file that cannot be read here is reported when it
/// is checked, if it is among `files`.
fn included_as_docs(files: &[PathBuf]) -> BTreeSet<PathBuf> {
    let is = |p: &Path, ext: &str| p.extension().is_some_and(|e| e == ext);
    let crates: BTreeSet<PathBuf> = files
        .iter()
        .filter(|f| is(f, "md"))
        .filter_map(|f| crate_root(f))
        .collect();
    let in_crates = crates
        .iter()
        .flat_map(|root| walk(root).unwrap_or_default());
    let sources: BTreeSet<PathBuf> = files
        .iter()
        .cloned()
        .chain(in_crates)
        .filter(|f| is(f, "rs"))
        .map(|f| canonical(&f))
        .collect();
    sources
        .iter()
        .flat_map(|rs| {
            let text = std::fs::read_to_string(rs).unwrap_or_default();
            doc_includes(&text).into_iter().filter_map(move |inc| {
                let path = match inc {
                    Include::Relative(p) => rs.parent()?.join(p),
                    Include::Manifest(p) => crate_root(rs)?.join(p),
                };
                Some(canonical(&path))
            })
        })
        .collect()
}

/// The Rust and Markdown files under `path`, in order; a file named outright is read
/// whatever its extension.
fn walk(path: &Path) -> std::io::Result<Vec<PathBuf>> {
    if !path.is_dir() {
        return Ok(vec![path.to_path_buf()]);
    }
    let mut entries = std::fs::read_dir(path)?
        .map(|e| e.map(|e| e.path()))
        .collect::<std::io::Result<Vec<_>>>()?;
    entries.sort();
    let skipped = |p: &Path| {
        p.file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n == "target" || n.starts_with('.'))
    };
    let wanted = |p: &Path| p.is_dir() || p.extension().is_some_and(|e| e == "rs" || e == "md");
    entries
        .into_iter()
        .filter(|p| !skipped(p) && wanted(p))
        .map(|p| walk(&p))
        .collect::<std::io::Result<Vec<_>>>()
        .map(|found| found.concat())
}
