//! The tool run on small crates written to a temporary directory: which Markdown fences it
//! reads as Rust, and what it says.

use std::path::{Path, PathBuf};
use std::process::Command;

/// A crate in a fresh directory, with a `Cargo.toml` and `src/lib.rs`.
fn crate_with(name: &str, lib: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("machines-lint-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    write(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write(&dir, "src/lib.rs", lib);
    dir
}

/// Write `text` to `path` under `dir`.
fn write(dir: &Path, path: &str, text: &str) {
    let file = dir.join(path);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}

/// The tool's exit success, stdout and stderr, run on `path`.
fn lint(path: &Path) -> (bool, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_machines-lint"))
        .arg(path)
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

const PASTED: &str = "# Pain\n\nThe compiler said:\n\n```\nerror[E0382]: use of moved value\n  \
                      --> src/main.rs:4:9\n   |\n 3 |     for x in xs {\n```\n";

const UNTAGGED_LOOP: &str = "# Crate\n\n```\nloop { break }\n```\n";

#[test]
fn an_untagged_fence_in_a_markdown_file_no_one_includes_is_not_rust() {
    let dir = crate_with("plain", "//! A crate.\n");
    write(&dir, "PAIN.md", PASTED);
    let (ok, out, err) = lint(&dir);
    assert!(ok, "{err}");
    assert!(out.contains("no unmarked loops"), "{out}");
}

#[test]
fn an_untagged_fence_in_a_markdown_file_included_as_docs_is_rust() {
    let dir = crate_with("included", "#![doc = include_str!(\"../README.md\")]\n");
    write(&dir, "README.md", UNTAGGED_LOOP);
    write(&dir, "PAIN.md", PASTED);
    let (ok, _, err) = lint(&dir);
    assert!(!ok);
    assert!(err.contains("README.md:4:1: a `loop`"), "{err}");
    assert!(!err.contains("PAIN.md"), "{err}");
    assert!(err.contains("machines-lint: 1 unmarked loop."), "{err}");
}

#[test]
fn an_include_from_the_manifest_dir_is_found_when_the_markdown_is_named_alone() {
    let dir = crate_with(
        "manifest",
        "#[doc = include_str!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/docs/guide.md\"))]\n\
         pub mod guide {}\n",
    );
    write(&dir, "docs/guide.md", UNTAGGED_LOOP);
    let (ok, _, err) = lint(&dir.join("docs/guide.md"));
    assert!(!ok);
    assert!(err.contains("guide.md:4:1: a `loop`"), "{err}");
}

#[test]
fn an_example_that_cannot_be_read_is_not_counted_as_a_loop() {
    let dir = crate_with("unread", "//! A crate.\n");
    write(
        &dir,
        "NOTES.md",
        "```rust\nfn f( {\n```\n\n```rust\nlet x = ;\n```\n",
    );
    let (ok, _, err) = lint(&dir);
    assert!(!ok);
    assert!(
        err.contains("machines-lint: 2 examples could not be read"),
        "{err}"
    );
    assert!(!err.contains("loop"), "{err}");
}
