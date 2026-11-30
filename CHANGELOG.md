# Changelog

## 0.4.0

Renamed the crate from `affine-cat` to `machines`.

This is the first release under the name `machines`, and it is numbered 0.4.0.
There is no 0.1.0, 0.2.0 or 0.3.0 of `machines`. Those three versions were
published as `affine-cat`, and the numbering continues that sequence rather than
restarting it. A reader comparing the two crates can then see which came first.
`affine-cat` 0.3.0 stays on crates.io as a record of the earlier name.

- `affine-cat-derive` is now `machines-derive`, and `affine-cat-plan` is now
  `machines-plan`.
- The `ztd` crate is now the `mtd` module of this crate: `ztd::collections` is
  `machines::mtd::collections`. `ztd` was separate so that an application could
  depend on std's paths alone. A module serves the same purpose. A reader can
  alias it with `use machines::mtd as mtd;`.
- The `ztd-lint` crate is now the `machines-lint` binary of this crate, behind
  the `lint` feature. Run it with
  `cargo run --features lint --bin machines-lint -- <path>`.
- The traits of the `machines` module are re-exported at the crate root, so
  application code writes `machines::Machine` rather than
  `machines::machines::Machine`. The structs stay in the module.
- `mtd` does not re-export the derive macros. `machines-derive` depends on this
  crate for `cata::{run, Recursor}`, so this crate cannot depend on it in turn.
  Add `machines-derive` to your own manifest.
- `clippy.toml` moved from `ztd/clippy.toml` to the repository root, so
  `CLIPPY_CONF_DIR` is now `.`.
- The published package no longer carries the proof corpus or the design and
  research notes. They stay in the repository. The package holds 50 files, down
  from 115.
- The six crate conversions that tested the library are no longer in this
  repository. `README.md` records their test counts.

### Documentation

Every document now follows `docs/style.md`, a writing standard based on
ASD-STE100. Each concept states what a reader does, and then states the algebra
with its proof. No proof citation was removed.

Corrections to documents that stated something false:

- Three lint messages named an `unsafe` block that does not exist.
  `iter::unfold` and `iter::forever` are safe functions.
- `examples/calc.rs` called `#[derive(Recursive)]` a future addition. It ships.
- `examples/walls.rs` promised four limits and ran three and a repeat.
- `examples/arena.rs` called a 46-line driver ten lines.
- `src/cata.rs` published benchmark figures that its own text said were never
  re-run after the signature changed.
- The documented command for the loop finder named a crate that no longer
  exists.
