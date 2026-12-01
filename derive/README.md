# machines-derive

This crate holds the derive macros of the [`machines`](https://crates.io/crates/machines)
crate: `#[derive(Recursive)]`, `#[recursive_family]`, `#[derive(Wysiwyg)]` and
`#[derive(Finite)]`. Rust requires a procedural macro to be its own crate.

Do not depend on this crate directly. Depend on `machines` with the `derive` feature,
and name the macros through it:

```toml
[dependencies]
machines = { version = "0.4", features = ["derive"] }
```

The macros are at the root of `machines`, for example `use machines::Recursive;`.

The generated code names `::machines`, so it compiles only in a crate that depends on
`machines`.

The source, the examples and the documentation are in the repository:
<https://github.com/Lambda-Logan/machines>.
