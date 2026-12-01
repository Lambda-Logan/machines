# machines-plan

This crate holds the `plan!` macro of the [`machines`](https://crates.io/crates/machines)
crate. `plan!` compiles straight-line code with waits to a state machine whose state is
data. The `machines` crate re-exports it as `machines::nonblocking::experimental::plan`.
Rust requires a procedural macro to be its own crate.

Do not depend on this crate directly. Depend on `machines` with the `experimental`
feature, and name the macro through it:

```toml
[dependencies]
machines = { version = "0.4", features = ["experimental"] }
```

The generated code names `::machines`, so it compiles only in a crate that depends on
`machines`.

The `experimental` feature requires Rust 1.88. The `experimental` module and this macro
can change in any release.

The source, the examples and the documentation are in the repository:
<https://github.com/Lambda-Logan/machines>.
