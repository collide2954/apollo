# Apollo

Apollo is an interactive theorem prover and verified systems language in Rust.
Apollo uses Quantitative Cartesian Cubical Type Theory.
Apollo compiles verified programs to clean Rust code with proof erasure.
Apollo supports macOS, Linux, and Windows.

## Design Goals

- **Trusted Kernel**: A small kernel checks proofs with zero external dependencies.
- **Quantitative Cubical Logic**: Multiplicities erase proof terms and track ownership.
- **Built-In Automation**: An internal e-graph and linear arithmetic solver constructs kernel-checked proofs.
- **Fast Proof Search**: Transactional proof states test candidate tactics in memory in parallel.
- **Incremental Builds**: A query database checks only changed modules and definitions.
- **Systems Extraction**: The compiler emits readable Rust code for native targets and WebAssembly.
- **Unified Tooling**: One command-line interface manages projects, checks, formatting, tests, and search.

## Workspace Layout

- `crates/apollo-kernel`: Checks terms, types, multiplicities, and cubical operations.
- `crates/apollo-syntax`: Lexes and parses source files into syntax trees.
- `crates/apollo-elab`: Elaborates surface syntax, unifies terms, and runs tactics.
- `crates/apollo-query`: Gives incremental checks, goals, types, links, and type search to editors.
- `crates/apollo-auto`: Runs e-graph congruence and linear arithmetic proof automation.
- `crates/apollo-codegen`: Erases proofs and emits Rust source code.
- `crates/apollo-lsp`: Serves editor and machine-readable proof interfaces.
- `crates/apollo-cli`: Gives the `apollo` binary.
- `crates/apollo-wasm`: Compiles the checker and Rust extractor to WebAssembly with zero unsafe code.
- `xtask`: Runs cross-platform quality checks and documentation checks.

## Usage

Run the typechecker on the example prelude:

```bash
cargo run -p apollo-cli -- check examples/prelude.ap
```

Extract verified `#![no_std]` Rust code from the data type example:

```bash
cargo run -p apollo-cli -- build examples/data.ap
```

You can also build `examples/patterns.ap`, `examples/vectors.ap`, `examples/auto.ap`, `examples/hits.ap`, `examples/univalence.ap`, `examples/arithmetic.ap`, and `examples/extractable.ap`.

Prove a goal with the built-in `auto` tactic:

```apollo
theorem add_comm(0 a: Nat, 0 b: Nat) -> Path(_ => Nat, a + b, b + a) {
    auto
}
```

Refer to `docs/proof-automation.md` for the decision procedure and its limits.

Declare a length-indexed vector and match on it without a motive:

```apollo
enum Vec(0 A: Type 0) : (0 n: Nat) {
    Nil : Vec(A, zero),
    Cons(0 m: Nat, ω head: A, ω tail: Vec(A, m)) : Vec(A, succ(m)),
}

fn head(0 A: Type 0, 0 n: Nat, ω v: Vec(A, succ(n))) -> A {
    match v {
        Vec::Cons(_, h, _) => h,
    }
}
```

The `Nil` arm cannot occur, so you can leave it out.
Refer to `docs/indexed-families.md` for holes, generalization, and extraction.

Match more than one level at a time with nested patterns:

```apollo
fn is_small(ω n: Nat) -> Bool {
    match n {
        zero | succ(zero) => true,
        _ => false,
    }
}
```

Refer to `docs/pattern-matching.md` for coverage, alternatives, and pair patterns.

Write `?` or `?name` to mark an unfinished part of a declaration:

```apollo
fn double(1 n: Nat) -> Nat {
    match n {
        zero => zero,
        succ(k, ih) => ?step,
    }
}
```

`apollo check` shows each error in a file, and the goal at each hole goes to the editor interface in `apollo-query`.
Refer to `docs/tooling.md` for goals, item facts, incremental checks, and type search.

## Documentation

All project documentation obeys ASD-STE100.
Refer to `docs/glossary.md` for approved Technical Names.

## License

Apollo uses the [Apache License, Version 2.0](LICENSE).
