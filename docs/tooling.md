# Editor Tooling

This document describes the tooling interface of Apollo.
Editors, Apollo Studio, and other tools use this interface to show errors, goals, types, and links in a source file.

## Holes

Write `?` or `?name` in any expression position.
Each hole becomes a goal with its expected type and its local variables.

```apollo
fn add(1 a: Nat, ω b: Nat) -> Nat {
    match a {
        zero => ?base,
        succ(k, ih) => ?step,
    }
}
```

The elaborator continues after a hole, so it finds all holes in a declaration.
A declaration with holes does not go to the kernel.
Apollo reports one error for each declaration with holes, for example `'add' has 2 unfilled holes`.

## Check Reports

The function `apollo_elab::check_source_all` checks each item of a module and returns a `CheckReport`.
When an item fails, the checker continues with the next item.
A later item that uses a failed item gets the error `depends on failed declaration`.
The module in the report contains only the items that passed the kernel check.

The `apollo check` and `apollo build` commands use this function.
They show each error and then a count, for example `2 errors in main.ap`.

## Item Facts

Each `ItemReport` contains the name, the kind, the spans, the error, and a `Facts` value.
The checker records these facts during elaboration:

| Fact | Content |
| --- | --- |
| `resolutions` | The binder, declaration, type, or constructor for each name. |
| `types` | The type of each expression, and the multiplicity of each local variable. |
| `goals` | Holes, `auto` goals, match arms, and the values of `_` fields. |
| `matches` | The motive, the scrutinee, the reverted locals, and the status of each arm. |
| `usages` | The declared and the actual multiplicity of each binder, and each use. |
| `auto_proofs` | The number of `auto` proofs that the kernel checks again. |

An arm has one of four statuses.
`Written` arms come from the source.
`Absurd` arms come from the source, but their motive is `Unit`.
`Omitted` arms come from the elaborator, because the arm cannot occur.
`Missing` arms make the match non-exhaustive.

The functions `pretty_term` and `pretty_decl_type` show core terms in surface syntax.
The function `term_node` gives the label and the children of a core term.
Each child records the number of binders that it adds.

## Query Interface

The `apollo-query` crate gives the editor interface.
The function `analyze` checks a source file one time.
A `Session` keeps a cache and checks each new version of a file.
Both give an `Analysis` value with these functions:

| Function | Result |
| --- | --- |
| `diagnostics` | Errors from the checker and warnings from Rust extraction. |
| `outline` | Each item with its status, signature, and constructors. |
| `goals`, `holes`, `goal_at` | The goals of the file, or the goal at an offset. |
| `type_at`, `usage_at`, `match_at` | The type, usage, or match at an offset. |
| `definition_at`, `references_at` | The binder of a name, or all uses of a name. |
| `trust` | The counts of checked items, failed items, holes, and `auto` proofs. |
| `stats` | The check time, the core term size, and the `auto` proofs of each item. |
| `normalize` | The normal form and the type of an expression in the scope of the file. |
| `search` | The declarations whose type matches a type query. |
| `rust` | The extracted Rust and the Rust range of each declaration. |

All offsets are byte offsets into the source text.
A span contains its start offset but not its end offset.

## Incremental Checks

A `Session` shares one term arena between versions of a file.
The cache stores each item report under the source text of the item.
Each report also stores the state of each name that the item uses.
The session uses a cached report only when the text and the state of each name stay the same.
Thus an edit checks the changed item again, and the items that use it.
The session moves the spans of a cached report when the item moves in the file.
A cached item keeps the check time from its last check, and `stats` marks it as reused.
When the arena grows past its limit, the session starts a new arena and clears the cache.

## Item Statistics

The `core_nodes` count gives the number of distinct core term nodes in the type and the body of an item.
For a data type, the count uses the parameter types, the index types, the field types, the constructor indices, and the path boundaries.
A reference to an earlier declaration counts as one node.
A failed item has zero nodes.

## Type Search

Write a query in the type syntax of Apollo, for example `(_: Nat) -> Nat`.
An unknown name in a query becomes a type variable, so `(_: A) -> Opt(A)` finds functions of that shape.
The search ignores multiplicities.
The leading erased `Type` parameters of a declaration act as pattern variables.
A pattern variable matches a variable or a closed term.
Thus the search does not find a match that needs an infinite type.

## Rust Map

The function `apollo_codegen::emit_module_with_map` returns the Rust text and one `EmittedItem` for each item.
An emitted item records its kind and its byte range in the Rust text.
Theorems and type-level functions have the kind `Erased` and no range.
`CodegenError::decl` gives the name of the declaration that failed extraction.

## Limits

- The elaborator evaluates types, so a type can show the body of a definition instead of its name.
- When a nested binder breaks its multiplicity, the usages of the outer parameters have no actual value.
- A hole elaborates to `()`, so the types next to a hole can be wrong.
- Type search does not unify a pattern variable with a term that contains other pattern variables.
