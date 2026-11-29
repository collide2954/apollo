# Pattern Matching

This document describes nested patterns in Apollo.
A `match` arm can look inside more than one level of a value.
The elaborator changes nested arms into the eliminators of the kernel, so the kernel does not change.

## Pattern Forms

Apollo accepts these patterns:

| Pattern | Example | Meaning |
| --- | --- | --- |
| Constructor | `List::Cons(h, t)` | A constructor with a pattern for each field. |
| Nested constructor | `succ(succ(k))` | A constructor inside a field of another constructor. |
| Structure | `Point { x: zero, y }` | A structure with a pattern for each field. |
| Variable | `n` | Any value. The name refers to that value in the arm. |
| Wildcard | `_` | Any value, with no name. |
| Pair | `(a, b)` | A `Sigma` value with a pattern for each component. |
| Literal | `zero`, `true`, `false`, `()` | One fixed value. |

Join alternatives with a bar, for example `zero | succ(zero)`.
Each alternative must bind the same names.
A variable or a wildcard as a full arm matches each remaining case.

```apollo
fn is_small(ω n: Nat) -> Bool {
    match n {
        zero | succ(zero) => true,
        _ => false,
    }
}
```

## Order and Coverage

Apollo tries the arms from top to bottom.
The first arm that matches gives the result.

When no arm matches a value, Apollo reports the error and shows an example of a missing value.
For example, a `match` with only the arms `zero` and `succ(zero)` gives `missing pattern 'succ(succ(_))'`.

When an arm can never match, Apollo reports `unreachable match arm`.
For example, an arm after a wildcard arm is unreachable.

## Indexed Families

Nested patterns work with indexed families.
The elaborator fills each impossible arm at each level, so you write only the arms that can occur.

```apollo
fn second(0 A: Type 0, 0 n: Nat, ω v: Vec(A, succ(succ(n)))) -> A {
    match v {
        Vec::Cons(_, _, Vec::Cons(_, y, _)) => y,
    }
}
```

The extracted Rust has an `unreachable!()` arm for each impossible case.

## Induction Hypotheses

A constructor pattern can name one induction hypothesis for each recursive field, as in a flat `match`.
Write the names after the fields, for example `succ(k, ih)` or `List::Cons(h, t, ih)`.

Each nested level is its own eliminator.
Thus a nested name, for example `ih2` in `succ(succ(k, ih2), ih1)`, refers to the recursion of the inner level.
To use the recursion of the outer level, name the outer hypothesis.

## Compilation

The elaborator compiles the arms as a pattern matrix.
It splits the first column that holds a constructor in the first arm.
Each split makes a flat `match` with fresh names for the fields.
A variable pattern becomes a reference to the value that it names, so it adds no binder.
A pair pattern uses the projections `.0` and `.1`.

## Limits

- A pair pattern uses projections, so the pair must have the multiplicity `0` or `ω`.
- A wildcard arm copies its body into each case that it covers, so the extracted Rust can repeat the body.
- A nested pattern does not refine an index that the outer pattern does not mention.
