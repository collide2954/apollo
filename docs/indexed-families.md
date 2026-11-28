# Indexed Families

This document describes indexed inductive families in Apollo.
An indexed family is an `enum` whose type arguments can change from constructor to constructor.
The standard example is a list that carries its length in its type.

## Declaration

Write the indices after a colon.
Each variant then states its result type.

```apollo
enum Vec(0 A: Type 0) : (0 n: Nat) {
    Nil : Vec(A, zero),
    Cons(0 m: Nat, ω head: A, ω tail: Vec(A, m)) : Vec(A, succ(m)),
}
```

The parameter `A` stays the same in each constructor.
The index `n` can change.
`Nil` makes a `Vec(A, zero)` and `Cons` makes a `Vec(A, succ(m))`.

Each index must have multiplicity `0`.
An index can have any type, for example `Nat`, `Bool`, or a user `enum`.
Indexed families cannot have path constructors.
To give a universe level, write `: (0 n: Nat) -> Type 1`.

## Kernel Rules

The kernel stores the index telescope in `InductiveDecl::indices`.
Each constructor stores its result indices in `CtorDecl::indices`.
A recursive field can use any indices, but the indices must not mention the type itself.

The eliminator motive binds the indices and then the scrutinee.
The kernel types each branch with the motive at the constructor indices.
The kernel types each induction hypothesis with the motive at the indices of the recursive field.

A branch is dead when its constructor indices clash with the scrutinee indices.
Two indices clash when they start with different constructors at the same position, for example `zero` and `succ(m)`.
The kernel does not compare constructors of a higher inductive type, because a path can join them.
The kernel checks a dead branch in erased mode and leaves it out of the usage join.
Thus a linear variable can stay linear when the elaborator fills an impossible arm.

The kernel scales the usage of a branch by `ω` only when the branch uses an induction hypothesis.
A branch that does not use an induction hypothesis runs at most one time.

## Constructor Holes

Write `_` for an erased constructor field.
The elaborator finds the value from the expected type or from the types of the other arguments.

```apollo
fn pair(0 A: Type 0, ω x: A, ω y: A) -> Vec(A, succ(succ(zero))) {
    Vec::Cons(_, x, Vec::Cons(_, y, Vec::Nil))
}
```

If the elaborator cannot find a value, Apollo reports `cannot infer the value of '_'`.
A runtime field cannot be a hole.

## Matching

A `match` on an indexed value needs no motive in most programs.
The elaborator builds a motive from the expected type.

- If an index is a variable, the motive puts the motive binder in place of that variable.
- If an index starts with a constructor, the motive does a case split on the index.
  The other constructors of the index type give `Unit`.
- Other indices stay constant.

If the motive gives `Unit` for a constructor, you can leave out that arm.
The elaborator fills the arm with `()`.

```apollo
fn head(0 A: Type 0, 0 n: Nat, ω v: Vec(A, succ(n))) -> A {
    match v {
        Vec::Cons(_, h, _) => h,
    }
}
```

The elaborator also generalizes local bindings whose types mention a generalized variable.
Each arm binds these locals again with their refined types, under the same names.
Thus `zip` needs no motive.

```apollo
fn zip(0 A: Type 0, 0 B: Type 0, 0 n: Nat, ω xs: Vec(A, n), ω ys: Vec(B, n))
    -> Vec(Sigma(1 _: A, B), n) {
    match xs {
        Vec::Nil => Vec::Nil,
        Vec::Cons(_, a, _, ih) => match ys {
            Vec::Cons(_, b, rest) => Vec::Cons(_, (a, b), ih(rest)),
        },
    }
}
```

To give a motive, write one binder for each index and one binder for the scrutinee.

```apollo
match v as |k, w| Vec(A, k) { ... }
```

## Limits

The elaborator does not unify a constructor index with a nested constant pattern.
For example, a scrutinee of type `Vec(A, succ(zero))` gives a `Cons` arm with a stuck motive.
Give an explicit motive in this case.
The elaborator does not generalize locals that you bind with `_`.

## Extraction

Code generation removes all indices.
`Vec(A, n)` becomes the Rust type `Vec<A>` with the variants `Nil` and `Cons(A, Box<Vec<A>>)`.
An arm that the elaborator filled with `()` becomes `unreachable!()`.
The kernel proved that this arm cannot run.
A recursive match that needs generalized locals gets those locals as helper parameters.
