use crate::check_source;

const VEC: &str = "
    enum Vec(0 A: Type 0) : (0 n: Nat) {
        Nil : Vec(A, zero),
        Cons(0 m: Nat, ω head: A, ω tail: Vec(A, m)) : Vec(A, succ(m)),
    }
";

fn check_with_vec(body: &str) -> Result<usize, String> {
    check_source(&format!("{VEC}{body}"))
        .map(|module| module.decls.len())
        .map_err(|err| err.to_string())
}

#[test]
fn elaborates_vector_programs_with_holes_absurd_arms_and_reverted_context() {
    let src = "
        fn head(0 A: Type 0, 0 n: Nat, ω v: Vec(A, succ(n))) -> A {
            match v { Vec::Cons(_, h, _) => h }
        }
        fn tail(0 A: Type 0, 0 n: Nat, ω v: Vec(A, succ(n))) -> Vec(A, n) {
            match v { Vec::Cons(_, _, t) => t }
        }
        fn drop_two(0 A: Type 0, 0 n: Nat, ω v: Vec(A, succ(succ(n)))) -> Vec(A, n) {
            match v { Vec::Cons(_, _, t) => match t { Vec::Cons(_, _, u) => u } }
        }
        fn append(0 A: Type 0, 0 n: Nat, 0 m: Nat, 1 xs: Vec(A, n), ω ys: Vec(A, m)) -> Vec(A, n + m) {
            match xs {
                Vec::Nil => ys,
                Vec::Cons(_, h, _, ih) => Vec::Cons(_, h, ih),
            }
        }
        fn replicate(0 A: Type 0, ω n: Nat, ω x: A) -> Vec(A, n) {
            match n as |k| Vec(A, k) {
                zero => Vec::Nil,
                succ(_, ih) => Vec::Cons(_, x, ih),
            }
        }
        fn count(0 A: Type 0, 0 n: Nat, 0 m: Nat, ω v: Vec(A, n + m)) -> Nat {
            match v {
                Vec::Nil => zero,
                Vec::Cons(_, _, _, ih) => succ(ih),
            }
        }
        fn zip(0 A: Type 0, 0 B: Type 0, 0 n: Nat, ω xs: Vec(A, n), ω ys: Vec(B, n))
            -> Vec(Sigma(1 _: A, B), n) {
            match xs {
                Vec::Nil => Vec::Nil,
                Vec::Cons(_, a, _, ih) => match ys {
                    Vec::Cons(_, b, rest) => Vec::Cons(_, (a, b), ih(rest)),
                },
            }
        }
        fn zip_by(0 A: Type 0, 0 B: Type 0, 0 n: Nat, ω xs: Vec(A, n), ω ys: Vec(B, n))
            -> Vec(Sigma(1 _: A, B), n) {
            (match xs as |k, w| (ω zs: Vec(B, k)) -> Vec(Sigma(1 _: A, B), k) {
                Vec::Nil => |ω zs| Vec::Nil,
                Vec::Cons(_, a, _, ih) => |ω zs| match zs {
                    Vec::Nil => (),
                    Vec::Cons(_, b, rest) => Vec::Cons(_, (a, b), ih(rest)),
                },
            })(ys)
        }
        fn pair(0 A: Type 0, ω x: A) -> A {
            head(A, succ(zero), Vec::Cons(_, x, Vec::Cons(_, x, Vec::Nil)))
        }
    ";
    assert_eq!(check_with_vec(src), Ok(9));
}

#[test]
fn generalizes_bool_and_data_indices_and_leaves_open_arms_required() {
    let src = "
        enum Flag : (0 b: Bool) { On : Flag(true), Off : Flag(false) }
        fn on_only(ω f: Flag(true)) -> Nat { match f { Flag::On => zero } }
        fn off_only(ω f: Flag(false)) -> Nat { match f { Flag::Off => zero } }

        enum Opt(0 A: Type 0) { None, Some(ω x: A) }
        enum Has : (0 o: Opt(Nat)) {
            No : Has(Opt::None(Nat)),
            Yes(0 k: Nat) : Has(Opt::Some(Nat, k)),
        }
        fn found(0 j: Nat, ω h: Has(Opt::Some(Nat, j))) -> Nat {
            match h { Has::Yes(_) => zero }
        }
        fn same(0 j: Nat, ω h: Has(Opt::Some(Nat, j)), ω g: Has(Opt::Some(Nat, j))) -> Has(Opt::Some(Nat, j)) {
            match h { Has::Yes(_) => g }
        }
    ";
    assert_eq!(
        check_source(src)
            .map(|m| m.decls.len())
            .map_err(|e| e.to_string()),
        Ok(4)
    );

    let open = "
        fn first(0 A: Type 0, 0 n: Nat, ω v: Vec(A, n)) -> Nat {
            match v { Vec::Cons(_, _, _) => zero }
        }
    ";
    assert!(check_with_vec(open).is_err_and(|e| e.contains("non-exhaustive")));
}

#[test]
fn keeps_scrutinee_unnamed_and_leaf_locals_out_of_generalization() {
    let vec_src = "
        fn nil_only(0 A: Type 0, ω v: Vec(A, zero)) -> Nat {
            match v { Vec::Nil => zero }
        }
        fn head1(0 A: Type 0, 0 n: Nat, 1 v: Vec(A, succ(n))) -> A {
            match v { Vec::Cons(_, h, _) => h }
        }
    ";
    assert_eq!(check_with_vec(vec_src), Ok(2));
    let src = "
        enum Single : (0 T: Type 0, 0 x: T) { Mk : Single(Nat, zero) }
        fn single(0 T: Type 0, 0 x: T, ω s: Single(T, x)) -> Single(T, x) {
            match s { Single::Mk => Single::Mk }
        }

        enum S1 { Base, Loop(<i>) = S1::Base .. S1::Base }
        enum P : (0 s: S1) { Mk : P(S1::Base) }
        fn base_only(ω p: P(S1::Base)) -> Nat { match p { P::Mk => zero } }

        enum LVec(0 A: Type 0) : (0 n: Nat) {
            LNil : LVec(A, zero),
            LCons(0 m: Nat, 1 head: A, 1 tail: LVec(A, m)) : LVec(A, succ(m)),
        }
        fn lzip(0 A: Type 0, 0 B: Type 0, 0 n: Nat, 1 xs: LVec(A, n), 1 ys: LVec(B, n))
            -> LVec(Sigma(1 _: A, B), n) {
            match xs {
                LVec::LNil => match ys { LVec::LNil => LVec::LNil },
                LVec::LCons(_, a, _, ih) => match ys {
                    LVec::LCons(_, b, rest) => LVec::LCons(_, (a, b), ih(rest)),
                },
            }
        }
    ";
    assert_eq!(
        check_source(src)
            .map(|m| m.decls.len())
            .map_err(|e| e.to_string()),
        Ok(3)
    );
}

#[test]
fn solves_holes_from_expected_types_constructors_and_scrutinee_arguments() {
    let src = "
        enum Tag : (0 n: Nat) { Mk(0 k: Nat) : Tag(k) }
        fn tag() -> Tag(zero) { Tag::Mk(_) }
        enum Step : (0 n: Nat) { Up(0 k: Nat) : Step(succ(k)) }
        fn step() -> Step(succ(succ(zero))) { Step::Up(_) }
        enum Opt(0 A: Type 0) { None, Some(ω x: A) }
        enum Has : (0 o: Opt(Nat)) { Yes(0 k: Nat) : Has(Opt::Some(Nat, k)) }
        fn has(0 j: Nat) -> Has(Opt::Some(Nat, j)) { Has::Yes(_) }
    ";
    assert_eq!(
        check_source(src)
            .map(|m| m.decls.len())
            .map_err(|e| e.to_string()),
        Ok(3)
    );
    let scrut = "
        fn count2(0 A: Type 0, 0 n: Nat, ω x: A, ω v: Vec(A, n + n)) -> Nat {
            match Vec::Cons(A, _, x, v) {
                Vec::Nil => zero,
                Vec::Cons(_, _, _) => succ(zero),
            }
        }
    ";
    assert_eq!(check_with_vec(scrut), Ok(1));
}

#[test]
fn reports_indexed_declaration_hole_and_motive_errors() {
    let cases = [
        ("enum W : (1 n: Nat) { Mk : W(zero) }", "must be erased"),
        ("enum W : (0 n: Nat) { Mk }", "must declare its result type"),
        ("enum W : (0 n: Nat) { Mk : Nat }", "must return 'W'"),
        (
            "enum W(0 A: Type 0) : (0 n: Nat) { Mk : W(Nat, zero) }",
            "must return 'W'",
        ),
        ("enum W { Mk : Nat }", "must return 'W'"),
        (
            "enum W : (0 n: Nat) { Mk(0 k: Nat) : W(zero) } fn f() -> W(zero) { W::Mk(_) }",
            "cannot infer",
        ),
        ("enum W : (0 n: Bool) { Mk : W(zero) }", "type mismatch"),
    ];
    for (src, needle) in cases {
        let res = check_source(src).map(|_| ()).map_err(|e| e.to_string());
        assert!(
            res.as_ref().is_err_and(|e| e.contains(needle)),
            "{src}: {res:?}"
        );
    }
    assert!(check_source("enum W { Mk : W } fn f() -> W { W::Mk }").is_ok());

    let vec_cases = [
        (
            "fn f(0 A: Type 0, ω x: A) -> Vec(A, succ(zero)) { Vec::Cons(_, _, Vec::Nil) }",
            "only erased",
        ),
        (
            "fn f(0 A: Type 0) -> Type 0 { Vec(A) }",
            "expects 2 arguments, got 1",
        ),
        (
            "fn f(0 A: Type 0, 0 n: Nat, ω v: Vec(A, n)) -> Nat { match v as |w| Nat { Vec::Nil => zero } }",
            "motive needs 2 binders, got 1",
        ),
        (
            "fn f(ω n: Nat) -> Nat { match n as |a, b| Nat { zero => zero, succ(p) => p } }",
            "motive needs 1 binder, got 2",
        ),
        (
            "fn f(0 A: Type 0, 0 n: Nat, ω v: Vec(A, n)) -> Nat { (match v { Vec::Nil => zero })(zero) }",
            "explicit motive",
        ),
        (
            "fn f(0 A: Type 0, 0 n: Nat, ω v: Vec(A, n)) -> Vec(A, n) { match v as |k, w| Vec(A, k) { Vec::Nil => Vec::Nil, Vec::Cons(_, h, t) => t } }",
            "type mismatch",
        ),
    ];
    for (src, needle) in vec_cases {
        let res = check_with_vec(src);
        assert!(
            res.as_ref().is_err_and(|e| e.contains(needle)),
            "{src}: {res:?}"
        );
    }
}
