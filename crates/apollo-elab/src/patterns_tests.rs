use apollo_syntax::Span;

use crate::{ElabError, Target, check_source, check_source_all};

const LIST: &str = "enum List(0 A: Type 0) { Nil, Cons(ω h: A, ω t: List(A)) }\n";

fn error(src: &str) -> String {
    check_source(src)
        .err()
        .map_or_else(String::new, |e| e.to_string())
}

#[test]
fn compiles_nested_catch_all_pair_and_or_patterns() {
    let src = format!(
        "{LIST}struct Pt {{ ω x: Nat, ω y: Nat }}
enum Vec(0 A: Type 0) : (0 n: Nat) {{
    Nil : Vec(A, zero),
    Cons(0 m: Nat, ω head: A, ω tail: Vec(A, m)) : Vec(A, succ(m)),
}}
fn half(ω n: Nat) -> Nat {{ match n {{ zero => zero, succ(zero) => zero, succ(succ(k), ih) => succ(k) }} }}
fn small(ω n: Nat) -> Bool {{ match n {{ zero | succ(zero) => true, _ => false }} }}
fn second_or(0 A: Type 0, ω xs: List(A), ω d: A) -> A {{ match xs {{ List::Cons(_, List::Cons(y, _)) => y, _ => d }} }}
fn both(ω p: Sigma(1 _: Bool, Bool)) -> Bool {{ match p {{ (true, true) => true, (a, b) => false }} }}
fn pred(ω n: Nat) -> Nat {{ match n {{ succ(k) => k, m => m }} }}
fn second(0 A: Type 0, 0 n: Nat, ω v: Vec(A, succ(succ(n)))) -> A {{ match v {{ Vec::Cons(_, _, Vec::Cons(_, y, _)) => y }} }}
fn origin(ω p: Pt) -> Bool {{ match p {{ Pt {{ x: zero, y: zero }} => true, Pt {{ x, y: succ(_) }} => false, _ => false }} }}
fn firsts(ω xs: List(Nat)) -> Nat {{ match xs {{ List::Cons(x, List::Nil) | List::Cons(x, List::Cons(_, _)) => x, List::Nil => zero }} }}
fn deep(ω n: Nat) -> Nat {{ match n {{ succ(succ(k, ih2), ih1) => ih2, _ => zero }} }}
fn typed(ω n: Nat) -> Nat {{ match n as |x| Nat {{ zero => zero, succ(zero) => zero, succ(succ(k)) => k }} }}
fn nested_pair(ω p: Sigma(1 _: Sigma(1 _: Nat, Nat), Bool)) -> Nat {{ match p {{ ((a, zero), true) => a, ((_, b), _) => b }} }}
fn grouped(ω n: Nat) -> Nat {{ match n {{ (zero) => zero, succ(_) => zero }} }}"
    );
    let checked = check_source(&src);
    assert!(checked.is_ok(), "{:?}", checked.err());
    assert_eq!(checked.map_or(0, |m| m.decls.len()), 12);
}

#[test]
fn reports_witnesses_unreachable_arms_and_bad_patterns() {
    let cases = [
        (
            "fn f(ω n: Nat) -> Nat { match n { zero => zero, succ(zero) => zero } }",
            "missing pattern 'succ(succ(_))'",
        ),
        (
            "fn f(ω n: Nat) -> Nat { match n { _ => zero, zero => zero } }",
            "unreachable match arm",
        ),
        (
            "fn f(ω n: Nat) -> Nat { match n { zero | succ(x) => zero } }",
            "must bind the same names",
        ),
        (
            "fn f(ω p: Sigma(1 _: Bool, Bool)) -> Nat { match p { (true, _) => zero } }",
            "missing pattern '(false, _)'",
        ),
        (
            "fn f(ω p: Sigma(1 _: Bool, Bool)) -> Nat { match p { (a, b) => zero, zero => zero } }",
            "pattern does not match the type of the scrutinee",
        ),
        (
            "fn f(ω b: Bool) -> Nat { match b { Foo::A(x) => zero, _ => zero } }",
            "unknown identifier 'Foo'",
        ),
        (
            "fn f(ω u: Unit) -> Nat { match u { _ => zero, () => zero } }",
            "unreachable match arm",
        ),
    ];
    for (src, needle) in cases {
        let err = error(src);
        assert!(err.contains(needle), "{src}: {err}");
    }
    let data_cases = [
        (
            "fn f(ω l: List(Nat)) -> Nat { match l { List::Cons(succ(x), List::Nil) => x, List::Nil => zero } }",
            "missing pattern 'List::Cons(zero, _)'",
        ),
        (
            "fn f(ω l: List(Nat)) -> Nat { match l { List::Cons(h, t, ih, extra) => zero, _ => zero } }",
            "expected 2 or 3 binders, got 4",
        ),
        (
            "fn f(ω l: List(Nat)) -> Nat { match l { List::Cons(h, t, succ(x)) => zero, _ => zero } }",
            "must be a name",
        ),
        (
            "fn f(ω l: List(Nat)) -> Nat { match l { List::Cons(_, List::Cons(x, _)) => x } }",
            "missing pattern 'List::Nil'",
        ),
    ];
    for (body, needle) in data_cases {
        let err = error(&format!("{LIST}{body}"));
        assert!(err.contains(needle), "{body}: {err}");
    }
    let pt = "struct Pt { ω x: Nat, ω y: Nat }\n";
    for (body, needle) in [
        (
            "fn f(ω p: Pt) -> Nat { match p { Pt { x: zero } => zero, _ => zero } }",
            "missing field 'y' in pattern for 'Pt'",
        ),
        (
            "fn f(ω p: Pt) -> Nat { match p { Pt { x: zero, x: zero, y } => zero, _ => zero } }",
            "duplicate field 'x' in pattern for 'Pt'",
        ),
        (
            "fn f(ω p: Pt) -> Nat { match p { Pt { x: zero, y, z } => zero, _ => zero } }",
            "'Pt' has no field 'z'",
        ),
    ] {
        let err = error(&format!("{pt}{body}"));
        assert!(err.contains(needle), "{body}: {err}");
    }
    let hit = "enum S { B, L(<i>) = S::B .. S::B }\nfn f(ω s: S) -> Unit { match s { S::L(succ(i)) => (), _ => () } }";
    assert!(error(hit).contains("must be a name"));
}

#[test]
fn resolves_pattern_variables_to_their_binders() {
    let src = "fn pred(ω n: Nat) -> Nat { match n { succ(succ(k)) => k, m => m } }";
    let report = check_source_all(src);
    assert!(report.is_ok(), "{:?}", report.errors());
    let facts = &report.items[0].facts;
    let locals: Vec<(String, String)> = facts
        .resolutions
        .iter()
        .filter_map(|r| match &r.target {
            Target::Local { name, binder_span } => Some((
                src[r.use_span.start..r.use_span.end].to_owned(),
                format!(
                    "{name}@{}",
                    src[binder_span.start..binder_span.end].to_owned()
                ),
            )),
            _ => None,
        })
        .collect();
    let k_use = src.rfind("=> k").map_or(0, |i| i + 3);
    assert!(
        locals.contains(&("k".to_owned(), "k@k".to_owned())),
        "{locals:?}"
    );
    assert!(
        locals.contains(&("m".to_owned(), "m@m".to_owned())),
        "{locals:?}"
    );
    assert!(locals.iter().all(|(_, target)| !target.starts_with('#')));
    assert!(
        facts
            .resolutions
            .iter()
            .any(|r| r.use_span == Span::new(k_use, k_use + 1))
    );
    assert!(
        facts
            .goals
            .iter()
            .all(|g| g.locals.iter().all(|l| !l.name.starts_with('#')))
    );
    assert!(facts.usages.iter().all(|u| !u.name.starts_with('#')));
    let shadow =
        "fn f(ω n: Nat) -> Nat { match n { succ(k) => { let ω k: Nat = zero; k }, m => m } }";
    assert!(check_source(shadow).is_ok());
    let missing = check_source("fn f(ω n: Nat) -> Nat { match n { succ(k) => k } }");
    assert!(
        matches!(missing, Err(ElabError::InvalidMatch { message, .. }) if message.contains("'zero'"))
    );
}

#[test]
fn prefers_the_newest_binding_and_covers_every_pattern_key() {
    let cases = [
        "fn g(ω k: Bool, ω n: Nat) -> Nat { match n { succ(k) => k, _ => zero } }",
        "fn h(ω k: Bool, ω n: Nat) -> Bool { match n { succ(k) => { let ω k: Bool = true; k }, _ => k } }",
        "fn u(ω p: Sigma(1 _: Unit, Bool)) -> Bool { match p { ((), false) => true, ((), true) => false } }",
        "enum S { B, L(<i>) = S::B .. S::B }\nfn s(ω x: S) -> Unit { match x { S::L(i) => (), _ => () } }",
        "fn m(ω b: Bool, ω n: Nat) -> Nat { (match b as |x| (ω _: Nat) -> Nat { true => |ω y| y, _ => |ω y| zero })(n) }",
    ];
    for src in cases {
        let checked = check_source(src);
        assert!(checked.is_ok(), "{src}: {:?}", checked.err());
    }
}
