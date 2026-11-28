use apollo_kernel::{Multiplicity, TermArena};
use apollo_syntax::{Span, parse_module};

use crate::{
    ArmStatus, ArmTrace, Checked, CheckedModule, Checker, DepState, ElabError, GoalOrigin,
    ItemKind, ItemReport, Resolution, Target, check_source_all, pretty_decl_type, term_node,
};

fn text(src: &str, span: Span) -> &str {
    &src[span.start..span.end]
}

fn describe(src: &str, res: &Resolution) -> String {
    let used = text(src, res.use_span);
    match &res.target {
        Target::Decl(name) => format!("{used}=decl {name}"),
        Target::Data(name) => format!("{used}=data {name}"),
        Target::Ctor { data, ctor } => format!("{used}=ctor {data}::{ctor}"),
        Target::Local { name, binder_span } => {
            format!("{used}=local {name}@{}", text(src, *binder_span))
        }
    }
}

const WVEC: &str = "enum W(0 A: Type 0) : (0 n: Nat) {
    Nil : W(A, zero),
    Cons(0 m: Nat, ω head: A, 1 tail: W(A, m)) : W(A, succ(m)),
}
";

#[test]
fn reports_every_failed_declaration_and_skips_dependents() {
    let src = "fn bad(1 x: Nat) -> Nat { missing(x) }
fn uses_bad(1 x: Nat) -> Nat { bad(x) }
fn ok(1 x: Nat) -> Nat { x }
fn ok(1 x: Nat) -> Nat { x }
fn later(1 x: Nat) -> Nat { ok(x) }
enum E { A }
fn eh(1 e: E) -> E { e }";
    let report = check_source_all(src);
    let errors: Vec<String> = report.errors().iter().map(ToString::to_string).collect();
    assert_eq!(
        errors,
        [
            "unknown identifier 'missing'",
            "depends on failed declaration 'bad'",
            "duplicate declaration 'ok'"
        ]
    );
    assert!(!report.is_ok());
    let names: Vec<&str> = report
        .module
        .decls
        .iter()
        .map(|d| d.name.as_str())
        .collect();
    assert_eq!(names, ["ok", "later", "eh"]);
    assert_eq!(report.module.data_decls.len(), 1);
    assert!(matches!(&report.items[1].error,
        Some(ElabError::DependsOnFailed { name, span }) if name == "bad" && text(src, *span) == "bad"));
    assert_eq!(
        report.items[1].deps[1],
        ("bad".to_owned(), DepState::Failed)
    );
    assert_eq!(
        report.items[0].deps[1],
        ("missing".to_owned(), DepState::Absent)
    );
    assert!(matches!(report.items[3].deps[0], (ref n, DepState::Decl { .. }) if n == "ok"));
    assert_eq!(report.items[2].deps, [("ok".to_owned(), DepState::Absent)]);
    assert!(report.items[3].checked.is_none());
    assert!(matches!(report.items[6].deps[1], (ref n, DepState::Data(_)) if n == "E"));

    let parse = check_source_all("fn");
    assert!(parse.parse_error.is_some() && parse.items.is_empty() && !parse.is_ok());
    assert!(matches!(parse.errors()[..], [ElabError::Parse(_)]));
    let good = check_source_all("fn f() -> Nat { zero }");
    assert!(good.is_ok() && good.errors().is_empty());
    assert!(!check_source_all("fn f() -> Nat { zero }\nfn g() -> Nat { h }").is_ok());
}

#[test]
fn records_declaration_spans_and_kinds() {
    let src = "fn f(1 n: Nat) -> Nat { n }
theorem t() -> Unit { () }
enum C { Red, Blue(1 n: Nat) }
struct P { 1 x: Nat }";
    let report = check_source_all(src);
    let kinds: Vec<ItemKind> = report.items.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds,
        [
            ItemKind::Fn,
            ItemKind::Theorem,
            ItemKind::Enum,
            ItemKind::Struct
        ]
    );
    let names: Vec<&str> = report
        .items
        .iter()
        .map(|i| text(src, i.name_span))
        .collect();
    assert_eq!(names, ["f", "t", "C", "P"]);
    assert_eq!(
        text(src, report.items[0].span),
        "fn f(1 n: Nat) -> Nat { n }"
    );
    let decl = &report.module.decls[0];
    assert_eq!(
        (decl.span, decl.name_span),
        (report.items[0].span, report.items[0].name_span)
    );
    let color = &report.module.data_decls[0];
    assert_eq!(text(src, color.span), "enum C { Red, Blue(1 n: Nat) }");
    assert_eq!(text(src, color.name_span), "C");
    assert_eq!(text(src, color.ctors[1].span), "Blue(1 n: Nat)");
    assert_eq!(text(src, color.ctors[1].name_span), "Blue");
    let point = &report.module.data_decls[1];
    assert_eq!(point.ctors[0].span, point.span);
    assert_eq!(text(src, point.ctors[0].name_span), "P");
    assert!(matches!(&report.items[2].checked, Some(Checked::Data(d)) if d.name == "C"));
    assert!(matches!(&report.items[1].checked, Some(Checked::Decl(d)) if d.name == "t"));
}

#[test]
fn resolves_names_to_binders_globals_data_and_constructors() {
    let src = "enum L(0 A: Type 0) { N, C(ω h: Nat, 1 t: L(A)) }
struct P { 1 x: Nat }
fn id(1 n: Nat) -> Nat { n }
fn f(1 l: L(Nat)) -> Nat { match l { L::N => id(zero), L::C(h, t, ih) => ih } }
fn g(1 p: P) -> P { match p { P { x } => P { x: x } } }
fn mk() -> L(Nat) { L::C(zero, L::N) }
fn d(1 b: Bool) -> Nat { match b as |q| Nat { true => zero, false => zero } }
theorem r(0 n: Nat) -> Path(_ => Nat, n, n) { <i> n }";
    let report = check_source_all(src);
    assert!(report.is_ok(), "{:?}", report.errors());
    let all = |idx: usize| -> Vec<String> {
        report.items[idx]
            .facts
            .resolutions
            .iter()
            .map(|r| describe(src, r))
            .collect()
    };
    assert_eq!(all(0), ["L=data L", "A=local A@A"]);
    assert_eq!(
        all(3),
        [
            "L=data L",
            "l=local l@l",
            "L::N=ctor L::N",
            "L::C=ctor L::C",
            "id=decl id",
            "ih=local ih@ih"
        ]
    );
    assert_eq!(
        all(4),
        [
            "P=data P",
            "P=data P",
            "p=local p@p",
            "P=data P",
            "P=data P",
            "x=local x@x"
        ]
    );
    assert_eq!(all(5), ["L=data L", "L::C=ctor L::C", "L::N=ctor L::N"]);
    assert_eq!(all(6), ["b=local b@b"]);
    assert_eq!(all(7), ["n=local n@n", "n=local n@n", "n=local n@n"]);
    let deps: Vec<&str> = report.items[3]
        .deps
        .iter()
        .map(|(n, _)| n.as_str())
        .collect();
    assert_eq!(deps, ["f", "L", "id"]);
}

#[test]
fn records_types_with_local_multiplicities() {
    let src = format!(
        "{WVEC}fn add(1 a: Nat, ω b: Nat) -> Nat {{ match a {{ zero => b, succ(k, ih) => succ(ih) }} }}
fn mk(0 A: Type 0, ω a: A) -> W(A, succ(zero)) {{ W::Cons(_, a, W::Nil) }}
fn lam() -> (1 _: Nat) -> Nat {{ |1 y| {{ let 1 z: Nat = y; z }} }}"
    );
    let report = check_source_all(&src);
    assert!(report.is_ok(), "{:?}", report.errors());
    let types = |idx: usize| -> Vec<String> {
        report.items[idx]
            .facts
            .types
            .iter()
            .map(|t| {
                let mult = t.mult.map_or_else(String::new, |m| format!(" @{m}"));
                format!("{} : {}{mult}", text(&src, t.span), t.ty)
            })
            .collect()
    };
    let add = types(1);
    assert!(add.contains(&"a : Nat @1".to_owned()));
    assert!(add.contains(&"b : Nat @ω".to_owned()));
    assert!(add.contains(&"match a { zero => b, succ(k, ih) => succ(ih) } : Nat".to_owned()));
    let mk = types(2);
    assert!(mk.contains(&"W::Cons(_, a, W::Nil) : W(A, succ(zero))".to_owned()));
    assert!(mk.contains(&"W::Nil : W(A, zero)".to_owned()));
    assert!(mk.contains(&"Type 0 : Type 1".to_owned()));
    let lam = types(3);
    assert!(lam.contains(&"|1 y| { let 1 z: Nat = y; z } : (1 _: Nat) -> Nat".to_owned()));
    assert!(lam.contains(&"{ let 1 z: Nat = y; z } : Nat".to_owned()));
    assert!(lam.contains(&"z : Nat @1".to_owned()));
    let plain = crate::check_source("fn f(1 n: Nat) -> Nat { n }");
    assert!(plain.is_ok());
}

#[test]
fn collects_goals_from_holes_auto_arms_and_inferred_fields() {
    let src = format!(
        "{WVEC}fn add(1 a: Nat, ω b: Nat) -> Nat {{ match a {{ zero => b, succ(k, ih) => succ(ih) }} }}
fn holey(1 x: Nat, 0 A: Type 0) -> Nat {{ add(?, ?goal) }}
theorem two(0 a: Nat) -> Path(_ => Nat, a + succ(zero), succ(a)) {{ auto }}
fn mk(0 A: Type 0, ω a: A) -> W(A, succ(zero)) {{ W::Cons(_, a, W::Nil) }}
fn hd(0 A: Type 0, 0 n: Nat, 1 v: W(A, succ(n))) -> A {{ match v {{ W::Cons(_, h, t) => ? }} }}
enum H {{ Mk(1 x: ?) }}"
    );
    let report = check_source_all(&src);
    let goals = |idx: usize| -> Vec<String> {
        report.items[idx]
            .facts
            .goals
            .iter()
            .map(|g| {
                let locals: Vec<String> = g
                    .locals
                    .iter()
                    .map(|l| format!("{} {}: {}", l.mult, l.name, l.ty))
                    .collect();
                format!(
                    "{} {:?} {:?} [{}] {:?}",
                    text(&src, g.span),
                    g.origin,
                    g.expected,
                    locals.join(", "),
                    g.solution
                )
            })
            .collect()
    };
    assert_eq!(
        goals(1),
        [
            "b Arm(\"zero\") Some(\"Nat\") [1 a: Nat, ω b: Nat] None",
            "succ(ih) Arm(\"succ\") Some(\"Nat\") [1 a: Nat, ω b: Nat, ω k: Nat, ω ih: Nat] None"
        ]
    );
    assert_eq!(
        goals(2),
        [
            "? Hole(None) Some(\"Nat\") [1 x: Nat, 0 A: Type 0] None",
            "?goal Hole(Some(\"goal\")) Some(\"Nat\") [1 x: Nat, 0 A: Type 0] None"
        ]
    );
    assert!(matches!(&report.items[2].error,
        Some(ElabError::UnfilledHoles { decl, count: 2, span }) if decl == "holey" && text(&src, *span) == "?"));
    assert_eq!(
        goals(3),
        ["auto Auto Some(\"Path(_ => Nat, a + succ(zero), succ(a))\") [0 a: Nat] None"]
    );
    assert_eq!(report.items[3].facts.auto_proofs, 1);
    assert_eq!(report.items[1].facts.auto_proofs, 0);
    assert_eq!(
        goals(4),
        ["_ Inferred None [0 A: Type 0, ω a: A] Some(\"zero\")"]
    );
    assert_eq!(
        goals(5),
        [
            "? Arm(\"Cons\") Some(\"A\") [0 A: Type 0, 0 n: Nat, 1 v: W(A, succ(n)), ω h: A, 1 t: W(A, _)] None",
            "? Hole(None) Some(\"A\") [0 A: Type 0, 0 n: Nat, 1 v: W(A, succ(n)), ω h: A, 1 t: W(A, _)] None"
        ]
    );
    assert!(matches!(&report.items[6].error,
        Some(ElabError::UnfilledHoles { decl, count: 1, .. }) if decl == "H"));
    assert!(matches!(report.items[6].facts.goals[..], [ref g] if g.expected.is_none()));
    assert!(report.module.data_decls.iter().all(|d| d.name != "H"));
    assert!(matches!(
        crate::check_source("fn f() -> Nat { ? }"),
        Err(ElabError::UnfilledHoles { .. })
    ));
}

#[test]
fn traces_matches_with_motives_arm_statuses_and_generalized_locals() {
    let src = format!(
        "{WVEC}enum Opt(0 A: Type 0) {{ None, Some(1 v: A) }}
fn hd(0 A: Type 0, 0 n: Nat, 1 v: W(A, succ(n))) -> A {{ match v {{ W::Cons(_, h, t) => h }} }}
fn hd2(0 A: Type 0, 0 n: Nat, 1 v: W(A, succ(n))) -> A {{ match v {{ W::Nil => (), W::Cons(_, h, t) => h }} }}
fn miss(1 o: Opt(Nat)) -> Nat {{ match o {{ Opt::None => zero }} }}
fn tl(0 A: Type 0, 0 n: Nat, 1 v: W(A, succ(n)), ω d: W(A, n)) -> W(A, n) {{ match v {{ W::Cons(_, h, t) => t }} }}
fn ex(1 b: Bool) -> Nat {{ match b as |q| Nat {{ true => zero, false => zero }} }}
fn un(1 u: Unit) -> Nat {{ match u {{ () => zero }} }}
fn vd(0 A: Type 0, 1 v: Void) -> A {{ match v {{}} }}
fn nt(1 n: Nat) -> Nat {{ match n {{ zero => zero, succ(k, ih) => ih }} }}
fn wx(0 A: Type 0, 0 n: Nat, 1 v: W(A, n)) -> Nat {{ match v as |k, w| Nat {{ W::Nil => zero, W::Cons(_, h, t) => zero }} }}"
    );
    let report = check_source_all(&src);
    let trace = |idx: usize| report.items[idx].facts.matches[0].clone();
    let statuses = |idx: usize| -> Vec<(String, ArmStatus, bool)> {
        trace(idx)
            .arms
            .iter()
            .map(|a: &ArmTrace| (a.ctor.clone(), a.status, a.span.is_some()))
            .collect()
    };
    let hd = trace(2);
    assert_eq!(hd.scrutinee, "v");
    assert_eq!(
        hd.motive,
        "|k0, x| match k0 { zero => Unit, succ(k, ih) => A }"
    );
    assert!(!hd.explicit && hd.generalized.is_empty());
    assert_eq!(text(&src, hd.span), "match v { W::Cons(_, h, t) => h }");
    assert_eq!(
        statuses(2),
        [
            ("Nil".to_owned(), ArmStatus::Omitted, false),
            ("Cons".to_owned(), ArmStatus::Written, true)
        ]
    );
    assert_eq!(
        statuses(3),
        [
            ("Nil".to_owned(), ArmStatus::Absurd, true),
            ("Cons".to_owned(), ArmStatus::Written, true)
        ]
    );
    assert_eq!(
        statuses(4),
        [
            ("None".to_owned(), ArmStatus::Written, true),
            ("Some".to_owned(), ArmStatus::Missing, false)
        ]
    );
    assert!(report.items[4].error.is_some());
    assert_eq!(trace(5).generalized, ["d"]);
    let ex = trace(6);
    assert!(ex.explicit);
    assert_eq!(ex.motive, "|q| Nat");
    assert_eq!(
        statuses(6),
        [
            ("true".to_owned(), ArmStatus::Written, true),
            ("false".to_owned(), ArmStatus::Written, true)
        ]
    );
    assert_eq!(statuses(7), [("()".to_owned(), ArmStatus::Written, true)]);
    assert_eq!(trace(7).motive, "|x| Nat");
    assert_eq!(statuses(8), Vec::new());
    assert_eq!(statuses(9)[1].0, "succ");
    assert_eq!(statuses(9)[0].0, "zero");
    let wx = trace(10);
    assert!(wx.explicit);
    assert_eq!(wx.motive, "|k, w| Nat");
    let struct_label = check_source_all(
        "struct P { 1 x: Nat }\nfn f(1 b: Bool) -> Nat { match b { P { x } => x } }",
    );
    assert_eq!(struct_label.items[1].facts.matches[0].arms[0].ctor, "P");
    let ctor_label = check_source_all("fn f(1 b: Bool) -> Nat { match b { A::B => zero } }");
    assert_eq!(ctor_label.items[0].facts.matches[0].arms[0].ctor, "B");
    let succ_label = check_source_all("fn f(1 b: Bool) -> Nat { match b { succ(k) => zero } }");
    assert_eq!(succ_label.items[0].facts.matches[0].arms[0].ctor, "succ");
}
#[test]
fn measures_declared_and_actual_binder_usage() {
    let src = "fn u(1 a: Nat, ω b: Nat, 0 c: Nat, 1 d: Nat) -> Sigma(1 _: Nat, Nat) { (a, b + b) }
fn w(1 _: Nat) -> Nat { zero }
theorem r(0 A: Type 0, 0 x: A) -> Path(_ => A, x, x) { <i> x }
fn lam() -> (1 _: Nat) -> Nat { |1 y| { let 1 z: Nat = y; z } }
fn lam2(0 A: Type 0) -> (ω _: Nat) -> Nat { |ω y| y }
fn nt(1 n: Nat) -> Nat { match n { zero => zero, succ(k, ih) => ih } }
fn holey(1 x: Nat) -> Nat { ? }";
    let report = check_source_all(src);
    let usages = |idx: usize| -> Vec<String> {
        report.items[idx]
            .facts
            .usages
            .iter()
            .map(|u| {
                format!(
                    "{}@{} {} {:?} {}",
                    u.name,
                    text(src, u.binder_span),
                    u.declared,
                    u.actual,
                    u.use_spans.len()
                )
            })
            .collect()
    };
    assert_eq!(
        usages(0),
        [
            "a@a 1 Some(One) 1",
            "b@b ω Some(Many) 2",
            "c@c 0 Some(Zero) 0",
            "d@d 1 Some(Zero) 0"
        ]
    );
    assert!(report.items[0].error.is_some());
    assert_eq!(usages(1), Vec::<String>::new());
    assert_eq!(usages(2), ["A@A 0 Some(Zero) 2", "x@x 0 Some(Zero) 3"]);
    assert_eq!(usages(3), ["z@z 1 Some(One) 1", "y@y 1 Some(One) 1"]);
    assert_eq!(usages(4), ["y@y ω Some(One) 1", "A@A 0 Some(Zero) 0"]);
    assert_eq!(
        usages(5),
        [
            "k@k ω Some(Zero) 0",
            "ih@ih ω Some(One) 1",
            "n@n 1 Some(One) 1"
        ]
    );
    assert_eq!(usages(6), ["x@x 1 None 0"]);
}

#[test]
fn pretty_prints_checked_terms_in_surface_syntax() {
    let src = "enum Opt(0 A: Type 0) { None, Some(1 v: A) }
enum List(0 A: Type 0) { Nil, Cons(ω h: A, 1 t: List(A)) }
enum S1 { Base, Loop(<i>) = S1::Base .. S1::Base }
fn len(0 A: Type 0, 1 l: List(A)) -> Nat { match l { List::Nil => zero, List::Cons(h, t, ih) => succ(ih) } }
fn unit_case(1 u: Unit) -> Nat { match u { () => zero } }
fn absurd(0 A: Type 0, 1 v: Void) -> A { match v {} }
fn not(1 b: Bool) -> Bool { match b { true => false, false => true } }
fn pair(ω n: Nat) -> Sigma(1 _: Nat, Nat) { (n, n) }
fn first(ω p: Sigma(1 _: Nat, Nat)) -> Nat { (p.0 : Nat) }
fn second(ω p: Sigma(1 _: Nat, Nat)) -> Nat { p.1 }
fn dep(0 A: Type 0) -> Type 1 { Sigma(1 a: Type 0, (1 x: a) -> a) }
fn twice(0 A: Type 0, ω f: (1 _: A) -> A, 1 x: A) -> A { f(f(x)) }
fn some(1 n: Nat) -> Opt(Nat) { Opt::Some(n) }
fn sum(ω a: Nat, ω b: Nat, 1 c: Nat) -> Nat { (a + b) + succ(c) + (a + b) }
fn rsum(1 a: Nat, 1 b: Nat, 1 c: Nat) -> Nat { a + (b + c) }
fn uses_not(1 b: Bool) -> Bool { not(b) }
fn base() -> S1 { S1::Base }
fn s1(1 s: S1) -> Unit { match s { S1::Base => (), S1::Loop(i) => () } }
theorem refl(0 A: Type 0, 0 x: A) -> Path(_ => A, x, x) { <i> x }
theorem sym(0 A: Type 0, 0 x: A, 0 y: A, 0 p: Path(_ => A, x, y)) -> Path(_ => A, y, x) {
    <i> hcom(A, 0, 1, [i = 0 => <j> p @ j, i = 1 => <j> x], x)
}
fn transport(0 A: Type 0, 0 B: Type 0, 0 p: Path(_ => Type 0, A, B), 1 x: A) -> B { coe(i => p @ i, 0, 1, x) }";
    let report = check_source_all(src);
    assert!(report.is_ok(), "{:?}", report.errors());
    let module = &report.module;
    let body = |name: &str| {
        let decl = module.decls.iter().find(|d| d.name == name);
        decl.map_or_else(String::new, |d| crate::pretty_term(module, d.body, &[]))
    };
    let cases = [
        (
            "len",
            "|0 x| |1 x1| match x1 { List::Nil => zero, List::Cons(h, t, ih_t) => succ(ih_t) }",
        ),
        ("unit_case", "|1 x| match x { () => zero }"),
        ("absurd", "|0 x| |1 x1| match x1 {}"),
        ("not", "|1 x| match x { true => false, false => true }"),
        ("pair", "|ω x| (x, x)"),
        ("first", "|ω x| (x.0 : Nat)"),
        ("second", "|ω x| x.1"),
        ("dep", "|0 x| Sigma(1 x1: Type 0, (1 _: x1) -> x1)"),
        ("twice", "|0 x| |ω x1| |1 x2| x1(x1(x2))"),
        ("some", "|1 x| Opt::Some(x)"),
        ("sum", "|ω x| |ω x1| |1 x2| x + x1 + succ(x2) + (x + x1)"),
        ("rsum", "|1 x| |1 x1| |1 x2| x + (x1 + x2)"),
        ("uses_not", "|1 x| not(x)"),
        ("base", "S1::Base"),
        ("s1", "|1 x| match x { S1::Base => (), S1::Loop(i) => () }"),
        ("refl", "|0 x| |0 x1| <i> x1"),
        (
            "sym",
            "|0 x| |0 x1| |0 x2| |0 x3| <i> hcom(x, 0, 1, [i = 0 => <j> x3 @ j, i = 1 => <j> x1], x1)",
        ),
        (
            "transport",
            "|0 x| |0 x1| |0 x2| |1 x3| coe(i => x2 @ i, 0, 1, x3)",
        ),
    ];
    for (name, expected) in cases {
        assert_eq!(body(name), expected, "{name}");
    }
    assert_eq!(
        pretty_decl_type(module, "len"),
        Some("(0 A: Type 0) -> (1 l: List(A)) -> Nat".to_owned())
    );
    assert_eq!(
        pretty_decl_type(module, "sym"),
        Some("(0 A: Type 0) -> (0 x: A) -> (0 y: A) -> (0 p: Path(_ => A, x, y)) -> Path(_ => A, y, x)".to_owned())
    );
    assert_eq!(pretty_decl_type(module, "base"), Some("S1".to_owned()));
    assert_eq!(
        pretty_decl_type(module, "absurd"),
        Some("(0 A: Type 0) -> (1 v: Void) -> A".to_owned())
    );
    assert_eq!(
        pretty_decl_type(module, "not"),
        Some("(1 b: Bool) -> Bool".to_owned())
    );
    assert_eq!(pretty_decl_type(module, "missing"), None);
}
fn bare_module(arena: TermArena) -> CheckedModule {
    CheckedModule {
        arena,
        data_decls: Vec::new(),
        decls: Vec::new(),
    }
}

#[test]
fn pretty_prints_raw_cubical_terms_precedence_and_unknown_names() {
    use apollo_kernel::{CofTerm, Index, Level};
    let mut a = TermArena::new();
    let nat = a.nat();
    let zero = a.zero();
    let v0 = a.var(Index(0));
    let v1 = a.var(Index(1));
    let v5 = a.var(Index(5));
    let ty0 = a.universe(Level::zero());
    let ty2 = a.universe(Level::constant(2));
    let id_lam = a.lam(Multiplicity::One, v0);
    let beta = a.app(id_lam, zero);
    let pi_nat = a.pi(Multiplicity::One, nat, nat);
    let fst_pi = a.fst(pi_nat);
    let app_v = a.app(v1, v0);
    let fst_app = a.fst(app_v);
    let succ_v0 = a.succ(v0);
    let add = a.nat_elim(nat, zero, succ_v0, v1);
    let fst_add = a.snd(add);
    let ann = a.ann(zero, nat);
    let interval = a.interval();
    let d0 = a.dim_zero();
    let d1 = a.dim_one();
    let dep_path = a.path(v0, d0, d1);
    let line = a.coe(nat, d0, d1, zero);
    let vty = a.v_type(v0, nat, nat, v1);
    let vin = a.v_in(v0, zero, zero);
    let vproj = a.v_proj(v0, nat, nat, v1, zero);
    let eq0 = CofTerm::Eq(v0, d0);
    let eq1 = CofTerm::Eq(v0, d1);
    let hcom = a.hcom(
        nat,
        d0,
        d1,
        vec![
            (CofTerm::And(Box::new(eq0), Box::new(eq1)), zero),
            (
                CofTerm::Or(Box::new(CofTerm::Top), Box::new(CofTerm::Bot)),
                zero,
            ),
        ],
        zero,
    );
    let ghost = a.next_inductive_id();
    let ghost_data = a.data(ghost, vec![nat]);
    let ghost_ctor = a.ctor(ghost, 2, vec![], vec![zero]);
    let ghost_unit = a.ctor(ghost, 0, vec![], vec![]);
    let ghost_elim = a.data_elim(ghost, vec![], nat, vec![zero], v0);
    let const_a = a.pi(Multiplicity::Zero, ty0, v1);
    let keeps_a = a.pi(Multiplicity::Zero, ty0, const_a);
    let const_b = a.pi(Multiplicity::Zero, ty0, v0);
    let drops_a = a.pi(Multiplicity::Zero, ty0, const_b);
    let ty2_app = a.app(ty2, nat);
    let mut big = TermArena::new();
    for n in 0..200 {
        let _ = big.universe(Level::constant(n));
    }
    let foreign = big.universe(Level::constant(199));
    let module = bare_module(a);
    let names = ["f".to_owned(), "y".to_owned()];
    let show = |id| crate::pretty_term(&module, id, &names);
    let cases = [
        (v5, "#5"),
        (beta, "(|1 x| x)(zero)"),
        (fst_pi, "((1 _: Nat) -> Nat).0"),
        (fst_app, "f(y).0"),
        (add, "f + zero"),
        (fst_add, "(f + zero).1"),
        (ann, "(zero : Nat)"),
        (interval, "I"),
        (dep_path, "Path(i => i, 0, 1)"),
        (line, "coe(_ => Nat, 0, 1, zero)"),
        (vty, "V(y, Nat, Nat, f)"),
        (vin, "vin(y, zero, zero)"),
        (vproj, "vproj(y, Nat, Nat, f, zero)"),
        (
            hcom,
            "hcom(Nat, 0, 1, [(y = 0 && y = 1) => <j> zero, (top || bot) => <j> zero], zero)",
        ),
        (ghost_data, "data#0(Nat)"),
        (ghost_ctor, "data#0::c2(zero)"),
        (ghost_unit, "data#0::c0"),
        (ghost_elim, "match y { data#0::c0 => zero }"),
        (keeps_a, "(0 x: Type 0) -> (0 _: Type 0) -> x"),
        (drops_a, "(0 _: Type 0) -> (0 x: Type 0) -> x"),
        (ty2_app, "Type 2(Nat)"),
        (foreign, "<invalid 199>"),
    ];
    for (id, expected) in cases {
        assert_eq!(show(id), expected);
    }
}

#[test]
fn pretty_prints_matches_with_missing_constructor_metadata() {
    let src = "enum List(0 A: Type 0) { Nil, Cons(ω h: A, 1 t: List(A)) }
enum S1 { Base, Loop(<i>) = S1::Base .. S1::Base }
fn len(0 A: Type 0, 1 l: List(A)) -> Nat { match l { List::Nil => zero, List::Cons(h, t, ih) => succ(ih) } }
fn s1(1 s: S1) -> Unit { match s { S1::Base => (), S1::Loop(i) => () } }
fn nt(1 n: Nat) -> Nat { match n { zero => zero, succ(k, ih) => ih } }
fn sk(1 n: Nat) -> Nat { match n { zero => zero, succ(k, ih) => succ(k) } }
fn some_c() -> List(Nat) { List::Cons(zero, List::Nil) }";
    let report = check_source_all(src);
    assert!(report.is_ok(), "{:?}", report.errors());
    let full = &report.module;
    let body = |m: &CheckedModule, name: &str| {
        let decl = full.decls.iter().find(|d| d.name == name);
        decl.map_or_else(String::new, |d| crate::pretty_term(m, d.body, &[]))
    };
    assert_eq!(
        body(full, "nt"),
        "|1 x| match x { zero => zero, succ(k, ih) => ih }"
    );
    assert_eq!(
        body(full, "sk"),
        "|1 x| match x { zero => zero, succ(k, ih) => succ(k) }"
    );
    let mut bare = full.clone();
    bare.data_decls.clear();
    assert_eq!(
        body(&bare, "len"),
        "|0 x| |1 x1| match x1 { data#0::c0 => zero, data#0::c1(x2, x3, ih_x) => succ(ih_x) }"
    );
    assert_eq!(
        body(&bare, "s1"),
        "|1 x| match x { data#1::c0 => (), data#1::c1(i) => () }"
    );
    assert_eq!(body(&bare, "some_c"), "data#0::c1(zero, data#0::c0)");
}

type NodeCase = (apollo_kernel::TermId, &'static str, Vec<&'static str>);

fn assert_nodes(module: &CheckedModule, cases: Vec<NodeCase>) {
    for (id, label, roles) in cases {
        let got = term_node(module, id).map(|n| {
            let names: Vec<String> = n.children.into_iter().map(|c| c.role).collect();
            (n.label, names)
        });
        let want: Vec<String> = roles.into_iter().map(str::to_owned).collect();
        assert_eq!(got, Some((label.to_owned(), want)));
    }
}

fn opt_module() -> CheckedModule {
    let src = "enum Opt(0 A: Type 0) { None, Some(1 v: A) }
fn get(1 o: Opt(Nat)) -> Nat { match o { Opt::None => zero, Opt::Some(v) => v } }";
    check_source_all(src).module
}

#[test]
fn describes_structural_term_nodes() {
    use apollo_kernel::CofTerm;
    let mut module = opt_module();
    let a = &mut module.arena;
    let nat = a.nat();
    let zero = a.zero();
    let d0 = a.dim_zero();
    let d1 = a.dim_one();
    let terms = vec![
        (
            a.pi(Multiplicity::Zero, nat, nat),
            "Pi 0",
            vec!["domain", "codomain"],
        ),
        (a.lam(Multiplicity::One, zero), "Lam 1", vec!["body"]),
        (a.app(zero, zero), "App", vec!["func", "arg"]),
        (
            a.sigma(Multiplicity::One, nat, nat),
            "Sigma 1",
            vec!["first", "second"],
        ),
        (a.pair(zero, zero), "Pair", vec!["first", "second"]),
        (a.fst(zero), "Fst", vec!["pair"]),
        (a.snd(zero), "Snd", vec!["pair"]),
        (a.ann(zero, nat), "Ann", vec!["term", "type"]),
        (
            a.path(nat, zero, zero),
            "Path",
            vec!["family", "left", "right"],
        ),
        (a.plam(zero), "PLam", vec!["body"]),
        (
            a.papp(zero, zero, zero, d0),
            "PApp",
            vec!["path", "left", "right", "dim"],
        ),
        (
            a.coe(nat, d0, d1, zero),
            "Coe",
            vec!["line", "src", "dst", "term"],
        ),
        (
            a.hcom(
                nat,
                d0,
                d1,
                vec![(
                    CofTerm::Or(
                        Box::new(CofTerm::Eq(d0, d1)),
                        Box::new(CofTerm::And(Box::new(CofTerm::Top), Box::new(CofTerm::Bot))),
                    ),
                    zero,
                )],
                zero,
            ),
            "HCom",
            vec!["type", "src", "dst", "cof", "cof", "tube", "cap"],
        ),
        (
            a.v_type(d0, nat, nat, zero),
            "VType",
            vec!["dim", "ty0", "ty1", "equiv"],
        ),
        (a.v_in(d0, zero, zero), "VIn", vec!["dim", "left", "right"]),
        (
            a.v_proj(d0, nat, nat, zero, zero),
            "VProj",
            vec!["dim", "ty0", "ty1", "equiv", "term"],
        ),
        (a.succ(zero), "Succ", vec!["pred"]),
    ];
    assert_nodes(&module, terms);
}

#[test]
fn describes_inductive_term_nodes() {
    use apollo_kernel::{Index, Level};
    let mut module = opt_module();
    let opt = module.data_decls[0].id;
    let a = &mut module.arena;
    let nat = a.nat();
    let zero = a.zero();
    let v2 = a.var(Index(2));
    let ty0 = a.universe(Level::zero());
    let tt = a.tt();
    let unit = a.unit();
    let t = a.bool_true();
    let f = a.bool_false();
    let terms = vec![
        (a.data(opt, vec![nat]), "Data Opt", vec!["arg"]),
        (
            a.ctor(opt, 1, vec![nat], vec![zero]),
            "Ctor Opt::Some",
            vec!["param", "arg"],
        ),
        (
            a.unit_elim(nat, zero, tt),
            "UnitElim",
            vec!["motive", "unit", "scrut"],
        ),
        (a.void_elim(nat, zero), "VoidElim", vec!["motive", "scrut"]),
        (
            a.bool_elim(nat, zero, zero, t),
            "BoolElim",
            vec!["motive", "true", "false", "scrut"],
        ),
        (
            a.nat_elim(nat, zero, zero, zero),
            "NatElim",
            vec!["motive", "zero", "succ", "scrut"],
        ),
        (
            a.data_elim(opt, vec![nat], nat, vec![zero, zero], zero),
            "DataElim Opt",
            vec!["param", "motive", "branch", "branch", "scrut"],
        ),
        (v2, "Var 2", vec![]),
        (ty0, "Type 0", vec![]),
        (unit, "Unit", vec![]),
        (f, "False", vec![]),
    ];
    assert_nodes(&module, terms);
    let mut big = TermArena::new();
    for n in 0..300 {
        let _ = big.universe(Level::constant(n));
    }
    assert!(term_node(&module, big.universe(Level::constant(299))).is_none());
}

#[test]
fn shifts_item_reports_facts_and_errors() {
    let src = "enum C { Red, Blue(1 n: Nat) }
fn f(1 n: Nat) -> Nat { match n { zero => ?, succ(k, ih) => k } }
fn g(1 n: Nat) -> Nat { n }
fn h(1 b: Bool) -> Nat { match b { true => zero, false => zero } }";
    let report = check_source_all(src);
    let shifted: Vec<ItemReport> = report.items.iter().map(|i| i.shifted(10)).collect();
    let padded = format!("{}{src}", " ".repeat(10));
    let again = check_source_all(&padded);
    assert_eq!(shifted, again.items);
    let back: Vec<ItemReport> = again.items.iter().map(|i| i.shifted(-10)).collect();
    assert_eq!(back, report.items);
    assert!(shifted[1].facts.goals.len() > 1);
    assert!(!shifted[1].facts.usages.is_empty() && !shifted[3].facts.matches.is_empty());
    let parse = ElabError::Parse(apollo_syntax::ParseError::UnexpectedToken {
        expected: "x".to_owned(),
        span: Span::new(1, 2),
    });
    assert_eq!(parse.shifted(5), parse);
    let unknown = ElabError::UnknownName {
        name: "q".to_owned(),
        span: Span::new(1, 2),
    };
    assert_eq!(unknown.shifted(5).span(), Span::new(6, 7));
}

#[test]
fn restores_cached_items_into_a_checker_that_shares_the_arena() {
    let src = "enum C { Red, Blue }
fn pick(1 c: C) -> Nat { match c { C::Red => zero, C::Blue => succ(zero) } }
fn broken() -> Nat { nope }";
    let parsed = parse_module(src);
    assert!(parsed.is_ok());
    let Ok(module) = parsed else {
        return;
    };
    let mut first = Checker::default();
    first.set_recording(true);
    let reports: Vec<ItemReport> = module
        .items
        .iter()
        .map(|item| first.check_item(item))
        .collect();
    assert!(format!("{first:?}").starts_with("Checker"));
    assert_eq!(first.dep_state("broken"), DepState::Failed);
    assert_eq!(first.dep_state("nothing"), DepState::Absent);
    assert!(matches!(first.dep_state("C"), DepState::Data(_)));
    let pick_state = first.dep_state("pick");
    assert!(matches!(pick_state, DepState::Decl { .. }));
    let len = first.arena_len();
    let arena = first.finish().arena;
    assert_eq!(len, arena.len());

    let mut second = Checker::with_arena(arena);
    for report in &reports {
        second.restore(report);
    }
    assert_eq!(second.dep_state("pick"), pick_state);
    assert_eq!(second.dep_state("broken"), DepState::Failed);
    let more = parse_module("fn use_pick() -> Nat { pick(C::Red) }\nfn dep() -> Nat { broken }");
    let Ok(more) = more else {
        return;
    };
    let extra: Vec<ItemReport> = more
        .items
        .iter()
        .map(|item| second.check_item(item))
        .collect();
    assert!(extra[0].error.is_none() && extra[0].facts.resolutions.is_empty());
    assert!(matches!(
        extra[1].error,
        Some(ElabError::DependsOnFailed { .. })
    ));
    let finished = second.finish();
    let names: Vec<&str> = finished.decls.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(names, ["pick", "use_pick"]);
    assert_eq!(finished.data_decls.len(), 1);
    assert!(matches!(&reports[1].facts.goals[0].origin, GoalOrigin::Arm(name) if name == "Red"));
}

#[test]
fn counts_binders_under_each_child() {
    let src = format!(
        "{WVEC}enum List(0 A: Type 0) {{ Nil, Cons(ω h: A, 1 t: List(A)) }}
enum S1 {{ Base, Loop(<i>) = S1::Base .. S1::Base }}
fn len(0 A: Type 0, 1 l: List(A)) -> Nat {{ match l {{ List::Nil => zero, List::Cons(h, t, ih) => succ(ih) }} }}
fn s1(1 s: S1) -> Unit {{ match s {{ S1::Base => (), S1::Loop(i) => () }} }}
fn wl(0 A: Type 0, 0 n: Nat, 1 v: W(A, n)) -> Nat {{ match v {{ W::Nil => zero, W::Cons(_, h, t, ih) => succ(ih) }} }}
fn nt(1 n: Nat) -> Nat {{ match n {{ zero => zero, succ(k, ih) => ih }} }}"
    );
    let report = check_source_all(&src);
    assert!(report.is_ok(), "{:?}", report.errors());
    let module = &report.module;
    let elim_binders = |name: &str| -> Vec<(String, u32)> {
        let decl = module.decls.iter().find(|d| d.name == name);
        let mut id = decl.map(|d| d.body);
        while let Some(node) = id.and_then(|i| term_node(module, i)) {
            if node.label.contains("Elim") {
                return node
                    .children
                    .into_iter()
                    .map(|c| (c.role, c.binders))
                    .collect();
            }
            id = node.children.last().map(|c| c.id);
        }
        Vec::new()
    };
    let roles = |pairs: &[(&str, u32)]| -> Vec<(String, u32)> {
        pairs.iter().map(|(r, b)| ((*r).to_owned(), *b)).collect()
    };
    assert_eq!(
        elim_binders("len"),
        roles(&[
            ("param", 0),
            ("motive", 1),
            ("branch", 0),
            ("branch", 3),
            ("scrut", 0)
        ])
    );
    assert_eq!(
        elim_binders("s1"),
        roles(&[("motive", 1), ("branch", 0), ("branch", 1), ("scrut", 0)])
    );
    assert_eq!(
        elim_binders("wl"),
        roles(&[
            ("param", 0),
            ("motive", 2),
            ("branch", 0),
            ("branch", 4),
            ("scrut", 0)
        ])
    );
    assert_eq!(
        elim_binders("nt"),
        roles(&[("motive", 1), ("zero", 0), ("succ", 2), ("scrut", 0)])
    );
    let len_ty = module.decls.iter().find(|d| d.name == "len").map(|d| d.ty);
    let pi = len_ty.and_then(|id| term_node(module, id));
    let binders: Vec<u32> =
        pi.map_or_else(Vec::new, |n| n.children.iter().map(|c| c.binders).collect());
    assert_eq!(binders, [0, 1]);
}

#[test]
fn elaborates_expressions_in_the_scope_of_a_checked_module() {
    let src = "enum Opt(0 A: Type 0) { None, Some(1 v: A) }
fn add(1 a: Nat, ω b: Nat) -> Nat { match a { zero => b, succ(k, ih) => succ(ih) } }";
    let report = check_source_all(src);
    let module = &report.module;
    let elab = |text: &str| {
        let expr = apollo_syntax::parse_expr(text);
        assert!(expr.is_ok());
        expr.map_err(ElabError::Parse)
            .and_then(|e| crate::elaborate_in(module, &e))
    };
    let done = elab("add(succ(zero), zero)");
    assert!(done.is_ok(), "{:?}", done.as_ref().err());
    if let Ok(done) = done {
        assert_eq!(
            crate::pretty_term(&done.module, done.term, &[]),
            "add(succ(zero), zero)"
        );
        assert_eq!(crate::pretty_term(&done.module, done.ty, &[]), "Nat");
        assert_eq!(done.module.decls.len(), 1);
        assert_eq!(done.module.data_decls.len(), 1);
        assert!(done.module.arena.len() > module.arena.len());
    }
    let some = elab("(Opt::Some(zero) : Opt(Nat))");
    assert!(some.is_ok_and(|d| crate::pretty_term(&d.module, d.ty, &[]) == "Opt(Nat)"));
    assert!(matches!(elab("nope"), Err(ElabError::UnknownName { name, .. }) if name == "nope"));
    assert!(
        matches!(elab("?"), Err(ElabError::UnfilledHoles { decl, .. }) if decl == "<expression>")
    );
    assert!(matches!(elab("|1 x| x"), Err(ElabError::Type { decl, .. }) if decl == "<expression>"));
}

#[test]
fn records_nothing_without_recording_and_resets_scope_after_failures() {
    let src = "fn bad(1 x: Nat, 1 y: Missing) -> Nat { x }
fn uses_x() -> Nat { x }
fn holey(1 n: Nat) -> Nat { ? }";
    let parsed = parse_module(src);
    let Ok(module) = parsed else {
        return;
    };
    let mut quiet = Checker::new();
    let reports: Vec<ItemReport> = module
        .items
        .iter()
        .map(|item| quiet.check_item(item))
        .collect();
    assert!(reports.iter().all(|r| r.facts == crate::Facts::default()));
    assert!(matches!(&reports[1].error, Some(ElabError::UnknownName { name, .. }) if name == "x"));
    let loud = check_source_all(src);
    assert!(
        loud.items[2]
            .facts
            .types
            .iter()
            .all(|t| text(src, t.span) != "?")
    );
    assert_eq!(loud.items[2].facts.goals.len(), 1);
}
