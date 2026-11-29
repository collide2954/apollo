use apollo_elab::{GoalOrigin, ItemKind};
use apollo_syntax::Span;

use crate::{Diagnostic, ItemStatus, Session, Severity, TrustReport, analyze, version};

fn text(src: &str, span: Span) -> &str {
    &src[span.start..span.end]
}

fn at(src: &str, needle: &str) -> usize {
    src.find(needle).unwrap_or(usize::MAX)
}

const PROGRAM: &str = "enum Opt(0 A: Type 0) { None, Some(1 v: A) }
struct Pt { 1 x: Nat }
fn add(1 a: Nat, ω b: Nat) -> Nat { match a { zero => b, succ(k, ih) => succ(ih) } }
fn twice(ω n: Nat) -> Nat { add(n, n) }
fn wrap(1 n: Nat) -> Opt(Nat) { Opt::Some(n) }
fn px(1 p: Pt) -> Nat { p.x }
theorem two(0 a: Nat) -> Path(_ => Nat, a + succ(zero), succ(a)) { auto }
fn holey(1 n: Nat) -> Nat { add(?, ?goal) }
fn broken() -> Nat { nope }
fn after() -> Nat { broken() }
fn transport(0 A: Type 0, 0 B: Type 0, 0 p: Path(_ => Type 0, A, B), 1 x: A) -> B { coe(i => p @ i, 0, 1, x) }";

#[test]
fn reports_package_version() {
    assert_eq!(version(), env!("CARGO_PKG_VERSION"));
}

#[test]
fn reports_errors_and_extraction_warnings_as_diagnostics() {
    let analysis = analyze(PROGRAM);
    let shown: Vec<(String, Severity, String, Option<String>)> = analysis
        .diagnostics()
        .into_iter()
        .map(|d: Diagnostic| {
            (
                text(PROGRAM, d.span).to_owned(),
                d.severity,
                d.message,
                d.item,
            )
        })
        .collect();
    let expected = [
        (
            "?",
            Severity::Error,
            "'holey' has 2 unfilled holes",
            "holey",
        ),
        (
            "nope",
            Severity::Error,
            "unknown identifier 'nope'",
            "broken",
        ),
        (
            "broken()",
            Severity::Error,
            "depends on failed declaration 'broken'",
            "after",
        ),
        (
            "transport",
            Severity::Warning,
            "in 'transport': cannot extract un-reducible cubical operation to safe Rust",
            "transport",
        ),
    ];
    let expected: Vec<_> = expected
        .iter()
        .map(|(t, s, m, i)| ((*t).to_owned(), *s, (*m).to_owned(), Some((*i).to_owned())))
        .collect();
    assert_eq!(shown, expected);
    assert!(analysis.rust().is_err());

    let parse = analyze("fn (");
    let diags = parse.diagnostics();
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0].severity, Severity::Error);
    assert!(diags[0].message.starts_with("parse error: "));
    assert_eq!(diags[0].item, None);
    assert_eq!(diags[0].span, Span::new(3, 4));

    let clean = analyze("fn id(1 n: Nat) -> Nat { n }");
    assert_eq!(clean.diagnostics(), Vec::new());
    let rust = clean
        .rust()
        .as_ref()
        .map(|(code, items)| (code.contains("pub fn id"), items.len()));
    assert_eq!(rust.ok(), Some((true, 1)));
    assert_eq!((clean.rechecked(), clean.reused()), (1, 0));
    assert_eq!(clean.module().decls.len(), 1);
    assert_eq!(clean.report().items.len(), 1);
}

type Row = (String, ItemKind, ItemStatus, Option<String>, Vec<String>);

#[test]
fn outlines_items_with_status_signatures_and_constructors() {
    let analysis = analyze(PROGRAM);
    let outline = analysis.outline();
    let rows: Vec<Row> = outline
        .iter()
        .map(|item| {
            (
                item.name.clone(),
                item.kind,
                item.status,
                item.signature.clone(),
                item.ctors
                    .iter()
                    .map(|(n, s)| format!("{n}@{}", text(PROGRAM, *s)))
                    .collect(),
            )
        })
        .collect();
    assert_eq!(
        rows[0],
        (
            "Opt".to_owned(),
            ItemKind::Enum,
            ItemStatus::Checked,
            None,
            vec!["None@None".to_owned(), "Some@Some".to_owned()]
        )
    );
    assert_eq!(rows[1].4, ["Pt@Pt"]);
    assert_eq!(rows[1].1, ItemKind::Struct);
    assert_eq!(
        rows[2].3.as_deref(),
        Some("(1 a: Nat) -> (ω b: Nat) -> Nat")
    );
    assert_eq!(rows[6].1, ItemKind::Theorem);
    assert_eq!(rows[7].2, ItemStatus::Holes);
    assert_eq!((rows[7].3.clone(), rows[8].2), (None, ItemStatus::Failed));
    assert_eq!(rows[2].4, Vec::<String>::new());
    assert_eq!(text(PROGRAM, outline[3].name_span), "twice");
    assert!(text(PROGRAM, outline[3].span).starts_with("fn twice"));
}

#[test]
fn finds_goals_types_matches_and_usages_at_offsets() {
    let analysis = analyze(PROGRAM);
    let holes: Vec<&str> = analysis
        .holes()
        .iter()
        .map(|g| text(PROGRAM, g.span))
        .collect();
    assert_eq!(holes, ["?", "?goal"]);
    assert!(analysis.goals().len() > holes.len());
    let goal = analysis.goal_at(at(PROGRAM, "?goal") + 2);
    assert!(matches!(goal.map(|g| &g.origin), Some(GoalOrigin::Hole(Some(n))) if n == "goal"));
    let arm = analysis.goal_at(at(PROGRAM, "succ(ih) }") + 5);
    assert!(matches!(arm.map(|g| &g.origin), Some(GoalOrigin::Arm(n)) if n == "succ"));
    assert!(analysis.goal_at(0).is_none());

    let ty = analysis.type_at(at(PROGRAM, "add(n, n)") + 4);
    assert_eq!(
        ty.map(|t| (text(PROGRAM, t.span), t.ty.as_str())),
        Some(("n", "Nat"))
    );
    let call = analysis.type_at(at(PROGRAM, "add(n, n)") + 3);
    assert_eq!(call.map(|t| text(PROGRAM, t.span)), Some("add(n, n)"));
    assert!(analysis.type_at(usize::MAX - 1).is_none());

    let trace = analysis.match_at(at(PROGRAM, "zero => b"));
    assert_eq!(trace.map(|t| t.scrutinee.as_str()), Some("a"));
    assert!(analysis.match_at(0).is_none());

    let usage = analysis.usage_at(at(PROGRAM, "ω n: Nat) -> Nat { add") + 3);
    assert_eq!(
        usage.map(|u| (u.name.as_str(), u.use_spans.len())),
        Some(("n", 2))
    );
    let from_use = analysis.usage_at(at(PROGRAM, "add(n, n)") + 7);
    assert_eq!(
        from_use.map(|u| u.binder_span),
        usage.map(|u| u.binder_span)
    );
    assert!(analysis.usage_at(0).is_none());
    assert!(analysis.usages().len() > 4);
}

#[test]
fn navigates_definitions_and_references() {
    let src = PROGRAM;
    let analysis = analyze(src);
    let def = |needle: &str, shift: usize| {
        analysis
            .definition_at(at(src, needle) + shift)
            .map(|span| (span.start, text(src, span).to_owned()))
    };
    let add_name = at(src, "add(1 a");
    assert_eq!(def("add(n, n)", 1), Some((add_name, "add".to_owned())));
    assert_eq!(def("add(1 a", 0), Some((add_name, "add".to_owned())));
    let n_binder = at(src, "n: Nat) -> Nat { add");
    assert_eq!(def("add(n, n)", 4), Some((n_binder, "n".to_owned())));
    assert_eq!(
        def("n: Nat) -> Nat { add", 0),
        Some((n_binder, "n".to_owned()))
    );
    let opt_name = at(src, "Opt(0");
    assert_eq!(def("Opt(Nat)", 1), Some((opt_name, "Opt".to_owned())));
    assert_eq!(def("Opt(0", 0), Some((opt_name, "Opt".to_owned())));
    let some_name = at(src, "Some(1 v");
    assert_eq!(def("Opt::Some(n)", 6), Some((some_name, "Some".to_owned())));
    assert_eq!(def("Some(1 v", 1), Some((some_name, "Some".to_owned())));
    assert_eq!(def("Pt { 1", 0).map(|(_, t)| t), Some("Pt".to_owned()));
    assert_eq!(def("broken() -> Nat", 0), None);
    assert_eq!(analysis.definition_at(at(src, "{ nope") + 3), None);

    let refs = |needle: &str, shift: usize| -> Vec<usize> {
        analysis
            .references_at(at(src, needle) + shift)
            .into_iter()
            .map(|span| span.start)
            .collect()
    };
    let add_uses = refs("add(1 a", 1);
    assert_eq!(add_uses.len(), 2);
    assert!(add_uses.contains(&at(src, "add(n, n)")));
    assert_eq!(
        refs("ω n: Nat) -> Nat { add", 3),
        [at(src, "add(n, n)") + 4, at(src, "add(n, n)") + 7]
    );
    assert_eq!(refs("Some(1 v", 0), [at(src, "Opt::Some(n)")]);
    assert_eq!(refs("{ nope", 3), Vec::<usize>::new());
    let pt = analyze("struct Pt { 1 x: Nat }\nfn mk() -> Pt { Pt { x: zero } }");
    let pt_src = "struct Pt { 1 x: Nat }\nfn mk() -> Pt { Pt { x: zero } }";
    assert_eq!(pt.references_at(7).len(), 2);
    assert_eq!(
        pt.definition_at(at(pt_src, "Pt { x")).map(|s| s.start),
        Some(7)
    );
}

#[test]
fn summarizes_trust_and_normalizes_expressions() {
    let analysis = analyze(PROGRAM);
    assert_eq!(
        analysis.trust(),
        TrustReport {
            functions: 5,
            theorems: 1,
            data_types: 2,
            auto_proofs: 1,
            failed: 3,
            holes: 2,
        }
    );
    let normal = analysis.normalize("add(succ(zero), twice(succ(zero)))");
    assert_eq!(
        normal.map(|n| (n.term, n.ty)),
        Ok(("succ(succ(succ(zero)))".to_owned(), "Nat".to_owned()))
    );
    let typed = analysis.normalize("(Opt::Some(zero) : Opt(Nat))");
    assert_eq!(typed.map(|n| n.term), Ok("Opt::Some(zero)".to_owned()));
    assert!(matches!(
        analysis.normalize("nope"),
        Err(apollo_elab::ElabError::UnknownName { .. })
    ));
    assert!(matches!(
        analysis.normalize("("),
        Err(apollo_elab::ElabError::Parse(_))
    ));
}

const SEARCHABLE: &str = "enum Opt(0 A: Type 0) { None, Some(1 v: A) }
struct Pt { 1 x: Nat }
enum Box(0 A: Type 0) { Mk(1 v: A) }
enum Two { L, R }
fn unbox(1 b: Box(Nat)) -> Nat { match b { Box::Mk(v) => v } }
theorem two_refl() -> Path(_ => Two, Two::L, Two::L) { <i> Two::L }
theorem n_refl(0 n: Nat) -> Path(_ => Nat, n, n) { <i> n }
fn add(1 a: Nat, ω b: Nat) -> Nat { match a { zero => b, succ(k, ih) => succ(ih) } }
fn twice(ω n: Nat) -> Nat { add(n, n) }
fn wrap(1 n: Nat) -> Opt(Nat) { Opt::Some(n) }
fn px(1 p: Pt) -> Nat { p.x }
fn idp(0 A: Type 0, 1 x: A) -> A { x }
fn konst(0 A: Type 0, 0 B: Type 0, 1 a: A, ω b: B) -> A { a }
fn apply0(0 A: Type 0, ω f: (1 x: Nat) -> A) -> A { f(zero) }
theorem none_refl() -> Path(_ => Opt(Nat), (Opt::None : Opt(Nat)), (Opt::None : Opt(Nat))) { <i> (Opt::None : Opt(Nat)) }";

#[test]
fn searches_declarations_by_loosely_matching_types() {
    let analysis = analyze(SEARCHABLE);
    assert!(
        analysis.diagnostics().is_empty(),
        "{:?}",
        analysis.diagnostics()
    );
    let names = |query: &str| -> Vec<String> {
        analysis.search(query).map_or_else(
            |err| vec![format!("error: {err}")],
            |hits| hits.into_iter().map(|h| h.name).collect(),
        )
    };
    assert_eq!(names("(_: Nat) -> Nat"), ["twice", "idp"]);
    assert_eq!(names("(_: Nat) -> (_: Nat) -> Nat"), ["add", "konst"]);
    assert_eq!(names("(_: A) -> Opt(A)"), ["wrap"]);
    assert_eq!(names("(0 T: Type 0) -> (_: T) -> T"), ["twice", "idp"]);
    assert_eq!(names("(_: Nat) -> (_: Bool) -> Nat"), ["konst"]);
    assert_eq!(names("(_: Nat) -> (_: Bool) -> Bool"), Vec::<String>::new());
    assert_eq!(names("(_: Pt) -> Nat"), ["px"]);
    assert_eq!(names("(_: Opt(Nat)) -> Nat"), Vec::<String>::new());
    assert_eq!(names("(_: Box(Nat)) -> Nat"), ["unbox"]);
    assert_eq!(names("Path(_ => Two, Two::L, Two::L)"), ["two_refl"]);
    assert_eq!(
        names("Path(_ => Two, Two::L, Two::R)"),
        Vec::<String>::new()
    );
    assert_eq!(names("(0 m: Nat) -> Path(_ => Nat, m, m)"), ["n_refl"]);
    assert_eq!(names("(_: Opt(Nat)) -> Opt(Bool)"), Vec::<String>::new());
    assert_eq!(
        names("(_: (0 T: Type 0) -> (_: T) -> T) -> (0 T: Type 0) -> (_: T) -> T"),
        ["idp"]
    );
    assert_eq!(
        names("(0 S: Type 0) -> (0 T: Type 0) -> (_: S) -> (_: T) -> S"),
        ["add", "konst"]
    );
    assert_eq!(names("(_: (1 x: Nat) -> Nat) -> Nat"), ["apply0"]);
    assert_eq!(
        names("(_: (1 x: Nat) -> Path(_ => Nat, x, x)) -> Path(_ => Nat, zero, zero)"),
        Vec::<String>::new()
    );
    assert_eq!(
        names("Path(_ => Opt(Nat), (Opt::None : Opt(Nat)), (Opt::None : Opt(Nat)))"),
        ["none_refl"]
    );
    assert_eq!(
        names("Path(_ => Opt(Nat), (Opt::None : Opt(Nat)), (Opt::Some(zero) : Opt(Nat)))"),
        Vec::<String>::new()
    );
    let hits = analysis.search("(_: Nat) -> (_: Nat) -> Nat");
    let first = hits.ok().and_then(|h| h.into_iter().next());
    assert_eq!(
        first.map(|h| (h.signature, text(SEARCHABLE, h.span).to_owned())),
        Some((
            "(1 a: Nat) -> (ω b: Nat) -> Nat".to_owned(),
            "add".to_owned()
        ))
    );
    assert!(analysis.search("(").is_err());
    let many = "(_: A1) -> (_: A2) -> (_: A3) -> (_: A4) -> (_: A5) -> (_: A6) -> (_: A7) -> (_: A8) -> A9";
    assert!(
        matches!(analysis.search(many), Err(apollo_elab::ElabError::UnknownName { name, .. }) if name == "A9")
    );
    let eight = "(_: A1) -> (_: A2) -> (_: A3) -> (_: A4) -> (_: A5) -> (_: A6) -> (_: A7) -> A8";
    assert!(analysis.search(eight).is_ok());
}

#[test]
fn reuses_unchanged_items_across_edits() {
    let mut session = Session::default();
    assert!(session.analysis().is_none());
    let count = |s: &mut Session, src: &str| {
        let a = s.check(src);
        (a.rechecked(), a.reused())
    };
    assert_eq!(count(&mut session, PROGRAM), (11, 0));
    assert!(session.analysis().is_some());
    assert_eq!(count(&mut session, PROGRAM), (0, 11));
    let edited = PROGRAM.replace("{ add(n, n) }", "{ add(n, succ(n)) }");
    assert_eq!(count(&mut session, &edited), (1, 10));
    let add_edit = PROGRAM.replace("zero => b,", "zero => succ(b),");
    assert_eq!(count(&mut session, &add_edit), (3, 8));
    let shifted = format!("\n\n{PROGRAM}");
    assert_eq!(count(&mut session, &shifted), (0, 11));
    let fresh = analyze(&shifted);
    let shown = |a: &crate::Analysis| -> Vec<(Span, String)> {
        a.diagnostics()
            .into_iter()
            .map(|d| (d.span, d.message))
            .collect()
    };
    let incremental = session.check(&shifted).clone();
    assert_eq!(shown(&incremental), shown(&fresh));
    let goal_spans =
        |a: &crate::Analysis| -> Vec<Span> { a.goals().iter().map(|g| g.span).collect() };
    assert_eq!(goal_spans(&incremental), goal_spans(&fresh));
    assert_eq!(incremental.outline(), fresh.outline());
    assert_eq!(count(&mut session, "fn ("), (0, 0));
    assert_eq!(session.check("fn (").diagnostics().len(), 1);
    assert_eq!(count(&mut session, PROGRAM), (0, 11));
    let removed = PROGRAM.replace(
        "fn add(1 a: Nat, ω b: Nat) -> Nat { match a { zero => b, succ(k, ih) => succ(ih) } }\n",
        "",
    );
    assert_eq!(count(&mut session, &removed), (2, 8));
    let dup = "fn f() -> Nat { zero }\nfn f() -> Nat { zero }";
    assert_eq!(count(&mut session, dup), (2, 0));
    assert_eq!(count(&mut session, dup), (0, 2));
    assert_eq!(session.check(dup).diagnostics().len(), 1);
}

#[test]
fn evicts_old_cache_entries_and_compacts_large_arenas() {
    let mut session = Session::new();
    let ctx = |n: usize| {
        format!(
            "fn f() -> Nat {{ {}zero{} }}\nfn g() -> Nat {{ f }}",
            "succ(".repeat(n),
            ")".repeat(n)
        )
    };
    for n in 1..=5 {
        let _ = session.check(&ctx(n));
    }
    assert_eq!(session.check(&ctx(2)).reused(), 2);
    assert_eq!(session.check(&ctx(1)).reused(), 1);

    let mut probe = Session::new();
    let size = probe.check(PROGRAM).module().arena.len();
    let mut exact = Session::with_limit(size);
    let _ = exact.check(PROGRAM);
    assert_eq!(exact.check(PROGRAM).reused(), 11);
    let mut tiny = Session::with_limit(0);
    let _ = tiny.check(PROGRAM);
    assert_eq!(
        (
            tiny.check(PROGRAM).rechecked(),
            tiny.check(PROGRAM).reused()
        ),
        (11, 0)
    );
    assert!(format!("{tiny:?}").starts_with("Session"));
    let data_edit =
        "enum C { A, B }\nfn pick(1 c: C) -> Nat { match c { C::A => zero, C::B => zero } }";
    let mut data_session = Session::new();
    let _ = data_session.check(data_edit);
    assert_eq!(data_session.check(data_edit).reused(), 2);
    let renamed = format!("enum D {{ X }}\n{data_edit}");
    assert_eq!(data_session.check(&renamed).rechecked(), 1);
}

#[test]
fn prefers_the_innermost_goal_at_an_offset() {
    let src = "fn f(1 n: Nat) -> Nat { match n { zero => succ(?), succ(k, ih) => ih } }";
    let analysis = analyze(src);
    let goal = analysis.goal_at(at(src, "?)"));
    assert!(matches!(
        goal.map(|g| &g.origin),
        Some(GoalOrigin::Hole(None))
    ));
    let arm = analysis.goal_at(at(src, "succ(?)"));
    assert!(matches!(arm.map(|g| &g.origin), Some(GoalOrigin::Arm(n)) if n == "zero"));
}

#[test]
fn reports_item_stats_with_times_sizes_and_reuse() {
    let src = "fn id(1 n: Nat) -> Nat { n }
fn uses() -> Nat { id(zero) }
enum C { A, B(1 n: Nat) }
enum S { Base, Loop(<i>) = S::Base .. S::Base }
enum Ix : (0 n: Nat) { Z : Ix(zero) }
theorem two(0 a: Nat) -> Path(_ => Nat, a + succ(zero), succ(a)) { auto }
fn broken() -> Nat { nope }";
    let rows = |a: &crate::Analysis| -> Vec<(String, usize, usize, bool)> {
        a.stats()
            .into_iter()
            .map(|s| (s.name, s.core_nodes, s.auto_proofs, s.reused))
            .collect()
    };
    let fresh = analyze(src);
    let first = rows(&fresh);
    let names: Vec<&str> = first.iter().map(|r| r.0.as_str()).collect();
    assert_eq!(names, ["id", "uses", "C", "S", "Ix", "two", "broken"]);
    let sizes: Vec<usize> = first.iter().map(|r| r.1).collect();
    assert_eq!(&sizes[..5], [4, 4, 1, 1, 2]);
    assert!(sizes[5] > 0);
    assert_eq!(sizes[6], 0);
    let autos: Vec<usize> = first.iter().map(|r| r.2).collect();
    assert_eq!(autos, [0, 0, 0, 0, 0, 1, 0]);
    assert!(first.iter().all(|r| !r.3));

    let mut session = Session::new();
    let times: Vec<_> = session
        .check(src)
        .stats()
        .into_iter()
        .map(|s| s.check_time)
        .collect();
    let again = session.check(src).stats();
    assert!(again.iter().all(|s| s.reused));
    let kept: Vec<_> = again.iter().map(|s| s.check_time).collect();
    assert_eq!(kept, times);
    assert_eq!(session.check("fn (").stats(), Vec::new());
}
