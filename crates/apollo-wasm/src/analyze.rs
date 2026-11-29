use apollo_elab::{ArmStatus, GoalOrigin, ItemKind};
use apollo_query::{Analysis, ItemStatus, Severity, analyze};
use apollo_syntax::{Span, line_col};

use crate::{json_escape, version};

struct Offsets {
    table: Vec<usize>,
}

impl Offsets {
    fn new(source: &str) -> Self {
        let mut table = Vec::with_capacity(source.len() + 1);
        let mut units = 0;
        for ch in source.chars() {
            for _ in 0..ch.len_utf8() {
                table.push(units);
            }
            units += ch.len_utf16();
        }
        table.push(units);
        Self { table }
    }

    fn at(&self, byte: usize) -> usize {
        self.table[byte.min(self.table.len() - 1)]
    }
}

fn text(value: &str) -> String {
    format!("\"{}\"", json_escape(value))
}

fn optional(value: Option<&str>) -> String {
    value.map_or_else(|| "null".to_owned(), text)
}

fn list(items: impl Iterator<Item = String>) -> String {
    format!("[{}]", items.collect::<Vec<_>>().join(","))
}

struct Writer<'a> {
    source: &'a str,
    offsets: Offsets,
}

impl Writer<'_> {
    fn range(&self, span: Span) -> String {
        format!(
            "\"start\":{},\"end\":{}",
            self.offsets.at(span.start),
            self.offsets.at(span.end)
        )
    }

    fn place(&self, span: Span) -> String {
        let loc = line_col(self.source, span.start);
        format!(
            "{},\"line\":{},\"column\":{}",
            self.range(span),
            loc.line,
            loc.col
        )
    }

    fn diagnostics(&self, analysis: &Analysis) -> String {
        list(analysis.diagnostics().into_iter().map(|d| {
            let severity = match d.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
            };
            format!(
                "{{\"severity\":\"{severity}\",{},\"message\":{},\"item\":{}}}",
                self.place(d.span),
                text(&d.message),
                optional(d.item.as_deref())
            )
        }))
    }

    fn outline(&self, analysis: &Analysis) -> String {
        list(analysis.outline().into_iter().map(|item| {
            let kind = match item.kind {
                ItemKind::Fn => "fn",
                ItemKind::Theorem => "theorem",
                ItemKind::Enum => "enum",
                ItemKind::Struct => "struct",
            };
            let status = match item.status {
                ItemStatus::Checked => "checked",
                ItemStatus::Failed => "failed",
                ItemStatus::Holes => "holes",
            };
            format!(
                "{{\"name\":{},\"kind\":\"{kind}\",\"status\":\"{status}\",{},\"signature\":{}}}",
                text(&item.name),
                self.place(item.name_span),
                optional(item.signature.as_deref())
            )
        }))
    }

    fn goals(&self, analysis: &Analysis) -> String {
        list(analysis.goals().into_iter().map(|goal| {
            let (origin, label) = match &goal.origin {
                GoalOrigin::Hole(name) => ("hole", name.as_deref()),
                GoalOrigin::Auto => ("auto", None),
                GoalOrigin::Arm(ctor) => ("arm", Some(ctor.as_str())),
                GoalOrigin::Inferred => ("inferred", None),
            };
            let locals = list(goal.locals.iter().map(|l| {
                format!(
                    "{{\"name\":{},\"mult\":\"{}\",\"ty\":{}}}",
                    text(&l.name),
                    l.mult,
                    text(&l.ty)
                )
            }));
            format!(
                "{{\"origin\":\"{origin}\",\"label\":{},{},\"expected\":{},\"solution\":{},\"locals\":{locals}}}",
                optional(label),
                self.place(goal.span),
                optional(goal.expected.as_deref()),
                optional(goal.solution.as_deref())
            )
        }))
    }

    fn types(&self, analysis: &Analysis) -> String {
        let facts = analysis
            .report()
            .items
            .iter()
            .flat_map(|item| &item.facts.types);
        list(facts.map(|ty| {
            let mult = ty.mult.map(|m| m.to_string());
            format!(
                "{{{},\"ty\":{},\"mult\":{}}}",
                self.range(ty.span),
                text(&ty.ty),
                optional(mult.as_deref())
            )
        }))
    }

    fn matches(&self, analysis: &Analysis) -> String {
        let facts = analysis
            .report()
            .items
            .iter()
            .flat_map(|item| &item.facts.matches);
        list(facts.map(|trace| {
            let arms = list(trace.arms.iter().map(|arm| {
                let status = match arm.status {
                    ArmStatus::Written => "written",
                    ArmStatus::Absurd => "absurd",
                    ArmStatus::Omitted => "omitted",
                    ArmStatus::Missing => "missing",
                };
                format!("{{\"ctor\":{},\"status\":\"{status}\"}}", text(&arm.ctor))
            }));
            format!(
                "{{{},\"scrutinee\":{},\"motive\":{},\"explicit\":{},\"generalized\":{},\"arms\":{arms}}}",
                self.place(trace.span),
                text(&trace.scrutinee),
                text(&trace.motive),
                trace.explicit,
                list(trace.generalized.iter().map(|name| text(name)))
            )
        }))
    }
}

#[must_use]
pub fn analyze_source_json(source: &str) -> String {
    let analysis = analyze(source);
    let writer = Writer {
        source,
        offsets: Offsets::new(source),
    };
    let trust = analysis.trust();
    let (rust, rust_error) = match analysis.rust() {
        Ok((code, _)) => (text(code), "null".to_owned()),
        Err(err) => ("null".to_owned(), text(&err.to_string())),
    };
    let ok = analysis
        .diagnostics()
        .iter()
        .all(|d| d.severity != Severity::Error);
    format!(
        "{{\"ok\":{ok},\"version\":{},\"diagnostics\":{},\"outline\":{},\"goals\":{},\"types\":{},\"matches\":{},\"trust\":{{\"functions\":{},\"theorems\":{},\"data_types\":{},\"auto_proofs\":{},\"failed\":{},\"holes\":{}}},\"rust\":{rust},\"rust_error\":{rust_error}}}",
        text(version()),
        writer.diagnostics(&analysis),
        writer.outline(&analysis),
        writer.goals(&analysis),
        writer.types(&analysis),
        writer.matches(&analysis),
        trust.functions,
        trust.theorems,
        trust.data_types,
        trust.auto_proofs,
        trust.failed,
        trust.holes,
    )
}

#[cfg(test)]
mod tests {
    use super::{Offsets, analyze_source_json};

    const SAMPLE: &str = "// ω\nfn f(1 n: Nat) -> Nat { match n { zero => ?a, succ(k, ih) => ih } }\ntheorem t(0 a: Nat) -> Path(_ => Nat, a + zero, a) { auto }\nfn g() -> Nat { nope }\nenum C { A }";

    const EXPECTED: &str = "{\"ok\":false,\"version\":\"0.14.0\",\"diagnostics\":[{\"severity\":\"error\",\"start\":47,\"end\":49,\"line\":2,\"column\":43,\"message\":\"'f' has 1 unfilled hole\",\"item\":\"f\"},{\"severity\":\"error\",\"start\":149,\"end\":153,\"line\":4,\"column\":17,\"message\":\"unknown identifier 'nope'\",\"item\":\"g\"}],\"outline\":[{\"name\":\"f\",\"kind\":\"fn\",\"status\":\"holes\",\"start\":8,\"end\":9,\"line\":2,\"column\":4,\"signature\":null},{\"name\":\"t\",\"kind\":\"theorem\",\"status\":\"checked\",\"start\":81,\"end\":82,\"line\":3,\"column\":9,\"signature\":\"(0 a: Nat) -> Path(_ => Nat, a + zero, a)\"},{\"name\":\"g\",\"kind\":\"fn\",\"status\":\"failed\",\"start\":136,\"end\":137,\"line\":4,\"column\":4,\"signature\":null},{\"name\":\"C\",\"kind\":\"enum\",\"status\":\"checked\",\"start\":161,\"end\":162,\"line\":5,\"column\":6,\"signature\":null}],\"goals\":[{\"origin\":\"arm\",\"label\":\"zero\",\"start\":47,\"end\":49,\"line\":2,\"column\":43,\"expected\":\"Nat\",\"solution\":null,\"locals\":[{\"name\":\"n\",\"mult\":\"1\",\"ty\":\"Nat\"}]},{\"origin\":\"hole\",\"label\":\"a\",\"start\":47,\"end\":49,\"line\":2,\"column\":43,\"expected\":\"Nat\",\"solution\":null,\"locals\":[{\"name\":\"n\",\"mult\":\"1\",\"ty\":\"Nat\"}]},{\"origin\":\"arm\",\"label\":\"succ\",\"start\":66,\"end\":68,\"line\":2,\"column\":62,\"expected\":\"Nat\",\"solution\":null,\"locals\":[{\"name\":\"n\",\"mult\":\"1\",\"ty\":\"Nat\"},{\"name\":\"k\",\"mult\":\"ω\",\"ty\":\"Nat\"},{\"name\":\"ih\",\"mult\":\"ω\",\"ty\":\"Nat\"}]},{\"origin\":\"auto\",\"label\":null,\"start\":126,\"end\":130,\"line\":3,\"column\":54,\"expected\":\"Path(_ => Nat, a + zero, a)\",\"solution\":null,\"locals\":[{\"name\":\"a\",\"mult\":\"0\",\"ty\":\"Nat\"}]}],\"types\":[{\"start\":15,\"end\":18,\"ty\":\"Type 0\",\"mult\":null},{\"start\":23,\"end\":26,\"ty\":\"Type 0\",\"mult\":null},{\"start\":35,\"end\":36,\"ty\":\"Nat\",\"mult\":\"1\"},{\"start\":66,\"end\":68,\"ty\":\"Nat\",\"mult\":\"ω\"},{\"start\":29,\"end\":70,\"ty\":\"Nat\",\"mult\":null},{\"start\":88,\"end\":91,\"ty\":\"Type 0\",\"mult\":null},{\"start\":106,\"end\":109,\"ty\":\"Type 0\",\"mult\":null},{\"start\":111,\"end\":112,\"ty\":\"Nat\",\"mult\":\"0\"},{\"start\":115,\"end\":119,\"ty\":\"Nat\",\"mult\":null},{\"start\":111,\"end\":119,\"ty\":\"Nat\",\"mult\":null},{\"start\":121,\"end\":122,\"ty\":\"Nat\",\"mult\":\"0\"},{\"start\":96,\"end\":123,\"ty\":\"Type 0\",\"mult\":null},{\"start\":126,\"end\":130,\"ty\":\"Path(_ => Nat, a + zero, a)\",\"mult\":null},{\"start\":143,\"end\":146,\"ty\":\"Type 0\",\"mult\":null}],\"matches\":[{\"start\":29,\"end\":70,\"line\":2,\"column\":25,\"scrutinee\":\"n\",\"motive\":\"|x| Nat\",\"explicit\":false,\"generalized\":[],\"arms\":[{\"ctor\":\"zero\",\"status\":\"written\"},{\"ctor\":\"succ\",\"status\":\"written\"}]}],\"trust\":{\"functions\":0,\"theorems\":1,\"data_types\":1,\"auto_proofs\":1,\"failed\":2,\"holes\":1},\"rust\":\"#![no_std]\\n#![forbid(unsafe_code)]\\n\\n#[derive(Clone)]\\npub enum C {\\n    A,\\n}\\n\",\"rust_error\":null}";

    #[test]
    fn reports_analysis_as_json_with_utf16_offsets() {
        assert_eq!(analyze_source_json(SAMPLE), EXPECTED);
    }
    #[test]
    fn reports_every_status_kind_and_extraction_failure() {
        let src = "enum W(0 A: Type 0) : (0 n: Nat) { Nil : W(A, zero), Cons(0 m: Nat, ω h: A, 1 t: W(A, m)) : W(A, succ(m)) }
enum Opt { None, Some(1 v: Nat) }
struct P { 1 x: Nat }
fn hd(0 A: Type 0, 0 n: Nat, ω v: W(A, succ(n))) -> A { match v { W::Cons(_, h, t) => h } }
fn hd2(0 A: Type 0, 0 n: Nat, ω v: W(A, succ(n))) -> A { match v { W::Nil => (), W::Cons(_, h, t) => h } }
fn miss(1 o: Opt) -> Nat { match o { Opt::None => zero } }
fn mk(0 A: Type 0, ω a: A) -> W(A, succ(zero)) { W::Cons(_, a, W::Nil) }
fn transport(0 A: Type 0, 0 B: Type 0, 0 p: Path(_ => Type 0, A, B), 1 x: A) -> B { coe(i => p @ i, 0, 1, x) }";
        let json = analyze_source_json(src);
        for needle in [
            "{\"ctor\":\"Nil\",\"status\":\"omitted\"}",
            "{\"ctor\":\"Nil\",\"status\":\"absurd\"}",
            "{\"ctor\":\"Some\",\"status\":\"missing\"}",
            "\"kind\":\"struct\"",
            "\"origin\":\"inferred\",\"label\":null",
            "\"solution\":\"zero\"",
            "\"severity\":\"warning\"",
            "\"rust\":null,\"rust_error\":\"in 'transport': cannot extract",
            "\"generalized\":[]",
        ] {
            assert!(json.contains(needle), "{needle} not in {json}");
        }
        let clean = analyze_source_json("fn id(1 n: Nat) -> Nat { n }");
        assert!(clean.starts_with("{\"ok\":true,"));
        assert!(clean.contains("\"functions\":1"));
        assert_eq!(
            crate::run_command("analyze", "fn id(1 n: Nat) -> Nat { n }"),
            clean
        );
    }

    #[test]
    fn maps_byte_offsets_to_utf16_units() {
        let offsets = Offsets::new("aω😀b");
        let units: Vec<usize> = (0..=8).map(|byte| offsets.at(byte)).collect();
        assert_eq!(units, [0, 1, 1, 2, 2, 2, 2, 4, 5]);
        assert_eq!(offsets.at(99), 5);
    }
}
