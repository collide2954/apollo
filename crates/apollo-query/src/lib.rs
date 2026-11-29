mod search;
mod session;
mod stats;

use apollo_codegen::{CodegenError, EmittedItem, emit_module_with_map};
use apollo_elab::{
    BinderUsage, CheckReport, CheckedModule, ElabError, Goal, GoalOrigin, ItemKind, MatchTrace,
    Target, TypeAt, elaborate_in, pretty_decl_type, pretty_term,
};
use apollo_kernel::nbe::{eval, quote};
use apollo_syntax::{Span, parse_expr};

use std::time::Duration;

pub use search::SearchHit;
pub use session::Session;

#[must_use]
pub const fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub severity: Severity,
    pub message: String,
    pub item: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ItemStatus {
    Checked,
    Failed,
    Holes,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutlineItem {
    pub name: String,
    pub kind: ItemKind,
    pub span: Span,
    pub name_span: Span,
    pub status: ItemStatus,
    pub signature: Option<String>,
    pub ctors: Vec<(String, Span)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct TrustReport {
    pub functions: usize,
    pub theorems: usize,
    pub data_types: usize,
    pub auto_proofs: usize,
    pub failed: usize,
    pub holes: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ItemStats {
    pub name: String,
    pub check_time: Duration,
    pub core_nodes: usize,
    pub auto_proofs: usize,
    pub reused: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Normalized {
    pub term: String,
    pub ty: String,
}

type Rust = Result<(String, Vec<EmittedItem>), CodegenError>;

#[derive(Debug, Clone)]
pub struct Analysis {
    report: CheckReport,
    rust: Rust,
    times: Vec<(Duration, bool)>,
}

const fn contains(span: Span, offset: usize) -> bool {
    span.start <= offset && offset < span.end
}

const fn width(span: Span) -> usize {
    span.end - span.start
}

#[must_use]
pub fn analyze(source: &str) -> Analysis {
    Session::new().check(source).clone()
}

impl Analysis {
    pub(crate) fn new(report: CheckReport, times: Vec<(Duration, bool)>) -> Self {
        let rust = emit_module_with_map(&report.module);
        Self {
            report,
            rust,
            times,
        }
    }

    #[must_use]
    pub const fn report(&self) -> &CheckReport {
        &self.report
    }

    #[must_use]
    pub const fn module(&self) -> &CheckedModule {
        &self.report.module
    }

    #[must_use]
    pub fn rechecked(&self) -> usize {
        self.times.iter().filter(|(_, reused)| !reused).count()
    }

    #[must_use]
    pub fn reused(&self) -> usize {
        self.times.iter().filter(|(_, reused)| *reused).count()
    }

    #[must_use]
    pub const fn rust(&self) -> &Rust {
        &self.rust
    }

    #[must_use]
    pub fn diagnostics(&self) -> Vec<Diagnostic> {
        let mut out: Vec<Diagnostic> = self
            .report
            .parse_error
            .iter()
            .map(|err| Diagnostic {
                span: err.span(),
                severity: Severity::Error,
                message: format!("parse error: {err}"),
                item: None,
            })
            .collect();
        for item in &self.report.items {
            if let Some(err) = &item.error {
                out.push(Diagnostic {
                    span: err.span(),
                    severity: Severity::Error,
                    message: err.to_string(),
                    item: Some(item.name.clone()),
                });
            }
        }
        if let Err(err) = &self.rust
            && let Some(item) = self.report.items.iter().find(|i| i.name == err.decl())
        {
            out.push(Diagnostic {
                span: item.name_span,
                severity: Severity::Warning,
                message: err.to_string(),
                item: Some(item.name.clone()),
            });
        }
        out
    }
}

impl Analysis {
    fn facts(&self) -> impl Iterator<Item = &apollo_elab::Facts> {
        self.report.items.iter().map(|item| &item.facts)
    }

    #[must_use]
    pub fn outline(&self) -> Vec<OutlineItem> {
        self.report
            .items
            .iter()
            .map(|item| {
                let status = match &item.error {
                    None => ItemStatus::Checked,
                    Some(ElabError::UnfilledHoles { .. }) => ItemStatus::Holes,
                    Some(_) => ItemStatus::Failed,
                };
                let ctors = match &item.checked {
                    Some(apollo_elab::Checked::Data(data)) => data
                        .ctors
                        .iter()
                        .map(|c| (c.name.clone(), c.name_span))
                        .collect(),
                    _ => Vec::new(),
                };
                OutlineItem {
                    name: item.name.clone(),
                    kind: item.kind,
                    span: item.span,
                    name_span: item.name_span,
                    status,
                    signature: pretty_decl_type(&self.report.module, &item.name),
                    ctors,
                }
            })
            .collect()
    }

    #[must_use]
    pub fn goals(&self) -> Vec<&Goal> {
        self.facts().flat_map(|facts| &facts.goals).collect()
    }

    #[must_use]
    pub fn holes(&self) -> Vec<&Goal> {
        self.goals()
            .into_iter()
            .filter(|goal| matches!(goal.origin, GoalOrigin::Hole(_)))
            .collect()
    }

    #[must_use]
    pub fn goal_at(&self, offset: usize) -> Option<&Goal> {
        self.goals()
            .into_iter()
            .filter(|goal| contains(goal.span, offset))
            .min_by_key(|goal| width(goal.span))
    }

    #[must_use]
    pub fn type_at(&self, offset: usize) -> Option<&TypeAt> {
        self.facts()
            .flat_map(|facts| &facts.types)
            .filter(|ty| contains(ty.span, offset))
            .min_by_key(|ty| width(ty.span))
    }

    #[must_use]
    pub fn match_at(&self, offset: usize) -> Option<&MatchTrace> {
        self.facts()
            .flat_map(|facts| &facts.matches)
            .filter(|trace| contains(trace.span, offset))
            .min_by_key(|trace| width(trace.span))
    }

    #[must_use]
    pub fn usages(&self) -> Vec<&BinderUsage> {
        self.facts().flat_map(|facts| &facts.usages).collect()
    }

    #[must_use]
    pub fn usage_at(&self, offset: usize) -> Option<&BinderUsage> {
        self.usages().into_iter().find(|usage| {
            contains(usage.binder_span, offset)
                || usage.use_spans.iter().any(|&span| contains(span, offset))
        })
    }

    fn target_at(&self, offset: usize) -> Option<Target> {
        let used = self
            .facts()
            .flat_map(|facts| &facts.resolutions)
            .filter(|res| contains(res.use_span, offset))
            .min_by_key(|res| width(res.use_span));
        if let Some(res) = used {
            return Some(res.target.clone());
        }
        if let Some(usage) = self
            .usages()
            .into_iter()
            .find(|u| contains(u.binder_span, offset))
        {
            return Some(Target::Local {
                name: usage.name.clone(),
                binder_span: usage.binder_span,
            });
        }
        let item = self
            .report
            .items
            .iter()
            .find(|i| contains(i.name_span, offset));
        if let Some(item) = item {
            return Some(match item.kind {
                ItemKind::Fn | ItemKind::Theorem => Target::Decl(item.name.clone()),
                ItemKind::Enum | ItemKind::Struct => Target::Data(item.name.clone()),
            });
        }
        self.report.module.data_decls.iter().find_map(|data| {
            data.ctors
                .iter()
                .find(|c| {
                    contains(c.name_span, offset) && data.kind == apollo_syntax::DataKind::Enum
                })
                .map(|c| Target::Ctor {
                    data: data.name.clone(),
                    ctor: c.name.clone(),
                })
        })
    }

    fn target_span(&self, target: &Target) -> Option<Span> {
        match target {
            Target::Local { binder_span, .. } => Some(*binder_span),
            Target::Decl(name) | Target::Data(name) => self
                .report
                .items
                .iter()
                .find(|item| &item.name == name && item.checked.is_some())
                .map(|item| item.name_span),
            Target::Ctor { data, ctor } => self
                .report
                .module
                .data_decls
                .iter()
                .find(|d| &d.name == data)
                .and_then(|d| d.ctors.iter().find(|c| &c.name == ctor))
                .map(|c| c.name_span),
        }
    }

    #[must_use]
    pub fn definition_at(&self, offset: usize) -> Option<Span> {
        self.target_at(offset)
            .and_then(|target| self.target_span(&target))
    }

    #[must_use]
    pub fn references_at(&self, offset: usize) -> Vec<Span> {
        let Some(target) = self.target_at(offset) else {
            return Vec::new();
        };
        self.facts()
            .flat_map(|facts| &facts.resolutions)
            .filter(|res| res.target == target)
            .map(|res| res.use_span)
            .collect()
    }

    #[must_use]
    pub fn trust(&self) -> TrustReport {
        let mut report = TrustReport::default();
        for item in &self.report.items {
            report.auto_proofs += item.facts.auto_proofs;
            match (&item.error, item.kind) {
                (Some(ElabError::UnfilledHoles { count, .. }), _) => {
                    report.failed += 1;
                    report.holes += count;
                }
                (Some(_), _) => report.failed += 1,
                (None, ItemKind::Fn) => report.functions += 1,
                (None, ItemKind::Theorem) => report.theorems += 1,
                (None, ItemKind::Enum | ItemKind::Struct) => report.data_types += 1,
            }
        }
        report
    }

    pub fn normalize(&self, source: &str) -> Result<Normalized, ElabError> {
        let expr = parse_expr(source)?;
        let mut done = elaborate_in(&self.report.module, &expr)?;
        let eval_err = |err| ElabError::Type {
            decl: "<expression>".to_owned(),
            err: apollo_kernel::TypeError::Eval(err),
            span: expr.span,
        };
        let value = eval(&done.module.arena, &[], done.term).map_err(eval_err)?;
        let ty = eval(&done.module.arena, &[], done.ty).map_err(eval_err)?;
        let term_id = quote(&mut done.module.arena, 0, &value).map_err(eval_err)?;
        let ty_id = quote(&mut done.module.arena, 0, &ty).map_err(eval_err)?;
        Ok(Normalized {
            term: pretty_term(&done.module, term_id, &[]),
            ty: pretty_term(&done.module, ty_id, &[]),
        })
    }
}
#[cfg(test)]
mod tests;
