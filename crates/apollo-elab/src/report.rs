use std::collections::HashSet;

use apollo_kernel::nbe::quote;
use apollo_kernel::{InductiveId, Multiplicity, TermArena, TermId, TypeError, infer};
use apollo_syntax::{DataKind, DeclKind, Expr, ModuleItem, ParseError, Span, parse_module};

use crate::{CheckedData, CheckedDecl, CheckedModule, ElabError, Elaborator, Facts, Target};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ItemKind {
    Fn,
    Theorem,
    Enum,
    Struct,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Checked {
    Decl(CheckedDecl),
    Data(CheckedData),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DepState {
    Decl { ty: TermId, body: TermId },
    Data(InductiveId),
    Failed,
    Absent,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ItemReport {
    pub name: String,
    pub kind: ItemKind,
    pub span: Span,
    pub name_span: Span,
    pub checked: Option<Checked>,
    pub error: Option<ElabError>,
    pub facts: Facts,
    pub deps: Vec<(String, DepState)>,
}

impl ItemReport {
    #[must_use]
    pub fn shifted(&self, delta: isize) -> Self {
        let mut out = self.clone();
        out.span = self.span.shifted(delta);
        out.name_span = self.name_span.shifted(delta);
        out.error = self.error.as_ref().map(|err| err.shifted(delta));
        out.facts = self.facts.shifted(delta);
        match &mut out.checked {
            Some(Checked::Decl(decl)) => {
                decl.span = decl.span.shifted(delta);
                decl.name_span = decl.name_span.shifted(delta);
            }
            Some(Checked::Data(data)) => {
                data.span = data.span.shifted(delta);
                data.name_span = data.name_span.shifted(delta);
                for ctor in &mut data.ctors {
                    ctor.span = ctor.span.shifted(delta);
                    ctor.name_span = ctor.name_span.shifted(delta);
                }
            }
            None => {}
        }
        out
    }
}

#[derive(Debug, Clone)]
pub struct CheckReport {
    pub module: CheckedModule,
    pub items: Vec<ItemReport>,
    pub parse_error: Option<ParseError>,
}

impl CheckReport {
    #[must_use]
    pub fn errors(&self) -> Vec<ElabError> {
        self.parse_error
            .iter()
            .cloned()
            .map(ElabError::Parse)
            .chain(self.items.iter().filter_map(|item| item.error.clone()))
            .collect()
    }

    #[must_use]
    pub fn is_ok(&self) -> bool {
        self.parse_error.is_none() && self.items.iter().all(|item| item.error.is_none())
    }
}

pub struct Checker {
    elab: Elaborator,
    failed: HashSet<String>,
    decls: Vec<CheckedDecl>,
}

impl std::fmt::Debug for Checker {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Checker")
            .field("decls", &self.decls.len())
            .field("failed", &self.failed.len())
            .finish_non_exhaustive()
    }
}

impl Default for Checker {
    fn default() -> Self {
        Self::new()
    }
}

fn item_header(item: &ModuleItem) -> (String, ItemKind, Span, Span) {
    match item {
        ModuleItem::Decl(decl) => {
            let kind = match decl.kind {
                DeclKind::Fn => ItemKind::Fn,
                DeclKind::Theorem => ItemKind::Theorem,
            };
            (decl.name.clone(), kind, decl.span, decl.name_span)
        }
        ModuleItem::Data(data) => {
            let kind = match data.kind {
                DataKind::Enum => ItemKind::Enum,
                DataKind::Struct => ItemKind::Struct,
            };
            (data.name.clone(), kind, data.span, data.name_span)
        }
    }
}

fn link_uses(facts: &mut Facts) {
    for usage in &mut facts.usages {
        usage.use_spans = facts
            .resolutions
            .iter()
            .filter(|res| {
                matches!(&res.target, Target::Local { binder_span, .. } if *binder_span == usage.binder_span)
            })
            .map(|res| res.use_span)
            .collect();
    }
}

impl Checker {
    #[must_use]
    pub fn new() -> Self {
        Self::with_arena(TermArena::new())
    }

    #[must_use]
    pub fn with_arena(arena: TermArena) -> Self {
        Self {
            elab: Elaborator::with_arena(arena),
            failed: HashSet::new(),
            decls: Vec::new(),
        }
    }

    pub const fn set_recording(&mut self, recording: bool) {
        self.elab.recording = recording;
    }

    #[must_use]
    pub fn dep_state(&self, name: &str) -> DepState {
        if let Some(&(ty, body)) = self.elab.globals.get(name) {
            return DepState::Decl { ty, body };
        }
        if let Some(data) = self.elab.data_map.get(name) {
            return DepState::Data(data.id);
        }
        if self.failed.contains(name) {
            return DepState::Failed;
        }
        DepState::Absent
    }

    pub fn check_item(&mut self, item: &ModuleItem) -> ItemReport {
        let (name, kind, span, name_span) = item_header(item);
        let own = self.dep_state(&name);
        self.elab.facts = Facts::default();
        self.elab.holes.clear();
        self.elab.deps = vec![name.clone()];
        let result = match item {
            ModuleItem::Decl(decl) => self.elab.check_decl(decl).map(Checked::Decl),
            ModuleItem::Data(data) => self.elab.check_data_decl(data).map(Checked::Data),
        };
        self.elab.reset_scope();
        let mut facts = std::mem::take(&mut self.elab.facts);
        link_uses(&mut facts);
        let mut seen = HashSet::new();
        let names = std::mem::take(&mut self.elab.deps);
        let mut deps = Vec::new();
        for dep in names {
            if seen.insert(dep.clone()) {
                let state = if dep == name {
                    own
                } else {
                    self.dep_state(&dep)
                };
                deps.push((dep, state));
            }
        }
        let (checked, error) = match result {
            Ok(checked) => (Some(checked), None),
            Err(err) => (None, Some(self.depends_on_failed(err))),
        };
        let report = ItemReport {
            name,
            kind,
            span,
            name_span,
            checked,
            error,
            facts,
            deps,
        };
        self.note(&report);
        report
    }

    fn depends_on_failed(&self, err: ElabError) -> ElabError {
        match err {
            ElabError::UnknownName { name, span } if self.failed.contains(&name) => {
                ElabError::DependsOnFailed { name, span }
            }
            other => other,
        }
    }

    fn note(&mut self, report: &ItemReport) {
        match &report.checked {
            Some(Checked::Decl(decl)) => self.decls.push(decl.clone()),
            Some(Checked::Data(_)) => {}
            None => {
                let _ = self.failed.insert(report.name.clone());
            }
        }
    }

    pub fn restore(&mut self, report: &ItemReport) {
        match &report.checked {
            Some(Checked::Decl(decl)) => {
                let _ = self
                    .elab
                    .globals
                    .insert(decl.name.clone(), (decl.ty, decl.body));
                let _ = self
                    .elab
                    .global_terms
                    .insert((decl.body, decl.ty), decl.name.clone());
            }
            Some(Checked::Data(data)) => {
                let _ = self.elab.data_map.insert(data.name.clone(), data.clone());
                self.elab.data_decls.push(data.clone());
            }
            None => {}
        }
        self.note(report);
    }

    #[must_use]
    pub const fn arena_len(&self) -> usize {
        self.elab.arena.len()
    }

    #[must_use]
    pub fn finish(self) -> CheckedModule {
        CheckedModule {
            arena: self.elab.arena,
            data_decls: self.elab.data_decls,
            decls: self.decls,
        }
    }
}

impl Elaborator {
    pub(crate) fn reset_scope(&mut self) {
        for _ in 0..self.locals.len() {
            self.pop_binding();
        }
        self.pending_inductive = None;
    }
}

#[derive(Debug, Clone)]
pub struct Elaborated {
    pub module: CheckedModule,
    pub term: TermId,
    pub ty: TermId,
}

pub fn elaborate_in(module: &CheckedModule, expr: &Expr) -> Result<Elaborated, ElabError> {
    let mut elab = Elaborator::with_arena(module.arena.clone());
    for decl in &module.decls {
        let _ = elab.globals.insert(decl.name.clone(), (decl.ty, decl.body));
        let _ = elab
            .global_terms
            .insert((decl.body, decl.ty), decl.name.clone());
    }
    for data in &module.data_decls {
        let _ = elab.data_map.insert(data.name.clone(), data.clone());
    }
    elab.data_decls.clone_from(&module.data_decls);
    "<expression>".clone_into(&mut elab.decl_name);
    let term = elab.elab_expr(expr, None)?;
    elab.check_holes()?;
    let type_err = |err| ElabError::Type {
        decl: "<expression>".to_owned(),
        err,
        span: expr.span,
    };
    let (ty_val, _) =
        infer(&elab.arena, &mut elab.ctx, Multiplicity::Zero, term).map_err(type_err)?;
    let ty = quote(&mut elab.arena, 0, &ty_val).map_err(|err| type_err(TypeError::Eval(err)))?;
    Ok(Elaborated {
        module: CheckedModule {
            arena: elab.arena,
            data_decls: module.data_decls.clone(),
            decls: module.decls.clone(),
        },
        term,
        ty,
    })
}

#[must_use]
pub fn check_source_all(source: &str) -> CheckReport {
    let mut checker = Checker::new();
    checker.set_recording(true);
    match parse_module(source) {
        Ok(module) => {
            let items = module
                .items
                .iter()
                .map(|item| checker.check_item(item))
                .collect();
            CheckReport {
                module: checker.finish(),
                items,
                parse_error: None,
            }
        }
        Err(err) => CheckReport {
            module: checker.finish(),
            items: Vec::new(),
            parse_error: Some(err),
        },
    }
}
