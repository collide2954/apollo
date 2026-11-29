use apollo_kernel::nbe::{Value, quote};
use apollo_kernel::{Multiplicity, TermId, check, infer};
use apollo_syntax::{Expr, ExprKind, Span};

use crate::{
    BinderUsage, Elaborator, Goal, GoalLocal, GoalOrigin, Printer, Resolution, Target, TypeAt,
};

impl Elaborator {
    pub(crate) fn printer(&self) -> Printer<'_> {
        Printer {
            arena: &self.arena,
            data: &self.data_decls,
            globals: &self.global_terms,
        }
    }

    pub(crate) fn show_term(&self, id: TermId) -> String {
        self.printer().show(id, &self.locals)
    }

    pub(crate) fn show_value(&mut self, value: &Value) -> Option<String> {
        let id = quote(&mut self.arena, self.ctx.depth(), value).ok()?;
        Some(self.show_term(id))
    }

    fn goal_locals(&mut self) -> Vec<GoalLocal> {
        let mut out = Vec::with_capacity(self.locals.len());
        for idx in 0..self.locals.len() {
            if self.locals[idx] == "_" || Self::hidden_name(&self.locals[idx]) {
                continue;
            }
            let ty = self.ctx.types()[idx].clone();
            out.push(GoalLocal {
                name: self.locals[idx].clone(),
                ty: self.show_value(&ty).unwrap_or_default(),
                mult: self.local_mults[idx],
            });
        }
        out
    }

    pub(crate) fn record_goal(
        &mut self,
        span: Span,
        origin: GoalOrigin,
        expected: Option<&Value>,
        solution: Option<String>,
    ) {
        if !self.recording {
            return;
        }
        let expected = expected.and_then(|ty| self.show_value(ty));
        let locals = self.goal_locals();
        self.facts.goals.push(Goal {
            span,
            origin,
            expected,
            locals,
            solution,
        });
    }

    pub(crate) fn record_resolution(&mut self, use_span: Span, target: Target) {
        if self.recording {
            self.facts.resolutions.push(Resolution { use_span, target });
        }
    }

    pub(crate) fn record_data(&mut self, name: &str, span: Span) {
        self.deps.push(name.to_owned());
        self.record_resolution(span, Target::Data(name.to_owned()));
    }

    pub(crate) fn record_ctor(&mut self, type_name: &str, ctor_name: &str, span: Span) {
        self.deps.push(type_name.to_owned());
        self.record_resolution(
            span,
            Target::Ctor {
                data: type_name.to_owned(),
                ctor: ctor_name.to_owned(),
            },
        );
    }

    pub(crate) fn record_type(&mut self, expr: &Expr, id: TermId, expected: Option<&Value>) {
        let ty = match expected {
            Some(ty) => Some(ty.clone()),
            None => infer(&self.arena, &mut self.ctx, Multiplicity::Zero, id)
                .ok()
                .map(|(ty, _)| ty),
        };
        let Some(text) = ty.and_then(|ty| self.show_value(&ty)) else {
            return;
        };
        let mult = match &expr.kind {
            ExprKind::Var(name) => self
                .locals
                .iter()
                .rposition(|local| local == name)
                .map(|pos| self.local_mults[pos]),
            _ => None,
        };
        self.facts.types.push(TypeAt {
            span: expr.span,
            ty: text,
            mult,
        });
    }

    pub(crate) fn record_usages(&mut self, first: u32, body: TermId, expected: Option<&Value>) {
        if !self.recording {
            return;
        }
        let depth = self.ctx.depth();
        let usage = match expected {
            Some(ty) => check(&self.arena, &mut self.ctx, Multiplicity::One, body, ty).ok(),
            None => infer(&self.arena, &mut self.ctx, Multiplicity::One, body)
                .ok()
                .map(|(_, usage)| usage),
        };
        for idx in first as usize..depth as usize {
            let Some(binder_span) = self.local_spans[idx] else {
                continue;
            };
            if self.locals[idx] == "_"
                || Self::hidden_name(&self.locals[idx])
                || matches!(self.ctx.types()[idx], Value::Interval)
            {
                continue;
            }
            self.facts.usages.push(BinderUsage {
                name: self.locals[idx].clone(),
                binder_span,
                declared: self.local_mults[idx],
                actual: usage.as_ref().and_then(|u| u.as_slice().get(idx).copied()),
                use_spans: Vec::new(),
            });
        }
    }
}
