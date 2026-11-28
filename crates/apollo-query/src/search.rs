use apollo_elab::{
    CheckedModule, ElabError, Elaborated, elaborate_in, pretty_decl_type, term_node,
};

use crate::Analysis;
use apollo_kernel::{Index, Multiplicity, Term, TermArena, TermId};
use apollo_syntax::{Expr, ExprKind, Ident, MultAst, Param, Span, parse_expr};

const MAX_FREE: usize = 8;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchHit {
    pub name: String,
    pub signature: String,
    pub span: Span,
}

fn bind_free(expr: Expr, name: &str) -> Expr {
    let span = expr.span;
    Expr {
        kind: ExprKind::Pi {
            params: vec![Param {
                mult: MultAst::Zero,
                name: Ident::new(name, span),
                ty: Expr {
                    kind: ExprKind::Universe(0),
                    span,
                },
                span,
            }],
            codomain: Box::new(expr),
        },
        span,
    }
}

fn elaborate_query(module: &CheckedModule, source: &str) -> Result<Elaborated, ElabError> {
    let mut expr = parse_expr(source)?;
    for _ in 0..MAX_FREE {
        match elaborate_in(module, &expr) {
            Err(ElabError::UnknownName { name, .. }) => expr = bind_free(expr, &name),
            other => return other,
        }
    }
    elaborate_in(module, &expr)
}

fn strip_type_params(arena: &TermArena, mut ty: TermId) -> (u32, TermId) {
    let mut count = 0;
    while let Some(Term::Pi {
        mult: Multiplicity::Zero,
        domain,
        codomain,
    }) = arena.get(ty)
    {
        if !matches!(arena.get(*domain), Some(Term::Universe(_))) {
            break;
        }
        count += 1;
        ty = *codomain;
    }
    (count, ty)
}

fn same_head(left: &Term, right: &Term) -> bool {
    match (left, right) {
        (Term::Data { id: a, .. }, Term::Data { id: b, .. })
        | (Term::DataElim { id: a, .. }, Term::DataElim { id: b, .. }) => a == b,
        (Term::Ctor { id: a, ctor: c, .. }, Term::Ctor { id: b, ctor: d, .. }) => a == b && c == d,
        _ => std::mem::discriminant(left) == std::mem::discriminant(right),
    }
}

struct Matcher<'a> {
    module: &'a CheckedModule,
    left: Vec<Option<(TermId, u32)>>,
    right: Vec<Option<(TermId, u32)>>,
}

impl Matcher<'_> {
    fn var(&self, id: TermId) -> Option<u32> {
        match self.module.arena.get(id) {
            Some(Term::Var(Index(index))) => Some(*index),
            _ => None,
        }
    }

    fn closed(&self, id: TermId, binders: u32) -> bool {
        if let Some(index) = self.var(id) {
            return index < binders;
        }
        term_node(self.module, id).is_some_and(|node| {
            node.children
                .iter()
                .all(|child| self.closed(child.id, binders + child.binders))
        })
    }

    fn bindable(&self, id: TermId, depth: u32) -> bool {
        self.var(id)
            .map_or_else(|| self.closed(id, 0), |index| index >= depth)
    }

    fn equal(&self, a: TermId, a_base: u32, b: TermId, b_base: u32, local: u32) -> bool {
        match (self.var(a), self.var(b)) {
            (Some(i), Some(k)) if i < local || k < local => i == k,
            (Some(i), Some(k)) => {
                i64::from(a_base) - i64::from(i) == i64::from(b_base) - i64::from(k)
            }
            (None, None) => self.same_children(a, b, |m, x, y, binders| {
                m.equal(x, a_base, y, b_base, local + binders)
            }),
            _ => false,
        }
    }

    fn same_children(
        &self,
        a: TermId,
        b: TermId,
        mut each: impl FnMut(&Self, TermId, TermId, u32) -> bool,
    ) -> bool {
        let arena = &self.module.arena;
        let (Some(left), Some(right)) = (arena.get(a), arena.get(b)) else {
            return false;
        };
        if !same_head(left, right) {
            return false;
        }
        let (Some(ln), Some(rn)) = (term_node(self.module, a), term_node(self.module, b)) else {
            return false;
        };
        ln.children.len() == rn.children.len()
            && ln
                .children
                .iter()
                .zip(&rn.children)
                .all(|(x, y)| each(self, x.id, y.id, x.binders))
    }

    fn bind(&mut self, left: bool, var: u32, other: TermId, depth: u32) -> bool {
        let slots = if left {
            &mut self.left
        } else {
            &mut self.right
        };
        let Some(slot) = slots.get_mut(var as usize) else {
            return false;
        };
        if let Some((bound, at)) = *slot {
            return self.equal(bound, at, other, depth, 0);
        }
        *slot = Some((other, depth));
        true
    }

    fn unify(&mut self, a: TermId, b: TermId, depth: u32) -> bool {
        if let Some(i) = self.var(a).filter(|&i| i >= depth) {
            return self.bindable(b, depth) && self.bind(true, i - depth, b, depth);
        }
        if let Some(k) = self.var(b).filter(|&k| k >= depth) {
            return self.bindable(a, depth) && self.bind(false, k - depth, a, depth);
        }
        if let (Some(i), Some(k)) = (self.var(a), self.var(b)) {
            return i == k;
        }
        let pairs: Vec<(TermId, TermId, u32)> =
            match (term_node(self.module, a), term_node(self.module, b)) {
                (Some(ln), Some(rn)) if ln.children.len() == rn.children.len() => ln
                    .children
                    .iter()
                    .zip(&rn.children)
                    .map(|(x, y)| (x.id, y.id, x.binders))
                    .collect(),
                _ => return false,
            };
        let arena = &self.module.arena;
        let heads = arena
            .get(a)
            .zip(arena.get(b))
            .is_some_and(|(l, r)| same_head(l, r));
        heads
            && pairs
                .into_iter()
                .all(|(x, y, binders)| self.unify(x, y, depth + binders))
    }
}

impl Analysis {
    pub fn search(&self, source: &str) -> Result<Vec<SearchHit>, ElabError> {
        search(self.module(), source)
    }
}

fn search(module: &CheckedModule, source: &str) -> Result<Vec<SearchHit>, ElabError> {
    let done = elaborate_query(module, source)?;
    let module = &done.module;
    let (query_vars, query) = strip_type_params(&module.arena, done.term);
    let mut hits = Vec::new();
    for decl in &module.decls {
        let (decl_vars, body) = strip_type_params(&module.arena, decl.ty);
        let mut matcher = Matcher {
            module,
            left: vec![None; decl_vars as usize],
            right: vec![None; query_vars as usize],
        };
        if matcher.unify(body, query, 0) {
            hits.push(SearchHit {
                name: decl.name.clone(),
                signature: pretty_decl_type(module, &decl.name).unwrap_or_default(),
                span: decl.name_span,
            });
        }
    }
    Ok(hits)
}

#[cfg(test)]
mod tests {
    use apollo_elab::CheckedModule;
    use apollo_kernel::{CofTerm, TermArena};

    use super::Matcher;

    #[test]
    fn compares_child_counts_of_matching_heads() {
        let mut arena = TermArena::new();
        let nat = arena.nat();
        let zero = arena.zero();
        let d0 = arena.dim_zero();
        let d1 = arena.dim_one();
        let one = arena.hcom(nat, d0, d1, vec![(CofTerm::Top, zero)], zero);
        let two = arena.hcom(
            nat,
            d0,
            d1,
            vec![(CofTerm::Top, zero), (CofTerm::Top, zero)],
            zero,
        );
        let v0 = arena.var(apollo_kernel::Index(0));
        let v1 = arena.var(apollo_kernel::Index(1));
        let module = CheckedModule {
            arena,
            data_decls: Vec::new(),
            decls: Vec::new(),
        };
        let mut matcher = Matcher {
            module: &module,
            left: Vec::new(),
            right: Vec::new(),
        };
        assert!(matcher.unify(one, one, 0));
        assert!(!matcher.unify(one, two, 0));
        assert!(matcher.equal(one, 0, one, 0, 0));
        assert!(!matcher.equal(one, 0, two, 0, 0));
        assert!(!matcher.equal(v0, 0, v1, 1, 1));
        assert!(!matcher.equal(v1, 1, v0, 0, 1));
        assert!(!matcher.equal(v1, 1, v1, 2, 1));
        assert!(matcher.equal(v1, 1, v1, 1, 1));
        assert!(matcher.equal(v0, 3, v0, 5, 1));
    }
}
