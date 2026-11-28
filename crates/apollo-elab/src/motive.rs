use std::collections::HashSet;

use apollo_kernel::nbe::{Neutral, Value, conv, eval, quote};
use apollo_kernel::{
    CtorDecl, DeBruijnLevel, EvalError, Index, Multiplicity, TermArena, TermId, infer,
};

use crate::{ElabError, Elaborator, Reverted};

#[derive(Debug, Clone)]
enum IndexKind {
    Var(u32),
    Pattern(Value),
    Constant,
}

struct Cases<'a> {
    goal: TermId,
    level: TermId,
    unit: TermId,
    reverted: &'a [Reverted],
    arena: &'a mut TermArena,
}

fn leaves(arena: &TermArena, value: &Value, out: &mut Vec<u32>) -> bool {
    match value {
        Value::Zero | Value::True | Value::False => true,
        Value::Succ(pred) => leaves(arena, pred, out),
        Value::Ctor { id, args, .. } => {
            arena
                .get_inductive(*id)
                .is_some_and(|d| d.indices.is_empty() && !d.ctors.iter().any(CtorDecl::is_path))
                && args.iter().all(|arg| leaves(arena, arg, out))
        }
        Value::Neutral(neutral) => match **neutral {
            Neutral::Var(DeBruijnLevel(level)) => {
                out.push(level);
                true
            }
            _ => false,
        },
        _ => false,
    }
}

fn classify(arena: &TermArena, indices: &[Value]) -> Vec<IndexKind> {
    let mut used = HashSet::new();
    indices
        .iter()
        .map(|index| {
            let mut found = Vec::new();
            let fresh = leaves(arena, index, &mut found)
                && found.iter().all(|level| used.insert(*level))
                && found.len() == found.iter().collect::<HashSet<_>>().len();
            match (fresh, index) {
                (false, _) => IndexKind::Constant,
                (true, Value::Neutral(_)) => IndexKind::Var(found[0]),
                (true, pattern) => IndexKind::Pattern(pattern.clone()),
            }
        })
        .collect()
}

fn bind(env: &mut [Value], pending: &mut Vec<(u32, Value)>, pattern: &Value, level: u32) {
    match pattern {
        Value::Neutral(neutral) => {
            if let Neutral::Var(DeBruijnLevel(leaf)) = **neutral {
                env[leaf as usize] = Value::var(DeBruijnLevel(level));
            }
        }
        _ => pending.push((level, pattern.clone())),
    }
}

impl Cases<'_> {
    fn leaf(&mut self, depth: u32, env: &[Value]) -> Result<TermId, EvalError> {
        let mut env = env.to_vec();
        let mut doms = Vec::with_capacity(self.reverted.len());
        let mut inner = depth;
        for local in self.reverted {
            let dom = eval(self.arena, &env, local.ty)?;
            doms.push((local.mult, quote(self.arena, inner, &dom)?));
            env[local.level as usize] = Value::var(DeBruijnLevel(inner));
            inner += 1;
        }
        let goal = eval(self.arena, &env, self.goal)?;
        let mut body = quote(self.arena, inner, &goal)?;
        for (mult, dom) in doms.into_iter().rev() {
            body = self.arena.pi(mult, dom, body);
        }
        Ok(body)
    }

    fn build(
        &mut self,
        depth: u32,
        env: &[Value],
        pending: &[(u32, Value)],
    ) -> Result<TermId, EvalError> {
        let Some(((scrut_level, pattern), rest)) = pending.split_first() else {
            return self.leaf(depth, env);
        };
        let scrut = self.arena.var(Index(depth - 1 - scrut_level));
        match pattern {
            Value::Zero => {
                let base = self.build(depth, env, rest)?;
                Ok(self.arena.nat_elim(self.level, base, self.unit, scrut))
            }
            Value::Succ(pred) => {
                let (mut inner_env, mut inner) = (env.to_vec(), rest.to_vec());
                bind(&mut inner_env, &mut inner, pred, depth);
                let step = self.build(depth + 2, &inner_env, &inner)?;
                Ok(self.arena.nat_elim(self.level, self.unit, step, scrut))
            }
            Value::True | Value::False => {
                let hit = self.build(depth, env, rest)?;
                let (on_true, on_false) = if matches!(pattern, Value::True) {
                    (hit, self.unit)
                } else {
                    (self.unit, hit)
                };
                Ok(self.arena.bool_elim(self.level, on_true, on_false, scrut))
            }
            Value::Ctor {
                id,
                ctor,
                params,
                args,
            } => {
                let ctors = self
                    .arena
                    .get_inductive(*id)
                    .map_or_else(Vec::new, |d| d.ctors.clone());
                let mut param_ids = Vec::with_capacity(params.len());
                for param in params {
                    param_ids.push(quote(self.arena, depth, param)?);
                }
                let mut branches = Vec::with_capacity(ctors.len());
                for (c_idx, c_decl) in ctors.iter().enumerate() {
                    if c_idx != *ctor as usize {
                        branches.push(self.unit);
                        continue;
                    }
                    let (mut inner_env, mut inner) = (env.to_vec(), rest.to_vec());
                    for (offset, arg) in (depth..).zip(args) {
                        bind(&mut inner_env, &mut inner, arg, offset);
                    }
                    let arity = u32::try_from(c_decl.branch_arity()).unwrap_or(0);
                    branches.push(self.build(depth + arity, &inner_env, &inner)?);
                }
                Ok(self
                    .arena
                    .data_elim(*id, param_ids, self.level, branches, scrut))
            }
            _ => self.build(depth, env, rest),
        }
    }
}

fn pattern_leaves(arena: &TermArena, kinds: &[IndexKind]) -> Vec<u32> {
    let mut found = Vec::new();
    for kind in kinds {
        match kind {
            IndexKind::Var(level) => found.push(*level),
            IndexKind::Pattern(pattern) => {
                let _ = leaves(arena, pattern, &mut found);
            }
            IndexKind::Constant => {}
        }
    }
    found
}

impl Elaborator {
    fn reverted_locals(
        &mut self,
        moved: &[u32],
        scrut_level: Option<u32>,
    ) -> Result<Vec<Reverted>, EvalError> {
        let depth = self.ctx.depth();
        let fresh = Value::var(DeBruijnLevel(depth));
        let mut probe = self.env.clone();
        for &level in moved {
            probe[level as usize] = fresh.clone();
        }
        let mut reverted = Vec::new();
        for level in 0..depth {
            if moved.contains(&level)
                || scrut_level == Some(level)
                || self.locals[level as usize] == "_"
            {
                continue;
            }
            let ty = self.ctx.types()[level as usize].clone();
            let ty_id = quote(&mut self.arena, depth, &ty)?;
            let shifted = eval(&self.arena, &probe, ty_id)?;
            if conv(&self.arena, depth, &ty, &shifted)? {
                continue;
            }
            probe[level as usize] = fresh.clone();
            reverted.push(Reverted {
                level,
                mult: self.local_mults[level as usize],
                ty: ty_id,
            });
        }
        Ok(reverted)
    }

    pub(crate) fn generalize_motive(
        &mut self,
        goal: &Value,
        indices: &[Value],
        scrut_level: Option<u32>,
        span: apollo_syntax::Span,
    ) -> Result<(TermId, Vec<Reverted>), ElabError> {
        let depth = self.ctx.depth();
        let type_err = |decl: &str, err| ElabError::Type {
            decl: decl.to_owned(),
            err,
            span,
        };
        let goal_id = quote(&mut self.arena, depth, goal)
            .map_err(|err| type_err(&self.decl_name, apollo_kernel::TypeError::Eval(err)))?;
        let (goal_ty, _) = infer(&self.arena, &mut self.ctx, Multiplicity::Zero, goal_id)
            .map_err(|err| type_err(&self.decl_name, err))?;
        let Value::Universe(level) = goal_ty else {
            return Err(ElabError::InvalidMatch {
                message: "match result must be a type".to_owned(),
                span,
            });
        };
        let kinds = classify(&self.arena, indices);
        let mut env = self.env.clone();
        let mut pending = Vec::new();
        for (binder, kind) in (depth..).zip(&kinds) {
            match kind {
                IndexKind::Var(leaf) => env[*leaf as usize] = Value::var(DeBruijnLevel(binder)),
                IndexKind::Pattern(pattern) => pending.push((binder, pattern.clone())),
                IndexKind::Constant => {}
            }
        }
        let moved = pattern_leaves(&self.arena, &kinds);
        let reverted = self
            .reverted_locals(&moved, scrut_level)
            .map_err(|err| type_err(&self.decl_name, apollo_kernel::TypeError::Eval(err)))?;
        let width = u32::try_from(indices.len()).unwrap_or(0) + 1;
        let level_id = self.arena.universe(level);
        let unit = self.arena.unit();
        let mut cases = Cases {
            goal: goal_id,
            level: level_id,
            unit,
            reverted: &reverted,
            arena: &mut self.arena,
        };
        let motive = cases
            .build(depth + width, &env, &pending)
            .map_err(|err| type_err(&self.decl_name, apollo_kernel::TypeError::Eval(err)))?;
        Ok((motive, reverted))
    }
}
