use std::collections::{HashMap, HashSet};

use apollo_kernel::nbe::{MultiClosure, Neutral, Value, conv, eval, quote};
use apollo_kernel::{
    CtorDecl, DeBruijnLevel, FieldDecl, Index, InductiveDecl, InductiveId, Level, Multiplicity,
    ParamDecl, PathBoundary, Term, TermId, TypeError, check_and_define_inductive, infer,
};
use apollo_syntax::{
    DataDecl, DataKind, Expr, ExprKind, Ident, MatchArm, MultAst, Param, Pattern, Span, VariantDecl,
};

use crate::{
    ArmStatus, ArmTrace, CheckedCtor, CheckedData, CheckedField, DataMatchSpec, ElabError,
    Elaborator, GoalOrigin, META_BASE, MatchTrace, Reverted, to_mult,
};

struct DataBranchSpec<'a> {
    id: InductiveId,
    c_idx: usize,
    ctor_name: &'a str,
    params: &'a [Value],
    motive_cl: &'a MultiClosure,
    binders: &'a [Ident],
    reverted: &'a [Reverted],
    body_expr: &'a Expr,
    span: Span,
}

fn data_indices(ty: &Value, param_count: usize) -> Vec<Value> {
    match ty {
        Value::Data { params, .. } => params
            .get(param_count..)
            .map_or_else(Vec::new, <[Value]>::to_vec),
        _ => Vec::new(),
    }
}

fn motive_at(
    arena: &apollo_kernel::TermArena,
    motive: &MultiClosure,
    indices: &[Value],
    scrut: Value,
) -> Result<Value, apollo_kernel::EvalError> {
    let mut args = indices.to_vec();
    args.push(scrut);
    motive.apply_many(arena, &args)
}

impl Elaborator {
    pub(crate) fn data_info(&self, id: InductiveId) -> Option<CheckedData> {
        self.data_decls.iter().find(|d| d.id == id).cloned()
    }

    pub(crate) fn check_data_decl(&mut self, data: &DataDecl) -> Result<CheckedData, ElabError> {
        if self.globals.contains_key(&data.name) || self.data_map.contains_key(&data.name) {
            return Err(ElabError::DuplicateDecl {
                name: data.name.clone(),
                span: data.span,
            });
        }
        self.decl_name.clone_from(&data.name);

        let self_id = self.arena.next_inductive_id();
        let placeholder_info = CheckedData {
            id: self_id,
            kind: data.kind,
            name: data.name.clone(),
            param_names: data.params.iter().map(|p| p.name.name.clone()).collect(),
            index_count: data.indices.len(),
            ctors: Vec::new(),
            span: data.span,
            name_span: data.name_span,
        };
        let _ = self.data_map.insert(data.name.clone(), placeholder_info);

        let built = self
            .build_inductive_decl(data, self_id)
            .and_then(|pair| self.check_holes().map(|()| pair));
        let (kernel_decl, mut checked_ctors) = match built {
            Ok(pair) => pair,
            Err(err) => {
                let _ = self.data_map.remove(&data.name);
                return Err(err);
            }
        };

        let id = match check_and_define_inductive(&mut self.arena, kernel_decl) {
            Ok(id) => id,
            Err(err) => {
                let _ = self.data_map.remove(&data.name);
                return Err(ElabError::Type {
                    decl: data.name.clone(),
                    err,
                    span: data.span,
                });
            }
        };

        if let Some(final_decl) = self.arena.get_inductive(id) {
            for (checked_ctor, k_ctor) in checked_ctors.iter_mut().zip(&final_decl.ctors) {
                for (checked_field, k_field) in checked_ctor.fields.iter_mut().zip(&k_ctor.fields) {
                    checked_field.is_recursive = k_field.is_recursive;
                }
            }
        }

        let checked = CheckedData {
            id,
            kind: data.kind,
            name: data.name.clone(),
            param_names: data.params.iter().map(|p| p.name.name.clone()).collect(),
            index_count: data.indices.len(),
            ctors: checked_ctors,
            span: data.span,
            name_span: data.name_span,
        };
        let _ = self.data_map.insert(data.name.clone(), checked.clone());
        self.data_decls.push(checked.clone());
        Ok(checked)
    }

    fn build_inductive_decl(
        &mut self,
        data: &DataDecl,
        self_id: InductiveId,
    ) -> Result<(InductiveDecl, Vec<CheckedCtor>), ElabError> {
        let (params, param_vars) = self.elab_telescope(&data.params)?;
        let res = self.elab_indices(data).and_then(|indices| {
            self.build_variants(data, self_id, &param_vars)
                .map(|ctors| (indices, ctors))
        });
        for _ in &data.params {
            self.pop_binding();
        }
        let (indices, (ctors, checked_ctors)) = res?;
        let level = Level::constant(data.level.unwrap_or(0));
        Ok((
            InductiveDecl {
                params,
                indices,
                level,
                ctors,
            },
            checked_ctors,
        ))
    }

    fn elab_telescope(
        &mut self,
        params: &[Param],
    ) -> Result<(Vec<ParamDecl>, Vec<Value>), ElabError> {
        let base = self.locals.len();
        let res = self.push_telescope(params);
        if res.is_err() {
            for _ in base..self.locals.len() {
                self.pop_binding();
            }
        }
        res
    }

    fn push_telescope(
        &mut self,
        params: &[Param],
    ) -> Result<(Vec<ParamDecl>, Vec<Value>), ElabError> {
        let mut decls = Vec::with_capacity(params.len());
        let mut vars = Vec::with_capacity(params.len());
        for param in params {
            let ty_id = self.elab_expr(&param.ty, None)?;
            let ty_val = self.eval_in_ctx(ty_id, param.span)?;
            vars.push(self.push_binder(&param.name, ty_val, Multiplicity::Many));
            decls.push(ParamDecl {
                mult: to_mult(param.mult),
                ty: ty_id,
            });
        }
        Ok((decls, vars))
    }

    fn elab_indices(&mut self, data: &DataDecl) -> Result<Vec<ParamDecl>, ElabError> {
        if let Some(index) = data.indices.iter().find(|p| p.mult != MultAst::Zero) {
            return Err(ElabError::InvalidData {
                message: format!(
                    "index '{}' of '{}' must be erased (multiplicity 0)",
                    index.name.name, data.name
                ),
                span: index.span,
            });
        }
        let (decls, _) = self.elab_telescope(&data.indices)?;
        for _ in &data.indices {
            self.pop_binding();
        }
        Ok(decls)
    }

    fn variant_indices(
        &mut self,
        data: &DataDecl,
        self_id: InductiveId,
        param_vars: &[Value],
        variant: &VariantDecl,
    ) -> Result<Vec<TermId>, ElabError> {
        let Some(result) = &variant.result else {
            if data.indices.is_empty() {
                return Ok(Vec::new());
            }
            return Err(ElabError::InvalidData {
                message: format!(
                    "variant '{}' of indexed type '{}' must declare its result type",
                    variant.name, data.name
                ),
                span: variant.span,
            });
        };
        let mismatch = ElabError::InvalidData {
            message: format!(
                "variant '{}' must return '{}' applied to its parameters",
                variant.name, data.name
            ),
            span: result.span,
        };
        let ty_id = self.elab_expr(result, None)?;
        let Value::Data { id, params: args } = self.eval_in_ctx(ty_id, result.span)? else {
            return Err(mismatch);
        };
        let depth = self.ctx.depth();
        let (params, indices) = args.split_at(param_vars.len().min(args.len()));
        let same_params = params
            .iter()
            .zip(param_vars)
            .all(|(actual, expected)| conv(&self.arena, depth, actual, expected) == Ok(true));
        if id != self_id || !same_params {
            return Err(mismatch);
        }
        let mut ids = Vec::with_capacity(indices.len());
        for index in indices {
            ids.push(
                quote(&mut self.arena, depth, index).map_err(|err| ElabError::Type {
                    decl: self.decl_name.clone(),
                    err: TypeError::Eval(err),
                    span: result.span,
                })?,
            );
        }
        Ok(ids)
    }

    fn build_variants(
        &mut self,
        data: &DataDecl,
        self_id: InductiveId,
        param_vars: &[Value],
    ) -> Result<(Vec<CtorDecl>, Vec<CheckedCtor>), ElabError> {
        let mut seen_variants = HashSet::new();
        let mut ctors = Vec::with_capacity(data.variants.len());
        let mut checked_ctors = Vec::with_capacity(data.variants.len());

        for variant in &data.variants {
            if !seen_variants.insert(variant.name.clone()) {
                return Err(ElabError::InvalidData {
                    message: format!("duplicate variant '{}'", variant.name),
                    span: variant.span,
                });
            }
            let mut fields = Vec::with_capacity(variant.fields.len());
            let mut checked_fields = Vec::with_capacity(variant.fields.len());
            let mut pushed = 0_usize;
            for field in &variant.fields {
                let ty_id = match self.elab_expr(&field.ty, None) {
                    Ok(id) => id,
                    Err(err) => {
                        for _ in 0..pushed {
                            self.pop_binding();
                        }
                        return Err(err);
                    }
                };
                let ty_val = match self.eval_in_ctx(ty_id, field.span) {
                    Ok(val) => val,
                    Err(err) => {
                        for _ in 0..pushed {
                            self.pop_binding();
                        }
                        return Err(err);
                    }
                };
                let mult = to_mult(field.mult);
                let _ = self.push_binder(&field.name, ty_val, Multiplicity::Many);
                pushed += 1;
                fields.push(FieldDecl {
                    mult,
                    ty: ty_id,
                    is_recursive: false,
                });
                checked_fields.push(CheckedField {
                    name: field.name.name.clone(),
                    mult,
                    is_recursive: false,
                });
            }
            let indices_res = self.variant_indices(data, self_id, param_vars, variant);
            for _ in 0..pushed {
                self.pop_binding();
            }
            ctors.push(CtorDecl {
                fields,
                indices: indices_res?,
                boundary: None,
            });
            checked_ctors.push(CheckedCtor {
                name: variant.name.clone(),
                fields: checked_fields,
                is_path: variant.path.is_some(),
                span: variant.span,
                name_span: variant.name_span,
            });
        }

        if data.variants.iter().any(|v| v.path.is_some()) {
            if let Some(entry) = self.data_map.get_mut(&data.name) {
                entry.ctors.clone_from(&checked_ctors);
            }
            self.pending_inductive = Some((self_id, ctors.clone()));
            let res = self.elab_variant_boundaries(data, self_id, param_vars, &mut ctors);
            self.pending_inductive = None;
            res?;
        }
        Ok((ctors, checked_ctors))
    }

    fn elab_variant_boundaries(
        &mut self,
        data: &DataDecl,
        self_id: InductiveId,
        param_vars: &[Value],
        ctors: &mut [CtorDecl],
    ) -> Result<(), ElabError> {
        let data_ty = Value::Data {
            id: self_id,
            params: param_vars.to_vec(),
        };
        for (variant, ctor) in data.variants.iter().zip(ctors.iter_mut()) {
            let Some(path_ast) = &variant.path else {
                continue;
            };
            let mut pushed = 0_usize;
            for (field_ast, field_decl) in variant.fields.iter().zip(&ctor.fields) {
                let ty_val = match self.eval_in_ctx(field_decl.ty, field_ast.span) {
                    Ok(val) => val,
                    Err(err) => {
                        for _ in 0..pushed {
                            self.pop_binding();
                        }
                        return Err(err);
                    }
                };
                let _ = self.push_binder(&field_ast.name, ty_val, Multiplicity::Many);
                pushed += 1;
            }
            let boundary_res = self
                .elab_expr(&path_ast.left, Some(&data_ty))
                .and_then(|left| {
                    self.elab_expr(&path_ast.right, Some(&data_ty))
                        .map(|right| PathBoundary { left, right })
                });
            for _ in 0..pushed {
                self.pop_binding();
            }
            ctor.boundary = Some(boundary_res?);
        }
        Ok(())
    }

    pub(crate) fn elab_data_type_app(
        &mut self,
        name: &str,
        args: &[&Expr],
        span: Span,
    ) -> Result<TermId, ElabError> {
        let info = self
            .data_map
            .get(name)
            .cloned()
            .ok_or_else(|| ElabError::UnknownName {
                name: name.to_owned(),
                span,
            })?;
        let arity = info.param_names.len() + info.index_count;
        if args.len() != arity {
            return Err(ElabError::InvalidData {
                message: format!(
                    "type '{}' expects {} arguments, got {}",
                    name,
                    arity,
                    args.len()
                ),
                span,
            });
        }
        let mut param_ids = Vec::with_capacity(args.len());
        for arg in args {
            param_ids.push(self.elab_expr(arg, None)?);
        }
        Ok(self.arena.data(info.id, param_ids))
    }

    pub(crate) fn elab_ctor(
        &mut self,
        type_name: &str,
        ctor_name: &str,
        args: &[Expr],
        expected: Option<&Value>,
        span: Span,
    ) -> Result<TermId, ElabError> {
        let info = self
            .data_map
            .get(type_name)
            .cloned()
            .ok_or_else(|| ElabError::UnknownName {
                name: type_name.to_owned(),
                span,
            })?;
        let Some((ctor_idx, ctor_info)) = info
            .ctors
            .iter()
            .enumerate()
            .find(|(_, c)| c.name == ctor_name)
        else {
            return Err(ElabError::InvalidData {
                message: format!("unknown constructor '{type_name}::{ctor_name}'"),
                span,
            });
        };

        let param_count = info.param_names.len();
        let arg_count = ctor_info.fields.len() + usize::from(ctor_info.is_path);
        let (param_ids, param_vals, field_exprs) = if args.len() == arg_count {
            let (p_ids, p_vals) =
                self.resolve_expected_params(info.id, param_count, expected, span)?;
            (p_ids, p_vals, args)
        } else if args.len() == param_count + arg_count {
            let (p_ids, p_vals) = self.elab_explicit_params(&args[..param_count])?;
            (p_ids, p_vals, &args[param_count..])
        } else {
            return Err(ElabError::InvalidData {
                message: format!(
                    "constructor '{type_name}::{ctor_name}' expects {arg_count} arguments, got {}",
                    args.len()
                ),
                span,
            });
        };

        let arg_ids = self.elab_ctor_fields(&CtorArgs {
            id: info.id,
            ctor_idx,
            param_vals: &param_vals,
            field_exprs,
            is_path: ctor_info.is_path,
            expected,
            span,
        })?;
        let ctor_u32 = u32::try_from(ctor_idx).unwrap_or(u32::MAX);
        Ok(self.arena.ctor(info.id, ctor_u32, param_ids, arg_ids))
    }

    pub(crate) fn elab_struct_lit(
        &mut self,
        type_name: &str,
        type_args: &[Expr],
        fields: &[(String, Expr)],
        expected: Option<&Value>,
        span: Span,
    ) -> Result<TermId, ElabError> {
        let info = self
            .data_map
            .get(type_name)
            .cloned()
            .ok_or_else(|| ElabError::UnknownName {
                name: type_name.to_owned(),
                span,
            })?;
        if info.kind != DataKind::Struct {
            return Err(ElabError::InvalidData {
                message: format!("'{type_name}' is not a struct"),
                span,
            });
        }
        let param_count = info.param_names.len();
        let (param_ids, param_vals) = if type_args.is_empty() {
            self.resolve_expected_params(info.id, param_count, expected, span)?
        } else if type_args.len() == param_count {
            self.elab_explicit_params(type_args)?
        } else {
            return Err(ElabError::InvalidData {
                message: format!(
                    "struct '{type_name}' expects {param_count} type arguments, got {}",
                    type_args.len()
                ),
                span,
            });
        };

        let Some(ctor_info) = info.ctors.first() else {
            return Err(ElabError::InvalidData {
                message: format!("struct '{type_name}' has no constructor"),
                span,
            });
        };
        let mut provided = HashMap::new();
        for (fname, fexpr) in fields {
            if provided.insert(fname.as_str(), fexpr).is_some() {
                return Err(ElabError::InvalidData {
                    message: format!("duplicate field '{fname}' in struct '{type_name}'"),
                    span,
                });
            }
        }
        if provided.len() != ctor_info.fields.len() {
            return Err(ElabError::InvalidData {
                message: format!(
                    "struct '{type_name}' expects {} fields, got {}",
                    ctor_info.fields.len(),
                    provided.len()
                ),
                span,
            });
        }

        let mut ordered_exprs = Vec::with_capacity(ctor_info.fields.len());
        for field in &ctor_info.fields {
            let Some(&fexpr) = provided.get(field.name.as_str()) else {
                return Err(ElabError::InvalidData {
                    message: format!("missing field '{}' in struct '{type_name}'", field.name),
                    span,
                });
            };
            ordered_exprs.push(fexpr.clone());
        }

        let arg_ids = self.elab_ctor_fields(&CtorArgs {
            id: info.id,
            ctor_idx: 0,
            param_vals: &param_vals,
            field_exprs: &ordered_exprs,
            is_path: false,
            expected,
            span,
        })?;
        Ok(self.arena.ctor(info.id, 0, param_ids, arg_ids))
    }

    pub(crate) fn elab_field(
        &mut self,
        target: &Expr,
        field_name: &str,
        span: Span,
    ) -> Result<TermId, ElabError> {
        let target_id = self.elab_expr(target, None)?;
        let (target_ty, _) = infer(&self.arena, &mut self.ctx, Multiplicity::Zero, target_id)
            .map_err(|err| ElabError::Type {
                decl: self.decl_name.clone(),
                err,
                span: target.span,
            })?;
        let Value::Data { id, params } = target_ty else {
            return Err(ElabError::InvalidData {
                message: format!("cannot project field '.{field_name}' on non-struct value"),
                span,
            });
        };
        let Some(info) = self.data_info(id) else {
            return Err(ElabError::InvalidData {
                message: format!("unknown data type {id}"),
                span,
            });
        };
        if info.kind != DataKind::Struct {
            return Err(ElabError::InvalidData {
                message: format!(
                    "cannot project field '.{field_name}' on enum '{}'",
                    info.name
                ),
                span,
            });
        }
        let Some(ctor_info) = info.ctors.first() else {
            return Err(ElabError::InvalidData {
                message: format!("struct '{}' has no fields", info.name),
                span,
            });
        };
        let Some(field_idx) = ctor_info.fields.iter().position(|f| f.name == field_name) else {
            return Err(ElabError::InvalidData {
                message: format!("struct '{}' has no field '{field_name}'", info.name),
                span,
            });
        };

        let depth = self.ctx.depth();
        let mut param_ids = Vec::with_capacity(params.len());
        for p in &params {
            param_ids.push(
                quote(&mut self.arena, depth, p).map_err(|err| ElabError::Type {
                    decl: self.decl_name.clone(),
                    err: TypeError::Eval(err),
                    span,
                })?,
            );
        }

        let k_field_ty = self
            .arena
            .get_inductive(id)
            .and_then(|d| d.ctors.first())
            .and_then(|c| c.fields.get(field_idx))
            .map(|f| f.ty)
            .ok_or_else(|| ElabError::InvalidData {
                message: format!("missing field metadata for '{field_name}'"),
                span,
            })?;
        let field_ty_val =
            eval(&self.arena, &params, k_field_ty).map_err(|err| ElabError::Type {
                decl: self.decl_name.clone(),
                err: TypeError::Eval(err),
                span,
            })?;
        let motive_id =
            quote(&mut self.arena, depth + 1, &field_ty_val).map_err(|err| ElabError::Type {
                decl: self.decl_name.clone(),
                err: TypeError::Eval(err),
                span,
            })?;
        let field_count = ctor_info.fields.len();
        let var_idx = u32::try_from(field_count - 1 - field_idx).unwrap_or(0);
        let branch = self.arena.var(Index(var_idx));
        Ok(self
            .arena
            .data_elim(id, param_ids, motive_id, vec![branch], target_id))
    }

    fn data_motive(
        &mut self,
        spec: &DataMatchSpec<'_>,
        decl: &InductiveDecl,
        (params, indices): (&[Value], &[Value]),
    ) -> Result<(TermId, Vec<Reverted>), ElabError> {
        if let Some((names, motive_expr)) = spec.motive {
            let width = decl.indices.len() + 1;
            if names.len() != width {
                return Err(ElabError::InvalidMatch {
                    message: format!("motive needs {width} binders, got {}", names.len()),
                    span: spec.span,
                });
            }
            let base = self.locals.len();
            let res = self
                .push_motive_binders(spec.id, decl, params, names, spec.span)
                .and_then(|()| self.elab_expr(motive_expr, None));
            for _ in base..self.locals.len() {
                self.pop_binding();
            }
            return Ok((res?, Vec::new()));
        }
        let Some(goal) = spec.expected else {
            return Err(ElabError::InvalidMatch {
                message: "match expression requires an explicit motive or known expected type"
                    .to_owned(),
                span: spec.span,
            });
        };
        let depth = self.ctx.depth();
        let scrut_level = match self.arena.get(spec.scrut_id) {
            Some(Term::Var(Index(index))) => Some(depth - 1 - index),
            _ => None,
        };
        self.generalize_motive(goal, indices, scrut_level, spec.span)
    }

    fn motive_is_unit(
        &self,
        motive: &MultiClosure,
        (id, c_idx, ctor): (InductiveId, usize, &CtorDecl),
        params: &[Value],
        reverted: &[Reverted],
    ) -> Option<Vec<Multiplicity>> {
        let depth = self.ctx.depth();
        let fields: Vec<Value> = (depth..)
            .take(ctor.fields.len())
            .map(|level| Value::var(DeBruijnLevel(level)))
            .collect();
        let mut env = params.to_vec();
        env.extend(fields.iter().cloned());
        let indices: Result<Vec<Value>, _> = ctor
            .indices
            .iter()
            .map(|&index| eval(&self.arena, &env, index))
            .collect();
        let ctor_val = Value::Ctor {
            id,
            ctor: u32::try_from(c_idx).unwrap_or(u32::MAX),
            params: params.to_vec(),
            args: fields,
        };
        let mut ty = indices
            .and_then(|indices| motive_at(&self.arena, motive, &indices, ctor_val))
            .ok()?;
        let mut peeled = Vec::new();
        for (_, level) in reverted.iter().zip((depth..).skip(ctor.fields.len())) {
            let Value::Pi { mult, codomain, .. } = ty.clone() else {
                break;
            };
            ty = codomain
                .apply(&self.arena, Value::var(DeBruijnLevel(level)))
                .ok()?;
            peeled.push(mult);
        }
        matches!(ty, Value::Unit).then_some(peeled)
    }

    fn push_motive_binders(
        &mut self,
        id: InductiveId,
        decl: &InductiveDecl,
        params: &[Value],
        names: &[Ident],
        span: Span,
    ) -> Result<(), ElabError> {
        let mut args = params.to_vec();
        let Some((scrut_name, index_names)) = names.split_last() else {
            return Ok(());
        };
        for (name, index) in index_names.iter().zip(&decl.indices) {
            let ty =
                eval(&self.arena, &args, index.ty).map_err(|err| self.eval_error(err, span))?;
            args.push(self.push_binder(name, ty, Multiplicity::Many));
        }
        let _ = self.push_binder(
            scrut_name,
            Value::Data { id, params: args },
            Multiplicity::Many,
        );
        Ok(())
    }

    fn record_patterns(&mut self, info: &CheckedData, arms: &[MatchArm]) {
        for arm in arms {
            match &arm.pat {
                Pattern::Ctor {
                    ctor_name,
                    name_span,
                    ..
                } => self.record_ctor(&info.name, ctor_name, *name_span),
                Pattern::Struct { name_span, .. } => self.record_data(&info.name, *name_span),
                _ => {}
            }
        }
    }

    fn trace_data_match(
        &mut self,
        spec: &DataMatchSpec<'_>,
        index_count: usize,
        arms: Vec<ArmTrace>,
        motive_id: TermId,
        reverted: &[Reverted],
    ) {
        let binder_names: Vec<String> = spec.motive.map_or_else(
            || {
                (0..index_count)
                    .map(|i| format!("k{i}"))
                    .chain(std::iter::once("x".to_owned()))
                    .collect()
            },
            |(names, _)| names.iter().map(|n| n.name.clone()).collect(),
        );
        let mut names = self.locals.clone();
        names.extend(binder_names.iter().cloned());
        let body = self.printer().show(motive_id, &names);
        let trace = MatchTrace {
            span: spec.span,
            scrutinee: self.show_term(spec.scrut_id),
            motive: format!("|{}| {body}", binder_names.join(", ")),
            explicit: spec.motive.is_some(),
            generalized: reverted
                .iter()
                .map(|r| self.locals[r.level as usize].clone())
                .collect(),
            arms,
        };
        self.facts.matches.push(trace);
    }

    pub(crate) fn elab_data_match(
        &mut self,
        spec: &DataMatchSpec<'_>,
    ) -> Result<TermId, ElabError> {
        let Some(info) = self.data_info(spec.id) else {
            return Err(ElabError::InvalidMatch {
                message: format!("unknown data type {}", spec.id),
                span: spec.span,
            });
        };
        let decl =
            self.arena
                .get_inductive(spec.id)
                .cloned()
                .ok_or_else(|| ElabError::InvalidMatch {
                    message: format!("unknown data type {}", spec.id),
                    span: spec.span,
                })?;
        let (params, indices) = spec.args.split_at(decl.params.len().min(spec.args.len()));
        let (motive_id, reverted) = self.data_motive(spec, &decl, (params, indices))?;
        let motive_cl = MultiClosure::new(self.env.clone(), motive_id);
        let absurd: Vec<Option<Vec<Multiplicity>>> = decl
            .ctors
            .iter()
            .enumerate()
            .map(|(c_idx, ctor)| {
                self.motive_is_unit(&motive_cl, (spec.id, c_idx, ctor), params, &reverted)
            })
            .collect();
        let mapped = map_arms(&info, spec.arms)?;
        if self.recording {
            self.record_patterns(&info, spec.arms);
            let arms = arm_traces(&info, &mapped, &absurd);
            self.trace_data_match(spec, decl.indices.len(), arms, motive_id, &reverted);
        }

        let depth = self.ctx.depth();
        let mut param_ids = Vec::with_capacity(params.len());
        for p in params {
            param_ids.push(
                quote(&mut self.arena, depth, p).map_err(|err| self.eval_error(err, spec.span))?,
            );
        }

        let mut branch_ids = Vec::with_capacity(info.ctors.len());
        for (c_idx, entry) in mapped.into_iter().enumerate() {
            let Some((binders, arm)) = entry else {
                if let Some(mults) = &absurd[c_idx] {
                    let mut body = self.arena.tt();
                    for &mult in mults.iter().rev() {
                        body = self.arena.lam(mult, body);
                    }
                    branch_ids.push(body);
                    continue;
                }
                return Err(ElabError::InvalidMatch {
                    message: format!(
                        "non-exhaustive match on '{}': missing '{}'",
                        info.name, info.ctors[c_idx].name
                    ),
                    span: spec.span,
                });
            };
            let branch_id = self.elab_data_branch(&DataBranchSpec {
                id: spec.id,
                c_idx,
                ctor_name: &info.ctors[c_idx].name,
                params,
                motive_cl: &motive_cl,
                binders: &binders,
                reverted: &reverted,
                body_expr: &arm.body,
                span: spec.span,
            })?;
            branch_ids.push(branch_id);
        }
        let mut result =
            self.arena
                .data_elim(spec.id, param_ids, motive_id, branch_ids, spec.scrut_id);
        for local in &reverted {
            let arg = self.arena.var(Index(depth - 1 - local.level));
            result = self.arena.app(result, arg);
        }
        Ok(result)
    }

    fn rebind_reverted(
        &mut self,
        branch_ty: &mut Value,
        reverted: &[Reverted],
        span: Span,
    ) -> Result<Vec<Multiplicity>, ElabError> {
        let mut rebound = Vec::with_capacity(reverted.len());
        for local in reverted {
            let Value::Pi {
                mult,
                domain,
                codomain,
            } = branch_ty.clone()
            else {
                break;
            };
            let name = self.locals[local.level as usize].clone();
            let var = self.push_local(name, (*domain).clone(), mult);
            *branch_ty = codomain
                .apply(&self.arena, var)
                .map_err(|err| self.eval_error(err, span))?;
            rebound.push(mult);
        }
        Ok(rebound)
    }

    fn elab_data_branch(&mut self, spec: &DataBranchSpec<'_>) -> Result<TermId, ElabError> {
        let k_ctor = self
            .arena
            .get_inductive(spec.id)
            .and_then(|d| d.ctors.get(spec.c_idx))
            .cloned()
            .ok_or_else(|| ElabError::InvalidMatch {
                message: format!("unknown constructor index {}", spec.c_idx),
                span: spec.span,
            })?;
        let f_count = k_ctor.fields.len();
        let r_count = k_ctor.recursive_count();
        let p_extra = usize::from(k_ctor.is_path());
        if spec.binders.len() != f_count + p_extra
            && spec.binders.len() != f_count + r_count + p_extra
        {
            return Err(ElabError::InvalidMatch {
                message: format!(
                    "expected {} or {} binders, got {}",
                    f_count + p_extra,
                    f_count + r_count + p_extra,
                    spec.binders.len()
                ),
                span: spec.span,
            });
        }

        let param_count = spec.params.len();
        let first = self.ctx.depth();
        let mut field_env = spec.params.to_vec();
        let mut field_vars = Vec::with_capacity(f_count);
        let mut field_tys = Vec::with_capacity(f_count);
        for (idx, field) in k_ctor.fields.iter().enumerate() {
            let f_ty = eval(&self.arena, &field_env, field.ty)
                .map_err(|err| self.eval_error(err, spec.span))?;
            let f_var = self.push_binder(&spec.binders[idx], f_ty.clone(), field.mult);
            field_env.push(f_var.clone());
            field_vars.push(f_var);
            field_tys.push(f_ty);
        }

        let ih_limit = spec.binders.len() - p_extra;
        let mut ih_idx = f_count;
        for ((f_var, f_ty), field) in field_vars.iter().zip(&field_tys).zip(&k_ctor.fields) {
            if field.is_recursive {
                let ih_indices = data_indices(f_ty, param_count);
                let ih_ty = motive_at(&self.arena, spec.motive_cl, &ih_indices, f_var.clone())
                    .map_err(|err| self.eval_error(err, spec.span))?;
                if ih_idx < ih_limit {
                    let _ = self.push_binder(&spec.binders[ih_idx], ih_ty, field.mult);
                } else {
                    let _ = self.push_local("_".to_owned(), ih_ty, field.mult);
                }
                ih_idx += 1;
            }
        }

        let mut ctor_args = field_vars;
        if k_ctor.is_path() {
            let dim_name = &spec.binders[spec.binders.len() - 1];
            ctor_args.push(self.push_dim_binder(dim_name));
        }

        let mut ctor_indices = Vec::with_capacity(k_ctor.indices.len());
        for &index in &k_ctor.indices {
            ctor_indices.push(
                eval(&self.arena, &field_env, index)
                    .map_err(|err| self.eval_error(err, spec.span))?,
            );
        }
        let ctor_val = Value::Ctor {
            id: spec.id,
            ctor: u32::try_from(spec.c_idx).unwrap_or(u32::MAX),
            params: spec.params.to_vec(),
            args: ctor_args,
        };
        let mut branch_ty = motive_at(&self.arena, spec.motive_cl, &ctor_indices, ctor_val)
            .map_err(|err| self.eval_error(err, spec.span))?;
        let rebound = self.rebind_reverted(&mut branch_ty, spec.reverted, spec.span)?;

        self.record_goal(
            spec.body_expr.span,
            GoalOrigin::Arm(spec.ctor_name.to_owned()),
            Some(&branch_ty),
            None,
        );
        let body_res = self.elab_expr(spec.body_expr, Some(&branch_ty));
        if let Ok(body_id) = body_res {
            self.record_usages(first, body_id, Some(&branch_ty));
        }
        for _ in 0..(f_count + r_count + p_extra + rebound.len()) {
            self.pop_binding();
        }
        let mut body = body_res?;
        for &mult in rebound.iter().rev() {
            body = self.arena.lam(mult, body);
        }
        Ok(body)
    }

    fn resolve_expected_params(
        &mut self,
        id: InductiveId,
        param_count: usize,
        expected: Option<&Value>,
        span: Span,
    ) -> Result<(Vec<TermId>, Vec<Value>), ElabError> {
        if param_count == 0 {
            return Ok((Vec::new(), Vec::new()));
        }
        let Some(Value::Data { id: exp_id, params }) = expected else {
            return Err(ElabError::InvalidData {
                message: "generic constructor requires explicit type arguments or expected type"
                    .to_owned(),
                span,
            });
        };
        if *exp_id != id {
            return Err(ElabError::InvalidData {
                message: "constructor does not match expected data type".to_owned(),
                span,
            });
        }
        let params = &params[..param_count.min(params.len())];
        let depth = self.ctx.depth();
        let mut ids = Vec::with_capacity(params.len());
        for p in params {
            ids.push(
                quote(&mut self.arena, depth, p).map_err(|err| ElabError::Type {
                    decl: self.decl_name.clone(),
                    err: TypeError::Eval(err),
                    span,
                })?,
            );
        }
        Ok((ids, params.to_vec()))
    }

    fn elab_explicit_params(
        &mut self,
        exprs: &[Expr],
    ) -> Result<(Vec<TermId>, Vec<Value>), ElabError> {
        let mut ids = Vec::with_capacity(exprs.len());
        let mut vals = Vec::with_capacity(exprs.len());
        for expr in exprs {
            let id = self.elab_expr(expr, None)?;
            let val = self.eval_in_ctx(id, expr.span)?;
            ids.push(id);
            vals.push(val);
        }
        Ok((ids, vals))
    }

    fn elab_ctor_fields(&mut self, spec: &CtorArgs<'_>) -> Result<Vec<TermId>, ElabError> {
        let k_ctor = self
            .arena
            .get_inductive(spec.id)
            .and_then(|d| d.ctors.get(spec.ctor_idx))
            .or_else(|| {
                self.pending_inductive
                    .as_ref()
                    .filter(|(pid, _)| *pid == spec.id)
                    .and_then(|(_, ctors)| ctors.get(spec.ctor_idx))
            })
            .cloned()
            .ok_or_else(|| ElabError::InvalidData {
                message: format!("unknown constructor index {}", spec.ctor_idx),
                span: spec.span,
            })?;
        let eval_err = |decl: &str, err, span| ElabError::Type {
            decl: decl.to_owned(),
            err: TypeError::Eval(err),
            span,
        };
        let base = self.next_meta;
        let field_count = u32::try_from(k_ctor.fields.len()).unwrap_or(u32::MAX);
        self.next_meta = base.saturating_add(field_count);
        let metas: Vec<Value> = (base..)
            .take(k_ctor.fields.len())
            .map(|level| Value::var(DeBruijnLevel(level)))
            .collect();
        let mut solved = HashMap::new();
        if let Some(Value::Data { id, params: args }) = spec.expected
            && *id == spec.id
        {
            let mut env = spec.param_vals.to_vec();
            env.extend(metas.iter().cloned());
            for (&index, actual) in k_ctor.indices.iter().zip(&args[spec.param_vals.len()..]) {
                let pattern = eval(&self.arena, &env, index)
                    .map_err(|err| eval_err(&self.decl_name, err, spec.span))?;
                solve(&pattern, actual, &mut solved);
            }
        }

        let mut field_vals: Vec<Value> = Vec::with_capacity(k_ctor.fields.len());
        let mut arg_ids = Vec::with_capacity(spec.field_exprs.len());
        for ((expr, field), meta) in spec.field_exprs.iter().zip(&k_ctor.fields).zip(&metas) {
            if matches!(&expr.kind, ExprKind::Var(name) if name == "_") {
                if field.mult != Multiplicity::Zero {
                    return Err(ElabError::InvalidData {
                        message: "only erased constructor fields can be written '_'".to_owned(),
                        span: expr.span,
                    });
                }
                field_vals.push(meta.clone());
                arg_ids.push(None);
                continue;
            }
            let mut env = spec.param_vals.to_vec();
            env.extend(field_vals.iter().map(|v| resolve(v, &solved)));
            let expected_ty = eval(&self.arena, &env, field.ty)
                .map_err(|err| eval_err(&self.decl_name, err, expr.span))?;
            let arg_id = self.elab_expr(expr, Some(&expected_ty))?;
            if let Ok((actual, _)) = infer(&self.arena, &mut self.ctx, Multiplicity::Zero, arg_id) {
                solve(&expected_ty, &actual, &mut solved);
            }
            field_vals.push(self.eval_in_ctx(arg_id, expr.span)?);
            arg_ids.push(Some(arg_id));
        }

        let depth = self.ctx.depth();
        let mut ids = Vec::with_capacity(arg_ids.len() + 1);
        for ((arg, meta), expr) in arg_ids.into_iter().zip(&metas).zip(spec.field_exprs) {
            let id = if let Some(id) = arg {
                id
            } else {
                let value = resolve(meta, &solved);
                let id =
                    quote(&mut self.arena, depth, &value).map_err(|_| ElabError::InvalidData {
                        message: "cannot infer the value of '_'".to_owned(),
                        span: expr.span,
                    })?;
                let solution = Some(self.show_term(id));
                self.record_goal(expr.span, GoalOrigin::Inferred, None, solution);
                id
            };
            ids.push(id);
        }
        if spec.is_path
            && let Some(dim_expr) = spec.field_exprs.get(k_ctor.fields.len())
        {
            ids.push(self.elab_expr(dim_expr, Some(&Value::Interval))?);
        }
        Ok(ids)
    }
}

struct CtorArgs<'a> {
    id: InductiveId,
    ctor_idx: usize,
    param_vals: &'a [Value],
    field_exprs: &'a [Expr],
    is_path: bool,
    expected: Option<&'a Value>,
    span: Span,
}

fn meta_level(value: &Value) -> Option<u32> {
    let Value::Neutral(neutral) = value else {
        return None;
    };
    let Neutral::Var(DeBruijnLevel(level)) = **neutral else {
        return None;
    };
    (level >= META_BASE).then_some(level)
}

fn resolve(value: &Value, solved: &HashMap<u32, Value>) -> Value {
    meta_level(value)
        .and_then(|level| solved.get(&level))
        .unwrap_or(value)
        .clone()
}

fn solve(pattern: &Value, actual: &Value, solved: &mut HashMap<u32, Value>) {
    if let Some(level) = meta_level(pattern) {
        let _ = solved.entry(level).or_insert_with(|| actual.clone());
        return;
    }
    match (pattern, actual) {
        (Value::Succ(p), Value::Succ(a)) => solve(p, a, solved),
        (Value::Data { params: ps, .. }, Value::Data { params: as_, .. })
        | (Value::Ctor { args: ps, .. }, Value::Ctor { args: as_, .. }) => {
            for (p, a) in ps.iter().zip(as_) {
                solve(p, a, solved);
            }
        }
        _ => {}
    }
}

fn arm_traces(
    info: &CheckedData,
    mapped: &[MappedArm<'_>],
    absurd: &[Option<Vec<Multiplicity>>],
) -> Vec<ArmTrace> {
    mapped
        .iter()
        .zip(absurd)
        .zip(&info.ctors)
        .map(|((entry, absurd), ctor)| ArmTrace {
            ctor: ctor.name.clone(),
            span: entry.as_ref().map(|(_, arm)| arm.span),
            status: match (entry, absurd) {
                (Some(_), Some(_)) => ArmStatus::Absurd,
                (Some(_), None) => ArmStatus::Written,
                (None, Some(_)) => ArmStatus::Omitted,
                (None, None) => ArmStatus::Missing,
            },
        })
        .collect()
}

type MappedArm<'a> = Option<(Vec<Ident>, &'a MatchArm)>;

fn map_arms<'a>(info: &CheckedData, arms: &'a [MatchArm]) -> Result<Vec<MappedArm<'a>>, ElabError> {
    let mut mapped: Vec<MappedArm<'a>> = vec![None; info.ctors.len()];
    for arm in arms {
        let (ctor_idx, binders) = match (&arm.pat, info.kind) {
            (
                Pattern::Ctor {
                    type_name,
                    ctor_name,
                    binders,
                    ..
                },
                DataKind::Enum,
            ) if type_name == &info.name => {
                let Some(idx) = info.ctors.iter().position(|c| &c.name == ctor_name) else {
                    return Err(ElabError::InvalidMatch {
                        message: format!("unknown constructor '{type_name}::{ctor_name}'"),
                        span: arm.span,
                    });
                };
                (idx, binders.clone())
            }
            (
                Pattern::Struct {
                    type_name, fields, ..
                },
                DataKind::Struct,
            ) if type_name == &info.name => {
                (0, reorder_struct_pat_binders(info, fields, arm.span)?)
            }
            _ => {
                return Err(ElabError::InvalidMatch {
                    message: format!("pattern does not match data type '{}'", info.name),
                    span: arm.span,
                });
            }
        };
        if mapped[ctor_idx].is_some() {
            return Err(ElabError::InvalidMatch {
                message: format!(
                    "duplicate match arm for '{}::{}'",
                    info.name, info.ctors[ctor_idx].name
                ),
                span: arm.span,
            });
        }
        mapped[ctor_idx] = Some((binders, arm));
    }
    Ok(mapped)
}

fn reorder_struct_pat_binders(
    info: &CheckedData,
    fields: &[(String, Ident)],
    span: Span,
) -> Result<Vec<Ident>, ElabError> {
    let Some(ctor) = info.ctors.first() else {
        return Err(ElabError::InvalidMatch {
            message: format!("struct '{}' has no fields", info.name),
            span,
        });
    };
    let mut provided = HashMap::new();
    for (fname, binder) in fields {
        if provided.insert(fname.as_str(), binder).is_some() {
            return Err(ElabError::InvalidMatch {
                message: format!("duplicate field '{fname}' in pattern for '{}'", info.name),
                span,
            });
        }
    }
    if provided.len() != ctor.fields.len() {
        return Err(ElabError::InvalidMatch {
            message: format!(
                "pattern for '{}' expects {} fields, got {}",
                info.name,
                ctor.fields.len(),
                provided.len()
            ),
            span,
        });
    }
    let mut ordered = Vec::with_capacity(ctor.fields.len());
    for field in &ctor.fields {
        let Some(&binder) = provided.get(field.name.as_str()) else {
            return Err(ElabError::InvalidMatch {
                message: format!(
                    "missing field '{}' in pattern for '{}'",
                    field.name, info.name
                ),
                span,
            });
        };
        ordered.push(binder.clone());
    }
    Ok(ordered)
}
