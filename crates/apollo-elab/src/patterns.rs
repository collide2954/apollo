use std::collections::{BTreeSet, HashMap};

use apollo_syntax::{DataKind, Expr, ExprKind, Ident, MatchArm, Pattern, Span};

use crate::{CheckedData, ElabError, Elaborator};

#[derive(Clone)]
struct Occ {
    expr: Expr,
    id: usize,
}

#[derive(Clone)]
struct Row {
    pats: Vec<Pattern>,
    binds: Vec<(Ident, Expr)>,
    body: Expr,
    arm: usize,
}

#[derive(Clone, PartialEq, Eq)]
enum Head {
    Unit,
    Bool,
    Nat,
    Data(String),
    Pair,
}

struct Shape {
    key: String,
    label: String,
    fields: Vec<String>,
    recursive: Vec<bool>,
    path: bool,
}

struct Parts {
    fields: Vec<Pattern>,
    ihs: Vec<Ident>,
    dim: Option<Ident>,
}

const fn is_binder(pat: &Pattern) -> bool {
    matches!(pat, Pattern::Var(_) | Pattern::Wild(_))
}

fn binder(pat: &Pattern) -> Ident {
    match pat {
        Pattern::Var(ident) => ident.clone(),
        other => Ident::new("_", other.span()),
    }
}

fn is_flat(arms: &[MatchArm]) -> bool {
    arms.iter().all(|arm| match &arm.pat {
        Pattern::Unit(_) | Pattern::True(_) | Pattern::False(_) | Pattern::Zero(_) => true,
        Pattern::Succ { pred, .. } => is_binder(pred),
        Pattern::Ctor { args, .. } => args.iter().all(is_binder),
        Pattern::Struct { fields, .. } => fields.iter().all(|(_, pat)| is_binder(pat)),
        Pattern::Wild(_) | Pattern::Var(_) | Pattern::Pair { .. } | Pattern::Or { .. } => false,
    })
}

fn hidden(name: &str) -> bool {
    name.starts_with('#')
}

fn bound_names(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Var(ident) => {
            let _ = out.insert(ident.name.clone());
        }
        Pattern::Succ { pred, ih, .. } => {
            bound_names(pred, out);
            if let Some(ih) = ih {
                let _ = out.insert(ih.name.clone());
            }
        }
        Pattern::Ctor { args, .. } => args.iter().for_each(|arg| bound_names(arg, out)),
        Pattern::Struct { fields, .. } => fields.iter().for_each(|(_, p)| bound_names(p, out)),
        Pattern::Pair { first, second, .. } => {
            bound_names(first, out);
            bound_names(second, out);
        }
        Pattern::Or { alts, .. } => alts.iter().take(1).for_each(|alt| bound_names(alt, out)),
        Pattern::Wild(_)
        | Pattern::Unit(_)
        | Pattern::True(_)
        | Pattern::False(_)
        | Pattern::Zero(_) => {}
    }
}

fn invalid(message: impl Into<String>, span: Span) -> ElabError {
    ElabError::InvalidMatch {
        message: message.into(),
        span,
    }
}

fn expand(rows: Vec<Row>) -> Result<Vec<Row>, ElabError> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let Some(col) = row
            .pats
            .iter()
            .position(|p| matches!(p, Pattern::Or { .. }))
        else {
            out.push(row);
            continue;
        };
        let Pattern::Or { alts, span } = &row.pats[col] else {
            continue;
        };
        let mut first = BTreeSet::new();
        bound_names(&alts[0], &mut first);
        let mut split = Vec::with_capacity(alts.len());
        for alt in alts {
            let mut names = BTreeSet::new();
            bound_names(alt, &mut names);
            if names != first {
                return Err(invalid(
                    "each alternative of an or-pattern must bind the same names",
                    *span,
                ));
            }
            let mut next = row.clone();
            next.pats[col] = alt.clone();
            split.push(next);
        }
        out.extend(expand(split)?);
    }
    Ok(out)
}

fn var_expr(name: &str, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Var(name.to_owned()),
        span,
    }
}

struct Compiler<'a> {
    data: &'a HashMap<String, CheckedData>,
    fresh: &'a mut u32,
    choices: Vec<Option<(String, Vec<usize>)>>,
    used: Vec<bool>,
    motive: Option<(Vec<Ident>, Box<Expr>)>,
    span: Span,
}

impl Compiler<'_> {
    fn name(&mut self) -> String {
        *self.fresh += 1;
        format!("#{}", *self.fresh)
    }

    fn occ(&mut self, expr: Expr) -> Occ {
        self.choices.push(None);
        Occ {
            expr,
            id: self.choices.len() - 1,
        }
    }

    fn witness(&self, id: usize) -> String {
        match &self.choices[id] {
            None => "_".to_owned(),
            Some((label, fields)) if fields.is_empty() => label.clone(),
            Some((label, fields)) => {
                let parts: Vec<String> = fields.iter().map(|&f| self.witness(f)).collect();
                if label.is_empty() {
                    format!("({})", parts.join(", "))
                } else {
                    format!("{label}({})", parts.join(", "))
                }
            }
        }
    }

    fn head(&self, pat: &Pattern) -> Result<Head, ElabError> {
        head_of(self.data, pat)
    }
}

fn head_of(data: &HashMap<String, CheckedData>, pat: &Pattern) -> Result<Head, ElabError> {
    match pat {
        Pattern::Unit(_) => Ok(Head::Unit),
        Pattern::True(_) | Pattern::False(_) => Ok(Head::Bool),
        Pattern::Zero(_) | Pattern::Succ { .. } => Ok(Head::Nat),
        Pattern::Pair { .. } => Ok(Head::Pair),
        Pattern::Ctor {
            type_name, span, ..
        }
        | Pattern::Struct {
            type_name, span, ..
        } => {
            if data.contains_key(type_name) {
                Ok(Head::Data(type_name.clone()))
            } else {
                Err(ElabError::UnknownName {
                    name: type_name.clone(),
                    span: *span,
                })
            }
        }
        other => Err(invalid("expected a constructor pattern", other.span())),
    }
}

impl Compiler<'_> {
    fn shapes(&self, head: &Head) -> Vec<Shape> {
        let simple = |key: &str, fields: usize| Shape {
            key: key.to_owned(),
            label: key.to_owned(),
            fields: vec![String::new(); fields],
            recursive: vec![key == "succ"; fields],
            path: false,
        };
        match head {
            Head::Unit => vec![simple("()", 0)],
            Head::Bool => vec![simple("true", 0), simple("false", 0)],
            Head::Nat => vec![simple("zero", 0), simple("succ", 1)],
            Head::Pair => Vec::new(),
            Head::Data(name) => self.data.get(name).map_or_else(Vec::new, |info| {
                info.ctors
                    .iter()
                    .map(|c| Shape {
                        key: c.name.clone(),
                        label: if info.kind == DataKind::Struct {
                            info.name.clone()
                        } else {
                            format!("{}::{}", info.name, c.name)
                        },
                        fields: c.fields.iter().map(|f| f.name.clone()).collect(),
                        recursive: c.fields.iter().map(|f| f.is_recursive).collect(),
                        path: c.is_path,
                    })
                    .collect()
            }),
        }
    }

    fn parts(shape: &Shape, pat: &Pattern) -> Result<Parts, ElabError> {
        let none = || Parts {
            fields: Vec::new(),
            ihs: Vec::new(),
            dim: None,
        };
        match pat {
            Pattern::Succ { pred, ih, .. } => Ok(Parts {
                fields: vec![(**pred).clone()],
                ihs: ih.iter().cloned().collect(),
                dim: None,
            }),
            Pattern::Ctor { args, span, .. } => {
                let n = shape.fields.len();
                let r = shape.recursive.iter().filter(|&&rec| rec).count();
                let p = usize::from(shape.path);
                let with_ih = args.len() == n + r + p;
                if args.len() != n + p && !with_ih {
                    return Err(invalid(
                        format!(
                            "expected {} or {} binders, got {}",
                            n + p,
                            n + r + p,
                            args.len()
                        ),
                        *span,
                    ));
                }
                let names = &args[n..];
                if let Some(bad) = names.iter().find(|a| !is_binder(a)) {
                    return Err(invalid(
                        "an induction hypothesis or dimension must be a name",
                        bad.span(),
                    ));
                }
                let ihs = if with_ih {
                    names[..r].iter().map(binder).collect()
                } else {
                    Vec::new()
                };
                Ok(Parts {
                    fields: args[..n].to_vec(),
                    ihs,
                    dim: shape.path.then(|| binder(&names[names.len() - 1])),
                })
            }
            Pattern::Struct { fields, span, .. } => {
                let mut ordered = Vec::with_capacity(shape.fields.len());
                for name in &shape.fields {
                    let mut found = fields.iter().filter(|(f, _)| f == name);
                    let Some((_, pat)) = found.next() else {
                        return Err(invalid(
                            format!("missing field '{name}' in pattern for '{}'", shape.label),
                            *span,
                        ));
                    };
                    if found.next().is_some() {
                        return Err(invalid(
                            format!("duplicate field '{name}' in pattern for '{}'", shape.label),
                            *span,
                        ));
                    }
                    ordered.push(pat.clone());
                }
                if let Some((extra, _)) = fields.iter().find(|(f, _)| !shape.fields.contains(f)) {
                    return Err(invalid(
                        format!("'{}' has no field '{extra}'", shape.label),
                        *span,
                    ));
                }
                Ok(Parts {
                    fields: ordered,
                    ihs: Vec::new(),
                    dim: None,
                })
            }
            _ => Ok(none()),
        }
    }

    fn key(pat: &Pattern) -> String {
        match pat {
            Pattern::Unit(_) => "()".to_owned(),
            Pattern::True(_) => "true".to_owned(),
            Pattern::False(_) => "false".to_owned(),
            Pattern::Zero(_) => "zero".to_owned(),
            Pattern::Succ { .. } => "succ".to_owned(),
            Pattern::Ctor { ctor_name, .. } => ctor_name.clone(),
            Pattern::Struct { type_name, .. } => type_name.clone(),
            _ => String::new(),
        }
    }

    fn leaf(&mut self, occs: &[Occ], row: &Row) -> Expr {
        self.used[row.arm] = true;
        let mut binds = row.binds.clone();
        for (pat, occ) in row.pats.iter().zip(occs) {
            if let Pattern::Var(ident) = pat {
                binds.push((ident.clone(), occ.expr.clone()));
            }
        }
        let mut body = row.body.clone();
        for (name, value) in binds.into_iter().rev() {
            if name.name == "_" {
                continue;
            }
            let span = body.span;
            body = Expr {
                kind: ExprKind::Alias {
                    name,
                    value: Box::new(value),
                    body: Box::new(body),
                },
                span,
            };
        }
        body
    }

    fn compile(&mut self, occs: &[Occ], rows: Vec<Row>) -> Result<Expr, ElabError> {
        let rows = expand(rows)?;
        let Some(first) = rows.first() else {
            return Err(invalid(
                format!(
                    "non-exhaustive match: missing pattern '{}'",
                    self.witness(0)
                ),
                self.span,
            ));
        };
        let Some(col) = first.pats.iter().position(|p| !is_binder(p)) else {
            return Ok(self.leaf(occs, first));
        };
        let head = self.head(&first.pats[col])?;
        if head == Head::Pair {
            return self.split_pair(occs, &rows, col);
        }
        self.split(occs, &rows, col, &head)
    }

    fn specialize(
        rows: &[Row],
        col: usize,
        occ: &Occ,
        head: &Head,
        mut each: impl FnMut(
            &Row,
            &Pattern,
        ) -> Result<Option<(Vec<Pattern>, Vec<(Ident, Expr)>)>, ElabError>,
        width: usize,
        data: &HashMap<String, CheckedData>,
    ) -> Result<Vec<Row>, ElabError> {
        let mut out = Vec::new();
        for row in rows {
            let pat = &row.pats[col];
            let (subs, binds) = match pat {
                Pattern::Var(ident) => (
                    vec![Pattern::Wild(ident.span); width],
                    vec![(ident.clone(), occ.expr.clone())],
                ),
                Pattern::Wild(span) => (vec![Pattern::Wild(*span); width], Vec::new()),
                other => {
                    if head_of(data, other)? != *head {
                        return Err(invalid(
                            "pattern does not match the type of the scrutinee",
                            other.span(),
                        ));
                    }
                    match each(row, other)? {
                        Some(found) => found,
                        None => continue,
                    }
                }
            };
            let mut next = row.clone();
            let _ = next.pats.splice(col..=col, subs);
            next.binds.extend(binds);
            out.push(next);
        }
        Ok(out)
    }

    fn split_pair(&mut self, occs: &[Occ], rows: &[Row], col: usize) -> Result<Expr, ElabError> {
        let occ = occs[col].clone();
        let span = occ.expr.span;
        let fst = self.occ(Expr {
            kind: ExprKind::Fst(Box::new(occ.expr.clone())),
            span,
        });
        let snd = self.occ(Expr {
            kind: ExprKind::Snd(Box::new(occ.expr.clone())),
            span,
        });
        self.choices[occ.id] = Some((String::new(), vec![fst.id, snd.id]));
        let data = self.data;
        let spec = Self::specialize(
            rows,
            col,
            &occ,
            &Head::Pair,
            |_, pat| match pat {
                Pattern::Pair { first, second, .. } => Ok(Some((
                    vec![(**first).clone(), (**second).clone()],
                    Vec::new(),
                ))),
                _ => Ok(None),
            },
            2,
            data,
        )?;
        let mut next = occs.to_vec();
        let _ = next.splice(col..=col, [fst, snd]);
        let result = self.compile(&next, spec);
        self.choices[occ.id] = None;
        result
    }

    fn split(
        &mut self,
        occs: &[Occ],
        rows: &[Row],
        col: usize,
        head: &Head,
    ) -> Result<Expr, ElabError> {
        let occ = occs[col].clone();
        let mut arms = Vec::new();
        let mut missing = Vec::new();
        let data = self.data;
        for shape in self.shapes(head) {
            let fields: Vec<String> = shape.fields.iter().map(|_| self.name()).collect();
            let ihs: Vec<String> = shape
                .recursive
                .iter()
                .filter(|&&r| r)
                .map(|_| self.name())
                .collect();
            let dim = shape.path.then(|| self.name());
            let field_occs: Vec<Occ> = fields
                .iter()
                .map(|f| self.occ(var_expr(f, occ.expr.span)))
                .collect();
            self.choices[occ.id] = Some((
                shape.label.clone(),
                field_occs.iter().map(|o| o.id).collect(),
            ));
            let mut named_ih = false;
            let spec = Self::specialize(
                rows,
                col,
                &occ,
                head,
                |_, pat| {
                    if Self::key(pat) != shape.key {
                        return Ok(None);
                    }
                    let parts = Self::parts(&shape, pat)?;
                    named_ih |= !parts.ihs.is_empty();
                    let mut binds: Vec<(Ident, Expr)> = parts
                        .ihs
                        .iter()
                        .zip(&ihs)
                        .map(|(user, made)| (user.clone(), var_expr(made, user.span)))
                        .collect();
                    if let (Some(user), Some(made)) = (&parts.dim, &dim) {
                        binds.push((user.clone(), var_expr(made, user.span)));
                    }
                    Ok(Some((parts.fields, binds)))
                },
                shape.fields.len(),
                data,
            )?;
            if spec.is_empty() {
                let witness = self.witness(0);
                self.choices[occ.id] = None;
                if matches!(head, Head::Data(_)) {
                    missing.push((shape.key, witness));
                    continue;
                }
                return Err(invalid(
                    format!("non-exhaustive match: missing pattern '{witness}'"),
                    self.span,
                ));
            }
            let arm_span = spec[0].body.span;
            let mut next = occs.to_vec();
            let _ = next.splice(col..=col, field_occs);
            let body = self.compile(&next, spec)?;
            self.choices[occ.id] = None;
            arms.push(MatchArm {
                pat: flat_pattern(
                    head,
                    &shape,
                    &fields,
                    if named_ih { &ihs } else { &[] },
                    dim.as_deref(),
                    arm_span,
                ),
                body,
                span: arm_span,
            });
        }
        Ok(Expr {
            kind: ExprKind::Match {
                scrut: Box::new(occ.expr.clone()),
                motive: if occ.id == 0 {
                    self.motive.take()
                } else {
                    None
                },
                arms,
                missing,
            },
            span: self.span,
        })
    }
}

fn flat_pattern(
    head: &Head,
    shape: &Shape,
    fields: &[String],
    ihs: &[String],
    dim: Option<&str>,
    span: Span,
) -> Pattern {
    let var = |name: &str| Pattern::Var(Ident::new(name, span));
    match (head, shape.key.as_str()) {
        (Head::Unit, _) => Pattern::Unit(span),
        (Head::Bool, "true") => Pattern::True(span),
        (Head::Bool, _) => Pattern::False(span),
        (Head::Nat, "zero") => Pattern::Zero(span),
        (Head::Nat, _) => Pattern::Succ {
            pred: Box::new(var(&fields[0])),
            ih: ihs.first().map(|ih| Ident::new(ih, span)),
            span,
        },
        (Head::Data(name), _) if shape.label == *name => Pattern::Struct {
            type_name: name.clone(),
            name_span: span,
            fields: shape
                .fields
                .iter()
                .zip(fields)
                .map(|(f, v)| (f.clone(), var(v)))
                .collect(),
            span,
        },
        (Head::Data(name), key) => Pattern::Ctor {
            type_name: name.clone(),
            ctor_name: key.to_owned(),
            name_span: span,
            args: fields
                .iter()
                .chain(ihs)
                .map(|n| var(n))
                .chain(dim.map(var))
                .collect(),
            span,
        },
        (Head::Pair, _) => Pattern::Wild(span),
    }
}

impl Elaborator {
    pub(crate) fn pattern_binder(pat: &Pattern) -> Ident {
        binder(pat)
    }

    pub(crate) fn arms_are_flat(arms: &[MatchArm]) -> bool {
        is_flat(arms)
    }

    pub(crate) fn hidden_name(name: &str) -> bool {
        hidden(name)
    }

    pub(crate) fn compile_match(
        &mut self,
        scrut: &Expr,
        motive: Option<&(Vec<Ident>, Box<Expr>)>,
        arms: &[MatchArm],
        span: Span,
    ) -> Result<Expr, ElabError> {
        let mut compiler = Compiler {
            data: &self.data_map,
            fresh: &mut self.next_fresh,
            choices: Vec::new(),
            used: vec![false; arms.len()],
            motive: motive.cloned(),
            span,
        };
        let root = compiler.occ(scrut.clone());
        let rows = arms
            .iter()
            .enumerate()
            .map(|(arm, a)| Row {
                pats: vec![a.pat.clone()],
                binds: Vec::new(),
                body: a.body.clone(),
                arm,
            })
            .collect();
        let expr = compiler.compile(&[root], rows)?;
        if let Some(idx) = compiler.used.iter().position(|&used| !used) {
            return Err(invalid("unreachable match arm", arms[idx].span));
        }
        Ok(expr)
    }
}
