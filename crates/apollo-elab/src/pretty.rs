use std::collections::HashMap;

use apollo_kernel::{CofTerm, Index, InductiveId, Multiplicity, Term, TermArena, TermId};

use crate::{CheckedData, CheckedModule, Printer};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TermChild {
    pub role: String,
    pub id: TermId,
    pub binders: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TermNode {
    pub label: String,
    pub children: Vec<TermChild>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
    Low,
    Sum,
    App,
    Atom,
}

fn global_names(module: &CheckedModule) -> HashMap<(TermId, TermId), String> {
    module
        .decls
        .iter()
        .map(|decl| ((decl.body, decl.ty), decl.name.clone()))
        .collect()
}

#[must_use]
pub fn pretty_term(module: &CheckedModule, id: TermId, names: &[String]) -> String {
    let globals = global_names(module);
    Printer {
        arena: &module.arena,
        data: &module.data_decls,
        globals: &globals,
    }
    .show(id, names)
}

#[must_use]
pub fn pretty_decl_type(module: &CheckedModule, name: &str) -> Option<String> {
    let decl = module.decls.iter().find(|decl| decl.name == name)?;
    let globals = global_names(module);
    let printer = Printer {
        arena: &module.arena,
        data: &module.data_decls,
        globals: &globals,
    };
    Some(printer.show_named_pi(decl.ty, &[], &decl.param_names))
}

#[must_use]
pub fn term_node(module: &CheckedModule, id: TermId) -> Option<TermNode> {
    let term = module.arena.get(id)?;
    let label = node_label(&module.data_decls, term);
    let children = children(&module.arena, term)
        .into_iter()
        .map(|(role, id, binders)| TermChild {
            role: role.to_owned(),
            id,
            binders,
        })
        .collect();
    Some(TermNode { label, children })
}

fn data_name(data: &[CheckedData], id: InductiveId) -> String {
    data.iter()
        .find(|d| d.id == id)
        .map_or_else(|| id.to_string(), |d| d.name.clone())
}

fn ctor_name(data: &[CheckedData], id: InductiveId, ctor: u32) -> String {
    let info = data.iter().find(|d| d.id == id);
    let ctor_text = info
        .and_then(|d| d.ctors.get(ctor as usize))
        .map_or_else(|| format!("c{ctor}"), |c| c.name.clone());
    format!("{}::{ctor_text}", data_name(data, id))
}

fn node_label(data: &[CheckedData], term: &Term) -> String {
    match term {
        Term::Universe(level) => format!("Type {level}"),
        Term::Var(Index(index)) => format!("Var {index}"),
        Term::Pi { mult, .. } => format!("Pi {mult}"),
        Term::Lam { mult, .. } => format!("Lam {mult}"),
        Term::Sigma { mult, .. } => format!("Sigma {mult}"),
        Term::Data { id, .. } => format!("Data {}", data_name(data, *id)),
        Term::Ctor { id, ctor, .. } => format!("Ctor {}", ctor_name(data, *id, *ctor)),
        Term::DataElim { id, .. } => format!("DataElim {}", data_name(data, *id)),
        other => {
            let debug = format!("{other:?}");
            debug
                .split(|ch: char| !ch.is_ascii_alphanumeric())
                .next()
                .unwrap_or_default()
                .to_owned()
        }
    }
}

fn cof_children(cof: &CofTerm, out: &mut Vec<(&'static str, TermId, u32)>) {
    match cof {
        CofTerm::Top | CofTerm::Bot => {}
        CofTerm::Eq(lhs, rhs) => {
            out.push(("cof", *lhs, 0));
            out.push(("cof", *rhs, 0));
        }
        CofTerm::And(lhs, rhs) | CofTerm::Or(lhs, rhs) => {
            cof_children(lhs, out);
            cof_children(rhs, out);
        }
    }
}

fn elim_children(arena: &TermArena, term: &Term) -> Vec<(&'static str, TermId, u32)> {
    match term {
        Term::UnitElim {
            motive,
            on_unit,
            scrut,
        } => vec![
            ("motive", *motive, 1),
            ("unit", *on_unit, 0),
            ("scrut", *scrut, 0),
        ],
        Term::VoidElim { motive, scrut } => vec![("motive", *motive, 1), ("scrut", *scrut, 0)],
        Term::BoolElim {
            motive,
            on_true,
            on_false,
            scrut,
        } => vec![
            ("motive", *motive, 1),
            ("true", *on_true, 0),
            ("false", *on_false, 0),
            ("scrut", *scrut, 0),
        ],
        Term::NatElim {
            motive,
            base,
            step,
            scrut,
        } => vec![
            ("motive", *motive, 1),
            ("zero", *base, 0),
            ("succ", *step, 2),
            ("scrut", *scrut, 0),
        ],
        Term::DataElim {
            id,
            params,
            motive,
            branches,
            scrut,
        } => {
            let decl = arena.get_inductive(*id);
            let width = decl.map_or(0, |d| d.indices.len()) + 1;
            let mut out: Vec<_> = params.iter().map(|&p| ("param", p, 0)).collect();
            out.push(("motive", *motive, u32::try_from(width).unwrap_or(0)));
            for (idx, &branch) in branches.iter().enumerate() {
                let binders = decl.and_then(|d| d.ctors.get(idx)).map_or(0, |c| {
                    c.fields.len() + c.recursive_count() + usize::from(c.is_path())
                });
                out.push(("branch", branch, u32::try_from(binders).unwrap_or(0)));
            }
            out.push(("scrut", *scrut, 0));
            out
        }
        _ => Vec::new(),
    }
}

fn children(arena: &TermArena, term: &Term) -> Vec<(&'static str, TermId, u32)> {
    match term {
        Term::Pi {
            domain, codomain, ..
        } => vec![("domain", *domain, 0), ("codomain", *codomain, 1)],
        Term::Lam { body, .. } | Term::PLam(body) => vec![("body", *body, 1)],
        Term::App { func, arg } => vec![("func", *func, 0), ("arg", *arg, 0)],
        Term::Sigma { first, second, .. } => vec![("first", *first, 0), ("second", *second, 1)],
        Term::Pair { first, second } => vec![("first", *first, 0), ("second", *second, 0)],
        Term::Fst(pair) | Term::Snd(pair) => vec![("pair", *pair, 0)],
        Term::Ann { term, ty } => vec![("term", *term, 0), ("type", *ty, 0)],
        Term::Path {
            family,
            left,
            right,
        } => vec![
            ("family", *family, 1),
            ("left", *left, 0),
            ("right", *right, 0),
        ],
        Term::PApp {
            path,
            left,
            right,
            dim,
        } => vec![
            ("path", *path, 0),
            ("left", *left, 0),
            ("right", *right, 0),
            ("dim", *dim, 0),
        ],
        Term::Coe {
            line,
            src,
            dst,
            term,
        } => vec![
            ("line", *line, 1),
            ("src", *src, 0),
            ("dst", *dst, 0),
            ("term", *term, 0),
        ],
        Term::HCom {
            ty,
            src,
            dst,
            branches,
            cap,
        } => {
            let mut out = vec![("type", *ty, 0), ("src", *src, 0), ("dst", *dst, 0)];
            for (cof, tube) in branches {
                cof_children(cof, &mut out);
                out.push(("tube", *tube, 1));
            }
            out.push(("cap", *cap, 0));
            out
        }
        Term::VType {
            dim,
            ty0,
            ty1,
            equiv,
        } => vec![
            ("dim", *dim, 0),
            ("ty0", *ty0, 0),
            ("ty1", *ty1, 0),
            ("equiv", *equiv, 0),
        ],
        Term::VIn { dim, left, right } => {
            vec![("dim", *dim, 0), ("left", *left, 0), ("right", *right, 0)]
        }
        Term::VProj {
            dim,
            ty0,
            ty1,
            equiv,
            term,
        } => vec![
            ("dim", *dim, 0),
            ("ty0", *ty0, 0),
            ("ty1", *ty1, 0),
            ("equiv", *equiv, 0),
            ("term", *term, 0),
        ],
        Term::Succ(pred) => vec![("pred", *pred, 0)],
        Term::Data { params, .. } => params.iter().map(|&p| ("arg", p, 0)).collect(),
        Term::Ctor { params, args, .. } => params
            .iter()
            .map(|&p| ("param", p, 0))
            .chain(args.iter().map(|&a| ("arg", a, 0)))
            .collect(),
        other => elim_children(arena, other),
    }
}

fn mentions(arena: &TermArena, id: TermId, target: u32) -> bool {
    let Some(term) = arena.get(id) else {
        return false;
    };
    if let Term::Var(Index(index)) = term {
        return *index == target;
    }
    children(arena, term)
        .into_iter()
        .any(|(_, child, binders)| mentions(arena, child, target + binders))
}

fn fresh(base: &str, names: &[String]) -> String {
    if !names.iter().any(|n| n == base) {
        return base.to_owned();
    }
    (1..=names.len())
        .map(|n| format!("{base}{n}"))
        .find(|candidate| !names.iter().any(|n| n == candidate))
        .unwrap_or_default()
}

fn wrap((text, prec): (String, Prec), needed: Prec) -> String {
    if prec < needed {
        format!("({text})")
    } else {
        text
    }
}

fn mult_prefix(mult: Multiplicity) -> String {
    format!("{mult} ")
}

fn is_add(arena: &TermArena, term: &Term) -> Option<(TermId, TermId)> {
    let Term::NatElim {
        motive,
        base,
        step,
        scrut,
    } = term
    else {
        return None;
    };
    let step_is_succ_ih = matches!(
        arena.get(*step),
        Some(Term::Succ(inner)) if arena.get(*inner) == Some(&Term::Var(Index(0)))
    );
    (arena.get(*motive) == Some(&Term::Nat) && step_is_succ_ih).then_some((*scrut, *base))
}

impl Printer<'_> {
    pub(crate) fn show(&self, id: TermId, names: &[String]) -> String {
        self.render(id, &mut names.to_vec()).0
    }

    pub(crate) fn show_named_pi(&self, id: TermId, names: &[String], hints: &[String]) -> String {
        let mut scope = names.to_vec();
        let mut parts = Vec::new();
        let mut cur = id;
        for hint in hints {
            let Some(Term::Pi {
                mult,
                domain,
                codomain,
            }) = self.arena.get(cur)
            else {
                break;
            };
            let dom = self.render(*domain, &mut scope).0;
            let name = hint.clone();
            parts.push(format!("({}{name}: {dom}) -> ", mult_prefix(*mult)));
            scope.push(name);
            cur = *codomain;
        }
        parts.push(self.render(cur, &mut scope).0);
        parts.concat()
    }

    fn bind(
        &self,
        base: &str,
        body: TermId,
        names: &mut Vec<String>,
        use_blank: bool,
    ) -> (String, String) {
        let name = if use_blank && !mentions(self.arena, body, 0) {
            "_".to_owned()
        } else {
            fresh(base, names)
        };
        names.push(name.clone());
        let text = self.render(body, names).0;
        let _ = names.pop();
        (name, text)
    }

    fn bind_many(
        &self,
        bases: &[String],
        body: TermId,
        names: &mut Vec<String>,
    ) -> (Vec<String>, String) {
        let mut bound = Vec::with_capacity(bases.len());
        for base in bases {
            let name = fresh(base, names);
            names.push(name.clone());
            bound.push(name);
        }
        let text = self.render(body, names).0;
        names.truncate(names.len() - bound.len());
        (bound, text)
    }

    fn list(&self, ids: &[TermId], names: &mut Vec<String>) -> String {
        ids.iter()
            .map(|&id| self.render(id, names).0)
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn render(&self, id: TermId, names: &mut Vec<String>) -> (String, Prec) {
        let Some(term) = self.arena.get(id) else {
            return (format!("<invalid {}>", id.raw()), Prec::Atom);
        };
        if let Some((lhs, rhs)) = is_add(self.arena, term) {
            let left = wrap(self.render(lhs, names), Prec::Sum);
            let right = wrap(self.render(rhs, names), Prec::App);
            return (format!("{left} + {right}"), Prec::Sum);
        }
        match term {
            Term::Universe(level) => (format!("Type {level}"), Prec::App),
            Term::Var(Index(index)) => {
                let name = names
                    .len()
                    .checked_sub(1 + *index as usize)
                    .and_then(|pos| names.get(pos))
                    .cloned()
                    .unwrap_or_else(|| format!("#{index}"));
                (name, Prec::Atom)
            }
            Term::Pi {
                mult,
                domain,
                codomain,
            } => {
                let dom = self.render(*domain, names).0;
                let (name, cod) = self.bind("x", *codomain, names, true);
                (
                    format!("({}{name}: {dom}) -> {cod}", mult_prefix(*mult)),
                    Prec::Low,
                )
            }
            Term::Lam { mult, body } => {
                let (name, text) = self.bind("x", *body, names, false);
                (format!("|{}{name}| {text}", mult_prefix(*mult)), Prec::Low)
            }
            Term::App { .. } => self.render_app(id, names),
            Term::Sigma {
                mult,
                first,
                second,
            } => {
                let first_text = self.render(*first, names).0;
                let (name, second_text) = self.bind("x", *second, names, true);
                (
                    format!(
                        "Sigma({}{name}: {first_text}, {second_text})",
                        mult_prefix(*mult)
                    ),
                    Prec::Atom,
                )
            }
            Term::Pair { first, second } => (
                format!(
                    "({}, {})",
                    self.render(*first, names).0,
                    self.render(*second, names).0
                ),
                Prec::Atom,
            ),
            Term::Fst(pair) => (
                format!("{}.0", wrap(self.render(*pair, names), Prec::App)),
                Prec::App,
            ),
            Term::Snd(pair) => (
                format!("{}.1", wrap(self.render(*pair, names), Prec::App)),
                Prec::App,
            ),
            Term::Ann { term, ty } => {
                if let Some(name) = self.globals.get(&(*term, *ty)) {
                    return (name.clone(), Prec::Atom);
                }
                (
                    format!(
                        "({} : {})",
                        self.render(*term, names).0,
                        self.render(*ty, names).0
                    ),
                    Prec::Atom,
                )
            }
            _ => self.render_cubical(term, names),
        }
    }

    fn render_app(&self, id: TermId, names: &mut Vec<String>) -> (String, Prec) {
        let mut args = Vec::new();
        let mut head = id;
        while let Some(Term::App { func, arg }) = self.arena.get(head) {
            args.push(*arg);
            head = *func;
        }
        args.reverse();
        let head_text = wrap(self.render(head, names), Prec::App);
        (
            format!("{head_text}({})", self.list(&args, names)),
            Prec::App,
        )
    }

    fn render_cubical(&self, term: &Term, names: &mut Vec<String>) -> (String, Prec) {
        match term {
            Term::Interval => ("I".to_owned(), Prec::Atom),
            Term::DimZero => ("0".to_owned(), Prec::Atom),
            Term::DimOne => ("1".to_owned(), Prec::Atom),
            Term::Path {
                family,
                left,
                right,
            } => {
                let (dim, fam) = self.bind("i", *family, names, true);
                let left_text = self.render(*left, names).0;
                let right_text = self.render(*right, names).0;
                (
                    format!("Path({dim} => {fam}, {left_text}, {right_text})"),
                    Prec::Atom,
                )
            }
            Term::PLam(body) => {
                let (dim, text) = self.bind("i", *body, names, false);
                (format!("<{dim}> {text}"), Prec::Low)
            }
            Term::PApp { path, dim, .. } => (
                format!(
                    "{} @ {}",
                    wrap(self.render(*path, names), Prec::App),
                    wrap(self.render(*dim, names), Prec::Atom)
                ),
                Prec::App,
            ),
            Term::Coe {
                line,
                src,
                dst,
                term,
            } => {
                let (dim, line_text) = self.bind("i", *line, names, true);
                (
                    format!(
                        "coe({dim} => {line_text}, {})",
                        self.list(&[*src, *dst, *term], names)
                    ),
                    Prec::App,
                )
            }
            Term::HCom {
                ty,
                src,
                dst,
                branches,
                cap,
            } => {
                let tubes: Vec<String> = branches
                    .iter()
                    .map(|(cof, tube)| {
                        let cof_text = self.render_cof(cof, names);
                        let (dim, tube_text) = self.bind("j", *tube, names, false);
                        format!("{cof_text} => <{dim}> {tube_text}")
                    })
                    .collect();
                (
                    format!(
                        "hcom({}, [{}], {})",
                        self.list(&[*ty, *src, *dst], names),
                        tubes.join(", "),
                        self.render(*cap, names).0
                    ),
                    Prec::App,
                )
            }
            Term::VType {
                dim,
                ty0,
                ty1,
                equiv,
            } => (
                format!("V({})", self.list(&[*dim, *ty0, *ty1, *equiv], names)),
                Prec::App,
            ),
            Term::VIn { dim, left, right } => (
                format!("vin({})", self.list(&[*dim, *left, *right], names)),
                Prec::App,
            ),
            Term::VProj {
                dim,
                ty0,
                ty1,
                equiv,
                term,
            } => (
                format!(
                    "vproj({})",
                    self.list(&[*dim, *ty0, *ty1, *equiv, *term], names)
                ),
                Prec::App,
            ),
            _ => self.render_inductive(term, names),
        }
    }

    fn render_cof(&self, cof: &CofTerm, names: &mut Vec<String>) -> String {
        match cof {
            CofTerm::Top => "top".to_owned(),
            CofTerm::Bot => "bot".to_owned(),
            CofTerm::Eq(lhs, rhs) => format!(
                "{} = {}",
                self.render(*lhs, names).0,
                self.render(*rhs, names).0
            ),
            CofTerm::And(lhs, rhs) => format!(
                "({} && {})",
                self.render_cof(lhs, names),
                self.render_cof(rhs, names)
            ),
            CofTerm::Or(lhs, rhs) => format!(
                "({} || {})",
                self.render_cof(lhs, names),
                self.render_cof(rhs, names)
            ),
        }
    }

    fn render_inductive(&self, term: &Term, names: &mut Vec<String>) -> (String, Prec) {
        let atom = |text: &str| (text.to_owned(), Prec::Atom);
        match term {
            Term::Unit => atom("Unit"),
            Term::Tt => atom("()"),
            Term::Void => atom("Void"),
            Term::Bool => atom("Bool"),
            Term::True => atom("true"),
            Term::False => atom("false"),
            Term::Nat => atom("Nat"),
            Term::Zero => atom("zero"),
            Term::Succ(pred) => (format!("succ({})", self.render(*pred, names).0), Prec::App),
            Term::Data { id, params } => {
                let name = data_name(self.data, *id);
                if params.is_empty() {
                    (name, Prec::Atom)
                } else {
                    (format!("{name}({})", self.list(params, names)), Prec::App)
                }
            }
            Term::Ctor { id, ctor, args, .. } => {
                let name = ctor_name(self.data, *id, *ctor);
                if args.is_empty() {
                    (name, Prec::Atom)
                } else {
                    (format!("{name}({})", self.list(args, names)), Prec::App)
                }
            }
            _ => self.render_elim(term, names),
        }
    }

    fn render_elim(&self, term: &Term, names: &mut Vec<String>) -> (String, Prec) {
        let arms = match term {
            Term::UnitElim { on_unit, .. } => format!("() => {}", self.render(*on_unit, names).0),
            Term::VoidElim { .. } => String::new(),
            Term::BoolElim {
                on_true, on_false, ..
            } => format!(
                "true => {}, false => {}",
                self.render(*on_true, names).0,
                self.render(*on_false, names).0
            ),
            Term::NatElim { base, step, .. } => {
                let bases = ["k".to_owned(), "ih".to_owned()];
                let (bound, step_text) = self.bind_many(&bases, *step, names);
                format!(
                    "zero => {}, succ({}) => {step_text}",
                    self.render(*base, names).0,
                    bound.join(", ")
                )
            }
            Term::DataElim { id, branches, .. } => self.render_data_arms(*id, branches, names),
            _ => return ("<unknown>".to_owned(), Prec::Atom),
        };
        let scrut = match term {
            Term::UnitElim { scrut, .. }
            | Term::VoidElim { scrut, .. }
            | Term::BoolElim { scrut, .. }
            | Term::NatElim { scrut, .. }
            | Term::DataElim { scrut, .. } => self.render(*scrut, names).0,
            _ => String::new(),
        };
        if arms.is_empty() {
            (format!("match {scrut} {{}}"), Prec::Low)
        } else {
            (format!("match {scrut} {{ {arms} }}"), Prec::Low)
        }
    }

    fn render_data_arms(
        &self,
        id: InductiveId,
        branches: &[TermId],
        names: &mut Vec<String>,
    ) -> String {
        let info = self.data.iter().find(|d| d.id == id);
        let decl = self.arena.get_inductive(id);
        let mut arms = Vec::with_capacity(branches.len());
        for (idx, &branch) in branches.iter().enumerate() {
            let checked = info.and_then(|d| d.ctors.get(idx));
            let kernel = decl.and_then(|d| d.ctors.get(idx));
            let mut bases: Vec<String> = checked.map_or_else(Vec::new, |c| {
                c.fields.iter().map(|f| f.name.clone()).collect()
            });
            if let Some(k) = kernel {
                bases.resize(k.fields.len(), "x".to_owned());
                for (field, base) in k.fields.iter().zip(bases.clone()) {
                    if field.is_recursive {
                        bases.push(format!("ih_{base}"));
                    }
                }
                if k.is_path() {
                    bases.push("i".to_owned());
                }
            }
            let ctor = ctor_name(self.data, id, u32::try_from(idx).unwrap_or(u32::MAX));
            let (bound, body) = self.bind_many(&bases, branch, names);
            if bound.is_empty() {
                arms.push(format!("{ctor} => {body}"));
            } else {
                arms.push(format!("{ctor}({}) => {body}", bound.join(", ")));
            }
        }
        arms.join(", ")
    }
}
