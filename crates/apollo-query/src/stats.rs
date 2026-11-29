use std::collections::HashSet;

use apollo_elab::{Checked, CheckedModule, term_node};
use apollo_kernel::{Term, TermId};

use crate::{Analysis, ItemStats};

fn roots(module: &CheckedModule, checked: Option<&Checked>) -> Vec<TermId> {
    match checked {
        Some(Checked::Decl(decl)) => vec![decl.ty, decl.body],
        Some(Checked::Data(data)) => {
            module
                .arena
                .get_inductive(data.id)
                .map_or_else(Vec::new, |decl| {
                    let mut out: Vec<TermId> = decl
                        .params
                        .iter()
                        .chain(&decl.indices)
                        .map(|p| p.ty)
                        .collect();
                    for ctor in &decl.ctors {
                        out.extend(ctor.fields.iter().map(|f| f.ty));
                        out.extend(&ctor.indices);
                        out.extend(ctor.boundary.iter().flat_map(|b| [b.left, b.right]));
                    }
                    out
                })
        }
        None => Vec::new(),
    }
}

fn count_nodes(module: &CheckedModule, roots: Vec<TermId>) -> usize {
    let globals: HashSet<(TermId, TermId)> = module.decls.iter().map(|d| (d.body, d.ty)).collect();
    let mut seen = HashSet::new();
    let mut stack = roots;
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        if let Some(Term::Ann { term, ty }) = module.arena.get(id)
            && globals.contains(&(*term, *ty))
        {
            continue;
        }
        if let Some(node) = term_node(module, id) {
            stack.extend(node.children.iter().map(|child| child.id));
        }
    }
    seen.len()
}

impl Analysis {
    #[must_use]
    pub fn stats(&self) -> Vec<ItemStats> {
        let module = self.module();
        self.report()
            .items
            .iter()
            .zip(&self.times)
            .map(|(item, &(check_time, reused))| ItemStats {
                name: item.name.clone(),
                check_time,
                core_nodes: count_nodes(module, roots(module, item.checked.as_ref())),
                auto_proofs: item.facts.auto_proofs,
                reused,
            })
            .collect()
    }
}
