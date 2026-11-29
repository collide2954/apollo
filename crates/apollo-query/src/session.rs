use std::collections::HashMap;
use std::time::{Duration, Instant};

use apollo_elab::{CheckReport, Checker, ItemReport};
use apollo_kernel::TermArena;
use apollo_syntax::{ModuleItem, parse_module};

use crate::Analysis;

const DEFAULT_LIMIT: usize = 1 << 20;
const ENTRIES_PER_ITEM: usize = 4;

#[derive(Debug)]
pub struct Session {
    cache: HashMap<String, Vec<(ItemReport, Duration)>>,
    analysis: Option<Analysis>,
    limit: usize,
}

impl Default for Session {
    fn default() -> Self {
        Self::new()
    }
}

const fn item_span(item: &ModuleItem) -> apollo_syntax::Span {
    match item {
        ModuleItem::Decl(decl) => decl.span,
        ModuleItem::Data(data) => data.span,
    }
}

fn offset(from: usize, to: usize) -> isize {
    let from = isize::try_from(from).unwrap_or(isize::MAX);
    let to = isize::try_from(to).unwrap_or(isize::MAX);
    to - from
}

impl Session {
    #[must_use]
    pub fn new() -> Self {
        Self::with_limit(DEFAULT_LIMIT)
    }

    #[must_use]
    pub fn with_limit(limit: usize) -> Self {
        Self {
            cache: HashMap::new(),
            analysis: None,
            limit,
        }
    }

    #[must_use]
    pub const fn analysis(&self) -> Option<&Analysis> {
        self.analysis.as_ref()
    }

    fn take_arena(&mut self) -> TermArena {
        let arena = self
            .analysis
            .take()
            .map_or_else(TermArena::default, |mut old| {
                std::mem::take(&mut old.report.module.arena)
            });
        if arena.len() > self.limit {
            self.cache.clear();
            return TermArena::new();
        }
        arena
    }

    pub fn check(&mut self, source: &str) -> &Analysis {
        let arena = self.take_arena();
        let mut checker = Checker::with_arena(arena);
        checker.set_recording(true);
        let (report, times) = match parse_module(source) {
            Ok(module) => {
                let mut items = Vec::with_capacity(module.items.len());
                let mut times = Vec::with_capacity(module.items.len());
                for item in &module.items {
                    let span = item_span(item);
                    let text = &source[span.start..span.end];
                    let hit = self.cache.get(text).and_then(|entries| {
                        entries.iter().find(|(entry, _)| {
                            entry
                                .deps
                                .iter()
                                .all(|(name, state)| checker.dep_state(name) == *state)
                        })
                    });
                    if let Some((entry, time)) = hit {
                        let report = entry.shifted(offset(entry.span.start, span.start));
                        checker.restore(&report);
                        items.push(report);
                        times.push((*time, true));
                    } else {
                        let start = Instant::now();
                        let report = checker.check_item(item);
                        let time = start.elapsed();
                        let entries = self.cache.entry(text.to_owned()).or_default();
                        entries.push((report.clone(), time));
                        if entries.len() > ENTRIES_PER_ITEM {
                            let _ = entries.remove(0);
                        }
                        items.push(report);
                        times.push((time, false));
                    }
                }
                let report = CheckReport {
                    module: checker.finish(),
                    items,
                    parse_error: None,
                };
                (report, times)
            }
            Err(err) => {
                let report = CheckReport {
                    module: checker.finish(),
                    items: Vec::new(),
                    parse_error: Some(err),
                };
                (report, Vec::new())
            }
        };
        self.analysis.insert(Analysis::new(report, times))
    }
}
