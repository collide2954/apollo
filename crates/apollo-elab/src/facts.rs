use apollo_kernel::Multiplicity;
use apollo_syntax::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Target {
    Decl(String),
    Data(String),
    Ctor { data: String, ctor: String },
    Local { name: String, binder_span: Span },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Resolution {
    pub use_span: Span,
    pub target: Target,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeAt {
    pub span: Span,
    pub ty: String,
    pub mult: Option<Multiplicity>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GoalOrigin {
    Hole(Option<String>),
    Auto,
    Arm(String),
    Inferred,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoalLocal {
    pub name: String,
    pub ty: String,
    pub mult: Multiplicity,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Goal {
    pub span: Span,
    pub origin: GoalOrigin,
    pub expected: Option<String>,
    pub locals: Vec<GoalLocal>,
    pub solution: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArmStatus {
    Written,
    Absurd,
    Omitted,
    Missing,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArmTrace {
    pub ctor: String,
    pub span: Option<Span>,
    pub status: ArmStatus,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchTrace {
    pub span: Span,
    pub scrutinee: String,
    pub motive: String,
    pub explicit: bool,
    pub generalized: Vec<String>,
    pub arms: Vec<ArmTrace>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BinderUsage {
    pub name: String,
    pub binder_span: Span,
    pub declared: Multiplicity,
    pub actual: Option<Multiplicity>,
    pub use_spans: Vec<Span>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Facts {
    pub resolutions: Vec<Resolution>,
    pub types: Vec<TypeAt>,
    pub goals: Vec<Goal>,
    pub matches: Vec<MatchTrace>,
    pub usages: Vec<BinderUsage>,
    pub auto_proofs: usize,
}

impl Facts {
    #[must_use]
    pub fn shifted(&self, delta: isize) -> Self {
        let shift = |span: Span| span.shifted(delta);
        let mut out = self.clone();
        for res in &mut out.resolutions {
            res.use_span = shift(res.use_span);
            if let Target::Local { binder_span, .. } = &mut res.target {
                *binder_span = shift(*binder_span);
            }
        }
        for ty in &mut out.types {
            ty.span = shift(ty.span);
        }
        for goal in &mut out.goals {
            goal.span = shift(goal.span);
        }
        for trace in &mut out.matches {
            trace.span = shift(trace.span);
            for arm in &mut trace.arms {
                arm.span = arm.span.map(shift);
            }
        }
        for usage in &mut out.usages {
            usage.binder_span = shift(usage.binder_span);
            for span in &mut usage.use_spans {
                *span = shift(*span);
            }
        }
        out
    }
}
