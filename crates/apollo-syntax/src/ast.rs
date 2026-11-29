use crate::span::Span;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MultAst {
    Zero,
    One,
    Many,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

impl Ident {
    #[must_use]
    pub fn new(name: &str, span: Span) -> Self {
        Self {
            name: name.to_owned(),
            span,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Module {
    pub items: Vec<ModuleItem>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModuleItem {
    Data(DataDecl),
    Decl(Decl),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DataKind {
    Enum,
    Struct,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathBoundaryAst {
    pub dim_name: Ident,
    pub left: Expr,
    pub right: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantDecl {
    pub name: String,
    pub name_span: Span,
    pub fields: Vec<Param>,
    pub path: Option<PathBoundaryAst>,
    pub result: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataDecl {
    pub kind: DataKind,
    pub name: String,
    pub name_span: Span,
    pub params: Vec<Param>,
    pub indices: Vec<Param>,
    pub level: Option<u32>,
    pub variants: Vec<VariantDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DeclKind {
    Fn,
    Theorem,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decl {
    pub kind: DeclKind,
    pub name: String,
    pub name_span: Span,
    pub params: Vec<Param>,
    pub ret_ty: Expr,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub mult: MultAst,
    pub name: Ident,
    pub ty: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HComBranch {
    pub cof: CofExpr,
    pub dim_name: Ident,
    pub tube: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CofExpr {
    Top(Span),
    Bot(Span),
    Eq {
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
    And {
        lhs: Box<Self>,
        rhs: Box<Self>,
        span: Span,
    },
    Or {
        lhs: Box<Self>,
        rhs: Box<Self>,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Pattern {
    Wild(Span),
    Var(Ident),
    Unit(Span),
    True(Span),
    False(Span),
    Zero(Span),
    Succ {
        pred: Box<Self>,
        ih: Option<Ident>,
        span: Span,
    },
    Ctor {
        type_name: String,
        ctor_name: String,
        name_span: Span,
        args: Vec<Self>,
        span: Span,
    },
    Struct {
        type_name: String,
        name_span: Span,
        fields: Vec<(String, Self)>,
        span: Span,
    },
    Pair {
        first: Box<Self>,
        second: Box<Self>,
        span: Span,
    },
    Or {
        alts: Vec<Self>,
        span: Span,
    },
}

impl Pattern {
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Wild(span)
            | Self::Unit(span)
            | Self::True(span)
            | Self::False(span)
            | Self::Zero(span)
            | Self::Succ { span, .. }
            | Self::Ctor { span, .. }
            | Self::Struct { span, .. }
            | Self::Pair { span, .. }
            | Self::Or { span, .. } => *span,
            Self::Var(ident) => ident.span,
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchArm {
    pub pat: Pattern,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprKind {
    Universe(u32),
    Interval,
    DimZero,
    DimOne,
    Var(String),
    Pi {
        params: Vec<Param>,
        codomain: Box<Expr>,
    },
    Lam {
        params: Vec<(MultAst, Ident)>,
        body: Box<Expr>,
    },
    App {
        func: Box<Expr>,
        arg: Box<Expr>,
    },
    Sigma {
        mult: MultAst,
        name: Ident,
        first: Box<Expr>,
        second: Box<Expr>,
    },
    Pair {
        first: Box<Expr>,
        second: Box<Expr>,
    },
    Fst(Box<Expr>),
    Snd(Box<Expr>),
    Ann {
        term: Box<Expr>,
        ty: Box<Expr>,
    },
    Path {
        dim_name: Ident,
        family: Box<Expr>,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    PLam {
        dim_name: Ident,
        body: Box<Expr>,
    },
    PApp {
        path: Box<Expr>,
        dim: Box<Expr>,
    },
    Coe {
        dim_name: Ident,
        line: Box<Expr>,
        src: Box<Expr>,
        dst: Box<Expr>,
        term: Box<Expr>,
    },
    HCom {
        ty: Box<Expr>,
        src: Box<Expr>,
        dst: Box<Expr>,
        branches: Vec<HComBranch>,
        cap: Box<Expr>,
    },
    VType {
        dim: Box<Expr>,
        ty0: Box<Expr>,
        ty1: Box<Expr>,
        equiv: Box<Expr>,
    },
    VIn {
        dim: Box<Expr>,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    VProj {
        dim: Box<Expr>,
        ty0: Box<Expr>,
        ty1: Box<Expr>,
        equiv: Box<Expr>,
        term: Box<Expr>,
    },
    Let {
        mult: MultAst,
        name: Ident,
        ty: Box<Expr>,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    Unit,
    Tt,
    Void,
    Bool,
    True,
    False,
    Nat,
    Zero,
    Succ(Box<Expr>),
    Add {
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Auto,
    Hole(Option<String>),
    Block(Box<Expr>),
    Alias {
        name: Ident,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    Match {
        scrut: Box<Expr>,
        motive: Option<(Vec<Ident>, Box<Expr>)>,
        arms: Vec<MatchArm>,
        missing: Vec<(String, String)>,
    },
    Ctor {
        type_name: String,
        ctor_name: String,
        name_span: Span,
        args: Vec<Expr>,
    },
    StructLit {
        type_name: String,
        name_span: Span,
        type_args: Vec<Expr>,
        fields: Vec<(String, Expr)>,
    },
    Field {
        target: Box<Expr>,
        name: String,
    },
}
