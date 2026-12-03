import Base

# ============================================================================
# Theory of N — Surface `.n` Language AST (`n/ast.bend`)
#
# Pure Bend 2 `is Data` AST for literate mathematical `.n` notebooks/papers.
# Zero axioms, zero `?TODO`, fully reusable (`Data`-kinded).
# ============================================================================

type TypeExpr is Data:
  TName{name: String}
  TApp{head: TypeExpr, arg: TypeExpr}
  TArrow{binder: String, dom: TypeExpr, cod: TypeExpr}
  TEq{lhs: Expr, rhs: Expr}
  TPEq{lhs: Expr, rhs: Expr}
  TLe{lhs: Expr, rhs: Expr}
  TLt{lhs: Expr, rhs: Expr}
  TAnd{a: TypeExpr, b: TypeExpr}
  TOr{a: TypeExpr, b: TypeExpr}
  TNot{p: TypeExpr}
  TExists{var: String, ty: TypeExpr, body: TypeExpr}
  TForall{var: String, ty: TypeExpr, body: TypeExpr}
  TTop{}
  TBot{}
  TPred{name: String, args: List<&2, Expr>}

type Expr is Data:
  EVar{name: String}
  ENum{val: String}
  EFrac{num: String, den: String}
  EBin{op: String, lhs: Expr, rhs: Expr}
  EUn{op: String, arg: Expr}
  EApp{fn: Expr, args: List<&2, Expr>}
  EField{obj: Expr, field: String}
  ETuple{elems: List<&2, Expr>}
  EList{elems: List<&2, Expr>}
  ELam{var: String, ty: Maybe<&2, TypeExpr>, body: Expr}
  ELet{var: String, val: Expr, body: Expr}
  EMatch{scrut: Expr, arms: List<&2, MatchArm>}

type MatchArm is Data:
  MatchArm{ctor: String, binders: List<&2, String>, body: Expr}

type Param is Data:
  Param{name: String, ty: TypeExpr, implicit: Bool}

type FieldDecl is Data:
  FieldDecl{name: String, ty: TypeExpr}

type FieldAssign is Data:
  FieldAssign{name: String, val: Expr}

type CtorDecl is Data:
  CtorDecl{name: String, params: List<&2, Param>, ret: TypeExpr}

type Decl is Data:
  DImport{module: String}
  DAlias{name: String, params: List<&2, Param>, target: TypeExpr}
  DData{name: String, params: List<&2, Param>, ctors: List<&2, CtorDecl>}
  DStruct{is_cat: Bool, name: String, params: List<&2, Param>, fields: List<&2, FieldDecl>}
  DDef{name: String, params: List<&2, Param>, ret: TypeExpr, body: Expr}
  DWitness{name: String, params: List<&2, Param>, target: TypeExpr, assigns: List<&2, FieldAssign>}
  DLaw{name: String, params: List<&2, Param>, prop: TypeExpr}

type Module is Data:
  Module{decls: List<&2, Decl>}

# ----------------------------------------------------------------------------
# Convenience Helpers
# ----------------------------------------------------------------------------

def Decl.name(d: Decl) -> String:
  match d:
    case DImport{m}:
      m
    case DAlias{n, _, _}:
      n
    case DData{n, _, _}:
      n
    case DStruct{_, n, _, _}:
      n
    case DDef{n, _, _, _}:
      n
    case DWitness{n, _, _, _}:
      n
    case DLaw{n, _, _}:
      n

def Module.decls(m: Module) -> List<&2, Decl>:
  match m:
    case Module{ds}:
      ds

def Module.decl_count(m: Module) -> Nat:
  match m:
    case Module{ds}:
      List.length(&2, Decl, ds)
