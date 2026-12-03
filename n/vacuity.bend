import Base
import ./ast.bend as Ast

# ============================================================================
# Theory of N — Compile-Time Anti-Vacuity Gate (`n/vacuity.bend`)
#
# Pure Bend 2 verification pass (`check_module`) enforcing four soundness
# invariants on parsed `.n` modules:
#   1. Rejects `sorry`, `axiom`, `admit`, and `?TODO` anywhere in expressions,
#      types, or declarations.
#   2. Rejects any `structure` or `category` field whose type is bare `Prop`
#      or returns bare `Prop` (e.g. `wilsonConverges : Prop`, `hasOPE : A -> Prop`).
#   3. Rejects any `law`/`theorem`/`claim` with a trivially true (`⊤`) or bare
#      opaque (`Prop`) conclusion.
#   4. Rejects any `category` that declares zero concrete law/equation/
#      inequality/predicate fields.
# ============================================================================

type CheckItem is Data:
  CName{ctx: String, name: String}
  CType{ctx: String, ty: Ast.TypeExpr}
  CExpr{ctx: String, e: Ast.Expr}

# ----------------------------------------------------------------------------
# Control-Flow Helpers
# ----------------------------------------------------------------------------

def if_b(-R: Type, b: Bool, t: Unit -> R, e: Unit -> R) -> R:
  match b:
    case True{}:
      t(Unit{})
    case False{}:
      e(Unit{})

def seq_res(
  r1: Result<&2, &2, String, Unit>,
  next: Unit -> Result<&2, &2, String, Unit>
) -> Result<&2, &2, String, Unit>:
  match r1:
    case Fail{msg}:
      Fail{msg}
    case Done{_}:
      next(Unit{})

# ----------------------------------------------------------------------------
# Gate 1: Forbidden Identifier Check (`sorry`, `axiom`, `admit`, `?TODO`)
# ----------------------------------------------------------------------------

def is_forbidden_ident(+s: String) -> Bool:
  Bool.or(String.eq(s, "sorry"),
  Bool.or(String.eq(s, "axiom"),
  Bool.or(String.eq(s, "admit"),
          String.eq(s, "?TODO"))))

def push_names(names: List<&2, String>, +ctx: String, acc: List<&2, CheckItem>) -> List<&2, CheckItem>:
  match names:
    case Nil{}:
      acc
    case Con{n, rest}:
      push_names(rest, ctx, Con{CName{ctx, n}, acc})

def push_exprs(es: List<&2, Ast.Expr>, +ctx: String, acc: List<&2, CheckItem>) -> List<&2, CheckItem>:
  match es:
    case Nil{}:
      acc
    case Con{e, rest}:
      push_exprs(rest, ctx, Con{CExpr{ctx, e}, acc})

def push_arms(arms: List<&2, Ast.MatchArm>, +ctx: String, acc: List<&2, CheckItem>) -> List<&2, CheckItem>:
  match arms:
    case Nil{}:
      acc
    case Con{Ast.MatchArm{ctor, binders, body}, rest}:
      push_arms(rest, ctx, Con{CExpr{ctx, body}, push_names(binders, ctx, Con{CName{ctx, ctor}, acc})})

def push_opt_type(m: Maybe<&2, Ast.TypeExpr>, ctx: String, acc: List<&2, CheckItem>) -> List<&2, CheckItem>:
  match m:
    case None{}:
      acc
    case Some{ty}:
      Con{CType{ctx, ty}, acc}

def push_params(ps: List<&2, Ast.Param>, +ctx: String, acc: List<&2, CheckItem>) -> List<&2, CheckItem>:
  match ps:
    case Nil{}:
      acc
    case Con{Ast.Param{n, ty, _}, rest}:
      push_params(rest, ctx, Con{CName{ctx, n}, Con{CType{ctx, ty}, acc}})

def push_ctors(cs: List<&2, Ast.CtorDecl>, +ctx: String, acc: List<&2, CheckItem>) -> List<&2, CheckItem>:
  match cs:
    case Nil{}:
      acc
    case Con{Ast.CtorDecl{n, ps, ret}, rest}:
      push_ctors(rest, ctx, push_params(ps, ctx, Con{CName{ctx, n}, Con{CType{ctx, ret}, acc}}))

def push_fields(fs: List<&2, Ast.FieldDecl>, +ctx: String, acc: List<&2, CheckItem>) -> List<&2, CheckItem>:
  match fs:
    case Nil{}:
      acc
    case Con{Ast.FieldDecl{n, ty}, rest}:
      push_fields(rest, ctx, Con{CName{ctx, n}, Con{CType{ctx, ty}, acc}})

def push_assigns(as: List<&2, Ast.FieldAssign>, +ctx: String, acc: List<&2, CheckItem>) -> List<&2, CheckItem>:
  match as:
    case Nil{}:
      acc
    case Con{Ast.FieldAssign{n, val}, rest}:
      push_assigns(rest, ctx, Con{CName{ctx, n}, Con{CExpr{ctx, val}, acc}})

def decl_work_items(d: Ast.Decl) -> List<&2, CheckItem>:
  match d:
    case Ast.DImport{+m}:
      Con{CName{"import '" ++ m ++ "'", m}, Nil{}}
    case Ast.DAlias{+n, ps, target}:
      +ctx = "alias '" ++ n ++ "'"
      push_params(ps, ctx, Con{CName{ctx, n}, Con{CType{ctx, target}, Nil{}}})
    case Ast.DData{+n, ps, cs}:
      +ctx = "data '" ++ n ++ "'"
      push_params(ps, ctx, push_ctors(cs, ctx, Con{CName{ctx, n}, Nil{}}))
    case Ast.DStruct{is_cat, +n, ps, fs}:
      +kind = if_b(String, is_cat, _ => "category", _ => "structure")
      +ctx = kind ++ " '" ++ n ++ "'"
      push_params(ps, ctx, push_fields(fs, ctx, Con{CName{ctx, n}, Nil{}}))
    case Ast.DDef{+n, ps, ret, body}:
      +ctx = "def '" ++ n ++ "'"
      push_params(ps, ctx, Con{CName{ctx, n}, Con{CType{ctx, ret}, Con{CExpr{ctx, body}, Nil{}}}})
    case Ast.DWitness{+n, ps, target, as}:
      +ctx = "witness '" ++ n ++ "'"
      push_params(ps, ctx, push_assigns(as, ctx, Con{CName{ctx, n}, Con{CType{ctx, target}, Nil{}}}))
    case Ast.DLaw{+n, ps, prop}:
      +ctx = "law '" ++ n ++ "'"
      push_params(ps, ctx, Con{CName{ctx, n}, Con{CType{ctx, prop}, Nil{}}})

# Lexicographically-terminating worklist traversal across mutually-recursive
# `TypeExpr` and `Expr` ASTs (256 * 256 = 65,536 AST nodes per declaration).
def check_work(hi: Nat, lo: Nat, work: List<&2, CheckItem>) -> Result<&2, &2, String, Unit>:
  match hi lo work:
    case _ _ Nil{}:
      Done{Unit{}}
    case 0n 0n _:
      Fail{"Anti-vacuity gate internal error: AST traversal budget exhausted"}
    case 1n+hp 0n ws:
      check_work(hp, 256n, ws)
    case +hi 1n+lp Con{item, +rest}:
      match item:
        case CName{+ctx, +name}:
          if_b(Result<&2, &2, String, Unit>, is_forbidden_ident(name),
            _ => Fail{"Anti-vacuity gate: forbidden token '" ++ name ++ "' in " ++ ctx},
            _ => check_work(hi, lp, rest))
        case CType{+ctx, ty}:
          match ty:
            case Ast.TName{n}:
              check_work(hi, lp, Con{CName{ctx, n}, rest})
            case Ast.TApp{h, a}:
              check_work(hi, lp, Con{CType{ctx, h}, Con{CType{ctx, a}, rest}})
            case Ast.TArrow{b, d, c}:
              check_work(hi, lp, Con{CName{ctx, b}, Con{CType{ctx, d}, Con{CType{ctx, c}, rest}}})
            case Ast.TEq{l, r}:
              check_work(hi, lp, Con{CExpr{ctx, l}, Con{CExpr{ctx, r}, rest}})
            case Ast.TPEq{l, r}:
              check_work(hi, lp, Con{CExpr{ctx, l}, Con{CExpr{ctx, r}, rest}})
            case Ast.TLe{l, r}:
              check_work(hi, lp, Con{CExpr{ctx, l}, Con{CExpr{ctx, r}, rest}})
            case Ast.TLt{l, r}:
              check_work(hi, lp, Con{CExpr{ctx, l}, Con{CExpr{ctx, r}, rest}})
            case Ast.TAnd{a, b}:
              check_work(hi, lp, Con{CType{ctx, a}, Con{CType{ctx, b}, rest}})
            case Ast.TOr{a, b}:
              check_work(hi, lp, Con{CType{ctx, a}, Con{CType{ctx, b}, rest}})
            case Ast.TNot{p}:
              check_work(hi, lp, Con{CType{ctx, p}, rest})
            case Ast.TExists{v, t, body}:
              check_work(hi, lp, Con{CName{ctx, v}, Con{CType{ctx, t}, Con{CType{ctx, body}, rest}}})
            case Ast.TForall{v, t, body}:
              check_work(hi, lp, Con{CName{ctx, v}, Con{CType{ctx, t}, Con{CType{ctx, body}, rest}}})
            case Ast.TTop{}:
              check_work(hi, lp, rest)
            case Ast.TBot{}:
              check_work(hi, lp, rest)
            case Ast.TPred{n, args}:
              check_work(hi, lp, Con{CName{ctx, n}, push_exprs(args, ctx, rest)})
        case CExpr{+ctx, e}:
          match e:
            case Ast.EVar{n}:
              check_work(hi, lp, Con{CName{ctx, n}, rest})
            case Ast.ENum{_}:
              check_work(hi, lp, rest)
            case Ast.EFrac{_, _}:
              check_work(hi, lp, rest)
            case Ast.EBin{_, l, r}:
              check_work(hi, lp, Con{CExpr{ctx, l}, Con{CExpr{ctx, r}, rest}})
            case Ast.EUn{_, a}:
              check_work(hi, lp, Con{CExpr{ctx, a}, rest})
            case Ast.EApp{fn, args}:
              check_work(hi, lp, Con{CExpr{ctx, fn}, push_exprs(args, ctx, rest)})
            case Ast.EField{obj, fld}:
              check_work(hi, lp, Con{CName{ctx, fld}, Con{CExpr{ctx, obj}, rest}})
            case Ast.ETuple{es}:
              check_work(hi, lp, push_exprs(es, ctx, rest))
            case Ast.EList{es}:
              check_work(hi, lp, push_exprs(es, ctx, rest))
            case Ast.ELam{v, mty, body}:
              check_work(hi, lp, Con{CName{ctx, v}, push_opt_type(mty, ctx, Con{CExpr{ctx, body}, rest})})
            case Ast.ELet{v, val, body}:
              check_work(hi, lp, Con{CName{ctx, v}, Con{CExpr{ctx, val}, Con{CExpr{ctx, body}, rest}}})
            case Ast.EMatch{scrut, arms}:
              check_work(hi, lp, Con{CExpr{ctx, scrut}, push_arms(arms, ctx, rest)})

# ----------------------------------------------------------------------------
# Gate 2: No Bare Opaque `Prop` Fields in `structure` or `category`
# ----------------------------------------------------------------------------

def is_bare_prop_type(ty: Ast.TypeExpr) -> Bool:
  match ty:
    case Ast.TName{n}:
      String.eq(n, "Prop")
    case Ast.TArrow{_, _, cod}:
      is_bare_prop_type(cod)
    case Ast.TForall{_, _, body}:
      is_bare_prop_type(body)
    case Ast.TExists{_, _, body}:
      is_bare_prop_type(body)
    case Ast.TNot{p}:
      is_bare_prop_type(p)
    case Ast.TAnd{a, b}:
      Bool.or(is_bare_prop_type(a), is_bare_prop_type(b))
    case Ast.TOr{a, b}:
      Bool.or(is_bare_prop_type(a), is_bare_prop_type(b))
    case _:
      False{}

def check_struct_fields(fs: List<&2, Ast.FieldDecl>, +kind: String, +sname: String) -> Result<&2, &2, String, Unit>:
  match fs:
    case Nil{}:
      Done{Unit{}}
    case Con{Ast.FieldDecl{+fname, ty}, rest}:
      if_b(Result<&2, &2, String, Unit>, is_bare_prop_type(ty),
        _ => Fail{"Anti-vacuity gate: " ++ kind ++ " '" ++ sname ++ "' field '" ++ fname ++ "' declares a bare opaque 'Prop' type (must be a concrete equation, inequality, or predicate)"},
        _ => check_struct_fields(rest, kind, sname))

# ----------------------------------------------------------------------------
# Gate 3: No Trivial `⊤` or Bare `Prop` Conclusion in `law`/`theorem`/`claim`
# ----------------------------------------------------------------------------

def is_trivial_top(ty: Ast.TypeExpr) -> Bool:
  match ty:
    case Ast.TTop{}:
      True{}
    case Ast.TArrow{_, _, cod}:
      is_trivial_top(cod)
    case Ast.TForall{_, _, body}:
      is_trivial_top(body)
    case Ast.TExists{_, _, body}:
      is_trivial_top(body)
    case Ast.TAnd{a, b}:
      Bool.and(is_trivial_top(a), is_trivial_top(b))
    case Ast.TOr{a, b}:
      Bool.or(is_trivial_top(a), is_trivial_top(b))
    case _:
      False{}

def check_law_prop(+lname: String, +prop: Ast.TypeExpr) -> Result<&2, &2, String, Unit>:
  if_b(Result<&2, &2, String, Unit>, is_trivial_top(prop),
    _ => Fail{"Anti-vacuity gate: law/theorem/claim '" ++ lname ++ "' has a trivially true '⊤' conclusion"},
    _ => if_b(Result<&2, &2, String, Unit>, is_bare_prop_type(prop),
      _ => Fail{"Anti-vacuity gate: law/theorem/claim '" ++ lname ++ "' has a bare opaque 'Prop' conclusion"},
      _ => Done{Unit{}}))

# ----------------------------------------------------------------------------
# Gate 4: Every `category` Must Declare At Least One Real Law Field
# ----------------------------------------------------------------------------

def is_concrete_law_type(ty: Ast.TypeExpr) -> Bool:
  match ty:
    case Ast.TEq{_, _}:
      True{}
    case Ast.TPEq{_, _}:
      True{}
    case Ast.TLe{_, _}:
      True{}
    case Ast.TLt{_, _}:
      True{}
    case Ast.TPred{_, _}:
      True{}
    case Ast.TNot{p}:
      is_concrete_law_type(p)
    case Ast.TAnd{a, b}:
      Bool.or(is_concrete_law_type(a), is_concrete_law_type(b))
    case Ast.TOr{a, b}:
      Bool.or(is_concrete_law_type(a), is_concrete_law_type(b))
    case Ast.TForall{_, _, body}:
      is_concrete_law_type(body)
    case Ast.TExists{_, _, body}:
      is_concrete_law_type(body)
    case Ast.TArrow{_, _, cod}:
      is_concrete_law_type(cod)
    case _:
      False{}

def has_law_field(fs: List<&2, Ast.FieldDecl>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Ast.FieldDecl{_, ty}, rest}:
      if_b(Bool, is_concrete_law_type(ty),
        _ => True{},
        _ => has_law_field(rest))

def check_category_has_law(+is_cat: Bool, +name: String, fs: List<&2, Ast.FieldDecl>) -> Result<&2, &2, String, Unit>:
  if_b(Result<&2, &2, String, Unit>, is_cat,
    _ => if_b(Result<&2, &2, String, Unit>, has_law_field(fs),
      _ => Done{Unit{}},
      _ => Fail{"Anti-vacuity gate: category '" ++ name ++ "' declares zero concrete law/equation/inequality fields"}),
    _ => Done{Unit{}})

# ----------------------------------------------------------------------------
# Declaration & Module Verification Entrypoints
# ----------------------------------------------------------------------------

def check_decl_specific(d: Ast.Decl) -> Result<&2, &2, String, Unit>:
  match d:
    case Ast.DStruct{+is_cat, +name, _, +fs}:
      +kind = if_b(String, is_cat, _ => "category", _ => "structure")
      seq_res(check_struct_fields(fs, kind, name),
        _ => check_category_has_law(is_cat, name, fs))
    case Ast.DLaw{+name, _, prop}:
      check_law_prop(name, prop)
    case _:
      Done{Unit{}}

def check_decl(+d: Ast.Decl) -> Result<&2, &2, String, Unit>:
  seq_res(check_work(256n, 0n, decl_work_items(d)),
    _ => check_decl_specific(d))

def check_decls(ds: List<&2, Ast.Decl>) -> Result<&2, &2, String, Unit>:
  match ds:
    case Nil{}:
      Done{Unit{}}
    case Con{d, rest}:
      seq_res(check_decl(d), _ => check_decls(rest))

def check_module(m: Ast.Module) -> Result<&2, &2, String, Unit>:
  match m:
    case Ast.Module{ds}:
      check_decls(ds)
