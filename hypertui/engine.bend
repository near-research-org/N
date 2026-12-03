import Base
import ./ast.bend as Ast
import ./env.bend as Env
import ../stdlib/inequalities.bend as Solver

# ============================================================================
# Theory of N — Equilibrium Proof Engine (`n/engine.bend`)
#
# 100% pure Bend 2, ALL `is Data` types, ZERO `@unsafe`, ZERO `?TODO`,
# mandatory structural/fuel termination.
#
# Synthesizes zero-axiom Bend 2 proof terms targeting `B` (`kernel/rationals.bend`),
# `R` (`kernel/polynomials.bend`), and imported modules via 8 layered strategies:
#   1. Structural logical decomposition (`TAnd`, `TArrow`, `TForall`, `TNot`,
#      local hyp matching, `TAnd` destructuring via `B.PAnd.fst/snd`)
#   2. Ground decidable arithmetic (`{==}`, `B.Q.le_of_dec`, `B.Q.lt_of_dec`,
#      `B.PosQ.le_of_dec`, ground inequality refutation)
#   3. Reflective rational ring & ideal-cofactor proofs (`R.Ring.q_eq`,
#      `R.Ring.q_eq_ideal`)
#   4. Reflective 4D Hurwitz quaternion proofs (`B.HQ.eq`)
#   5. Reflective Farkas / Positivstellensatz inequality, strict inequality,
#      and refutation (`R.Ring.q_le_farkas`, `R.Ring.q_lt_farkas`,
#      `R.Ring.q_refute`) with product-lifting and auto-SOS squares
#   6. Positive rational bridges (`B.PosQ.eq_of_q_eq`, `B.PosQ.le_of_q_le`)
#   7. Theorem-library & struct-law backward chaining + forward instantiation
#   8. `DWitness` omitted law-field auto-discharge
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Control-Flow, String, List & Identifier Helpers
# ----------------------------------------------------------------------------

type Pair2<-A: Data, -B: Data> is Data:
  Pair2{fst: A, snd: B}

type Triple2<-A: Data, -B: Data, -C: Data> is Data:
  Triple2{a: A, b: B, c: C}

def Pair2.fst(-A: Data, -B: Data, p: Pair2<A, B>) -> A:
  match p:
    case Pair2{a, _}: a

def Pair2.snd(-A: Data, -B: Data, p: Pair2<A, B>) -> B:
  match p:
    case Pair2{_, b}: b

def Triple2.a(-A: Data, -B: Data, -C: Data, t: Triple2<A, B, C>) -> A:
  match t:
    case Triple2{a, _, _}: a

def Triple2.b(-A: Data, -B: Data, -C: Data, t: Triple2<A, B, C>) -> B:
  match t:
    case Triple2{_, b, _}: b

def Triple2.c(-A: Data, -B: Data, -C: Data, t: Triple2<A, B, C>) -> C:
  match t:
    case Triple2{_, _, c}: c

def law_params(li: Env.LawInfo) -> List<&2, Ast.Param>:
  match li:
    case Env.LawInfo{_, _, ps, _}: ps

def law_prop(li: Env.LawInfo) -> Ast.TypeExpr:
  match li:
    case Env.LawInfo{_, _, _, prop}: prop

def law_mod(li: Env.LawInfo) -> String:
  match li:
    case Env.LawInfo{_, m, _, _}: m

def def_mod(di: Env.DefInfo) -> String:
  match di:
    case Env.DefInfo{_, m, _, _, _}: m

def def_name(di: Env.DefInfo) -> String:
  match di:
    case Env.DefInfo{n, _, _, _, _}: n

def def_body(di: Env.DefInfo) -> Ast.Expr:
  match di:
    case Env.DefInfo{_, _, _, _, b}: b

def struct_mod(si: Env.StructInfo) -> String:
  match si:
    case Env.StructInfo{_, _, m, _, _, _, _}: m

def struct_law_fields(si: Env.StructInfo) -> List<&2, Ast.FieldDecl>:
  match si:
    case Env.StructInfo{_, _, _, _, _, lfs, _}: lfs

def data_name(di: Env.DataInfo) -> String:
  match di:
    case Env.DataInfo{n, _, _, _}: n

def data_mod(di: Env.DataInfo) -> String:
  match di:
    case Env.DataInfo{_, m, _, _}: m

def alias_mod(ai: Env.AliasInfo) -> String:
  match ai:
    case Env.AliasInfo{_, m, _, _}: m

def on_pair2(-A: Data, -B: Data, -R: Type, p: Pair2<A, B>, f: @+a: A -> @+b: B -> R) -> R:
  match p:
    case Pair2{+a, +b}: f(a, b)

def on_triple2(-A: Data, -B: Data, -C: Data, -R: Type, t: Triple2<A, B, C>, f: @+a: A -> @+b: B -> @+c: C -> R) -> R:
  match t:
    case Triple2{+a, +b, +c}: f(a, b, c)

def on_env_pair2(-A: Data, -B: Data, -R: Type, p: Env.Pair2<A, B>, f: @+a: A -> @+b: B -> R) -> R:
  match p:
    case Env.Pair2{+a, +b}: f(a, b)

def if_b(-R: Type, b: Bool, t: Unit -> R, e: Unit -> R) -> R:
  match b:
    case True{}: t(Unit{})
    case False{}: e(Unit{})

def on_maybe(-A: Data, -R: Type, m: Maybe<&2, A>, on_some: @+x: A -> R, on_none: Unit -> R) -> R:
  match m:
    case Some{+x}: on_some(x)
    case None{}: on_none(Unit{})

def on_result(-E: Data, -A: Data, -R: Type, r: Result<&2, &2, E, A>, on_done: @+x: A -> R, on_fail: @+e: E -> R) -> R:
  match r:
    case Done{+x}: on_done(x)
    case Fail{+e}: on_fail(e)

def str_in(+x: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{h, t}:
      if_b(Bool, String.eq(x, h), _ => True{}, _ => str_in(x, t))

def str_lookup(xs: List<&2, Pair2<String, String>>, +k: String) -> Maybe<&2, String>:
  match xs:
    case Nil{}: None{}
    case Con{Pair2{a, b}, rest}:
      if_b(Maybe<&2, String>, String.eq(a, k), _ => Some{b}, _ => str_lookup(rest, k))

def expr_lookup(xs: List<&2, Pair2<String, Ast.Expr>>, +k: String) -> Maybe<&2, Ast.Expr>:
  match xs:
    case Nil{}: None{}
    case Con{Pair2{a, b}, rest}:
      if_b(Maybe<&2, Ast.Expr>, String.eq(a, k), _ => Some{b}, _ => expr_lookup(rest, k))

def type_lookup(xs: List<&2, Pair2<String, Ast.TypeExpr>>, +k: String) -> Maybe<&2, Ast.TypeExpr>:
  match xs:
    case Nil{}: None{}
    case Con{Pair2{a, b}, rest}:
      if_b(Maybe<&2, Ast.TypeExpr>, String.eq(a, k), _ => Some{b}, _ => type_lookup(rest, k))

def env_locals_lookup(xs: List<&2, Env.Pair2<String, Ast.TypeExpr>>, +k: String) -> Maybe<&2, Ast.TypeExpr>:
  match xs:
    case Nil{}: None{}
    case Con{Env.Pair2{a, b}, rest}:
      if_b(Maybe<&2, Ast.TypeExpr>, String.eq(a, k), _ => Some{b}, _ => env_locals_lookup(rest, k))

def is_local_type_var(+locals: List<&2, Env.Pair2<String, Ast.TypeExpr>>, +n: String) -> Bool:
  on_maybe(Ast.TypeExpr, Bool, env_locals_lookup(locals, n),
    +lty => Env.is_type_family_decl(lty),
    _ => False{})

def parse_nat_str.go(s: String, +acc: Nat) -> Maybe<&2, Nat>:
  match s:
    case SNil{}:
      Some{acc}
    case SCon{c, rest}:
      +code = Char.to_u32(c)
      if_b(Maybe<&2, Nat>, Bool.and(U32.is_ge(code, 48), U32.is_le(code, 57)),
        _ =>
          +d = U32.to_nat((code - 48 : U32))
          parse_nat_str.go(rest, Nat.add(Nat.mul(acc, 10n), d)),
        _ => None{})

def parse_nat_str(s: String) -> Maybe<&2, Nat>:
  match s:
    case SNil{}: None{}
    case SCon{c, rest}: parse_nat_str.go(SCon{c, rest}, 0n)

def parse_nat_or_zero(s: String) -> Nat:
  Maybe.default(&2, Nat, parse_nat_str(s), 0n)

def char_to_ascii_ident(+c: Char) -> String:
  +u = Char.to_u32(c)
  +ok = Bool.or(Bool.and(U32.is_ge(u, 65), U32.is_le(u, 90)),
        Bool.or(Bool.and(U32.is_ge(u, 97), U32.is_le(u, 122)),
        Bool.or(Bool.and(U32.is_ge(u, 48), U32.is_le(u, 57)),
        Bool.or(U32.is_eq(u, 95), U32.is_eq(u, 46)))))
  if_b(String, ok, _ => SCon{c, SNil{}}, _ =>
  if_b(String, U32.is_eq(u, 39), _ => "_prime", _ =>
  if_b(String, U32.is_eq(u, 945), _ => "alpha", _ =>
  if_b(String, U32.is_eq(u, 946), _ => "beta", _ =>
  if_b(String, U32.is_eq(u, 947), _ => "gamma", _ =>
  if_b(String, U32.is_eq(u, 948), _ => "delta", _ =>
  if_b(String, U32.is_eq(u, 949), _ => "eps", _ =>
  if_b(String, U32.is_eq(u, 951), _ => "eta", _ =>
  if_b(String, U32.is_eq(u, 952), _ => "theta", _ =>
  if_b(String, U32.is_eq(u, 955), _ => "lam", _ =>
  if_b(String, U32.is_eq(u, 956), _ => "mu", _ =>
  if_b(String, U32.is_eq(u, 960), _ => "pi", _ =>
  if_b(String, U32.is_eq(u, 961), _ => "rho", _ =>
  if_b(String, U32.is_eq(u, 963), _ => "sigma", _ =>
  if_b(String, U32.is_eq(u, 964), _ => "tau", _ =>
  if_b(String, U32.is_eq(u, 966), _ => "phi", _ =>
  if_b(String, U32.is_eq(u, 969), _ => "omega", _ =>
  if_b(String, U32.is_eq(u, 934), _ => "Phi", _ =>
  if_b(String, U32.is_eq(u, 916), _ => "Delta", _ =>
  if_b(String, U32.is_eq(u, 937), _ => "Omega", _ =>
  if_b(String, Bool.and(U32.is_ge(u, 8320), U32.is_le(u, 8329)),
    _ => "_" ++ U32.show((u - 8320 : U32)),
    _ => "_u" ++ U32.show(u))))))))))))))))))))))

def sanitize_ident_go(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{c, rest}:
      char_to_ascii_ident(c) ++ sanitize_ident_go(rest)

def sanitize_ident(+s: String) -> String:
  if_b(String, String.eq(s, "_"),
    _ => "_",
    _ =>
      +res = sanitize_ident_go(s)
      if_b(String, String.is_empty(res), _ => "_v", _ =>
      if_b(String, String.eq(res, "type"), _ => "type_", _ =>
      if_b(String, String.eq(res, "def"), _ => "def_", _ =>
      if_b(String, String.eq(res, "match"), _ => "match_", _ =>
      if_b(String, String.eq(res, "case"), _ => "case_", _ =>
      if_b(String, String.eq(res, "law"), _ => "law_", _ =>
      if_b(String, String.eq(res, "for"), _ => "for_", _ =>
      if_b(String, String.eq(res, "import"), _ => "import_", _ =>
      if_b(String, String.eq(res, "do"), _ => "do_", _ =>
      if_b(String, String.eq(res, "return"), _ => "return_", _ =>
      if_b(String, String.eq(res, "is"), _ => "is_", _ =>
      if_b(String, String.eq(res, "in"), _ => "in_", _ =>
      if_b(String, String.eq(res, "as"), _ => "as_", _ =>
      res))))))))))))))

def indent_lines_go(lines: List<&2, String>, +pad: String) -> List<&2, String>:
  match lines:
    case Nil{}: Nil{}
    case Con{+l, rest}:
      +il = if_b(String, String.is_empty(l), _ => "", _ => pad ++ l)
      Con{il, indent_lines_go(rest, pad)}

def indent_block(+s: String, +pad: String) -> String:
  String.join(indent_lines_go(String.lines(s), pad), "\n")

def split_first_dot.go(s: String, +acc: String) -> Maybe<&2, Pair2<String, String>>:
  match s:
    case SNil{}: None{}
    case SCon{+c, +rest}:
      if_b(Maybe<&2, Pair2<String, String>>, Char.is_eq(c, '.'),
        _ => Some{Pair2{String.reverse(acc), rest}},
        _ => split_first_dot.go(rest, SCon{c, acc}))

def split_first_dot(s: String) -> Maybe<&2, Pair2<String, String>>:
  split_first_dot.go(s, SNil{})

# ----------------------------------------------------------------------------
# 1. AST Equality, Substitution, Beta-Reduction & Template Classification
# ----------------------------------------------------------------------------

type AstEqMode is Data:
  EqExpr{a: Ast.Expr, b: Ast.Expr}
  EqExprs{a: List<&2, Ast.Expr>, b: List<&2, Ast.Expr>}
  EqType{a: Ast.TypeExpr, b: Ast.TypeExpr}

def ast_eq_go(+fuel: Nat, mode: AstEqMode) -> Bool:
  match fuel mode:
    case 0n _: False{}
    case 1n+f EqExpr{a, b}:
      match a b:
        case Ast.EVar{n1} Ast.EVar{n2}: String.eq(n1, n2)
        case Ast.ENum{v1} Ast.ENum{v2}: String.eq(v1, v2)
        case Ast.EFrac{n1, d1} Ast.EFrac{n2, d2}: Bool.and(String.eq(n1, n2), String.eq(d1, d2))
        case Ast.EBin{o1, l1, r1} Ast.EBin{o2, l2, r2}:
          Bool.and(String.eq(o1, o2), Bool.and(ast_eq_go(f, EqExpr{l1, l2}), ast_eq_go(f, EqExpr{r1, r2})))
        case Ast.EUn{o1, a1} Ast.EUn{o2, a2}:
          Bool.and(String.eq(o1, o2), ast_eq_go(f, EqExpr{a1, a2}))
        case Ast.EApp{fn1, as1} Ast.EApp{fn2, as2}:
          Bool.and(ast_eq_go(f, EqExpr{fn1, fn2}), ast_eq_go(f, EqExprs{as1, as2}))
        case Ast.EField{o1, f1} Ast.EField{o2, f2}:
          Bool.and(String.eq(f1, f2), ast_eq_go(f, EqExpr{o1, o2}))
        case Ast.ETuple{e1} Ast.ETuple{e2}: ast_eq_go(f, EqExprs{e1, e2})
        case Ast.EList{e1} Ast.EList{e2}: ast_eq_go(f, EqExprs{e1, e2})
        case _ _: False{}
    case 1n+f EqExprs{xs, ys}:
      match xs ys:
        case Nil{} Nil{}: True{}
        case Con{x, xt} Con{y, yt}:
          Bool.and(ast_eq_go(f, EqExpr{x, y}), ast_eq_go(f, EqExprs{xt, yt}))
        case _ _: False{}
    case 1n+f EqType{a, b}:
      match a b:
        case Ast.TName{n1} Ast.TName{n2}: String.eq(n1, n2)
        case Ast.TApp{h1, a1} Ast.TApp{h2, a2}:
          Bool.and(ast_eq_go(f, EqType{h1, h2}), ast_eq_go(f, EqType{a1, a2}))
        case Ast.TArrow{b1, d1, c1} Ast.TArrow{b2, d2, c2}:
          Bool.and(String.eq(b1, b2), Bool.and(ast_eq_go(f, EqType{d1, d2}), ast_eq_go(f, EqType{c1, c2})))
        case Ast.TEq{l1, r1} Ast.TEq{l2, r2}:
          Bool.and(ast_eq_go(f, EqExpr{l1, l2}), ast_eq_go(f, EqExpr{r1, r2}))
        case Ast.TPEq{l1, r1} Ast.TPEq{l2, r2}:
          Bool.and(ast_eq_go(f, EqExpr{l1, l2}), ast_eq_go(f, EqExpr{r1, r2}))
        case Ast.TLe{l1, r1} Ast.TLe{l2, r2}:
          Bool.and(ast_eq_go(f, EqExpr{l1, l2}), ast_eq_go(f, EqExpr{r1, r2}))
        case Ast.TLt{l1, r1} Ast.TLt{l2, r2}:
          Bool.and(ast_eq_go(f, EqExpr{l1, l2}), ast_eq_go(f, EqExpr{r1, r2}))
        case Ast.TAnd{a1, b1} Ast.TAnd{a2, b2}:
          Bool.and(ast_eq_go(f, EqType{a1, a2}), ast_eq_go(f, EqType{b1, b2}))
        case Ast.TOr{a1, b1} Ast.TOr{a2, b2}:
          Bool.and(ast_eq_go(f, EqType{a1, a2}), ast_eq_go(f, EqType{b1, b2}))
        case Ast.TNot{p1} Ast.TNot{p2}:
          ast_eq_go(f, EqType{p1, p2})
        case Ast.TForall{v1, t1, b1} Ast.TForall{v2, t2, b2}:
          Bool.and(String.eq(v1, v2), Bool.and(ast_eq_go(f, EqType{t1, t2}), ast_eq_go(f, EqType{b1, b2})))
        case Ast.TExists{v1, t1, b1} Ast.TExists{v2, t2, b2}:
          Bool.and(String.eq(v1, v2), Bool.and(ast_eq_go(f, EqType{t1, t2}), ast_eq_go(f, EqType{b1, b2})))
        case Ast.TTop{} Ast.TTop{}: True{}
        case Ast.TBot{} Ast.TBot{}: True{}
        case Ast.TPred{n1, as1} Ast.TPred{n2, as2}:
          Bool.and(String.eq(n1, n2), ast_eq_go(f, EqExprs{as1, as2}))
        case _ _: False{}

def expr_eq(a: Ast.Expr, b: Ast.Expr) -> Bool:
  ast_eq_go(128n, EqExpr{a, b})

def type_eq(a: Ast.TypeExpr, b: Ast.TypeExpr) -> Bool:
  ast_eq_go(128n, EqType{a, b})

# Normalize predicate sugar (`qNonneg(x)` -> `0 <= x`, `qPos(x)` -> `0 < x`,
# `IsUnitSpin(q)` -> `‖q‖² = 1`, `IsPureSpin(q)` -> `q.w = 0`) for uniform matching.
def norm_prop(ty: Ast.TypeExpr) -> Ast.TypeExpr:
  match ty:
    case Ast.TPred{+n, +args}:
      match args:
        case Con{+a, Nil{}}:
          if_b(Ast.TypeExpr, Bool.or(String.eq(n, "qNonneg"), String.eq(n, "Q.nonneg")),
            _ => Ast.TLe{Ast.ENum{"0"}, a},
            _ => if_b(Ast.TypeExpr, Bool.or(String.eq(n, "qPos"), String.eq(n, "Q.pos")),
              _ => Ast.TLt{Ast.ENum{"0"}, a},
              _ => if_b(Ast.TypeExpr, Bool.or(String.eq(n, "IsUnitSpin"), String.eq(n, "HQ.is_unit")),
                _ => Ast.TEq{Ast.EUn{"normSq", a}, Ast.ENum{"1"}},
                _ => if_b(Ast.TypeExpr, Bool.or(String.eq(n, "IsPureSpin"), String.eq(n, "HQ.is_pure")),
                  _ => Ast.TEq{Ast.EField{a, "w"}, Ast.ENum{"0"}},
                  _ => Ast.TPred{n, args}))))
        case Con{+a, Con{+b, Nil{}}}:
          if_b(Ast.TypeExpr, Bool.or(String.eq(n, "Q.eq"), Bool.or(String.eq(n, "HQ.eq"), String.eq(n, "PosQ.eq"))),
            _ => Ast.TEq{a, b},
            _ => if_b(Ast.TypeExpr, Bool.or(String.eq(n, "Q.le"), String.eq(n, "PosQ.le")),
              _ => Ast.TLe{a, b},
              _ => if_b(Ast.TypeExpr, String.eq(n, "Q.lt"),
                _ => Ast.TLt{a, b},
                _ => Ast.TPred{n, args})))
        case _:
          Ast.TPred{n, args}
    case other:
      other

# Capture-avoiding (with shadowed-name filter) substitution + beta reduction!
def drop_expr_bind(+v: String, es: List<&2, Pair2<String, Ast.Expr>>) -> List<&2, Pair2<String, Ast.Expr>>:
  match es:
    case Nil{}: Nil{}
    case Con{Pair2{+k, e}, +rest}:
      if_b(List<&2, Pair2<String, Ast.Expr>>, String.eq(k, v),
        _ => drop_expr_bind(v, rest),
        _ => Con{Pair2{k, e}, drop_expr_bind(v, rest)})

def drop_type_bind(+v: String, ts: List<&2, Pair2<String, Ast.TypeExpr>>) -> List<&2, Pair2<String, Ast.TypeExpr>>:
  match ts:
    case Nil{}: Nil{}
    case Con{Pair2{+k, t}, +rest}:
      if_b(List<&2, Pair2<String, Ast.TypeExpr>>, String.eq(k, v),
        _ => drop_type_bind(v, rest),
        _ => Con{Pair2{k, t}, drop_type_bind(v, rest)})

type SubstOut is Data:
  SOutExpr{e: Ast.Expr}
  SOutExprs{es: List<&2, Ast.Expr>}
  SOutType{ty: Ast.TypeExpr}
  SOutOptType{mty: Maybe<&2, Ast.TypeExpr>}

type SubstMode is Data:
  SMExpr{e: Ast.Expr}
  SMExprs{es: List<&2, Ast.Expr>}
  SMType{ty: Ast.TypeExpr}
  SMOptType{mty: Maybe<&2, Ast.TypeExpr>}
  SMBeta{fn: Ast.Expr, args: List<&2, Ast.Expr>}

def unwrap_sout_expr(o: SubstOut) -> Ast.Expr:
  match o:
    case SOutExpr{e}: e
    case _: Ast.EVar{"_"}

def unwrap_sout_exprs(o: SubstOut) -> List<&2, Ast.Expr>:
  match o:
    case SOutExprs{es}: es
    case _: Nil{}

def unwrap_sout_type(o: SubstOut) -> Ast.TypeExpr:
  match o:
    case SOutType{t}: t
    case _: Ast.TName{"_"}

def unwrap_sout_opttype(o: SubstOut) -> Maybe<&2, Ast.TypeExpr>:
  match o:
    case SOutOptType{mt}: mt
    case _: None{}

def subst_tpred_head(rep: Ast.TypeExpr, +n: String, args2: List<&2, Ast.Expr>) -> SubstOut:
  match rep:
    case Ast.TName{rn}: SOutType{Ast.TPred{rn, args2}}
    case _: SOutType{Ast.TPred{n, args2}}

def subst_beta_rest(f: Nat, body2: Ast.Expr, rest: List<&2, Ast.Expr>) -> SubstOut:
  match rest:
    case Nil{}: SOutExpr{body2}
    case Con{h, t}: SOutExpr{Ast.EApp{body2, Con{h, t}}}

def subst_go(
  +fuel: Nat,
  +ts: List<&2, Pair2<String, Ast.TypeExpr>>,
  +es: List<&2, Pair2<String, Ast.Expr>>,
  mode: SubstMode
) -> SubstOut:
  match fuel mode:
    case 0n SMExpr{e}: SOutExpr{e}
    case 0n SMExprs{xs}: SOutExprs{xs}
    case 0n SMType{t}: SOutType{t}
    case 0n SMOptType{mt}: SOutOptType{mt}
    case 0n SMBeta{fn, args}: SOutExpr{Ast.EApp{fn, args}}
    case 1n+f SMExprs{xs}:
      match xs:
        case Nil{}: SOutExprs{Nil{}}
        case Con{h, t}:
          SOutExprs{Con{unwrap_sout_expr(subst_go(f, ts, es, SMExpr{h})), unwrap_sout_exprs(subst_go(f, ts, es, SMExprs{t}))}}
    case 1n+f SMOptType{mt}:
      match mt:
        case None{}: SOutOptType{None{}}
        case Some{t}: SOutOptType{Some{unwrap_sout_type(subst_go(f, ts, es, SMType{t}))}}
    case 1n+f SMBeta{fn, args}:
      match fn args:
        case Ast.ELam{v, _, body} Con{a, rest}:
          match rest:
            case Nil{}:
              subst_go(f, Nil{}, Con{Pair2{v, a}, Nil{}}, SMExpr{body})
            case Con{r1, rt}:
              subst_go(f, Nil{}, Nil{}, SMBeta{unwrap_sout_expr(subst_go(f, Nil{}, Con{Pair2{v, a}, Nil{}}, SMExpr{body})), Con{r1, rt}})
        case f0 Nil{}:
          SOutExpr{f0}
        case f0 non_empty:
          SOutExpr{Ast.EApp{f0, non_empty}}
    case 1n+f SMExpr{e}:
      match e:
        case Ast.EVar{+n}:
          on_maybe(Ast.Expr, SubstOut, expr_lookup(es, n),
            +rep => SOutExpr{rep},
            _ => SOutExpr{Ast.EVar{n}})
        case Ast.ENum{v}: SOutExpr{Ast.ENum{v}}
        case Ast.EFrac{n, d}: SOutExpr{Ast.EFrac{n, d}}
        case Ast.EBin{op, l, r}:
          SOutExpr{Ast.EBin{op, unwrap_sout_expr(subst_go(f, ts, es, SMExpr{l})), unwrap_sout_expr(subst_go(f, ts, es, SMExpr{r}))}}
        case Ast.EUn{op, a}:
          SOutExpr{Ast.EUn{op, unwrap_sout_expr(subst_go(f, ts, es, SMExpr{a}))}}
        case Ast.EApp{fn, args}:
          +fn2 = unwrap_sout_expr(subst_go(f, ts, es, SMExpr{fn}))
          +args2 = unwrap_sout_exprs(subst_go(f, ts, es, SMExprs{args}))
          subst_go(f, Nil{}, Nil{}, SMBeta{fn2, args2})
        case Ast.EField{obj, fld}:
          SOutExpr{Ast.EField{unwrap_sout_expr(subst_go(f, ts, es, SMExpr{obj})), fld}}
        case Ast.ETuple{xs}:
          SOutExpr{Ast.ETuple{unwrap_sout_exprs(subst_go(f, ts, es, SMExprs{xs}))}}
        case Ast.EList{xs}:
          SOutExpr{Ast.EList{unwrap_sout_exprs(subst_go(f, ts, es, SMExprs{xs}))}}
        case Ast.ELam{+v, mty, body}:
          +mty2 = unwrap_sout_opttype(subst_go(f, ts, es, SMOptType{mty}))
          +es2 = drop_expr_bind(v, es)
          SOutExpr{Ast.ELam{v, mty2, unwrap_sout_expr(subst_go(f, ts, es2, SMExpr{body}))}}
        case Ast.ELet{+v, val, body}:
          +val2 = unwrap_sout_expr(subst_go(f, ts, es, SMExpr{val}))
          +es2 = drop_expr_bind(v, es)
          SOutExpr{Ast.ELet{v, val2, unwrap_sout_expr(subst_go(f, ts, es2, SMExpr{body}))}}
        case Ast.EMatch{scrut, arms}:
          SOutExpr{Ast.EMatch{unwrap_sout_expr(subst_go(f, ts, es, SMExpr{scrut})), arms}}
    case 1n+f SMType{ty}:
      match ty:
        case Ast.TName{+n}:
          on_maybe(Ast.TypeExpr, SubstOut, type_lookup(ts, n),
            +rep => SOutType{rep},
            _ => SOutType{Ast.TName{n}})
        case Ast.TApp{h, a}:
          SOutType{Ast.TApp{unwrap_sout_type(subst_go(f, ts, es, SMType{h})), unwrap_sout_type(subst_go(f, ts, es, SMType{a}))}}
        case Ast.TArrow{+b, dom, cod}:
          +dom2 = unwrap_sout_type(subst_go(f, ts, es, SMType{dom}))
          +es2 = if_b(List<&2, Pair2<String, Ast.Expr>>, String.is_empty(b), _ => es, _ => drop_expr_bind(b, es))
          +ts2 = if_b(List<&2, Pair2<String, Ast.TypeExpr>>, String.is_empty(b), _ => ts, _ => drop_type_bind(b, ts))
          SOutType{Ast.TArrow{b, dom2, unwrap_sout_type(subst_go(f, ts2, es2, SMType{cod}))}}
        case Ast.TEq{l, r}:
          SOutType{Ast.TEq{unwrap_sout_expr(subst_go(f, ts, es, SMExpr{l})), unwrap_sout_expr(subst_go(f, ts, es, SMExpr{r}))}}
        case Ast.TPEq{l, r}:
          SOutType{Ast.TPEq{unwrap_sout_expr(subst_go(f, ts, es, SMExpr{l})), unwrap_sout_expr(subst_go(f, ts, es, SMExpr{r}))}}
        case Ast.TLe{l, r}:
          SOutType{Ast.TLe{unwrap_sout_expr(subst_go(f, ts, es, SMExpr{l})), unwrap_sout_expr(subst_go(f, ts, es, SMExpr{r}))}}
        case Ast.TLt{l, r}:
          SOutType{Ast.TLt{unwrap_sout_expr(subst_go(f, ts, es, SMExpr{l})), unwrap_sout_expr(subst_go(f, ts, es, SMExpr{r}))}}
        case Ast.TAnd{a, b}:
          SOutType{Ast.TAnd{unwrap_sout_type(subst_go(f, ts, es, SMType{a})), unwrap_sout_type(subst_go(f, ts, es, SMType{b}))}}
        case Ast.TOr{a, b}:
          SOutType{Ast.TOr{unwrap_sout_type(subst_go(f, ts, es, SMType{a})), unwrap_sout_type(subst_go(f, ts, es, SMType{b}))}}
        case Ast.TNot{p}:
          SOutType{Ast.TNot{unwrap_sout_type(subst_go(f, ts, es, SMType{p}))}}
        case Ast.TExists{+v, t, body}:
          +t2 = unwrap_sout_type(subst_go(f, ts, es, SMType{t}))
          SOutType{Ast.TExists{v, t2, unwrap_sout_type(subst_go(f, drop_type_bind(v, ts), drop_expr_bind(v, es), SMType{body}))}}
        case Ast.TForall{+v, t, body}:
          +t2 = unwrap_sout_type(subst_go(f, ts, es, SMType{t}))
          SOutType{Ast.TForall{v, t2, unwrap_sout_type(subst_go(f, drop_type_bind(v, ts), drop_expr_bind(v, es), SMType{body}))}}
        case Ast.TTop{}: SOutType{Ast.TTop{}}
        case Ast.TBot{}: SOutType{Ast.TBot{}}
        case Ast.TPred{+n, args}:
          +args2 = unwrap_sout_exprs(subst_go(f, ts, es, SMExprs{args}))
          on_maybe(Ast.TypeExpr, SubstOut, type_lookup(ts, n),
            +rep => subst_tpred_head(rep, n, args2),
            _ => SOutType{Ast.TPred{n, args2}})

def subst_expr(es: List<&2, Pair2<String, Ast.Expr>>, e: Ast.Expr) -> Ast.Expr:
  unwrap_sout_expr(subst_go(128n, Nil{}, es, SMExpr{e}))

def subst_type(ts: List<&2, Pair2<String, Ast.TypeExpr>>, es: List<&2, Pair2<String, Ast.Expr>>, ty: Ast.TypeExpr) -> Ast.TypeExpr:
  unwrap_sout_type(subst_go(128n, ts, es, SMType{ty}))

# Peel leading `TForall` / `TArrow` binders into `Ast.Param` list + inner body.
def peel_binders.go(
  ty: Ast.TypeExpr,
  +idx: Nat,
  acc: List<&2, Ast.Param>
) -> Pair2<List<&2, Ast.Param>, Ast.TypeExpr>:
  match ty:
    case Ast.TForall{v, t, body}:
      peel_binders.go(body, 1n+idx, Con{Ast.Param{v, t, False{}}, acc})
    case Ast.TArrow{+b, dom, cod}:
      +name = if_b(String, String.is_empty(b), _ => "_h" ++ Nat.show(idx), _ => b)
      peel_binders.go(cod, 1n+idx, Con{Ast.Param{name, dom, False{}}, acc})
    case other:
      Pair2{List.reverse(&2, Ast.Param, acc), other}

def peel_leading_binders(ty: Ast.TypeExpr) -> Pair2<List<&2, Ast.Param>, Ast.TypeExpr>:
  peel_binders.go(ty, 0n, Nil{})

# Check if a named type is a declared struct/data/alias in `env`
def is_known_named_type(+env: Env.Env, +n: String) -> Bool:
  Bool.or(Maybe.is_some(&2, Env.StructInfo, Env.Env.find_struct(env, n)),
  Bool.or(Maybe.is_some(&2, Env.DataInfo, Env.Env.find_data(env, n)),
          Maybe.is_some(&2, Env.AliasInfo, Env.Env.find_alias(env, n))))

def tname_of(ty: Ast.TypeExpr) -> Maybe<&2, String>:
  match ty:
    case Ast.TName{n}: Some{n}
    case _: None{}

def head_name_of_type(ty: Ast.TypeExpr) -> Maybe<&2, String>:
  match ty:
    case Ast.TName{n}: Some{n}
    case Ast.TApp{h, a}:
      tname_of(Env.Pair2.fst(Ast.TypeExpr, List<&2, Ast.TypeExpr>, Env.tapp_spine(Ast.TApp{h, a}, Nil{})))
    case Ast.TPred{n, _}: Some{n}
    case _: None{}

# Check if a parameter should become a Bend 2 `~` template parameter:
# ONLY known `Type`-kinded structs/categories/datas/aliases (NOT arrows, NOT
# universes, NOT dotted carrier types like `C.Obj` or `C.State(A)`)!
def is_template_eligible_type(+env: Env.Env, +ty: Ast.TypeExpr) -> Bool:
  match ty:
    case Ast.TArrow{_, _, _}: False{}
    case Ast.TForall{_, _, _}: False{}
    case Ast.TNot{_}: False{}
    case _:
      on_maybe(String, Bool, head_name_of_type(ty),
        +hn =>
          if_b(Bool, Bool.or(String.eq(hn, "Type"), String.eq(hn, "Data")),
            _ => False{},
            _ => Bool.and(is_known_named_type(env, hn), Env.Env.is_type_kinded(env, ty))),
        _ => False{})

def def_returns_type(+env: Env.Env, +hn: String) -> Bool:
  on_maybe(Env.DefInfo, Bool, Env.Env.find_def(env, hn),
    +di => Env.is_type_family_decl(Env.DefInfo.ret(di)),
    _ => False{})

# True when a parameter of type `ty` is `Data`-kinded (supports `+` copyable binder),
# treating carrier types (`Obj`, `C.Obj`, `C.State(A)`) as `Data` since `Type` lowers to `Data`.
def is_param_data_kinded(+env: Env.Env, +ty: Ast.TypeExpr) -> Bool:
  match ty:
    case Ast.TArrow{_, _, _}: False{}
    case Ast.TForall{_, _, _}: False{}
    case Ast.TNot{_}: False{}
    case _:
      on_maybe(String, Bool, head_name_of_type(ty),
        +hn =>
          if_b(Bool, Bool.or(String.eq(hn, "Type"), Bool.or(String.eq(hn, "Data"), String.eq(hn, "Prop"))),
            _ => False{},
            _ => if_b(Bool, Env.is_builtin_type_name(hn),
              _ => False{},
              _ => if_b(Bool, def_returns_type(env, hn),
                _ => False{},
                _ => if_b(Bool, is_known_named_type(env, hn),
                  _ => Env.Env.is_data_kinded(env, ty),
                  _ => True{})))),
        _ => Env.Env.is_data_kinded(env, ty))

def count_leading_templates(+env: Env.Env, ps: List<&2, Ast.Param>) -> Nat:
  match ps:
    case Nil{}: 0n
    case Con{Ast.Param{_, ty, imp}, rest}:
      if_b(Nat, Bool.and(Bool.not(imp), is_template_eligible_type(env, ty)),
        _ => 1n+count_leading_templates(env, rest),
        _ => 0n)

# ----------------------------------------------------------------------------
# 2. Shared Bend 2 Expression & Type Emitter (Used by Both `Engine` & `Emit`)
# ----------------------------------------------------------------------------

def map_builtin_type_name(+n: String) -> Maybe<&2, String>:
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "Q"), String.eq(n, "ℚ")), _ => Some{"B.Q"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "PosQ"), String.eq(n, "ℚ₊")), _ => Some{"B.PosQ"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "HQ"), String.eq(n, "ℍ")), _ => Some{"B.HQ"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "CQ"), Bool.or(String.eq(n, "ℂ"), String.eq(n, "ℂℚ"))), _ => Some{"B.CQ"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "Z"), String.eq(n, "ℤ")), _ => Some{"B.Z"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "Pos"), _ => Some{"B.Pos"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "BNat"), _ => Some{"B.BNat"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "Nat"), Bool.or(String.eq(n, "ℕ"), String.eq(n, "N"))), _ => Some{"Nat"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "Bool"), _ => Some{"Bool"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "String"), _ => Some{"String"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "U32"), _ => Some{"U32"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "F32"), _ => Some{"F32"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "Char"), _ => Some{"Char"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "Unit"), _ => Some{"Unit"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "Empty"), _ => Some{"Empty"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "Type"), _ => Some{"Data"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "Data"), _ => Some{"Data"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "Governed"), _ => Some{"B.Governed"}, _ =>
  None{}))))))))))))))))))

def map_builtin_nullary_val(+n: String) -> Maybe<&2, String>:
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qZero"), String.eq(n, "Q.zero")), _ => Some{"B.Q.zero()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qOne"), String.eq(n, "Q.one")), _ => Some{"B.Q.one()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "qNegOne"), _ => Some{"B.Q.neg_one()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qTwo"), String.eq(n, "Q.two")), _ => Some{"B.Q.two()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qThree"), String.eq(n, "Q.three")), _ => Some{"B.Q.three()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qFour"), String.eq(n, "Q.four")), _ => Some{"B.Q.four()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qFive"), String.eq(n, "Q.five")), _ => Some{"B.Q.five()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qHalf"), String.eq(n, "Q.half")), _ => Some{"B.Q.half()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "qThird"), _ => Some{"B.Q.of_posq(B.PosQ.third())"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "qQuarter"), _ => Some{"B.Q.of_posq(B.PosQ.one_quarter())"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "qFifteenth"), _ => Some{"B.Q.of_posq(B.PosQ.fifteenth())"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "posOne"), String.eq(n, "PosQ.one")), _ => Some{"B.PosQ.one()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "posTwo"), _ => Some{"B.PosQ.two()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "posThree"), _ => Some{"B.PosQ.three()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "posFive"), _ => Some{"B.PosQ.five()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "posSeven"), _ => Some{"B.PosQ.seven()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "posEight"), _ => Some{"B.PosQ.eight()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "posFifteen"), _ => Some{"B.PosQ.fifteen()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "posHalf"), String.eq(n, "PosQ.half")), _ => Some{"B.PosQ.half()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "posThird"), _ => Some{"B.PosQ.third()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "posTwoThirds"), _ => Some{"B.PosQ.two_thirds()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "posQuarter"), String.eq(n, "posOneQuarter")), _ => Some{"B.PosQ.one_quarter()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "posThreeQuarters"), _ => Some{"B.PosQ.three_quarters()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hZero"), String.eq(n, "HQ.zero")), _ => Some{"B.HQ.zero()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hOne"), String.eq(n, "HQ.one")), _ => Some{"B.HQ.one()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hI"), String.eq(n, "HQ.i")), _ => Some{"B.HQ.i()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hJ"), String.eq(n, "HQ.j")), _ => Some{"B.HQ.j()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hK"), String.eq(n, "HQ.k")), _ => Some{"B.HQ.k()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "True"), _ => Some{"True{}"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "False"), _ => Some{"False{}"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "tt"), String.eq(n, "unit")), _ => Some{"Unit{}"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "Z.zero"), _ => Some{"B.Z.zero()"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "Z.one"), _ => Some{"B.Z.one()"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "Zero"), String.eq(n, ".zero")), _ => Some{"0n"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "star"), _ => Some{"KEC.Star{}"}, _ =>
  None{})))))))))))))))))))))))))))))))))))

def map_builtin_fn_name(+n: String) -> Maybe<&2, String>:
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qOfPos"), String.eq(n, "Q.of_posq")), _ => Some{"B.Q.of_posq"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qInvPos"), String.eq(n, "Q.inv_posq")), _ => Some{"B.Q.inv_posq"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qDivPos"), String.eq(n, "Q.div_posq")), _ => Some{"B.Q.div_posq"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qAdd"), String.eq(n, "Q.add")), _ => Some{"B.Q.add"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qSub"), String.eq(n, "Q.sub")), _ => Some{"B.Q.sub"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qMul"), String.eq(n, "Q.mul")), _ => Some{"B.Q.mul"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qNeg"), String.eq(n, "Q.neg")), _ => Some{"B.Q.neg"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "qSq"), String.eq(n, "Q.sq")), _ => Some{"B.Q.sq"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "posAdd"), String.eq(n, "PosQ.add")), _ => Some{"B.PosQ.add"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "posMul"), String.eq(n, "PosQ.mul")), _ => Some{"B.PosQ.mul"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "posDiv"), String.eq(n, "PosQ.div")), _ => Some{"B.PosQ.div"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "posInv"), String.eq(n, "PosQ.inv")), _ => Some{"B.PosQ.inv"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "posPow"), String.eq(n, "PosQ.pow")), _ => Some{"B.PosQ.pow"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "prodPosQ"), String.eq(n, "PosQ.prod")), _ => Some{"B.PosQ.prod"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hAdd"), String.eq(n, "HQ.add")), _ => Some{"B.HQ.add"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hSub"), String.eq(n, "HQ.sub")), _ => Some{"B.HQ.sub"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hNeg"), String.eq(n, "HQ.neg")), _ => Some{"B.HQ.neg"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hMul"), String.eq(n, "HQ.mul")), _ => Some{"B.HQ.mul"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hScale"), String.eq(n, "HQ.scale")), _ => Some{"B.HQ.scale"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hConj"), String.eq(n, "HQ.conj")), _ => Some{"B.HQ.conj"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hComm"), String.eq(n, "HQ.comm")), _ => Some{"B.HQ.comm"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hDot3"), String.eq(n, "HQ.dot3")), _ => Some{"B.HQ.dot3"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "hNormSq"), String.eq(n, "HQ.norm_sq")), _ => Some{"B.HQ.norm_sq"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(n, "wilsonAction"), String.eq(n, "HQ.wilson")), _ => Some{"B.HQ.wilson"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "HQ.w"), _ => Some{"B.HQ.w"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "HQ.x"), _ => Some{"B.HQ.x"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "HQ.y"), _ => Some{"B.HQ.y"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "HQ.z"), _ => Some{"B.HQ.z"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "CQ.re"), _ => Some{"B.CQ.re"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "CQ.im"), _ => Some{"B.CQ.im"}, _ =>
  if_b(Maybe<&2, String>, String.eq(n, "CQ.one_sub"), _ => Some{"B.CQ.one_sub"}, _ =>
  None{})))))))))))))))))))))))))))))))

def qual_mod_item(+cur_mod: String, +item_mod: String, +item_name: String) -> String:
  if_b(String, Bool.or(String.is_empty(item_mod), Bool.or(String.eq(item_mod, cur_mod), String.eq(item_mod, "Base"))),
    _ => sanitize_ident(item_name),
    _ => Env.module_to_bend_alias(item_mod) ++ "." ++ sanitize_ident(item_name))

def emit_num_hq(n: Nat) -> String:
  match n:
    case 0n: "B.HQ.zero()"
    case 1n: "B.HQ.one()"
    case _: "B.HQ{" ++ Solver.Rat.show_bend(Solver.Rat.of_nat(n)) ++ ", B.Q.zero(), B.Q.zero(), B.Q.zero()}"

def emit_num_posq(n: Nat) -> String:
  match n:
    case 0n: "B.PosQ.one()"
    case 1n: "B.PosQ.one()"
    case _: "B.PosQ{" ++ Solver.Nat.show_bend_pos(n) ++ ", B.P1{}}"

def emit_num_lit(+val: String, +hint: String) -> String:
  +n = parse_nat_or_zero(val)
  if_b(String, String.eq(hint, "Nat"),
    _ => Nat.show(n) ++ "n",
    _ => if_b(String, String.eq(hint, "HQ"),
      _ => emit_num_hq(n),
      _ => if_b(String, String.eq(hint, "PosQ"),
        _ => emit_num_posq(n),
        _ => Solver.Rat.show_bend(Solver.Rat.of_nat(n)))))

def emit_frac_lit(+num: String, +den: String, +hint: String) -> String:
  +n = parse_nat_or_zero(num)
  +d = parse_nat_or_zero(den)
  if_b(String, String.eq(hint, "PosQ"),
    _ => "B.PosQ{" ++ Solver.Nat.show_bend_pos(n) ++ ", " ++ Solver.Nat.show_bend_pos(d) ++ "}",
    _ => Solver.Rat.show_bend(Solver.Rat.mk(n, False{}, d)))

def infer_head_str(+env: Env.Env, +locals: List<&2, Env.Pair2<String, Ast.TypeExpr>>, e: Ast.Expr) -> String:
  on_maybe(Ast.TypeExpr, String, Env.Env.infer_expr_type(env, locals, e),
    +ty => Maybe.default(&2, String, Env.Env.type_head_name(env, ty), "Q"),
    _ => "Q")

def infer_eq_head_str(+env: Env.Env, +locals: List<&2, Env.Pair2<String, Ast.TypeExpr>>, l: Ast.Expr, r: Ast.Expr) -> String:
  on_maybe(Ast.TypeExpr, String, Env.Env.infer_eq_type(env, locals, l, r),
    +ty => Maybe.default(&2, String, Env.Env.type_head_name(env, ty), "Q"),
    _ => "Q")

def pick_arith_hint(+env: Env.Env, +locals: List<&2, Env.Pair2<String, Ast.TypeExpr>>, +l: Ast.Expr, +r: Ast.Expr, +hint: String) -> String:
  +tl = Env.Env.infer_expr_type(env, locals, l)
  +tr = Env.Env.infer_expr_type(env, locals, r)
  +hl = Maybe.bind(&2, Ast.TypeExpr, String, tl, t => Env.Env.type_head_name(env, t))
  +hr = Maybe.bind(&2, Ast.TypeExpr, String, tr, t => Env.Env.type_head_name(env, t))
  +is_hq = Bool.or(Env.head_is(hl, "HQ"), Bool.or(Env.head_is(hr, "HQ"), String.eq(hint, "HQ")))
  +is_posq = Bool.and(Bool.not(is_hq), Bool.or(Bool.and(Env.head_is(hl, "PosQ"), Env.head_is(hr, "PosQ")),
             Bool.or(String.eq(hint, "PosQ"),
             Bool.or(Bool.and(Env.head_is(hl, "PosQ"), Env.is_num_lit(r)),
                     Bool.and(Env.is_num_lit(l), Env.head_is(hr, "PosQ"))))))
  +is_nat = Bool.and(Bool.not(is_hq), Bool.and(Bool.not(is_posq),
            Bool.or(String.eq(hint, "Nat"),
            Bool.or(Bool.and(Env.head_is(hl, "Nat"), Env.head_is(hr, "Nat")),
            Bool.or(Bool.and(Env.head_is(hl, "Nat"), Env.is_num_lit(r)),
                    Bool.and(Env.is_num_lit(l), Env.head_is(hr, "Nat")))))))
  if_b(String, is_hq, _ => "HQ", _ =>
  if_b(String, is_posq, _ => "PosQ", _ =>
  if_b(String, is_nat, _ => "Nat", _ => "Q")))

def expand_pow_str(+mul_fn: String, +one_s: String, +base_s: String, exp: Nat) -> String:
  match exp:
    case 0n: one_s
    case 1n: base_s
    case 1n+p:
      mul_fn ++ "(" ++ expand_pow_str(mul_fn, one_s, base_s, p) ++ ", " ++ base_s ++ ")"

def prepend_tilde_args(ntilde: Nat, args: List<&2, String>) -> List<&2, String>:
  match ntilde args:
    case 0n xs: xs
    case _ Nil{}: Nil{}
    case 1n+p Con{h, t}:
      Con{"~" ++ h, prepend_tilde_args(p, t)}

def is_nullary_def(+env: Env.Env, +name: String) -> Bool:
  on_maybe(Env.DefInfo, Bool, Env.Env.find_def(env, name),
    +di => List.is_empty(&2, Ast.Param, Env.DefInfo.params(di)),
    _ => False{})

def is_nullary_law(+env: Env.Env, +name: String) -> Bool:
  on_maybe(Env.LawInfo, Bool, Env.Env.find_law(env, name),
    +li =>
      +peeled = peel_leading_binders(law_prop(li))
      Bool.and(List.is_empty(&2, Ast.Param, law_params(li)), List.is_empty(&2, Ast.Param, Pair2.fst(List<&2, Ast.Param>, Ast.TypeExpr, peeled))),
    _ => False{})

def def_template_count(+env: Env.Env, +name: String) -> Nat:
  on_maybe(Env.DefInfo, Nat, Env.Env.find_def(env, name),
    +di => count_leading_templates(env, Env.DefInfo.params(di)),
    _ => on_maybe(Env.LawInfo, Nat, Env.Env.find_law(env, name),
      +li =>
        +peeled = peel_leading_binders(law_prop(li))
        count_leading_templates(env, List.append(&2, Ast.Param, law_params(li), Pair2.fst(List<&2, Ast.Param>, Ast.TypeExpr, peeled))),
      _ => 0n))

def def_module_of(+env: Env.Env, +name: String) -> String:
  on_maybe(Env.DefInfo, String, Env.Env.find_def(env, name),
    +di => def_mod(di),
    _ => on_maybe(Env.LawInfo, String, Env.Env.find_law(env, name),
      +li => law_mod(li),
      _ => ""))

def struct_module_of(+env: Env.Env, +name: String) -> String:
  on_maybe(Env.StructInfo, String, Env.Env.find_struct(env, name),
    +si => struct_mod(si),
    _ => "")

def data_module_of(+env: Env.Env, +name: String) -> String:
  on_maybe(Env.DataInfo, String, Env.Env.find_data(env, name),
    +di => data_mod(di),
    _ => "")

def type_module_of(+env: Env.Env, +name: String) -> String:
  on_maybe(Env.StructInfo, String, Env.Env.find_struct(env, name),
    +si => struct_mod(si),
    _ => on_maybe(Env.DataInfo, String, Env.Env.find_data(env, name),
      +di => data_mod(di),
      _ => ""))

def alias_info_nullary(+env: Env.Env, +name: String) -> Maybe<&2, String>:
  on_maybe(Env.AliasInfo, Maybe<&2, String>, Env.Env.find_alias(env, name),
    +ai =>
      +am = alias_mod(ai)
      if_b(Maybe<&2, String>, Bool.and(Bool.not(Env.is_builtin_mod(am)), List.is_empty(&2, Ast.Param, Env.AliasInfo.params(ai))),
        _ => Some{am},
        _ => None{}),
    _ => None{})

# Extract type args from a `TApp` spine for parameterized struct accessor calls.
def tapp_args_of(ty: Ast.TypeExpr, acc: List<&2, Ast.TypeExpr>) -> List<&2, Ast.TypeExpr>:
  match ty:
    case Ast.TApp{h, a}: tapp_args_of(h, Con{a, acc})
    case _: acc

# Context for emitting types/expressions (handles current module + struct accessor field rewrites).
type EmitCtx is Data:
  EmitCtx{
    env: Env.Env,
    cur_mod: String,
    locals: List<&2, Env.Pair2<String, Ast.TypeExpr>>,
    field_rewrites: List<&2, Pair2<String, String>>
  }

def EmitCtx.env(ctx: EmitCtx) -> Env.Env:
  match ctx:
    case EmitCtx{env, _, _, _}: env

def EmitCtx.add_local(+ctx: EmitCtx, +v: String, ty: Ast.TypeExpr) -> EmitCtx:
  EmitCtx{env, cm, ls, fr} = ctx
  EmitCtx{env, cm, Con{Env.Pair2{v, ty}, ls}, fr}

type EmitMode is Data:
  EMExpr{e: Ast.Expr, hint: String}
  EMExprs{es: List<&2, Ast.Expr>, hint: String}
  EMType{ty: Ast.TypeExpr}
  EMTypes{tys: List<&2, Ast.TypeExpr>}
  EMArms{arms: List<&2, Ast.MatchArm>, hint: String}

type EmitOut is Data:
  EOutStr{s: String}
  EOutStrs{ss: List<&2, String>}

def unwrap_estr(o: EmitOut) -> String:
  match o:
    case EOutStr{s}: s
    case _: ""

def unwrap_estrs(o: EmitOut) -> List<&2, String>:
  match o:
    case EOutStrs{ss}: ss
    case _: Nil{}

def wrap_if_arrow(ty: Ast.TypeExpr, s: String) -> String:
  match ty:
    case Ast.TArrow{_, _, _}: "(" ++ s ++ ")"
    case Ast.TForall{_, _, _}: "(" ++ s ++ ")"
    case _: s

def emit_match_arm_binders(bs: List<&2, String>) -> String:
  match bs:
    case Nil{}: ""
    case Con{b, Nil{}}: "+" ++ sanitize_ident(b)
    case Con{b, rest}: "+" ++ sanitize_ident(b) ++ ", " ++ emit_match_arm_binders(rest)

def emit_succ_pat(bs: List<&2, String>) -> String:
  match bs:
    case Con{p, _}: "1n+" ++ sanitize_ident(p)
    case Nil{}: "1n+_"

def emit_ctor_pat(+ctor: String, +bs: List<&2, String>) -> String:
  if_b(String, Bool.or(String.eq(ctor, ".nil"), String.eq(ctor, "nil")),
    _ => "Nil{}",
    _ => if_b(String, Bool.or(String.eq(ctor, ".cons"), String.eq(ctor, "cons")),
      _ => "Con{" ++ emit_match_arm_binders(bs) ++ "}",
      _ => if_b(String, Bool.or(String.eq(ctor, ".zero"), String.eq(ctor, "Zero")),
        _ => "0n",
        _ => if_b(String, Bool.or(String.eq(ctor, ".succ"), String.eq(ctor, "Succ")),
          _ => emit_succ_pat(bs),
          _ =>
            +cname = if_b(String, String.starts_with(ctor, "."), _ => String.drop(ctor, 1n), _ => ctor)
            sanitize_ident(cname) ++ "{" ++ emit_match_arm_binders(bs) ++ "}"))))

def emit_list_con(ss: List<&2, String>) -> String:
  match ss:
    case Nil{}: "Nil{}"
    case Con{h, t}: "Con{" ++ h ++ ", " ++ emit_list_con(t) ++ "}"

def emit_pow_expr(+ah: String, +lhs_s: String, +rhs_s: String, rhs: Ast.Expr) -> String:
  match rhs:
    case Ast.ENum{ev}:
      +en = parse_nat_or_zero(ev)
      if_b(String, String.eq(ah, "PosQ"),
        _ => "B.PosQ.pow(" ++ lhs_s ++ ", " ++ Nat.show(en) ++ "n)",
        _ => if_b(String, String.eq(ah, "HQ"),
          _ => expand_pow_str("B.HQ.mul", "B.HQ.one()", lhs_s, en),
          _ => expand_pow_str("B.Q.mul", "B.Q.one()", lhs_s, en)))
    case _:
      "B.PosQ.pow(" ++ lhs_s ++ ", " ++ rhs_s ++ ")"

def emit_div_rhs(+ls: String, +rs: String, rhs: Ast.Expr) -> String:
  match rhs:
    case Ast.ENum{dv}:
      +dn = parse_nat_or_zero(dv)
      "B.Q.mul(" ++ ls ++ ", " ++ Solver.Rat.show_bend(Solver.Rat.mk(1n, False{}, dn)) ++ ")"
    case _:
      "B.Q.div_posq(" ++ ls ++ ", " ++ rs ++ ")"

def emit_succ_app(args_s: List<&2, String>) -> String:
  match args_s:
    case Con{a, _}: "1n+" ++ a
    case Nil{}: "1n+0n"

def emit_tuple_strs(ss: List<&2, String>) -> String:
  match ss:
    case Con{w, Con{x, Con{y, Con{z, Nil{}}}}}:
      "B.HQ{" ++ w ++ ", " ++ x ++ ", " ++ y ++ ", " ++ z ++ "}"
    case _:
      "(" ++ String.join(ss, ", ") ++ ")"

def emit_lam_is_dk(+env: Env.Env, mty: Maybe<&2, Ast.TypeExpr>) -> Bool:
  match mty:
    case Some{t}: Env.Env.is_data_kinded(env, t)
    case None{}: True{}

def emit_lam_ctx(+ctx: EmitCtx, +v: String, mty: Maybe<&2, Ast.TypeExpr>) -> EmitCtx:
  match mty:
    case Some{t}: EmitCtx.add_local(ctx, v, t)
    case None{}: ctx

def emit_container_ty(+env: Env.Env, +cname: String, targs: List<&2, Ast.TypeExpr>, targs_s: List<&2, String>) -> String:
  match targs targs_s:
    case Con{at, _} Con{as, _}:
      +q = if_b(String, Env.Env.is_type_kinded(env, at), _ => "&1", _ => "&2")
      cname ++ "<" ++ q ++ ", " ++ as ++ ">"
    case _ _:
      cname ++ "<&2, Data>"

def apply_field_rewrite(+rep: String, +args_s: List<&2, String>) -> String:
  if_b(String, String.ends_with(rep, ")"),
    _ =>
      +stem = String.reverse(String.drop(String.reverse(rep), 1n))
      if_b(String, List.is_empty(&2, String, args_s),
        _ => rep,
        _ => stem ++ ", " ++ String.join(args_s, ", ") ++ ")"),
    _ => rep ++ "(" ++ String.join(args_s, ", ") ++ ")")

def find_ctor_in_cs(cs: List<&2, Ast.CtorDecl>, +cname: String) -> Bool:
  match cs:
    case Nil{}: False{}
    case Con{Ast.CtorDecl{n, _, _}, rest}:
      if_b(Bool, String.eq(n, cname), _ => True{}, _ => find_ctor_in_cs(rest, cname))

def find_ctor_mod(ds: List<&2, Env.DataInfo>, +cname: String) -> Maybe<&2, String>:
  match ds:
    case Nil{}: None{}
    case Con{Env.DataInfo{_, m, _, cs}, rest}:
      if_b(Maybe<&2, String>, find_ctor_in_cs(cs, cname), _ => Some{m}, _ => find_ctor_mod(rest, cname))

def emit_tapp_head(
  +env: Env.Env,
  +cur_mod: String,
  +locals: List<&2, Env.Pair2<String, Ast.TypeExpr>>,
  +fr: List<&2, Pair2<String, String>>,
  +hd: Ast.TypeExpr,
  +hd_s: String,
  +targs: List<&2, Ast.TypeExpr>,
  +targs_s: List<&2, String>,
  emit_types_fn: List<&2, Ast.TypeExpr> -> List<&2, String>
) -> String:
  match hd:
    case Ast.TName{+hn}:
      if_b(String, Bool.or(String.eq(hn, "List"), String.eq(hn, "PList")),
        _ => emit_container_ty(env, "List", targs, targs_s),
        _ => if_b(String, Bool.or(String.eq(hn, "Maybe"), String.eq(hn, "Option")),
          _ => emit_container_ty(env, "Maybe", targs, targs_s),
          _ => on_maybe(Pair2<String, String>, String, split_first_dot(hn),
            +pr =>
              +obj_n = Pair2.fst(String, String, pr)
              +fld_n = Pair2.snd(String, String, pr)
              on_maybe(Ast.TypeExpr, String, env_locals_lookup(locals, obj_n),
                +ot =>
                  +stargs = emit_types_fn(tapp_args_of(ot, Nil{}))
                  +all_args = List.append(&2, String, stargs, Con{sanitize_ident(obj_n), targs_s})
                  on_maybe(String, String, Env.Env.type_head_name(env, ot),
                    +sname => qual_mod_item(cur_mod, struct_module_of(env, sname), sname) ++ "." ++ sanitize_ident(fld_n) ++ "(" ++ String.join(all_args, ", ") ++ ")",
                    _ => sanitize_ident(hn) ++ "(" ++ String.join(targs_s, ", ") ++ ")"),
                _ => sanitize_ident(hn) ++ "(" ++ String.join(targs_s, ", ") ++ ")"),
            _ => on_maybe(String, String, str_lookup(fr, hn),
              +rep => apply_field_rewrite(rep, targs_s),
              _ =>
                if_b(String, Bool.or(Maybe.is_some(&2, Env.StructInfo, Env.Env.find_struct(env, hn)),
                             Bool.or(Maybe.is_some(&2, Env.DataInfo, Env.Env.find_data(env, hn)),
                                     String.eq(hn, "Governed"))),
                  _ => hd_s ++ "<" ++ String.join(targs_s, ", ") ++ ">",
                  _ => hd_s ++ "(" ++ String.join(targs_s, ", ") ++ ")")))))
    case _:
      hd_s ++ "(" ++ String.join(targs_s, ", ") ++ ")"

def emit_core(+fuel: Nat, mode: EmitMode, +ctx: EmitCtx) -> EmitOut:
  match fuel mode:
    case 0n EMExpr{_, _}: EOutStr{"_"}
    case 0n EMExprs{_, _}: EOutStrs{Nil{}}
    case 0n EMType{_}: EOutStr{"_"}
    case 0n EMTypes{_}: EOutStrs{Nil{}}
    case 0n EMArms{_, _}: EOutStr{""}

    case 1n+f EMExprs{es, +hint}:
      match es:
        case Nil{}: EOutStrs{Nil{}}
        case Con{h, t}:
          EOutStrs{Con{
            unwrap_estr(emit_core(f, EMExpr{h, hint}, ctx)),
            unwrap_estrs(emit_core(f, EMExprs{t, hint}, ctx))}}

    case 1n+f EMTypes{tys}:
      match tys:
        case Nil{}: EOutStrs{Nil{}}
        case Con{h, t}:
          EOutStrs{Con{
            unwrap_estr(emit_core(f, EMType{h}, ctx)),
            unwrap_estrs(emit_core(f, EMTypes{t}, ctx))}}

    case 1n+f EMArms{arms, +hint}:
      match arms:
        case Nil{}: EOutStr{""}
        case Con{Ast.MatchArm{ctor, binders, body}, rest}:
          +b_str = unwrap_estr(emit_core(f, EMExpr{body, hint}, ctx))
          +one = "  case " ++ emit_ctor_pat(ctor, binders) ++ ":\n" ++ indent_block(b_str, "    ")
          +r_str = unwrap_estr(emit_core(f, EMArms{rest, hint}, ctx))
          if_b(EmitOut, String.is_empty(r_str),
            _ => EOutStr{one},
            _ => EOutStr{one ++ "\n" ++ r_str})

    # --- Expressions ---
    case 1n+f EMExpr{e, +hint}:
      match e:
        case Ast.ENum{v}:
          EOutStr{emit_num_lit(v, hint)}
        case Ast.EFrac{n, d}:
          EOutStr{emit_frac_lit(n, d, hint)}
        case Ast.EVar{+n}:
          EmitCtx{+env, +cur_mod, +locals, +fr} = ctx
          on_maybe(String, EmitOut, str_lookup(fr, n),
            +rep => EOutStr{rep},
            _ => on_maybe(Ast.TypeExpr, EmitOut, env_locals_lookup(locals, n),
              +_ => EOutStr{sanitize_ident(n)},
              _ => on_maybe(String, EmitOut, map_builtin_nullary_val(n),
                +bv => EOutStr{bv},
                _ => on_maybe(String, EmitOut, map_builtin_fn_name(n),
                  +bf => EOutStr{bf},
                  _ => on_maybe(String, EmitOut, map_builtin_type_name(n),
                    +bt => EOutStr{bt},
                    _ =>
                      if_b(EmitOut, Bool.or(is_nullary_def(env, n), is_nullary_law(env, n)),
                        _ => EOutStr{qual_mod_item(cur_mod, def_module_of(env, n), n) ++ "()"},
                        _ => on_maybe(Env.StructInfo, EmitOut, Env.Env.find_struct(env, n),
                          +si => EOutStr{qual_mod_item(cur_mod, struct_mod(si), Env.StructInfo.name(si))},
                          _ => on_maybe(Env.DataInfo, EmitOut, Env.Env.find_data(env, n),
                            +di => EOutStr{qual_mod_item(cur_mod, data_mod(di), data_name(di))},
                            _ => on_maybe(String, EmitOut, find_ctor_mod(Env.Env.datas(env), n),
                              +cm => EOutStr{qual_mod_item(cur_mod, cm, n) ++ "{}"},
                              _ => EOutStr{qual_mod_item(cur_mod, def_module_of(env, n), n)})))))))))
        case Ast.EUn{+op, +arg}:
          EmitCtx{+env, _, +locals, _} = ctx
          if_b(EmitOut, String.eq(op, "normSq"),
            _ => EOutStr{"B.HQ.norm_sq(" ++ unwrap_estr(emit_core(f, EMExpr{arg, "HQ"}, ctx)) ++ ")"},
            _ => if_b(EmitOut, String.eq(op, "wilson"),
              _ => EOutStr{"B.HQ.wilson(" ++ unwrap_estr(emit_core(f, EMExpr{arg, "HQ"}, ctx)) ++ ")"},
              _ => if_b(EmitOut, String.eq(op, "dag"),
                _ => EOutStr{"B.HQ.conj(" ++ unwrap_estr(emit_core(f, EMExpr{arg, "HQ"}, ctx)) ++ ")"},
                _ => if_b(EmitOut, String.eq(op, "inv"),
                  _ =>
                    +a_s = unwrap_estr(emit_core(f, EMExpr{arg, "PosQ"}, ctx))
                    if_b(EmitOut, String.eq(hint, "Q"),
                      _ => EOutStr{"B.Q.inv_posq(" ++ a_s ++ ")"},
                      _ => EOutStr{"B.PosQ.inv(" ++ a_s ++ ")"}),
                  _ => if_b(EmitOut, String.eq(op, "neg"),
                    _ =>
                      +ah = infer_head_str(env, locals, arg)
                      if_b(EmitOut, Bool.or(String.eq(ah, "HQ"), String.eq(hint, "HQ")),
                        _ => EOutStr{"B.HQ.neg(" ++ unwrap_estr(emit_core(f, EMExpr{arg, "HQ"}, ctx)) ++ ")"},
                        _ => if_b(EmitOut, String.eq(ah, "PosQ"),
                          _ => EOutStr{"B.Q.neg(B.Q.of_posq(" ++ unwrap_estr(emit_core(f, EMExpr{arg, "PosQ"}, ctx)) ++ "))"},
                          _ => EOutStr{"B.Q.neg(" ++ unwrap_estr(emit_core(f, EMExpr{arg, "Q"}, ctx)) ++ ")"})),
                    _ => if_b(EmitOut, String.eq(op, "sq"),
                      _ =>
                        +ah = infer_head_str(env, locals, arg)
                        if_b(EmitOut, Bool.or(String.eq(ah, "HQ"), String.eq(hint, "HQ")),
                          _ =>
                            +as = unwrap_estr(emit_core(f, EMExpr{arg, "HQ"}, ctx))
                            EOutStr{"B.HQ.mul(" ++ as ++ ", " ++ as ++ ")"},
                          _ => if_b(EmitOut, String.eq(ah, "PosQ"),
                            _ =>
                              +as = unwrap_estr(emit_core(f, EMExpr{arg, "PosQ"}, ctx))
                              EOutStr{"B.PosQ.mul(" ++ as ++ ", " ++ as ++ ")"},
                            _ => EOutStr{"B.Q.sq(" ++ unwrap_estr(emit_core(f, EMExpr{arg, "Q"}, ctx)) ++ ")"})),
                      _ => EOutStr{unwrap_estr(emit_core(f, EMExpr{arg, hint}, ctx))}))))))
        case Ast.EBin{+op, +lhs, +rhs}:
          EmitCtx{+env, _, +locals, _} = ctx
          if_b(EmitOut, String.eq(op, "comm"),
            _ => EOutStr{"B.HQ.comm(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "HQ"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "HQ"}, ctx)) ++ ")"},
            _ => if_b(EmitOut, String.eq(op, "dot"),
              _ => EOutStr{"B.HQ.dot3(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "HQ"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "HQ"}, ctx)) ++ ")"},
              _ => if_b(EmitOut, String.eq(op, "scale"),
                _ => EOutStr{"B.HQ.scale(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "Q"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "HQ"}, ctx)) ++ ")"},
                _ => if_b(EmitOut, String.eq(op, "^"),
                  _ =>
                    +ah = infer_head_str(env, locals, lhs)
                    +lh = if_b(String, String.eq(ah, "PosQ"), _ => "PosQ", _ => if_b(String, String.eq(ah, "HQ"), _ => "HQ", _ => "Q"))
                    EOutStr{emit_pow_expr(ah, unwrap_estr(emit_core(f, EMExpr{lhs, lh}, ctx)), unwrap_estr(emit_core(f, EMExpr{rhs, "Nat"}, ctx)), rhs)},
                  _ =>
                    +kh = pick_arith_hint(env, locals, lhs, rhs, hint)
                    if_b(EmitOut, String.eq(op, "+"),
                      _ =>
                        if_b(EmitOut, String.eq(kh, "HQ"),
                          _ => EOutStr{"B.HQ.add(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "HQ"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "HQ"}, ctx)) ++ ")"},
                          _ => if_b(EmitOut, String.eq(kh, "PosQ"),
                            _ => EOutStr{"B.PosQ.add(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "PosQ"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "PosQ"}, ctx)) ++ ")"},
                            _ => if_b(EmitOut, String.eq(kh, "Nat"),
                              _ => EOutStr{"Nat.add(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "Nat"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "Nat"}, ctx)) ++ ")"},
                              _ => EOutStr{"B.Q.add(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "Q"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "Q"}, ctx)) ++ ")"}))),
                      _ => if_b(EmitOut, String.eq(op, "-"),
                        _ =>
                          if_b(EmitOut, String.eq(kh, "HQ"),
                            _ => EOutStr{"B.HQ.sub(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "HQ"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "HQ"}, ctx)) ++ ")"},
                            _ => if_b(EmitOut, String.eq(kh, "Nat"),
                              _ => EOutStr{"Nat.sub(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "Nat"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "Nat"}, ctx)) ++ ")"},
                              _ =>
                                +lh = infer_head_str(env, locals, lhs)
                                +rh = infer_head_str(env, locals, rhs)
                                +ls = if_b(String, String.eq(lh, "PosQ"),
                                        _ => "B.Q.of_posq(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "PosQ"}, ctx)) ++ ")",
                                        _ => unwrap_estr(emit_core(f, EMExpr{lhs, "Q"}, ctx)))
                                +rs = if_b(String, String.eq(rh, "PosQ"),
                                        _ => "B.Q.of_posq(" ++ unwrap_estr(emit_core(f, EMExpr{rhs, "PosQ"}, ctx)) ++ ")",
                                        _ => unwrap_estr(emit_core(f, EMExpr{rhs, "Q"}, ctx)))
                                EOutStr{"B.Q.sub(" ++ ls ++ ", " ++ rs ++ ")"})),
                        _ => if_b(EmitOut, String.eq(op, "*"),
                          _ =>
                            +lh = infer_head_str(env, locals, lhs)
                            +rh = infer_head_str(env, locals, rhs)
                            if_b(EmitOut, Bool.and(String.eq(lh, "Q"), String.eq(rh, "HQ")),
                              _ => EOutStr{"B.HQ.scale(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "Q"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "HQ"}, ctx)) ++ ")"},
                              _ => if_b(EmitOut, String.eq(kh, "HQ"),
                                _ => EOutStr{"B.HQ.mul(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "HQ"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "HQ"}, ctx)) ++ ")"},
                                _ => if_b(EmitOut, String.eq(kh, "PosQ"),
                                  _ => EOutStr{"B.PosQ.mul(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "PosQ"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "PosQ"}, ctx)) ++ ")"},
                                  _ => if_b(EmitOut, String.eq(kh, "Nat"),
                                    _ => EOutStr{"Nat.mul(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "Nat"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "Nat"}, ctx)) ++ ")"},
                                    _ => EOutStr{"B.Q.mul(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "Q"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "Q"}, ctx)) ++ ")"})))),
                          _ => if_b(EmitOut, String.eq(op, "/"),
                            _ =>
                              +lh = infer_head_str(env, locals, lhs)
                              +rh = infer_head_str(env, locals, rhs)
                              if_b(EmitOut, Bool.and(String.eq(lh, "PosQ"), String.eq(rh, "PosQ")),
                                _ => EOutStr{"B.PosQ.div(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "PosQ"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "PosQ"}, ctx)) ++ ")"},
                                _ => if_b(EmitOut, String.eq(rh, "PosQ"),
                                  _ => EOutStr{"B.Q.div_posq(" ++ unwrap_estr(emit_core(f, EMExpr{lhs, "Q"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{rhs, "PosQ"}, ctx)) ++ ")"},
                                  _ => EOutStr{emit_div_rhs(unwrap_estr(emit_core(f, EMExpr{lhs, "Q"}, ctx)), unwrap_estr(emit_core(f, EMExpr{rhs, "PosQ"}, ctx)), rhs)})),
                            _ => EOutStr{unwrap_estr(emit_core(f, EMExpr{lhs, kh}, ctx)) ++ " " ++ op ++ " " ++ unwrap_estr(emit_core(f, EMExpr{rhs, kh}, ctx))}))))))))
        case Ast.EField{+obj, +fld}:
          EmitCtx{+env, +cur_mod, +locals, _} = ctx
          on_maybe(Ast.TypeExpr, EmitOut, Env.Env.infer_expr_type(env, locals, obj),
            +ot =>
              +obj_s = unwrap_estr(emit_core(f, EMExpr{obj, ""}, ctx))
              +targs = unwrap_estrs(emit_core(f, EMTypes{tapp_args_of(ot, Nil{})}, ctx))
              +all_args = List.append(&2, String, targs, Con{obj_s, Nil{}})
              on_maybe(String, EmitOut, Env.Env.type_head_name(env, ot),
                +sname =>
                  if_b(EmitOut, String.eq(sname, "HQ"),
                    _ => EOutStr{"B.HQ." ++ sanitize_ident(fld) ++ "(" ++ obj_s ++ ")"},
                    _ => if_b(EmitOut, String.eq(sname, "CQ"),
                      _ => EOutStr{"B.CQ." ++ sanitize_ident(fld) ++ "(" ++ obj_s ++ ")"},
                      _ => if_b(EmitOut, String.eq(sname, "Governed"),
                        _ => EOutStr{"B.Governed." ++ sanitize_ident(fld) ++ "(" ++ String.join(all_args, ", ") ++ ")"},
                        _ => EOutStr{qual_mod_item(cur_mod, struct_module_of(env, sname), sname) ++ "." ++ sanitize_ident(fld) ++ "(" ++ String.join(all_args, ", ") ++ ")"}) )),
                _ => EOutStr{obj_s ++ "." ++ sanitize_ident(fld)}),
            _ =>
              +obj_s = unwrap_estr(emit_core(f, EMExpr{obj, ""}, ctx))
              EOutStr{obj_s ++ "." ++ sanitize_ident(fld)})
        case Ast.EApp{+fn, +args}:
          match fn:
            case Ast.EField{+obj, +fld}:
              EmitCtx{+env, +cur_mod, +locals, _} = ctx
              on_maybe(Ast.TypeExpr, EmitOut, Env.Env.infer_expr_type(env, locals, obj),
                +ot =>
                  +obj_s = unwrap_estr(emit_core(f, EMExpr{obj, ""}, ctx))
                  +targs = unwrap_estrs(emit_core(f, EMTypes{tapp_args_of(ot, Nil{})}, ctx))
                  +args_s = unwrap_estrs(emit_core(f, EMExprs{args, ""}, ctx))
                  +all_args = List.append(&2, String, targs, Con{obj_s, args_s})
                  on_maybe(String, EmitOut, Env.Env.type_head_name(env, ot),
                    +sname =>
                      if_b(EmitOut, String.eq(sname, "Governed"),
                        _ => EOutStr{"B.Governed." ++ sanitize_ident(fld) ++ "(" ++ String.join(all_args, ", ") ++ ")"},
                        _ => EOutStr{qual_mod_item(cur_mod, struct_module_of(env, sname), sname) ++ "." ++ sanitize_ident(fld) ++ "(" ++ String.join(all_args, ", ") ++ ")"}),
                    _ => EOutStr{obj_s ++ "." ++ sanitize_ident(fld) ++ "(" ++ String.join(args_s, ", ") ++ ")"}),
                _ =>
                  +fn_s = unwrap_estr(emit_core(f, EMExpr{Ast.EField{obj, fld}, ""}, ctx))
                  +args_s = unwrap_estrs(emit_core(f, EMExprs{args, ""}, ctx))
                  EOutStr{fn_s ++ "(" ++ String.join(args_s, ", ") ++ ")"})
            case Ast.EVar{+fname}:
              EmitCtx{+env, +cur_mod, +locals, +fr} = ctx
              +arg_hint = if_b(String, Bool.or(String.eq(fname, "qOfPos"), Bool.or(String.eq(fname, "Q.of_posq"), Bool.or(String.eq(fname, "qInvPos"), String.eq(fname, "Q.inv_posq")))),
                            _ => "PosQ",
                            _ => if_b(String, Bool.or(String.eq(fname, "Nat.add"), Bool.or(String.eq(fname, "Nat.mul"), Bool.or(String.eq(fname, "Nat.sub"),
                                              Bool.or(String.eq(fname, "nat_mul"), Bool.or(String.eq(fname, "nat_sub"), Bool.or(String.eq(fname, "nat_pred"),
                                              Bool.or(String.eq(fname, "q_of_nat"), Bool.or(String.eq(fname, "unit_frac"), Bool.or(String.eq(fname, "FAtom"),
                                              Bool.or(String.eq(fname, "Succ"), String.eq(fname, ".succ"))))))))))),
                              _ => "Nat", _ => ""))
              +args_s = unwrap_estrs(emit_core(f, EMExprs{args, arg_hint}, ctx))
              on_maybe(String, EmitOut, str_lookup(fr, fname),
                +rep => EOutStr{apply_field_rewrite(rep, args_s)},
                _ => on_maybe(String, EmitOut, map_builtin_fn_name(fname),
                  +bf => EOutStr{bf ++ "(" ++ String.join(args_s, ", ") ++ ")"},
                  _ => on_maybe(String, EmitOut, find_ctor_mod(Env.Env.datas(env), fname),
                    +cm => EOutStr{qual_mod_item(cur_mod, cm, fname) ++ "{" ++ String.join(args_s, ", ") ++ "}"},
                    _ =>
                      +nt = def_template_count(env, fname)
                      +args_t = prepend_tilde_args(nt, args_s)
                      if_b(EmitOut, Bool.or(String.eq(fname, "Succ"), String.eq(fname, ".succ")),
                        _ => EOutStr{emit_succ_app(args_s)},
                        _ =>
                          +head_s = if_b(String, Maybe.is_some(&2, Ast.TypeExpr, env_locals_lookup(locals, fname)),
                                      _ => sanitize_ident(fname),
                                      _ => qual_mod_item(cur_mod, def_module_of(env, fname), fname))
                          EOutStr{head_s ++ "(" ++ String.join(args_t, ", ") ++ ")"}))))
            case other_fn:
              +fn_s = unwrap_estr(emit_core(f, EMExpr{other_fn, ""}, ctx))
              +args_s = unwrap_estrs(emit_core(f, EMExprs{args, ""}, ctx))
              EOutStr{"(" ++ fn_s ++ ")(" ++ String.join(args_s, ", ") ++ ")"}
        case Ast.ETuple{es}:
          EOutStr{emit_tuple_strs(unwrap_estrs(emit_core(f, EMExprs{es, ""}, ctx)))}
        case Ast.EList{es}:
          EOutStr{emit_list_con(unwrap_estrs(emit_core(f, EMExprs{es, ""}, ctx)))}
        case Ast.ELam{+v, +mty, body}:
          EmitCtx{+env, _, _, _} = ctx
          +pfx = if_b(String, emit_lam_is_dk(env, mty), _ => "+", _ => "")
          +ctx2 = emit_lam_ctx(ctx, v, mty)
          EOutStr{"(" ++ pfx ++ sanitize_ident(v) ++ " => " ++ unwrap_estr(emit_core(f, EMExpr{body, ""}, ctx2)) ++ ")"}
        case Ast.ELet{+v, val, body}:
          +val_s = unwrap_estr(emit_core(f, EMExpr{val, ""}, ctx))
          +body_s = unwrap_estr(emit_core(f, EMExpr{body, hint}, ctx))
          EOutStr{"+" ++ sanitize_ident(v) ++ " = " ++ val_s ++ "\n" ++ body_s}
        case Ast.EMatch{scrut, arms}:
          +sc_s = unwrap_estr(emit_core(f, EMExpr{scrut, ""}, ctx))
          +arms_s = unwrap_estr(emit_core(f, EMArms{arms, hint}, ctx))
          EOutStr{"match " ++ sc_s ++ ":\n" ++ arms_s}

    # --- Types / Propositions ---
    case 1n+f EMType{ty}:
      match ty:
        case Ast.TName{+n}:
          EmitCtx{+env, +cur_mod, +locals, +fr} = ctx
          on_maybe(String, EmitOut, str_lookup(fr, n),
            +rep => EOutStr{rep},
            _ => if_b(EmitOut, is_local_type_var(locals, n),
              _ => EOutStr{sanitize_ident(n)},
              _ => on_maybe(String, EmitOut, map_builtin_type_name(n),
                +bt => EOutStr{bt},
                _ => on_maybe(Pair2<String, String>, EmitOut, split_first_dot(n),
                  +pr =>
                    +obj_n = Pair2.fst(String, String, pr)
                    +fld_n = Pair2.snd(String, String, pr)
                    on_maybe(Ast.TypeExpr, EmitOut, env_locals_lookup(locals, obj_n),
                      +ot =>
                        +targs = unwrap_estrs(emit_core(f, EMTypes{tapp_args_of(ot, Nil{})}, ctx))
                        +all_args = List.append(&2, String, targs, Con{sanitize_ident(obj_n), Nil{}})
                        on_maybe(String, EmitOut, Env.Env.type_head_name(env, ot),
                          +sname => EOutStr{qual_mod_item(cur_mod, struct_module_of(env, sname), sname) ++ "." ++ sanitize_ident(fld_n) ++ "(" ++ String.join(all_args, ", ") ++ ")"},
                          _ => EOutStr{sanitize_ident(n)}),
                      _ => EOutStr{sanitize_ident(n)}),
                  _ => on_maybe(String, EmitOut, alias_info_nullary(env, n),
                    +am => EOutStr{qual_mod_item(cur_mod, am, n) ++ "()"},
                    _ =>
                      +rn = Env.Env.resolve_alias_name(env, n)
                      on_maybe(String, EmitOut, map_builtin_type_name(rn),
                        +bt2 => EOutStr{bt2},
                        _ => on_maybe(Env.StructInfo, EmitOut, Env.Env.find_struct(env, rn),
                          +si => EOutStr{qual_mod_item(cur_mod, struct_mod(si), Env.StructInfo.name(si))},
                          _ => on_maybe(Env.DataInfo, EmitOut, Env.Env.find_data(env, rn),
                            +di => EOutStr{qual_mod_item(cur_mod, data_mod(di), data_name(di))},
                            _ => EOutStr{sanitize_ident(n)}))))))))
        case Ast.TApp{h0, a0}:
          EmitCtx{+env, +cur_mod, +locals, +fr} = ctx
          +sp = Env.tapp_spine(Ast.TApp{h0, a0}, Nil{})
          +hd = Env.Pair2.fst(Ast.TypeExpr, List<&2, Ast.TypeExpr>, sp)
          +targs = Env.Pair2.snd(Ast.TypeExpr, List<&2, Ast.TypeExpr>, sp)
          +hd_s = unwrap_estr(emit_core(f, EMType{hd}, ctx))
          +targs_s = unwrap_estrs(emit_core(f, EMTypes{targs}, ctx))
          EOutStr{emit_tapp_head(env, cur_mod, locals, fr, hd, hd_s, targs, targs_s, ts => unwrap_estrs(emit_core(f, EMTypes{ts}, ctx)))}
        case Ast.TArrow{+b, +dom, +cod}:
          EmitCtx{+env, _, _, _} = ctx
          +dom_s = unwrap_estr(emit_core(f, EMType{dom}, ctx))
          if_b(EmitOut, String.is_empty(b),
            _ =>
              +cod_s = unwrap_estr(emit_core(f, EMType{cod}, ctx))
              EOutStr{wrap_if_arrow(dom, dom_s) ++ " -> " ++ cod_s},
            _ =>
              +ctx2 = EmitCtx.add_local(ctx, b, dom)
              +cod_s = unwrap_estr(emit_core(f, EMType{cod}, ctx2))
              +pfx = if_b(String, Env.Env.is_data_kinded(env, dom), _ => "@+", _ => "@")
              EOutStr{pfx ++ sanitize_ident(b) ++ ": " ++ dom_s ++ " -> " ++ cod_s})
        case Ast.TForall{+v, +dom, cod}:
          EmitCtx{+env, _, _, _} = ctx
          +dom_s = unwrap_estr(emit_core(f, EMType{dom}, ctx))
          +ctx2 = EmitCtx.add_local(ctx, v, dom)
          +cod_s = unwrap_estr(emit_core(f, EMType{cod}, ctx2))
          +pfx = if_b(String, Env.Env.is_data_kinded(env, dom), _ => "@+", _ => "@")
          EOutStr{pfx ++ sanitize_ident(v) ++ ": " ++ dom_s ++ " -> " ++ cod_s}
        case Ast.TExists{+v, +dom, +body}:
          EmitCtx{+env, _, _, _} = ctx
          +qa = if_b(String, Env.Env.is_type_kinded(env, dom), _ => "&1", _ => "&2")
          +ctx2 = EmitCtx.add_local(ctx, v, dom)
          +qb = if_b(String, Env.Env.is_type_kinded(env, body), _ => "&1", _ => "&2")
          +dom_s = unwrap_estr(emit_core(f, EMType{dom}, ctx))
          +body_s = unwrap_estr(emit_core(f, EMType{body}, ctx2))
          EOutStr{"B.PEx<" ++ qa ++ ", " ++ qb ++ ", " ++ dom_s ++ ", " ++ sanitize_ident(v) ++ " => " ++ body_s ++ ">"}
        case Ast.TAnd{+a, +b}:
          EmitCtx{+env, _, _, _} = ctx
          +qa = if_b(String, Env.Env.is_type_kinded(env, a), _ => "&1", _ => "&2")
          +qb = if_b(String, Env.Env.is_type_kinded(env, b), _ => "&1", _ => "&2")
          EOutStr{"B.PAnd<" ++ qa ++ ", " ++ qb ++ ", " ++ unwrap_estr(emit_core(f, EMType{a}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMType{b}, ctx)) ++ ">"}
        case Ast.TOr{+a, +b}:
          EmitCtx{+env, _, _, _} = ctx
          +qa = if_b(String, Env.Env.is_type_kinded(env, a), _ => "&1", _ => "&2")
          +qb = if_b(String, Env.Env.is_type_kinded(env, b), _ => "&1", _ => "&2")
          EOutStr{"B.POr<" ++ qa ++ ", " ++ qb ++ ", " ++ unwrap_estr(emit_core(f, EMType{a}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMType{b}, ctx)) ++ ">"}
        case Ast.TNot{p}:
          EOutStr{"B.Not(" ++ unwrap_estr(emit_core(f, EMType{p}, ctx)) ++ ")"}
        case Ast.TTop{}: EOutStr{"Unit"}
        case Ast.TBot{}: EOutStr{"Empty"}
        case Ast.TEq{+l, +r}:
          EmitCtx{+env, _, +locals, _} = ctx
          +eh = infer_eq_head_str(env, locals, l, r)
          if_b(EmitOut, String.eq(eh, "HQ"),
            _ => EOutStr{"B.HQ.eq(" ++ unwrap_estr(emit_core(f, EMExpr{l, "HQ"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "HQ"}, ctx)) ++ ")"},
            _ => if_b(EmitOut, String.eq(eh, "PosQ"),
              _ => EOutStr{"B.PosQ.eq(" ++ unwrap_estr(emit_core(f, EMExpr{l, "PosQ"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "PosQ"}, ctx)) ++ ")"},
              _ => if_b(EmitOut, String.eq(eh, "Z"),
                _ => EOutStr{"B.Z.eq(" ++ unwrap_estr(emit_core(f, EMExpr{l, "Z"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "Z"}, ctx)) ++ ")"},
                _ => if_b(EmitOut, String.eq(eh, "Q"),
                  _ => EOutStr{"B.Q.eq(" ++ unwrap_estr(emit_core(f, EMExpr{l, "Q"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "Q"}, ctx)) ++ ")"},
                  _ =>
                    +ty_s = on_maybe(Ast.TypeExpr, String, Env.Env.infer_eq_type(env, locals, l, r),
                              +t => unwrap_estr(emit_core(f, EMType{t}, ctx)),
                              _ => "B.Q")
                    EOutStr{"{" ++ unwrap_estr(emit_core(f, EMExpr{l, eh}, ctx)) ++ " == " ++ unwrap_estr(emit_core(f, EMExpr{r, eh}, ctx)) ++ " : " ++ ty_s ++ "}"}))))
        case Ast.TPEq{+l, +r}:
          EmitCtx{+env, _, +locals, _} = ctx
          +eh = infer_eq_head_str(env, locals, l, r)
          +ty_s = on_maybe(Ast.TypeExpr, String, Env.Env.infer_eq_type(env, locals, l, r),
                    +t => unwrap_estr(emit_core(f, EMType{t}, ctx)),
                    _ => "B.Q")
          EOutStr{"{" ++ unwrap_estr(emit_core(f, EMExpr{l, eh}, ctx)) ++ " == " ++ unwrap_estr(emit_core(f, EMExpr{r, eh}, ctx)) ++ " : " ++ ty_s ++ "}"}
        case Ast.TLe{+l, +r}:
          EmitCtx{+env, _, +locals, _} = ctx
          +eh = infer_eq_head_str(env, locals, l, r)
          if_b(EmitOut, String.eq(eh, "Nat"),
            _ => EOutStr{"KN.NatLe(" ++ unwrap_estr(emit_core(f, EMExpr{l, "Nat"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "Nat"}, ctx)) ++ ")"},
            _ => if_b(EmitOut, String.eq(eh, "PosQ"),
              _ => EOutStr{"B.PosQ.le(" ++ unwrap_estr(emit_core(f, EMExpr{l, "PosQ"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "PosQ"}, ctx)) ++ ")"},
              _ => if_b(EmitOut, String.eq(eh, "BNat"),
                _ => EOutStr{"B.BNat.le(" ++ unwrap_estr(emit_core(f, EMExpr{l, "BNat"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "BNat"}, ctx)) ++ ")"},
                _ => if_b(EmitOut, String.eq(eh, "Z"),
                  _ => EOutStr{"B.Z.le(" ++ unwrap_estr(emit_core(f, EMExpr{l, "Z"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "Z"}, ctx)) ++ ")"},
                  _ => EOutStr{"B.Q.le(" ++ unwrap_estr(emit_core(f, EMExpr{l, "Q"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "Q"}, ctx)) ++ ")"}))))
        case Ast.TLt{+l, +r}:
          EmitCtx{+env, _, +locals, _} = ctx
          +eh = infer_eq_head_str(env, locals, l, r)
          if_b(EmitOut, String.eq(eh, "Nat"),
            _ => EOutStr{"KN.NatLt(" ++ unwrap_estr(emit_core(f, EMExpr{l, "Nat"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "Nat"}, ctx)) ++ ")"},
            _ => if_b(EmitOut, String.eq(eh, "BNat"),
              _ => EOutStr{"B.BNat.lt(" ++ unwrap_estr(emit_core(f, EMExpr{l, "BNat"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "BNat"}, ctx)) ++ ")"},
              _ => if_b(EmitOut, String.eq(eh, "Z"),
                _ => EOutStr{"B.Z.lt(" ++ unwrap_estr(emit_core(f, EMExpr{l, "Z"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "Z"}, ctx)) ++ ")"},
                _ => EOutStr{"B.Q.lt(" ++ unwrap_estr(emit_core(f, EMExpr{l, "Q"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{r, "Q"}, ctx)) ++ ")"})))
        case Ast.TPred{+n, +args}:
          match args:
            case Con{+a, Nil{}}:
              EmitCtx{+env, +cur_mod, _, +fr} = ctx
              if_b(EmitOut, Bool.or(String.eq(n, "IsUnitSpin"), String.eq(n, "HQ.is_unit")),
                _ => EOutStr{"B.HQ.is_unit(" ++ unwrap_estr(emit_core(f, EMExpr{a, "HQ"}, ctx)) ++ ")"},
                _ => if_b(EmitOut, Bool.or(String.eq(n, "IsPureSpin"), String.eq(n, "HQ.is_pure")),
                  _ => EOutStr{"B.HQ.is_pure(" ++ unwrap_estr(emit_core(f, EMExpr{a, "HQ"}, ctx)) ++ ")"},
                  _ => if_b(EmitOut, Bool.or(String.eq(n, "qNonneg"), String.eq(n, "Q.nonneg")),
                    _ => EOutStr{"B.Q.nonneg(" ++ unwrap_estr(emit_core(f, EMExpr{a, "Q"}, ctx)) ++ ")"},
                    _ => if_b(EmitOut, Bool.or(String.eq(n, "qPos"), String.eq(n, "Q.pos")),
                      _ => EOutStr{"B.Q.pos(" ++ unwrap_estr(emit_core(f, EMExpr{a, "Q"}, ctx)) ++ ")"},
                      _ => if_b(EmitOut, String.eq(n, "IsPrime"),
                        _ => EOutStr{"KN.IsPrime(" ++ unwrap_estr(emit_core(f, EMExpr{a, "Nat"}, ctx)) ++ ")"},
                        _ =>
                          +as = unwrap_estrs(emit_core(f, EMExprs{Con{a, Nil{}}, ""}, ctx))
                          on_maybe(String, EmitOut, str_lookup(fr, n),
                            +rep => EOutStr{apply_field_rewrite(rep, as)},
                            _ =>
                              if_b(EmitOut, Bool.or(Maybe.is_some(&2, Env.StructInfo, Env.Env.find_struct(env, n)),
                                                    Maybe.is_some(&2, Env.DataInfo, Env.Env.find_data(env, n))),
                                _ => EOutStr{qual_mod_item(cur_mod, type_module_of(env, n), n) ++ "<" ++ String.join(as, ", ") ++ ">"},
                                _ =>
                                  +nt = def_template_count(env, n)
                                  EOutStr{qual_mod_item(cur_mod, def_module_of(env, n), n) ++ "(" ++ String.join(prepend_tilde_args(nt, as), ", ") ++ ")"})))))))
            case Con{+a, Con{+b, Nil{}}}:
              EmitCtx{+env, +cur_mod, _, +fr} = ctx
              if_b(EmitOut, Bool.or(String.eq(n, "NatLe"), String.eq(n, "Nat.le")),
                _ => EOutStr{"KN.NatLe(" ++ unwrap_estr(emit_core(f, EMExpr{a, "Nat"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{b, "Nat"}, ctx)) ++ ")"},
                _ => if_b(EmitOut, Bool.or(String.eq(n, "NatLt"), String.eq(n, "Nat.lt")),
                  _ => EOutStr{"KN.NatLt(" ++ unwrap_estr(emit_core(f, EMExpr{a, "Nat"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{b, "Nat"}, ctx)) ++ ")"},
                  _ => if_b(EmitOut, String.eq(n, "Divides"),
                    _ => EOutStr{"KN.Divides(" ++ unwrap_estr(emit_core(f, EMExpr{a, "Nat"}, ctx)) ++ ", " ++ unwrap_estr(emit_core(f, EMExpr{b, "Nat"}, ctx)) ++ ")"},
                    _ =>
                      +as = unwrap_estrs(emit_core(f, EMExprs{Con{a, Con{b, Nil{}}}, ""}, ctx))
                      on_maybe(String, EmitOut, str_lookup(fr, n),
                        +rep => EOutStr{apply_field_rewrite(rep, as)},
                        _ =>
                          if_b(EmitOut, Bool.or(Maybe.is_some(&2, Env.StructInfo, Env.Env.find_struct(env, n)),
                                                Maybe.is_some(&2, Env.DataInfo, Env.Env.find_data(env, n))),
                            _ => EOutStr{qual_mod_item(cur_mod, type_module_of(env, n), n) ++ "<" ++ String.join(as, ", ") ++ ">"},
                            _ =>
                              +nt = def_template_count(env, n)
                              EOutStr{qual_mod_item(cur_mod, def_module_of(env, n), n) ++ "(" ++ String.join(prepend_tilde_args(nt, as), ", ") ++ ")"})))))
            case _:
              EmitCtx{+env, +cur_mod, _, +fr} = ctx
              +as = unwrap_estrs(emit_core(f, EMExprs{args, ""}, ctx))
              on_maybe(String, EmitOut, str_lookup(fr, n),
                +rep => EOutStr{apply_field_rewrite(rep, as)},
                _ =>
                  if_b(EmitOut, Bool.or(Maybe.is_some(&2, Env.StructInfo, Env.Env.find_struct(env, n)),
                                        Maybe.is_some(&2, Env.DataInfo, Env.Env.find_data(env, n))),
                    _ => EOutStr{qual_mod_item(cur_mod, type_module_of(env, n), n) ++ "<" ++ String.join(as, ", ") ++ ">"},
                    _ =>
                      +nt = def_template_count(env, n)
                      EOutStr{qual_mod_item(cur_mod, def_module_of(env, n), n) ++ "(" ++ String.join(prepend_tilde_args(nt, as), ", ") ++ ")"}))

def emit_expr(+ctx: EmitCtx, e: Ast.Expr, hint: String) -> String:
  unwrap_estr(emit_core(256n, EMExpr{e, hint}, ctx))

def emit_type(+ctx: EmitCtx, ty: Ast.TypeExpr) -> String:
  unwrap_estr(emit_core(256n, EMType{ty}, ctx))

# ----------------------------------------------------------------------------
# 3. Reflective Rational & 4D Quaternion Lowering (`Q`/`HQ` -> `Solver.SExpr`)
# ----------------------------------------------------------------------------

type AtomEntry is Data:
  AtomEntry{id: U32, key: String, bend_expr: String, is_posq: Bool, posq_bend: String}

type AutoEq is Data:
  AutoEq{lhs: Solver.SExpr, rhs: Solver.SExpr, pf_bend: String}

type AutoLt is Data:
  AutoLt{lhs: Solver.SExpr, rhs: Solver.SExpr, pf_bend: String}

type LowerState is Data:
  LowerState{
    atoms: List<&2, AtomEntry>,
    next_id: U32,
    auto_eqs: List<&2, AutoEq>,
    auto_lts: List<&2, AutoLt>
  }

def LowerState.empty() -> LowerState:
  LowerState{Nil{}, 0, Nil{}, Nil{}}

def find_atom(atoms: List<&2, AtomEntry>, +key: String) -> Maybe<&2, U32>:
  match atoms:
    case Nil{}: None{}
    case Con{AtomEntry{id, k, _, _, _}, rest}:
      if_b(Maybe<&2, U32>, String.eq(k, key), _ => Some{id}, _ => find_atom(rest, key))

def intern_atom(+st: LowerState, +key: String, +bend_e: String, +is_pq: Bool, +pq_bend: String) -> Pair2<U32, LowerState>:
  LowerState{+atoms, +nid, +aeqs, +alts} = st
  on_maybe(U32, Pair2<U32, LowerState>, find_atom(atoms, key),
    +id => Pair2{id, st},
    _ =>
      +entry = {AtomEntry{nid, key, bend_e, is_pq, pq_bend} : AtomEntry}
      +alts2 = if_b(List<&2, AutoLt>, is_pq,
                 _ => Con{AutoLt{Solver.SC{Solver.Rat.zero()}, Solver.SV{nid}, "B.PosQ.q_pos(" ++ pq_bend ++ ")"}, alts},
                 _ => alts)
      Pair2{nid, LowerState{List.append(&2, AtomEntry, atoms, Con{entry, Nil{}}), (nid + 1 : U32), aeqs, alts2}})

def add_auto_eq(+st: LowerState, lhs: Solver.SExpr, rhs: Solver.SExpr, pf: String) -> LowerState:
  LowerState{atoms, nid, aeqs, alts} = st
  LowerState{atoms, nid, Con{AutoEq{lhs, rhs, pf}, aeqs}, alts}

def add_auto_lt(+st: LowerState, lhs: Solver.SExpr, rhs: Solver.SExpr, pf: String) -> LowerState:
  LowerState{atoms, nid, aeqs, alts} = st
  LowerState{atoms, nid, aeqs, Con{AutoLt{lhs, rhs, pf}, alts}}

type H4 is Data:
  H4{w: Solver.SExpr, x: Solver.SExpr, y: Solver.SExpr, z: Solver.SExpr}

def H4.const(rw: Solver.Rat, rx: Solver.Rat, ry: Solver.Rat, rz: Solver.Rat) -> H4:
  H4{Solver.SC{rw}, Solver.SC{rx}, Solver.SC{ry}, Solver.SC{rz}}

def H4.zero() -> H4: H4.const(Solver.Rat.zero(), Solver.Rat.zero(), Solver.Rat.zero(), Solver.Rat.zero())
def H4.one() -> H4: H4.const(Solver.Rat.one(), Solver.Rat.zero(), Solver.Rat.zero(), Solver.Rat.zero())
def H4.i() -> H4: H4.const(Solver.Rat.zero(), Solver.Rat.one(), Solver.Rat.zero(), Solver.Rat.zero())
def H4.j() -> H4: H4.const(Solver.Rat.zero(), Solver.Rat.zero(), Solver.Rat.one(), Solver.Rat.zero())
def H4.k() -> H4: H4.const(Solver.Rat.zero(), Solver.Rat.zero(), Solver.Rat.zero(), Solver.Rat.one())

def H4.add(a: H4, b: H4) -> H4:
  H4{aw, ax, ay, az} = a
  H4{bw, bx, by, bz} = b
  H4{Solver.SAdd{aw, bw}, Solver.SAdd{ax, bx}, Solver.SAdd{ay, by}, Solver.SAdd{az, bz}}

def H4.sub(a: H4, b: H4) -> H4:
  H4{aw, ax, ay, az} = a
  H4{bw, bx, by, bz} = b
  H4{Solver.SSub{aw, bw}, Solver.SSub{ax, bx}, Solver.SSub{ay, by}, Solver.SSub{az, bz}}

def H4.neg(a: H4) -> H4:
  H4{w, x, y, z} = a
  H4{Solver.SNeg{w}, Solver.SNeg{x}, Solver.SNeg{y}, Solver.SNeg{z}}

def H4.conj(a: H4) -> H4:
  H4{w, x, y, z} = a
  H4{w, Solver.SNeg{x}, Solver.SNeg{y}, Solver.SNeg{z}}

def H4.scale(+s: Solver.SExpr, a: H4) -> H4:
  H4{w, x, y, z} = a
  H4{Solver.SMul{s, w}, Solver.SMul{s, x}, Solver.SMul{s, y}, Solver.SMul{s, z}}

def H4.mul(+a: H4, +b: H4) -> H4:
  H4{aw, ax, ay, az} = a
  H4{bw, bx, by, bz} = b
  H4{
    Solver.SSub{Solver.SSub{Solver.SSub{Solver.SMul{aw, bw}, Solver.SMul{ax, bx}}, Solver.SMul{ay, by}}, Solver.SMul{az, bz}},
    Solver.SSub{Solver.SAdd{Solver.SAdd{Solver.SMul{aw, bx}, Solver.SMul{ax, bw}}, Solver.SMul{ay, bz}}, Solver.SMul{az, by}},
    Solver.SAdd{Solver.SSub{Solver.SAdd{Solver.SMul{aw, by}, Solver.SMul{ay, bw}}, Solver.SMul{ax, bz}}, Solver.SMul{az, bx}},
    Solver.SSub{Solver.SAdd{Solver.SAdd{Solver.SMul{aw, bz}, Solver.SMul{az, bw}}, Solver.SMul{ax, by}}, Solver.SMul{ay, bx}}
  }

def H4.comm(+a: H4, +b: H4) -> H4:
  H4.sub(H4.mul(a, b), H4.mul(b, a))

def H4.dot3(a: H4, b: H4) -> Solver.SExpr:
  H4{_, ax, ay, az} = a
  H4{_, bx, by, bz} = b
  Solver.SAdd{Solver.SMul{ax, bx}, Solver.SAdd{Solver.SMul{ay, by}, Solver.SMul{az, bz}}}

def H4.norm_sq(+a: H4) -> Solver.SExpr:
  H4{w, x, y, z} = a
  Solver.SAdd{Solver.SAdd{Solver.SMul{w, w}, Solver.SMul{x, x}}, Solver.SAdd{Solver.SMul{y, y}, Solver.SMul{z, z}}}

def H4.wilson(a: H4) -> Solver.SExpr:
  H4{w, _, _, _} = a
  Solver.SSub{Solver.SC{Solver.Rat.one()}, w}

def H4.pow(+base: H4, exp: Nat) -> H4:
  match exp:
    case 0n: H4.one()
    case 1n: base
    case 1n+p: H4.mul(H4.pow(base, p), base)

def SExpr.pow(+base: Solver.SExpr, exp: Nat) -> Solver.SExpr:
  match exp:
    case 0n: Solver.SC{Solver.Rat.one()}
    case 1n: base
    case 1n+p: Solver.SMul{SExpr.pow(base, p), base}

type SelfCheckMode is Data:
  SCExpr{e: Ast.Expr}
  SCExprs{es: List<&2, Ast.Expr>}

def expr_has_match_or_self.go(+fuel: Nat, +fname: String, mode: SelfCheckMode) -> Bool:
  match fuel mode:
    case 0n _: True{}
    case 1n+f SCExprs{es}:
      match es:
        case Nil{}: False{}
        case Con{h, t}:
          Bool.or(expr_has_match_or_self.go(f, fname, SCExpr{h}), expr_has_match_or_self.go(f, fname, SCExprs{t}))
    case 1n+f SCExpr{e}:
      match e:
        case Ast.EMatch{_, _}: True{}
        case Ast.EVar{n}: String.eq(n, fname)
        case Ast.ENum{_}: False{}
        case Ast.EFrac{_, _}: False{}
        case Ast.EBin{_, l, r}: Bool.or(expr_has_match_or_self.go(f, fname, SCExpr{l}), expr_has_match_or_self.go(f, fname, SCExpr{r}))
        case Ast.EUn{_, a}: expr_has_match_or_self.go(f, fname, SCExpr{a})
        case Ast.EField{o, _}: expr_has_match_or_self.go(f, fname, SCExpr{o})
        case Ast.ELam{_, _, b}: expr_has_match_or_self.go(f, fname, SCExpr{b})
        case Ast.ELet{_, v, b}: Bool.or(expr_has_match_or_self.go(f, fname, SCExpr{v}), expr_has_match_or_self.go(f, fname, SCExpr{b}))
        case Ast.EApp{fn, args}:
          Bool.or(expr_has_match_or_self.go(f, fname, SCExpr{fn}), expr_has_match_or_self.go(f, fname, SCExprs{args}))
        case Ast.ETuple{es}: expr_has_match_or_self.go(f, fname, SCExprs{es})
        case Ast.EList{es}: expr_has_match_or_self.go(f, fname, SCExprs{es})

def expr_has_match_or_self(fuel: Nat, +fname: String, e: Ast.Expr) -> Bool:
  expr_has_match_or_self.go(fuel, fname, SCExpr{e})

def bind_def_args(ps: List<&2, Ast.Param>, args: List<&2, Ast.Expr>) -> Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>:
  match ps args:
    case Nil{} Nil{}: Some{Nil{}}
    case Con{Ast.Param{n, _, _}, pt} Con{a, at}:
      on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, bind_def_args(pt, at),
        +rest => Some{Con{Pair2{n, a}, rest}},
        _ => None{})
    case _ _: None{}

def try_inline_def(+env: Env.Env, +fname: String, +args: List<&2, Ast.Expr>) -> Maybe<&2, Ast.Expr>:
  on_maybe(Env.DefInfo, Maybe<&2, Ast.Expr>, Env.Env.find_def(env, fname),
    +di =>
      +n = def_name(di)
      +m = def_mod(di)
      +ps = Env.DefInfo.params(di)
      +body = def_body(di)
      if_b(Maybe<&2, Ast.Expr>, Env.is_builtin_mod(m),
        _ => None{},
        _ => if_b(Maybe<&2, Ast.Expr>, expr_has_match_or_self(64n, n, body),
          _ => None{},
          _ => on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, Ast.Expr>, bind_def_args(ps, args),
            +sub => Some{subst_expr(sub, body)},
            _ => None{}))),
    _ => None{})

def lookup_const_rat(+n: String) -> Maybe<&2, Solver.Rat>:
  if_b(Maybe<&2, Solver.Rat>, Bool.or(String.eq(n, "qZero"), String.eq(n, "Q.zero")), _ => Some{Solver.Rat.zero()}, _ =>
  if_b(Maybe<&2, Solver.Rat>, Bool.or(String.eq(n, "qOne"), String.eq(n, "Q.one")), _ => Some{Solver.Rat.one()}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qNegOne"), _ => Some{Solver.Rat.neg(Solver.Rat.one())}, _ =>
  if_b(Maybe<&2, Solver.Rat>, Bool.or(String.eq(n, "qTwo"), String.eq(n, "Q.two")), _ => Some{Solver.Rat.of_u32(2)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, Bool.or(String.eq(n, "qThree"), String.eq(n, "Q.three")), _ => Some{Solver.Rat.of_u32(3)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, Bool.or(String.eq(n, "qFour"), String.eq(n, "Q.four")), _ => Some{Solver.Rat.of_u32(4)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, Bool.or(String.eq(n, "qFive"), String.eq(n, "Q.five")), _ => Some{Solver.Rat.of_u32(5)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, Bool.or(String.eq(n, "qHalf"), String.eq(n, "Q.half")), _ => Some{Solver.Rat.mk(1n, False{}, 2n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qThird"), _ => Some{Solver.Rat.mk(1n, False{}, 3n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qNegThird"), _ => Some{Solver.Rat.mk(1n, True{}, 3n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qQuarter"), _ => Some{Solver.Rat.mk(1n, False{}, 4n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qTwelfth"), _ => Some{Solver.Rat.mk(1n, False{}, 12n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qFifteenth"), _ => Some{Solver.Rat.mk(1n, False{}, 15n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qNegFifteenth"), _ => Some{Solver.Rat.mk(1n, True{}, 15n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qThirtieth"), _ => Some{Solver.Rat.mk(1n, False{}, 30n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qFortyFifth"), _ => Some{Solver.Rat.mk(1n, False{}, 45n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qFiftySixth"), _ => Some{Solver.Rat.mk(1n, False{}, 56n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qThreeSevenths"), _ => Some{Solver.Rat.mk(3n, False{}, 7n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qNegSeventh"), _ => Some{Solver.Rat.mk(1n, True{}, 7n)}, _ =>
  if_b(Maybe<&2, Solver.Rat>, String.eq(n, "qNegThirtyFifth"), _ => Some{Solver.Rat.mk(1n, True{}, 35n)}, _ =>
  None{}))))))))))))))))))))

def lookup_const_h4(+n: String) -> Maybe<&2, H4>:
  if_b(Maybe<&2, H4>, Bool.or(String.eq(n, "hZero"), String.eq(n, "HQ.zero")), _ => Some{H4.zero()}, _ =>
  if_b(Maybe<&2, H4>, Bool.or(String.eq(n, "hOne"), String.eq(n, "HQ.one")), _ => Some{H4.one()}, _ =>
  if_b(Maybe<&2, H4>, Bool.or(String.eq(n, "hI"), String.eq(n, "HQ.i")), _ => Some{H4.i()}, _ =>
  if_b(Maybe<&2, H4>, Bool.or(String.eq(n, "hJ"), String.eq(n, "HQ.j")), _ => Some{H4.j()}, _ =>
  if_b(Maybe<&2, H4>, Bool.or(String.eq(n, "hK"), String.eq(n, "HQ.k")), _ => Some{H4.k()}, _ =>
  if_b(Maybe<&2, H4>, String.eq(n, "hurwitzHalf"),
    _ =>
      +h = Solver.Rat.mk(1n, False{}, 2n)
      Some{H4.const(h, h, h, h)}, _ =>
  if_b(Maybe<&2, H4>, String.eq(n, "alpha1"),
    _ => Some{H4.const(Solver.Rat.zero(), Solver.Rat.one(), Solver.Rat.one(), Solver.Rat.one())}, _ =>
  if_b(Maybe<&2, H4>, String.eq(n, "beta1"),
    _ => Some{H4.const(Solver.Rat.one(), Solver.Rat.of_u32(2), Solver.Rat.zero(), Solver.Rat.zero())}, _ =>
  None{}))))))))

type LowerOut is Data:
  LOutQ{se: Solver.SExpr, st: LowerState}
  LOutH{h4: H4, st: LowerState}

type LowerMode is Data:
  LMQ{e: Ast.Expr}
  LMH{e: Ast.Expr}
  LMPosQ{e: Ast.Expr}

def H4.get_w(a: H4) -> Solver.SExpr:
  match a:
    case H4{w, _, _, _}: w

def H4.get_x(a: H4) -> Solver.SExpr:
  match a:
    case H4{_, x, _, _}: x

def H4.get_y(a: H4) -> Solver.SExpr:
  match a:
    case H4{_, _, y, _}: y

def H4.get_z(a: H4) -> Solver.SExpr:
  match a:
    case H4{_, _, _, z}: z

def LOut.se(o: LowerOut) -> Solver.SExpr:
  match o:
    case LOutQ{se, _}: se
    case LOutH{_, _}: Solver.SC{Solver.Rat.zero()}

def LOut.h4(o: LowerOut) -> H4:
  match o:
    case LOutH{h4, _}: h4
    case LOutQ{_, _}: H4.zero()

def LOut.st(o: LowerOut) -> LowerState:
  match o:
    case LOutQ{_, st}: st
    case LOutH{_, st}: st

def lower_hq_atom(+ctx: EmitCtx, +e: Ast.Expr, +st: LowerState) -> LowerOut:
  +es = emit_expr(ctx, e, "HQ")
  +kw = "B.HQ.w(" ++ es ++ ")"
  +kx = "B.HQ.x(" ++ es ++ ")"
  +ky = "B.HQ.y(" ++ es ++ ")"
  +kz = "B.HQ.z(" ++ es ++ ")"
  +p1 = intern_atom(st, kw, kw, False{}, "")
  +iw = Pair2.fst(U32, LowerState, p1)
  +st1 = Pair2.snd(U32, LowerState, p1)
  +p2 = intern_atom(st1, kx, kx, False{}, "")
  +ix = Pair2.fst(U32, LowerState, p2)
  +st2 = Pair2.snd(U32, LowerState, p2)
  +p3 = intern_atom(st2, ky, ky, False{}, "")
  +iy = Pair2.fst(U32, LowerState, p3)
  +st3 = Pair2.snd(U32, LowerState, p3)
  +p4 = intern_atom(st3, kz, kz, False{}, "")
  +iz = Pair2.fst(U32, LowerState, p4)
  +st4 = Pair2.snd(U32, LowerState, p4)
  LOutH{H4{Solver.SV{iw}, Solver.SV{ix}, Solver.SV{iy}, Solver.SV{iz}}, st4}

def lower_q_atom(+ctx: EmitCtx, +e: Ast.Expr, +st: LowerState) -> LowerOut:
  +es = emit_expr(ctx, e, "Q")
  +p1 = intern_atom(st, es, es, False{}, "")
  LOutQ{Solver.SV{Pair2.fst(U32, LowerState, p1)}, Pair2.snd(U32, LowerState, p1)}

def lower_posq_atom(+ctx: EmitCtx, +e: Ast.Expr, +st: LowerState) -> LowerOut:
  +ps = emit_expr(ctx, e, "PosQ")
  +qs = "B.Q.of_posq(" ++ ps ++ ")"
  +p1 = intern_atom(st, qs, qs, True{}, ps)
  LOutQ{Solver.SV{Pair2.fst(U32, LowerState, p1)}, Pair2.snd(U32, LowerState, p1)}

def lower_q_div_rhs(+sl: Solver.SExpr, +st1: LowerState, r: Ast.Expr, on_pos: Unit -> LowerOut) -> LowerOut:
  match r:
    case Ast.ENum{dv}:
      LOutQ{Solver.SMul{sl, Solver.SC{Solver.Rat.mk(1n, False{}, parse_nat_or_zero(dv))}}, st1}
    case _:
      on_pos(Unit{})

def lower_q_pow_rhs(+sl: Solver.SExpr, +st1: LowerState, r: Ast.Expr, on_other: Unit -> LowerOut) -> LowerOut:
  match r:
    case Ast.ENum{ev}:
      LOutQ{SExpr.pow(sl, parse_nat_or_zero(ev)), st1}
    case _:
      on_other(Unit{})

def lower_h_pow_rhs(+hl: H4, +st1: LowerState, r: Ast.Expr, on_other: Unit -> LowerOut) -> LowerOut:
  match r:
    case Ast.ENum{ev}:
      LOutH{H4.pow(hl, parse_nat_or_zero(ev)), st1}
    case _:
      on_other(Unit{})

def lower_core(+fuel: Nat, mode: LowerMode, +ctx: EmitCtx, +st: LowerState) -> LowerOut:
  match fuel mode:
    case 0n LMQ{e}: lower_q_atom(ctx, e, st)
    case 0n LMH{e}: lower_hq_atom(ctx, e, st)
    case 0n LMPosQ{e}: lower_posq_atom(ctx, e, st)

    # --- Lower `PosQ` expression into `Q` (`B.Q.of_posq(e)`) + algebraic bridge equations ---
    case 1n+f LMPosQ{e}:
      match e:
        case Ast.ENum{v}:
          LOutQ{Solver.SC{Solver.Rat.of_nat(parse_nat_or_zero(v))}, st}
        case Ast.EFrac{n, d}:
          LOutQ{Solver.SC{Solver.Rat.mk(parse_nat_or_zero(n), False{}, parse_nat_or_zero(d))}, st}
        case Ast.EVar{+n}:
          EmitCtx{+env, _, _, _} = ctx
          if_b(LowerOut, Bool.or(String.eq(n, "posOne"), String.eq(n, "PosQ.one")),
            _ => LOutQ{Solver.SC{Solver.Rat.one()}, st},
            _ => if_b(LowerOut, Bool.or(String.eq(n, "posHalf"), String.eq(n, "PosQ.half")),
              _ => LOutQ{Solver.SC{Solver.Rat.mk(1n, False{}, 2n)}, st},
              _ => on_maybe(Ast.Expr, LowerOut, try_inline_def(env, n, Nil{}),
                +body => lower_core(f, LMPosQ{body}, ctx, st),
                _ => lower_posq_atom(ctx, Ast.EVar{n}, st))))
        case Ast.EBin{+op, +a, +b}:
          +ps = emit_expr(ctx, Ast.EBin{op, a, b}, "PosQ")
          +qs = "B.Q.of_posq(" ++ ps ++ ")"
          +p1 = intern_atom(st, qs, qs, True{}, ps)
          +id = Pair2.fst(U32, LowerState, p1)
          +st1 = Pair2.snd(U32, LowerState, p1)
          +o2 = lower_core(f, LMPosQ{a}, ctx, st1)
          +sa = LOut.se(o2)
          +st2 = LOut.st(o2)
          +o3 = lower_core(f, LMPosQ{b}, ctx, st2)
          +sb = LOut.se(o3)
          +st3 = LOut.st(o3)
          +pa = emit_expr(ctx, a, "PosQ")
          +pb = emit_expr(ctx, b, "PosQ")
          if_b(LowerOut, String.eq(op, "*"),
            _ => LOutQ{Solver.SV{id}, add_auto_eq(st3, Solver.SV{id}, Solver.SMul{sa, sb}, "B.PosQ.q_mul(" ++ pa ++ ", " ++ pb ++ ")")},
            _ => if_b(LowerOut, String.eq(op, "+"),
              _ => LOutQ{Solver.SV{id}, add_auto_eq(st3, Solver.SV{id}, Solver.SAdd{sa, sb}, "B.PosQ.q_add(" ++ pa ++ ", " ++ pb ++ ")")},
              _ => if_b(LowerOut, String.eq(op, "/"),
                _ => LOutQ{Solver.SV{id}, add_auto_eq(st3, Solver.SMul{sb, Solver.SV{id}}, sa, "B.PosQ.q_div_cancel(" ++ pb ++ ", " ++ pa ++ ")")},
                _ => LOutQ{Solver.SV{id}, st3})))
        case Ast.EUn{+op, +a}:
          if_b(LowerOut, String.eq(op, "inv"),
            _ =>
              +pa = emit_expr(ctx, a, "PosQ")
              +qinv = "B.Q.inv_posq(" ++ pa ++ ")"
              +p1 = intern_atom(st, qinv, qinv, False{}, "")
              +id_inv = Pair2.fst(U32, LowerState, p1)
              +st1 = Pair2.snd(U32, LowerState, p1)
              +st2 = add_auto_lt(st1, Solver.SC{Solver.Rat.zero()}, Solver.SV{id_inv}, "B.PosQ.q_pos(B.PosQ.inv(" ++ pa ++ "))")
              +o3 = lower_core(f, LMPosQ{a}, ctx, st2)
              +sa = LOut.se(o3)
              +st3 = LOut.st(o3)
              +st4 = add_auto_eq(st3, Solver.SMul{sa, Solver.SV{id_inv}}, Solver.SC{Solver.Rat.one()}, "B.Q.mul_inv_posq(" ++ pa ++ ")")
              LOutQ{Solver.SV{id_inv}, st4},
            _ => lower_posq_atom(ctx, Ast.EUn{op, a}, st))
        case Ast.EApp{Ast.EVar{+fn}, +args}:
          match args:
            case Con{+a, Con{+b, Nil{}}}:
              EmitCtx{+env, _, _, _} = ctx
              if_b(LowerOut, Bool.or(String.eq(fn, "posMul"), String.eq(fn, "PosQ.mul")),
                _ => lower_core(f, LMPosQ{Ast.EBin{"*", a, b}}, ctx, st),
                _ => if_b(LowerOut, Bool.or(String.eq(fn, "posAdd"), String.eq(fn, "PosQ.add")),
                  _ => lower_core(f, LMPosQ{Ast.EBin{"+", a, b}}, ctx, st),
                  _ => if_b(LowerOut, Bool.or(String.eq(fn, "posDiv"), String.eq(fn, "PosQ.div")),
                    _ => lower_core(f, LMPosQ{Ast.EBin{"/", a, b}}, ctx, st),
                    _ => on_maybe(Ast.Expr, LowerOut, try_inline_def(env, fn, args),
                      +body => lower_core(f, LMPosQ{body}, ctx, st),
                      _ => lower_posq_atom(ctx, Ast.EApp{Ast.EVar{fn}, args}, st)))))
            case Con{+a, Nil{}}:
              EmitCtx{+env, _, _, _} = ctx
              if_b(LowerOut, Bool.or(String.eq(fn, "posInv"), String.eq(fn, "PosQ.inv")),
                _ => lower_core(f, LMPosQ{Ast.EUn{"inv", a}}, ctx, st),
                _ => on_maybe(Ast.Expr, LowerOut, try_inline_def(env, fn, args),
                  +body => lower_core(f, LMPosQ{body}, ctx, st),
                  _ => lower_posq_atom(ctx, Ast.EApp{Ast.EVar{fn}, args}, st)))
            case _:
              EmitCtx{+env, _, _, _} = ctx
              on_maybe(Ast.Expr, LowerOut, try_inline_def(env, fn, args),
                +body => lower_core(f, LMPosQ{body}, ctx, st),
                _ => lower_posq_atom(ctx, Ast.EApp{Ast.EVar{fn}, args}, st))
        case other:
          lower_posq_atom(ctx, other, st)

    # --- Lower `Q` expression into `Solver.SExpr` ---
    case 1n+f LMQ{e}:
      match e:
        case Ast.ENum{v}:
          LOutQ{Solver.SC{Solver.Rat.of_nat(parse_nat_or_zero(v))}, st}
        case Ast.EFrac{n, d}:
          LOutQ{Solver.SC{Solver.Rat.mk(parse_nat_or_zero(n), False{}, parse_nat_or_zero(d))}, st}
        case Ast.EVar{+n}:
          EmitCtx{+env, _, _, _} = ctx
          on_maybe(Solver.Rat, LowerOut, lookup_const_rat(n),
            +r => LOutQ{Solver.SC{r}, st},
            _ => on_maybe(Ast.Expr, LowerOut, try_inline_def(env, n, Nil{}),
              +body => lower_core(f, LMQ{body}, ctx, st),
              _ => lower_q_atom(ctx, Ast.EVar{n}, st)))
        case Ast.EUn{+op, +a}:
          EmitCtx{+env, _, +locals, _} = ctx
          if_b(LowerOut, String.eq(op, "neg"),
            _ =>
              +ah = infer_head_str(env, locals, a)
              +o1 = if_b(LowerOut, String.eq(ah, "PosQ"),
                      _ => lower_core(f, LMPosQ{a}, ctx, st),
                      _ => lower_core(f, LMQ{a}, ctx, st))
              LOutQ{Solver.SNeg{LOut.se(o1)}, LOut.st(o1)},
            _ => if_b(LowerOut, String.eq(op, "sq"),
              _ =>
                +o1 = lower_core(f, LMQ{a}, ctx, st)
                +sa = LOut.se(o1)
                LOutQ{Solver.SMul{sa, sa}, LOut.st(o1)},
              _ => if_b(LowerOut, String.eq(op, "normSq"),
                _ =>
                  +o1 = lower_core(f, LMH{a}, ctx, st)
                  LOutQ{H4.norm_sq(LOut.h4(o1)), LOut.st(o1)},
                _ => if_b(LowerOut, String.eq(op, "wilson"),
                  _ =>
                    +o1 = lower_core(f, LMH{a}, ctx, st)
                    LOutQ{H4.wilson(LOut.h4(o1)), LOut.st(o1)},
                  _ => lower_q_atom(ctx, Ast.EUn{op, a}, st)))))
        case Ast.EBin{+op, +l, +r}:
          EmitCtx{+env, _, +locals, _} = ctx
          if_b(LowerOut, String.eq(op, "dot"),
            _ =>
              +o1 = lower_core(f, LMH{l}, ctx, st)
              +o2 = lower_core(f, LMH{r}, ctx, LOut.st(o1))
              LOutQ{H4.dot3(LOut.h4(o1), LOut.h4(o2)), LOut.st(o2)},
            _ => if_b(LowerOut, String.eq(op, "+"),
              _ =>
                +o1 = lower_core(f, LMQ{l}, ctx, st)
                +o2 = lower_core(f, LMQ{r}, ctx, LOut.st(o1))
                LOutQ{Solver.SAdd{LOut.se(o1), LOut.se(o2)}, LOut.st(o2)},
              _ => if_b(LowerOut, String.eq(op, "-"),
                _ =>
                  +lh = infer_head_str(env, locals, l)
                  +rh = infer_head_str(env, locals, r)
                  +o1 = if_b(LowerOut, String.eq(lh, "PosQ"), _ => lower_core(f, LMPosQ{l}, ctx, st), _ => lower_core(f, LMQ{l}, ctx, st))
                  +o2 = if_b(LowerOut, String.eq(rh, "PosQ"), _ => lower_core(f, LMPosQ{r}, ctx, LOut.st(o1)), _ => lower_core(f, LMQ{r}, ctx, LOut.st(o1)))
                  LOutQ{Solver.SSub{LOut.se(o1), LOut.se(o2)}, LOut.st(o2)},
                _ => if_b(LowerOut, String.eq(op, "*"),
                  _ =>
                    +o1 = lower_core(f, LMQ{l}, ctx, st)
                    +o2 = lower_core(f, LMQ{r}, ctx, LOut.st(o1))
                    LOutQ{Solver.SMul{LOut.se(o1), LOut.se(o2)}, LOut.st(o2)},
                  _ => if_b(LowerOut, String.eq(op, "/"),
                    _ =>
                      +o1 = lower_core(f, LMQ{l}, ctx, st)
                      +sl = LOut.se(o1)
                      +st1 = LOut.st(o1)
                      lower_q_div_rhs(sl, st1, r, _ =>
                        +o2 = lower_core(f, LMPosQ{Ast.EUn{"inv", r}}, ctx, st1)
                        LOutQ{Solver.SMul{sl, LOut.se(o2)}, LOut.st(o2)}),
                    _ => if_b(LowerOut, String.eq(op, "^"),
                      _ =>
                        +o1 = lower_core(f, LMQ{l}, ctx, st)
                        lower_q_pow_rhs(LOut.se(o1), LOut.st(o1), r, _ => lower_q_atom(ctx, Ast.EBin{op, l, r}, st)),
                      _ => lower_q_atom(ctx, Ast.EBin{op, l, r}, st)))))))
        case Ast.EField{+obj, +fld}:
          EmitCtx{+env, _, +locals, _} = ctx
          +oh = infer_head_str(env, locals, obj)
          if_b(LowerOut, String.eq(oh, "HQ"),
            _ =>
              +o1 = lower_core(f, LMH{obj}, ctx, st)
              +h4 = LOut.h4(o1)
              +st1 = LOut.st(o1)
              if_b(LowerOut, String.eq(fld, "w"), _ => LOutQ{H4.get_w(h4), st1}, _ =>
              if_b(LowerOut, String.eq(fld, "x"), _ => LOutQ{H4.get_x(h4), st1}, _ =>
              if_b(LowerOut, String.eq(fld, "y"), _ => LOutQ{H4.get_y(h4), st1}, _ =>
              if_b(LowerOut, String.eq(fld, "z"), _ => LOutQ{H4.get_z(h4), st1}, _ =>
              lower_q_atom(ctx, Ast.EField{obj, fld}, st))))),
            _ => lower_q_atom(ctx, Ast.EField{obj, fld}, st))
        case Ast.EApp{Ast.EVar{+fn}, +args}:
          match args:
            case Con{+a, Nil{}}:
              EmitCtx{+env, _, _, _} = ctx
              if_b(LowerOut, Bool.or(String.eq(fn, "qOfPos"), String.eq(fn, "Q.of_posq")),
                _ => lower_core(f, LMPosQ{a}, ctx, st),
                _ => if_b(LowerOut, Bool.or(String.eq(fn, "qInvPos"), String.eq(fn, "Q.inv_posq")),
                  _ => lower_core(f, LMPosQ{Ast.EUn{"inv", a}}, ctx, st),
                  _ => if_b(LowerOut, Bool.or(String.eq(fn, "qNeg"), String.eq(fn, "Q.neg")),
                    _ => lower_core(f, LMQ{Ast.EUn{"neg", a}}, ctx, st),
                    _ => if_b(LowerOut, Bool.or(String.eq(fn, "qSq"), String.eq(fn, "Q.sq")),
                      _ => lower_core(f, LMQ{Ast.EUn{"sq", a}}, ctx, st),
                      _ => if_b(LowerOut, Bool.or(String.eq(fn, "hNormSq"), String.eq(fn, "HQ.norm_sq")),
                        _ => lower_core(f, LMQ{Ast.EUn{"normSq", a}}, ctx, st),
                        _ => if_b(LowerOut, Bool.or(String.eq(fn, "wilsonAction"), String.eq(fn, "HQ.wilson")),
                          _ => lower_core(f, LMQ{Ast.EUn{"wilson", a}}, ctx, st),
                          _ => if_b(LowerOut, String.eq(fn, "HQ.w"),
                            _ => lower_core(f, LMQ{Ast.EField{a, "w"}}, ctx, st),
                            _ => if_b(LowerOut, String.eq(fn, "HQ.x"),
                              _ => lower_core(f, LMQ{Ast.EField{a, "x"}}, ctx, st),
                              _ => if_b(LowerOut, String.eq(fn, "HQ.y"),
                                _ => lower_core(f, LMQ{Ast.EField{a, "y"}}, ctx, st),
                                _ => if_b(LowerOut, String.eq(fn, "HQ.z"),
                                  _ => lower_core(f, LMQ{Ast.EField{a, "z"}}, ctx, st),
                                  _ => on_maybe(Ast.Expr, LowerOut, try_inline_def(env, fn, args),
                                    +body => lower_core(f, LMQ{body}, ctx, st),
                                    _ => lower_q_atom(ctx, Ast.EApp{Ast.EVar{fn}, args}, st))))))))))))
            case Con{+a, Con{+b, Nil{}}}:
              EmitCtx{+env, _, _, _} = ctx
              if_b(LowerOut, Bool.or(String.eq(fn, "qAdd"), String.eq(fn, "Q.add")),
                _ => lower_core(f, LMQ{Ast.EBin{"+", a, b}}, ctx, st),
                _ => if_b(LowerOut, Bool.or(String.eq(fn, "qSub"), String.eq(fn, "Q.sub")),
                  _ => lower_core(f, LMQ{Ast.EBin{"-", a, b}}, ctx, st),
                  _ => if_b(LowerOut, Bool.or(String.eq(fn, "qMul"), String.eq(fn, "Q.mul")),
                    _ => lower_core(f, LMQ{Ast.EBin{"*", a, b}}, ctx, st),
                    _ => if_b(LowerOut, Bool.or(String.eq(fn, "qDivPos"), String.eq(fn, "Q.div_posq")),
                      _ => lower_core(f, LMQ{Ast.EBin{"/", a, b}}, ctx, st),
                      _ => if_b(LowerOut, Bool.or(String.eq(fn, "hDot3"), String.eq(fn, "HQ.dot3")),
                        _ => lower_core(f, LMQ{Ast.EBin{"dot", a, b}}, ctx, st),
                        _ => on_maybe(Ast.Expr, LowerOut, try_inline_def(env, fn, args),
                          +body => lower_core(f, LMQ{body}, ctx, st),
                          _ => lower_q_atom(ctx, Ast.EApp{Ast.EVar{fn}, args}, st)))))))
            case _:
              EmitCtx{+env, _, _, _} = ctx
              on_maybe(Ast.Expr, LowerOut, try_inline_def(env, fn, args),
                +body => lower_core(f, LMQ{body}, ctx, st),
                _ => lower_q_atom(ctx, Ast.EApp{Ast.EVar{fn}, args}, st))
        case other:
          lower_q_atom(ctx, other, st)

    # --- Lower 4D `HQ` expression into `H4` ---
    case 1n+f LMH{e}:
      match e:
        case Ast.ENum{v}:
          LOutH{H4.const(Solver.Rat.of_nat(parse_nat_or_zero(v)), Solver.Rat.zero(), Solver.Rat.zero(), Solver.Rat.zero()), st}
        case Ast.EVar{+n}:
          EmitCtx{+env, _, _, _} = ctx
          on_maybe(H4, LowerOut, lookup_const_h4(n),
            +h => LOutH{h, st},
            _ => on_maybe(Ast.Expr, LowerOut, try_inline_def(env, n, Nil{}),
              +body => lower_core(f, LMH{body}, ctx, st),
              _ => lower_hq_atom(ctx, Ast.EVar{n}, st)))
        case Ast.ETuple{es}:
          match es:
            case Con{ew, Con{ex, Con{ey, Con{ez, Nil{}}}}}:
              +o1 = lower_core(f, LMQ{ew}, ctx, st)
              +o2 = lower_core(f, LMQ{ex}, ctx, LOut.st(o1))
              +o3 = lower_core(f, LMQ{ey}, ctx, LOut.st(o2))
              +o4 = lower_core(f, LMQ{ez}, ctx, LOut.st(o3))
              LOutH{H4{LOut.se(o1), LOut.se(o2), LOut.se(o3), LOut.se(o4)}, LOut.st(o4)}
            case other_es:
              lower_hq_atom(ctx, Ast.ETuple{other_es}, st)
        case Ast.EUn{+op, +a}:
          if_b(LowerOut, String.eq(op, "neg"),
            _ =>
              +o1 = lower_core(f, LMH{a}, ctx, st)
              LOutH{H4.neg(LOut.h4(o1)), LOut.st(o1)},
            _ => if_b(LowerOut, String.eq(op, "dag"),
              _ =>
                +o1 = lower_core(f, LMH{a}, ctx, st)
                LOutH{H4.conj(LOut.h4(o1)), LOut.st(o1)},
              _ => if_b(LowerOut, String.eq(op, "sq"),
                _ =>
                  +o1 = lower_core(f, LMH{a}, ctx, st)
                  +ha = LOut.h4(o1)
                  LOutH{H4.mul(ha, ha), LOut.st(o1)},
                _ => lower_hq_atom(ctx, Ast.EUn{op, a}, st))))
        case Ast.EBin{+op, +l, +r}:
          EmitCtx{+env, _, +locals, _} = ctx
          if_b(LowerOut, String.eq(op, "+"),
            _ =>
              +o1 = lower_core(f, LMH{l}, ctx, st)
              +o2 = lower_core(f, LMH{r}, ctx, LOut.st(o1))
              LOutH{H4.add(LOut.h4(o1), LOut.h4(o2)), LOut.st(o2)},
            _ => if_b(LowerOut, String.eq(op, "-"),
              _ =>
                +o1 = lower_core(f, LMH{l}, ctx, st)
                +o2 = lower_core(f, LMH{r}, ctx, LOut.st(o1))
                LOutH{H4.sub(LOut.h4(o1), LOut.h4(o2)), LOut.st(o2)},
              _ => if_b(LowerOut, String.eq(op, "scale"),
                _ =>
                  +o1 = lower_core(f, LMQ{l}, ctx, st)
                  +o2 = lower_core(f, LMH{r}, ctx, LOut.st(o1))
                  LOutH{H4.scale(LOut.se(o1), LOut.h4(o2)), LOut.st(o2)},
                _ => if_b(LowerOut, String.eq(op, "comm"),
                  _ =>
                    +o1 = lower_core(f, LMH{l}, ctx, st)
                    +o2 = lower_core(f, LMH{r}, ctx, LOut.st(o1))
                    LOutH{H4.comm(LOut.h4(o1), LOut.h4(o2)), LOut.st(o2)},
                  _ => if_b(LowerOut, String.eq(op, "*"),
                    _ =>
                      +lh = infer_head_str(env, locals, l)
                      if_b(LowerOut, String.eq(lh, "Q"),
                        _ =>
                          +o1 = lower_core(f, LMQ{l}, ctx, st)
                          +o2 = lower_core(f, LMH{r}, ctx, LOut.st(o1))
                          LOutH{H4.scale(LOut.se(o1), LOut.h4(o2)), LOut.st(o2)},
                        _ =>
                          +o1 = lower_core(f, LMH{l}, ctx, st)
                          +o2 = lower_core(f, LMH{r}, ctx, LOut.st(o1))
                          LOutH{H4.mul(LOut.h4(o1), LOut.h4(o2)), LOut.st(o2)}),
                    _ => if_b(LowerOut, String.eq(op, "^"),
                      _ =>
                        +o1 = lower_core(f, LMH{l}, ctx, st)
                        lower_h_pow_rhs(LOut.h4(o1), LOut.st(o1), r, _ => lower_hq_atom(ctx, Ast.EBin{op, l, r}, st)),
                      _ => lower_hq_atom(ctx, Ast.EBin{op, l, r}, st)))))))
        case Ast.EApp{Ast.EVar{+fn}, +args}:
          match args:
            case Con{+a, Nil{}}:
              EmitCtx{+env, _, _, _} = ctx
              if_b(LowerOut, Bool.or(String.eq(fn, "hNeg"), String.eq(fn, "HQ.neg")),
                _ => lower_core(f, LMH{Ast.EUn{"neg", a}}, ctx, st),
                _ => if_b(LowerOut, Bool.or(String.eq(fn, "hConj"), String.eq(fn, "HQ.conj")),
                  _ => lower_core(f, LMH{Ast.EUn{"dag", a}}, ctx, st),
                  _ => on_maybe(Ast.Expr, LowerOut, try_inline_def(env, fn, args),
                    +body => lower_core(f, LMH{body}, ctx, st),
                    _ => lower_hq_atom(ctx, Ast.EApp{Ast.EVar{fn}, args}, st))))
            case Con{+a, Con{+b, Nil{}}}:
              EmitCtx{+env, _, _, _} = ctx
              if_b(LowerOut, Bool.or(String.eq(fn, "hAdd"), String.eq(fn, "HQ.add")),
                _ => lower_core(f, LMH{Ast.EBin{"+", a, b}}, ctx, st),
                _ => if_b(LowerOut, Bool.or(String.eq(fn, "hSub"), String.eq(fn, "HQ.sub")),
                  _ => lower_core(f, LMH{Ast.EBin{"-", a, b}}, ctx, st),
                  _ => if_b(LowerOut, Bool.or(String.eq(fn, "hMul"), String.eq(fn, "HQ.mul")),
                    _ => lower_core(f, LMH{Ast.EBin{"*", a, b}}, ctx, st),
                    _ => if_b(LowerOut, Bool.or(String.eq(fn, "hScale"), String.eq(fn, "HQ.scale")),
                      _ => lower_core(f, LMH{Ast.EBin{"scale", a, b}}, ctx, st),
                      _ => if_b(LowerOut, Bool.or(String.eq(fn, "hComm"), String.eq(fn, "HQ.comm")),
                        _ => lower_core(f, LMH{Ast.EBin{"comm", a, b}}, ctx, st),
                        _ => on_maybe(Ast.Expr, LowerOut, try_inline_def(env, fn, args),
                          +body => lower_core(f, LMH{body}, ctx, st),
                          _ => lower_hq_atom(ctx, Ast.EApp{Ast.EVar{fn}, args}, st)))))))
            case _:
              EmitCtx{+env, _, _, _} = ctx
              on_maybe(Ast.Expr, LowerOut, try_inline_def(env, fn, args),
                +body => lower_core(f, LMH{body}, ctx, st),
                _ => lower_hq_atom(ctx, Ast.EApp{Ast.EVar{fn}, args}, st))
        case other:
          lower_hq_atom(ctx, other, st)

def lower_q(+ctx: EmitCtx, +st: LowerState, e: Ast.Expr) -> Pair2<Solver.SExpr, LowerState>:
  +o = lower_core(128n, LMQ{e}, ctx, st)
  Pair2{LOut.se(o), LOut.st(o)}

def lower_h(+ctx: EmitCtx, +st: LowerState, e: Ast.Expr) -> Pair2<H4, LowerState>:
  +o = lower_core(128n, LMH{e}, ctx, st)
  Pair2{LOut.h4(o), LOut.st(o)}

def lower_posq(+ctx: EmitCtx, +st: LowerState, e: Ast.Expr) -> Pair2<Solver.SExpr, LowerState>:
  +o = lower_core(128n, LMPosQ{e}, ctx, st)
  Pair2{LOut.se(o), LOut.st(o)}

# Convert `Solver.SExpr` -> Bend 2 `R.QExpr` string!
def sexpr_to_qexpr(e: Solver.SExpr) -> String:
  match e:
    case Solver.SC{r}: "R.QC{" ++ Solver.Rat.show_bend(r) ++ "}"
    case Solver.SV{id}: "R.QV{" ++ U32.show(id) ++ "}"
    case Solver.SAdd{a, b}: "R.QAdd{" ++ sexpr_to_qexpr(a) ++ ", " ++ sexpr_to_qexpr(b) ++ "}"
    case Solver.SSub{a, b}: "R.QSub{" ++ sexpr_to_qexpr(a) ++ ", " ++ sexpr_to_qexpr(b) ++ "}"
    case Solver.SNeg{a}: "R.QNeg{" ++ sexpr_to_qexpr(a) ++ "}"
    case Solver.SMul{a, b}: "R.QMul{" ++ sexpr_to_qexpr(a) ++ ", " ++ sexpr_to_qexpr(b) ++ "}"

def atoms_to_qenv(atoms: List<&2, AtomEntry>) -> String:
  match atoms:
    case Nil{}: "Nil{}"
    case Con{AtomEntry{_, _, be, _, _}, rest}:
      "Con{" ++ be ++ ", " ++ atoms_to_qenv(rest) ++ "}"

# ----------------------------------------------------------------------------
# 4. Hypothesis Representation, Expansion & Struct-Law Extraction
# ----------------------------------------------------------------------------

type Hyp is Data:
  Hyp{term: String, ty: Ast.TypeExpr}

# Destructure Data-kinded (`&2`) `TAnd` hypotheses eagerly via `B.PAnd.fst` /
# `B.PAnd.snd`; affine (`&1`/`&0`) `TAnd` hypotheses are unpacked linearly via
# `match h: case B.AndIntro{...}:` in `PMTryAndSplit` so `h` is consumed once!
def unpack_and_hyp(+fuel: Nat, +ty: Ast.TypeExpr, +ctx: EmitCtx, +term: String, +acc: List<&2, Hyp>) -> List<&2, Hyp>:
  match fuel ty:
    case 0n t: Con{Hyp{term, t}, acc}
    case 1n+f Ast.TAnd{+a, +b}:
      EmitCtx{+env, _, _, _} = ctx
      +a_tk = Env.Env.is_type_kinded(env, a)
      +b_tk = Env.Env.is_type_kinded(env, b)
      if_b(List<&2, Hyp>, Bool.or(a_tk, b_tk),
        _ => Con{Hyp{term, Ast.TAnd{a, b}}, acc},
        _ =>
          +ta = emit_type(ctx, a)
          +tb = emit_type(ctx, b)
          +tfst = "B.PAnd.fst(&2, &2, " ++ ta ++ ", " ++ tb ++ ", " ++ term ++ ")"
          +tsnd = "B.PAnd.snd(&2, &2, " ++ ta ++ ", " ++ tb ++ ", " ++ term ++ ")"
          +acc1 = unpack_and_hyp(f, a, ctx, tfst, Con{Hyp{term, Ast.TAnd{a, b}}, acc})
          unpack_and_hyp(f, b, ctx, tsnd, acc1))
    case 1n+_ other:
      Con{Hyp{term, other}, acc}

def add_hyp(+ctx: EmitCtx, +term: String, +ty: Ast.TypeExpr, +hyps: List<&2, Hyp>) -> List<&2, Hyp>:
  unpack_and_hyp(8n, ty, ctx, term, hyps)

# Build field substitution for a variable `v : StructName<targs...>` so its
# law fields can be instantiated in terms of `v.field`!
def struct_field_expr_subst(+v_expr: Ast.Expr, fs: List<&2, Ast.FieldDecl>) -> List<&2, Pair2<String, Ast.Expr>>:
  match fs:
    case Nil{}: Nil{}
    case Con{Ast.FieldDecl{+fn, _}, rest}:
      Con{Pair2{fn, Ast.EField{v_expr, fn}}, struct_field_expr_subst(v_expr, rest)}

def struct_field_type_subst(+v_name: String, fs: List<&2, Ast.FieldDecl>) -> List<&2, Pair2<String, Ast.TypeExpr>>:
  match fs:
    case Nil{}: Nil{}
    case Con{Ast.FieldDecl{+fn, fty}, +rest}:
      if_b(List<&2, Pair2<String, Ast.TypeExpr>>, Env.is_type_family_decl(fty),
        _ => Con{Pair2{fn, Ast.TName{v_name ++ "." ++ fn}}, struct_field_type_subst(v_name, rest)},
        _ => struct_field_type_subst(v_name, rest))

def struct_param_type_subst(ps: List<&2, Ast.Param>, targs: List<&2, Ast.TypeExpr>) -> List<&2, Pair2<String, Ast.TypeExpr>>:
  match ps targs:
    case Nil{} _: Nil{}
    case _ Nil{}: Nil{}
    case Con{Ast.Param{n, _, _}, pt} Con{a, at}:
      Con{Pair2{n, a}, struct_param_type_subst(pt, at)}

# Extract struct-field law hypotheses from a single variable `v : S<targs...>`
def extract_var_struct_hyps.fields(
  law_fs: List<&2, Ast.FieldDecl>,
  +ctx: EmitCtx,
  +sname: String,
  +smod: String,
  +targs_s: List<&2, String>,
  +v_bend: String,
  +tsub: List<&2, Pair2<String, Ast.TypeExpr>>,
  +esub: List<&2, Pair2<String, Ast.Expr>>,
  +acc: List<&2, Hyp>
) -> List<&2, Hyp>:
  match law_fs:
    case Nil{}: acc
    case Con{Ast.FieldDecl{+fn, fty}, rest}:
      EmitCtx{_, +cur_mod, _, _} = ctx
      +inst_ty = subst_type(tsub, esub, fty)
      +all_args = List.append(&2, String, targs_s, Con{v_bend, Nil{}})
      +base_call = if_b(String, String.eq(sname, "Governed"),
                     _ => "B.Governed." ++ sanitize_ident(fn),
                     _ => qual_mod_item(cur_mod, smod, sname) ++ "." ++ sanitize_ident(fn))
      +peeled = peel_leading_binders(inst_ty)
      +lps = Pair2.fst(List<&2, Ast.Param>, Ast.TypeExpr, peeled)
      +hyp_term = if_b(String, List.is_empty(&2, Ast.Param, lps),
                    _ => base_call ++ "(" ++ String.join(all_args, ", ") ++ ")",
                    _ => "QCALL|" ++ base_call ++ "|" ++ String.join(all_args, ", "))
      +acc2 = if_b(List<&2, Hyp>, List.is_empty(&2, Ast.Param, lps),
                _ => add_hyp(ctx, hyp_term, inst_ty, acc),
                _ => Con{Hyp{hyp_term, inst_ty}, acc})
      extract_var_struct_hyps.fields(rest, ctx, sname, smod, targs_s, v_bend, tsub, esub, acc2)

def extract_var_struct_hyps(+ctx: EmitCtx, +v: String, +vty: Ast.TypeExpr, +acc: List<&2, Hyp>) -> List<&2, Hyp>:
  EmitCtx{+env, _, _, _} = ctx
  on_maybe(String, List<&2, Hyp>, Env.Env.type_head_name(env, vty),
    +sname => on_maybe(Env.StructInfo, List<&2, Hyp>, Env.Env.find_struct(env, sname),
      +si =>
        +sn = Env.StructInfo.name(si)
        +sm = struct_mod(si)
        +sps = Env.StructInfo.params(si)
        +lfs = struct_law_fields(si)
        +afs = Env.StructInfo.all_fields(si)
        if_b(List<&2, Hyp>, List.is_empty(&2, Ast.FieldDecl, lfs),
          _ => acc,
          _ =>
            +targs = tapp_args_of(vty, Nil{})
            +targs_s = unwrap_estrs(emit_core(128n, EMTypes{targs}, ctx))
            +tsub = List.append(&2, Pair2<String, Ast.TypeExpr>, struct_param_type_subst(sps, targs), struct_field_type_subst(v, afs))
            +esub = struct_field_expr_subst(Ast.EVar{v}, afs)
            extract_var_struct_hyps.fields(lfs, ctx, sn, sm, targs_s, sanitize_ident(v), tsub, esub, acc)),
      _ => acc),
    _ => acc)

# Collect all subexpressions appearing in an `Ast.Expr` / `Ast.TypeExpr` for forward instantiation
type SubExprMode is Data:
  SEExpr{e: Ast.Expr}
  SEList{es: List<&2, Ast.Expr>}
  SEType{ty: Ast.TypeExpr}

def collect_subexprs_go(+fuel: Nat, mode: SubExprMode, acc: List<&2, Ast.Expr>) -> List<&2, Ast.Expr>:
  match fuel mode:
    case 0n _: acc
    case 1n+f SEList{es}:
      match es:
        case Nil{}: acc
        case Con{h, t}:
          collect_subexprs_go(f, SEList{t}, collect_subexprs_go(f, SEExpr{h}, acc))
    case 1n+f SEExpr{e}:
      match e:
        case Ast.ENum{_}: acc
        case Ast.EFrac{_, _}: acc
        case Ast.EVar{n}: Con{Ast.EVar{n}, acc}
        case Ast.EBin{op, +l, +r}:
          collect_subexprs_go(f, SEExpr{r}, collect_subexprs_go(f, SEExpr{l}, Con{Ast.EBin{op, l, r}, acc}))
        case Ast.EUn{op, +a}:
          collect_subexprs_go(f, SEExpr{a}, Con{Ast.EUn{op, a}, acc})
        case Ast.EField{+o, fld}:
          collect_subexprs_go(f, SEExpr{o}, Con{Ast.EField{o, fld}, acc})
        case Ast.EApp{+fn, +args}:
          collect_subexprs_go(f, SEList{args}, collect_subexprs_go(f, SEExpr{fn}, Con{Ast.EApp{fn, args}, acc}))
        case Ast.ETuple{es}: collect_subexprs_go(f, SEList{es}, acc)
        case Ast.EList{es}: collect_subexprs_go(f, SEList{es}, acc)
        case _: acc
    case 1n+f SEType{ty}:
      match ty:
        case Ast.TEq{l, r}: collect_subexprs_go(f, SEExpr{r}, collect_subexprs_go(f, SEExpr{l}, acc))
        case Ast.TPEq{l, r}: collect_subexprs_go(f, SEExpr{r}, collect_subexprs_go(f, SEExpr{l}, acc))
        case Ast.TLe{l, r}: collect_subexprs_go(f, SEExpr{r}, collect_subexprs_go(f, SEExpr{l}, acc))
        case Ast.TLt{l, r}: collect_subexprs_go(f, SEExpr{r}, collect_subexprs_go(f, SEExpr{l}, acc))
        case Ast.TAnd{a, b}: collect_subexprs_go(f, SEType{b}, collect_subexprs_go(f, SEType{a}, acc))
        case Ast.TOr{a, b}: collect_subexprs_go(f, SEType{b}, collect_subexprs_go(f, SEType{a}, acc))
        case Ast.TNot{p}: collect_subexprs_go(f, SEType{p}, acc)
        case Ast.TArrow{_, d, c}: collect_subexprs_go(f, SEType{c}, collect_subexprs_go(f, SEType{d}, acc))
        case Ast.TForall{_, _, b}: collect_subexprs_go(f, SEType{b}, acc)
        case Ast.TPred{_, args}: collect_subexprs_go(f, SEList{args}, acc)
        case _: acc

def collect_subexprs_type(fuel: Nat, ty: Ast.TypeExpr, acc: List<&2, Ast.Expr>) -> List<&2, Ast.Expr>:
  collect_subexprs_go(fuel, SEType{ty}, acc)

def split_qcall_parts(parts: List<&2, String>) -> Maybe<&2, Pair2<String, String>>:
  match parts:
    case Con{head, Con{args, _}}: Some{Pair2{head, args}}
    case _: None{}

def split_qcall(+term: String) -> Maybe<&2, Pair2<String, String>>:
  if_b(Maybe<&2, Pair2<String, String>>, String.starts_with(term, "QCALL|"),
    _ => split_qcall_parts(String.split(String.drop(term, 6n), '|')),
    _ => None{})

def format_qcall(+head: String, +prefix_args: String, +extra_args: List<&2, String>) -> String:
  +all = if_b(List<&2, String>, String.is_empty(prefix_args),
           _ => extra_args,
           _ => Con{prefix_args, extra_args})
  head ++ "(" ++ String.join(all, ", ") ++ ")"

def expr_in_list(+e: Ast.Expr, xs: List<&2, Ast.Expr>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{h, t}:
      if_b(Bool, expr_eq(e, h), _ => True{}, _ => expr_in_list(e, t))

def dedup_exprs(xs: List<&2, Ast.Expr>, +acc: List<&2, Ast.Expr>) -> List<&2, Ast.Expr>:
  match xs:
    case Nil{}: List.reverse(&2, Ast.Expr, acc)
    case Con{+h, +t}:
      if_b(List<&2, Ast.Expr>, expr_in_list(h, acc),
        _ => dedup_exprs(t, acc),
        _ => dedup_exprs(t, Con{h, acc}))

def opt_str_eq(a: Maybe<&2, String>, b: Maybe<&2, String>) -> Bool:
  match a b:
    case Some{s1} Some{s2}: String.eq(s1, s2)
    case _ _: False{}

def term_matches_type(+ctx: EmitCtx, +e: Ast.Expr, +target_ty: Ast.TypeExpr) -> Bool:
  EmitCtx{+env, _, +locals, _} = ctx
  on_maybe(Ast.TypeExpr, Bool, Env.Env.infer_expr_type(env, locals, e),
    +et =>
      if_b(Bool, type_eq(et, target_ty),
        _ => True{},
        _ => opt_str_eq(Env.Env.type_head_name(env, et), Env.Env.type_head_name(env, target_ty))),
    _ => False{})

# Instantiate 1-variable quantified struct laws `∀ x : T, Body` on matching subterms of the goal!
def inst_qhyp_on_terms(
  +ctx: EmitCtx,
  +head: String,
  +pargs: String,
  +v: String,
  +dom: Ast.TypeExpr,
  +body: Ast.TypeExpr,
  terms: List<&2, Ast.Expr>,
  +acc: List<&2, Hyp>
) -> List<&2, Hyp>:
  match terms:
    case Nil{}: acc
    case Con{+t, +rest}:
      if_b(List<&2, Hyp>, term_matches_type(ctx, t, dom),
        _ =>
          +t_s = emit_expr(ctx, t, "")
          +call = format_qcall(head, pargs, Con{t_s, Nil{}})
          +inst_body = subst_type(Nil{}, Con{Pair2{v, t}, Nil{}}, body)
          inst_qhyp_on_terms(ctx, head, pargs, v, dom, body, rest, add_hyp(ctx, call, inst_body, acc)),
        _ => inst_qhyp_on_terms(ctx, head, pargs, v, dom, body, rest, acc))

def inst_qhyp_ty(ty: Ast.TypeExpr, +ctx: EmitCtx, +head: String, +pargs: String, +terms: List<&2, Ast.Expr>, +acc: List<&2, Hyp>) -> List<&2, Hyp>:
  match ty:
    case Ast.TForall{+v, +dom, +body}:
      inst_qhyp_on_terms(ctx, head, pargs, v, dom, body, terms, acc)
    case Ast.TArrow{+b, +dom, +cod}:
      if_b(List<&2, Hyp>, String.is_empty(b),
        _ => acc,
        _ => inst_qhyp_on_terms(ctx, head, pargs, b, dom, cod, terms, acc))
    case _: acc

def instantiate_qhyps(hyps: List<&2, Hyp>, +ctx: EmitCtx, +terms: List<&2, Ast.Expr>, +acc: List<&2, Hyp>) -> List<&2, Hyp>:
  match hyps:
    case Nil{}: acc
    case Con{Hyp{+term, +ty}, +rest}:
      on_maybe(Pair2<String, String>, List<&2, Hyp>, split_qcall(term),
        +pr =>
          +head = Pair2.fst(String, String, pr)
          +pargs = Pair2.snd(String, String, pr)
          instantiate_qhyps(rest, ctx, terms, inst_qhyp_ty(ty, ctx, head, pargs, terms, acc)),
        _ => instantiate_qhyps(rest, ctx, terms, acc))

# ----------------------------------------------------------------------------
# 5. Reflective Ring / Ideal / Farkas / Refute Proof Builders
# ----------------------------------------------------------------------------

type QEqHyp is Data:
  QEqHyp{lhs: Solver.SExpr, rhs: Solver.SExpr, pf: String}

type QLeHyp is Data:
  QLeHyp{lhs: Solver.SExpr, rhs: Solver.SExpr, pf: String}

type QLtHyp is Data:
  QLtHyp{lhs: Solver.SExpr, rhs: Solver.SExpr, pf: String}

def QLe.lhs(h: QLeHyp) -> Solver.SExpr:
  match h:
    case QLeHyp{l, _, _}: l

def QLe.rhs(h: QLeHyp) -> Solver.SExpr:
  match h:
    case QLeHyp{_, r, _}: r

def QLe.pf(h: QLeHyp) -> String:
  match h:
    case QLeHyp{_, _, p}: p

def QLt.lhs(h: QLtHyp) -> Solver.SExpr:
  match h:
    case QLtHyp{l, _, _}: l

def QLt.rhs(h: QLtHyp) -> Solver.SExpr:
  match h:
    case QLtHyp{_, r, _}: r

def QLt.pf(h: QLtHyp) -> String:
  match h:
    case QLtHyp{_, _, p}: p

def LS.atoms(st: LowerState) -> List<&2, AtomEntry>:
  match st:
    case LowerState{as, _, _, _}: as

def LS.aeqs(st: LowerState) -> List<&2, AutoEq>:
  match st:
    case LowerState{_, _, ae, _}: ae

def LS.alts(st: LowerState) -> List<&2, AutoLt>:
  match st:
    case LowerState{_, _, _, al}: al

type LoweredHyps is Data:
  LoweredHyps{
    st: LowerState,
    eqs: List<&2, QEqHyp>,
    les: List<&2, QLeHyp>,
    lts: List<&2, QLtHyp>
  }

def LH.st(lh: LoweredHyps) -> LowerState:
  match lh:
    case LoweredHyps{s, _, _, _}: s

def LH.eqs(lh: LoweredHyps) -> List<&2, QEqHyp>:
  match lh:
    case LoweredHyps{_, e, _, _}: e

def LH.les(lh: LoweredHyps) -> List<&2, QLeHyp>:
  match lh:
    case LoweredHyps{_, _, l, _}: l

def LH.lts(lh: LoweredHyps) -> List<&2, QLtHyp>:
  match lh:
    case LoweredHyps{_, _, _, t}: t

def append_auto_eqs(aeqs: List<&2, AutoEq>, acc: List<&2, QEqHyp>) -> List<&2, QEqHyp>:
  match aeqs:
    case Nil{}: acc
    case Con{AutoEq{l, r, pf}, rest}:
      append_auto_eqs(rest, Con{QEqHyp{l, r, pf}, acc})

def append_auto_lts(alts: List<&2, AutoLt>, acc: List<&2, QLtHyp>) -> List<&2, QLtHyp>:
  match alts:
    case Nil{}: acc
    case Con{AutoLt{l, r, pf}, rest}:
      append_auto_lts(rest, Con{QLtHyp{l, r, pf}, acc})

def lower_one_hyp(nty: Ast.TypeExpr, +ctx: EmitCtx, +term: String, +lh: LoweredHyps) -> LoweredHyps:
  match nty:
    case Ast.TEq{+l, +r}:
      EmitCtx{+env, _, +locals, _} = ctx
      LoweredHyps{+st, +eqs, +les, +lts} = lh
      +eh = infer_eq_head_str(env, locals, l, r)
      if_b(LoweredHyps, String.eq(eh, "Q"),
        _ =>
          +p1 = lower_q(ctx, st, l)
          +sl = Pair2.fst(Solver.SExpr, LowerState, p1)
          +p2 = lower_q(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
          +sr = Pair2.fst(Solver.SExpr, LowerState, p2)
          LoweredHyps{Pair2.snd(Solver.SExpr, LowerState, p2), Con{QEqHyp{sl, sr, term}, eqs}, les, lts},
        _ => if_b(LoweredHyps, String.eq(eh, "HQ"),
          _ =>
            +p1 = lower_h(ctx, st, l)
            +hl = Pair2.fst(H4, LowerState, p1)
            +p2 = lower_h(ctx, Pair2.snd(H4, LowerState, p1), r)
            +hr = Pair2.fst(H4, LowerState, p2)
            +ls = emit_expr(ctx, l, "HQ")
            +rs = emit_expr(ctx, r, "HQ")
            +eqs2 = {Con{QEqHyp{H4.get_w(hl), H4.get_w(hr), "B.HQ.eq_w(" ++ ls ++ ", " ++ rs ++ ", " ++ term ++ ")"},
                    Con{QEqHyp{H4.get_x(hl), H4.get_x(hr), "B.HQ.eq_x(" ++ ls ++ ", " ++ rs ++ ", " ++ term ++ ")"},
                    Con{QEqHyp{H4.get_y(hl), H4.get_y(hr), "B.HQ.eq_y(" ++ ls ++ ", " ++ rs ++ ", " ++ term ++ ")"},
                    Con{QEqHyp{H4.get_z(hl), H4.get_z(hr), "B.HQ.eq_z(" ++ ls ++ ", " ++ rs ++ ", " ++ term ++ ")"}, eqs}}}} : List<&2, QEqHyp>}
            LoweredHyps{Pair2.snd(H4, LowerState, p2), eqs2, les, lts},
          _ => if_b(LoweredHyps, String.eq(eh, "PosQ"),
            _ =>
              +p1 = lower_posq(ctx, st, l)
              +sl = Pair2.fst(Solver.SExpr, LowerState, p1)
              +p2 = lower_posq(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
              +sr = Pair2.fst(Solver.SExpr, LowerState, p2)
              +ls = emit_expr(ctx, l, "PosQ")
              +rs = emit_expr(ctx, r, "PosQ")
              +pf = "B.PosQ.q_eq_of_eq(" ++ ls ++ ", " ++ rs ++ ", " ++ term ++ ")"
              LoweredHyps{Pair2.snd(Solver.SExpr, LowerState, p2), Con{QEqHyp{sl, sr, pf}, eqs}, les, lts},
            _ => lh)))
    case Ast.TLe{+l, +r}:
      EmitCtx{+env, _, +locals, _} = ctx
      LoweredHyps{+st, +eqs, +les, +lts} = lh
      +eh = infer_eq_head_str(env, locals, l, r)
      if_b(LoweredHyps, String.eq(eh, "Q"),
        _ =>
          +p1 = lower_q(ctx, st, l)
          +sl = Pair2.fst(Solver.SExpr, LowerState, p1)
          +p2 = lower_q(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
          +sr = Pair2.fst(Solver.SExpr, LowerState, p2)
          LoweredHyps{Pair2.snd(Solver.SExpr, LowerState, p2), eqs, Con{QLeHyp{sl, sr, term}, les}, lts},
        _ => if_b(LoweredHyps, String.eq(eh, "PosQ"),
          _ =>
            +p1 = lower_posq(ctx, st, l)
            +sl = Pair2.fst(Solver.SExpr, LowerState, p1)
            +p2 = lower_posq(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
            +sr = Pair2.fst(Solver.SExpr, LowerState, p2)
            +ls = emit_expr(ctx, l, "PosQ")
            +rs = emit_expr(ctx, r, "PosQ")
            +pf = "B.PosQ.q_le_of_le(" ++ ls ++ ", " ++ rs ++ ", " ++ term ++ ")"
            LoweredHyps{Pair2.snd(Solver.SExpr, LowerState, p2), eqs, Con{QLeHyp{sl, sr, pf}, les}, lts},
          _ => lh))
    case Ast.TLt{+l, +r}:
      EmitCtx{+env, _, +locals, _} = ctx
      LoweredHyps{+st, +eqs, +les, +lts} = lh
      +eh = infer_eq_head_str(env, locals, l, r)
      if_b(LoweredHyps, String.eq(eh, "Q"),
        _ =>
          +p1 = lower_q(ctx, st, l)
          +sl = Pair2.fst(Solver.SExpr, LowerState, p1)
          +p2 = lower_q(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
          +sr = Pair2.fst(Solver.SExpr, LowerState, p2)
          LoweredHyps{Pair2.snd(Solver.SExpr, LowerState, p2), eqs, les, Con{QLtHyp{sl, sr, term}, lts}},
        _ => lh)
    case _: lh

def lower_all_hyps(hyps: List<&2, Hyp>, +ctx: EmitCtx, +lh: LoweredHyps) -> LoweredHyps:
  match hyps:
    case Nil{}: lh
    case Con{Hyp{+term, +ty}, +rest}:
      if_b(LoweredHyps, String.starts_with(term, "QCALL|"),
        _ => lower_all_hyps(rest, ctx, lh),
        _ => lower_all_hyps(rest, ctx, lower_one_hyp(norm_prop(ty), ctx, term, lh)))

def finalize_lowered(lh: LoweredHyps) -> LoweredHyps:
  LoweredHyps{+st, eqs, les, lts} = lh
  +aeqs = LS.aeqs(st)
  +alts = LS.alts(st)
  LoweredHyps{st, List.reverse(&2, QEqHyp, append_auto_eqs(aeqs, eqs)), List.reverse(&2, QLeHyp, les), List.reverse(&2, QLtHyp, append_auto_lts(alts, lts))}

def eq_hyps_to_polys(eqs: List<&2, QEqHyp>) -> List<&2, List<&2, Solver.STerm>>:
  match eqs:
    case Nil{}: Nil{}
    case Con{QEqHyp{l, r, _}, rest}:
      Con{Solver.SPoly.norm(Solver.SSub{l, r}), eq_hyps_to_polys(rest)}

def le_hyps_to_polys(les: List<&2, QLeHyp>) -> List<&2, List<&2, Solver.STerm>>:
  match les:
    case Nil{}: Nil{}
    case Con{QLeHyp{l, r, _}, rest}:
      Con{Solver.SPoly.norm(Solver.SSub{r, l}), le_hyps_to_polys(rest)}

def lt_hyps_to_polys(lts: List<&2, QLtHyp>) -> List<&2, List<&2, Solver.STerm>>:
  match lts:
    case Nil{}: Nil{}
    case Con{QLtHyp{l, r, _}, rest}:
      Con{Solver.SPoly.norm(Solver.SSub{r, l}), lt_hyps_to_polys(rest)}

def emit_eq_hyps_list(eqs: List<&2, QEqHyp>, cofs: List<&2, Solver.SExpr>) -> List<&2, String>:
  match eqs cofs:
    case Nil{} _: Nil{}
    case _ Nil{}: Nil{}
    case Con{QEqHyp{l, r, pf}, et} Con{+c, ct}:
      +rest = emit_eq_hyps_list(et, ct)
      if_b(List<&2, String>, Solver.SPoly.is_zero(Solver.SPoly.norm(c)),
        _ => rest,
        _ => Con{"R.EqHyp{" ++ sexpr_to_qexpr(c) ++ ", " ++ sexpr_to_qexpr(l) ++ ", " ++ sexpr_to_qexpr(r) ++ ", " ++ pf ++ "}", rest})

def emit_q_eq_from_lowered(
  +st: LowerState,
  +eqs: List<&2, QEqHyp>,
  +se1: Solver.SExpr,
  +se2: Solver.SExpr
) -> Maybe<&2, String>:
  +atoms = LS.atoms(st)
  +target = Solver.SPoly.norm(Solver.SSub{se1, se2})
  +eq_ps = eq_hyps_to_polys(eqs)
  on_maybe(List<&2, Solver.SExpr>, Maybe<&2, String>, Solver.solve_eq_cofactors(target, eq_ps),
    +cofs =>
      +used = emit_eq_hyps_list(eqs, cofs)
      +env_s = atoms_to_qenv(atoms)
      +e1_s = sexpr_to_qexpr(se1)
      +e2_s = sexpr_to_qexpr(se2)
      if_b(Maybe<&2, String>, List.is_empty(&2, String, used),
        _ => Some{"R.Ring.q_eq(" ++ env_s ++ ", " ++ e1_s ++ ", " ++ e2_s ++ ", {==})"},
        _ => Some{"+env = {" ++ env_s ++ " : R.QEnv()}\n+hs = {" ++ emit_list_con(used) ++ " : List<&2, R.EqHyp<env>>}\nR.Ring.q_eq_ideal(env, " ++ e1_s ++ ", " ++ e2_s ++ ", hs, {==})"}),
    _ => None{})

# Helpers for Farkas / Positivstellensatz certificate -> Bend 2 `R.LeHyp` / `R.LtHyp`

def emit_rat_nonneg_pf(+r: Solver.Rat) -> String:
  if_b(String, Solver.Rat.is_zero(r),
    _ => "B.Q.nonneg_zero()",
    _ => "B.Q.le_of_dec(B.Q.zero(), " ++ Solver.Rat.show_bend(r) ++ ", {==})")

def emit_rat_pos_pf(+r: Solver.Rat) -> String:
  "B.Q.lt_of_dec(B.Q.zero(), " ++ Solver.Rat.show_bend(r) ++ ", {==})"

def emit_le_ws_hyps(les: List<&2, QLeHyp>, ws: List<&2, Solver.Rat>) -> List<&2, String>:
  match les ws:
    case Nil{} _: Nil{}
    case _ Nil{}: Nil{}
    case Con{QLeHyp{l, r, pf}, lt} Con{+w, wt}:
      +rest = emit_le_ws_hyps(lt, wt)
      if_b(List<&2, String>, Solver.Rat.is_zero(w),
        _ => rest,
        _ =>
          +wb = Solver.Rat.show_bend(w)
          Con{"R.LeHyp{R.QC{" ++ wb ++ "}, " ++ emit_rat_nonneg_pf(w) ++ ", " ++ sexpr_to_qexpr(l) ++ ", " ++ sexpr_to_qexpr(r) ++ ", " ++ pf ++ "}", rest})

def is_skip_idx(skip_idx: Maybe<&2, Nat>, cur_idx: Nat) -> Bool:
  match skip_idx:
    case Some{si}: Nat.is_eq(si, cur_idx)
    case None{}: False{}

def emit_lt_ws_as_le_hyps(lts: List<&2, QLtHyp>, ws: List<&2, Solver.Rat>, +skip_idx: Maybe<&2, Nat>, +cur_idx: Nat) -> List<&2, String>:
  match lts ws:
    case Nil{} _: Nil{}
    case _ Nil{}: Nil{}
    case Con{QLtHyp{+l, +r, pf}, lt} Con{+w, wt}:
      +rest = emit_lt_ws_as_le_hyps(lt, wt, skip_idx, 1n+cur_idx)
      if_b(List<&2, String>, Bool.or(is_skip_idx(skip_idx, cur_idx), Solver.Rat.is_zero(w)),
        _ => rest,
        _ =>
          +wb = Solver.Rat.show_bend(w)
          +ls = sexpr_to_qexpr(l)
          +rs = sexpr_to_qexpr(r)
          +le_pf = "B.Q.le_of_lt(R.evalQ(env, " ++ ls ++ "), R.evalQ(env, " ++ rs ++ "), " ++ pf ++ ")"
          Con{"R.LeHyp{R.QC{" ++ wb ++ "}, " ++ emit_rat_nonneg_pf(w) ++ ", " ++ ls ++ ", " ++ rs ++ ", " ++ le_pf ++ "}", rest})

def emit_auto_sqs_as_le(asqs: List<&2, Solver.AutoSq>) -> List<&2, String>:
  match asqs:
    case Nil{}: Nil{}
    case Con{Solver.AutoSq{+w, base}, rest}:
      +tail = emit_auto_sqs_as_le(rest)
      if_b(List<&2, String>, Solver.Rat.is_zero(w),
        _ => tail,
        _ =>
          +wb = Solver.Rat.show_bend(w)
          +bs = sexpr_to_qexpr(base)
          Con{"R.LeHyp{R.QC{" ++ wb ++ "}, " ++ emit_rat_nonneg_pf(w) ++ ", R.QC{B.Q.zero()}, R.QExpr.sq(" ++ bs ++ "), B.Q.sq_nonneg(R.evalQ(env, " ++ bs ++ "))}", tail})

# Product-term factor builder (nonneg & strict)
def factor_nonneg(r: Solver.IneqRef, +les: List<&2, QLeHyp>, +lts: List<&2, QLtHyp>) -> Maybe<&2, Pair2<String, String>>:
  match r:
    case Solver.RefLe{i}:
      on_maybe(QLeHyp, Maybe<&2, Pair2<String, String>>, List.get(&2, QLeHyp, les, i),
        +h =>
          +ls = sexpr_to_qexpr(QLe.lhs(h))
          +rs = sexpr_to_qexpr(QLe.rhs(h))
          Some{Pair2{"R.QSub{" ++ rs ++ ", " ++ ls ++ "}", "B.Q.nonneg_sub_of_le(R.evalQ(env, " ++ ls ++ "), R.evalQ(env, " ++ rs ++ "), " ++ QLe.pf(h) ++ ")"}},
        _ => None{})
    case Solver.RefLt{k}:
      on_maybe(QLtHyp, Maybe<&2, Pair2<String, String>>, List.get(&2, QLtHyp, lts, k),
        +h =>
          +ls = sexpr_to_qexpr(QLt.lhs(h))
          +rs = sexpr_to_qexpr(QLt.rhs(h))
          +ds = "R.QSub{" ++ rs ++ ", " ++ ls ++ "}"
          Some{Pair2{ds, "B.Q.le_of_lt(B.Q.zero(), R.evalQ(env, " ++ ds ++ "), B.Q.pos_sub_of_lt(R.evalQ(env, " ++ ls ++ "), R.evalQ(env, " ++ rs ++ "), " ++ QLt.pf(h) ++ "))"}},
        _ => None{})
    case Solver.RefSq{_}:
      None{}

def fold_factors_nonneg(fs: List<&2, Solver.IneqRef>, +les: List<&2, QLeHyp>, +lts: List<&2, QLtHyp>) -> Maybe<&2, Pair2<String, String>>:
  match fs:
    case Nil{}: None{}
    case Con{r, Nil{}}: factor_nonneg(r, les, lts)
    case Con{r, Con{r2, rt}}:
      on_maybe(Pair2<String, String>, Maybe<&2, Pair2<String, String>>, factor_nonneg(r, les, lts),
        +p1 => on_maybe(Pair2<String, String>, Maybe<&2, Pair2<String, String>>, fold_factors_nonneg(Con{r2, rt}, les, lts),
          +p2 =>
            +e1 = Pair2.fst(String, String, p1)
            +pf1 = Pair2.snd(String, String, p1)
            +e2 = Pair2.fst(String, String, p2)
            +pf2 = Pair2.snd(String, String, p2)
            Some{Pair2{"R.QMul{" ++ e1 ++ ", " ++ e2 ++ "}", "B.Q.mul_nonneg(R.evalQ(env, " ++ e1 ++ "), R.evalQ(env, " ++ e2 ++ "), " ++ pf1 ++ ", " ++ pf2 ++ ")"}},
          _ => None{}),
        _ => None{})

def factor_pos(r: Solver.IneqRef, +lts: List<&2, QLtHyp>) -> Maybe<&2, Pair2<String, String>>:
  match r:
    case Solver.RefLt{k}:
      on_maybe(QLtHyp, Maybe<&2, Pair2<String, String>>, List.get(&2, QLtHyp, lts, k),
        +h =>
          +ls = sexpr_to_qexpr(QLt.lhs(h))
          +rs = sexpr_to_qexpr(QLt.rhs(h))
          Some{Pair2{"R.QSub{" ++ rs ++ ", " ++ ls ++ "}", "B.Q.pos_sub_of_lt(R.evalQ(env, " ++ ls ++ "), R.evalQ(env, " ++ rs ++ "), " ++ QLt.pf(h) ++ ")"}},
        _ => None{})
    case _: None{}

def fold_factors_pos(fs: List<&2, Solver.IneqRef>, +lts: List<&2, QLtHyp>) -> Maybe<&2, Pair2<String, String>>:
  match fs:
    case Nil{}: None{}
    case Con{r, Nil{}}: factor_pos(r, lts)
    case Con{r, Con{r2, rt}}:
      on_maybe(Pair2<String, String>, Maybe<&2, Pair2<String, String>>, factor_pos(r, lts),
        +p1 => on_maybe(Pair2<String, String>, Maybe<&2, Pair2<String, String>>, fold_factors_pos(Con{r2, rt}, lts),
          +p2 =>
            +e1 = Pair2.fst(String, String, p1)
            +pf1 = Pair2.snd(String, String, p1)
            +e2 = Pair2.fst(String, String, p2)
            +pf2 = Pair2.snd(String, String, p2)
            Some{Pair2{"R.QMul{" ++ e1 ++ ", " ++ e2 ++ "}", "B.Q.pos_mul_pos(R.evalQ(env, " ++ e1 ++ "), R.evalQ(env, " ++ e2 ++ "), " ++ pf1 ++ ", " ++ pf2 ++ ")"}},
          _ => None{}),
        _ => None{})

def emit_prods_as_le(pts: List<&2, Solver.ProdTerm>, +les: List<&2, QLeHyp>, +lts: List<&2, QLtHyp>, +skip_idx: Maybe<&2, Nat>, +cur_idx: Nat) -> Maybe<&2, List<&2, String>>:
  match pts:
    case Nil{}: Some{Nil{}}
    case Con{Solver.ProdTerm{+w, fs, _}, rest}:
      on_maybe(List<&2, String>, Maybe<&2, List<&2, String>>, emit_prods_as_le(rest, les, lts, skip_idx, 1n+cur_idx),
        +tail =>
          if_b(Maybe<&2, List<&2, String>>, Bool.or(is_skip_idx(skip_idx, cur_idx), Solver.Rat.is_zero(w)),
            _ => Some{tail},
            _ => on_maybe(Pair2<String, String>, Maybe<&2, List<&2, String>>, fold_factors_nonneg(fs, les, lts),
              +pr =>
                +pe = Pair2.fst(String, String, pr)
                +ppf = Pair2.snd(String, String, pr)
                +wb = Solver.Rat.show_bend(w)
                Some{Con{"R.LeHyp{R.QC{" ++ wb ++ "}, " ++ emit_rat_nonneg_pf(w) ++ ", R.QC{B.Q.zero()}, " ++ pe ++ ", " ++ ppf ++ "}", tail}},
              _ => None{})),
        _ => None{})

def emit_farkas_le_cert(
  +st: LowerState,
  +eqs: List<&2, QEqHyp>,
  +les: List<&2, QLeHyp>,
  +lts: List<&2, QLtHyp>,
  +lhs: Solver.SExpr,
  +rhs: Solver.SExpr,
  +cert: Solver.Cert
) -> Maybe<&2, String>:
  LowerState{+atoms, _, _, _} = st
  Solver.Cert{+k0, +eq_cofs, +le_ws, +lt_ws, _, +prods, +auto_sqs} = cert
  on_maybe(List<&2, String>, Maybe<&2, String>, emit_prods_as_le(prods, les, lts, None{}, 0n),
    +prod_ls =>
      +ls1 = emit_le_ws_hyps(les, le_ws)
      +ls2 = emit_lt_ws_as_le_hyps(lts, lt_ws, None{}, 0n)
      +ls3 = emit_auto_sqs_as_le(auto_sqs)
      +all_ls = List.append(&2, String, ls1, List.append(&2, String, ls2, List.append(&2, String, prod_ls, ls3)))
      +all_es = emit_eq_hyps_list(eqs, eq_cofs)
      +env_s = atoms_to_qenv(atoms)
      +k0_s = Solver.Rat.show_bend(k0)
      +hk0_s = emit_rat_nonneg_pf(k0)
      Some{
        "+env = {" ++ env_s ++ " : R.QEnv()}\n"
        ++ "+ls = {" ++ emit_list_con(all_ls) ++ " : List<&2, R.LeHyp<env>>}\n"
        ++ "+es = {" ++ emit_list_con(all_es) ++ " : List<&2, R.EqHyp<env>>}\n"
        ++ "R.Ring.q_le_farkas(env, " ++ sexpr_to_qexpr(lhs) ++ ", " ++ sexpr_to_qexpr(rhs) ++ ", " ++ k0_s ++ ", " ++ hk0_s ++ ", ls, es, Nil{}, {==})"
      },
    _ => None{})

# Pick the strict witness `lt : R.LtHyp<env>` out of a strict `Solver.Cert`!
type StrictPick is Data:
  PickConst{k0: Solver.Rat}
  PickLt{idx: Nat, w: Solver.Rat}
  PickProd{idx: Nat, w: Solver.Rat, fs: List<&2, Solver.IneqRef>}

def find_pos_rat_idx(ws: List<&2, Solver.Rat>, +idx: Nat) -> Maybe<&2, Pair2<Nat, Solver.Rat>>:
  match ws:
    case Nil{}: None{}
    case Con{+w, rest}:
      if_b(Maybe<&2, Pair2<Nat, Solver.Rat>>, Solver.Rat.is_pos(w),
        _ => Some{Pair2{idx, w}},
        _ => find_pos_rat_idx(rest, 1n+idx))

def find_strict_prod(pts: List<&2, Solver.ProdTerm>, +idx: Nat) -> Maybe<&2, Triple2<Nat, Solver.Rat, List<&2, Solver.IneqRef>>>:
  match pts:
    case Nil{}: None{}
    case Con{Solver.ProdTerm{+w, fs, +st}, rest}:
      if_b(Maybe<&2, Triple2<Nat, Solver.Rat, List<&2, Solver.IneqRef>>>, Bool.and(st, Solver.Rat.is_pos(w)),
        _ => Some{Triple2{idx, w, fs}},
        _ => find_strict_prod(rest, 1n+idx))

def pick_strict_source(+cert: Solver.Cert) -> Maybe<&2, StrictPick>:
  Solver.Cert{+k0, _, _, +lt_ws, _, +prods, _} = cert
  if_b(Maybe<&2, StrictPick>, Solver.Rat.is_pos(k0),
    _ => Some{PickConst{k0}},
    _ => on_maybe(Pair2<Nat, Solver.Rat>, Maybe<&2, StrictPick>, find_pos_rat_idx(lt_ws, 0n),
      +pr => Some{PickLt{Pair2.fst(Nat, Solver.Rat, pr), Pair2.snd(Nat, Solver.Rat, pr)}},
      _ => on_maybe(Triple2<Nat, Solver.Rat, List<&2, Solver.IneqRef>>, Maybe<&2, StrictPick>, find_strict_prod(prods, 0n),
        +tr => Some{PickProd{Triple2.a(Nat, Solver.Rat, List<&2, Solver.IneqRef>, tr),
                             Triple2.b(Nat, Solver.Rat, List<&2, Solver.IneqRef>, tr),
                             Triple2.c(Nat, Solver.Rat, List<&2, Solver.IneqRef>, tr)}},
        _ => None{})))

def build_strict_lt(pick: StrictPick, +lts: List<&2, QLtHyp>) -> Maybe<&2, Triple2<String, Maybe<&2, Nat>, Maybe<&2, Nat>>>:
  match pick:
    case PickConst{+c}:
      Some{Triple2{"R.LtHyp.const(env, " ++ Solver.Rat.show_bend(c) ++ ", " ++ emit_rat_pos_pf(c) ++ ")", None{}, None{}}}
    case PickLt{+idx, +w}:
      on_maybe(QLtHyp, Maybe<&2, Triple2<String, Maybe<&2, Nat>, Maybe<&2, Nat>>>, List.get(&2, QLtHyp, lts, idx),
        +h =>
          +wb = Solver.Rat.show_bend(w)
          Some{Triple2{"R.LtHyp{R.QC{" ++ wb ++ "}, " ++ emit_rat_pos_pf(w) ++ ", " ++ sexpr_to_qexpr(QLt.lhs(h)) ++ ", " ++ sexpr_to_qexpr(QLt.rhs(h)) ++ ", " ++ QLt.pf(h) ++ "}", Some{idx}, None{}}},
        _ => None{})
    case PickProd{+idx, +w, fs}:
      on_maybe(Pair2<String, String>, Maybe<&2, Triple2<String, Maybe<&2, Nat>, Maybe<&2, Nat>>>, fold_factors_pos(fs, lts),
        +pr =>
          +pe = Pair2.fst(String, String, pr)
          +ppf = Pair2.snd(String, String, pr)
          +wb = Solver.Rat.show_bend(w)
          Some{Triple2{"R.LtHyp{R.QC{" ++ wb ++ "}, " ++ emit_rat_pos_pf(w) ++ ", R.QC{B.Q.zero()}, " ++ pe ++ ", " ++ ppf ++ "}", None{}, Some{idx}}},
        _ => None{})

def pick_k0_rem(pick: StrictPick, k0: Solver.Rat) -> Solver.Rat:
  match pick:
    case PickConst{_}: Solver.Rat.zero()
    case _: k0

def emit_strict_cert_common(
  +st: LowerState,
  +eqs: List<&2, QEqHyp>,
  +les: List<&2, QLeHyp>,
  +lts: List<&2, QLtHyp>,
  +cert: Solver.Cert,
  +is_refute: Bool,
  +lhs: Solver.SExpr,
  +rhs: Solver.SExpr
) -> Maybe<&2, String>:
  LowerState{+atoms, _, _, _} = st
  Solver.Cert{+k0, +eq_cofs, +le_ws, +lt_ws, _, +prods, +auto_sqs} = cert
  on_maybe(StrictPick, Maybe<&2, String>, pick_strict_source(cert),
    +pick =>
      on_maybe(Triple2<String, Maybe<&2, Nat>, Maybe<&2, Nat>>, Maybe<&2, String>, build_strict_lt(pick, lts),
        +tr =>
          +lt_term = Triple2.a(String, Maybe<&2, Nat>, Maybe<&2, Nat>, tr)
          +skip_lt = Triple2.b(String, Maybe<&2, Nat>, Maybe<&2, Nat>, tr)
          +skip_prod = Triple2.c(String, Maybe<&2, Nat>, Maybe<&2, Nat>, tr)
          +k0_rem = pick_k0_rem(pick, k0)
          on_maybe(List<&2, String>, Maybe<&2, String>, emit_prods_as_le(prods, les, lts, skip_prod, 0n),
            +prod_ls =>
              +ls1 = emit_le_ws_hyps(les, le_ws)
              +ls2 = emit_lt_ws_as_le_hyps(lts, lt_ws, skip_lt, 0n)
              +ls3 = emit_auto_sqs_as_le(auto_sqs)
              +all_ls = List.append(&2, String, ls1, List.append(&2, String, ls2, List.append(&2, String, prod_ls, ls3)))
              +all_es = emit_eq_hyps_list(eqs, eq_cofs)
              +env_s = atoms_to_qenv(atoms)
              +k0_s = Solver.Rat.show_bend(k0_rem)
              +hk0_s = emit_rat_nonneg_pf(k0_rem)
              +call = if_b(String, is_refute,
                        _ => "R.Ring.q_refute(env, lt_h, " ++ k0_s ++ ", " ++ hk0_s ++ ", ls, es, Nil{}, {==})",
                        _ => "R.Ring.q_lt_farkas(env, " ++ sexpr_to_qexpr(lhs) ++ ", " ++ sexpr_to_qexpr(rhs) ++ ", lt_h, " ++ k0_s ++ ", " ++ hk0_s ++ ", ls, es, Nil{}, {==})")
              Some{
                "+env = {" ++ env_s ++ " : R.QEnv()}\n"
                ++ "+lt_h = {" ++ lt_term ++ " : R.LtHyp<env>}\n"
                ++ "+ls = {" ++ emit_list_con(all_ls) ++ " : List<&2, R.LeHyp<env>>}\n"
                ++ "+es = {" ++ emit_list_con(all_es) ++ " : List<&2, R.EqHyp<env>>}\n"
                ++ call
              },
            _ => None{}),
        _ => None{}),
    _ => None{})

# Ground constant checks for Strategy 2!
def spoly_const_rat(p: List<&2, Solver.STerm>) -> Maybe<&2, Solver.Rat>:
  match p:
    case Nil{}: Some{Solver.Rat.zero()}
    case Con{Solver.STerm{c, Nil{}}, Nil{}}: Some{c}
    case _: None{}

def sexpr_const_rat(e: Solver.SExpr) -> Maybe<&2, Solver.Rat>:
  spoly_const_rat(Solver.SPoly.norm(e))

def opt_rat_eq(a: Maybe<&2, Solver.Rat>, b: Maybe<&2, Solver.Rat>) -> Bool:
  match a b:
    case Some{rl} Some{rr}: Solver.Rat.is_eq(rl, rr)
    case _ _: False{}

def opt_rat_le(a: Maybe<&2, Solver.Rat>, b: Maybe<&2, Solver.Rat>) -> Bool:
  match a b:
    case Some{rl} Some{rr}: Solver.Rat.is_le(rl, rr)
    case _ _: False{}

def opt_rat_lt(a: Maybe<&2, Solver.Rat>, b: Maybe<&2, Solver.Rat>) -> Bool:
  match a b:
    case Some{rl} Some{rr}: Solver.Rat.is_lt(rl, rr)
    case _ _: False{}

def try_ground_q_eq(+ctx: EmitCtx, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_q(ctx, LowerState.empty(), l)
  +p2 = lower_q(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
  +ground = List.is_empty(&2, AtomEntry, LS.atoms(Pair2.snd(Solver.SExpr, LowerState, p2)))
  if_b(Maybe<&2, String>, Bool.and(ground, opt_rat_eq(sexpr_const_rat(Pair2.fst(Solver.SExpr, LowerState, p1)), sexpr_const_rat(Pair2.fst(Solver.SExpr, LowerState, p2)))), _ => Some{"{==}"}, _ => None{})

def try_ground_q_le(+ctx: EmitCtx, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_q(ctx, LowerState.empty(), l)
  +p2 = lower_q(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
  +ground = List.is_empty(&2, AtomEntry, LS.atoms(Pair2.snd(Solver.SExpr, LowerState, p2)))
  if_b(Maybe<&2, String>, Bool.and(ground, opt_rat_le(sexpr_const_rat(Pair2.fst(Solver.SExpr, LowerState, p1)), sexpr_const_rat(Pair2.fst(Solver.SExpr, LowerState, p2)))),
    _ => Some{"B.Q.le_of_dec(" ++ emit_expr(ctx, l, "Q") ++ ", " ++ emit_expr(ctx, r, "Q") ++ ", {==})"},
    _ => None{})

def try_ground_q_lt(+ctx: EmitCtx, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_q(ctx, LowerState.empty(), l)
  +p2 = lower_q(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
  +ground = List.is_empty(&2, AtomEntry, LS.atoms(Pair2.snd(Solver.SExpr, LowerState, p2)))
  if_b(Maybe<&2, String>, Bool.and(ground, opt_rat_lt(sexpr_const_rat(Pair2.fst(Solver.SExpr, LowerState, p1)), sexpr_const_rat(Pair2.fst(Solver.SExpr, LowerState, p2)))),
    _ => Some{"B.Q.lt_of_dec(" ++ emit_expr(ctx, l, "Q") ++ ", " ++ emit_expr(ctx, r, "Q") ++ ", {==})"},
    _ => None{})

def try_ground_posq_eq(+ctx: EmitCtx, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_posq(ctx, LowerState.empty(), l)
  +p2 = lower_posq(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
  +ground = List.is_empty(&2, AtomEntry, LS.atoms(Pair2.snd(Solver.SExpr, LowerState, p2)))
  if_b(Maybe<&2, String>, Bool.and(ground, opt_rat_eq(sexpr_const_rat(Pair2.fst(Solver.SExpr, LowerState, p1)), sexpr_const_rat(Pair2.fst(Solver.SExpr, LowerState, p2)))), _ => Some{"{==}"}, _ => None{})

def try_ground_posq_le(+ctx: EmitCtx, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_posq(ctx, LowerState.empty(), l)
  +p2 = lower_posq(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
  +ground = List.is_empty(&2, AtomEntry, LS.atoms(Pair2.snd(Solver.SExpr, LowerState, p2)))
  if_b(Maybe<&2, String>, Bool.and(ground, opt_rat_le(sexpr_const_rat(Pair2.fst(Solver.SExpr, LowerState, p1)), sexpr_const_rat(Pair2.fst(Solver.SExpr, LowerState, p2)))),
    _ => Some{"B.PosQ.le_of_dec(" ++ emit_expr(ctx, l, "PosQ") ++ ", " ++ emit_expr(ctx, r, "PosQ") ++ ", {==})"},
    _ => None{})

def try_ground_hq_eq(+ctx: EmitCtx, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_h(ctx, LowerState.empty(), l)
  +hl = Pair2.fst(H4, LowerState, p1)
  +p2 = lower_h(ctx, Pair2.snd(H4, LowerState, p1), r)
  +hr = Pair2.fst(H4, LowerState, p2)
  +ground = List.is_empty(&2, AtomEntry, LS.atoms(Pair2.snd(H4, LowerState, p2)))
  +ok_w = opt_rat_eq(sexpr_const_rat(H4.get_w(hl)), sexpr_const_rat(H4.get_w(hr)))
  +ok_x = opt_rat_eq(sexpr_const_rat(H4.get_x(hl)), sexpr_const_rat(H4.get_x(hr)))
  +ok_y = opt_rat_eq(sexpr_const_rat(H4.get_y(hl)), sexpr_const_rat(H4.get_y(hr)))
  +ok_z = opt_rat_eq(sexpr_const_rat(H4.get_z(hl)), sexpr_const_rat(H4.get_z(hr)))
  if_b(Maybe<&2, String>, Bool.and(ground, Bool.and(ok_w, Bool.and(ok_x, Bool.and(ok_y, ok_z)))),
    _ => Some{"B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}"},
    _ => None{})

# Top-level algebraic solvers for Strategies 3, 4, 5, 6!
def solve_q_eq_reflective(+ctx: EmitCtx, +hyps: List<&2, Hyp>, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_q(ctx, LowerState.empty(), l)
  +sl = Pair2.fst(Solver.SExpr, LowerState, p1)
  +p2 = lower_q(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
  +sr = Pair2.fst(Solver.SExpr, LowerState, p2)
  +fin = finalize_lowered(lower_all_hyps(hyps, ctx, LoweredHyps{Pair2.snd(Solver.SExpr, LowerState, p2), Nil{}, Nil{}, Nil{}}))
  emit_q_eq_from_lowered(LH.st(fin), LH.eqs(fin), sl, sr)

def solve_hq_eq_reflective(+ctx: EmitCtx, +hyps: List<&2, Hyp>, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_h(ctx, LowerState.empty(), l)
  +hl = Pair2.fst(H4, LowerState, p1)
  +p2 = lower_h(ctx, Pair2.snd(H4, LowerState, p1), r)
  +hr = Pair2.fst(H4, LowerState, p2)
  +fin = finalize_lowered(lower_all_hyps(hyps, ctx, LoweredHyps{Pair2.snd(H4, LowerState, p2), Nil{}, Nil{}, Nil{}}))
  +st3 = LH.st(fin)
  +eqs = LH.eqs(fin)
  on_maybe(String, Maybe<&2, String>, emit_q_eq_from_lowered(st3, eqs, H4.get_w(hl), H4.get_w(hr)),
    +pw => on_maybe(String, Maybe<&2, String>, emit_q_eq_from_lowered(st3, eqs, H4.get_x(hl), H4.get_x(hr)),
      +px => on_maybe(String, Maybe<&2, String>, emit_q_eq_from_lowered(st3, eqs, H4.get_y(hl), H4.get_y(hr)),
        +py => on_maybe(String, Maybe<&2, String>, emit_q_eq_from_lowered(st3, eqs, H4.get_z(hl), H4.get_z(hr)),
          +pz => Some{"B.AndIntro{" ++ pw ++ ", B.AndIntro{" ++ px ++ ", B.AndIntro{" ++ py ++ ", " ++ pz ++ "}}}"},
          _ => None{}),
        _ => None{}),
      _ => None{}),
    _ => None{})

def solve_q_le_reflective(+ctx: EmitCtx, +hyps: List<&2, Hyp>, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_q(ctx, LowerState.empty(), l)
  +sl = Pair2.fst(Solver.SExpr, LowerState, p1)
  +p2 = lower_q(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
  +sr = Pair2.fst(Solver.SExpr, LowerState, p2)
  +fin = finalize_lowered(lower_all_hyps(hyps, ctx, LoweredHyps{Pair2.snd(Solver.SExpr, LowerState, p2), Nil{}, Nil{}, Nil{}}))
  +st3 = LH.st(fin)
  +eqs = LH.eqs(fin)
  +les = LH.les(fin)
  +lts = LH.lts(fin)
  +target = Solver.SPoly.norm(Solver.SSub{sr, sl})
  +mc = Solver.solve_le_farkas(target, eq_hyps_to_polys(eqs), le_hyps_to_polys(les), lt_hyps_to_polys(lts), Nil{})
  on_maybe(Solver.Cert, Maybe<&2, String>, mc,
    +cert => emit_farkas_le_cert(st3, eqs, les, lts, sl, sr, cert),
    _ => None{})

def solve_q_lt_reflective(+ctx: EmitCtx, +hyps: List<&2, Hyp>, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_q(ctx, LowerState.empty(), l)
  +sl = Pair2.fst(Solver.SExpr, LowerState, p1)
  +p2 = lower_q(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
  +sr = Pair2.fst(Solver.SExpr, LowerState, p2)
  +fin = finalize_lowered(lower_all_hyps(hyps, ctx, LoweredHyps{Pair2.snd(Solver.SExpr, LowerState, p2), Nil{}, Nil{}, Nil{}}))
  +st3 = LH.st(fin)
  +eqs = LH.eqs(fin)
  +les = LH.les(fin)
  +lts = LH.lts(fin)
  +target = Solver.SPoly.norm(Solver.SSub{sr, sl})
  +mc = Solver.solve_lt_farkas(target, eq_hyps_to_polys(eqs), le_hyps_to_polys(les), lt_hyps_to_polys(lts), Nil{})
  on_maybe(Solver.Cert, Maybe<&2, String>, mc,
    +cert => emit_strict_cert_common(st3, eqs, les, lts, cert, False{}, sl, sr),
    _ => None{})

def solve_refute_reflective(+ctx: EmitCtx, +hyps: List<&2, Hyp>) -> Maybe<&2, String>:
  +fin = finalize_lowered(lower_all_hyps(hyps, ctx, LoweredHyps{LowerState.empty(), Nil{}, Nil{}, Nil{}}))
  +st3 = LH.st(fin)
  +eqs = LH.eqs(fin)
  +les = LH.les(fin)
  +lts = LH.lts(fin)
  +mc = Solver.solve_refute(eq_hyps_to_polys(eqs), le_hyps_to_polys(les), lt_hyps_to_polys(lts), Nil{})
  on_maybe(Solver.Cert, Maybe<&2, String>, mc,
    +cert => emit_strict_cert_common(st3, eqs, les, lts, cert, True{}, Solver.SC{Solver.Rat.zero()}, Solver.SC{Solver.Rat.zero()}),
    _ => None{})

# Strategy 6: `PosQ.eq` & `PosQ.le` bridged into Strategies 3 & 5!
def solve_posq_eq_bridge(+ctx: EmitCtx, +hyps: List<&2, Hyp>, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_posq(ctx, LowerState.empty(), l)
  +sl = Pair2.fst(Solver.SExpr, LowerState, p1)
  +p2 = lower_posq(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
  +sr = Pair2.fst(Solver.SExpr, LowerState, p2)
  +fin = finalize_lowered(lower_all_hyps(hyps, ctx, LoweredHyps{Pair2.snd(Solver.SExpr, LowerState, p2), Nil{}, Nil{}, Nil{}}))
  on_maybe(String, Maybe<&2, String>, emit_q_eq_from_lowered(LH.st(fin), LH.eqs(fin), sl, sr),
    +qpf =>
      +ls = emit_expr(ctx, l, "PosQ")
      +rs = emit_expr(ctx, r, "PosQ")
      Some{"B.PosQ.eq_of_q_eq(" ++ ls ++ ", " ++ rs ++ ", (\n" ++ indent_block(qpf, "  ") ++ "\n))"},
    _ => None{})

def solve_posq_le_bridge(+ctx: EmitCtx, +hyps: List<&2, Hyp>, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  +p1 = lower_posq(ctx, LowerState.empty(), l)
  +sl = Pair2.fst(Solver.SExpr, LowerState, p1)
  +p2 = lower_posq(ctx, Pair2.snd(Solver.SExpr, LowerState, p1), r)
  +sr = Pair2.fst(Solver.SExpr, LowerState, p2)
  +fin = finalize_lowered(lower_all_hyps(hyps, ctx, LoweredHyps{Pair2.snd(Solver.SExpr, LowerState, p2), Nil{}, Nil{}, Nil{}}))
  +st3 = LH.st(fin)
  +eqs = LH.eqs(fin)
  +les = LH.les(fin)
  +lts = LH.lts(fin)
  +target = Solver.SPoly.norm(Solver.SSub{sr, sl})
  +mc = Solver.solve_le_farkas(target, eq_hyps_to_polys(eqs), le_hyps_to_polys(les), lt_hyps_to_polys(lts), Nil{})
  on_maybe(Solver.Cert, Maybe<&2, String>, mc,
    +cert => on_maybe(String, Maybe<&2, String>, emit_farkas_le_cert(st3, eqs, les, lts, sl, sr, cert),
      +qpf =>
        +ls = emit_expr(ctx, l, "PosQ")
        +rs = emit_expr(ctx, r, "PosQ")
        Some{"B.PosQ.le_of_q_le(" ++ ls ++ ", " ++ rs ++ ", (\n" ++ indent_block(qpf, "  ") ++ "\n))"},
      _ => None{}),
    _ => None{})

# ----------------------------------------------------------------------------
# 6. Direct Hypothesis Match, Nat/Bool Decision, Logic Closure,
#    Symmetry/Transitivity, Reflexivity & Backward Chaining
# ----------------------------------------------------------------------------

def bool_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}: True{}
    case False{} False{}: True{}
    case _ _: False{}

def nat_pow(+base: Nat, exp: Nat) -> Nat:
  match exp:
    case 0n: 1n
    case 1n+p: Nat.mul(base, nat_pow(base, p))

def eval_ground_nat(+fuel: Nat, e: Ast.Expr) -> Maybe<&2, Nat>:
  match fuel:
    case 0n: None{}
    case 1n+f:
      match e:
        case Ast.ENum{v}: parse_nat_str(v)
        case Ast.EVar{+n}:
          if_b(Maybe<&2, Nat>, Bool.or(String.eq(n, "Zero"), String.eq(n, ".zero")),
            _ => Some{0n}, _ => None{})
        case Ast.EBin{+op, +l, +r}:
          on_maybe(Nat, Maybe<&2, Nat>, eval_ground_nat(f, l),
            +nl => on_maybe(Nat, Maybe<&2, Nat>, eval_ground_nat(f, r),
              +nr =>
                if_b(Maybe<&2, Nat>, String.eq(op, "+"), _ => Some{Nat.add(nl, nr)}, _ =>
                if_b(Maybe<&2, Nat>, String.eq(op, "-"), _ => Some{Nat.sub(nl, nr)}, _ =>
                if_b(Maybe<&2, Nat>, String.eq(op, "*"), _ => Some{Nat.mul(nl, nr)}, _ =>
                if_b(Maybe<&2, Nat>, Bool.and(String.eq(op, "^"), Nat.is_le(nr, 12n)),
                  _ => Some{nat_pow(nl, nr)},
                  _ => None{})))),
              _ => None{}),
            _ => None{})
        case Ast.EApp{Ast.EVar{+fn}, +args}:
          match args:
            case Con{+a, Nil{}}:
              on_maybe(Nat, Maybe<&2, Nat>, eval_ground_nat(f, a),
                +na =>
                  if_b(Maybe<&2, Nat>, Bool.or(String.eq(fn, "Succ"), String.eq(fn, ".succ")),
                    _ => Some{1n+na},
                    _ => if_b(Maybe<&2, Nat>, String.eq(fn, "nat_pred"),
                      _ => Some{Nat.sub(na, 1n)},
                      _ => None{})),
                _ => None{})
            case Con{+a, Con{+b, Nil{}}}:
              on_maybe(Nat, Maybe<&2, Nat>, eval_ground_nat(f, a),
                +na => on_maybe(Nat, Maybe<&2, Nat>, eval_ground_nat(f, b),
                  +nb =>
                    if_b(Maybe<&2, Nat>, String.eq(fn, "Nat.add"), _ => Some{Nat.add(na, nb)}, _ =>
                    if_b(Maybe<&2, Nat>, Bool.or(String.eq(fn, "Nat.mul"), String.eq(fn, "nat_mul")), _ => Some{Nat.mul(na, nb)}, _ =>
                    if_b(Maybe<&2, Nat>, Bool.or(String.eq(fn, "Nat.sub"), String.eq(fn, "nat_sub")), _ => Some{Nat.sub(na, nb)}, _ =>
                    None{}))),
                  _ => None{}),
                _ => None{})
            case _: None{}
        case _: None{}

def eval_ground_bool(+fuel: Nat, e: Ast.Expr) -> Maybe<&2, Bool>:
  match fuel:
    case 0n: None{}
    case 1n+f:
      match e:
        case Ast.EVar{+n}:
          if_b(Maybe<&2, Bool>, String.eq(n, "True"), _ => Some{True{}}, _ =>
          if_b(Maybe<&2, Bool>, String.eq(n, "False"), _ => Some{False{}}, _ =>
          None{}))
        case Ast.EApp{Ast.EVar{+fn}, +args}:
          match args:
            case Con{+a, Nil{}}:
              if_b(Maybe<&2, Bool>, Bool.or(String.eq(fn, "Bool.not"), String.eq(fn, "not")),
                _ => Maybe.map(&2, Bool, Bool, b => Bool.not(b), eval_ground_bool(f, a)),
                _ => None{})
            case Con{+a, Con{+b, Nil{}}}:
              if_b(Maybe<&2, Bool>, String.eq(fn, "Bool.and"),
                _ => on_maybe(Bool, Maybe<&2, Bool>, eval_ground_bool(f, a),
                  +ba => Maybe.map(&2, Bool, Bool, bb => Bool.and(ba, bb), eval_ground_bool(f, b)),
                  _ => None{}),
                _ => if_b(Maybe<&2, Bool>, String.eq(fn, "Bool.or"),
                  _ => on_maybe(Bool, Maybe<&2, Bool>, eval_ground_bool(f, a),
                    +ba => Maybe.map(&2, Bool, Bool, bb => Bool.or(ba, bb), eval_ground_bool(f, b)),
                    _ => None{}),
                  _ => if_b(Maybe<&2, Bool>, Bool.or(String.eq(fn, "Nat.is_eq"), String.eq(fn, "nat_eq_bool")),
                    _ => on_maybe(Nat, Maybe<&2, Bool>, eval_ground_nat(f, a),
                      +na => Maybe.map(&2, Nat, Bool, nb => Nat.is_eq(na, nb), eval_ground_nat(f, b)),
                      _ => None{}),
                    _ => if_b(Maybe<&2, Bool>, Bool.or(String.eq(fn, "Nat.is_le"), String.eq(fn, "nat_le_bool")),
                      _ => on_maybe(Nat, Maybe<&2, Bool>, eval_ground_nat(f, a),
                        +na => Maybe.map(&2, Nat, Bool, nb => Nat.is_le(na, nb), eval_ground_nat(f, b)),
                        _ => None{}),
                      _ => None{}))))
            case _: None{}
        case _: None{}

def try_ground_nat_eq(+l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  on_maybe(Nat, Maybe<&2, String>, eval_ground_nat(64n, l),
    +nl => on_maybe(Nat, Maybe<&2, String>, eval_ground_nat(64n, r),
      +nr => if_b(Maybe<&2, String>, Nat.is_eq(nl, nr), _ => Some{"{==}"}, _ => None{}),
      _ => None{}),
    _ => None{})

def try_ground_bool_eq(+l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  on_maybe(Bool, Maybe<&2, String>, eval_ground_bool(64n, l),
    +bl => on_maybe(Bool, Maybe<&2, String>, eval_ground_bool(64n, r),
      +br => if_b(Maybe<&2, String>, bool_eq(bl, br), _ => Some{"{==}"}, _ => None{}),
      _ => None{}),
    _ => None{})

def try_ground_nat_le(+l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  on_maybe(Nat, Maybe<&2, String>, eval_ground_nat(64n, l),
    +nl => on_maybe(Nat, Maybe<&2, String>, eval_ground_nat(64n, r),
      +nr =>
        if_b(Maybe<&2, String>, Nat.is_le(nl, nr),
          _ => Some{"B.ExIntro{" ++ Nat.show(Nat.sub(nr, nl)) ++ "n, {==}}"},
          _ => None{}),
      _ => None{}),
    _ => None{})

def try_ground_nat_lt(+l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  on_maybe(Nat, Maybe<&2, String>, eval_ground_nat(64n, l),
    +nl => on_maybe(Nat, Maybe<&2, String>, eval_ground_nat(64n, r),
      +nr =>
        if_b(Maybe<&2, String>, Nat.is_lt(nl, nr),
          _ => Some{"B.ExIntro{" ++ Nat.show(Nat.sub(nr, 1n+nl)) ++ "n, {==}}"},
          _ => None{}),
      _ => None{}),
    _ => None{})

def is_succ_of(+base: Ast.Expr, e: Ast.Expr) -> Bool:
  match e:
    case Ast.EApp{Ast.EVar{+fn}, Con{a, Nil{}}}:
      Bool.and(Bool.or(String.eq(fn, "Succ"), String.eq(fn, ".succ")), expr_eq(a, base))
    case Ast.EBin{+op, +l, +r}:
      if_b(Bool, String.eq(op, "+"),
        _ => Bool.or(Bool.and(expr_eq(l, base), Maybe.default(&2, Bool, Maybe.map(&2, Nat, Bool, n => Nat.is_eq(n, 1n), eval_ground_nat(16n, r)), False{})),
                     Bool.and(expr_eq(r, base), Maybe.default(&2, Bool, Maybe.map(&2, Nat, Bool, n => Nat.is_eq(n, 1n), eval_ground_nat(16n, l)), False{}))),
        _ => False{})
    case _: False{}

def is_add_l_one(+base: Ast.Expr, e: Ast.Expr) -> Bool:
  match e:
    case Ast.EBin{"+", rl, _}: expr_eq(rl, base)
    case _: False{}

def extract_succ_arg(e: Ast.Expr) -> Maybe<&2, Ast.Expr>:
  match e:
    case Ast.EApp{Ast.EVar{+fn}, Con{a, Nil{}}}:
      if_b(Maybe<&2, Ast.Expr>, Bool.or(String.eq(fn, "Succ"), String.eq(fn, ".succ")),
        _ => Some{a}, _ => None{})
    case _: None{}

def try_symbolic_nat_le(+ctx: EmitCtx, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  on_maybe(String, Maybe<&2, String>, try_ground_nat_le(l, r),
    +p => Some{p},
    _ =>
      if_b(Maybe<&2, String>, expr_eq(l, r),
        _ => Some{"KN.nat_le_refl(" ++ emit_expr(ctx, l, "Nat") ++ ")"},
        _ => if_b(Maybe<&2, String>, Maybe.default(&2, Bool, Maybe.map(&2, Nat, Bool, n => Nat.is_eq(n, 0n), eval_ground_nat(16n, l)), False{}),
          _ => Some{"B.ExIntro{" ++ emit_expr(ctx, r, "Nat") ++ ", {==}}"},
          _ => if_b(Maybe<&2, String>, is_succ_of(l, r),
            _ =>
              +ls = emit_expr(ctx, l, "Nat")
              if_b(Maybe<&2, String>, is_add_l_one(l, r),
                _ => Some{"B.ExIntro{1n, {==}}"},
                _ => Some{"KN.nat_le_succ_r(" ++ ls ++ ", " ++ ls ++ ", KN.nat_le_refl(" ++ ls ++ "))"}),
            _ => None{}))))

def try_symbolic_nat_lt(+ctx: EmitCtx, +l: Ast.Expr, +r: Ast.Expr) -> Maybe<&2, String>:
  on_maybe(String, Maybe<&2, String>, try_ground_nat_lt(l, r),
    +p => Some{p},
    _ => on_maybe(Ast.Expr, Maybe<&2, String>, extract_succ_arg(r),
      +a =>
        if_b(Maybe<&2, String>, Maybe.default(&2, Bool, Maybe.map(&2, Nat, Bool, n => Nat.is_eq(n, 0n), eval_ground_nat(16n, l)), False{}),
          _ => Some{"B.ExIntro{" ++ emit_expr(ctx, a, "Nat") ++ ", {==}}"},
          _ => if_b(Maybe<&2, String>, expr_eq(a, l),
            _ =>
              +ls = emit_expr(ctx, l, "Nat")
              Some{"KN.nat_lt_of_le_succ(" ++ ls ++ ", " ++ ls ++ ", KN.nat_le_refl(" ++ ls ++ "))"},
            _ => None{})),
      _ => None{}))

def is_prop_or_hyp_type_go(+fuel: Nat, +ctx: EmitCtx, ty: Ast.TypeExpr) -> Bool:
  match fuel:
    case 0n: False{}
    case 1n+f:
      EmitCtx{+env, _, +locals, _} = ctx
      match ty:
        case Ast.TName{+n}:
          if_b(Bool, Bool.or(String.eq(n, "Type"), Bool.or(String.eq(n, "Data"), String.eq(n, "Prop"))),
            _ => False{},
            _ => Bool.or(Env.is_law_field_type(env, Nil{}, Ast.TName{n}), is_local_type_var(locals, n)))
        case Ast.TApp{+h, +a}:
          if_b(Bool, Env.is_law_field_type(env, Nil{}, Ast.TApp{h, a}),
            _ => True{},
            _ => on_maybe(String, Bool, head_name_of_type(Ast.TApp{h, a}),
              +hn => is_local_type_var(locals, hn),
              _ => False{}))
        case Ast.TArrow{b, dom, +cod}:
          Bool.or(Env.is_law_field_type(env, Nil{}, Ast.TArrow{b, dom, cod}), is_prop_or_hyp_type_go(f, ctx, cod))
        case Ast.TForall{v, dom, +body}:
          Bool.or(Env.is_law_field_type(env, Nil{}, Ast.TForall{v, dom, body}), is_prop_or_hyp_type_go(f, ctx, body))
        case other:
          Env.is_law_field_type(env, Nil{}, other)

def is_prop_or_hyp_type(+ctx: EmitCtx, ty: Ast.TypeExpr) -> Bool:
  is_prop_or_hyp_type_go(32n, ctx, ty)

def try_find_hyp_exact(hyps: List<&2, Hyp>, +goal: Ast.TypeExpr) -> Maybe<&2, String>:
  match hyps:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, rest}:
      if_b(Maybe<&2, String>, Bool.and(Bool.not(String.starts_with(term, "QCALL|")),
                                       Bool.or(type_eq(ty, goal), type_eq(norm_prop(ty), norm_prop(goal)))),
        _ => Some{term},
        _ => try_find_hyp_exact(rest, goal))

def try_find_bot_hyp(hyps: List<&2, Hyp>) -> Maybe<&2, String>:
  match hyps:
    case Nil{}: None{}
    case Con{Hyp{+term, Ast.TBot{}}, rest}:
      if_b(Maybe<&2, String>, String.starts_with(term, "QCALL|"), _ => try_find_bot_hyp(rest), _ => Some{term})
    case Con{_, rest}:
      try_find_bot_hyp(rest)

def extract_nat_le_pair(+ctx: EmitCtx, ty: Ast.TypeExpr) -> Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>:
  EmitCtx{+env, _, +locals, _} = ctx
  match ty:
    case Ast.TLe{+l, +r}:
      if_b(Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>, String.eq(infer_eq_head_str(env, locals, l, r), "Nat"),
        _ => Some{Pair2{l, r}}, _ => None{})
    case Ast.TPred{+n, Con{a, Con{b, Nil{}}}}:
      if_b(Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>, Bool.or(String.eq(n, "NatLe"), String.eq(n, "Nat.le")),
        _ => Some{Pair2{a, b}}, _ => None{})
    case _: None{}

def extract_nat_lt_pair(+ctx: EmitCtx, ty: Ast.TypeExpr) -> Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>:
  EmitCtx{+env, _, +locals, _} = ctx
  match ty:
    case Ast.TLt{+l, +r}:
      if_b(Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>, String.eq(infer_eq_head_str(env, locals, l, r), "Nat"),
        _ => Some{Pair2{l, r}}, _ => None{})
    case Ast.TPred{+n, Con{a, Con{b, Nil{}}}}:
      if_b(Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>, Bool.or(String.eq(n, "NatLt"), String.eq(n, "Nat.lt")),
        _ => Some{Pair2{a, b}}, _ => None{})
    case _: None{}

def find_nat_le_hyp(hyps: List<&2, Hyp>, +ctx: EmitCtx, +want_l: Ast.Expr, +want_r: Ast.Expr) -> Maybe<&2, String>:
  match hyps:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, +rest}:
      if_b(Maybe<&2, String>, String.starts_with(term, "QCALL|"),
        _ => find_nat_le_hyp(rest, ctx, want_l, want_r),
        _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_nat_le_pair(ctx, norm_prop(ty)),
          +pr =>
            +hl = Pair2.fst(Ast.Expr, Ast.Expr, pr)
            +hr = Pair2.snd(Ast.Expr, Ast.Expr, pr)
            if_b(Maybe<&2, String>, Bool.and(expr_eq(hl, want_l), expr_eq(hr, want_r)),
              _ => Some{term},
              _ => find_nat_le_hyp(rest, ctx, want_l, want_r)),
          _ => find_nat_le_hyp(rest, ctx, want_l, want_r)))

def bool_contra_pair(bl: Bool, br: Bool, +term: String) -> Maybe<&2, String>:
  match bl br:
    case True{} False{}: Some{"B.Bool.true_ne_false(" ++ term ++ ")"}
    case False{} True{}: Some{"B.Bool.false_ne_true(" ++ term ++ ")"}
    case _ _: None{}

def try_nat_bool_eq_contra(+ctx: EmitCtx, +l: Ast.Expr, +r: Ast.Expr, +term: String) -> Maybe<&2, String>:
  EmitCtx{+env, _, +locals, _} = ctx
  +eh = infer_eq_head_str(env, locals, l, r)
  if_b(Maybe<&2, String>, String.eq(eh, "Bool"),
    _ => on_maybe(Bool, Maybe<&2, String>, eval_ground_bool(64n, l),
      +bl => on_maybe(Bool, Maybe<&2, String>, eval_ground_bool(64n, r),
        +br => bool_contra_pair(bl, br, term),
        _ => None{}),
      _ => None{}),
    _ => if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
      _ => on_maybe(Nat, Maybe<&2, String>, eval_ground_nat(64n, l),
        +nl => on_maybe(Nat, Maybe<&2, String>, eval_ground_nat(64n, r),
          +nr =>
            if_b(Maybe<&2, String>, Bool.not(Nat.is_eq(nl, nr)),
              _ => Some{"KN.nat_eq_bool_false_sound(" ++ emit_expr(ctx, l, "Nat") ++ ", " ++ emit_expr(ctx, r, "Nat") ++ ", {==}, " ++ term ++ ")"},
              _ => None{}),
          _ => None{}),
        _ => None{}),
      _ => None{}))

def try_nat_bool_contra_one(+ctx: EmitCtx, +ty: Ast.TypeExpr, +term: String, +all_hyps: List<&2, Hyp>) -> Maybe<&2, String>:
  match ty:
    case Ast.TEq{+l, +r}: try_nat_bool_eq_contra(ctx, l, r, term)
    case Ast.TPEq{+l, +r}: try_nat_bool_eq_contra(ctx, l, r, term)
    case _:
      on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_nat_lt_pair(ctx, ty),
        +pr =>
          +l = Pair2.fst(Ast.Expr, Ast.Expr, pr)
          +r = Pair2.snd(Ast.Expr, Ast.Expr, pr)
          if_b(Maybe<&2, String>, expr_eq(l, r),
            _ => Some{"KN.nat_lt_irrefl(" ++ emit_expr(ctx, l, "Nat") ++ ", " ++ term ++ ")"},
            _ => on_maybe(String, Maybe<&2, String>, find_nat_le_hyp(all_hyps, ctx, r, l),
              +hle => Some{"KN.nat_lt_not_le(" ++ emit_expr(ctx, l, "Nat") ++ ", " ++ emit_expr(ctx, r, "Nat") ++ ", " ++ term ++ ", " ++ hle ++ ")"},
              _ => on_maybe(String, Maybe<&2, String>, try_ground_nat_le(r, l),
                +gle => Some{"KN.nat_lt_not_le(" ++ emit_expr(ctx, l, "Nat") ++ ", " ++ emit_expr(ctx, r, "Nat") ++ ", " ++ term ++ ", " ++ gle ++ ")"},
                _ => None{}))),
        _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_nat_le_pair(ctx, ty),
          +pr =>
            +l = Pair2.fst(Ast.Expr, Ast.Expr, pr)
            +r = Pair2.snd(Ast.Expr, Ast.Expr, pr)
            on_maybe(String, Maybe<&2, String>, try_ground_nat_lt(r, l),
              +glt => Some{"KN.nat_lt_not_le(" ++ emit_expr(ctx, r, "Nat") ++ ", " ++ emit_expr(ctx, l, "Nat") ++ ", " ++ glt ++ ", " ++ term ++ ")"},
              _ => None{}),
          _ => None{}))

def try_direct_contradiction.one(+ctx: EmitCtx, ty: Ast.TypeExpr, +term: String, +all_hyps: List<&2, Hyp>) -> Maybe<&2, String>:
  match ty:
    case Ast.TBot{}: Some{term}
    case Ast.TNot{p}:
      on_maybe(String, Maybe<&2, String>, try_find_hyp_exact(all_hyps, p),
        +hp => Some{term ++ "(" ++ hp ++ ")"},
        _ => None{})
    case Ast.TArrow{_, dom, Ast.TBot{}}:
      on_maybe(String, Maybe<&2, String>, try_find_hyp_exact(all_hyps, dom),
        +hp => Some{term ++ "(" ++ hp ++ ")"},
        _ => None{})
    case +other:
      try_nat_bool_contra_one(ctx, norm_prop(other), term, all_hyps)

def try_direct_contradiction(+ctx: EmitCtx, scan: List<&2, Hyp>, +all_hyps: List<&2, Hyp>) -> Maybe<&2, String>:
  match scan:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, +rest}:
      if_b(Maybe<&2, String>, String.starts_with(term, "QCALL|"),
        _ => try_direct_contradiction(ctx, rest, all_hyps),
        _ => Maybe.or(&2, String, try_direct_contradiction.one(ctx, ty, term, all_hyps), try_direct_contradiction(ctx, rest, all_hyps)))

def extract_and_pair(ty: Ast.TypeExpr) -> Maybe<&2, Pair2<Ast.TypeExpr, Ast.TypeExpr>>:
  match ty:
    case Ast.TAnd{a, b}: Some{Pair2{a, b}}
    case _: None{}

# Forward Modus Ponens Saturation (up to 3 rounds, bounded & duplicate-free!)
def mp_step_one(+ctx: EmitCtx, +term: String, ty: Ast.TypeExpr, +all_hyps: List<&2, Hyp>, +acc: List<&2, Hyp>) -> List<&2, Hyp>:
  match ty:
    case Ast.TNot{+dom}:
      on_maybe(String, List<&2, Hyp>, try_find_hyp_exact(all_hyps, dom),
        +ha =>
          if_b(List<&2, Hyp>, Maybe.is_some(&2, String, try_find_bot_hyp(acc)),
            _ => acc,
            _ => Con{Hyp{term ++ "(" ++ ha ++ ")", Ast.TBot{}}, acc}),
        _ => acc)
    case Ast.TArrow{+b, +dom, +cod}:
      if_b(List<&2, Hyp>, Bool.not(String.is_empty(b)),
        _ => acc,
        _ => if_b(List<&2, Hyp>, Maybe.is_some(&2, String, try_find_hyp_exact(acc, cod)),
          _ => acc,
          _ => on_maybe(String, List<&2, Hyp>, try_find_hyp_exact(all_hyps, dom),
            +ha => add_hyp(ctx, term ++ "(" ++ ha ++ ")", cod, acc),
            _ => on_maybe(Pair2<Ast.TypeExpr, Ast.TypeExpr>, List<&2, Hyp>, extract_and_pair(dom),
              +pr => on_maybe(String, List<&2, Hyp>, try_find_hyp_exact(all_hyps, Pair2.fst(Ast.TypeExpr, Ast.TypeExpr, pr)),
                +ha => on_maybe(String, List<&2, Hyp>, try_find_hyp_exact(all_hyps, Pair2.snd(Ast.TypeExpr, Ast.TypeExpr, pr)),
                  +hb => add_hyp(ctx, term ++ "(B.AndIntro{" ++ ha ++ ", " ++ hb ++ "})", cod, acc),
                  _ => acc),
                _ => acc),
              _ => acc))))
    case _: acc

def mp_round(scan: List<&2, Hyp>, +ctx: EmitCtx, +all_hyps: List<&2, Hyp>, +acc: List<&2, Hyp>) -> List<&2, Hyp>:
  match scan:
    case Nil{}: acc
    case Con{Hyp{+term, +ty}, +rest}:
      if_b(List<&2, Hyp>, String.starts_with(term, "QCALL|"),
        _ => mp_round(rest, ctx, all_hyps, acc),
        _ => mp_round(rest, ctx, all_hyps, mp_step_one(ctx, term, ty, all_hyps, acc)))

def saturate_mp_go(rounds: Nat, +ctx: EmitCtx, +hyps: List<&2, Hyp>) -> List<&2, Hyp>:
  match rounds:
    case 0n: hyps
    case 1n+r:
      +hyps2 = mp_round(hyps, ctx, hyps, hyps)
      saturate_mp_go(r, ctx, hyps2)

def saturate_mp_hyps(+ctx: EmitCtx, +hyps: List<&2, Hyp>) -> List<&2, Hyp>:
  saturate_mp_go(3n, ctx, hyps)

# Helper for general propositional equality type string & symmetry
def eq_is_setoid_head(+eh: String) -> Bool:
  Bool.or(String.eq(eh, "Q"), Bool.or(String.eq(eh, "HQ"), Bool.or(String.eq(eh, "PosQ"), String.eq(eh, "Z"))))

def emit_eq_sym_term(+ctx: EmitCtx, +hl: Ast.Expr, +hr: Ast.Expr, +eh: String, +is_peq: Bool, +term: String) -> String:
  EmitCtx{+env, _, +locals, _} = ctx
  if_b(String, Bool.or(is_peq, Bool.not(eq_is_setoid_head(eh))),
    _ =>
      +ty_s = on_maybe(Ast.TypeExpr, String, Env.Env.infer_eq_type(env, locals, hl, hr),
                +t => emit_type(ctx, t),
                _ => "B.Q")
      "Equal.sym(" ++ ty_s ++ ", " ++ emit_expr(ctx, hl, eh) ++ ", " ++ emit_expr(ctx, hr, eh) ++ ", " ++ term ++ ")",
    _ => if_b(String, String.eq(eh, "Q"),
      _ => "B.Q.eq_sym(" ++ emit_expr(ctx, hl, "Q") ++ ", " ++ emit_expr(ctx, hr, "Q") ++ ", " ++ term ++ ")",
      _ => if_b(String, String.eq(eh, "HQ"),
        _ => "B.HQ.eq_sym(" ++ emit_expr(ctx, hl, "HQ") ++ ", " ++ emit_expr(ctx, hr, "HQ") ++ ", " ++ term ++ ")",
        _ => if_b(String, String.eq(eh, "PosQ"),
          _ => "B.PosQ.eq_sym(" ++ emit_expr(ctx, hl, "PosQ") ++ ", " ++ emit_expr(ctx, hr, "PosQ") ++ ", " ++ term ++ ")",
          _ => "B.Z.eq_sym(" ++ emit_expr(ctx, hl, "Z") ++ ", " ++ emit_expr(ctx, hr, "Z") ++ ", " ++ term ++ ")"))))

def try_direct_derived.one(ng: Ast.TypeExpr, nh: Ast.TypeExpr, +ctx: EmitCtx, +term: String) -> Maybe<&2, String>:
  match ng nh:
    case Ast.TEq{+gl, +gr} Ast.TEq{+hl, +hr}:
      EmitCtx{+env, _, +locals, _} = ctx
      if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hr), expr_eq(gr, hl)),
        _ => Some{emit_eq_sym_term(ctx, hl, hr, infer_eq_head_str(env, locals, gl, gr), False{}, term)},
        _ => None{})
    case Ast.TPEq{+gl, +gr} Ast.TPEq{+hl, +hr}:
      EmitCtx{+env, _, +locals, _} = ctx
      if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hr), expr_eq(gr, hl)),
        _ => Some{emit_eq_sym_term(ctx, hl, hr, infer_eq_head_str(env, locals, hl, hr), True{}, term)},
        _ => None{})
    case Ast.TEq{+gl, +gr} Ast.TPEq{+hl, +hr}:
      EmitCtx{+env, _, +locals, _} = ctx
      +eh = infer_eq_head_str(env, locals, gl, gr)
      if_b(Maybe<&2, String>, Bool.not(eq_is_setoid_head(eh)),
        _ => if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hl), expr_eq(gr, hr)),
          _ => Some{term},
          _ => if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hr), expr_eq(gr, hl)),
            _ => Some{emit_eq_sym_term(ctx, hl, hr, eh, True{}, term)},
            _ => None{})),
        _ => None{})
    case Ast.TPEq{+gl, +gr} Ast.TEq{+hl, +hr}:
      EmitCtx{+env, _, +locals, _} = ctx
      +eh = infer_eq_head_str(env, locals, gl, gr)
      if_b(Maybe<&2, String>, Bool.not(eq_is_setoid_head(eh)),
        _ => if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hl), expr_eq(gr, hr)),
          _ => Some{term},
          _ => if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hr), expr_eq(gr, hl)),
            _ => Some{emit_eq_sym_term(ctx, hl, hr, eh, True{}, term)},
            _ => None{})),
        _ => None{})
    case Ast.TLe{+gl, +gr} Ast.TEq{+hl, +hr}:
      EmitCtx{+env, _, +locals, _} = ctx
      +eh = infer_eq_head_str(env, locals, gl, gr)
      if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hl), expr_eq(gr, hr)),
        _ => if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
          _ =>
            +ls = emit_expr(ctx, hl, "Nat")
            Some{"KN.nat_le_rew_r(" ++ ls ++ ", " ++ ls ++ ", " ++ emit_expr(ctx, hr, "Nat") ++ ", " ++ term ++ ", KN.nat_le_refl(" ++ ls ++ "))"},
          _ => if_b(Maybe<&2, String>, String.eq(eh, "PosQ"),
            _ => Some{"B.PosQ.le_of_eq(" ++ emit_expr(ctx, hl, "PosQ") ++ ", " ++ emit_expr(ctx, hr, "PosQ") ++ ", " ++ term ++ ")"},
            _ => if_b(Maybe<&2, String>, String.eq(eh, "Z"),
              _ => Some{"B.Z.le_of_eq(" ++ emit_expr(ctx, hl, "Z") ++ ", " ++ emit_expr(ctx, hr, "Z") ++ ", " ++ term ++ ")"},
              _ => if_b(Maybe<&2, String>, String.eq(eh, "BNat"),
                _ => Some{"B.BNat.le_of_eq(" ++ emit_expr(ctx, hl, "BNat") ++ ", " ++ emit_expr(ctx, hr, "BNat") ++ ", " ++ term ++ ")"},
                _ => Some{"B.Q.le_of_eq(" ++ emit_expr(ctx, hl, "Q") ++ ", " ++ emit_expr(ctx, hr, "Q") ++ ", " ++ term ++ ")"})))),
        _ => if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hr), expr_eq(gr, hl)),
          _ => if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
            _ =>
              +rs = emit_expr(ctx, hr, "Nat")
              Some{"KN.nat_le_rew_r(" ++ rs ++ ", " ++ rs ++ ", " ++ emit_expr(ctx, hl, "Nat") ++ ", Equal.sym(Nat, " ++ emit_expr(ctx, hl, "Nat") ++ ", " ++ rs ++ ", " ++ term ++ "), KN.nat_le_refl(" ++ rs ++ "))"},
            _ => if_b(Maybe<&2, String>, String.eq(eh, "PosQ"),
              _ => Some{"B.PosQ.le_of_eq(" ++ emit_expr(ctx, hr, "PosQ") ++ ", " ++ emit_expr(ctx, hl, "PosQ") ++ ", B.PosQ.eq_sym(" ++ emit_expr(ctx, hl, "PosQ") ++ ", " ++ emit_expr(ctx, hr, "PosQ") ++ ", " ++ term ++ "))"},
              _ => Some{"B.Q.le_of_eq(" ++ emit_expr(ctx, hr, "Q") ++ ", " ++ emit_expr(ctx, hl, "Q") ++ ", B.Q.eq_sym(" ++ emit_expr(ctx, hl, "Q") ++ ", " ++ emit_expr(ctx, hr, "Q") ++ ", " ++ term ++ "))"})),
          _ => None{}))
    case Ast.TLe{+gl, +gr} Ast.TLt{+hl, +hr}:
      EmitCtx{+env, _, +locals, _} = ctx
      +eh = infer_eq_head_str(env, locals, gl, gr)
      if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hl), expr_eq(gr, hr)),
        _ => if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
          _ => Some{"KN.nat_le_of_lt(" ++ emit_expr(ctx, hl, "Nat") ++ ", " ++ emit_expr(ctx, hr, "Nat") ++ ", " ++ term ++ ")"},
          _ => if_b(Maybe<&2, String>, String.eq(eh, "BNat"),
            _ => Some{"B.BNat.le_of_lt(" ++ emit_expr(ctx, hl, "BNat") ++ ", " ++ emit_expr(ctx, hr, "BNat") ++ ", " ++ term ++ ")"},
            _ => Some{"B.Q.le_of_lt(" ++ emit_expr(ctx, hl, "Q") ++ ", " ++ emit_expr(ctx, hr, "Q") ++ ", " ++ term ++ ")"})),
        _ => None{})
    case +g2 +h2:
      on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_nat_le_pair(ctx, g2),
        +gpr =>
          +gl = Pair2.fst(Ast.Expr, Ast.Expr, gpr)
          +gr = Pair2.snd(Ast.Expr, Ast.Expr, gpr)
          on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_nat_lt_pair(ctx, h2),
            +hpr =>
              +hl = Pair2.fst(Ast.Expr, Ast.Expr, hpr)
              +hr = Pair2.snd(Ast.Expr, Ast.Expr, hpr)
              if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hl), expr_eq(gr, hr)),
                _ => Some{"KN.nat_le_of_lt(" ++ emit_expr(ctx, hl, "Nat") ++ ", " ++ emit_expr(ctx, hr, "Nat") ++ ", " ++ term ++ ")"},
                _ => None{}),
            _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_nat_le_pair(ctx, h2),
              +hpr =>
                +hl = Pair2.fst(Ast.Expr, Ast.Expr, hpr)
                +hr = Pair2.snd(Ast.Expr, Ast.Expr, hpr)
                if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hl), expr_eq(gr, hr)),
                  _ => Some{term},
                  _ => None{}),
              _ => None{})),
        _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_nat_lt_pair(ctx, g2),
          +gpr =>
            +gl = Pair2.fst(Ast.Expr, Ast.Expr, gpr)
            +gr = Pair2.snd(Ast.Expr, Ast.Expr, gpr)
            on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_nat_lt_pair(ctx, h2),
              +hpr =>
                +hl = Pair2.fst(Ast.Expr, Ast.Expr, hpr)
                +hr = Pair2.snd(Ast.Expr, Ast.Expr, hpr)
                if_b(Maybe<&2, String>, Bool.and(expr_eq(gl, hl), expr_eq(gr, hr)),
                  _ => Some{term},
                  _ => None{}),
              _ => None{}),
          _ => None{}))

def try_direct_derived(hyps: List<&2, Hyp>, +ctx: EmitCtx, +goal: Ast.TypeExpr) -> Maybe<&2, String>:
  match hyps:
    case Nil{}: None{}
    case Con{Hyp{+term, +hty}, +rest}:
      if_b(Maybe<&2, String>, String.starts_with(term, "QCALL|"),
        _ => try_direct_derived(rest, ctx, goal),
        _ => Maybe.or(&2, String, try_direct_derived.one(norm_prop(goal), norm_prop(hty), ctx, term), try_direct_derived(rest, ctx, goal)))

# 1-Step Equality Transitivity (`a = b` & `b = c` -> `a = c`, with auto-orientation!)
def extract_eq_endpoints(ty: Ast.TypeExpr, +is_peq: Bool, +eh: String) -> Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>:
  match ty:
    case Ast.TEq{l, r}:
      if_b(Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>, Bool.or(Bool.not(is_peq), Bool.not(eq_is_setoid_head(eh))),
        _ => Some{Pair2{l, r}}, _ => None{})
    case Ast.TPEq{l, r}:
      if_b(Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>, Bool.or(is_peq, Bool.not(eq_is_setoid_head(eh))),
        _ => Some{Pair2{l, r}}, _ => None{})
    case _: None{}

def find_eq_step(hyps: List<&2, Hyp>, +ctx: EmitCtx, +eh: String, +is_peq: Bool, +want_l: Ast.Expr, +want_r: Ast.Expr) -> Maybe<&2, String>:
  match hyps:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, +rest}:
      if_b(Maybe<&2, String>, String.starts_with(term, "QCALL|"),
        _ => find_eq_step(rest, ctx, eh, is_peq, want_l, want_r),
        _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_eq_endpoints(norm_prop(ty), is_peq, eh),
          +pr =>
            +hl = Pair2.fst(Ast.Expr, Ast.Expr, pr)
            +hr = Pair2.snd(Ast.Expr, Ast.Expr, pr)
            if_b(Maybe<&2, String>, Bool.and(expr_eq(hl, want_l), expr_eq(hr, want_r)),
              _ => Some{term},
              _ => if_b(Maybe<&2, String>, Bool.and(expr_eq(hl, want_r), expr_eq(hr, want_l)),
                _ => Some{emit_eq_sym_term(ctx, hl, hr, eh, is_peq, term)},
                _ => find_eq_step(rest, ctx, eh, is_peq, want_l, want_r))),
          _ => find_eq_step(rest, ctx, eh, is_peq, want_l, want_r)))

def emit_eq_trans_term(+ctx: EmitCtx, +a: Ast.Expr, +b: Ast.Expr, +c: Ast.Expr, +eh: String, +is_peq: Bool, +pf1: String, +pf2: String) -> Maybe<&2, String>:
  EmitCtx{+env, _, +locals, _} = ctx
  if_b(Maybe<&2, String>, Bool.or(is_peq, Bool.not(eq_is_setoid_head(eh))),
    _ =>
      +ty_s = on_maybe(Ast.TypeExpr, String, Env.Env.infer_eq_type(env, locals, a, c),
                +t => emit_type(ctx, t),
                _ => "B.Q")
      Some{"Equal.trans(" ++ ty_s ++ ", " ++ emit_expr(ctx, a, eh) ++ ", " ++ emit_expr(ctx, b, eh) ++ ", " ++ emit_expr(ctx, c, eh) ++ ", " ++ pf1 ++ ", " ++ pf2 ++ ")"},
    _ => if_b(Maybe<&2, String>, String.eq(eh, "Q"),
      _ => Some{"B.Q.eq_trans(" ++ emit_expr(ctx, a, "Q") ++ ", " ++ emit_expr(ctx, b, "Q") ++ ", " ++ emit_expr(ctx, c, "Q") ++ ", " ++ pf1 ++ ", " ++ pf2 ++ ")"},
      _ => if_b(Maybe<&2, String>, String.eq(eh, "HQ"),
        _ => Some{"B.HQ.eq_trans(" ++ emit_expr(ctx, a, "HQ") ++ ", " ++ emit_expr(ctx, b, "HQ") ++ ", " ++ emit_expr(ctx, c, "HQ") ++ ", " ++ pf1 ++ ", " ++ pf2 ++ ")"},
        _ => if_b(Maybe<&2, String>, String.eq(eh, "PosQ"),
          _ => Some{"B.PosQ.eq_trans(" ++ emit_expr(ctx, a, "PosQ") ++ ", " ++ emit_expr(ctx, b, "PosQ") ++ ", " ++ emit_expr(ctx, c, "PosQ") ++ ", " ++ pf1 ++ ", " ++ pf2 ++ ")"},
          _ => None{}))))

def try_eq_trans.scan(
  scan: List<&2, Hyp>,
  +all_hyps: List<&2, Hyp>,
  +ctx: EmitCtx,
  +eh: String,
  +is_peq: Bool,
  +gl: Ast.Expr,
  +gr: Ast.Expr
) -> Maybe<&2, String>:
  match scan:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, +rest}:
      if_b(Maybe<&2, String>, String.starts_with(term, "QCALL|"),
        _ => try_eq_trans.scan(rest, all_hyps, ctx, eh, is_peq, gl, gr),
        _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_eq_endpoints(norm_prop(ty), is_peq, eh),
          +pr =>
            +hl = Pair2.fst(Ast.Expr, Ast.Expr, pr)
            +hr = Pair2.snd(Ast.Expr, Ast.Expr, pr)
            if_b(Maybe<&2, String>, expr_eq(hl, gl),
              _ => on_maybe(String, Maybe<&2, String>, find_eq_step(all_hyps, ctx, eh, is_peq, hr, gr),
                +pf2 => Maybe.or(&2, String, emit_eq_trans_term(ctx, gl, hr, gr, eh, is_peq, term, pf2),
                                 try_eq_trans.scan(rest, all_hyps, ctx, eh, is_peq, gl, gr)),
                _ => try_eq_trans.scan(rest, all_hyps, ctx, eh, is_peq, gl, gr)),
              _ => if_b(Maybe<&2, String>, expr_eq(hr, gl),
                _ => on_maybe(String, Maybe<&2, String>, find_eq_step(all_hyps, ctx, eh, is_peq, hl, gr),
                  +pf2 =>
                    +pf1 = emit_eq_sym_term(ctx, hl, hr, eh, is_peq, term)
                    Maybe.or(&2, String, emit_eq_trans_term(ctx, gl, hl, gr, eh, is_peq, pf1, pf2),
                             try_eq_trans.scan(rest, all_hyps, ctx, eh, is_peq, gl, gr)),
                  _ => try_eq_trans.scan(rest, all_hyps, ctx, eh, is_peq, gl, gr)),
                _ => try_eq_trans.scan(rest, all_hyps, ctx, eh, is_peq, gl, gr))),
          _ => try_eq_trans.scan(rest, all_hyps, ctx, eh, is_peq, gl, gr)))

def try_eq_trans.go(+ctx: EmitCtx, ng: Ast.TypeExpr, +hyps: List<&2, Hyp>) -> Maybe<&2, String>:
  EmitCtx{+env, _, +locals, _} = ctx
  match ng:
    case Ast.TEq{+gl, +gr}:
      +eh = infer_eq_head_str(env, locals, gl, gr)
      on_maybe(String, Maybe<&2, String>, try_eq_trans.scan(hyps, hyps, ctx, eh, False{}, gl, gr),
        +p => Some{p},
        _ => if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
          _ => on_maybe(String, Maybe<&2, String>, find_nat_le_hyp(hyps, ctx, gl, gr),
            +h1 => on_maybe(String, Maybe<&2, String>, find_nat_le_hyp(hyps, ctx, gr, gl),
              +h2 => Some{"KN.nat_le_antisym(" ++ emit_expr(ctx, gl, "Nat") ++ ", " ++ emit_expr(ctx, gr, "Nat") ++ ", " ++ h1 ++ ", " ++ h2 ++ ")"},
              _ => None{}),
            _ => None{}),
          _ => None{}))
    case Ast.TPEq{+gl, +gr}:
      +eh = infer_eq_head_str(env, locals, gl, gr)
      on_maybe(String, Maybe<&2, String>, try_eq_trans.scan(hyps, hyps, ctx, eh, True{}, gl, gr),
        +p => Some{p},
        _ => if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
          _ => on_maybe(String, Maybe<&2, String>, find_nat_le_hyp(hyps, ctx, gl, gr),
            +h1 => on_maybe(String, Maybe<&2, String>, find_nat_le_hyp(hyps, ctx, gr, gl),
              +h2 => Some{"KN.nat_le_antisym(" ++ emit_expr(ctx, gl, "Nat") ++ ", " ++ emit_expr(ctx, gr, "Nat") ++ ", " ++ h1 ++ ", " ++ h2 ++ ")"},
              _ => None{}),
            _ => None{}),
          _ => None{}))
    case _: None{}

def try_eq_trans(+ctx: EmitCtx, +hyps: List<&2, Hyp>, +goal: Ast.TypeExpr) -> Maybe<&2, String>:
  try_eq_trans.go(ctx, norm_prop(goal), hyps)

# 1-Step Order Transitivity (`a <= b` & `b <= c` -> `a <= c`, plus `Nat`/`Q` strict `<`)
def extract_le_non_nat(ty: Ast.TypeExpr, +ctx: EmitCtx, +eh: String) -> Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>:
  match ty:
    case Ast.TLe{+l, +r}:
      EmitCtx{+env, _, +locals, _} = ctx
      if_b(Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>, String.eq(infer_eq_head_str(env, locals, l, r), eh),
        _ => Some{Pair2{l, r}}, _ => None{})
    case _: None{}

def extract_lt_non_nat(ty: Ast.TypeExpr, +ctx: EmitCtx, +eh: String) -> Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>:
  match ty:
    case Ast.TLt{+l, +r}:
      EmitCtx{+env, _, +locals, _} = ctx
      if_b(Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>, String.eq(infer_eq_head_str(env, locals, l, r), eh),
        _ => Some{Pair2{l, r}}, _ => None{})
    case _: None{}

def extract_le_for_head(+ctx: EmitCtx, +eh: String, +ty: Ast.TypeExpr) -> Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>:
  if_b(Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>, String.eq(eh, "Nat"),
    _ => extract_nat_le_pair(ctx, ty),
    _ => extract_le_non_nat(ty, ctx, eh))

def extract_lt_for_head(+ctx: EmitCtx, +eh: String, +ty: Ast.TypeExpr) -> Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>:
  if_b(Maybe<&2, Pair2<Ast.Expr, Ast.Expr>>, String.eq(eh, "Nat"),
    _ => extract_nat_lt_pair(ctx, ty),
    _ => extract_lt_non_nat(ty, ctx, eh))

def find_le_step(hyps: List<&2, Hyp>, +ctx: EmitCtx, +eh: String, +want_l: Ast.Expr, +want_r: Ast.Expr) -> Maybe<&2, String>:
  match hyps:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, +rest}:
      if_b(Maybe<&2, String>, String.starts_with(term, "QCALL|"),
        _ => find_le_step(rest, ctx, eh, want_l, want_r),
        _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_le_for_head(ctx, eh, norm_prop(ty)),
          +pr =>
            if_b(Maybe<&2, String>, Bool.and(expr_eq(Pair2.fst(Ast.Expr, Ast.Expr, pr), want_l), expr_eq(Pair2.snd(Ast.Expr, Ast.Expr, pr), want_r)),
              _ => Some{term},
              _ => find_le_step(rest, ctx, eh, want_l, want_r)),
          _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_lt_for_head(ctx, eh, norm_prop(ty)),
            +pr =>
              if_b(Maybe<&2, String>, Bool.and(expr_eq(Pair2.fst(Ast.Expr, Ast.Expr, pr), want_l), expr_eq(Pair2.snd(Ast.Expr, Ast.Expr, pr), want_r)),
                _ => if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
                  _ => Some{"KN.nat_le_of_lt(" ++ emit_expr(ctx, want_l, "Nat") ++ ", " ++ emit_expr(ctx, want_r, "Nat") ++ ", " ++ term ++ ")"},
                  _ => if_b(Maybe<&2, String>, String.eq(eh, "Q"),
                    _ => Some{"B.Q.le_of_lt(" ++ emit_expr(ctx, want_l, "Q") ++ ", " ++ emit_expr(ctx, want_r, "Q") ++ ", " ++ term ++ ")"},
                    _ => find_le_step(rest, ctx, eh, want_l, want_r))),
                _ => find_le_step(rest, ctx, eh, want_l, want_r)),
            _ => find_le_step(rest, ctx, eh, want_l, want_r))))

def find_lt_step(hyps: List<&2, Hyp>, +ctx: EmitCtx, +eh: String, +want_l: Ast.Expr, +want_r: Ast.Expr) -> Maybe<&2, String>:
  match hyps:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, +rest}:
      if_b(Maybe<&2, String>, String.starts_with(term, "QCALL|"),
        _ => find_lt_step(rest, ctx, eh, want_l, want_r),
        _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_lt_for_head(ctx, eh, norm_prop(ty)),
          +pr =>
            if_b(Maybe<&2, String>, Bool.and(expr_eq(Pair2.fst(Ast.Expr, Ast.Expr, pr), want_l), expr_eq(Pair2.snd(Ast.Expr, Ast.Expr, pr), want_r)),
              _ => Some{term},
              _ => find_lt_step(rest, ctx, eh, want_l, want_r)),
          _ => find_lt_step(rest, ctx, eh, want_l, want_r)))

def emit_le_trans_term(+ctx: EmitCtx, +eh: String, +a: Ast.Expr, +b: Ast.Expr, +c: Ast.Expr, +h1: String, +h2: String) -> Maybe<&2, String>:
  if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
    _ => Some{"KN.nat_le_trans(" ++ emit_expr(ctx, a, "Nat") ++ ", " ++ emit_expr(ctx, b, "Nat") ++ ", " ++ emit_expr(ctx, c, "Nat") ++ ", " ++ h1 ++ ", " ++ h2 ++ ")"},
    _ => if_b(Maybe<&2, String>, String.eq(eh, "Q"),
      _ => Some{"B.Q.le_trans(" ++ emit_expr(ctx, a, "Q") ++ ", " ++ emit_expr(ctx, b, "Q") ++ ", " ++ emit_expr(ctx, c, "Q") ++ ", " ++ h1 ++ ", " ++ h2 ++ ")"},
      _ => if_b(Maybe<&2, String>, String.eq(eh, "PosQ"),
        _ => Some{"B.PosQ.le_trans(" ++ emit_expr(ctx, a, "PosQ") ++ ", " ++ emit_expr(ctx, b, "PosQ") ++ ", " ++ emit_expr(ctx, c, "PosQ") ++ ", " ++ h1 ++ ", " ++ h2 ++ ")"},
        _ => if_b(Maybe<&2, String>, String.eq(eh, "Z"),
          _ => Some{"B.Z.le_trans(" ++ emit_expr(ctx, a, "Z") ++ ", " ++ emit_expr(ctx, b, "Z") ++ ", " ++ emit_expr(ctx, c, "Z") ++ ", " ++ h1 ++ ", " ++ h2 ++ ")"},
          _ => if_b(Maybe<&2, String>, String.eq(eh, "BNat"),
            _ => Some{"B.BNat.le_trans(" ++ emit_expr(ctx, a, "BNat") ++ ", " ++ emit_expr(ctx, b, "BNat") ++ ", " ++ emit_expr(ctx, c, "BNat") ++ ", " ++ h1 ++ ", " ++ h2 ++ ")"},
            _ => None{})))))

def try_le_trans.scan(scan: List<&2, Hyp>, +all_hyps: List<&2, Hyp>, +ctx: EmitCtx, +eh: String, +gl: Ast.Expr, +gr: Ast.Expr) -> Maybe<&2, String>:
  match scan:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, +rest}:
      if_b(Maybe<&2, String>, String.starts_with(term, "QCALL|"),
        _ => try_le_trans.scan(rest, all_hyps, ctx, eh, gl, gr),
        _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_le_for_head(ctx, eh, norm_prop(ty)),
          +pr =>
            +hl = Pair2.fst(Ast.Expr, Ast.Expr, pr)
            +hr = Pair2.snd(Ast.Expr, Ast.Expr, pr)
            if_b(Maybe<&2, String>, expr_eq(hl, gl),
              _ => on_maybe(String, Maybe<&2, String>, find_le_step(all_hyps, ctx, eh, hr, gr),
                +pf2 => Maybe.or(&2, String, emit_le_trans_term(ctx, eh, gl, hr, gr, term, pf2),
                                 try_le_trans.scan(rest, all_hyps, ctx, eh, gl, gr)),
                _ => try_le_trans.scan(rest, all_hyps, ctx, eh, gl, gr)),
              _ => try_le_trans.scan(rest, all_hyps, ctx, eh, gl, gr)),
          _ => try_le_trans.scan(rest, all_hyps, ctx, eh, gl, gr)))

def try_lt_trans.scan(scan: List<&2, Hyp>, +all_hyps: List<&2, Hyp>, +ctx: EmitCtx, +eh: String, +gl: Ast.Expr, +gr: Ast.Expr) -> Maybe<&2, String>:
  match scan:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, +rest}:
      if_b(Maybe<&2, String>, String.starts_with(term, "QCALL|"),
        _ => try_lt_trans.scan(rest, all_hyps, ctx, eh, gl, gr),
        _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_le_for_head(ctx, eh, norm_prop(ty)),
          +pr =>
            +hl = Pair2.fst(Ast.Expr, Ast.Expr, pr)
            +hr = Pair2.snd(Ast.Expr, Ast.Expr, pr)
            if_b(Maybe<&2, String>, expr_eq(hl, gl),
              _ => on_maybe(String, Maybe<&2, String>, find_lt_step(all_hyps, ctx, eh, hr, gr),
                +pf2 =>
                  if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
                    _ => Some{"KN.nat_le_lt_trans(" ++ emit_expr(ctx, gl, "Nat") ++ ", " ++ emit_expr(ctx, hr, "Nat") ++ ", " ++ emit_expr(ctx, gr, "Nat") ++ ", " ++ term ++ ", " ++ pf2 ++ ")"},
                    _ => if_b(Maybe<&2, String>, String.eq(eh, "Q"),
                      _ => Some{"B.Q.le_lt_trans(" ++ emit_expr(ctx, gl, "Q") ++ ", " ++ emit_expr(ctx, hr, "Q") ++ ", " ++ emit_expr(ctx, gr, "Q") ++ ", " ++ term ++ ", " ++ pf2 ++ ")"},
                      _ => try_lt_trans.scan(rest, all_hyps, ctx, eh, gl, gr))),
                _ => try_lt_trans.scan(rest, all_hyps, ctx, eh, gl, gr)),
              _ => try_lt_trans.scan(rest, all_hyps, ctx, eh, gl, gr)),
          _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_lt_for_head(ctx, eh, norm_prop(ty)),
            +pr =>
              +hl = Pair2.fst(Ast.Expr, Ast.Expr, pr)
              +hr = Pair2.snd(Ast.Expr, Ast.Expr, pr)
              if_b(Maybe<&2, String>, expr_eq(hl, gl),
                _ => on_maybe(String, Maybe<&2, String>, find_lt_step(all_hyps, ctx, eh, hr, gr),
                  +pf2 =>
                    if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
                      _ =>
                        +ls = emit_expr(ctx, gl, "Nat")
                        +ms = emit_expr(ctx, hr, "Nat")
                        +rs = emit_expr(ctx, gr, "Nat")
                        Some{"KN.nat_le_lt_trans(" ++ ls ++ ", " ++ ms ++ ", " ++ rs ++ ", KN.nat_le_of_lt(" ++ ls ++ ", " ++ ms ++ ", " ++ term ++ "), " ++ pf2 ++ ")"},
                      _ => if_b(Maybe<&2, String>, String.eq(eh, "Q"),
                        _ =>
                          +ls = emit_expr(ctx, gl, "Q")
                          +ms = emit_expr(ctx, hr, "Q")
                          +rs = emit_expr(ctx, gr, "Q")
                          Some{"B.Q.le_lt_trans(" ++ ls ++ ", " ++ ms ++ ", " ++ rs ++ ", B.Q.le_of_lt(" ++ ls ++ ", " ++ ms ++ ", " ++ term ++ "), " ++ pf2 ++ ")"},
                        _ => try_lt_trans.scan(rest, all_hyps, ctx, eh, gl, gr))),
                  _ => on_maybe(String, Maybe<&2, String>, find_le_step(all_hyps, ctx, eh, hr, gr),
                    +pf2 =>
                      if_b(Maybe<&2, String>, String.eq(eh, "Q"),
                        _ => Some{"B.Q.lt_le_trans(" ++ emit_expr(ctx, gl, "Q") ++ ", " ++ emit_expr(ctx, hr, "Q") ++ ", " ++ emit_expr(ctx, gr, "Q") ++ ", " ++ term ++ ", " ++ pf2 ++ ")"},
                        _ => try_lt_trans.scan(rest, all_hyps, ctx, eh, gl, gr)),
                    _ => try_lt_trans.scan(rest, all_hyps, ctx, eh, gl, gr))),
                _ => try_lt_trans.scan(rest, all_hyps, ctx, eh, gl, gr)),
            _ => try_lt_trans.scan(rest, all_hyps, ctx, eh, gl, gr))))

def try_le_trans.non_nat(+ctx: EmitCtx, ng: Ast.TypeExpr, +hyps: List<&2, Hyp>) -> Maybe<&2, String>:
  EmitCtx{+env, _, +locals, _} = ctx
  match ng:
    case Ast.TLe{+gl, +gr}:
      +eh = infer_eq_head_str(env, locals, gl, gr)
      try_le_trans.scan(hyps, hyps, ctx, eh, gl, gr)
    case Ast.TLt{+gl, +gr}:
      +eh = infer_eq_head_str(env, locals, gl, gr)
      try_lt_trans.scan(hyps, hyps, ctx, eh, gl, gr)
    case _: None{}

def try_le_trans(+ctx: EmitCtx, +hyps: List<&2, Hyp>, +goal: Ast.TypeExpr) -> Maybe<&2, String>:
  +ng = norm_prop(goal)
  on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_nat_le_pair(ctx, ng),
    +pr => try_le_trans.scan(hyps, hyps, ctx, "Nat", Pair2.fst(Ast.Expr, Ast.Expr, pr), Pair2.snd(Ast.Expr, Ast.Expr, pr)),
    _ => on_maybe(Pair2<Ast.Expr, Ast.Expr>, Maybe<&2, String>, extract_nat_lt_pair(ctx, ng),
      +pr => try_lt_trans.scan(hyps, hyps, ctx, "Nat", Pair2.fst(Ast.Expr, Ast.Expr, pr), Pair2.snd(Ast.Expr, Ast.Expr, pr)),
      _ => try_le_trans.non_nat(ctx, ng, hyps)))

def try_direct_refl.go(ng: Ast.TypeExpr, +ctx: EmitCtx) -> Maybe<&2, String>:
  match ng:
    case Ast.TTop{}: Some{"Unit{}"}
    case Ast.TPEq{+l, +r}:
      if_b(Maybe<&2, String>, expr_eq(l, r), _ => Some{"{==}"}, _ => None{})
    case Ast.TEq{+l, +r}:
      EmitCtx{+env, _, +locals, _} = ctx
      if_b(Maybe<&2, String>, expr_eq(l, r),
        _ =>
          +eh = infer_eq_head_str(env, locals, l, r)
          if_b(Maybe<&2, String>, String.eq(eh, "Q"),
            _ => Some{"B.Q.eq_refl(" ++ emit_expr(ctx, l, "Q") ++ ")"},
            _ => if_b(Maybe<&2, String>, String.eq(eh, "HQ"),
              _ => Some{"B.HQ.eq_refl(" ++ emit_expr(ctx, l, "HQ") ++ ")"},
              _ => if_b(Maybe<&2, String>, String.eq(eh, "PosQ"),
                _ => Some{"B.PosQ.eq_refl(" ++ emit_expr(ctx, l, "PosQ") ++ ")"},
                _ => if_b(Maybe<&2, String>, String.eq(eh, "Z"),
                  _ => Some{"B.Z.eq_refl(" ++ emit_expr(ctx, l, "Z") ++ ")"},
                  _ => Some{"{==}"})))),
        _ => None{})
    case Ast.TLe{+l, +r}:
      EmitCtx{+env, _, +locals, _} = ctx
      if_b(Maybe<&2, String>, expr_eq(l, r),
        _ =>
          +eh = infer_eq_head_str(env, locals, l, r)
          if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
            _ => Some{"KN.nat_le_refl(" ++ emit_expr(ctx, l, "Nat") ++ ")"},
            _ => if_b(Maybe<&2, String>, String.eq(eh, "PosQ"),
              _ => Some{"B.PosQ.le_refl(" ++ emit_expr(ctx, l, "PosQ") ++ ")"},
              _ => if_b(Maybe<&2, String>, String.eq(eh, "Z"),
                _ => Some{"B.Z.le_refl(" ++ emit_expr(ctx, l, "Z") ++ ")"},
                _ => if_b(Maybe<&2, String>, String.eq(eh, "BNat"),
                  _ => Some{"B.BNat.le_refl(" ++ emit_expr(ctx, l, "BNat") ++ ")"},
                  _ => Some{"B.Q.le_refl(" ++ emit_expr(ctx, l, "Q") ++ ")"})))),
        _ => None{})
    case Ast.TPred{+n, Con{+l, Con{+r, Nil{}}}}:
      if_b(Maybe<&2, String>, Bool.and(Bool.or(String.eq(n, "NatLe"), String.eq(n, "Nat.le")), expr_eq(l, r)),
        _ => Some{"KN.nat_le_refl(" ++ emit_expr(ctx, l, "Nat") ++ ")"},
        _ => None{})
    case _: None{}

def try_direct_refl(+ctx: EmitCtx, +goal: Ast.TypeExpr) -> Maybe<&2, String>:
  try_direct_refl.go(norm_prop(goal), ctx)

# First-Order Pattern Unification for Backward Chaining (Strategy 7)
type UnifyMode is Data:
  UMExpr{pat: Ast.Expr, tgt: Ast.Expr}
  UMExprs{pats: List<&2, Ast.Expr>, tgts: List<&2, Ast.Expr>}
  UMType{pat: Ast.TypeExpr, tgt: Ast.TypeExpr}
  UMNormType{pat: Ast.TypeExpr, tgt: Ast.TypeExpr}

def unify_go(
  +fuel: Nat,
  mode: UnifyMode,
  +vars: List<&2, String>,
  +sub: List<&2, Pair2<String, Ast.Expr>>
) -> Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>:
  match fuel mode:
    case 0n _: None{}
    case 1n+f UMExpr{pat, +tgt}:
      match pat:
        case Ast.EVar{+vn}:
          if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, str_in(vn, vars),
            _ => on_maybe(Ast.Expr, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, expr_lookup(sub, vn),
              +existing => if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, expr_eq(existing, tgt), _ => Some{sub}, _ => None{}),
              _ => Some{Con{Pair2{vn, tgt}, sub}}),
            _ => if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, expr_eq(Ast.EVar{vn}, tgt), _ => Some{sub}, _ => None{}))
        case Ast.ENum{v1}:
          match tgt:
            case Ast.ENum{v2}: if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, String.eq(v1, v2), _ => Some{sub}, _ => None{})
            case _: None{}
        case Ast.EFrac{n1, d1}:
          match tgt:
            case Ast.EFrac{n2, d2}:
              if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, Bool.and(String.eq(n1, n2), String.eq(d1, d2)), _ => Some{sub}, _ => None{})
            case _: None{}
        case Ast.EBin{o1, l1, r1}:
          match tgt:
            case Ast.EBin{o2, l2, r2}:
              if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, String.eq(o1, o2),
                _ => on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMExpr{l1, l2}, vars, sub),
                  +s1 => unify_go(f, UMExpr{r1, r2}, vars, s1),
                  _ => None{}),
                _ => None{})
            case _: None{}
        case Ast.EUn{o1, a1}:
          match tgt:
            case Ast.EUn{o2, a2}:
              if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, String.eq(o1, o2),
                _ => unify_go(f, UMExpr{a1, a2}, vars, sub),
                _ => None{})
            case _: None{}
        case Ast.EField{o1, f1}:
          match tgt:
            case Ast.EField{o2, f2}:
              if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, String.eq(f1, f2),
                _ => unify_go(f, UMExpr{o1, o2}, vars, sub),
                _ => None{})
            case _: None{}
        case Ast.EApp{fn1, as1}:
          match tgt:
            case Ast.EApp{fn2, as2}:
              on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMExpr{fn1, fn2}, vars, sub),
                +s1 => unify_go(f, UMExprs{as1, as2}, vars, s1),
                _ => None{})
            case _: None{}
        case other_pat:
          if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, expr_eq(other_pat, tgt), _ => Some{sub}, _ => None{})
    case 1n+f UMExprs{ps, ts}:
      match ps ts:
        case Nil{} Nil{}: Some{sub}
        case Con{p, pt} Con{t, tt}:
          on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMExpr{p, t}, vars, sub),
            +s1 => unify_go(f, UMExprs{pt, tt}, vars, s1),
            _ => None{})
        case _ _: None{}
    case 1n+f UMType{pat, tgt}:
      unify_go(f, UMNormType{norm_prop(pat), norm_prop(tgt)}, vars, sub)
    case 1n+f UMNormType{pat, tgt}:
      match pat tgt:
        case Ast.TEq{l1, r1} Ast.TEq{l2, r2}:
          on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMExpr{l1, l2}, vars, sub),
            +s1 => unify_go(f, UMExpr{r1, r2}, vars, s1),
            _ => None{})
        case Ast.TPEq{l1, r1} Ast.TPEq{l2, r2}:
          on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMExpr{l1, l2}, vars, sub),
            +s1 => unify_go(f, UMExpr{r1, r2}, vars, s1),
            _ => None{})
        case Ast.TPEq{l1, r1} Ast.TEq{l2, r2}:
          on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMExpr{l1, l2}, vars, sub),
            +s1 => unify_go(f, UMExpr{r1, r2}, vars, s1),
            _ => None{})
        case Ast.TLe{l1, r1} Ast.TLe{l2, r2}:
          on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMExpr{l1, l2}, vars, sub),
            +s1 => unify_go(f, UMExpr{r1, r2}, vars, s1),
            _ => None{})
        case Ast.TLt{l1, r1} Ast.TLt{l2, r2}:
          on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMExpr{l1, l2}, vars, sub),
            +s1 => unify_go(f, UMExpr{r1, r2}, vars, s1),
            _ => None{})
        case Ast.TPred{n1, as1} Ast.TPred{n2, as2}:
          if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, String.eq(n1, n2),
            _ => unify_go(f, UMExprs{as1, as2}, vars, sub),
            _ => None{})
        case Ast.TPred{+n1, Con{l1, Con{r1, Nil{}}}} Ast.TLe{l2, r2}:
          if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, Bool.or(String.eq(n1, "NatLe"), String.eq(n1, "Nat.le")),
            _ => on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMExpr{l1, l2}, vars, sub),
              +s1 => unify_go(f, UMExpr{r1, r2}, vars, s1),
              _ => None{}),
            _ => None{})
        case Ast.TPred{+n1, Con{l1, Con{r1, Nil{}}}} Ast.TLt{l2, r2}:
          if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, Bool.or(String.eq(n1, "NatLt"), String.eq(n1, "Nat.lt")),
            _ => on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMExpr{l1, l2}, vars, sub),
              +s1 => unify_go(f, UMExpr{r1, r2}, vars, s1),
              _ => None{}),
            _ => None{})
        case Ast.TNot{p1} Ast.TNot{p2}:
          unify_go(f, UMType{p1, p2}, vars, sub)
        case Ast.TAnd{a1, b1} Ast.TAnd{a2, b2}:
          on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMType{a1, a2}, vars, sub),
            +s1 => unify_go(f, UMType{b1, b2}, vars, s1),
            _ => None{})
        case Ast.TOr{a1, b1} Ast.TOr{a2, b2}:
          on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMType{a1, a2}, vars, sub),
            +s1 => unify_go(f, UMType{b1, b2}, vars, s1),
            _ => None{})
        case Ast.TApp{h1, a1} Ast.TApp{h2, a2}:
          on_maybe(List<&2, Pair2<String, Ast.Expr>>, Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, unify_go(f, UMType{h1, h2}, vars, sub),
            +s1 => unify_go(f, UMType{a1, a2}, vars, s1),
            _ => None{})
        case Ast.TBot{} Ast.TBot{}: Some{sub}
        case Ast.TTop{} Ast.TTop{}: Some{sub}
        case Ast.TName{n1} Ast.TName{n2}:
          if_b(Maybe<&2, List<&2, Pair2<String, Ast.Expr>>>, String.eq(n1, n2), _ => Some{sub}, _ => None{})
        case _ _: None{}

type HornCand is Data:
  HornCand{
    head: String,
    prefix_args: String,
    ntilde: Nat,
    params: List<&2, Ast.Param>,
    concl: Ast.TypeExpr
  }

def param_names_all(ps: List<&2, Ast.Param>) -> List<&2, String>:
  match ps:
    case Nil{}: Nil{}
    case Con{Ast.Param{n, _, _}, rest}:
      Con{n, param_names_all(rest)}

def param_names_nonlaw(ps: List<&2, Ast.Param>, +ctx: EmitCtx) -> List<&2, String>:
  match ps:
    case Nil{}: Nil{}
    case Con{Ast.Param{n, ty, _}, +rest}:
      if_b(List<&2, String>, is_prop_or_hyp_type(ctx, ty),
        _ => param_names_nonlaw(rest, ctx),
        _ => Con{n, param_names_nonlaw(rest, ctx)})

def collect_horn_from_hyps(hyps: List<&2, Hyp>) -> List<&2, HornCand>:
  match hyps:
    case Nil{}: Nil{}
    case Con{Hyp{+term, +ty}, rest}:
      +tail = collect_horn_from_hyps(rest)
      +peeled = peel_leading_binders(ty)
      +ps = Pair2.fst(List<&2, Ast.Param>, Ast.TypeExpr, peeled)
      +concl = Pair2.snd(List<&2, Ast.Param>, Ast.TypeExpr, peeled)
      if_b(List<&2, HornCand>, List.is_empty(&2, Ast.Param, ps),
        _ => tail,
        _ => on_maybe(Pair2<String, String>, List<&2, HornCand>, split_qcall(term),
          +pr => Con{HornCand{Pair2.fst(String, String, pr), Pair2.snd(String, String, pr), 0n, ps, concl}, tail},
          _ => Con{HornCand{term, "", 0n, ps, concl}, tail}))

def collect_horn_from_laws(laws: List<&2, Env.LawInfo>, +ctx: EmitCtx) -> List<&2, HornCand>:
  match laws:
    case Nil{}: Nil{}
    case Con{Env.LawInfo{+name, +lmod, +ps, +prop}, rest}:
      EmitCtx{+env, +cur_mod, _, _} = ctx
      +peeled_pr = peel_leading_binders(prop)
      +peeled = Pair2.fst(List<&2, Ast.Param>, Ast.TypeExpr, peeled_pr)
      +concl = Pair2.snd(List<&2, Ast.Param>, Ast.TypeExpr, peeled_pr)
      +all_ps = List.append(&2, Ast.Param, ps, peeled)
      +nt = count_leading_templates(env, all_ps)
      +head = qual_mod_item(cur_mod, lmod, name)
      Con{HornCand{head, "", nt, all_ps, concl}, collect_horn_from_laws(rest, ctx)}

# ----------------------------------------------------------------------------
# 7. Disjunction Splitting, Existential Witness Synthesis, `TNot` Elimination,
#    Unified Proof Search (`prove_core`) & `HQ`/`CQ` Parameter Destructuring
# ----------------------------------------------------------------------------

type AndSplit is Data:
  AndSplit{term: String, a: Ast.TypeExpr, b: Ast.TypeExpr, rem: List<&2, Hyp>}

type OrSplit is Data:
  OrSplit{term: String, a: Ast.TypeExpr, b: Ast.TypeExpr, rem: List<&2, Hyp>}

type ExSplit is Data:
  ExSplit{term: String, v: String, dom: Ast.TypeExpr, body: Ast.TypeExpr, rem: List<&2, Hyp>}

def split_first_and_hyp.go(hyps: List<&2, Hyp>, +env: Env.Env, +prefix: List<&2, Hyp>) -> Maybe<&2, AndSplit>:
  match hyps:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, +rest}:
      match ty:
        case Ast.TAnd{+a, +b}:
          +is_aff = Bool.or(Env.Env.is_type_kinded(env, a), Env.Env.is_type_kinded(env, b))
          if_b(Maybe<&2, AndSplit>, Bool.or(String.starts_with(term, "QCALL|"), Bool.not(is_aff)),
            _ => split_first_and_hyp.go(rest, env, Con{Hyp{term, Ast.TAnd{a, b}}, prefix}),
            _ => Some{AndSplit{term, a, b, List.append(&2, Hyp, List.reverse(&2, Hyp, prefix), rest)}})
        case other:
          split_first_and_hyp.go(rest, env, Con{Hyp{term, other}, prefix})

def split_first_and_hyp(+env: Env.Env, hyps: List<&2, Hyp>) -> Maybe<&2, AndSplit>:
  split_first_and_hyp.go(hyps, env, Nil{})

def split_first_or_hyp.go(hyps: List<&2, Hyp>, +prefix: List<&2, Hyp>) -> Maybe<&2, OrSplit>:
  match hyps:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, +rest}:
      match ty:
        case Ast.TOr{+a, +b}:
          if_b(Maybe<&2, OrSplit>, String.starts_with(term, "QCALL|"),
            _ => split_first_or_hyp.go(rest, Con{Hyp{term, Ast.TOr{a, b}}, prefix}),
            _ => Some{OrSplit{term, a, b, List.append(&2, Hyp, List.reverse(&2, Hyp, prefix), rest)}})
        case other:
          split_first_or_hyp.go(rest, Con{Hyp{term, other}, prefix})

def split_first_or_hyp(hyps: List<&2, Hyp>) -> Maybe<&2, OrSplit>:
  split_first_or_hyp.go(hyps, Nil{})

def split_first_exists_hyp.go(hyps: List<&2, Hyp>, +prefix: List<&2, Hyp>) -> Maybe<&2, ExSplit>:
  match hyps:
    case Nil{}: None{}
    case Con{Hyp{+term, +ty}, +rest}:
      match ty:
        case Ast.TExists{+v, +dom, +body}:
          if_b(Maybe<&2, ExSplit>, String.starts_with(term, "QCALL|"),
            _ => split_first_exists_hyp.go(rest, Con{Hyp{term, Ast.TExists{v, dom, body}}, prefix}),
            _ => Some{ExSplit{term, v, dom, body, List.append(&2, Hyp, List.reverse(&2, Hyp, prefix), rest)}})
        case other:
          split_first_exists_hyp.go(rest, Con{Hyp{term, other}, prefix})

def split_first_exists_hyp(hyps: List<&2, Hyp>) -> Maybe<&2, ExSplit>:
  split_first_exists_hyp.go(hyps, Nil{})

def drop_hyp_by_term(hyps: List<&2, Hyp>, +target_term: String) -> List<&2, Hyp>:
  match hyps:
    case Nil{}: Nil{}
    case Con{Hyp{+t, ty}, +rest}:
      if_b(List<&2, Hyp>, String.eq(t, target_term),
        _ => rest,
        _ => Con{Hyp{t, ty}, drop_hyp_by_term(rest, target_term)})

# Existential witness candidate synthesis (`Ast.TExists`)
type MentionsMode is Data:
  MMExpr{e: Ast.Expr}
  MMExprs{es: List<&2, Ast.Expr>}

def expr_mentions_go(+fuel: Nat, +v: String, mode: MentionsMode) -> Bool:
  match fuel mode:
    case 0n _: True{}
    case 1n+f MMExprs{es}:
      match es:
        case Nil{}: False{}
        case Con{h, t}:
          Bool.or(expr_mentions_go(f, v, MMExpr{h}), expr_mentions_go(f, v, MMExprs{t}))
    case 1n+f MMExpr{e}:
      match e:
        case Ast.EVar{n}: String.eq(n, v)
        case Ast.ENum{_}: False{}
        case Ast.EFrac{_, _}: False{}
        case Ast.EBin{_, l, r}: Bool.or(expr_mentions_go(f, v, MMExpr{l}), expr_mentions_go(f, v, MMExpr{r}))
        case Ast.EUn{_, a}: expr_mentions_go(f, v, MMExpr{a})
        case Ast.EField{o, _}: expr_mentions_go(f, v, MMExpr{o})
        case Ast.EApp{fn, args}: Bool.or(expr_mentions_go(f, v, MMExpr{fn}), expr_mentions_go(f, v, MMExprs{args}))
        case Ast.ETuple{es}: expr_mentions_go(f, v, MMExprs{es})
        case Ast.EList{es}: expr_mentions_go(f, v, MMExprs{es})
        case _: True{}

def expr_mentions(+v: String, e: Ast.Expr) -> Bool:
  expr_mentions_go(64n, v, MMExpr{e})

def leading_template_names_go(n: Nat, ps: List<&2, Ast.Param>) -> List<&2, String>:
  match n ps:
    case 0n _: Nil{}
    case _ Nil{}: Nil{}
    case 1n+k Con{Ast.Param{nm, _, _}, rest}:
      Con{nm, leading_template_names_go(k, rest)}

def leading_template_names(+env: Env.Env, +ps: List<&2, Ast.Param>) -> List<&2, String>:
  leading_template_names_go(count_leading_templates(env, ps), ps)

def expr_is_closed_for_tilde_go(
  +fuel: Nat,
  mode: MentionsMode,
  +locals: List<&2, Env.Pair2<String, Ast.TypeExpr>>,
  +tvars: List<&2, String>
) -> Bool:
  match fuel mode:
    case 0n _: False{}
    case 1n+f MMExprs{es}:
      match es:
        case Nil{}: True{}
        case Con{h, t}:
          Bool.and(expr_is_closed_for_tilde_go(f, MMExpr{h}, locals, tvars),
                   expr_is_closed_for_tilde_go(f, MMExprs{t}, locals, tvars))
    case 1n+f MMExpr{e}:
      match e:
        case Ast.EVar{+n}:
          if_b(Bool, Maybe.is_some(&2, Ast.TypeExpr, env_locals_lookup(locals, n)),
            _ => str_in(n, tvars),
            _ => True{})
        case Ast.ENum{_}: True{}
        case Ast.EFrac{_, _}: True{}
        case Ast.EBin{_, l, r}:
          Bool.and(expr_is_closed_for_tilde_go(f, MMExpr{l}, locals, tvars),
                   expr_is_closed_for_tilde_go(f, MMExpr{r}, locals, tvars))
        case Ast.EUn{_, a}: expr_is_closed_for_tilde_go(f, MMExpr{a}, locals, tvars)
        case Ast.EField{o, _}: expr_is_closed_for_tilde_go(f, MMExpr{o}, locals, tvars)
        case Ast.EApp{fn, args}:
          Bool.and(expr_is_closed_for_tilde_go(f, MMExpr{fn}, locals, tvars),
                   expr_is_closed_for_tilde_go(f, MMExprs{args}, locals, tvars))
        case Ast.ETuple{es}: expr_is_closed_for_tilde_go(f, MMExprs{es}, locals, tvars)
        case Ast.EList{es}: expr_is_closed_for_tilde_go(f, MMExprs{es}, locals, tvars)
        case _: False{}

def expr_is_closed_for_tilde(+ctx: EmitCtx, +tvars: List<&2, String>, e: Ast.Expr) -> Bool:
  EmitCtx{_, _, locals, _} = ctx
  expr_is_closed_for_tilde_go(64n, MMExpr{e}, locals, tvars)

def locals_of_type(locals: List<&2, Env.Pair2<String, Ast.TypeExpr>>, +ctx: EmitCtx, +target_ty: Ast.TypeExpr) -> List<&2, Ast.Expr>:
  match locals:
    case Nil{}: Nil{}
    case Con{Env.Pair2{+n, +lty}, +rest}:
      +tail = locals_of_type(rest, ctx, target_ty)
      if_b(List<&2, Ast.Expr>, Env.is_type_family_decl(lty),
        _ => tail,
        _ => if_b(List<&2, Ast.Expr>, term_matches_type(ctx, Ast.EVar{n}, target_ty),
          _ => Con{Ast.EVar{n}, tail},
          _ => tail))

def canonical_witnesses_for_head(+hd: String) -> List<&2, Ast.Expr>:
  if_b(List<&2, Ast.Expr>, String.eq(hd, "Nat"), _ => [Ast.ENum{"0"}, Ast.ENum{"1"}, Ast.ENum{"2"}], _ =>
  if_b(List<&2, Ast.Expr>, String.eq(hd, "Bool"), _ => [Ast.EVar{"True"}, Ast.EVar{"False"}], _ =>
  if_b(List<&2, Ast.Expr>, String.eq(hd, "Unit"), _ => [Ast.EVar{"tt"}], _ =>
  if_b(List<&2, Ast.Expr>, String.eq(hd, "Q"), _ => [Ast.ENum{"0"}, Ast.ENum{"1"}], _ =>
  if_b(List<&2, Ast.Expr>, String.eq(hd, "PosQ"), _ => [Ast.EVar{"posOne"}, Ast.EVar{"posHalf"}], _ =>
  if_b(List<&2, Ast.Expr>, String.eq(hd, "HQ"), _ => [Ast.EVar{"hOne"}, Ast.EVar{"hZero"}, Ast.EVar{"hI"}], _ =>
  if_b(List<&2, Ast.Expr>, String.eq(hd, "Z"), _ => [Ast.EVar{"Z.zero"}, Ast.EVar{"Z.one"}], _ =>
  if_b(List<&2, Ast.Expr>, String.eq(hd, "List"), _ => [Ast.EList{Nil{}}], _ =>
  Nil{}))))))))

type WitSubMode is Data:
  WSExpr{e: Ast.Expr}
  WSExprs{es: List<&2, Ast.Expr>}
  WSType{ty: Ast.TypeExpr}

def collect_wit_subexprs_go(+fuel: Nat, mode: WitSubMode, acc: List<&2, Ast.Expr>) -> List<&2, Ast.Expr>:
  match fuel mode:
    case 0n _: acc
    case 1n+f WSExprs{es}:
      match es:
        case Nil{}: acc
        case Con{h, t}: collect_wit_subexprs_go(f, WSExprs{t}, collect_wit_subexprs_go(f, WSExpr{h}, acc))
    case 1n+f WSExpr{e}:
      match e:
        case Ast.ENum{v}: Con{Ast.ENum{v}, acc}
        case Ast.EFrac{n, d}: Con{Ast.EFrac{n, d}, acc}
        case Ast.EVar{n}: Con{Ast.EVar{n}, acc}
        case Ast.EBin{op, +l, +r}: collect_wit_subexprs_go(f, WSExpr{r}, collect_wit_subexprs_go(f, WSExpr{l}, Con{Ast.EBin{op, l, r}, acc}))
        case Ast.EUn{op, +a}: collect_wit_subexprs_go(f, WSExpr{a}, Con{Ast.EUn{op, a}, acc})
        case Ast.EField{+o, fld}: collect_wit_subexprs_go(f, WSExpr{o}, Con{Ast.EField{o, fld}, acc})
        case Ast.EApp{+fn, +args}: collect_wit_subexprs_go(f, WSExprs{args}, collect_wit_subexprs_go(f, WSExpr{fn}, Con{Ast.EApp{fn, args}, acc}))
        case Ast.ETuple{es}: collect_wit_subexprs_go(f, WSExprs{es}, acc)
        case Ast.EList{es}: collect_wit_subexprs_go(f, WSExprs{es}, acc)
        case _: acc
    case 1n+f WSType{ty}:
      match ty:
        case Ast.TEq{l, r}: collect_wit_subexprs_go(f, WSExpr{r}, collect_wit_subexprs_go(f, WSExpr{l}, acc))
        case Ast.TPEq{l, r}: collect_wit_subexprs_go(f, WSExpr{r}, collect_wit_subexprs_go(f, WSExpr{l}, acc))
        case Ast.TLe{l, r}: collect_wit_subexprs_go(f, WSExpr{r}, collect_wit_subexprs_go(f, WSExpr{l}, acc))
        case Ast.TLt{l, r}: collect_wit_subexprs_go(f, WSExpr{r}, collect_wit_subexprs_go(f, WSExpr{l}, acc))
        case Ast.TAnd{a, b}: collect_wit_subexprs_go(f, WSType{b}, collect_wit_subexprs_go(f, WSType{a}, acc))
        case Ast.TOr{a, b}: collect_wit_subexprs_go(f, WSType{b}, collect_wit_subexprs_go(f, WSType{a}, acc))
        case Ast.TNot{p}: collect_wit_subexprs_go(f, WSType{p}, acc)
        case Ast.TArrow{_, d, c}: collect_wit_subexprs_go(f, WSType{c}, collect_wit_subexprs_go(f, WSType{d}, acc))
        case Ast.TForall{_, _, b}: collect_wit_subexprs_go(f, WSType{b}, acc)
        case Ast.TExists{_, _, b}: collect_wit_subexprs_go(f, WSType{b}, acc)
        case Ast.TPred{_, args}: collect_wit_subexprs_go(f, WSExprs{args}, acc)
        case _: acc

def collect_wit_from_hyps(hyps: List<&2, Hyp>, acc: List<&2, Ast.Expr>) -> List<&2, Ast.Expr>:
  match hyps:
    case Nil{}: acc
    case Con{Hyp{_, ty}, rest}:
      collect_wit_from_hyps(rest, collect_wit_subexprs_go(48n, WSType{ty}, acc))

def filter_wit_exprs(es: List<&2, Ast.Expr>, +ctx: EmitCtx, +v: String, +dom: Ast.TypeExpr, +dom_hd: String) -> List<&2, Ast.Expr>:
  match es:
    case Nil{}: Nil{}
    case Con{+e, +rest}:
      +tail = filter_wit_exprs(rest, ctx, v, dom, dom_hd)
      if_b(List<&2, Ast.Expr>, expr_mentions(v, e),
        _ => tail,
        _ =>
          +num_ok = Bool.and(Env.is_num_lit(e), Bool.or(String.eq(dom_hd, "Nat"), Bool.or(String.eq(dom_hd, "Q"), Bool.or(String.eq(dom_hd, "PosQ"), String.eq(dom_hd, "HQ")))))
          if_b(List<&2, Ast.Expr>, Bool.or(num_ok, term_matches_type(ctx, e, dom)),
            _ => Con{e, tail},
            _ => tail))

# For `∃ d : Nat, a + d = b` (or `d + a = b`), synthesize concrete difference `b - a`!
def nat_diff_hint_pair(+v: String, +l: Ast.Expr, +r: Ast.Expr) -> List<&2, Ast.Expr>:
  match l:
    case Ast.EBin{"+", +a, +b}:
      if_b(List<&2, Ast.Expr>, expr_eq(b, Ast.EVar{v}),
        _ => on_maybe(Nat, List<&2, Ast.Expr>, eval_ground_nat(32n, a),
          +na => on_maybe(Nat, List<&2, Ast.Expr>, eval_ground_nat(32n, r),
            +nr => if_b(List<&2, Ast.Expr>, Nat.is_le(na, nr), _ => [Ast.ENum{Nat.show(Nat.sub(nr, na))}], _ => Nil{}),
            _ => Nil{}),
          _ => Nil{}),
        _ => if_b(List<&2, Ast.Expr>, expr_eq(a, Ast.EVar{v}),
          _ => on_maybe(Nat, List<&2, Ast.Expr>, eval_ground_nat(32n, b),
            +nb => on_maybe(Nat, List<&2, Ast.Expr>, eval_ground_nat(32n, r),
              +nr => if_b(List<&2, Ast.Expr>, Nat.is_le(nb, nr), _ => [Ast.ENum{Nat.show(Nat.sub(nr, nb))}], _ => Nil{}),
              _ => Nil{}),
            _ => Nil{}),
          _ => Nil{}))
    case _: Nil{}

def nat_diff_hints(+v: String, body: Ast.TypeExpr) -> List<&2, Ast.Expr>:
  match body:
    case Ast.TEq{+l, +r}: List.append(&2, Ast.Expr, nat_diff_hint_pair(v, l, r), nat_diff_hint_pair(v, r, l))
    case Ast.TPEq{+l, +r}: List.append(&2, Ast.Expr, nat_diff_hint_pair(v, l, r), nat_diff_hint_pair(v, r, l))
    case _: Nil{}

def collect_witness_candidates(+ctx: EmitCtx, +hyps: List<&2, Hyp>, +v: String, +dom: Ast.TypeExpr, +body: Ast.TypeExpr) -> List<&2, Ast.Expr>:
  EmitCtx{+env, _, +locals, _} = ctx
  +dom_hd = Maybe.default(&2, String, Env.Env.type_head_name(env, dom), "")
  +c_locals = locals_of_type(locals, ctx, dom)
  +c_ground = canonical_witnesses_for_head(dom_hd)
  +c_diff = if_b(List<&2, Ast.Expr>, String.eq(dom_hd, "Nat"), _ => nat_diff_hints(v, body), _ => Nil{})
  +raw_sub = collect_wit_from_hyps(hyps, collect_wit_subexprs_go(48n, WSType{body}, Nil{}))
  +c_sub = filter_wit_exprs(raw_sub, ctx, v, dom, dom_hd)
  dedup_exprs(List.append(&2, Ast.Expr, c_locals, List.append(&2, Ast.Expr, c_ground, List.append(&2, Ast.Expr, c_diff, c_sub))), Nil{})

# Preserve `Nat`/`Bool`/`Unit` typing of `TEq`/`TLe`/`TLt` before substituting `v -> ENum`
def annotate_nat_body_go(+fuel: Nat, +ctx: EmitCtx, ty: Ast.TypeExpr) -> Ast.TypeExpr:
  match fuel:
    case 0n: ty
    case 1n+f:
      EmitCtx{+env, _, +locals, _} = ctx
      match ty:
        case Ast.TEq{+l, +r}:
          +eh = infer_eq_head_str(env, locals, l, r)
          if_b(Ast.TypeExpr, Bool.not(eq_is_setoid_head(eh)),
            _ => Ast.TPEq{l, r},
            _ => Ast.TEq{l, r})
        case Ast.TLe{+l, +r}:
          +eh = infer_eq_head_str(env, locals, l, r)
          if_b(Ast.TypeExpr, String.eq(eh, "Nat"),
            _ => Ast.TPred{"NatLe", Con{l, Con{r, Nil{}}}},
            _ => Ast.TLe{l, r})
        case Ast.TLt{+l, +r}:
          +eh = infer_eq_head_str(env, locals, l, r)
          if_b(Ast.TypeExpr, String.eq(eh, "Nat"),
            _ => Ast.TPred{"NatLt", Con{l, Con{r, Nil{}}}},
            _ => Ast.TLt{l, r})
        case Ast.TAnd{a, b}: Ast.TAnd{annotate_nat_body_go(f, ctx, a), annotate_nat_body_go(f, ctx, b)}
        case Ast.TOr{a, b}: Ast.TOr{annotate_nat_body_go(f, ctx, a), annotate_nat_body_go(f, ctx, b)}
        case Ast.TNot{p}: Ast.TNot{annotate_nat_body_go(f, ctx, p)}
        case Ast.TArrow{b, d, c}: Ast.TArrow{b, annotate_nat_body_go(f, ctx, d), annotate_nat_body_go(f, ctx, c)}
        case other: other

def annotate_nat_body(+ctx: EmitCtx, ty: Ast.TypeExpr) -> Ast.TypeExpr:
  annotate_nat_body_go(32n, ctx, ty)

type ProveMode is Data:
  PMGoal{ctx: EmitCtx, hyps: List<&2, Hyp>, goal: Ast.TypeExpr, vidx: Nat, cdepth: Nat, allow_match: Bool}
  PMGoalSat{ctx: EmitCtx, hyps: List<&2, Hyp>, goal: Ast.TypeExpr, vidx: Nat, cdepth: Nat, allow_match: Bool}
  PMChainList{ctx: EmitCtx, hyps: List<&2, Hyp>, goal: Ast.TypeExpr, cands: List<&2, HornCand>, vidx: Nat, cdepth: Nat}
  PMFillParams{
    ctx: EmitCtx,
    hyps: List<&2, Hyp>,
    sub: List<&2, Pair2<String, Ast.Expr>>,
    rem: List<&2, Ast.Param>,
    rem_tilde: Nat,
    acc_args: List<&2, String>,
    vidx: Nat,
    cdepth: Nat
  }
  PMTryWitnesses{
    ctx: EmitCtx,
    hyps: List<&2, Hyp>,
    v: String,
    dom: Ast.TypeExpr,
    body_ann: Ast.TypeExpr,
    orig_body: Ast.TypeExpr,
    cands: List<&2, Ast.Expr>,
    vidx: Nat,
    cdepth: Nat,
    allow_match: Bool
  }
  PMTryNotElim{
    ctx: EmitCtx,
    scan: List<&2, Hyp>,
    all_hyps: List<&2, Hyp>,
    vidx: Nat,
    cdepth: Nat
  }
  PMTryFallback{
    ctx: EmitCtx,
    hyps: List<&2, Hyp>,
    goal: Ast.TypeExpr,
    vidx: Nat,
    cdepth: Nat,
    allow_match: Bool
  }
  PMTryAndSplit{
    ctx: EmitCtx,
    hyps: List<&2, Hyp>,
    goal: Ast.TypeExpr,
    aspl: AndSplit,
    vidx: Nat,
    cdepth: Nat
  }
  PMTryOrSplit{
    ctx: EmitCtx,
    hyps: List<&2, Hyp>,
    goal: Ast.TypeExpr,
    os: OrSplit,
    vidx: Nat,
    cdepth: Nat
  }
  PMTryExSplit{
    ctx: EmitCtx,
    hyps: List<&2, Hyp>,
    goal: Ast.TypeExpr,
    es: ExSplit,
    vidx: Nat,
    cdepth: Nat
  }
  PMFallbackChain{
    ctx: EmitCtx,
    hyps: List<&2, Hyp>,
    goal: Ast.TypeExpr,
    vidx: Nat,
    cdepth: Nat
  }

type ProveOut is Data:
  POutOne{res: Result<&2, &2, String, String>}
  POutArgs{res: Maybe<&2, List<&2, String>>}

def unwrap_pout_one(o: ProveOut) -> Result<&2, &2, String, String>:
  match o:
    case POutOne{r}: r
    case _: Fail{"internal proof engine error"}

def unwrap_pout_args(o: ProveOut) -> Maybe<&2, List<&2, String>>:
  match o:
    case POutArgs{m}: m
    case _: None{}

def prove_atomic_norm(ng: Ast.TypeExpr, +ctx: EmitCtx, +hyps2: List<&2, Hyp>) -> Maybe<&2, String>:
  match ng:
    case Ast.TPEq{+l, +r}:
      Maybe.or(&2, String, try_ground_nat_eq(l, r), try_ground_bool_eq(l, r))
    case Ast.TEq{+l, +r}:
      EmitCtx{+env, _, +locals, _} = ctx
      +eh = infer_eq_head_str(env, locals, l, r)
      if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
        _ => try_ground_nat_eq(l, r),
        _ => if_b(Maybe<&2, String>, String.eq(eh, "Bool"),
          _ => try_ground_bool_eq(l, r),
          _ => if_b(Maybe<&2, String>, String.eq(eh, "Q"),
            _ => Maybe.or(&2, String, try_ground_q_eq(ctx, l, r), solve_q_eq_reflective(ctx, hyps2, l, r)),
            _ => if_b(Maybe<&2, String>, String.eq(eh, "HQ"),
              _ => Maybe.or(&2, String, try_ground_hq_eq(ctx, l, r), solve_hq_eq_reflective(ctx, hyps2, l, r)),
              _ => if_b(Maybe<&2, String>, String.eq(eh, "PosQ"),
                _ => Maybe.or(&2, String, try_ground_posq_eq(ctx, l, r), solve_posq_eq_bridge(ctx, hyps2, l, r)),
                _ => None{})))))
    case Ast.TLe{+l, +r}:
      EmitCtx{+env, _, +locals, _} = ctx
      +eh = infer_eq_head_str(env, locals, l, r)
      if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
        _ => try_symbolic_nat_le(ctx, l, r),
        _ => if_b(Maybe<&2, String>, String.eq(eh, "PosQ"),
          _ => Maybe.or(&2, String, try_ground_posq_le(ctx, l, r), solve_posq_le_bridge(ctx, hyps2, l, r)),
          _ => Maybe.or(&2, String, try_ground_q_le(ctx, l, r), solve_q_le_reflective(ctx, hyps2, l, r))))
    case Ast.TLt{+l, +r}:
      EmitCtx{+env, _, +locals, _} = ctx
      +eh = infer_eq_head_str(env, locals, l, r)
      if_b(Maybe<&2, String>, String.eq(eh, "Nat"),
        _ => try_symbolic_nat_lt(ctx, l, r),
        _ => Maybe.or(&2, String, try_ground_q_lt(ctx, l, r), solve_q_lt_reflective(ctx, hyps2, l, r)))
    case Ast.TPred{+n, Con{+l, Con{+r, Nil{}}}}:
      if_b(Maybe<&2, String>, Bool.or(String.eq(n, "NatLe"), String.eq(n, "Nat.le")),
        _ => try_symbolic_nat_le(ctx, l, r),
        _ => if_b(Maybe<&2, String>, Bool.or(String.eq(n, "NatLt"), String.eq(n, "Nat.lt")),
          _ => try_symbolic_nat_lt(ctx, l, r),
          _ => None{}))
    case Ast.TBot{}:
      Maybe.or(&2, String, try_direct_contradiction(ctx, hyps2, hyps2), solve_refute_reflective(ctx, hyps2))
    case _:
      None{}

def is_tbot_ty(ty: Ast.TypeExpr) -> Bool:
  match ty:
    case Ast.TBot{}: True{}
    case _: False{}

def extract_not_inner(ty: Ast.TypeExpr) -> Maybe<&2, Ast.TypeExpr>:
  match ty:
    case Ast.TNot{inner}: Some{inner}
    case Ast.TArrow{_, inner, Ast.TBot{}}: Some{inner}
    case _: None{}

def prove_atomic(+ctx: EmitCtx, +hyps: List<&2, Hyp>, +goal: Ast.TypeExpr) -> Maybe<&2, String>:
  on_maybe(String, Maybe<&2, String>, try_find_hyp_exact(hyps, goal),
    +p => Some{p},
    _ => on_maybe(String, Maybe<&2, String>, try_direct_contradiction(ctx, hyps, hyps),
      +ebot => if_b(Maybe<&2, String>, is_tbot_ty(goal),
        _ => Some{ebot},
        _ => Some{"B.Empty.elim(" ++ emit_type(ctx, goal) ++ ", " ++ ebot ++ ")"}),
      _ => on_maybe(String, Maybe<&2, String>, try_direct_refl(ctx, goal),
        +pr => Some{pr},
        _ => on_maybe(String, Maybe<&2, String>, try_direct_derived(hyps, ctx, goal),
          +pd => Some{pd},
          _ => on_maybe(String, Maybe<&2, String>, try_eq_trans(ctx, hyps, goal),
            +pe => Some{pe},
            _ => on_maybe(String, Maybe<&2, String>, try_le_trans(ctx, hyps, goal),
              +pl => Some{pl},
              _ =>
                +terms = dedup_exprs(collect_subexprs_type(64n, goal, Nil{}), Nil{})
                +hyps2 = instantiate_qhyps(hyps, ctx, terms, hyps)
                prove_atomic_norm(norm_prop(goal), ctx, hyps2)))))))

def prove_core(+fuel: Nat, +tvars: List<&2, String>, mode: ProveMode) -> ProveOut:
  match fuel mode:
    case 0n PMGoal{_, _, _, _, _, _}: POutOne{Fail{"proof search fuel exhausted"}}
    case 0n PMGoalSat{_, _, _, _, _, _}: POutOne{Fail{"proof search fuel exhausted"}}
    case 0n PMChainList{_, _, _, _, _, _}: POutOne{Fail{"backward-chaining fuel exhausted"}}
    case 0n PMFillParams{_, _, _, _, _, _, _, _}: POutArgs{None{}}
    case 0n PMTryWitnesses{_, _, _, _, _, _, _, _, _, _}: POutOne{Fail{"witness synthesis fuel exhausted"}}
    case 0n PMTryNotElim{_, _, _, _, _}: POutOne{Fail{"negation elimination fuel exhausted"}}
    case 0n PMTryFallback{_, _, _, _, _, _}: POutOne{Fail{"proof fallback fuel exhausted"}}
    case 0n PMTryAndSplit{_, _, _, _, _, _}: POutOne{Fail{"and-split fuel exhausted"}}
    case 0n PMTryOrSplit{_, _, _, _, _, _}: POutOne{Fail{"or-split fuel exhausted"}}
    case 0n PMTryExSplit{_, _, _, _, _, _}: POutOne{Fail{"exists-split fuel exhausted"}}
    case 0n PMFallbackChain{_, _, _, _, _}: POutOne{Fail{"fallback chain fuel exhausted"}}

    case 1n+f PMGoal{+ctx, +hyps0, goal, +vidx, +cdepth, +am}:
      prove_core(f, tvars, PMGoalSat{ctx, saturate_mp_hyps(ctx, hyps0), goal, vidx, cdepth, am})

    case 1n+f PMGoalSat{+ctx, +hyps, goal, +vidx, +cdepth, +am}:
      match goal:
        case Ast.TTop{}:
          POutOne{Done{"Unit{}"}}
        case Ast.TAnd{+a, +b}:
          on_maybe(String, ProveOut, try_find_hyp_exact(hyps, Ast.TAnd{a, b}),
            +p => POutOne{Done{p}},
            _ => on_maybe(String, ProveOut, try_direct_contradiction(ctx, hyps, hyps),
              +ebot => POutOne{Done{"B.Empty.elim(" ++ emit_type(ctx, Ast.TAnd{a, b}) ++ ", " ++ ebot ++ ")"}},
              _ => on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx, hyps, a, vidx, cdepth, False{}})),
                +pa => on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx, hyps, b, vidx, cdepth, False{}})),
                  +pb => POutOne{Done{"B.AndIntro{" ++ pa ++ ", " ++ pb ++ "}"}},
                  +_ => prove_core(f, tvars, PMTryFallback{ctx, hyps, Ast.TAnd{a, b}, vidx, cdepth, am})),
                +_ => prove_core(f, tvars, PMTryFallback{ctx, hyps, Ast.TAnd{a, b}, vidx, cdepth, am}))))
        case Ast.TOr{+a, +b}:
          on_maybe(String, ProveOut, try_find_hyp_exact(hyps, Ast.TOr{a, b}),
            +p => POutOne{Done{p}},
            _ => on_maybe(String, ProveOut, try_direct_contradiction(ctx, hyps, hyps),
              +ebot => POutOne{Done{"B.Empty.elim(" ++ emit_type(ctx, Ast.TOr{a, b}) ++ ", " ++ ebot ++ ")"}},
              _ => on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx, hyps, a, vidx, cdepth, False{}})),
                +pa => POutOne{Done{"B.OrL{" ++ pa ++ "}"}},
                +_ => on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx, hyps, b, vidx, cdepth, False{}})),
                  +pb => POutOne{Done{"B.OrR{" ++ pb ++ "}"}},
                  +_ => prove_core(f, tvars, PMTryFallback{ctx, hyps, Ast.TOr{a, b}, vidx, cdepth, am})))))
        case Ast.TExists{+v, +dom, +body}:
          on_maybe(String, ProveOut, try_find_hyp_exact(hyps, Ast.TExists{v, dom, body}),
            +p => POutOne{Done{p}},
            _ => on_maybe(String, ProveOut, try_direct_contradiction(ctx, hyps, hyps),
              +ebot => POutOne{Done{"B.Empty.elim(" ++ emit_type(ctx, Ast.TExists{v, dom, body}) ++ ", " ++ ebot ++ ")"}},
              _ =>
                +ctx_v = EmitCtx.add_local(ctx, v, dom)
                +body_ann = annotate_nat_body(ctx_v, body)
                +cands = collect_witness_candidates(ctx, hyps, v, dom, body)
                prove_core(f, tvars, PMTryWitnesses{ctx, hyps, v, dom, body_ann, body, cands, vidx, cdepth, am})))
        case Ast.TForall{+v, +dom, +cod}:
          +env = EmitCtx.env(ctx)
          +ctx2 = EmitCtx.add_local(ctx, v, dom)
          +hyps1 = extract_var_struct_hyps(ctx2, v, dom, hyps)
          +hyps2 = if_b(List<&2, Hyp>, is_prop_or_hyp_type(ctx2, dom),
                     _ => add_hyp(ctx2, sanitize_ident(v), dom, hyps1),
                     _ => hyps1)
          +pfx = if_b(String, is_param_data_kinded(env, dom), _ => "+", _ => "")
          on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx2, hyps2, cod, 1n+vidx, cdepth, False{}})),
            +pb => POutOne{Done{pfx ++ sanitize_ident(v) ++ " =>\n" ++ indent_block(pb, "  ")}},
            +eb => if_b(ProveOut, am,
              _ => prove_core(f, tvars, PMTryFallback{ctx, hyps, Ast.TForall{v, dom, cod}, vidx, cdepth, True{}}),
              _ => POutOne{Fail{eb}}))
        case Ast.TArrow{+b, +dom, +cod}:
          +env = EmitCtx.env(ctx)
          +v = if_b(String, String.is_empty(b), _ => "_h" ++ Nat.show(vidx), _ => b)
          +ctx2 = EmitCtx.add_local(ctx, v, dom)
          +hyps1 = extract_var_struct_hyps(ctx2, v, dom, hyps)
          +hyps2 = if_b(List<&2, Hyp>, is_prop_or_hyp_type(ctx2, dom),
                     _ => add_hyp(ctx2, sanitize_ident(v), dom, hyps1),
                     _ => hyps1)
          +pfx = if_b(String, is_param_data_kinded(env, dom), _ => "+", _ => "")
          on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx2, hyps2, cod, 1n+vidx, cdepth, False{}})),
            +pb => POutOne{Done{pfx ++ sanitize_ident(v) ++ " =>\n" ++ indent_block(pb, "  ")}},
            +eb => if_b(ProveOut, am,
              _ => prove_core(f, tvars, PMTryFallback{ctx, hyps, Ast.TArrow{b, dom, cod}, vidx, cdepth, True{}}),
              _ => POutOne{Fail{eb}}))
        case Ast.TNot{+p}:
          on_maybe(String, ProveOut, try_find_hyp_exact(hyps, Ast.TNot{p}),
            +hp => POutOne{Done{hp}},
            _ =>
              +env = EmitCtx.env(ctx)
              +hv = "_hneg" ++ Nat.show(vidx)
              +ctx2 = EmitCtx.add_local(ctx, hv, p)
              +hyps2 = add_hyp(ctx2, hv, p, hyps)
              +pfx = if_b(String, is_param_data_kinded(env, p), _ => "+", _ => "")
              on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx2, hyps2, Ast.TBot{}, 1n+vidx, cdepth, False{}})),
                +pb => POutOne{Done{pfx ++ hv ++ " =>\n" ++ indent_block(pb, "  ")}},
                +eb => if_b(ProveOut, am,
                  _ => prove_core(f, tvars, PMTryFallback{ctx, hyps, Ast.TNot{p}, vidx, cdepth, True{}}),
                  _ => POutOne{Fail{eb}})))
        case +other_goal:
          on_maybe(String, ProveOut, prove_atomic(ctx, hyps, other_goal),
            +pf => POutOne{Done{pf}},
            _ => prove_core(f, tvars, PMTryFallback{ctx, hyps, other_goal, vidx, cdepth, am}))

    case 1n+f PMTryWitnesses{+ctx, +hyps, +v, +dom, +body_ann, +orig_body, cands, +vidx, +cdepth, +am}:
      match cands:
        case Nil{}:
          prove_core(f, tvars, PMTryFallback{ctx, hyps, Ast.TExists{v, dom, orig_body}, vidx, cdepth, am})
        case Con{+w, +rest}:
          +env = EmitCtx.env(ctx)
          +goal_w = subst_type(Nil{}, Con{Pair2{v, w}, Nil{}}, body_ann)
          on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx, hyps, goal_w, vidx, 1n+cdepth, False{}})),
            +pf_w =>
              +dom_hd = Maybe.default(&2, String, Env.Env.type_head_name(env, dom), "")
              +w_s = emit_expr(ctx, w, dom_hd)
              POutOne{Done{"B.ExIntro{" ++ w_s ++ ", " ++ pf_w ++ "}"}},
            +_ => prove_core(f, tvars, PMTryWitnesses{ctx, hyps, v, dom, body_ann, orig_body, rest, vidx, cdepth, am}))

    case 1n+f PMTryNotElim{+ctx, scan, +all_hyps, +vidx, +cdepth}:
      match scan:
        case Nil{}:
          +env = EmitCtx.env(ctx)
          +c1 = collect_horn_from_hyps(all_hyps)
          +c2 = collect_horn_from_laws(Env.Env.laws(env), ctx)
          prove_core(f, tvars, PMChainList{ctx, all_hyps, Ast.TBot{}, List.append(&2, HornCand, c1, c2), vidx, 1n+cdepth})
        case Con{Hyp{+term, +ty}, +rest}:
          if_b(ProveOut, String.starts_with(term, "QCALL|"),
            _ => prove_core(f, tvars, PMTryNotElim{ctx, rest, all_hyps, vidx, cdepth}),
            _ => on_maybe(Ast.TypeExpr, ProveOut, extract_not_inner(ty),
              +inner =>
                +rem = drop_hyp_by_term(all_hyps, term)
                on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx, rem, inner, vidx, 1n+cdepth, False{}})),
                  +pf_in => POutOne{Done{term ++ "(" ++ pf_in ++ ")"}},
                  +_ => prove_core(f, tvars, PMTryNotElim{ctx, rest, all_hyps, vidx, cdepth})),
              _ => prove_core(f, tvars, PMTryNotElim{ctx, rest, all_hyps, vidx, cdepth})))

    case 1n+f PMTryFallback{+ctx, +hyps, +goal, +vidx, +cdepth, +am}:
      +env = EmitCtx.env(ctx)
      if_b(ProveOut, Nat.is_lt(cdepth, 5n),
        _ => if_b(ProveOut, am,
          _ => on_maybe(AndSplit, ProveOut, split_first_and_hyp(env, hyps),
            +aspl => prove_core(f, tvars, PMTryAndSplit{ctx, hyps, goal, aspl, vidx, cdepth}),
            _ => on_maybe(OrSplit, ProveOut, split_first_or_hyp(hyps),
              +os => prove_core(f, tvars, PMTryOrSplit{ctx, hyps, goal, os, vidx, cdepth}),
              _ => on_maybe(ExSplit, ProveOut, split_first_exists_hyp(hyps),
                +es => prove_core(f, tvars, PMTryExSplit{ctx, hyps, goal, es, vidx, cdepth}),
                _ => prove_core(f, tvars, PMFallbackChain{ctx, hyps, goal, vidx, cdepth})))),
          _ => prove_core(f, tvars, PMFallbackChain{ctx, hyps, goal, vidx, cdepth})),
        _ => POutOne{Fail{"unable to synthesize proof for goal: " ++ emit_type(ctx, goal)}})

    case 1n+f PMTryAndSplit{+ctx, +hyps, +goal, AndSplit{+aterm, +aa, +ab, +arem}, +vidx, +cdepth}:
      +env = EmitCtx.env(ctx)
      +ha = "_ha" ++ Nat.show(vidx)
      +hb = "_hb" ++ Nat.show(vidx)
      +pa_pfx = if_b(String, Env.Env.is_data_kinded(env, aa), _ => "+", _ => "")
      +pb_pfx = if_b(String, Env.Env.is_data_kinded(env, ab), _ => "+", _ => "")
      +ctx_a = EmitCtx.add_local(EmitCtx.add_local(ctx, ha, aa), hb, ab)
      +hyps_a = add_hyp(ctx_a, hb, ab, add_hyp(ctx_a, ha, aa, arem))
      on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx_a, hyps_a, goal, 1n+vidx, 1n+cdepth, True{}})),
        +pa => POutOne{Done{"match " ++ aterm ++ ":\n  case B.AndIntro{" ++ pa_pfx ++ ha ++ ", " ++ pb_pfx ++ hb ++ "}:\n" ++ indent_block(pa, "    ")}},
        +_ => prove_core(f, tvars, PMFallbackChain{ctx, hyps, goal, vidx, cdepth}))

    case 1n+f PMTryOrSplit{+ctx, +hyps, +goal, OrSplit{+oterm, +oa, +ob, +orem}, +vidx, +cdepth}:
      +env = EmitCtx.env(ctx)
      +hl = "_hl" ++ Nat.show(vidx)
      +hr = "_hr" ++ Nat.show(vidx)
      +pa_pfx = if_b(String, Env.Env.is_data_kinded(env, oa), _ => "+", _ => "")
      +pb_pfx = if_b(String, Env.Env.is_data_kinded(env, ob), _ => "+", _ => "")
      +ctx_l = EmitCtx.add_local(ctx, hl, oa)
      +hyps_l = add_hyp(ctx_l, hl, oa, orem)
      +ctx_r = EmitCtx.add_local(ctx, hr, ob)
      +hyps_r = add_hyp(ctx_r, hr, ob, orem)
      on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx_l, hyps_l, goal, 1n+vidx, 1n+cdepth, True{}})),
        +pl => on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx_r, hyps_r, goal, 1n+vidx, 1n+cdepth, True{}})),
          +pr => POutOne{Done{"match " ++ oterm ++ ":\n  case B.OrL{" ++ pa_pfx ++ hl ++ "}:\n" ++ indent_block(pl, "    ") ++ "\n  case B.OrR{" ++ pb_pfx ++ hr ++ "}:\n" ++ indent_block(pr, "    ")}},
          +_ => prove_core(f, tvars, PMFallbackChain{ctx, hyps, goal, vidx, cdepth})),
        +_ => prove_core(f, tvars, PMFallbackChain{ctx, hyps, goal, vidx, cdepth}))

    case 1n+f PMTryExSplit{+ctx, +hyps, +goal, ExSplit{+eterm, +ev, +edom, +ebody, +erem}, +vidx, +cdepth}:
      +env = EmitCtx.env(ctx)
      +wv = sanitize_ident(ev) ++ "_" ++ Nat.show(vidx)
      +hp = "_hex" ++ Nat.show(vidx)
      +ebody_sub = subst_type(Nil{}, Con{Pair2{ev, Ast.EVar{wv}}, Nil{}}, ebody)
      +pw_pfx = if_b(String, Env.Env.is_data_kinded(env, edom), _ => "+", _ => "")
      +pp_pfx = if_b(String, Env.Env.is_data_kinded(env, ebody_sub), _ => "+", _ => "")
      +ctx_e = EmitCtx.add_local(EmitCtx.add_local(ctx, wv, edom), hp, ebody_sub)
      +hyps_e = add_hyp(ctx_e, hp, ebody_sub, extract_var_struct_hyps(ctx_e, wv, edom, erem))
      on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx_e, hyps_e, goal, 1n+vidx, 1n+cdepth, True{}})),
        +pe => POutOne{Done{"match " ++ eterm ++ ":\n  case B.ExIntro{" ++ pw_pfx ++ wv ++ ", " ++ pp_pfx ++ hp ++ "}:\n" ++ indent_block(pe, "    ")}},
        +_ => prove_core(f, tvars, PMFallbackChain{ctx, hyps, goal, vidx, cdepth}))

    case 1n+f PMFallbackChain{+ctx, +hyps, +goal, +vidx, +cdepth}:
      +env = EmitCtx.env(ctx)
      if_b(ProveOut, is_tbot_ty(goal),
        _ => prove_core(f, tvars, PMTryNotElim{ctx, hyps, hyps, vidx, cdepth}),
        _ =>
          +c1 = collect_horn_from_hyps(hyps)
          +c2 = collect_horn_from_laws(Env.Env.laws(env), ctx)
          prove_core(f, tvars, PMChainList{ctx, hyps, goal, List.append(&2, HornCand, c1, c2), vidx, 1n+cdepth}))

    case 1n+f PMChainList{+ctx, +hyps, +goal, cands, +vidx, +cdepth}:
      match cands:
        case Nil{}:
          POutOne{Fail{"unable to synthesize proof for goal: " ++ emit_type(ctx, goal)}}
        case Con{HornCand{+head, +pargs, +nt, +ps, +concl}, +rest}:
          +vars = param_names_all(ps)
          on_maybe(List<&2, Pair2<String, Ast.Expr>>, ProveOut, unify_go(64n, UMType{concl, goal}, vars, Nil{}),
            +sub => on_maybe(List<&2, String>, ProveOut, unwrap_pout_args(prove_core(f, tvars, PMFillParams{ctx, hyps, sub, ps, nt, Nil{}, vidx, cdepth})),
              +args =>
                +args_t = prepend_tilde_args(nt, args)
                POutOne{Done{format_qcall(head, pargs, args_t)}},
              _ => prove_core(f, tvars, PMChainList{ctx, hyps, goal, rest, vidx, cdepth})),
            _ => prove_core(f, tvars, PMChainList{ctx, hyps, goal, rest, vidx, cdepth}))

    case 1n+f PMFillParams{+ctx, +hyps, +sub, rem, +rt, +acc_args, +vidx, +cdepth}:
      match rem:
        case Nil{}: POutArgs{Some{List.reverse(&2, String, acc_args)}}
        case Con{Ast.Param{+pn, +pty, _}, +rest}:
          +env = EmitCtx.env(ctx)
          +next_rt = Nat.sub(rt, 1n)
          if_b(ProveOut, is_prop_or_hyp_type(ctx, pty),
            _ =>
              +sub_goal = subst_type(Nil{}, sub, pty)
              on_maybe(Ast.Expr, ProveOut, expr_lookup(sub, pn),
                +bound_e =>
                  +bs = emit_expr(ctx, bound_e, "")
                  if_b(ProveOut, Maybe.is_some(&2, String, try_find_hyp_exact(hyps, sub_goal)),
                    _ => prove_core(f, tvars, PMFillParams{ctx, hyps, sub, rest, next_rt, Con{bs, acc_args}, vidx, cdepth}),
                    _ => on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx, hyps, sub_goal, vidx, cdepth, False{}})),
                      +pf => prove_core(f, tvars, PMFillParams{ctx, hyps, sub, rest, next_rt, Con{pf, acc_args}, vidx, cdepth}),
                      +_ => POutArgs{None{}})),
                _ => on_result(String, String, ProveOut, unwrap_pout_one(prove_core(f, tvars, PMGoal{ctx, hyps, sub_goal, vidx, cdepth, False{}})),
                  +pf => prove_core(f, tvars, PMFillParams{ctx, hyps, sub, rest, next_rt, Con{pf, acc_args}, vidx, cdepth}),
                  +_ => POutArgs{None{}})),
            _ => on_maybe(Ast.Expr, ProveOut, expr_lookup(sub, pn),
              +val_e =>
                +tilde_ok = if_b(Bool, Nat.is_gt(rt, 0n),
                              _ => expr_is_closed_for_tilde(ctx, tvars, val_e),
                              _ => True{})
                if_b(ProveOut, tilde_ok,
                  _ =>
                    +phint = Maybe.default(&2, String, Env.Env.type_head_name(env, pty), "")
                    +arg_s = emit_expr(ctx, val_e, phint)
                    prove_core(f, tvars, PMFillParams{ctx, hyps, sub, rest, next_rt, Con{arg_s, acc_args}, vidx, cdepth}),
                  _ => POutArgs{None{}}),
              _ => POutArgs{None{}}))

# --- Automatic Top-Level `match` Destructuring for `HQ` / `CQ` Parameters ---
# In Bend 2, `B.HQ.w(W)`, `B.HQ.norm_sq(W)`, `B.HQ.mul(a, b)`, `B.HQ.wilson(W)`
# only reduce definitionally when `W` has been destructured by `match W ...:`!
# After matching `W` to `B.HQ{+W__w, +W__x, +W__y, +W__z}`, we immediately rebind
# `+W = {B.HQ{W__w, W__x, W__y, W__z} : B.HQ}` so every expression mentioning `W`
# works unmodified AND reduces definitionally!

def param_needs_destruct(+env: Env.Env, p: Ast.Param) -> Bool:
  Ast.Param{_, ty, _} = p
  +h = Env.Env.type_head_name(env, ty)
  Bool.or(Env.head_is(h, "HQ"), Env.head_is(h, "CQ"))

def any_param_needs_destruct(+env: Env.Env, ps: List<&2, Ast.Param>) -> Bool:
  match ps:
    case Nil{}: False{}
    case Con{p, rest}:
      Bool.or(param_needs_destruct(env, p), any_param_needs_destruct(env, rest))

def collect_match_params(ps: List<&2, Ast.Param>, +env: Env.Env, +ntilde: Nat, +started: Bool) -> List<&2, Ast.Param>:
  match ps ntilde:
    case Nil{} _: Nil{}
    case Con{_, rest} 1n+p:
      collect_match_params(rest, env, p, started)
    case Con{+hd, +rest} 0n:
      if_b(List<&2, Ast.Param>, started,
        _ => Con{hd, collect_match_params(rest, env, 0n, True{})},
        _ => if_b(List<&2, Ast.Param>, param_needs_destruct(env, hd),
          _ => Con{hd, collect_match_params(rest, env, 0n, True{})},
          _ => collect_match_params(rest, env, 0n, False{})))

def build_match_scruts(ps: List<&2, Ast.Param>) -> List<&2, String>:
  match ps:
    case Nil{}: Nil{}
    case Con{Ast.Param{n, _, _}, rest}:
      Con{sanitize_ident(n), build_match_scruts(rest)}

def build_match_pats(+env: Env.Env, ps: List<&2, Ast.Param>) -> List<&2, String>:
  match ps:
    case Nil{}: Nil{}
    case Con{Ast.Param{+n, +ty, _}, rest}:
      +sn = sanitize_ident(n)
      +h = Env.Env.type_head_name(env, ty)
      +pat = if_b(String, Env.head_is(h, "HQ"),
               _ => "B.HQ{+" ++ sn ++ "__w, +" ++ sn ++ "__x, +" ++ sn ++ "__y, +" ++ sn ++ "__z}",
               _ => if_b(String, Env.head_is(h, "CQ"),
                 _ => "B.CQ{+" ++ sn ++ "__re, +" ++ sn ++ "__im}",
                 _ => if_b(String, is_param_data_kinded(env, ty), _ => "+" ++ sn, _ => sn)))
      Con{pat, build_match_pats(env, rest)}

def build_rebind_lines(+env: Env.Env, ps: List<&2, Ast.Param>) -> List<&2, String>:
  match ps:
    case Nil{}: Nil{}
    case Con{Ast.Param{+n, +ty, _}, rest}:
      +sn = sanitize_ident(n)
      +h = Env.Env.type_head_name(env, ty)
      +tail = build_rebind_lines(env, rest)
      if_b(List<&2, String>, Env.head_is(h, "HQ"),
        _ => Con{"+" ++ sn ++ " = {B.HQ{" ++ sn ++ "__w, " ++ sn ++ "__x, " ++ sn ++ "__y, " ++ sn ++ "__z} : B.HQ}", tail},
        _ => if_b(List<&2, String>, Env.head_is(h, "CQ"),
          _ => Con{"+" ++ sn ++ " = {B.CQ{" ++ sn ++ "__re, " ++ sn ++ "__im} : B.CQ}", tail},
          _ => tail))

def wrap_destruct_params(+env: Env.Env, +params: List<&2, Ast.Param>, +body: String) -> String:
  +nt = count_leading_templates(env, params)
  +mps = collect_match_params(params, env, nt, False{})
  if_b(String, List.is_empty(&2, Ast.Param, mps),
    _ => body,
    _ =>
      +scruts = String.join(build_match_scruts(mps), " ")
      +pats = String.join(build_match_pats(env, mps), " ")
      +rebinds = build_rebind_lines(env, mps)
      +inner = if_b(String, List.is_empty(&2, String, rebinds),
                 _ => body,
                 _ => String.join(rebinds, "\n") ++ "\n" ++ body)
      "match " ++ scruts ++ ":\n  case " ++ pats ++ ":\n" ++ indent_block(inner, "    "))

# Build initial hypothesis list from `params`
def init_hyps_from_params(ps: List<&2, Ast.Param>, +ctx: EmitCtx, +acc: List<&2, Hyp>) -> List<&2, Hyp>:
  match ps:
    case Nil{}: acc
    case Con{Ast.Param{+n, +ty, _}, rest}:
      +acc1 = extract_var_struct_hyps(ctx, n, ty, acc)
      +acc2 = if_b(List<&2, Hyp>, is_prop_or_hyp_type(ctx, ty),
                _ => add_hyp(ctx, sanitize_ident(n), ty, acc1),
                _ => acc1)
      init_hyps_from_params(rest, ctx, acc2)

# ----------------------------------------------------------------------------
# 8. Public Entrypoints (`synthesize_proof`, `synthesize_proof_in_mod`,
#    `synthesize_witness_field`)
# ----------------------------------------------------------------------------

def synthesize_proof_in_mod(
  +env: Env.Env,
  +cur_mod: String,
  +params: List<&2, Ast.Param>,
  +goal: Ast.TypeExpr
) -> Result<&2, &2, String, String>:
  +locals = Env.Env.params_to_locals(params)
  +ctx = {EmitCtx{env, cur_mod, locals, Nil{}} : EmitCtx}
  +hyps = init_hyps_from_params(params, ctx, Nil{})
  +am0 = Bool.not(any_param_needs_destruct(env, params))
  +tvars = leading_template_names(env, params)
  on_result(String, String, Result<&2, &2, String, String>,
    unwrap_pout_one(prove_core(512n, tvars, PMGoal{ctx, hyps, goal, 0n, 0n, am0})),
    +body => Done{wrap_destruct_params(env, params, body)},
    +err => Fail{err})

def synthesize_proof(
  +env: Env.Env,
  +params: List<&2, Ast.Param>,
  +goal: Ast.TypeExpr
) -> Result<&2, &2, String, String>:
  synthesize_proof_in_mod(env, "", params, goal)

# Build type & expression substitution maps from a `DWitness`'s field assignments
def expr_to_type_expr(e: Ast.Expr) -> Maybe<&2, Ast.TypeExpr>:
  match e:
    case Ast.EVar{n}: Some{Ast.TName{n}}
    case Ast.EField{obj, fld}:
      on_maybe(String, Maybe<&2, Ast.TypeExpr>, Env.expr_to_dotted_name(Ast.EField{obj, fld}),
        +dn => Some{Ast.TName{dn}},
        _ => None{})
    case _: None{}

def assigns_to_esub(as: List<&2, Ast.FieldAssign>) -> List<&2, Pair2<String, Ast.Expr>>:
  match as:
    case Nil{}: Nil{}
    case Con{Ast.FieldAssign{n, val}, rest}:
      Con{Pair2{n, val}, assigns_to_esub(rest)}

def assigns_to_tsub(as: List<&2, Ast.FieldAssign>, +all_fs: List<&2, Ast.FieldDecl>) -> List<&2, Pair2<String, Ast.TypeExpr>>:
  match as:
    case Nil{}: Nil{}
    case Con{Ast.FieldAssign{+n, val}, rest}:
      +tail = assigns_to_tsub(rest, all_fs)
      on_maybe(Ast.TypeExpr, List<&2, Pair2<String, Ast.TypeExpr>>, Env.find_field_in(all_fs, n),
        +fty =>
          if_b(List<&2, Pair2<String, Ast.TypeExpr>>, Env.is_type_family_decl(fty),
            _ => on_maybe(Ast.TypeExpr, List<&2, Pair2<String, Ast.TypeExpr>>, expr_to_type_expr(val),
              +te => Con{Pair2{n, te}, tail},
              _ => tail),
            _ => tail),
        _ => tail)

def synthesize_witness_field(
  +env: Env.Env,
  +cur_mod: String,
  +wparams: List<&2, Ast.Param>,
  +sinfo: Env.StructInfo,
  +target_ty: Ast.TypeExpr,
  +assigns: List<&2, Ast.FieldAssign>,
  +field: Ast.FieldDecl
) -> Result<&2, &2, String, Pair2<List<&2, Ast.Param>, Pair2<Ast.TypeExpr, String>>>:
  Env.StructInfo{_, _, _, +sps, _, _, +afs} = sinfo
  Ast.FieldDecl{_, +fty} = field
  +targs = tapp_args_of(target_ty, Nil{})
  +tsub = List.append(&2, Pair2<String, Ast.TypeExpr>, struct_param_type_subst(sps, targs), assigns_to_tsub(assigns, afs))
  +esub = assigns_to_esub(assigns)
  +inst_ty = subst_type(tsub, esub, fty)
  +peeled = peel_leading_binders(inst_ty)
  +fparams = Pair2.fst(List<&2, Ast.Param>, Ast.TypeExpr, peeled)
  +inner_goal = Pair2.snd(List<&2, Ast.Param>, Ast.TypeExpr, peeled)
  +all_params = List.append(&2, Ast.Param, wparams, fparams)
  on_result(String, String, Result<&2, &2, String, Pair2<List<&2, Ast.Param>, Pair2<Ast.TypeExpr, String>>>,
    synthesize_proof_in_mod(env, cur_mod, all_params, inner_goal),
    +pf => Done{Pair2{fparams, Pair2{inner_goal, pf}}},
    +err => Fail{err})
