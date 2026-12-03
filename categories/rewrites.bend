import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./inequalities.bend as I

# ============================================================================
# Theory of N (`ToN`) — Category Invariant AST, Rewrite Normalizer,
# Anti-Vacuity Gate & Unified Algebraic/Inequality Solver Pipeline
# (`categories/rewrites.bend`)
#
# 100% pure constructive Bend 2: ALL `is Data` types, ZERO axioms,
# ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
#
# Architecture:
#   1. Exact `B.Q <-> I.Rat` & `Nat -> U32` Bridges
#   2. General Invariant Expression (`InvExpr`) & Goal (`InvGoal`) AST
#   3. Category Rewrite Normalizer (`RewriteRule`, `apply_rule`,
#      `normalize_expr`, `normalize_with_trace`)
#   4. Reflective Polynomial Lowering (`compile_to_qexpr`, `check_poly_eq`,
#      `qexpr_poly_eq_sound`)
#   5. Anti-Vacuity Hypothesis Consistency Checker (`VacuityStatus`,
#      `check_hypotheses_consistent`) via ground checks + Farkas refutation +
#      polynomial ideal inconsistency detection
#   6. Unified Solver Pipeline (`SolveOutcome`, `solve_goal`):
#      Anti-Vacuity -> Category Rewrite -> Decidable Ground / Reflective Ring /
#      Ideal Cofactors / Positivstellensatz-Farkas
#   7. Verified Zero-Axiom Sanity Theorems (two-prime fusion, spatial mitosis
#      Laplacian, 4-axis cancellation, T3 shell gap, vacuity rejection, Farkas)
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Generic `Data` Helpers & Exact `B.Q <-> I.Rat` / `Nat -> U32` Bridges
# ----------------------------------------------------------------------------

type Pair2<-A: Data, -B: Data> is Data:
  Pair2{fst: A, snd: B}

def Pair2.fst(-A: Data, -B: Data, p: Pair2<A, B>) -> A:
  match p:
    case Pair2{a, _}:
      a

def Pair2.snd(-A: Data, -B: Data, p: Pair2<A, B>) -> B:
  match p:
    case Pair2{_, b}:
      b

def bool_pick(-A: Data, c: Bool, t: A, f: A) -> A:
  match c:
    case True{}:
      t
    case False{}:
      f

def nat_to_u32(n: Nat) -> U32:
  match n:
    case 0n:
      0
    case 1n+p:
      U32.inc(nat_to_u32(p))

def pos_to_nat(p: B.Pos) -> Nat:
  match p:
    case B.P1{}:
      1n
    case B.P0{q}:
      Nat.mul(2n, pos_to_nat(q))
    case B.PI{q}:
      Nat.add(1n, Nat.mul(2n, pos_to_nat(q)))

def bnat_to_nat(n: B.BNat) -> Nat:
  match n:
    case B.BZ{}:
      0n
    case B.BP{p}:
      pos_to_nat(p)

def q_to_rat.go(nq: B.Q) -> I.Rat:
  match nq:
    case B.Q{B.Z{B.BZ{}, B.BZ{}}, _}:
      I.Rat.zero()
    case B.Q{B.Z{B.BP{p}, B.BZ{}}, d}:
      I.Rat.mk(pos_to_nat(p), False{}, pos_to_nat(d))
    case B.Q{B.Z{B.BZ{}, B.BP{n}}, d}:
      I.Rat.mk(pos_to_nat(n), True{}, pos_to_nat(d))
    case B.Q{B.Z{B.BP{p}, B.BP{n}}, d}:
      +pn = pos_to_nat(p)
      +nn = pos_to_nat(n)
      +dn = pos_to_nat(d)
      I.Rat.sub(I.Rat.mk(pn, False{}, dn), I.Rat.mk(nn, False{}, dn))

def q_to_rat(+q: B.Q) -> I.Rat:
  q_to_rat.go(B.Q.norm(q))

def q_dec_eq(+a: B.Q, +b: B.Q) -> Bool:
  B.Q.is_zero(B.Q.sub(a, b))

def q_is_one(+a: B.Q) -> Bool:
  q_dec_eq(a, B.Q.one())

# Exact reciprocal for strictly positive rationals `c > 0`
def q_inv_pos.go(nc: B.Q) -> Maybe<&2, B.Q>:
  match nc:
    case B.Q{B.Z{B.BP{p}, B.BZ{}}, d}:
      Some{B.Q{B.Z{B.BP{d}, B.BZ{}}, p}}
    case _:
      None{}

def q_inv_pos(+c: B.Q) -> Maybe<&2, B.Q>:
  q_inv_pos.go(B.Q.norm(c))

def q_show(+q: B.Q) -> String:
  I.Rat.show(q_to_rat(q))

def q_four_thirds() -> B.Q:
  B.Q{B.Z.of_pos(B.Pos.four()), B.Pos.three()}

def q_nine_fourths() -> B.Q:
  B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.four()}

# ----------------------------------------------------------------------------
# 2. General Invariant Expression (`InvExpr`) & Goal (`InvGoal`) AST
# ----------------------------------------------------------------------------

type InvExpr is Data:
  IEConst{c: B.Q}
  IEVar{idx: Nat}
  IEAdd{a: InvExpr, b: InvExpr}
  IESub{a: InvExpr, b: InvExpr}
  IEMul{a: InvExpr, b: InvExpr}
  IENeg{a: InvExpr}
  IESq{a: InvExpr}
  IECube{a: InvExpr}
  IEShellEig{w: InvExpr, nq: InvExpr}
  IEShellGap{w: InvExpr, nq: InvExpr}
  IEMitosisDiff{vA: InvExpr, vB: InvExpr, wCut: InvExpr, beta: InvExpr}
  IEFourAxisSum{w: InvExpr, x: InvExpr, y: InvExpr, z: InvExpr}

type InvGoal is Data:
  GoalEq{lhs: InvExpr, rhs: InvExpr}
  GoalLe{lhs: InvExpr, rhs: InvExpr}
  GoalLt{lhs: InvExpr, rhs: InvExpr}

def inv_expr_eq(a: InvExpr, b: InvExpr) -> Bool:
  match a b:
    case IEConst{c1} IEConst{c2}:
      q_dec_eq(c1, c2)
    case IEVar{i1} IEVar{i2}:
      Nat.is_eq(i1, i2)
    case IEAdd{a1, b1} IEAdd{a2, b2}:
      Bool.and(inv_expr_eq(a1, a2), inv_expr_eq(b1, b2))
    case IESub{a1, b1} IESub{a2, b2}:
      Bool.and(inv_expr_eq(a1, a2), inv_expr_eq(b1, b2))
    case IEMul{a1, b1} IEMul{a2, b2}:
      Bool.and(inv_expr_eq(a1, a2), inv_expr_eq(b1, b2))
    case IENeg{x1} IENeg{x2}:
      inv_expr_eq(x1, x2)
    case IESq{x1} IESq{x2}:
      inv_expr_eq(x1, x2)
    case IECube{x1} IECube{x2}:
      inv_expr_eq(x1, x2)
    case IEShellEig{w1, n1} IEShellEig{w2, n2}:
      Bool.and(inv_expr_eq(w1, w2), inv_expr_eq(n1, n2))
    case IEShellGap{w1, n1} IEShellGap{w2, n2}:
      Bool.and(inv_expr_eq(w1, w2), inv_expr_eq(n1, n2))
    case IEMitosisDiff{a1, b1, c1, d1} IEMitosisDiff{a2, b2, c2, d2}:
      Bool.and(inv_expr_eq(a1, a2),
        Bool.and(inv_expr_eq(b1, b2),
          Bool.and(inv_expr_eq(c1, c2), inv_expr_eq(d1, d2))))
    case IEFourAxisSum{w1, x1, y1, z1} IEFourAxisSum{w2, x2, y2, z2}:
      Bool.and(inv_expr_eq(w1, w2),
        Bool.and(inv_expr_eq(x1, x2),
          Bool.and(inv_expr_eq(y1, y2), inv_expr_eq(z1, z2))))
    case _ _:
      False{}

def InvExpr.show(e: InvExpr) -> String:
  match e:
    case IEConst{c}:
      q_show(c)
    case IEVar{idx}:
      "x" ++ Nat.show(idx)
    case IEAdd{a, b}:
      "(" ++ InvExpr.show(a) ++ " + " ++ InvExpr.show(b) ++ ")"
    case IESub{a, b}:
      "(" ++ InvExpr.show(a) ++ " - " ++ InvExpr.show(b) ++ ")"
    case IEMul{a, b}:
      "(" ++ InvExpr.show(a) ++ " * " ++ InvExpr.show(b) ++ ")"
    case IENeg{a}:
      "(-" ++ InvExpr.show(a) ++ ")"
    case IESq{a}:
      "(" ++ InvExpr.show(a) ++ ")^2"
    case IECube{a}:
      "(" ++ InvExpr.show(a) ++ ")^3"
    case IEShellEig{w, nq}:
      "ShellEig(" ++ InvExpr.show(w) ++ ", " ++ InvExpr.show(nq) ++ ")"
    case IEShellGap{w, nq}:
      "ShellGap(" ++ InvExpr.show(w) ++ ", " ++ InvExpr.show(nq) ++ ")"
    case IEMitosisDiff{vA, vB, wCut, beta}:
      "MitosisDiff(" ++ InvExpr.show(vA) ++ ", " ++ InvExpr.show(vB) ++ ", " ++ InvExpr.show(wCut) ++ ", " ++ InvExpr.show(beta) ++ ")"
    case IEFourAxisSum{w, x, y, z}:
      "FourAxisSum(" ++ InvExpr.show(w) ++ ", " ++ InvExpr.show(x) ++ ", " ++ InvExpr.show(y) ++ ", " ++ InvExpr.show(z) ++ ")"

def InvGoal.show(g: InvGoal) -> String:
  match g:
    case GoalEq{l, r}:
      InvExpr.show(l) ++ " == " ++ InvExpr.show(r)
    case GoalLe{l, r}:
      InvExpr.show(l) ++ " <= " ++ InvExpr.show(r)
    case GoalLt{l, r}:
      InvExpr.show(l) ++ " < " ++ InvExpr.show(r)

# Canonical domain expression constructors (unrewritten definitions & targets)

# Raw spatial cubic mitosis cost difference:
#   (vA + vB)^3 - (vA^3 + vB^3 + beta * (vA + vB)^2 * wCut)
def raw_mitosis_diff(+vA: InvExpr, +vB: InvExpr, +wCut: InvExpr, +beta: InvExpr) -> InvExpr:
  +sumV = {IEAdd{vA, vB} : InvExpr}
  IESub{
    IECube{sumV},
    IEAdd{
      IEAdd{IECube{vA}, IECube{vB}},
      IEMul{beta, IEMul{IESq{sumV}, wCut}}}}

# Spatial mitosis Laplacian RHS:
#   3 * vA * vB * (vA + vB) - beta * (vA + vB)^2 * wCut
def spatial_mitosis_laplacian_rhs(+vA: InvExpr, +vB: InvExpr, +wCut: InvExpr, +beta: InvExpr) -> InvExpr:
  +sumV = {IEAdd{vA, vB} : InvExpr}
  IESub{
    IEMul{IEConst{B.Q.three()}, IEMul{IEMul{vA, vB}, sumV}},
    IEMul{beta, IEMul{IESq{sumV}, wCut}}}

# Two-prime symmetric fusion RHS (`vA == vB == v`, `wCut == g`):
#   2 * v^2 * (3*v - 2*beta*g)
def two_prime_fusion_rhs(+v: InvExpr, +g: InvExpr, +beta: InvExpr) -> InvExpr:
  IEMul{
    IEMul{IEConst{B.Q.two()}, IESq{v}},
    IESub{
      IEMul{IEConst{B.Q.three()}, v},
      IEMul{IEConst{B.Q.two()}, IEMul{beta, g}}}}

# Raw 4-axis cyclic Compass eigenvalue numerator sum:
#   (4*w^2 - N) + (4*x^2 - N) + (4*y^2 - N) + (4*z^2 - N), N = w^2 + x^2 + y^2 + z^2
def four_axis_expanded(+w: InvExpr, +x: InvExpr, +y: InvExpr, +z: InvExpr) -> InvExpr:
  +nq = {IEAdd{IEAdd{IESq{w}, IESq{x}}, IEAdd{IESq{y}, IESq{z}}} : InvExpr}
  +t0 = {IESub{IEMul{IEConst{B.Q.four()}, IESq{w}}, nq} : InvExpr}
  +t1 = {IESub{IEMul{IEConst{B.Q.four()}, IESq{x}}, nq} : InvExpr}
  +t2 = {IESub{IEMul{IEConst{B.Q.four()}, IESq{y}}, nq} : InvExpr}
  +t3 = {IESub{IEMul{IEConst{B.Q.four()}, IESq{z}}, nq} : InvExpr}
  IEAdd{IEAdd{t0, t1}, IEAdd{t2, t3}}

# ----------------------------------------------------------------------------
# 3. Category Rewrite System (`RewriteRule`, `apply_rule`, `normalize_expr`)
# ----------------------------------------------------------------------------

type RewriteRule is Data:
  RWMitosisSymmetricFusion{}
  RWMitosisLaplacian{}
  RWFourAxisCancel{}
  RWShellGapDef{}
  RWShellEigConstNorm{}
  RWExpandSq{}
  RWExpandCube{}
  RWConstFold{}
  RWAddZeroL{}
  RWAddZeroR{}
  RWSubZeroL{}
  RWSubZeroR{}
  RWSubSelf{}
  RWMulZeroL{}
  RWMulZeroR{}
  RWMulOneL{}
  RWMulOneR{}
  RWNegNeg{}

def RewriteRule.show(r: RewriteRule) -> String:
  match r:
    case RWMitosisSymmetricFusion{}: "mitosis_symmetric_fusion"
    case RWMitosisLaplacian{}:       "mitosis_laplacian"
    case RWFourAxisCancel{}:         "four_axis_cancel"
    case RWShellGapDef{}:            "shell_gap_def"
    case RWShellEigConstNorm{}:      "shell_eig_const_norm"
    case RWExpandSq{}:               "expand_sq"
    case RWExpandCube{}:             "expand_cube"
    case RWConstFold{}:              "const_fold"
    case RWAddZeroL{}:               "add_zero_l"
    case RWAddZeroR{}:               "add_zero_r"
    case RWSubZeroL{}:               "sub_zero_l"
    case RWSubZeroR{}:               "sub_zero_r"
    case RWSubSelf{}:                "sub_self"
    case RWMulZeroL{}:               "mul_zero_l"
    case RWMulZeroR{}:               "mul_zero_r"
    case RWMulOneL{}:                "mul_one_l"
    case RWMulOneR{}:                "mul_one_r"
    case RWNegNeg{}:                 "neg_neg"

def RewriteRule.show_list_go(rs: List<&2, RewriteRule>) -> String:
  match rs:
    case Nil{}:
      ""
    case Con{r, Nil{}}:
      RewriteRule.show(r)
    case Con{r, Con{r2, rest}}:
      RewriteRule.show(r) ++ ", " ++ RewriteRule.show_list_go(Con{r2, rest})

def RewriteRule.show_list(rs: List<&2, RewriteRule>) -> String:
  "[" ++ RewriteRule.show_list_go(rs) ++ "]"

# Explicit single-rule root application
def apply_shell_eig_const.on(+w: InvExpr, +p: B.Q, mi: Maybe<&2, B.Q>) -> Maybe<&2, InvExpr>:
  match mi:
    case None{}:
      None{}
    case Some{inv3p}:
      Some{IEMul{IESub{IEMul{IEConst{B.Q.four()}, IESq{w}}, IEConst{p}}, IEConst{inv3p}}}

def apply_shell_eig_const(+w: InvExpr, +p: B.Q) -> Maybe<&2, InvExpr>:
  apply_shell_eig_const.on(w, p, q_inv_pos(B.Q.mul(B.Q.three(), p)))

def apply_rule(rule: RewriteRule, +e: InvExpr) -> Maybe<&2, InvExpr>:
  match rule e:
    case RWMitosisSymmetricFusion{} IEMitosisDiff{+vA, +vB, wCut, beta}:
      bool_pick(Maybe<&2, InvExpr>, inv_expr_eq(vA, vB),
        Some{two_prime_fusion_rhs(vA, wCut, beta)},
        None{})
    case RWMitosisLaplacian{} IEMitosisDiff{vA, vB, wCut, beta}:
      Some{spatial_mitosis_laplacian_rhs(vA, vB, wCut, beta)}
    case RWFourAxisCancel{} IEFourAxisSum{_, _, _, _}:
      Some{IEConst{B.Q.zero()}}
    case RWShellGapDef{} IEShellGap{w, nq}:
      Some{IESub{IEConst{B.Q.one()}, IEShellEig{w, nq}}}
    case RWShellEigConstNorm{} IEShellEig{w, IEConst{p}}:
      apply_shell_eig_const(w, p)
    case RWExpandSq{} IESq{+a}:
      Some{IEMul{a, a}}
    case RWExpandCube{} IECube{+a}:
      Some{IEMul{a, IEMul{a, a}}}
    case RWConstFold{} IEAdd{IEConst{a}, IEConst{b}}:
      Some{IEConst{B.Q.norm(B.Q.add(a, b))}}
    case RWConstFold{} IESub{IEConst{a}, IEConst{b}}:
      Some{IEConst{B.Q.norm(B.Q.sub(a, b))}}
    case RWConstFold{} IEMul{IEConst{a}, IEConst{b}}:
      Some{IEConst{B.Q.norm(B.Q.mul(a, b))}}
    case RWConstFold{} IENeg{IEConst{a}}:
      Some{IEConst{B.Q.norm(B.Q.neg(a))}}
    case RWConstFold{} IESq{IEConst{a}}:
      Some{IEConst{B.Q.norm(B.Q.sq(a))}}
    case RWConstFold{} IECube{IEConst{+a}}:
      Some{IEConst{B.Q.norm(B.Q.mul(a, B.Q.sq(a)))}}
    case RWAddZeroL{} IEAdd{IEConst{a}, b}:
      bool_pick(Maybe<&2, InvExpr>, B.Q.is_zero(a), Some{b}, None{})
    case RWAddZeroR{} IEAdd{a, IEConst{b}}:
      bool_pick(Maybe<&2, InvExpr>, B.Q.is_zero(b), Some{a}, None{})
    case RWSubZeroL{} IESub{IEConst{a}, b}:
      bool_pick(Maybe<&2, InvExpr>, B.Q.is_zero(a), Some{IENeg{b}}, None{})
    case RWSubZeroR{} IESub{a, IEConst{b}}:
      bool_pick(Maybe<&2, InvExpr>, B.Q.is_zero(b), Some{a}, None{})
    case RWSubSelf{} IESub{+a, +b}:
      bool_pick(Maybe<&2, InvExpr>, inv_expr_eq(a, b), Some{IEConst{B.Q.zero()}}, None{})
    case RWMulZeroL{} IEMul{IEConst{a}, _}:
      bool_pick(Maybe<&2, InvExpr>, B.Q.is_zero(a), Some{IEConst{B.Q.zero()}}, None{})
    case RWMulZeroR{} IEMul{_, IEConst{b}}:
      bool_pick(Maybe<&2, InvExpr>, B.Q.is_zero(b), Some{IEConst{B.Q.zero()}}, None{})
    case RWMulOneL{} IEMul{IEConst{a}, b}:
      bool_pick(Maybe<&2, InvExpr>, q_is_one(a), Some{b}, None{})
    case RWMulOneR{} IEMul{a, IEConst{b}}:
      bool_pick(Maybe<&2, InvExpr>, q_is_one(b), Some{a}, None{})
    case RWNegNeg{} IENeg{IENeg{a}}:
      Some{a}
    case _ _:
      None{}

# Fast untraced root rewrite step (strictly decreasing on (domain, pow, size))
def rewrite_root_add(+a: InvExpr, +b: InvExpr) -> InvExpr:
  match a b:
    case IEConst{ca} IEConst{cb}:
      IEConst{B.Q.norm(B.Q.add(ca, cb))}
    case IEConst{+ca} b2:
      bool_pick(InvExpr, B.Q.is_zero(ca), b2, IEAdd{IEConst{ca}, b2})
    case a2 IEConst{+cb}:
      bool_pick(InvExpr, B.Q.is_zero(cb), a2, IEAdd{a2, IEConst{cb}})
    case a2 b2:
      IEAdd{a2, b2}

def rewrite_root_sub(+a: InvExpr, +b: InvExpr) -> InvExpr:
  match a b:
    case IEConst{ca} IEConst{cb}:
      IEConst{B.Q.norm(B.Q.sub(ca, cb))}
    case a2 IEConst{+cb}:
      bool_pick(InvExpr, B.Q.is_zero(cb), a2, IESub{a2, IEConst{cb}})
    case IEConst{+ca} b2:
      bool_pick(InvExpr, B.Q.is_zero(ca), IENeg{b2}, IESub{IEConst{ca}, b2})
    case +a2 +b2:
      bool_pick(InvExpr, inv_expr_eq(a2, b2), IEConst{B.Q.zero()}, IESub{a2, b2})

def rewrite_root_mul(+a: InvExpr, +b: InvExpr) -> InvExpr:
  match a b:
    case IEConst{ca} IEConst{cb}:
      IEConst{B.Q.norm(B.Q.mul(ca, cb))}
    case IEConst{+ca} +b2:
      bool_pick(InvExpr, B.Q.is_zero(ca), IEConst{B.Q.zero()},
        bool_pick(InvExpr, q_is_one(ca), b2, IEMul{IEConst{ca}, b2}))
    case +a2 IEConst{+cb}:
      bool_pick(InvExpr, B.Q.is_zero(cb), IEConst{B.Q.zero()},
        bool_pick(InvExpr, q_is_one(cb), a2, IEMul{a2, IEConst{cb}}))
    case a2 b2:
      IEMul{a2, b2}

def rewrite_root_neg(a: InvExpr) -> InvExpr:
  match a:
    case IEConst{c}:
      IEConst{B.Q.norm(B.Q.neg(c))}
    case IENeg{x}:
      x
    case other:
      IENeg{other}

def rewrite_root_sq(a: InvExpr) -> InvExpr:
  match a:
    case IEConst{c}:
      IEConst{B.Q.norm(B.Q.sq(c))}
    case +other:
      IEMul{other, other}

def rewrite_root_cube(a: InvExpr) -> InvExpr:
  match a:
    case IEConst{+c}:
      IEConst{B.Q.norm(B.Q.mul(c, B.Q.sq(c)))}
    case +other:
      IEMul{other, IEMul{other, other}}

def rewrite_root_shell_eig.on(+w: InvExpr, +p: B.Q, m: Maybe<&2, InvExpr>) -> InvExpr:
  match m:
    case Some{res}:
      res
    case None{}:
      IEShellEig{w, IEConst{p}}

def rewrite_root_shell_eig(+w: InvExpr, nq: InvExpr) -> InvExpr:
  match nq:
    case IEConst{+p}:
      rewrite_root_shell_eig.on(w, p, apply_shell_eig_const(w, p))
    case other:
      IEShellEig{w, other}

def rewrite_once(e: InvExpr) -> InvExpr:
  match e:
    case IEConst{c}:
      IEConst{c}
    case IEVar{idx}:
      IEVar{idx}
    case IEAdd{a, b}:
      rewrite_root_add(rewrite_once(a), rewrite_once(b))
    case IESub{a, b}:
      rewrite_root_sub(rewrite_once(a), rewrite_once(b))
    case IEMul{a, b}:
      rewrite_root_mul(rewrite_once(a), rewrite_once(b))
    case IENeg{a}:
      rewrite_root_neg(rewrite_once(a))
    case IESq{a}:
      rewrite_root_sq(rewrite_once(a))
    case IECube{a}:
      rewrite_root_cube(rewrite_once(a))
    case IEShellEig{w, nq}:
      rewrite_root_shell_eig(rewrite_once(w), rewrite_once(nq))
    case IEShellGap{w, nq}:
      IESub{IEConst{B.Q.one()}, IEShellEig{rewrite_once(w), rewrite_once(nq)}}
    case IEMitosisDiff{vA, vB, wCut, beta}:
      +nA = rewrite_once(vA)
      +nB = rewrite_once(vB)
      +nW = rewrite_once(wCut)
      +nBeta = rewrite_once(beta)
      bool_pick(InvExpr, inv_expr_eq(nA, nB),
        two_prime_fusion_rhs(nA, nW, nBeta),
        spatial_mitosis_laplacian_rhs(nA, nB, nW, nBeta))
    case IEFourAxisSum{_, _, _, _}:
      IEConst{B.Q.zero()}

# Fixed-point category normalizer bounded by `fuel` (short-circuits on fixed point)
def normalize_expr.go(fuel: Nat, done: Bool, +e: InvExpr) -> InvExpr:
  match fuel done:
    case 0n _:
      e
    case _ True{}:
      e
    case 1n+f False{}:
      +e2 = rewrite_once(e)
      normalize_expr.go(f, inv_expr_eq(e, e2), e2)

def normalize_expr(fuel: Nat, +e: InvExpr) -> InvExpr:
  normalize_expr.go(fuel, False{}, e)

# Traced normalizer recording every `RewriteRule` fired (for solver traces)
def rewrite_root_traced_add(+a: InvExpr, +b: InvExpr, +rs: List<&2, RewriteRule>) -> Pair2<InvExpr, List<&2, RewriteRule>>:
  match a b:
    case IEConst{ca} IEConst{cb}:
      Pair2{IEConst{B.Q.norm(B.Q.add(ca, cb))}, Con{RWConstFold{}, rs}}
    case IEConst{+ca} b2:
      bool_pick(Pair2<InvExpr, List<&2, RewriteRule>>, B.Q.is_zero(ca),
        Pair2{b2, Con{RWAddZeroL{}, rs}},
        Pair2{IEAdd{IEConst{ca}, b2}, rs})
    case a2 IEConst{+cb}:
      bool_pick(Pair2<InvExpr, List<&2, RewriteRule>>, B.Q.is_zero(cb),
        Pair2{a2, Con{RWAddZeroR{}, rs}},
        Pair2{IEAdd{a2, IEConst{cb}}, rs})
    case a2 b2:
      Pair2{IEAdd{a2, b2}, rs}

def rewrite_root_traced_sub(+a: InvExpr, +b: InvExpr, +rs: List<&2, RewriteRule>) -> Pair2<InvExpr, List<&2, RewriteRule>>:
  match a b:
    case IEConst{ca} IEConst{cb}:
      Pair2{IEConst{B.Q.norm(B.Q.sub(ca, cb))}, Con{RWConstFold{}, rs}}
    case a2 IEConst{+cb}:
      bool_pick(Pair2<InvExpr, List<&2, RewriteRule>>, B.Q.is_zero(cb),
        Pair2{a2, Con{RWSubZeroR{}, rs}},
        Pair2{IESub{a2, IEConst{cb}}, rs})
    case IEConst{+ca} b2:
      bool_pick(Pair2<InvExpr, List<&2, RewriteRule>>, B.Q.is_zero(ca),
        Pair2{IENeg{b2}, Con{RWSubZeroL{}, rs}},
        Pair2{IESub{IEConst{ca}, b2}, rs})
    case +a2 +b2:
      bool_pick(Pair2<InvExpr, List<&2, RewriteRule>>, inv_expr_eq(a2, b2),
        Pair2{IEConst{B.Q.zero()}, Con{RWSubSelf{}, rs}},
        Pair2{IESub{a2, b2}, rs})

def rewrite_root_traced_mul(+a: InvExpr, +b: InvExpr, +rs: List<&2, RewriteRule>) -> Pair2<InvExpr, List<&2, RewriteRule>>:
  match a b:
    case IEConst{ca} IEConst{cb}:
      Pair2{IEConst{B.Q.norm(B.Q.mul(ca, cb))}, Con{RWConstFold{}, rs}}
    case IEConst{+ca} +b2:
      bool_pick(Pair2<InvExpr, List<&2, RewriteRule>>, B.Q.is_zero(ca),
        Pair2{IEConst{B.Q.zero()}, Con{RWMulZeroL{}, rs}},
        bool_pick(Pair2<InvExpr, List<&2, RewriteRule>>, q_is_one(ca),
          Pair2{b2, Con{RWMulOneL{}, rs}},
          Pair2{IEMul{IEConst{ca}, b2}, rs}))
    case +a2 IEConst{+cb}:
      bool_pick(Pair2<InvExpr, List<&2, RewriteRule>>, B.Q.is_zero(cb),
        Pair2{IEConst{B.Q.zero()}, Con{RWMulZeroR{}, rs}},
        bool_pick(Pair2<InvExpr, List<&2, RewriteRule>>, q_is_one(cb),
          Pair2{a2, Con{RWMulOneR{}, rs}},
          Pair2{IEMul{a2, IEConst{cb}}, rs}))
    case a2 b2:
      Pair2{IEMul{a2, b2}, rs}

def rewrite_root_traced_neg(a: InvExpr, rs: List<&2, RewriteRule>) -> Pair2<InvExpr, List<&2, RewriteRule>>:
  match a:
    case IEConst{c}:
      Pair2{IEConst{B.Q.norm(B.Q.neg(c))}, Con{RWConstFold{}, rs}}
    case IENeg{x}:
      Pair2{x, Con{RWNegNeg{}, rs}}
    case other:
      Pair2{IENeg{other}, rs}

def rewrite_root_traced_sq(a: InvExpr, rs: List<&2, RewriteRule>) -> Pair2<InvExpr, List<&2, RewriteRule>>:
  match a:
    case IEConst{c}:
      Pair2{IEConst{B.Q.norm(B.Q.sq(c))}, Con{RWConstFold{}, rs}}
    case +other:
      Pair2{IEMul{other, other}, Con{RWExpandSq{}, rs}}

def rewrite_root_traced_cube(a: InvExpr, rs: List<&2, RewriteRule>) -> Pair2<InvExpr, List<&2, RewriteRule>>:
  match a:
    case IEConst{+c}:
      Pair2{IEConst{B.Q.norm(B.Q.mul(c, B.Q.sq(c)))}, Con{RWConstFold{}, rs}}
    case +other:
      Pair2{IEMul{other, IEMul{other, other}}, Con{RWExpandCube{}, rs}}

def rewrite_root_traced_shell_eig.on(+w: InvExpr, +p: B.Q, rs: List<&2, RewriteRule>, m: Maybe<&2, InvExpr>) -> Pair2<InvExpr, List<&2, RewriteRule>>:
  match m:
    case Some{res}:
      Pair2{res, Con{RWShellEigConstNorm{}, rs}}
    case None{}:
      Pair2{IEShellEig{w, IEConst{p}}, rs}

def rewrite_root_traced_shell_eig(+w: InvExpr, nq: InvExpr, rs: List<&2, RewriteRule>) -> Pair2<InvExpr, List<&2, RewriteRule>>:
  match nq:
    case IEConst{+p}:
      rewrite_root_traced_shell_eig.on(w, p, rs, apply_shell_eig_const(w, p))
    case other:
      Pair2{IEShellEig{w, other}, rs}

def traced_expr(p: Pair2<InvExpr, List<&2, RewriteRule>>) -> InvExpr:
  match p:
    case Pair2{e, _}:
      e

def traced_rules(p: Pair2<InvExpr, List<&2, RewriteRule>>) -> List<&2, RewriteRule>:
  match p:
    case Pair2{_, rs}:
      rs

def rewrite_once_traced(e: InvExpr) -> Pair2<InvExpr, List<&2, RewriteRule>>:
  match e:
    case IEConst{c}:
      Pair2{IEConst{c}, Nil{}}
    case IEVar{idx}:
      Pair2{IEVar{idx}, Nil{}}
    case IEAdd{a, b}:
      +pa = rewrite_once_traced(a)
      +pb = rewrite_once_traced(b)
      rewrite_root_traced_add(traced_expr(pa), traced_expr(pb), List.append(&2, RewriteRule, traced_rules(pa), traced_rules(pb)))
    case IESub{a, b}:
      +pa = rewrite_once_traced(a)
      +pb = rewrite_once_traced(b)
      rewrite_root_traced_sub(traced_expr(pa), traced_expr(pb), List.append(&2, RewriteRule, traced_rules(pa), traced_rules(pb)))
    case IEMul{a, b}:
      +pa = rewrite_once_traced(a)
      +pb = rewrite_once_traced(b)
      rewrite_root_traced_mul(traced_expr(pa), traced_expr(pb), List.append(&2, RewriteRule, traced_rules(pa), traced_rules(pb)))
    case IENeg{a}:
      +pa = rewrite_once_traced(a)
      rewrite_root_traced_neg(traced_expr(pa), traced_rules(pa))
    case IESq{a}:
      +pa = rewrite_once_traced(a)
      rewrite_root_traced_sq(traced_expr(pa), traced_rules(pa))
    case IECube{a}:
      +pa = rewrite_once_traced(a)
      rewrite_root_traced_cube(traced_expr(pa), traced_rules(pa))
    case IEShellEig{w, nq}:
      +pw = rewrite_once_traced(w)
      +pn = rewrite_once_traced(nq)
      rewrite_root_traced_shell_eig(traced_expr(pw), traced_expr(pn), List.append(&2, RewriteRule, traced_rules(pw), traced_rules(pn)))
    case IEShellGap{w, nq}:
      +pw = rewrite_once_traced(w)
      +pn = rewrite_once_traced(nq)
      Pair2{IESub{IEConst{B.Q.one()}, IEShellEig{traced_expr(pw), traced_expr(pn)}}, Con{RWShellGapDef{}, List.append(&2, RewriteRule, traced_rules(pw), traced_rules(pn))}}
    case IEMitosisDiff{vA, vB, wCut, beta}:
      +pA = rewrite_once_traced(vA)
      +pB = rewrite_once_traced(vB)
      +pW = rewrite_once_traced(wCut)
      +pBeta = rewrite_once_traced(beta)
      +nA = traced_expr(pA)
      +nB = traced_expr(pB)
      +nW = traced_expr(pW)
      +nBeta = traced_expr(pBeta)
      +rs = List.append(&2, RewriteRule, traced_rules(pA), List.append(&2, RewriteRule, traced_rules(pB), List.append(&2, RewriteRule, traced_rules(pW), traced_rules(pBeta))))
      bool_pick(Pair2<InvExpr, List<&2, RewriteRule>>, inv_expr_eq(nA, nB),
        Pair2{two_prime_fusion_rhs(nA, nW, nBeta), Con{RWMitosisSymmetricFusion{}, rs}},
        Pair2{spatial_mitosis_laplacian_rhs(nA, nB, nW, nBeta), Con{RWMitosisLaplacian{}, rs}})
    case IEFourAxisSum{_, _, _, _}:
      Pair2{IEConst{B.Q.zero()}, Con{RWFourAxisCancel{}, Nil{}}}

def normalize_with_trace.go(fuel: Nat, done: Bool, +e: InvExpr, +acc: List<&2, RewriteRule>) -> Pair2<InvExpr, List<&2, RewriteRule>>:
  match fuel done:
    case 0n _:
      Pair2{e, List.reverse(&2, RewriteRule, acc)}
    case _ True{}:
      Pair2{e, List.reverse(&2, RewriteRule, acc)}
    case 1n+f False{}:
      +step = rewrite_once_traced(e)
      +e2 = traced_expr(step)
      +acc2 = List.append(&2, RewriteRule, traced_rules(step), acc)
      normalize_with_trace.go(f, inv_expr_eq(e, e2), e2, acc2)

def normalize_with_trace(fuel: Nat, +e: InvExpr) -> Pair2<InvExpr, List<&2, RewriteRule>>:
  normalize_with_trace.go(fuel, False{}, e, Nil{})

def default_norm_fuel() -> Nat:
  16n

# ----------------------------------------------------------------------------
# 4. Lowering to `R.QExpr` / `I.SExpr` & Reflective Polynomial Equality
# ----------------------------------------------------------------------------

def maybe_qexpr_add(ma: Maybe<&2, R.QExpr>, mb: Maybe<&2, R.QExpr>) -> Maybe<&2, R.QExpr>:
  match ma mb:
    case Some{a} Some{b}: Some{R.QAdd{a, b}}
    case _ _: None{}

def maybe_qexpr_sub(ma: Maybe<&2, R.QExpr>, mb: Maybe<&2, R.QExpr>) -> Maybe<&2, R.QExpr>:
  match ma mb:
    case Some{a} Some{b}: Some{R.QSub{a, b}}
    case _ _: None{}

def maybe_qexpr_mul(ma: Maybe<&2, R.QExpr>, mb: Maybe<&2, R.QExpr>) -> Maybe<&2, R.QExpr>:
  match ma mb:
    case Some{a} Some{b}: Some{R.QMul{a, b}}
    case _ _: None{}

def maybe_qexpr_neg(ma: Maybe<&2, R.QExpr>) -> Maybe<&2, R.QExpr>:
  match ma:
    case Some{a}: Some{R.QNeg{a}}
    case None{}: None{}

def maybe_qexpr_sq(ma: Maybe<&2, R.QExpr>) -> Maybe<&2, R.QExpr>:
  match ma:
    case Some{+a}: Some{R.QMul{a, a}}
    case None{}: None{}

def maybe_qexpr_cube(ma: Maybe<&2, R.QExpr>) -> Maybe<&2, R.QExpr>:
  match ma:
    case Some{+a}: Some{R.QMul{a, R.QMul{a, a}}}
    case None{}: None{}

# Lower a normalized `InvExpr` into `R.QExpr`; returns `None{}` if any
# unreduced domain/rational constructor remains.
def compile_to_qexpr(e: InvExpr) -> Maybe<&2, R.QExpr>:
  match e:
    case IEConst{c}:
      Some{R.QC{c}}
    case IEVar{idx}:
      Some{R.QV{nat_to_u32(idx)}}
    case IEAdd{a, b}:
      maybe_qexpr_add(compile_to_qexpr(a), compile_to_qexpr(b))
    case IESub{a, b}:
      maybe_qexpr_sub(compile_to_qexpr(a), compile_to_qexpr(b))
    case IEMul{a, b}:
      maybe_qexpr_mul(compile_to_qexpr(a), compile_to_qexpr(b))
    case IENeg{a}:
      maybe_qexpr_neg(compile_to_qexpr(a))
    case IESq{a}:
      maybe_qexpr_sq(compile_to_qexpr(a))
    case IECube{a}:
      maybe_qexpr_cube(compile_to_qexpr(a))
    case IEShellEig{_, _}:
      None{}
    case IEShellGap{_, _}:
      None{}
    case IEMitosisDiff{_, _, _, _}:
      None{}
    case IEFourAxisSum{_, _, _, _}:
      None{}

def lower_to_qexpr(fuel: Nat, e: InvExpr) -> Maybe<&2, R.QExpr>:
  compile_to_qexpr(normalize_expr(fuel, e))

def qexpr_to_sexpr(e: R.QExpr) -> I.SExpr:
  match e:
    case R.QC{c}:
      I.SC{q_to_rat(c)}
    case R.QV{v}:
      I.SV{v}
    case R.QAdd{a, b}:
      I.SAdd{qexpr_to_sexpr(a), qexpr_to_sexpr(b)}
    case R.QSub{a, b}:
      I.SSub{qexpr_to_sexpr(a), qexpr_to_sexpr(b)}
    case R.QNeg{a}:
      I.SNeg{qexpr_to_sexpr(a)}
    case R.QMul{a, b}:
      I.SMul{qexpr_to_sexpr(a), qexpr_to_sexpr(b)}

def compile_to_sexpr.on(mq: Maybe<&2, R.QExpr>) -> Maybe<&2, I.SExpr>:
  match mq:
    case Some{qe}: Some{qexpr_to_sexpr(qe)}
    case None{}: None{}

def compile_to_sexpr(e: InvExpr) -> Maybe<&2, I.SExpr>:
  compile_to_sexpr.on(compile_to_qexpr(e))

def compile_to_spoly.on(ms: Maybe<&2, I.SExpr>) -> Maybe<&2, List<&2, I.STerm>>:
  match ms:
    case Some{se}: Some{I.SPoly.norm(se)}
    case None{}: None{}

def compile_to_spoly(e: InvExpr) -> Maybe<&2, List<&2, I.STerm>>:
  compile_to_spoly.on(compile_to_sexpr(e))

def qexpr_poly_eq(ql: R.QExpr, qr: R.QExpr) -> Bool:
  R.QPoly.is_zero(R.QPoly.norm(R.QSub{ql, qr}))

# Kernel-checked reflective soundness bridge from `qexpr_poly_eq` to `B.Q.eq`
def qexpr_poly_eq_sound(
  +env: R.QEnv(),
  +ql: R.QExpr,
  +qr: R.QExpr,
  h: {qexpr_poly_eq(ql, qr) == True{} : Bool}
) -> B.Q.eq(R.evalQ(env, ql), R.evalQ(env, qr)):
  R.Ring.q_eq(env, ql, qr, h)

def check_poly_eq_norm.on(+nl: InvExpr, +nr: InvExpr, ml: Maybe<&2, R.QExpr>, mr: Maybe<&2, R.QExpr>) -> Bool:
  match ml mr:
    case Some{ql} Some{qr}:
      qexpr_poly_eq(ql, qr)
    case _ _:
      inv_expr_eq(nl, nr)

def check_poly_eq_norm(+nl: InvExpr, +nr: InvExpr) -> Bool:
  check_poly_eq_norm.on(nl, nr, compile_to_qexpr(nl), compile_to_qexpr(nr))

# Decides universal rational polynomial identity after category rewrite normalization
def check_poly_eq(lhs: InvExpr, rhs: InvExpr) -> Bool:
  check_poly_eq_norm(normalize_expr(default_norm_fuel(), lhs), normalize_expr(default_norm_fuel(), rhs))

# ----------------------------------------------------------------------------
# 5. Anti-Vacuity Hypothesis Consistency Checker
# ----------------------------------------------------------------------------

type VacuityStatus is Data:
  VacConsistent{}
  VacContradictory{reason: String}

def VacuityStatus.is_consistent(v: VacuityStatus) -> Bool:
  match v:
    case VacConsistent{}: True{}
    case VacContradictory{_}: False{}

def VacuityStatus.is_contradictory(v: VacuityStatus) -> Bool:
  match v:
    case VacConsistent{}: False{}
    case VacContradictory{_}: True{}

def VacuityStatus.show(v: VacuityStatus) -> String:
  match v:
    case VacConsistent{}: "VacConsistent"
    case VacContradictory{r}: "VacContradictory(" ++ r ++ ")"

type PolyHyps is Data:
  PolyHyps{
    eqs: List<&2, List<&2, I.STerm>>,
    les: List<&2, List<&2, I.STerm>>,
    lts: List<&2, List<&2, I.STerm>>,
    uncompiled: Nat
  }

def PolyHyps.empty() -> PolyHyps:
  PolyHyps{Nil{}, Nil{}, Nil{}, 0n}

def classify_eq_poly(+p: List<&2, I.STerm>, +g: InvGoal, +ph: PolyHyps) -> Result<&2, &2, String, PolyHyps>:
  match p ph:
    case Nil{} PolyHyps{eqs, les, lts, unc}:
      Done{PolyHyps{eqs, les, lts, unc}}
    case Con{I.STerm{c, Nil{}}, Nil{}} _:
      Fail{"Ground equality contradiction (" ++ I.Rat.show(c) ++ " == 0) in hypothesis: " ++ InvGoal.show(g)}
    case nonconst PolyHyps{eqs, les, lts, unc}:
      Done{PolyHyps{Con{nonconst, eqs}, les, lts, unc}}

def classify_le_poly(+p: List<&2, I.STerm>, +g: InvGoal, +ph: PolyHyps) -> Result<&2, &2, String, PolyHyps>:
  match p ph:
    case Nil{} PolyHyps{eqs, les, lts, unc}:
      Done{PolyHyps{eqs, les, lts, unc}}
    case Con{I.STerm{+c, Nil{}}, Nil{}} PolyHyps{eqs, les, lts, unc}:
      bool_pick(Result<&2, &2, String, PolyHyps>, I.Rat.is_neg(c),
        Fail{"Ground inequality contradiction (" ++ I.Rat.show(c) ++ " >= 0) in hypothesis: " ++ InvGoal.show(g)},
        Done{PolyHyps{eqs, les, lts, unc}})
    case nonconst PolyHyps{eqs, les, lts, unc}:
      Done{PolyHyps{eqs, Con{nonconst, les}, lts, unc}}

def classify_lt_poly(+p: List<&2, I.STerm>, +g: InvGoal, +ph: PolyHyps) -> Result<&2, &2, String, PolyHyps>:
  match p ph:
    case Nil{} _:
      Fail{"Ground strict inequality contradiction (0 > 0) in hypothesis: " ++ InvGoal.show(g)}
    case Con{I.STerm{+c, Nil{}}, Nil{}} PolyHyps{eqs, les, lts, unc}:
      bool_pick(Result<&2, &2, String, PolyHyps>, I.Rat.is_pos(c),
        Done{PolyHyps{eqs, les, lts, unc}},
        Fail{"Ground strict inequality contradiction (" ++ I.Rat.show(c) ++ " > 0) in hypothesis: " ++ InvGoal.show(g)})
    case nonconst PolyHyps{eqs, les, lts, unc}:
      Done{PolyHyps{eqs, les, Con{nonconst, lts}, unc}}

def add_one_hyp_eq(
  ml: Maybe<&2, List<&2, I.STerm>>,
  mr: Maybe<&2, List<&2, I.STerm>>,
  +g: InvGoal,
  +ph: PolyHyps
) -> Result<&2, &2, String, PolyHyps>:
  match ml mr ph:
    case Some{pl} Some{pr} PolyHyps{eqs, les, lts, unc}:
      classify_eq_poly(I.SPoly.sub(pl, pr), g, PolyHyps{eqs, les, lts, unc})
    case _ _ PolyHyps{eqs, les, lts, unc}:
      Done{PolyHyps{eqs, les, lts, Nat.add(unc, 1n)}}

def add_one_hyp_le(
  ml: Maybe<&2, List<&2, I.STerm>>,
  mr: Maybe<&2, List<&2, I.STerm>>,
  +g: InvGoal,
  +ph: PolyHyps
) -> Result<&2, &2, String, PolyHyps>:
  match ml mr ph:
    case Some{pl} Some{pr} PolyHyps{eqs, les, lts, unc}:
      classify_le_poly(I.SPoly.sub(pr, pl), g, PolyHyps{eqs, les, lts, unc})
    case _ _ PolyHyps{eqs, les, lts, unc}:
      Done{PolyHyps{eqs, les, lts, Nat.add(unc, 1n)}}

def add_one_hyp_lt(
  ml: Maybe<&2, List<&2, I.STerm>>,
  mr: Maybe<&2, List<&2, I.STerm>>,
  +nl: InvExpr,
  +nr: InvExpr,
  +g: InvGoal,
  +ph: PolyHyps
) -> Result<&2, &2, String, PolyHyps>:
  match ml mr ph:
    case Some{pl} Some{pr} PolyHyps{eqs, les, lts, unc}:
      classify_lt_poly(I.SPoly.sub(pr, pl), g, PolyHyps{eqs, les, lts, unc})
    case _ _ PolyHyps{eqs, les, lts, unc}:
      bool_pick(Result<&2, &2, String, PolyHyps>, inv_expr_eq(nl, nr),
        Fail{"Syntactic strict inequality contradiction (e < e) in hypothesis: " ++ InvGoal.show(g)},
        Done{PolyHyps{eqs, les, lts, Nat.add(unc, 1n)}})

def add_one_hyp(+h: InvGoal, +ph: PolyHyps) -> Result<&2, &2, String, PolyHyps>:
  match h:
    case GoalEq{+l, +r}:
      +nl = normalize_expr(default_norm_fuel(), l)
      +nr = normalize_expr(default_norm_fuel(), r)
      add_one_hyp_eq(compile_to_spoly(nl), compile_to_spoly(nr), GoalEq{l, r}, ph)
    case GoalLe{+l, +r}:
      +nl = normalize_expr(default_norm_fuel(), l)
      +nr = normalize_expr(default_norm_fuel(), r)
      add_one_hyp_le(compile_to_spoly(nl), compile_to_spoly(nr), GoalLe{l, r}, ph)
    case GoalLt{+l, +r}:
      +nl = normalize_expr(default_norm_fuel(), l)
      +nr = normalize_expr(default_norm_fuel(), r)
      add_one_hyp_lt(compile_to_spoly(nl), compile_to_spoly(nr), nl, nr, GoalLt{l, r}, ph)

def collect_poly_hyps.go(hyps: List<&2, InvGoal>, acc: Result<&2, &2, String, PolyHyps>) -> Result<&2, &2, String, PolyHyps>:
  match hyps acc:
    case _ Fail{msg}:
      Fail{msg}
    case Nil{} Done{PolyHyps{eqs, les, lts, unc}}:
      Done{PolyHyps{
        List.reverse(&2, List<&2, I.STerm>, eqs),
        List.reverse(&2, List<&2, I.STerm>, les),
        List.reverse(&2, List<&2, I.STerm>, lts),
        unc}}
    case Con{h, rest} Done{ph}:
      collect_poly_hyps.go(rest, add_one_hyp(h, ph))

def collect_poly_hyps(hyps: List<&2, InvGoal>) -> Result<&2, &2, String, PolyHyps>:
  collect_poly_hyps.go(hyps, Done{PolyHyps.empty()})

def check_ideal_unit_contradiction.on(mc: Maybe<&2, List<&2, I.SExpr>>) -> VacuityStatus:
  match mc:
    case Some{cofs}:
      VacContradictory{"Polynomial ideal contradiction (1 == 0): cofs=" ++ List.show(~&2, ~I.SExpr, ~I.SExpr.show, cofs)}
    case None{}:
      VacConsistent{}

def check_ideal_unit_contradiction(eqs: List<&2, List<&2, I.STerm>>) -> VacuityStatus:
  match eqs:
    case Nil{}:
      VacConsistent{}
    case Con{h, t}:
      check_ideal_unit_contradiction.on(I.solve_eq_cofactors(I.SPoly.const(I.Rat.one()), Con{h, t}))

def check_poly_hyps_consistent.on(eqs: List<&2, List<&2, I.STerm>>, mc: Maybe<&2, I.Cert>) -> VacuityStatus:
  match mc:
    case Some{cert}:
      VacContradictory{"Farkas/Positivstellensatz refutation of hypotheses: " ++ I.Cert.show(cert)}
    case None{}:
      check_ideal_unit_contradiction(eqs)

def check_poly_hyps_consistent(ph: PolyHyps) -> VacuityStatus:
  match ph:
    case PolyHyps{Nil{}, Nil{}, Nil{}, _}:
      VacConsistent{}
    case PolyHyps{+eqs, +les, +lts, _}:
      check_poly_hyps_consistent.on(eqs, I.solve_refute(eqs, les, lts, Nil{}))

def check_hypotheses_consistent.on(res: Result<&2, &2, String, PolyHyps>) -> VacuityStatus:
  match res:
    case Fail{reason}:
      VacContradictory{reason}
    case Done{ph}:
      check_poly_hyps_consistent(ph)

# Top-level anti-vacuity gate: flags contradictory assumptions via concrete
# ground rational checks, Farkas/Positivstellensatz refutation, and ideal checks.
def check_hypotheses_consistent(hyps: List<&2, InvGoal>) -> VacuityStatus:
  check_hypotheses_consistent.on(collect_poly_hyps(hyps))

# ----------------------------------------------------------------------------
# 6. Unified Algebraic & Inequality Solver Pipeline (`SolveOutcome`, `solve_goal`)
# ----------------------------------------------------------------------------

type SolveOutcome is Data:
  SolvedByRing{trace: String}
  SolvedByDec{trace: String}
  SolvedByFarkas{trace: String}
  RejectedVacuous{reason: String}
  Unsolved{reason: String}

def SolveOutcome.is_solved(o: SolveOutcome) -> Bool:
  match o:
    case SolvedByRing{_}: True{}
    case SolvedByDec{_}: True{}
    case SolvedByFarkas{_}: True{}
    case RejectedVacuous{_}: False{}
    case Unsolved{_}: False{}

def SolveOutcome.is_solved_by_ring(o: SolveOutcome) -> Bool:
  match o:
    case SolvedByRing{_}: True{}
    case _: False{}

def SolveOutcome.is_solved_by_dec(o: SolveOutcome) -> Bool:
  match o:
    case SolvedByDec{_}: True{}
    case _: False{}

def SolveOutcome.is_solved_by_farkas(o: SolveOutcome) -> Bool:
  match o:
    case SolvedByFarkas{_}: True{}
    case _: False{}

def SolveOutcome.is_rejected_vacuous(o: SolveOutcome) -> Bool:
  match o:
    case RejectedVacuous{_}: True{}
    case _: False{}

def SolveOutcome.show(o: SolveOutcome) -> String:
  match o:
    case SolvedByRing{t}:    "SolvedByRing(" ++ t ++ ")"
    case SolvedByDec{t}:     "SolvedByDec(" ++ t ++ ")"
    case SolvedByFarkas{t}:  "SolvedByFarkas(" ++ t ++ ")"
    case RejectedVacuous{r}: "RejectedVacuous(" ++ r ++ ")"
    case Unsolved{r}:        "Unsolved(" ++ r ++ ")"

def format_rw_note(rs: List<&2, RewriteRule>) -> String:
  match rs:
    case Nil{}:
      ""
    case Con{h, t}:
      " [rewrites=" ++ RewriteRule.show_list(Con{h, t}) ++ "]"

def solve_eq_antisym.step2(
  mc2: Maybe<&2, I.Cert>,
  c1: I.Cert,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  match mc2:
    case None{}:
      Unsolved{"Could not certify equality goal: " ++ InvGoal.show(goal)}
    case Some{c2}:
      SolvedByFarkas{"Antisymmetry via dual Farkas certificates: (<=) " ++ I.Cert.show(c1) ++ "; (>=) " ++ I.Cert.show(c2) ++ rw_note}

def solve_eq_antisym.step1(
  mc1: Maybe<&2, I.Cert>,
  +pl: List<&2, I.STerm>,
  +pr: List<&2, I.STerm>,
  +eqs: List<&2, List<&2, I.STerm>>,
  +les: List<&2, List<&2, I.STerm>>,
  +lts: List<&2, List<&2, I.STerm>>,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  match mc1:
    case None{}:
      Unsolved{"Could not certify equality goal: " ++ InvGoal.show(goal)}
    case Some{c1}:
      solve_eq_antisym.step2(I.solve_le_farkas(I.SPoly.sub(pl, pr), eqs, les, lts, Nil{}), c1, rw_note, goal)

def solve_eq_antisym(
  +pl: List<&2, I.STerm>,
  +pr: List<&2, I.STerm>,
  +eqs: List<&2, List<&2, I.STerm>>,
  +les: List<&2, List<&2, I.STerm>>,
  +lts: List<&2, List<&2, I.STerm>>,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  solve_eq_antisym.step1(I.solve_le_farkas(I.SPoly.sub(pr, pl), eqs, les, lts, Nil{}), pl, pr, eqs, les, lts, rw_note, goal)

def solve_eq_cofactors.on(
  mc: Maybe<&2, List<&2, I.SExpr>>,
  +pl: List<&2, I.STerm>,
  +pr: List<&2, I.STerm>,
  +eqs: List<&2, List<&2, I.STerm>>,
  +les: List<&2, List<&2, I.STerm>>,
  +lts: List<&2, List<&2, I.STerm>>,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  match mc:
    case Some{cofs}:
      SolvedByRing{"Ideal membership certificate: cofs=" ++ List.show(~&2, ~I.SExpr, ~I.SExpr.show, cofs) ++ rw_note}
    case None{}:
      solve_eq_antisym(pl, pr, eqs, les, lts, rw_note, goal)

def solve_eq_with_hyps.check(
  is_ring_eq: Bool,
  +ql: R.QExpr,
  +qr: R.QExpr,
  +eqs: List<&2, List<&2, I.STerm>>,
  +les: List<&2, List<&2, I.STerm>>,
  +lts: List<&2, List<&2, I.STerm>>,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  match is_ring_eq:
    case True{}:
      SolvedByRing{"Canonical R.QPoly identity (lhs - rhs == 0)" ++ rw_note}
    case False{}:
      +pl = I.SPoly.norm(qexpr_to_sexpr(ql))
      +pr = I.SPoly.norm(qexpr_to_sexpr(qr))
      solve_eq_cofactors.on(I.solve_eq_cofactors(I.SPoly.sub(pl, pr), eqs), pl, pr, eqs, les, lts, rw_note, goal)

def solve_eq_with_hyps.on(
  ml: Maybe<&2, R.QExpr>,
  mr: Maybe<&2, R.QExpr>,
  +nl: InvExpr,
  +nr: InvExpr,
  +eqs: List<&2, List<&2, I.STerm>>,
  +les: List<&2, List<&2, I.STerm>>,
  +lts: List<&2, List<&2, I.STerm>>,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  match ml mr:
    case Some{+ql} Some{+qr}:
      solve_eq_with_hyps.check(qexpr_poly_eq(ql, qr), ql, qr, eqs, les, lts, rw_note, goal)
    case _ _:
      bool_pick(SolveOutcome, inv_expr_eq(nl, nr),
        SolvedByRing{"Category rewrite syntactic identity" ++ rw_note},
        Unsolved{"Equality contains non-polynomial subexpression: " ++ InvGoal.show(goal)})

def solve_eq_with_hyps(
  +nl: InvExpr,
  +nr: InvExpr,
  +ph: PolyHyps,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  PolyHyps{+eqs, +les, +lts, _} = ph
  solve_eq_with_hyps.on(compile_to_qexpr(nl), compile_to_qexpr(nr), nl, nr, eqs, les, lts, rw_note, goal)

def solve_eq_goal(+nl: InvExpr, +nr: InvExpr, +ph: PolyHyps, +rw_note: String, +goal: InvGoal) -> SolveOutcome:
  match nl nr:
    case IEConst{+cl} IEConst{+cr}:
      bool_pick(SolveOutcome, q_dec_eq(cl, cr),
        SolvedByDec{"Ground rational equality " ++ q_show(cl) ++ " == " ++ q_show(cr) ++ rw_note},
        Unsolved{"Ground rational equality is false: " ++ q_show(cl) ++ " != " ++ q_show(cr)})
    case a b:
      solve_eq_with_hyps(a, b, ph, rw_note, goal)

def solve_le_farkas_stage.on(mc: Maybe<&2, I.Cert>, +rw_note: String, +goal: InvGoal) -> SolveOutcome:
  match mc:
    case Some{cert}:
      SolvedByFarkas{"Farkas/Positivstellensatz certificate for lhs <= rhs: " ++ I.Cert.show(cert) ++ rw_note}
    case None{}:
      Unsolved{"No Farkas/Positivstellensatz certificate found for: " ++ InvGoal.show(goal)}

def solve_le_farkas_stage(
  +diff: List<&2, I.STerm>,
  +eqs: List<&2, List<&2, I.STerm>>,
  +les: List<&2, List<&2, I.STerm>>,
  +lts: List<&2, List<&2, I.STerm>>,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  match diff:
    case Nil{}:
      SolvedByRing{"Reflexive polynomial inequality (rhs - lhs == 0)" ++ rw_note}
    case Con{I.STerm{+c, Nil{}}, Nil{}}:
      bool_pick(SolveOutcome, I.Rat.is_nonneg(c),
        SolvedByDec{"Constant rational difference rhs - lhs == " ++ I.Rat.show(c) ++ " >= 0" ++ rw_note},
        Unsolved{"Constant negative difference rhs - lhs == " ++ I.Rat.show(c) ++ " < 0"})
    case nonconst:
      solve_le_farkas_stage.on(I.solve_le_farkas(nonconst, eqs, les, lts, Nil{}), rw_note, goal)

def solve_le_goal.check(
  is_ring_eq: Bool,
  +ql: R.QExpr,
  +qr: R.QExpr,
  +eqs: List<&2, List<&2, I.STerm>>,
  +les: List<&2, List<&2, I.STerm>>,
  +lts: List<&2, List<&2, I.STerm>>,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  match is_ring_eq:
    case True{}:
      SolvedByRing{"Reflexive inequality from canonical R.QPoly equality" ++ rw_note}
    case False{}:
      solve_le_farkas_stage(
        I.SPoly.sub(I.SPoly.norm(qexpr_to_sexpr(qr)), I.SPoly.norm(qexpr_to_sexpr(ql))),
        eqs, les, lts, rw_note, goal)

def solve_le_goal.on(
  ml: Maybe<&2, R.QExpr>,
  mr: Maybe<&2, R.QExpr>,
  +a: InvExpr,
  +b: InvExpr,
  +eqs: List<&2, List<&2, I.STerm>>,
  +les: List<&2, List<&2, I.STerm>>,
  +lts: List<&2, List<&2, I.STerm>>,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  match ml mr:
    case Some{+ql} Some{+qr}:
      solve_le_goal.check(qexpr_poly_eq(ql, qr), ql, qr, eqs, les, lts, rw_note, goal)
    case _ _:
      bool_pick(SolveOutcome, inv_expr_eq(a, b),
        SolvedByRing{"Reflexive inequality from category rewrite identity" ++ rw_note},
        Unsolved{"Inequality contains non-polynomial subexpression: " ++ InvGoal.show(goal)})

def solve_le_goal(+nl: InvExpr, +nr: InvExpr, +ph: PolyHyps, +rw_note: String, +goal: InvGoal) -> SolveOutcome:
  match nl nr ph:
    case IEConst{+cl} IEConst{+cr} _:
      bool_pick(SolveOutcome, B.Q.dec_le(cl, cr),
        SolvedByDec{"Ground rational inequality " ++ q_show(cl) ++ " <= " ++ q_show(cr) ++ rw_note},
        Unsolved{"Ground rational inequality is false: " ++ q_show(cl) ++ " > " ++ q_show(cr)})
    case +a +b PolyHyps{+eqs, +les, +lts, _}:
      solve_le_goal.on(compile_to_qexpr(a), compile_to_qexpr(b), a, b, eqs, les, lts, rw_note, goal)

def solve_lt_farkas_stage.on(mc: Maybe<&2, I.Cert>, +rw_note: String, +goal: InvGoal) -> SolveOutcome:
  match mc:
    case Some{cert}:
      SolvedByFarkas{"Strict Farkas/Positivstellensatz certificate for lhs < rhs: " ++ I.Cert.show(cert) ++ rw_note}
    case None{}:
      Unsolved{"No strict Farkas/Positivstellensatz certificate found for: " ++ InvGoal.show(goal)}

def solve_lt_farkas_stage(
  +diff: List<&2, I.STerm>,
  +eqs: List<&2, List<&2, I.STerm>>,
  +les: List<&2, List<&2, I.STerm>>,
  +lts: List<&2, List<&2, I.STerm>>,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  match diff:
    case Nil{}:
      Unsolved{"Strict inequality is identically false (lhs == rhs): " ++ InvGoal.show(goal)}
    case Con{I.STerm{+c, Nil{}}, Nil{}}:
      bool_pick(SolveOutcome, I.Rat.is_pos(c),
        SolvedByDec{"Constant positive difference rhs - lhs == " ++ I.Rat.show(c) ++ " > 0" ++ rw_note},
        Unsolved{"Constant non-positive difference rhs - lhs == " ++ I.Rat.show(c) ++ " <= 0"})
    case nonconst:
      solve_lt_farkas_stage.on(I.solve_lt_farkas(nonconst, eqs, les, lts, Nil{}), rw_note, goal)

def solve_lt_goal.on(
  ml: Maybe<&2, R.QExpr>,
  mr: Maybe<&2, R.QExpr>,
  +eqs: List<&2, List<&2, I.STerm>>,
  +les: List<&2, List<&2, I.STerm>>,
  +lts: List<&2, List<&2, I.STerm>>,
  +rw_note: String,
  +goal: InvGoal
) -> SolveOutcome:
  match ml mr:
    case Some{+ql} Some{+qr}:
      solve_lt_farkas_stage(
        I.SPoly.sub(I.SPoly.norm(qexpr_to_sexpr(qr)), I.SPoly.norm(qexpr_to_sexpr(ql))),
        eqs, les, lts, rw_note, goal)
    case _ _:
      Unsolved{"Strict inequality contains non-polynomial subexpression: " ++ InvGoal.show(goal)}

def solve_lt_goal(+nl: InvExpr, +nr: InvExpr, +ph: PolyHyps, +rw_note: String, +goal: InvGoal) -> SolveOutcome:
  match nl nr ph:
    case IEConst{+cl} IEConst{+cr} _:
      bool_pick(SolveOutcome, Bool.not(B.Q.dec_le(cr, cl)),
        SolvedByDec{"Ground rational strict inequality " ++ q_show(cl) ++ " < " ++ q_show(cr) ++ rw_note},
        Unsolved{"Ground rational strict inequality is false: " ++ q_show(cl) ++ " >= " ++ q_show(cr)})
    case +a +b PolyHyps{+eqs, +les, +lts, _}:
      solve_lt_goal.on(compile_to_qexpr(a), compile_to_qexpr(b), eqs, les, lts, rw_note, goal)

def solve_goal_with_consistent_hyps(+ph: PolyHyps, +goal: InvGoal) -> SolveOutcome:
  match goal:
    case GoalEq{+l, +r}:
      +pl = normalize_with_trace(default_norm_fuel(), l)
      +pr = normalize_with_trace(default_norm_fuel(), r)
      +rw_note = format_rw_note(List.append(&2, RewriteRule, traced_rules(pl), traced_rules(pr)))
      solve_eq_goal(traced_expr(pl), traced_expr(pr), ph, rw_note, GoalEq{l, r})
    case GoalLe{+l, +r}:
      +pl = normalize_with_trace(default_norm_fuel(), l)
      +pr = normalize_with_trace(default_norm_fuel(), r)
      +rw_note = format_rw_note(List.append(&2, RewriteRule, traced_rules(pl), traced_rules(pr)))
      solve_le_goal(traced_expr(pl), traced_expr(pr), ph, rw_note, GoalLe{l, r})
    case GoalLt{+l, +r}:
      +pl = normalize_with_trace(default_norm_fuel(), l)
      +pr = normalize_with_trace(default_norm_fuel(), r)
      +rw_note = format_rw_note(List.append(&2, RewriteRule, traced_rules(pl), traced_rules(pr)))
      solve_lt_goal(traced_expr(pl), traced_expr(pr), ph, rw_note, GoalLt{l, r})

def solve_goal.on_vac(vs: VacuityStatus, +ph: PolyHyps, +goal: InvGoal) -> SolveOutcome:
  match vs:
    case VacContradictory{reason}:
      RejectedVacuous{reason}
    case VacConsistent{}:
      solve_goal_with_consistent_hyps(ph, goal)

def solve_goal.on_hyps(res: Result<&2, &2, String, PolyHyps>, +goal: InvGoal) -> SolveOutcome:
  match res:
    case Fail{reason}:
      RejectedVacuous{reason}
    case Done{+ph}:
      solve_goal.on_vac(check_poly_hyps_consistent(ph), ph, goal)

# Unified algebraic & inequality solver pipeline:
#   1. Enforces anti-vacuity gate on `hyps` before claiming any proof
#   2. Normalizes category invariants via `normalize_with_trace`
#   3. Dispatches to decidable ground arithmetic, canonical `R.QPoly` ring,
#      polynomial ideal cofactors, or Farkas / Positivstellensatz certificates
def solve_goal(+hyps: List<&2, InvGoal>, +goal: InvGoal) -> SolveOutcome:
  solve_goal.on_hyps(collect_poly_hyps(hyps), goal)

# ----------------------------------------------------------------------------
# 7. Verified Zero-Axiom Sanity Theorems
# ----------------------------------------------------------------------------

# Theorem 1: `check_poly_eq` certifies the universal two-prime fusion identity
#   `(V + V)^3 - (V^3 + V^3 + beta*(V + V)^2*g) == 2 * V^2 * (3*V - 2*beta*g)`
def thm_two_prime_fusion_exact() ->
  {check_poly_eq(
    raw_mitosis_diff(IEVar{0n}, IEVar{0n}, IEVar{1n}, IEVar{2n}),
    two_prime_fusion_rhs(IEVar{0n}, IEVar{1n}, IEVar{2n})
  ) == True{} : Bool}:
  {==}

# Theorem 2: `check_poly_eq` certifies that `IEMitosisDiff{v, v, g, beta}`
# normalizes via `RWMitosisSymmetricFusion` to match the raw cubic mitosis difference
def thm_two_prime_fusion_rewrite_exact() ->
  {check_poly_eq(
    IEMitosisDiff{IEVar{0n}, IEVar{0n}, IEVar{1n}, IEVar{2n}},
    raw_mitosis_diff(IEVar{0n}, IEVar{0n}, IEVar{1n}, IEVar{2n})
  ) == True{} : Bool}:
  {==}

# Theorem 3: `check_poly_eq` certifies the spatial cubic mitosis <-> Laplacian identity
#   `(vA + vB)^3 - (vA^3 + vB^3 + beta*(vA + vB)^2*wCut) == 3*vA*vB*(vA + vB) - beta*(vA + vB)^2*wCut`
def thm_spatial_mitosis_laplacian_exact() ->
  {check_poly_eq(
    raw_mitosis_diff(IEVar{0n}, IEVar{1n}, IEVar{2n}, IEVar{3n}),
    spatial_mitosis_laplacian_rhs(IEVar{0n}, IEVar{1n}, IEVar{2n}, IEVar{3n})
  ) == True{} : Bool}:
  {==}

# Theorem 4: `check_poly_eq` certifies that `IEMitosisDiff{vA, vB, wCut, beta}`
# normalizes via `RWMitosisLaplacian` to match the raw cubic mitosis difference
def thm_spatial_mitosis_rewrite_exact() ->
  {check_poly_eq(
    IEMitosisDiff{IEVar{0n}, IEVar{1n}, IEVar{2n}, IEVar{3n}},
    raw_mitosis_diff(IEVar{0n}, IEVar{1n}, IEVar{2n}, IEVar{3n})
  ) == True{} : Bool}:
  {==}

# Theorem 5: `check_poly_eq` certifies 4-axis Compass cancellation
#   `IEFourAxisSum{w, x, y, z} == four_axis_expanded(w, x, y, z) == 0`
def thm_four_axis_cancellation_exact() ->
  {check_poly_eq(
    four_axis_expanded(IEVar{0n}, IEVar{1n}, IEVar{2n}, IEVar{3n}),
    IEFourAxisSum{IEVar{0n}, IEVar{1n}, IEVar{2n}, IEVar{3n}}
  ) == True{} : Bool}:
  {==}

# Theorem 6: `check_poly_eq` certifies the exact T3 Compass spectral gap `4/3`
# and tetrahedron birth threshold `(9/4) * mu(T3) == 3`
def thm_compass_T3_gap_and_birth() ->
  B.PAnd<&2, &2,
    {check_poly_eq(
      IEShellGap{IEConst{B.Q.zero()}, IEConst{B.Q.three()}},
      IEConst{q_four_thirds()}
    ) == True{} : Bool},
    {check_poly_eq(
      IEMul{IEConst{q_nine_fourths()}, IEShellGap{IEConst{B.Q.zero()}, IEConst{B.Q.three()}}},
      IEConst{B.Q.three()}
    ) == True{} : Bool}>:
  B.AndIntro{{==}, {==}}

# Theorem 7: Universal `B.Q.eq` soundness of two-prime fusion through `qexpr_poly_eq_sound`
def thm_two_prime_fusion_universal(+V: B.Q, +g: B.Q, +beta: B.Q) ->
  B.Q.eq(
    B.Q.sub(
      B.Q.mul(B.Q.add(V, V), B.Q.mul(B.Q.add(V, V), B.Q.add(V, V))),
      B.Q.add(
        B.Q.add(B.Q.mul(V, B.Q.mul(V, V)), B.Q.mul(V, B.Q.mul(V, V))),
        B.Q.mul(beta, B.Q.mul(B.Q.mul(B.Q.add(V, V), B.Q.add(V, V)), g)))),
    B.Q.mul(
      B.Q.mul(B.Q.two(), B.Q.mul(V, V)),
      B.Q.sub(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))))):
  +env = {Con{V, Con{g, Con{beta, Nil{}}}} : R.QEnv()}
  +ql = {R.QSub{
    R.QMul{R.QAdd{R.QV{0}, R.QV{0}}, R.QMul{R.QAdd{R.QV{0}, R.QV{0}}, R.QAdd{R.QV{0}, R.QV{0}}}},
    R.QAdd{
      R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QV{0}}}, R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QV{0}}}},
      R.QMul{R.QV{2}, R.QMul{R.QMul{R.QAdd{R.QV{0}, R.QV{0}}, R.QAdd{R.QV{0}, R.QV{0}}}, R.QV{1}}}}} : R.QExpr}
  +qr = {R.QMul{
    R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QV{0}}},
    R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{2}, R.QV{1}}}}} : R.QExpr}
  qexpr_poly_eq_sound(env, ql, qr, {==})

# Theorem 8: Universal `B.Q.eq` soundness of spatial cubic mitosis <-> Laplacian
# through `qexpr_poly_eq_sound`
def thm_spatial_mitosis_universal(+vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q) ->
  B.Q.eq(
    B.Q.sub(
      B.Q.mul(B.Q.add(vA, vB), B.Q.mul(B.Q.add(vA, vB), B.Q.add(vA, vB))),
      B.Q.add(
        B.Q.add(B.Q.mul(vA, B.Q.mul(vA, vA)), B.Q.mul(vB, B.Q.mul(vB, vB))),
        B.Q.mul(beta, B.Q.mul(B.Q.mul(B.Q.add(vA, vB), B.Q.add(vA, vB)), wCut)))),
    B.Q.sub(
      B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
      B.Q.mul(beta, B.Q.mul(B.Q.mul(B.Q.add(vA, vB), B.Q.add(vA, vB)), wCut)))):
  +env = {Con{vA, Con{vB, Con{wCut, Con{beta, Nil{}}}}} : R.QEnv()}
  +ql = {R.QSub{
    R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}},
    R.QAdd{
      R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QV{0}}}, R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QV{1}}}},
      R.QMul{R.QV{3}, R.QMul{R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QV{2}}}}} : R.QExpr}
  +qr = {R.QSub{
    R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}},
    R.QMul{R.QV{3}, R.QMul{R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QV{2}}}} : R.QExpr}
  qexpr_poly_eq_sound(env, ql, qr, {==})

# Theorem 9: End-to-end `solve_goal` sanity checks:
#   - Ring certifies two-prime fusion
#   - Dec certifies T3 birth threshold
#   - Vacuity gate rejects contradictory hypotheses (`x <= 0` and `1 <= x`)
#   - Farkas certifies strict transitivity (`x <= y`, `y < z` |- `x < z`)
#   - Nonlinear Positivstellensatz certifies Two-Prime Fusion Phase Boundary:
#     `0 <= v, 3*v <= 2*beta*g |- IEMitosisDiff{v, v, g, beta} <= 0`!
def thm_pipeline_ring_two_prime_fusion() ->
  {SolveOutcome.is_solved_by_ring(
    solve_goal(
      Nil{},
      GoalEq{
        IEMitosisDiff{IEVar{0n}, IEVar{0n}, IEVar{1n}, IEVar{2n}},
        two_prime_fusion_rhs(IEVar{0n}, IEVar{1n}, IEVar{2n})})
  ) == True{} : Bool}:
  {==}

def thm_pipeline_dec_T3_birth() ->
  {SolveOutcome.is_solved_by_dec(
    solve_goal(
      Nil{},
      GoalEq{
        IEMul{IEConst{q_nine_fourths()}, IEShellGap{IEConst{B.Q.zero()}, IEConst{B.Q.three()}}},
        IEConst{B.Q.three()}})
  ) == True{} : Bool}:
  {==}

def thm_pipeline_rejects_vacuous_hyps() ->
  {SolveOutcome.is_rejected_vacuous(
    solve_goal(
      Con{GoalLe{IEVar{0n}, IEConst{B.Q.zero()}},
      Con{GoalLe{IEConst{B.Q.one()}, IEVar{0n}}, Nil{}}},
      GoalEq{IEVar{0n}, IEVar{1n}})
  ) == True{} : Bool}:
  {==}

def thm_pipeline_farkas_strict_trans() ->
  {SolveOutcome.is_solved_by_farkas(
    solve_goal(
      Con{GoalLe{IEVar{0n}, IEVar{1n}},
      Con{GoalLt{IEVar{1n}, IEVar{2n}}, Nil{}}},
      GoalLt{IEVar{0n}, IEVar{2n}})
  ) == True{} : Bool}:
  {==}

def thm_pipeline_farkas_two_prime_fusion_boundary() ->
  {SolveOutcome.is_solved_by_farkas(
    solve_goal(
      Con{GoalLe{IEConst{B.Q.zero()}, IEVar{0n}},
      Con{GoalLe{
            IEMul{IEConst{B.Q.three()}, IEVar{0n}},
            IEMul{IEConst{B.Q.two()}, IEMul{IEVar{2n}, IEVar{1n}}}},
      Nil{}}},
      GoalLe{
        IEMitosisDiff{IEVar{0n}, IEVar{0n}, IEVar{1n}, IEVar{2n}},
        IEConst{B.Q.zero()}})
  ) == True{} : Bool}:
  {==}

# Theorem 10: Non-triviality check (`x0 != x1` is honestly rejected by `check_poly_eq`)
def thm_nontrivial_distinct_vars() ->
  {check_poly_eq(IEVar{0n}, IEVar{1n}) == False{} : Bool}:
  {==}
