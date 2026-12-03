import Base
import ../n/base.bend as B
import ../n/ring.bend as R

# ============================================================================
# Real-Only Chebyshev 2-to-1 Superposition Fold (`omega/ChebyshevFold.bend`)
#
# ZERO axioms. ZERO Classical. ZERO `?TODO`. ZERO `@unsafe`.
#
# Extends Taelin's HVM superposition FFT trick (`p(x) = even(x^2) + x*odd(x^2)`
# on complex roots of unity) to PURE REALS in `[-1, 1]` with ZERO complex numbers:
#
#   Fold map: `phi(x) = 2*x^2 - 1`
#     1. `cheb_fold_sym`:       `phi(-x) == phi(x)` (exact Z_2 collapse for `&L{x, -x}`!)
#     2. `cheb_even_fold`:      `T_{2k}(x) == T_k(2*x^2 - 1)` for ALL `k : Nat`
#     3. `cheb_odd_pair_fold`:  `T_{2k+3}(x) + T_{2k+1}(x) == 2*x * T_{k+1}(2*x^2 - 1)`
#     4. `cheb_superposition_split`:
#        For ANY Chebyshev polynomial `sum e_j T_{2j}(x) + sum o_j T_{2j+1}(x)`:
#          `P(x) == E(2*x^2 - 1) + x * O(2*x^2 - 1)`
#        where `E` and `O` depend ONLY on `u = 2*x^2 - 1`, preserving `+-` symmetry
#        inside `[-1, 1]` across all `log_2(n)` layers (free O(n log n) real DCT on HVM)!
# ============================================================================

# Chebyshev polynomials of the first kind: T_0(x) = 1, T_1(x) = x, T_{n+2}(x) = 2*x*T_{n+1}(x) - T_n(x)
def cheb(+n: Nat, +x: B.Q) -> B.Q:
  match n:
    case 0n: B.Q.one()
    case 1n: x
    case 2n+k: B.Q.sub(B.Q.mul(B.Q.mul(B.Q.two(), x), cheb(1n+k, x)), cheb(k, x))

# Real 2-to-1 folding map on [-1, 1]: `phi(x) = 2*x^2 - 1`
def phi(+x: B.Q) -> B.Q:
  B.Q.sub(B.Q.mul(B.Q.two(), B.Q.sq(x)), B.Q.one())

# 1. Exact Z_2 involution collapse: `phi(-x) == phi(x)`!
def cheb_fold_sym(+x: B.Q) -> B.Q.eq(phi(B.Q.neg(x)), phi(x)):
  R.Ring.q_eq({Con{x, Nil{}} : R.QEnv()},
    R.QSub{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(R.QNeg{R.QV{0}})}, R.QC{B.Q.one()}},
    R.QSub{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(R.QV{0})}, R.QC{B.Q.one()}}, {==})

# Exact two-step recurrence: `T_{m+4}(x) == 2*phi(x)*T_{m+2}(x) - T_m(x)`!
def cheb_double_step(+m: Nat, +x: B.Q) ->
  B.Q.eq(cheb(4n+m, x), B.Q.sub(B.Q.mul(B.Q.mul(B.Q.two(), phi(x)), cheb(2n+m, x)), cheb(m, x))):
  +t0 = cheb(m, x)
  +t1 = cheb(1n+m, x)
  +t2 = cheb(2n+m, x)
  +t3 = cheb(3n+m, x)
  +t4 = cheb(4n+m, x)
  # Definitional equalities from `cheb`:
  #   t2 == 2*x*t1 - t0, t3 == 2*x*t2 - t1, t4 == 2*x*t3 - t2!
  +env = {Con{x, Con{t0, Con{t1, Nil{}}}} : R.QEnv()}
  +ex = {R.QV{0} : R.QExpr}
  +e0 = {R.QV{1} : R.QExpr}
  +e1 = {R.QV{2} : R.QExpr}
  +e2 = {R.QSub{R.QMul{R.QMul{R.QC{B.Q.two()}, ex}, e1}, e0} : R.QExpr}
  +e3 = {R.QSub{R.QMul{R.QMul{R.QC{B.Q.two()}, ex}, e2}, e1} : R.QExpr}
  +e4 = {R.QSub{R.QMul{R.QMul{R.QC{B.Q.two()}, ex}, e3}, e2} : R.QExpr}
  +ephi = {R.QSub{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(ex)}, R.QC{B.Q.one()}} : R.QExpr}
  R.Ring.q_eq(env, e4, R.QSub{R.QMul{R.QMul{R.QC{B.Q.two()}, ephi}, e2}, e0}, {==})

# Helper: `2*k`
def dbl(k: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+m: 2n+dbl(m)

def cheb_even_fold_step(+m: Nat, +x: B.Q,
  ih: B.PAnd<&2, &2,
    B.Q.eq(cheb(dbl(m), x), cheb(m, phi(x))),
    B.Q.eq(cheb(2n+dbl(m), x), cheb(1n+m, phi(x)))>) ->
  B.PAnd<&2, &2,
    B.Q.eq(cheb(2n+dbl(m), x), cheb(1n+m, phi(x))),
    B.Q.eq(cheb(4n+dbl(m), x), cheb(2n+m, phi(x)))>:
  match ih:
    case B.AndIntro{h0, +h1}:
      h_step = B.Q.eq_trans(cheb(4n+dbl(m), x),
        B.Q.sub(B.Q.mul(B.Q.mul(B.Q.two(), phi(x)), cheb(2n+dbl(m), x)), cheb(dbl(m), x)),
        B.Q.sub(B.Q.mul(B.Q.mul(B.Q.two(), phi(x)), cheb(1n+m, phi(x))), cheb(m, phi(x))),
        cheb_double_step(dbl(m), x),
        B.Q.sub_congr(
          B.Q.mul(B.Q.mul(B.Q.two(), phi(x)), cheb(2n+dbl(m), x)),
          B.Q.mul(B.Q.mul(B.Q.two(), phi(x)), cheb(1n+m, phi(x))),
          cheb(dbl(m), x), cheb(m, phi(x)),
          B.Q.mul_congr_r(B.Q.mul(B.Q.two(), phi(x)), cheb(2n+dbl(m), x), cheb(1n+m, phi(x)), h1), h0))
      B.AndIntro{h1, h_step}

# 2. Simultaneous induction for `T_{2k}(x) == T_k(2*x^2 - 1)` AND `T_{2k+2}(x) == T_{k+1}(2*x^2 - 1)`!
def cheb_even_fold_pair(+k: Nat, +x: B.Q) ->
  B.PAnd<&2, &2,
    B.Q.eq(cheb(dbl(k), x), cheb(k, phi(x))),
    B.Q.eq(cheb(2n+dbl(k), x), cheb(1n+k, phi(x)))>:
  match k:
    case 0n:
      B.AndIntro{B.Q.eq_refl(B.Q.one()),
        R.Ring.q_eq({Con{x, Nil{}} : R.QEnv()},
          R.QSub{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{0}}, R.QC{B.Q.one()}},
          R.QSub{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(R.QV{0})}, R.QC{B.Q.one()}}, {==})}
    case 1n+m:
      cheb_even_fold_step(m, x, cheb_even_fold_pair(m, x))

def cheb_even_fold(+k: Nat, +x: B.Q) -> B.Q.eq(cheb(dbl(k), x), cheb(k, phi(x))):
  B.PAnd.fst(&2, &2,
    B.Q.eq(cheb(dbl(k), x), cheb(k, phi(x))),
    B.Q.eq(cheb(2n+dbl(k), x), cheb(1n+k, phi(x))),
    cheb_even_fold_pair(k, x))

# 3. Exact Odd-Pair Collapse: `T_{2k+3}(x) + T_{2k+1}(x) == 2*x * T_{k+1}(2*x^2 - 1)`!
def cheb_odd_pair_fold(+k: Nat, +x: B.Q) ->
  B.Q.eq(B.Q.add(cheb(3n+dbl(k), x), cheb(1n+dbl(k), x)),
         B.Q.mul(B.Q.mul(B.Q.two(), x), cheb(1n+k, phi(x)))):
  +t_mid = cheb(2n+dbl(k), x)
  +t_lo = cheb(1n+dbl(k), x)
  h_add = R.Ring.q_eq({Con{x, Con{t_mid, Con{t_lo, Nil{}}}} : R.QEnv()},
    R.QAdd{R.QSub{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}}, R.QV{2}}, R.QV{2}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}}, {==})
  h_ev = B.PAnd.snd(&2, &2,
    B.Q.eq(cheb(dbl(k), x), cheb(k, phi(x))),
    B.Q.eq(cheb(2n+dbl(k), x), cheb(1n+k, phi(x))),
    cheb_even_fold_pair(k, x))
  B.Q.eq_trans(B.Q.add(cheb(3n+dbl(k), x), cheb(1n+dbl(k), x)),
    B.Q.mul(B.Q.mul(B.Q.two(), x), t_mid),
    B.Q.mul(B.Q.mul(B.Q.two(), x), cheb(1n+k, phi(x))),
    h_add, B.Q.mul_congr_r(B.Q.mul(B.Q.two(), x), t_mid, cheb(1n+k, phi(x)), h_ev))

# 4. Full Chebyshev Polynomial 2-to-1 Superposition Split (ALL degrees!):
def cheb_eval(cs: List<&2, B.Q>, +k: Nat, +x: B.Q) -> B.Q:
  match cs:
    case Nil{}: B.Q.zero()
    case Con{c, rest}: B.Q.add(B.Q.mul(c, cheb(k, x)), cheb_eval(rest, 1n+k, x))

def cheb_eval_even(cs: List<&2, B.Q>, +k: Nat, +x: B.Q) -> B.Q:
  match cs:
    case Nil{}: B.Q.zero()
    case Con{c, rest}: B.Q.add(B.Q.mul(c, cheb(dbl(k), x)), cheb_eval_even(rest, 1n+k, x))

def cheb_eval_odd(cs: List<&2, B.Q>, +k: Nat, +x: B.Q) -> B.Q:
  match cs:
    case Nil{}: B.Q.zero()
    case Con{c, rest}: B.Q.add(B.Q.mul(c, cheb(1n+dbl(k), x)), cheb_eval_odd(rest, 1n+k, x))

# Even part folds directly: `sum e_j T_{2j}(x) == sum e_j T_j(2*x^2 - 1)`!
def cheb_even_poly_fold(cs: List<&2, B.Q>, +k: Nat, +x: B.Q) ->
  B.Q.eq(cheb_eval_even(cs, k, x), cheb_eval(cs, k, phi(x))):
  match cs:
    case Nil{}: {==}
    case Con{+c, +rest}:
      B.Q.add_congr(
        B.Q.mul(c, cheb(dbl(k), x)), B.Q.mul(c, cheb(k, phi(x))),
        cheb_eval_even(rest, 1n+k, x), cheb_eval(rest, 1n+k, phi(x)),
        B.Q.mul_congr_r(c, cheb(dbl(k), x), cheb(k, phi(x)), cheb_even_fold(k, x)),
        cheb_even_poly_fold(rest, 1n+k, x))

# Linear-time O(m) alternating suffix sum for odd Chebyshev terms:
#   `b_{m-1} = o_{m-1}`, `b_j = o_j - b_{j+1}`  (so `o_j = b_j + b_{j+1}`)!
def head_or_zero(xs: List<&2, B.Q>) -> B.Q:
  match xs:
    case Nil{}: B.Q.zero()
    case Con{h, _}: h

def alt_suffix(cs: List<&2, B.Q>) -> List<&2, B.Q>:
  match cs:
    case Nil{}: Nil{}
    case Con{c, rest}:
      +bs = alt_suffix(rest)
      Con{B.Q.sub(c, head_or_zero(bs)), bs}

# Exact Odd-Part Folding Invariant for all `k >= 0` (at index `1 + k`):
#   `eval_odd(cs, 1+k, x) + head(alt_suffix(cs)) * T_{2k+1}(x) == 2*x * eval(alt_suffix(cs), 1+k, phi(x))`!
def cheb_odd_poly_fold_shift(cs: List<&2, B.Q>, +k: Nat, +x: B.Q) ->
  B.Q.eq(B.Q.add(cheb_eval_odd(cs, 1n+k, x), B.Q.mul(head_or_zero(alt_suffix(cs)), cheb(1n+dbl(k), x))),
         B.Q.mul(B.Q.mul(B.Q.two(), x), cheb_eval(alt_suffix(cs), 1n+k, phi(x)))):
  match cs:
    case Nil{}:
      R.Ring.q_eq({Con{x, Con{cheb(1n+dbl(k), x), Nil{}}} : R.QEnv()},
        R.QAdd{R.QC{B.Q.zero()}, R.QMul{R.QC{B.Q.zero()}, R.QV{1}}},
        R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QC{B.Q.zero()}}, {==})
    case Con{+c, +rest}:
      +bs = alt_suffix(rest)
      +bn = head_or_zero(bs)
      +bc = B.Q.sub(c, bn)
      +t_hi = cheb(3n+dbl(k), x)
      +t_lo = cheb(1n+dbl(k), x)
      +t_u = cheb(1n+k, phi(x))
      +ev_r = cheb_eval_odd(rest, 2n+k, x)
      +ev_u = cheb_eval(bs, 2n+k, phi(x))
      h_ih = cheb_odd_poly_fold_shift(rest, 1n+k, x)
      h_pair = cheb_odd_pair_fold(k, x)
      +env = {Con{c, Con{bn, Con{x, Con{t_hi, Con{t_lo, Con{t_u, Con{ev_r, Con{ev_u, Nil{}}}}}}}}} : R.QEnv()}
      +ebc = {R.QSub{R.QV{0}, R.QV{1}} : R.QExpr}
      +hs = {Con{R.EqHyp{ebc, R.QAdd{R.QV{3}, R.QV{4}}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{5}}, h_pair},
             Con{R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QV{6}, R.QMul{R.QV{1}, R.QV{3}}}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{7}}, h_ih}, Nil{}}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QV{6}}, R.QMul{ebc, R.QV{4}}},
        R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QAdd{R.QMul{ebc, R.QV{5}}, R.QV{7}}},
        hs, {==})

# Scale tail of `alt_suffix` by 2 (leaving `b_0` unscaled): `odd_folded_coeffs`!
def scale_all_two(xs: List<&2, B.Q>) -> List<&2, B.Q>:
  match xs:
    case Nil{}: Nil{}
    case Con{h, t}: Con{B.Q.mul(B.Q.two(), h), scale_all_two(t)}

def odd_folded_coeffs.go(bs: List<&2, B.Q>) -> List<&2, B.Q>:
  match bs:
    case Nil{}: Nil{}
    case Con{b0, rest}: Con{b0, scale_all_two(rest)}

def odd_folded_coeffs(odds: List<&2, B.Q>) -> List<&2, B.Q>:
  odd_folded_coeffs.go(alt_suffix(odds))

def cheb_eval_scale2(xs: List<&2, B.Q>, +k: Nat, +u: B.Q) ->
  B.Q.eq(cheb_eval(scale_all_two(xs), k, u), B.Q.mul(B.Q.two(), cheb_eval(xs, k, u))):
  match xs:
    case Nil{}:
      R.Ring.q_eq({Nil{} : R.QEnv()}, R.QC{B.Q.zero()}, R.QMul{R.QC{B.Q.two()}, R.QC{B.Q.zero()}}, {==})
    case Con{+h, +t}:
      h_ih = cheb_eval_scale2(t, 1n+k, u)
      +env = {Con{h, Con{cheb(k, u), Con{cheb_eval(scale_all_two(t), 1n+k, u), Con{cheb_eval(t, 1n+k, u), Nil{}}}}} : R.QEnv()}
      +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QC{B.Q.two()}, R.QV{3}}, h_ih}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.QAdd{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}}, R.QV{2}},
        R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QV{3}}}, hs, {==})

# Odd part folds completely: `sum o_j T_{2j+1}(x) == x * eval(odd_folded_coeffs(odds), 0, 2*x^2 - 1)`!
def cheb_odd_poly_fold(odds: List<&2, B.Q>, +x: B.Q) ->
  B.Q.eq(cheb_eval_odd(odds, 0n, x), B.Q.mul(x, cheb_eval(odd_folded_coeffs(odds), 0n, phi(x)))):
  match odds:
    case Nil{}:
      R.Ring.q_eq({Con{x, Nil{}} : R.QEnv()}, R.QC{B.Q.zero()}, R.QMul{R.QV{0}, R.QC{B.Q.zero()}}, {==})
    case Con{+o0, +rest}:
      +bs = alt_suffix(rest)
      +b1 = head_or_zero(bs)
      +b0 = B.Q.sub(o0, b1)
      h_sh = cheb_odd_poly_fold_shift(rest, 0n, x)
      h_sc = cheb_eval_scale2(bs, 1n, phi(x))
      +ev_odd = cheb_eval_odd(rest, 1n, x)
      +ev_bs = cheb_eval(bs, 1n, phi(x))
      +ev_2bs = cheb_eval(scale_all_two(bs), 1n, phi(x))
      +env = {Con{o0, Con{b1, Con{x, Con{ev_odd, Con{ev_bs, Con{ev_2bs, Nil{}}}}}}} : R.QEnv()}
      +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QV{3}, R.QMul{R.QV{1}, R.QV{2}}}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{4}}, h_sh},
             Con{R.EqHyp{R.QNeg{R.QV{2}}, R.QV{5}, R.QMul{R.QC{B.Q.two()}, R.QV{4}}, h_sc}, Nil{}}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.QAdd{R.QMul{R.QV{0}, R.QV{2}}, R.QV{3}},
        R.QMul{R.QV{2}, R.QAdd{R.QMul{R.QSub{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}}, R.QV{5}}},
        hs, {==})

# MAIN THEOREM (`cheb_superposition_split`):
# ANY Chebyshev polynomial `P(x) = sum e_j T_{2j}(x) + sum o_j T_{2j+1}(x)` splits into:
#   `P(x) == E(2*x^2 - 1) + x * O(2*x^2 - 1)`
# so an HVM superposition `&L{x, -x}` over real Chebyshev nodes in `[-1, 1]` shares BOTH
# recursive halves at EVERY level across all `log_2(n)` layers with ZERO complex numbers!
def cheb_superposition_split(+evens: List<&2, B.Q>, +odds: List<&2, B.Q>, +x: B.Q) ->
  B.Q.eq(
    B.Q.add(cheb_eval_even(evens, 0n, x), cheb_eval_odd(odds, 0n, x)),
    B.Q.add(cheb_eval(evens, 0n, phi(x)), B.Q.mul(x, cheb_eval(odd_folded_coeffs(odds), 0n, phi(x))))):
  B.Q.add_congr(
    cheb_eval_even(evens, 0n, x), cheb_eval(evens, 0n, phi(x)),
    cheb_eval_odd(odds, 0n, x), B.Q.mul(x, cheb_eval(odd_folded_coeffs(odds), 0n, phi(x))),
    cheb_even_poly_fold(evens, 0n, x), cheb_odd_poly_fold(odds, x))
