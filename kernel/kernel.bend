import Base
import ../n/base.bend as B
import ../n/ring.bend as R
import ./primes.bend as P
import ./entropy.bend as E
import ./equicat.bend as EC
import ./wallet.bend as W
import ./gauge.bend as G
import ./time.bend as T
import ./category.bend as C
import ./compass.bend as K

# ============================================================================
# Theory of N (`ToN`) — Unified Bend 2 Kernel Entrypoint (`kernel/kernel.bend`)
#
# Imports all 8 pure, zero-axiom Bend 2 Kernel pillars plus the shared
# arithmetic/ring foundations (`n/base.bend`, `n/ring.bend`):
#   - `../n/base.bend` (`B`): exact binary rationals, quaternions, governed flow
#   - `../n/ring.bend` (`R`): reflective polynomial / Farkas / ideal solver
#   - `./primes.bend`  (`P`): 4D Hurwitz quaternions, 24-cell, canonical primes
#   - `./entropy.bend` (`E`): constructive calculus, KL divergence, erasure, SDPI
#   - `./equicat.bend` (`EC`): abstract equidynamics categories & functors
#   - `./wallet.bend`  (`W`): universal adelic heights & product formula
#   - `./gauge.bend`   (`G`): SU(2) spin frames, loop naturality, Hecke T3 & T5
#   - `./time.bend`    (`T`): continuous dt^2 = 0 precession, Compass of Time,
#                             spin equidynamics & log-Sobolev dissipation
#   - `./category.bend`(`C`): 1-wire & 2-wire spin exchange categories,
#                             interchange law, bilateral trade, adelic wallets
#   - `./compass.bend` (`K`): anti-periodic dimension filter, Euclidean hole,
#                             4D Hurwitz prime birth, Hecke T7, constructive
#                             ω-logic H_ω, LPO/Markov wall, quantitative escape,
#                             Π^0_2 anti-boredom & ProofEconomy category laws
#
# ZERO axioms. ZERO `?TODO`. ZERO `@unsafe`. Mandatory termination.
# ============================================================================

# Unified cross-pillar smoke-test certificate touching symbols across ALL
# 10 imported modules (`B`, `R`, `P`, `E`, `EC`, `W`, `G`, `T`, `C`, `K`).
type KernelSmokeCert<L: E.LogSystem, fe: W.FactorEntry, omega: B.HQ, v: B.HQ, Tw: C.TradeWeight, p: C.TwoSpin, PE: K.ProofEconomy, k: Nat> is Type:
  KernelSmokeCert{
    ring_one_plus_one: B.Q.eq(B.Q.add(B.Q.one(), B.Q.one()), B.Q.two()),
    primes_non_comm: B.Not(B.HQ.eq(B.HQ.mul(P.alpha1(), P.beta1()), B.HQ.mul(P.beta1(), P.alpha1()))),
    entropy_erased_nn: B.Q.nonneg(E.erasedInfo(~L, B.PosQ.one(), B.PosQ.half(), B.PosQ.half(), B.PosQ.half())),
    equicat_id_erasure: B.Q.eq(EC.catErased(~K.cyclicLoopCat(), EC.Star{}, EC.Star{}, EC.EquiCat.id(K.cyclicLoopCat(), EC.Star{}), True{}), B.Q.zero()),
    wallet_prod_formula: B.PosQ.eq(B.PosQ.mul(W.entryArch(fe), W.entryPadic(fe)), B.PosQ.one()),
    gauge_hecke3_scalar: B.HQ.eq(G.hecke3(B.HQ.one()), B.HQ.one()),
    gauge_t3_t5_commute: B.PAnd<&2, &2,
      B.HQ.eq(G.hecke3(G.hecke5(v)), B.HQ.scale(G.qFortyFifth(), v)),
      B.HQ.eq(G.hecke5(G.hecke3(v)), B.HQ.scale(G.qFortyFifth(), v))>,
    time_compass_split: B.HQ.eq(
      B.HQ.mul(omega, v),
      B.HQ.add(B.HQ.scale(B.Q.neg(B.HQ.dot3(omega, v)), B.HQ.one()), B.HQ.scale(B.Q.half(), B.HQ.comm(omega, v)))),
    category_hecke3_irrev: B.Not(
      B.PEx<&2, &1,
        EC.EquiCat.Hom(C.spinExchCat(~L), EC.Star{}, EC.Star{}),
        g => @x: T.SpinState -> {
          EC.EquiCat.apply(C.spinExchCat(~L), EC.Star{}, EC.Star{}, g,
            EC.EquiCat.apply(C.spinExchCat(~L), EC.Star{}, EC.Star{}, C.heckeMorph(C.hecke3Contraction()), x)) == x : T.SpinState}>),
    category_trade_spin: B.Q.eq(
      B.Q.add(T.SpinState.r(C.TwoSpin.s1(C.runBilateralTrade(Tw, p))), T.SpinState.r(C.TwoSpin.s2(C.runBilateralTrade(Tw, p)))),
      B.Q.add(T.SpinState.r(C.TwoSpin.s1(p)), T.SpinState.r(C.TwoSpin.s2(p)))),
    compass_hecke7_scalar: B.HQ.eq(K.hecke7(B.HQ.one()), B.HQ.one()),
    compass_h_omega_cons: B.Not(K.Derives(0n, K.BAtom{False{}})),
    compass_hurwitz_hole: B.Q.eq(B.HQ.norm_sq(B.HQ.sub(K.hurwitzHalf(), K.hurwitzHalf())), B.Q.zero()),
    compass_quat_curv: B.Not(B.HQ.eq(B.HQ.comm(B.HQ.i(), B.HQ.j()), B.HQ.zero())),
    compass_cat_formation: B.PAnd<&2, &2,
      K.Nat.lt(K.ProofEconomy.budget(PE, 3n+k), K.ProofEconomy.searchCost(PE, 3n+k)),
      B.PAnd<&2, &2,
        K.Nat.le(K.ProofEconomy.catCost(PE, 3n+k), K.ProofEconomy.budget(PE, 3n+k)),
        K.Nat.lt(K.ProofEconomy.catCost(PE, 3n+k), K.ProofEconomy.searchCost(PE, 3n+k))>>
  }

def ton_kernel_unified_smoke_test(
  ~L: E.LogSystem,
  ~PE: K.ProofEconomy,
  +fe: W.FactorEntry,
  +omega: B.HQ,
  +v: B.HQ,
  +hOmega: B.HQ.is_pure(omega),
  +hV: B.HQ.is_pure(v),
  +Tw: C.TradeWeight,
  +p: C.TwoSpin,
  +k: Nat
) -> KernelSmokeCert<L, fe, omega, v, Tw, p, PE, k>:
  KernelSmokeCert{
    R.Ring.q_eq(Nil{}, R.QAdd{R.QC{B.Q.one()}, R.QC{B.Q.one()}}, R.QC{B.Q.two()}, {==}),
    P.hurwitz_primes_do_not_commute(),
    E.erasedInfo_nonneg(~L, B.PosQ.one(), B.PosQ.half(), B.PosQ.half(), B.PosQ.half()),
    EC.catErased_id_zero(~K.cyclicLoopCat(), EC.Star{}, True{}),
    W.entry_product_formula(fe),
    G.hecke3_preserves_scalar(),
    G.hecke3_hecke5_commute(v, hV),
    T.compass_of_time_split(omega, v, hOmega, hV),
    C.hecke3_not_iso_in_spinExch(~L),
    C.bilateral_trade_conserves_total_spin(Tw, p),
    K.hecke7_preserves_scalar(),
    K.h_omega_consistent(),
    K.hurwitz_heals_the_half_hole(),
    K.quat_comm_ij_ne_zero(),
    K.strong_pnp_forces_category_formation(~PE, k)
  }
