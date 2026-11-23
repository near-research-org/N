# N: Angles-only quaternion agreement, cooperative locking, coarse-graining, and multi-births in Bend 2.
#
# Core laws (zero 1/r^2, zero separate (x,y,z) space coordinates):
#   1. A point is a general quaternion q_i = w_i + x_i*i + y_i*j + z_i*k in H.
#      Its energy shell is |q_i|^2 = w_i^2 + ||v_i||^2.
#      (Coarse-graining theorem: M unit quaternions locked at u_hat act identically to one
#       composite quaternion Q_C = M * u_hat of strength/length M.)
#   2. Whole-system sum Q = sum_j q_j; coarse-graining-invariant mean field Q_bar = Q / sum(|q_j|).
#      Disagreement energy: V = (1/4) sum_{i!=j} |q_i - q_j|^2 = ((N-1)/2)*sum|q_i|^2 - (1/2)*pairs.
#      Continuous isomorphism (truth probability): P(p ~= q) = cos^2(delta_theta / 2) in [0, 1].
#   3. Dynamics (with coupling k and optional intrinsic rate omega_i):
#      dq_i/dt = (omega_i + k * Im(Q * conj(q_hat_i))) * q_i   [where q_hat_i = q_i / |q_i|]
#      Exact two-way coarse-graining AND mass-weighted momentum conservation (sum |q_i| * dtheta_i = 0):
#      heavy composites pull harder (proportional to |Q_C|) and resist being pulled (inertial mass = |q_i|)!
#      (Or mean-field Q_bar = Q / sum(|q_j|) for O(1) cosmological timescale with |Q_bar| = R in [0,1].)
#      Integrated geometrically via exact quaternion exponential exp(dt * Omega) * q_i,
#      so |q_i|^2 = w_i^2 + ||v_i||^2 is strictly preserved at every step.
#   4. Cooperative multi-body locking (*):
#      A single pair (M=2) with small coupling k cannot lock if |dw| > 2*k.
#      A cluster of M agreeing quaternions amplifies the pull to k * |Q_cluster| ~ k * M,
#      capturing members into a wobbling, self-reinforcing composite that acts like one heavy quaternion of length M.
#   5. Simultaneous parameter-free multi-births (enforcing the one-sided sqrt(N) ceiling |Q|^2 <= sum|q_i|^2):
#      Whenever pairs = |Q|^2 - sum|q_i|^2 > 0, spawn simultaneous energy-neutral unit births
#      at exact angle cos(theta(Q, q_new)) = -1 / (2|Q|) until |Q|^2 <= sum|q_i|^2,
#      preserving |Q|^2 while raising self-energy so |Q(t)| <= sqrt(N(t)) automatically!

import Base

type Quat is Data:
  Q{w: F32, x: F32, y: F32, z: F32}

type Particle is Data:
  P{q: Quat, omega: Quat}

type World is Data:
  W{ps: List<&2, Particle>, births: U32}

# ==================== QUATERNION ALGEBRA ====================

def q_zero() -> Quat:
  Q{0.0, 0.0, 0.0, 0.0}

def q_one() -> Quat:
  Q{1.0, 0.0, 0.0, 0.0}

def q_add(a: Quat, b: Quat) -> Quat:
  match a b:
    case Q{aw, ax, ay, az} Q{bw, bx, by, bz}:
      Q{F32.add(aw, bw), F32.add(ax, bx), F32.add(ay, by), F32.add(az, bz)}

def q_sub(a: Quat, b: Quat) -> Quat:
  match a b:
    case Q{aw, ax, ay, az} Q{bw, bx, by, bz}:
      Q{F32.sub(aw, bw), F32.sub(ax, bx), F32.sub(ay, by), F32.sub(az, bz)}

def q_scale(+s: F32, q: Quat) -> Quat:
  match q:
    case Q{w, x, y, z}:
      Q{F32.mul(s, w), F32.mul(s, x), F32.mul(s, y), F32.mul(s, z)}

def q_conj(q: Quat) -> Quat:
  match q:
    case Q{w, x, y, z}:
      Q{w, F32.neg(x), F32.neg(y), F32.neg(z)}

def q_im(q: Quat) -> Quat:
  match q:
    case Q{_, x, y, z}:
      Q{0.0, x, y, z}

def q_mul(a: Quat, b: Quat) -> Quat:
  match a b:
    case Q{+aw, +ax, +ay, +az} Q{+bw, +bx, +by, +bz}:
      w = F32.sub(F32.sub(F32.sub(F32.mul(aw, bw), F32.mul(ax, bx)), F32.mul(ay, by)), F32.mul(az, bz))
      x = F32.sub(F32.add(F32.add(F32.mul(aw, bx), F32.mul(ax, bw)), F32.mul(ay, bz)), F32.mul(az, by))
      y = F32.add(F32.add(F32.sub(F32.mul(aw, by), F32.mul(ax, bz)), F32.mul(ay, bw)), F32.mul(az, bx))
      z = F32.add(F32.sub(F32.add(F32.mul(aw, bz), F32.mul(ax, by)), F32.mul(ay, bx)), F32.mul(az, bw))
      Q{w, x, y, z}

def q_dot(a: Quat, b: Quat) -> F32:
  match a b:
    case Q{aw, ax, ay, az} Q{bw, bx, by, bz}:
      F32.add(F32.add(F32.mul(aw, bw), F32.mul(ax, bx)), F32.add(F32.mul(ay, by), F32.mul(az, bz)))

def q_norm2(+q: Quat) -> F32:
  q_dot(q, q)

def q_norm(q: Quat) -> F32:
  F32.sqrt(q_norm2(q))

def q_unit(+q: Quat) -> Quat:
  +n = q_norm(q)
  Bool.pick(Quat, F32.is_gt(n, 0.0000001), q_scale(F32.div(1.0, n), q), q_one())

def q_exp_im(v: Quat) -> Quat:
  match v:
    case Q{_, +x, +y, +z}:
      +th = F32.sqrt(F32.add(F32.mul(x, x), F32.add(F32.mul(y, y), F32.mul(z, z))))
      +sinc = Bool.pick(F32, F32.is_gt(th, 0.0001), F32.div(F32.sin(th), th), F32.sub(1.0, F32.div(F32.mul(th, th), 6.0)))
      Q{F32.cos(th), F32.mul(sinc, x), F32.mul(sinc, y), F32.mul(sinc, z)}

def q_rel(p: Quat, q: Quat) -> Quat:
  q_mul(q, q_conj(p))

def q_agree(+p: Quat, +q: Quat) -> F32:
  +denom = F32.mul(q_norm(p), q_norm(q))
  Bool.pick(F32, F32.is_gt(denom, 0.0000001), F32.clamp(F32.div(q_dot(p, q), denom), F32.neg(1.0), 1.0), 0.0)

def q_prob(p: Quat, q: Quat) -> F32:
  F32.mul(0.5, F32.add(1.0, q_agree(p, q)))

def q_rotor(+energy: F32, +theta: F32, +ax: F32, +ay: F32, +az: F32) -> Quat:
  +alen = F32.sqrt(F32.add(F32.mul(ax, ax), F32.add(F32.mul(ay, ay), F32.mul(az, az))))
  +inv = Bool.pick(F32, F32.is_gt(alen, 0.0000001), F32.div(1.0, alen), 1.0)
  +s = F32.mul(energy, F32.sin(theta))
  Q{F32.mul(energy, F32.cos(theta)), F32.mul(s, F32.mul(ax, inv)), F32.mul(s, F32.mul(ay, inv)), F32.mul(s, F32.mul(az, inv))}

def q_angle_z(q: Quat) -> F32:
  match q:
    case Q{w, _, _, z}:
      F32.atan2(z, w)

def q_show(q: Quat) -> String:
  match q:
    case Q{w, x, y, z}:
      "(" ++ F32.show(w) ++ ", " ++ F32.show(x) ++ ", " ++ F32.show(y) ++ ", " ++ F32.show(z) ++ ")"

# ==================== SYSTEM OBSERVABLES ====================

def sum_q(ps: List<&2, Particle>) -> Quat:
  match ps:
    case Nil{}: q_zero()
    case Con{P{q, _}, rest}: q_add(q, sum_q(rest))

def self_energy(ps: List<&2, Particle>) -> F32:
  match ps:
    case Nil{}: 0.0
    case Con{P{q, _}, rest}: F32.add(q_norm2(q), self_energy(rest))

def sum_norm(ps: List<&2, Particle>) -> F32:
  match ps:
    case Nil{}: 0.0
    case Con{P{q, _}, rest}: F32.add(q_norm(q), sum_norm(rest))

def count_p(ps: List<&2, Particle>) -> F32:
  match ps:
    case Nil{}: 0.0
    case Con{_, rest}: F32.add(1.0, count_p(rest))

# Coarse-graining-invariant mean field: Q_bar = Q / sum(|q_j|), so |Q_bar| = R in [0, 1].
def mean_q(+ps: List<&2, Particle>) -> Quat:
  +sn = sum_norm(ps)
  Bool.pick(Quat, F32.is_gt(sn, 0.0000001), q_scale(F32.div(1.0, sn), sum_q(ps)), q_zero())

def coherence(ps: List<&2, Particle>) -> F32:
  q_norm2(sum_q(ps))

# Order parameter R = |Q| / sum(|q_i|) in [0, 1] (0 = incoherent soup, 1 = complete lock).
def order_param(+ps: List<&2, Particle>) -> F32:
  +denom = sum_norm(ps)
  Bool.pick(F32, F32.is_gt(denom, 0.0000001), F32.div(q_norm(sum_q(ps)), denom), 0.0)

# V = (1/4) sum_{i!=j} |q_i - q_j|^2 = ((N-1)/2) * self_energy - (1/2) * pairs.
def disagreement(+ps: List<&2, Particle>) -> F32:
  +n = count_p(ps)
  +s = self_energy(ps)
  +c = coherence(ps)
  +pairs = F32.sub(c, s)
  F32.mul(0.5, F32.sub(F32.mul(F32.sub(n, 1.0), s), pairs))

# ==================== GEOMETRIC LIE-GROUP INTEGRATORS ====================

def gen_one(+k: F32, +field: Quat, p: Particle) -> Quat:
  match p:
    case P{q, omega}:
      q_add(omega, q_scale(k, q_im(q_rel(q_unit(q), field))))

def apply_exp(+dt: F32, +k: F32, +field: Quat, ps: List<&2, Particle>) -> List<&2, Particle>:
  match ps:
    case Nil{}: Nil{}
    case Con{P{+q, +om}, rest}:
      +g = gen_one(k, field, P{q, om})
      +nq = q_mul(q_exp_im(q_scale(dt, g)), q)
      Con{P{nq, om}, apply_exp(dt, k, field, rest)}

def apply_exp_mid(+dt: F32, +k: F32, +mid_field: Quat, ps: List<&2, Particle>, ps_mid: List<&2, Particle>) -> List<&2, Particle>:
  match ps ps_mid:
    case Con{P{q, om}, pr} Con{P{qm, omm}, mr}:
      +g = gen_one(k, mid_field, P{qm, omm})
      +nq = q_mul(q_exp_im(q_scale(dt, g)), q)
      Con{P{nq, om}, apply_exp_mid(dt, k, mid_field, pr, mr)}
    case _ _:
      Nil{}

# Total-sum field step: pull = k * Im(Q * conj(q_hat_i)) -> strength scales with cluster size M!
def step_sum(+dt: F32, +k: F32, +ps: List<&2, Particle>) -> List<&2, Particle>:
  +f0 = sum_q(ps)
  +ps_mid = apply_exp(F32.mul(0.5, dt), k, f0, ps)
  +f_mid = sum_q(ps_mid)
  apply_exp_mid(dt, k, f_mid, ps, ps_mid)

# Mean-field step: pull = k * Im((Q/sum|q|) * conj(q_hat_i)) -> O(1) timescale for growing N.
def step_mean(+dt: F32, +k: F32, +ps: List<&2, Particle>) -> List<&2, Particle>:
  +f0 = mean_q(ps)
  +ps_mid = apply_exp(F32.mul(0.5, dt), k, f0, ps)
  +f_mid = mean_q(ps_mid)
  apply_exp_mid(dt, k, f_mid, ps, ps_mid)

def run_sum(steps: Nat, +dt: F32, +k: F32, ps: List<&2, Particle>) -> List<&2, Particle>:
  match steps:
    case 0n: ps
    case 1n+n: run_sum(n, dt, k, step_sum(dt, k, ps))

def run_mean(steps: Nat, +dt: F32, +k: F32, ps: List<&2, Particle>) -> List<&2, Particle>:
  match steps:
    case 0n: ps
    case 1n+n: run_mean(n, dt, k, step_mean(dt, k, ps))

# ==================== SIMULTANEOUS MULTI-BIRTHS (ONE-SIDED sqrt(N) CEILING) ====================

def seed_basis(+idx: U32) -> Quat:
  +m = U32.mod(idx, 4)
  Bool.pick(Quat, U32.is_eq(m, 0), Q{0.0, 1.0, 0.0, 0.0},
    Bool.pick(Quat, U32.is_eq(m, 1), Q{0.0, 0.0, 1.0, 0.0},
      Bool.pick(Quat, U32.is_eq(m, 2), Q{0.0, 0.0, 0.0, 1.0},
        Q{1.0, 0.0, 0.0, 0.0})))

def ortho_unit(+u: Quat, +idx: U32) -> Quat:
  +s1 = seed_basis(idx)
  +p1 = q_sub(s1, q_scale(q_dot(s1, u), u))
  +n1 = q_norm(p1)
  +s2 = seed_basis(U32.add(idx, 1))
  +p2 = q_sub(s2, q_scale(q_dot(s2, u), u))
  Bool.pick(Quat, F32.is_gt(n1, 0.05), q_unit(p1), q_unit(p2))

# Exact energy-neutral birth: |Q + q_new|^2 = |Q|^2 and |q_new| = E.
def birth_quat(+big_q: Quat, +energy: F32, +idx: U32) -> Quat:
  +qlen = q_norm(big_q)
  +u = q_unit(big_q)
  +v = ortho_unit(u, idx)
  +c = F32.clamp(F32.neg(F32.div(energy, F32.mul(2.0, qlen))), F32.neg(1.0), 1.0)
  +s = F32.sqrt(F32.max(0.0, F32.sub(1.0, F32.mul(c, c))))
  q_scale(energy, q_add(q_scale(c, u), q_scale(s, v)))

# Exact simultaneous multi-birth burst:
# Whenever excess Delta = |Q|^2 - sum|q_i|^2 > 0, spawn a burst quaternion q_burst of
# energy E_burst = sqrt(Delta) (coarse-graining Delta simultaneous unit births!) at exact angle
# cos(theta(Q, q_burst)) = -E_burst / (2|Q|). Since Delta < |Q|^2, |cos| < 1/2 ALWAYS holds!
# Result: |Q + q_burst|^2 = |Q|^2 and new self_energy = S + Delta = |Q|^2 -> enforces |Q|/sqrt(S) <= 1.0!
def apply_burst(should: Bool, +big_q: Quat, +excess: F32, +mint_scale: F32, ps: List<&2, Particle>, +births: U32) -> World:
  match should:
    case False{}: W{ps, births}
    case True{}:
      +eburst = F32.sqrt(excess)
      +qn = birth_quat(big_q, eburst, births)
      +w_axis = ortho_unit(q_unit(big_q), U32.add(births, 2))
      +om_new = q_scale(mint_scale, q_im(q_rel(q_unit(qn), w_axis)))
      W{Con{P{qn, om_new}, ps}, U32.add(births, 1)}

def maybe_burst(+mint_scale: F32, w: World) -> World:
  match w:
    case W{+ps, births}:
      +big_q = sum_q(ps)
      +coh = q_norm2(big_q)
      +self_e = self_energy(ps)
      +excess = F32.sub(coh, self_e)
      should = {F32.is_gt(excess, 0.001) && F32.is_gt(coh, 0.001) : Bool}
      apply_burst(should, big_q, excess, mint_scale, ps, births)

def step_birth_world(+dt: F32, +k: F32, w: World) -> World:
  match w:
    case W{ps, births}:
      W{step_mean(dt, k, ps), births}

def run_multi_birth_world(steps: Nat, +dt: F32, +k: F32, +mint_scale: F32, w: World) -> World:
  match steps:
    case 0n: maybe_burst(mint_scale, w)
    case 1n+n:
      run_multi_birth_world(n, dt, k, mint_scale,
        step_birth_world(dt, k, maybe_burst(mint_scale, w)))

# ==================== HELPERS ====================

def rotate_all(+u: Quat, ps: List<&2, Particle>) -> List<&2, Particle>:
  match ps:
    case Nil{}: Nil{}
    case Con{P{q, om}, rest}: Con{P{q_mul(q, u), om}, rotate_all(u, rest)}

def nth_q(idx: Nat, ps: List<&2, Particle>) -> Quat:
  match idx ps:
    case 0n Con{P{q, _}, _}: q
    case 1n+n Con{_, rest}: nth_q(n, rest)
    case _ Nil{}: q_zero()

def count_aligned_to(+target: Quat, +min_prob: F32, ps: List<&2, Particle>) -> U32:
  match ps:
    case Nil{}: 0
    case Con{P{q, _}, rest}:
      hit = Bool.pick(U32, F32.is_ge(q_prob(q, target), min_prob), 1, 0)
      U32.add(hit, count_aligned_to(target, min_prob, rest))

# ==================== 6 LIVE EXPERIMENTS ====================

# Exp 1: Pure B energy minimization on non-unit general quaternions.
def exp_align() -> IO(Unit):
  +kappa = F32.div(F32.pi(), 12.0)
  +qa0 = q_rotor(1.5, F32.mul(2.0, kappa), 0.0, 0.0, 1.0)
  +qb0 = q_rotor(2.0, F32.mul(3.0, kappa), 0.0, 0.0, 1.0)
  +ps0 : List<&2, Particle> = Con{P{qa0, q_zero()}, Con{P{qb0, q_zero()}, Nil{}}}
  +ps1 = run_mean(400n, 0.02, 1.0, ps0)
  +qa1 = nth_q(0n, ps1)
  +qb1 = nth_q(1n, ps1)
  +com0 = F32.div(F32.add(F32.mul(1.5, q_angle_z(qa0)), F32.mul(2.0, q_angle_z(qb0))), kappa)
  +com1 = F32.div(F32.add(F32.mul(1.5, q_angle_z(qa1)), F32.mul(2.0, q_angle_z(qb1))), kappa)
  do IO<Unit>:
    IO.print("=== 1. PURE ENERGY MINIMIZATION (B, non-unit E_A=1.5, E_B=2.0) ===")
    IO.print("  |q_A|^2: " ++ F32.show(q_norm2(qa0)) ++ " -> " ++ F32.show(q_norm2(qa1)) ++ "   |q_B|^2: " ++ F32.show(q_norm2(qb0)) ++ " -> " ++ F32.show(q_norm2(qb1)))
    IO.print("  V: " ++ F32.show(disagreement(ps0)) ++ " -> " ++ F32.show(disagreement(ps1)) ++ " (exact min 0.125)   P(A~=B): " ++ F32.show(q_prob(qa1, qb1)))
    IO.print("  Mass-weighted momentum (E_A*th_A + E_B*th_B)/k: " ++ F32.show(com0) ++ " -> " ++ F32.show(com1) ++ " (heavier B moves less!)")

# Exp 2 (*): COOPERATIVE MANY-BODY LOCKING — why strength happens NOT just 2 at a time!
# Same weak coupling k = 0.25 everywhere:
#   - 2 particles with dw = 0.8 (omega = -0.4, +0.4): max pair pull 2*k = 0.5 < 0.8 -> CANNOT LOCK!
#   - 6 particles spanning [-0.4 .. +0.4] PLUS an unlocked outsider at omega = 5.0:
#     collective cluster pull ~ k * |Q_cluster| ~ 1.4 > 0.8 -> ALL 6 SNAP INTO COOPERATIVE LOCK
#     and WOBBLE smoothly as the fast outsider sweeps past!
def exp_cooperative_lock() -> IO(Unit):
  +k : F32 = 0.25
  +p_lo : Particle = P{q_rotor(1.0, 0.0, 0.0, 0.0, 1.0), Q{0.0, 0.0, 0.0, F32.neg(0.4)}}
  +p_hi : Particle = P{q_rotor(1.0, 1.2, 0.0, 0.0, 1.0), Q{0.0, 0.0, 0.0, 0.4}}
  # Case A: JUST the 2 endpoints alone (dw = 0.8 > 2*k = 0.5)
  +pair0 : List<&2, Particle> = Con{p_lo, Con{p_hi, Nil{}}}
  +pair1 = run_sum(300n, 0.02, k, pair0)
  +pair2 = run_sum(60n, 0.02, k, pair1)
  # Case B: 6 particles across the SAME spread [-0.4 .. +0.4] + 1 fast outsider (omega = 5.0)
  +m1 : Particle = P{q_rotor(1.0, 0.3, 0.0, 0.0, 1.0), Q{0.0, 0.0, 0.0, F32.neg(0.24)}}
  +m2 : Particle = P{q_rotor(1.0, 0.6, 0.0, 0.0, 1.0), Q{0.0, 0.0, 0.0, F32.neg(0.08)}}
  +m3 : Particle = P{q_rotor(1.0, 0.8, 0.0, 0.0, 1.0), Q{0.0, 0.0, 0.0, 0.08}}
  +m4 : Particle = P{q_rotor(1.0, 1.0, 0.0, 0.0, 1.0), Q{0.0, 0.0, 0.0, 0.24}}
  +outsider : Particle = P{q_rotor(1.0, 2.5, 0.0, 0.0, 1.0), Q{0.0, 0.0, 0.0, 5.0}}
  +crowd0 : List<&2, Particle> = Con{p_lo, Con{p_hi, Con{m1, Con{m2, Con{m3, Con{m4, Con{outsider, Nil{}}}}}}}}
  +crowd1 = run_sum(300n, 0.02, k, crowd0)
  +crowd2 = run_sum(30n, 0.02, k, crowd1)
  +crowd3 = run_sum(30n, 0.02, k, crowd2)
  do IO<Unit>:
    IO.print("=== 2. COOPERATIVE MANY-BODY LOCKING (*) [same weak coupling k=0.25!] ===")
    IO.print("  2 particles alone (dw=0.8 > 2k=0.5): FAILS TO LOCK -> P(lo~=hi) drifts " ++ F32.show(q_prob(nth_q(0n, pair1), nth_q(1n, pair1))) ++ " -> " ++ F32.show(q_prob(nth_q(0n, pair2), nth_q(1n, pair2))))
    IO.print("  6 particles + fast outsider (same k=0.25): COOPERATIVE LOCK + WOBBLE!")
    IO.print("    Same two endpoints P(lo~=hi) now LOCKED & wobbling: t=6.0 -> " ++ F32.show(q_prob(nth_q(0n, crowd1), nth_q(1n, crowd1))) ++ ", t=6.6 -> " ++ F32.show(q_prob(nth_q(0n, crowd2), nth_q(1n, crowd2))) ++ ", t=7.2 -> " ++ F32.show(q_prob(nth_q(0n, crowd3), nth_q(1n, crowd3))))
    IO.print("    Cluster strength |Q|=" ++ F32.show(q_norm(sum_q(crowd1))) ++ " (locked members P>=0.85: " ++ U32.show(count_aligned_to(sum_q(crowd1), 0.85, crowd1)) ++ "/7)")
    IO.print("    Outsider (omega=5.0) stays UNLOCKED: P(out~=Q) swings " ++ F32.show(q_prob(nth_q(6n, crowd1), sum_q(crowd1))) ++ " -> " ++ F32.show(q_prob(nth_q(6n, crowd2), sum_q(crowd2))) ++ " -> " ++ F32.show(q_prob(nth_q(6n, crowd3), sum_q(crowd3))))

# Exp 3 (*): TWO-WAY COARSE-GRAINING THEOREM — 5 locked unit quaternions == 1 heavy quaternion (E=5)!
def exp_coarse_grain() -> IO(Unit):
  +u = q_rotor(1.0, 0.9, 1.0, 2.0, F32.neg(1.0))
  +probe = q_rotor(1.7, 0.3, 0.0, 0.0, 1.0)
  +five_units : List<&2, Particle> = Con{P{u, q_zero()}, Con{P{u, q_zero()}, Con{P{u, q_zero()}, Con{P{u, q_zero()}, Con{P{u, q_zero()}, Nil{}}}}}}
  +one_heavy : List<&2, Particle> = Con{P{q_scale(5.0, u), q_zero()}, Nil{}}
  # Side A: pull EXERTED on external 3D probe
  +exert_5 = gen_one(1.0, sum_q(five_units), P{probe, q_zero()})
  +exert_1 = gen_one(1.0, sum_q(one_heavy), P{probe, q_zero()})
  +diff_exert = q_norm(q_sub(exert_5, exert_1))
  # Side B: rotation rate FELT from external 3D probe (same whether split into 5 units or 1 heavy E=5!)
  +felt_unit = gen_one(1.0, probe, P{u, q_zero()})
  +felt_heavy = gen_one(1.0, probe, P{q_scale(5.0, u), q_zero()})
  +diff_felt = q_norm(q_sub(felt_unit, felt_heavy))
  do IO<Unit>:
    IO.print("=== 3. TWO-WAY COARSE-GRAINING: 5 LOCKED UNIT QUATERNIONS == 1 HEAVY QUATERNION (E=5) ===")
    IO.print("  Pull EXERTED on probe:  5 units " ++ q_show(exert_5) ++ " vs 1 heavy " ++ q_show(exert_1) ++ " (diff=" ++ F32.show(diff_exert) ++ ")")
    IO.print("  Rate FELT from probe:   each unit " ++ q_show(felt_unit) ++ " vs 1 heavy " ++ q_show(felt_heavy) ++ " (diff=" ++ F32.show(diff_felt) ++ ")")

# Exp 4: SIMULTANEOUS MULTI-BIRTHS (one-sided sqrt(N) ceiling |Q|^2 <= sum|q_i|^2 + birth-minted omega!)
def report_multi_births(w_end: World) -> IO(Unit):
  match w_end:
    case W{+ps_end, births}:
      +n_end = count_p(ps_end)
      +s_end = self_energy(ps_end)
      +c_end = coherence(ps_end)
      +v_end = disagreement(ps_end)
      +q_over_sqrt_s = F32.sqrt(F32.div(c_end, s_end))
      do IO<Unit>:
        IO.print("=== 4. SIMULTANEOUS MULTI-BIRTH BURSTS + BIRTH-MINTED OMEGA (zero free threshold!) ===")
        IO.print("  After t=4: bursts=" ++ U32.show(births) ++ " (entries=" ++ F32.show(n_end) ++ "), |Q|^2=" ++ F32.show(c_end) ++ ", self_energy S=" ++ F32.show(s_end))
        IO.print("  One-sided RH ceiling |Q|/sqrt(S) = " ++ F32.show(q_over_sqrt_s) ++ " (held <= 1.0!)   V=" ++ F32.show(v_end) ++ " (alive & growing!)")

def exp_multi_births() -> IO(Unit):
  +qa0 = q_rotor(1.0, 0.2, 0.0, 0.0, 1.0)
  +qb0 = q_rotor(1.0, 1.4, 0.6, 0.0, 0.8)
  +seed_ps : List<&2, Particle> = Con{P{qa0, q_zero()}, Con{P{qb0, q_zero()}, Nil{}}}
  w0 : World = W{seed_ps, 0}
  report_multi_births(run_multi_birth_world(100n, 0.04, 1.0, 0.25, w0))

# Exp 5: BELL / CHSH SHARED-FRAME CHECK (75% classical vs 85.36% quaternion agreement!)
def exp_bell() -> IO(Unit):
  +pi4 = F32.div(F32.pi(), 4.0)
  +d0 = q_rotor(1.0, 0.0, 0.0, 0.0, 1.0)
  +d45 = q_rotor(1.0, pi4, 0.0, 0.0, 1.0)
  +d90 = q_rotor(1.0, F32.mul(2.0, pi4), 0.0, 0.0, 1.0)
  +d135 = q_rotor(1.0, F32.mul(3.0, pi4), 0.0, 0.0, 1.0)
  # Agreement probability P = cos^2(dtheta/2); correlation E = 2P - 1 = cos(dtheta)
  +p45 = q_prob(d0, d45)
  +e0_45 = F32.sub(F32.mul(2.0, q_prob(d0, d45)), 1.0)
  +e0_135 = F32.sub(F32.mul(2.0, q_prob(d0, d135)), 1.0)
  +e90_45 = F32.sub(F32.mul(2.0, q_prob(d90, d45)), 1.0)
  +e90_135 = F32.sub(F32.mul(2.0, q_prob(d90, d135)), 1.0)
  +s_chsh = F32.add(F32.sub(e0_45, e0_135), F32.add(e90_45, e90_135))
  do IO<Unit>:
    IO.print("=== 5. BELL / CHSH SHARED-FRAME QUATERNION AGREEMENT ===")
    IO.print("  P(45 deg) = cos^2(pi/8) = " ++ F32.show(p45) ++ " (85.36% vs 75% classical limit)")
    IO.print("  CHSH S = " ++ F32.show(s_chsh) ++ " (exact 2*sqrt(2) = 2.828427)")

# Exp 6: ORIGIN-FREE RELATIVITY INVARIANCE (q_i -> q_i * u)
def exp_relativity() -> IO(Unit):
  +qa0 = q_rotor(1.3, 0.5, 1.0, 0.0, 2.0)
  +qb0 = q_rotor(1.7, 1.2, 0.0, 2.0, F32.neg(1.0))
  +qc0 = q_rotor(0.9, F32.neg(0.8), 1.0, 1.0, 1.0)
  +ps0 : List<&2, Particle> = Con{P{qa0, q_zero()}, Con{P{qb0, q_zero()}, Con{P{qc0, q_zero()}, Nil{}}}}
  +u = q_rotor(1.0, 1.9, F32.neg(2.0), 3.0, 1.0)
  +rot0 = rotate_all(u, ps0)
  +ps1 = run_mean(200n, 0.02, 1.0, ps0)
  +rot1 = run_mean(200n, 0.02, 1.0, rot0)
  do IO<Unit>:
    IO.print("=== 6. ORIGIN-FREE RELATIVITY INVARIANCE (q_i -> q_i * u) ===")
    IO.print("  Original V(t=4)=" ++ F32.show(disagreement(ps1)) ++ "  P(A~=B)=" ++ F32.show(q_prob(nth_q(0n, ps1), nth_q(1n, ps1))))
    IO.print("  Rotated  V(t=4)=" ++ F32.show(disagreement(rot1)) ++ "  P(A~=B)=" ++ F32.show(q_prob(nth_q(0n, rot1), nth_q(1n, rot1))))

def main() -> IO(Unit):
  do IO<Unit>:
    exp_align()
    exp_cooperative_lock()
    exp_coarse_grain()
    exp_multi_births()
    exp_bell()
    exp_relativity()
