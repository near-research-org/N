# N: Birth-Imprinted Reaction Algebra, Many-Body Locking, Logic Gates & RH Ceiling in Bend 2.
#
# Standalone machine-checked & executable verification companion to QuatTheory.bend.
# Zero external omega_i, zero 1/r^2, zero separate (x,y,z) spatial coordinates.
#
# Purely relational reaction particle:
#   RParticle{q: Quat, r: Quat}
# Dynamics (integrated via exact Lie-group midpoint quaternion exponential):
#   dq_i/dt = k * Im(r_i * Q_field * conj(q_hat_i)) * q_i
# where Q_field is either:
#   - Q_{-i} = Q - q_i  (no self-pull: 1 lone particle has dq/dt == 0 identically!)
#   - Q = sum_j q_j     (with self-pull: exact 1-particle coarse-graining for any species r)
# Exact energy-neutral birth with imprinted reaction:
#   cos(theta(Q, q_new)) = -E_new / (2|Q|),   r_birth = q_hat_new * conj(Q_hat).

import Base

type Quat is Data:
  Q{w: F32, x: F32, y: F32, z: F32}

# Purely relational reaction particle: ZERO external omega_i!
type RParticle is Data:
  RParticle{q: Quat, r: Quat}

type RWorld is Data:
  RWorld{ps: List<&2, RParticle>, births: U32}

type RTrackWorld is Data:
  RTrackWorld{ps: List<&2, RParticle>, births: U32, max_ratio: F32}

type MobiusState is Data:
  MobiusState{q_sum: Quat, s_sum: F32, max_ratio: F32}

type MobFactor is Data:
  MobFactor{n: F32, sign: F32}

type XorNet is Data:
  XorNet{q0: Quat, q1: Quat, q2: Quat, q3: Quat, q4: Quat, q5: Quat, q6: Quat, q7: Quat, q8: Quat, q9: Quat, q10: Quat}

type Chain3 is Data:
  Chain3{q0: Quat, q1: Quat, q2: Quat}

# 4x4 correlation tensor M = sum_j q_j * q_hat_j^T stored as 4 row Quats (exact O(N) E_sqrt law!):
type Mat4 is Data:
  Mat4{r0: Quat, r1: Quat, r2: Quat, r3: Quat}

type AtomTrack is Data:
  AtomTrack{ps: List<&2, RParticle>, pmin: F32, pmax: F32}

# Second-order inertial spinor pair for Winner B (P2_LTV_sqrt: dq/dt = Omega*q, dOmega/dt = tau - gamma*Omega):
type InertialPair is Data:
  InertialPair{q1: Quat, om1: Quat, r1: Quat, q2: Quat, om2: Quat, r2: Quat}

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

def q_re(q: Quat) -> F32:
  match q:
    case Q{w, _, _, _}: w

def q_im(q: Quat) -> Quat:
  match q:
    case Q{_, x, y, z}:
      Q{0.0, x, y, z}

def q_z(q: Quat) -> F32:
  match q:
    case Q{_, _, _, z}: z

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

def q_dist(a: Quat, b: Quat) -> F32:
  q_norm(q_sub(a, b))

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

def q_angle_deg(p: Quat, q: Quat) -> F32:
  F32.mul(F32.acos(q_agree(p, q)), F32.div(180.0, F32.pi()))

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

def wrap_pi(+d: F32) -> F32:
  +twopi = F32.mul(2.0, F32.pi())
  +d1 = Bool.pick(F32, F32.is_gt(d, F32.pi()), F32.sub(d, twopi), d)
  Bool.pick(F32, F32.is_lt(d1, F32.neg(F32.pi())), F32.add(d1, twopi), d1)

def is_finite(+x: F32) -> Bool:
  {F32.is_eq(x, x) && F32.is_lt(F32.abs(x), 1000000000.0) : Bool}

def q_is_finite(q: Quat) -> Bool:
  match q:
    case Q{w, x, y, z}:
      {is_finite(w) && is_finite(x) && is_finite(y) && is_finite(z) : Bool}

def pass_str(ok: Bool) -> String:
  Bool.pick(String, ok, "PASS", "FAIL")

# ==================== RELATIONAL SYSTEM OBSERVABLES ====================

def rp_q(p: RParticle) -> Quat:
  match p:
    case RParticle{q, _}: q

def rp_r(p: RParticle) -> Quat:
  match p:
    case RParticle{_, r}: r

def r_sum_q(ps: List<&2, RParticle>) -> Quat:
  match ps:
    case Nil{}: q_zero()
    case Con{RParticle{q, _}, rest}: q_add(q, r_sum_q(rest))

def r_self_energy(ps: List<&2, RParticle>) -> F32:
  match ps:
    case Nil{}: 0.0
    case Con{RParticle{q, _}, rest}: F32.add(q_norm2(q), r_self_energy(rest))

def r_sum_norm(ps: List<&2, RParticle>) -> F32:
  match ps:
    case Nil{}: 0.0
    case Con{RParticle{q, _}, rest}: F32.add(q_norm(q), r_sum_norm(rest))

def r_count(ps: List<&2, RParticle>) -> F32:
  match ps:
    case Nil{}: 0.0
    case Con{_, rest}: F32.add(1.0, r_count(rest))

def r_coherence(ps: List<&2, RParticle>) -> F32:
  q_norm2(r_sum_q(ps))

def r_order_param(+ps: List<&2, RParticle>) -> F32:
  +denom = r_sum_norm(ps)
  Bool.pick(F32, F32.is_gt(denom, 0.0000001), F32.div(q_norm(r_sum_q(ps)), denom), 0.0)

def r_disagreement(+ps: List<&2, RParticle>) -> F32:
  +n = r_count(ps)
  +s = r_self_energy(ps)
  +c = r_coherence(ps)
  +pairs = F32.sub(c, s)
  F32.mul(0.5, F32.sub(F32.mul(F32.sub(n, 1.0), s), pairs))

def r_excess(+ps: List<&2, RParticle>) -> F32:
  F32.sub(r_coherence(ps), r_self_energy(ps))

def r_rh_ratio(+ps: List<&2, RParticle>) -> F32:
  +s = r_self_energy(ps)
  Bool.pick(F32, F32.is_gt(s, 0.0000001), F32.sqrt(F32.div(r_coherence(ps), s)), 0.0)

def r_nth(idx: Nat, ps: List<&2, RParticle>) -> RParticle:
  match idx ps:
    case 0n Con{p, _}: p
    case 1n+n Con{_, rest}: r_nth(n, rest)
    case _ Nil{}: RParticle{q_zero(), q_one()}

def r_nth_q(idx: Nat, ps: List<&2, RParticle>) -> Quat:
  rp_q(r_nth(idx, ps))

def r_rotate_all(+u: Quat, ps: List<&2, RParticle>) -> List<&2, RParticle>:
  match ps:
    case Nil{}: Nil{}
    case Con{RParticle{q, r}, rest}: Con{RParticle{q_mul(q, u), r}, r_rotate_all(u, rest)}

# ==================== PURELY RELATIONAL INTEGRATORS (ZERO omega_i) ====================

# Purely relational generator: Omega_i = k * Im(r_i * Q_field * conj(q_hat_i)).
def r_gen(+k: F32, +field: Quat, p: RParticle) -> Quat:
  match p:
    case RParticle{q, r}:
      q_scale(k, q_im(q_mul(q_mul(r, field), q_conj(q_unit(q)))))

# --- Integrator A: Q_{-i} = Q - q_i (NO self-pull: 1 lone particle sits strictly still!) ---

def r_apply_excl(+dt: F32, +k: F32, +total_q: Quat, ps: List<&2, RParticle>) -> List<&2, RParticle>:
  match ps:
    case Nil{}: Nil{}
    case Con{RParticle{+q, +r}, rest}:
      +field = q_sub(total_q, q)
      +g = r_gen(k, field, RParticle{q, r})
      +nq = q_mul(q_exp_im(q_scale(dt, g)), q)
      Con{RParticle{nq, r}, r_apply_excl(dt, k, total_q, rest)}

def r_apply_excl_mid(+dt: F32, +k: F32, +mid_total: Quat, ps: List<&2, RParticle>, ps_mid: List<&2, RParticle>) -> List<&2, RParticle>:
  match ps ps_mid:
    case Con{RParticle{q, r}, pr} Con{RParticle{+qm, rm}, mr}:
      +field = q_sub(mid_total, qm)
      +g = r_gen(k, field, RParticle{qm, rm})
      +nq = q_mul(q_exp_im(q_scale(dt, g)), q)
      Con{RParticle{nq, r}, r_apply_excl_mid(dt, k, mid_total, pr, mr)}
    case _ _:
      Nil{}

def r_step_excl(+dt: F32, +k: F32, +ps: List<&2, RParticle>) -> List<&2, RParticle>:
  +t0 = r_sum_q(ps)
  +ps_mid = r_apply_excl(F32.mul(0.5, dt), k, t0, ps)
  +t_mid = r_sum_q(ps_mid)
  r_apply_excl_mid(dt, k, t_mid, ps, ps_mid)

def r_run_excl(steps: Nat, +dt: F32, +k: F32, ps: List<&2, RParticle>) -> List<&2, RParticle>:
  match steps:
    case 0n: ps
    case 1n+n: r_run_excl(n, dt, k, r_step_excl(dt, k, ps))

# --- Integrator B: Q = sum_j q_j (WITH self-pull: exact 1-particle coarse-graining!) ---

def r_apply_full(+dt: F32, +k: F32, +total_q: Quat, ps: List<&2, RParticle>) -> List<&2, RParticle>:
  match ps:
    case Nil{}: Nil{}
    case Con{RParticle{+q, +r}, rest}:
      +g = r_gen(k, total_q, RParticle{q, r})
      +nq = q_mul(q_exp_im(q_scale(dt, g)), q)
      Con{RParticle{nq, r}, r_apply_full(dt, k, total_q, rest)}

def r_apply_full_mid(+dt: F32, +k: F32, +mid_total: Quat, ps: List<&2, RParticle>, ps_mid: List<&2, RParticle>) -> List<&2, RParticle>:
  match ps ps_mid:
    case Con{RParticle{q, r}, pr} Con{RParticle{qm, rm}, mr}:
      +g = r_gen(k, mid_total, RParticle{qm, rm})
      +nq = q_mul(q_exp_im(q_scale(dt, g)), q)
      Con{RParticle{nq, r}, r_apply_full_mid(dt, k, mid_total, pr, mr)}
    case _ _:
      Nil{}

def r_step_full(+dt: F32, +k: F32, +ps: List<&2, RParticle>) -> List<&2, RParticle>:
  +t0 = r_sum_q(ps)
  +ps_mid = r_apply_full(F32.mul(0.5, dt), k, t0, ps)
  +t_mid = r_sum_q(ps_mid)
  r_apply_full_mid(dt, k, t_mid, ps, ps_mid)

def r_run_full(steps: Nat, +dt: F32, +k: F32, ps: List<&2, RParticle>) -> List<&2, RParticle>:
  match steps:
    case 0n: ps
    case 1n+n: r_run_full(n, dt, k, r_step_full(dt, k, ps))

# --- Integrator C: Mean-field Q_bar = Q / sum(|q_j|) (unique exponential birth law!) ---

def r_mean_q(+ps: List<&2, RParticle>) -> Quat:
  +sn = r_sum_norm(ps)
  Bool.pick(Quat, F32.is_gt(sn, 0.0000001), q_scale(F32.div(1.0, sn), r_sum_q(ps)), q_zero())

def r_step_mean(+dt: F32, +k: F32, +ps: List<&2, RParticle>) -> List<&2, RParticle>:
  +f0 = r_mean_q(ps)
  +ps_mid = r_apply_full(F32.mul(0.5, dt), k, f0, ps)
  +f_mid = r_mean_q(ps_mid)
  r_apply_full_mid(dt, k, f_mid, ps, ps_mid)

def r_dq_sum(+k: F32, +field: Quat, ps: List<&2, RParticle>) -> Quat:
  match ps:
    case Nil{}: q_zero()
    case Con{RParticle{+q, r}, rest}:
      +en = q_norm(q)
      +qh = q_unit(q)
      +rf = q_mul(r, field)
      +dq = q_scale(F32.mul(k, en), q_sub(rf, q_scale(q_dot(rf, qh), qh)))
      q_add(dq, r_dq_sum(k, field, rest))

def r_alpha_inst_mean(+k: F32, +ps: List<&2, RParticle>) -> F32:
  +big_q = r_sum_q(ps)
  +q2 = q_norm2(big_q)
  +dq = r_dq_sum(k, r_mean_q(ps), ps)
  Bool.pick(F32, F32.is_gt(q2, 0.0000001), F32.div(F32.mul(2.0, q_dot(big_q, dq)), q2), 0.0)

# ==================== ENERGY-NEUTRAL BIRTH & REACTION IMPRINTING ====================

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

def ortho_from_seed(+u: Quat, +seed: Quat) -> Quat:
  +p = q_sub(seed, q_scale(q_dot(seed, u), u))
  Bool.pick(Quat, F32.is_gt(q_norm(p), 0.05), q_unit(p), ortho_unit(u, 0))

# Exact energy-neutral birth: |Q + q_new|^2 = |Q|^2 and |q_new| = energy.
def birth_quat_dir(+big_q: Quat, +energy: F32, +v_ortho: Quat) -> Quat:
  +qlen = q_norm(big_q)
  +u = q_unit(big_q)
  +c = F32.clamp(F32.neg(F32.div(energy, F32.mul(2.0, qlen))), F32.neg(1.0), 1.0)
  +s = F32.sqrt(F32.max(0.0, F32.sub(1.0, F32.mul(c, c))))
  q_scale(energy, q_add(q_scale(c, u), q_scale(s, v_ortho)))

def birth_quat(+big_q: Quat, +energy: F32, +idx: U32) -> Quat:
  birth_quat_dir(big_q, energy, ortho_unit(q_unit(big_q), idx))

def birth_quat_axis(+big_q: Quat, +energy: F32, +axis_seed: Quat) -> Quat:
  birth_quat_dir(big_q, energy, ortho_from_seed(q_unit(big_q), axis_seed))

# Exact birth-imprinted reaction: r_birth = q_hat_new * conj(Q_hat).
def imprint_reaction(+q_new: Quat, +big_q: Quat) -> Quat:
  q_mul(q_unit(q_new), q_conj(q_unit(big_q)))

# Half-angle SU(2) spinor square root of a unit reaction quaternion: sqrt(r) = unit(1 + r).
def q_sqrt_unit(+r: Quat) -> Quat:
  q_unit(q_add(q_one(), q_unit(r)))

def spawn_birth_axis(+big_q: Quat, +energy: F32, +axis_seed: Quat) -> RParticle:
  +qn = birth_quat_axis(big_q, energy, axis_seed)
  RParticle{qn, imprint_reaction(qn, big_q)}

# ==================== STRICT UNIT-BIRTH CEILING & MOBIUS QUATERNION WALK ====================

def apply_one_unit_birth(should: Bool, +rmode: U32, +big_q: Quat, ps: List<&2, RParticle>, +births: U32, mr: F32) -> RTrackWorld:
  match should:
    case False{}: RTrackWorld{ps, births, mr}
    case True{}:
      +qn = birth_quat(big_q, 1.0, births)
      +rb = imprint_reaction(qn, big_q)
      +rn = Bool.pick(Quat, U32.is_eq(rmode, 0), q_one(),
        Bool.pick(Quat, U32.is_eq(rmode, 1), q_sqrt_unit(rb), rb))
      RTrackWorld{Con{RParticle{qn, rn}, ps}, U32.add(births, 1), mr}

def maybe_one_unit_birth(+rmode: U32, w: RTrackWorld) -> RTrackWorld:
  match w:
    case RTrackWorld{+ps, births, mr}:
      +big_q = r_sum_q(ps)
      +coh = q_norm2(big_q)
      +se = r_self_energy(ps)
      +should = F32.is_gt(F32.sub(coh, se), 0.0001)
      apply_one_unit_birth(should, rmode, big_q, ps, births, mr)

def drain_unit_births(fuel: Nat, +rmode: U32, w: RTrackWorld) -> RTrackWorld:
  match fuel:
    case 0n: w
    case 1n+f: drain_unit_births(f, rmode, maybe_one_unit_birth(rmode, w))

def track_ratio(w: RTrackWorld) -> RTrackWorld:
  match w:
    case RTrackWorld{+ps, births, mr}:
      +rat = r_rh_ratio(ps)
      RTrackWorld{ps, births, F32.max(mr, rat)}

def step_unit_birth_world(+dt: F32, +k: F32, w: RTrackWorld) -> RTrackWorld:
  match w:
    case RTrackWorld{ps, births, mr}:
      RTrackWorld{r_step_mean(dt, k, ps), births, mr}

def run_unit_birth_world(steps: Nat, +dt: F32, +k: F32, +rmode: U32, w: RTrackWorld) -> RTrackWorld:
  match steps:
    case 0n: track_ratio(drain_unit_births(6n, rmode, w))
    case 1n+n:
      run_unit_birth_world(n, dt, k, rmode,
        step_unit_birth_world(dt, k, track_ratio(drain_unit_births(6n, rmode, w))))

def mobius_prime(+p: F32, st: MobFactor) -> MobFactor:
  match st:
    case MobFactor{+n, +sign}:
      +divides = F32.is_eq(F32.mod(n, p), 0.0)
      +m = F32.floor(F32.div(n, p))
      +sq = F32.is_eq(F32.mod(m, p), 0.0)
      +next_n = Bool.pick(F32, divides, m, n)
      +next_sign = Bool.pick(F32, divides, Bool.pick(F32, sq, 0.0, F32.neg(sign)), sign)
      MobFactor{next_n, next_sign}

def mobius_finish(st: MobFactor) -> F32:
  match st:
    case MobFactor{n, +sign}:
      Bool.pick(F32, F32.is_eq(sign, 0.0), 0.0, Bool.pick(F32, F32.is_gt(n, 1.0), F32.neg(sign), sign))

# Exact Mobius mu(n) for all 1 <= n <= 120 (only primes 2, 3, 5, 7 <= sqrt(120)):
def mobius_100(n: F32) -> F32:
  mobius_finish(mobius_prime(7.0, mobius_prime(5.0, mobius_prime(3.0, mobius_prime(2.0, MobFactor{n, 1.0})))))

def mobius_accum(+mu: F32, st: MobiusState) -> MobiusState:
  match st:
    case MobiusState{q_sum, s_sum, mr}:
      +nq = q_add(q_sum, Q{mu, 0.0, 0.0, 0.0})
      +ns = F32.add(s_sum, F32.mul(mu, mu))
      +rat = Bool.pick(F32, F32.is_gt(ns, 0.0000001), F32.div(q_norm(nq), F32.sqrt(ns)), 0.0)
      MobiusState{nq, ns, F32.max(mr, rat)}

def mobius_walk(rem: Nat, +cur: F32, st: MobiusState) -> MobiusState:
  match rem:
    case 0n: st
    case 1n+r: mobius_walk(r, F32.add(cur, 1.0), mobius_accum(mobius_100(cur), st))

# ==================== COMPUTATION CIRCUITS (4-NAND XOR vs B1 NO-GO & CASCADED ARITHMETIC) ====================

def q_neg(q: Quat) -> Quat:
  match q:
    case Q{w, x, y, z}:
      Q{F32.neg(w), F32.neg(x), F32.neg(y), F32.neg(z)}

def q_add3(a: Quat, b: Quat, c: Quat) -> Quat:
  q_add(q_add(a, b), c)

# Advance a single unit node with scalar reaction r_sign in {+1, -1} using midpoint state (qm, field_m):
def advance_signed(+dt: F32, +k: F32, +r_sign: F32, q: Quat, qm: Quat, fm: Quat) -> Quat:
  +g = q_scale(F32.mul(k, r_sign), q_im(q_mul(fm, q_conj(q_unit(qm)))))
  q_mul(q_exp_im(q_scale(dt, g)), q)

# Advance a single node with general quaternion reaction r using midpoint state (qm, field_m):
def advance_quat(+dt: F32, +k: F32, r: Quat, q: Quat, qm: Quat, fm: Quat) -> Quat:
  +g = q_scale(k, q_im(q_mul(q_mul(r, fm), q_conj(q_unit(qm)))))
  q_mul(q_exp_im(q_scale(dt, g)), q)

# 11-node unit-mass directed 4-NAND = XOR network (ZERO pinning: inputs 0,1,2 have in-degree 0!).
# Variant A_excl (b1_mode = False) vs Variant B1_gauge (b1_mode = True, where qt_j = conj(r_j)*q_j flips r=-1 sources).
def xor_apply_mid(+dt: F32, +k: F32, +b1_mode: Bool, st: XorNet, mid: XorNet) -> XorNet:
  match st mid:
    case XorNet{a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10} XorNet{+m0, +m1, +m2, +m3, +m4, +m5, +m6, +m7, +m8, +m9, +m10}:
      +p : F32 = 1.0
      +m = F32.neg(1.0)
      +s5 = Bool.pick(Quat, b1_mode, q_neg(m5), m5)
      +s7 = Bool.pick(Quat, b1_mode, q_neg(m7), m7)
      +s8 = Bool.pick(Quat, b1_mode, q_neg(m8), m8)
      n3 = advance_signed(dt, k, p, a3, m3, m0)
      n4 = advance_signed(dt, k, p, a4, m4, m1)
      n5 = advance_signed(dt, k, m, a5, m5, q_add3(m0, m1, m2))
      n6 = advance_signed(dt, k, p, a6, m6, m2)
      n7 = advance_signed(dt, k, m, a7, m7, q_add3(m3, s5, m6))
      n8 = advance_signed(dt, k, m, a8, m8, q_add3(m4, s5, m6))
      n9 = advance_signed(dt, k, p, a9, m9, m6)
      n10 = advance_signed(dt, k, m, a10, m10, q_add3(s7, s8, m9))
      XorNet{a0, a1, a2, n3, n4, n5, n6, n7, n8, n9, n10}

def xor_step(+dt: F32, +k: F32, +b1_mode: Bool, +st: XorNet) -> XorNet:
  +mid = xor_apply_mid(F32.mul(0.5, dt), k, b1_mode, st, st)
  xor_apply_mid(dt, k, b1_mode, st, mid)

def xor_run(steps: Nat, +dt: F32, +k: F32, +b1_mode: Bool, st: XorNet) -> XorNet:
  match steps:
    case 0n: st
    case 1n+n: xor_run(n, dt, k, b1_mode, xor_step(dt, k, b1_mode, st))

def xor_out_q(st: XorNet) -> Quat:
  match st:
    case XorNet{_, _, _, _, _, _, _, _, _, _, q10}: q10

def xor_init(a_bit: Bool, b_bit: Bool) -> XorNet:
  +u : Quat = q_one()
  +nu : Quat = q_neg(u)
  +qi : Quat = Q{0.0, 0.6, 0.0, 0.8}
  qa = Bool.pick(Quat, a_bit, u, nu)
  qb = Bool.pick(Quat, b_bit, u, nu)
  XorNet{qa, qb, nu, qi, qi, qi, qi, qi, qi, qi, qi}

# 3-node directed dynamical reaction chain (0 -> 1 -> 2) for genuine cascaded arithmetic:
def chain3_apply_mid(+dt: F32, +k: F32, +r1: Quat, +r2: Quat, st: Chain3, mid: Chain3) -> Chain3:
  match st mid:
    case Chain3{a0, a1, a2} Chain3{+m0, +m1, m2}:
      n1 = advance_quat(dt, k, r1, a1, m1, m0)
      n2 = advance_quat(dt, k, r2, a2, m2, m1)
      Chain3{a0, n1, n2}

def chain3_step(+dt: F32, +k: F32, +r1: Quat, +r2: Quat, +st: Chain3) -> Chain3:
  +mid = chain3_apply_mid(F32.mul(0.5, dt), k, r1, r2, st, st)
  chain3_apply_mid(dt, k, r1, r2, st, mid)

def chain3_run(steps: Nat, +dt: F32, +k: F32, +r1: Quat, +r2: Quat, st: Chain3) -> Chain3:
  match steps:
    case 0n: st
    case 1n+n: chain3_run(n, dt, k, r1, r2, chain3_step(dt, k, r1, r2, st))

def chain3_out(st: Chain3) -> Quat:
  match st:
    case Chain3{_, _, q2}: q2

# ==================== PHASE 2C: EXACT O(N) CORRELATION-TENSOR SPINOR LAW (E_sqrt) & P2_LTV_sqrt ====================

def mat4_zero() -> Mat4:
  Mat4{q_zero(), q_zero(), q_zero(), q_zero()}

def mat4_add(a: Mat4, b: Mat4) -> Mat4:
  match a b:
    case Mat4{a0, a1, a2, a3} Mat4{b0, b1, b2, b3}:
      Mat4{q_add(a0, b0), q_add(a1, b1), q_add(a2, b2), q_add(a3, b3)}

def mat4_outer(q: Quat, +qh: Quat) -> Mat4:
  match q:
    case Q{w, x, y, z}:
      Mat4{q_scale(w, qh), q_scale(x, qh), q_scale(y, qh), q_scale(z, qh)}

def mat4_sum_q(ps: List<&2, RParticle>) -> Mat4:
  match ps:
    case Nil{}: mat4_zero()
    case Con{RParticle{+q, _}, rest}:
      mat4_add(mat4_outer(q, q_unit(q)), mat4_sum_q(rest))

def mat4_mul_q(m: Mat4, +v: Quat) -> Quat:
  match m:
    case Mat4{r0, r1, r2, r3}:
      Q{q_dot(r0, v), q_dot(r1, v), q_dot(r2, v), q_dot(r3, v)}

# Exact O(N) correlation-tensor generator: Q_i^(E) = M * q_hat_i - q_i = sum_{j!=i} (2*P_ij - 1) * q_j.
def e_gen(+k: F32, +m: Mat4, p: RParticle) -> Quat:
  match p:
    case RParticle{+q, r}:
      +qh = q_unit(q)
      +field = q_sub(mat4_mul_q(m, qh), q)
      q_scale(k, q_im(q_mul(q_mul(r, field), q_conj(qh))))

def e_apply(+dt: F32, +k: F32, +m: Mat4, ps: List<&2, RParticle>) -> List<&2, RParticle>:
  match ps:
    case Nil{}: Nil{}
    case Con{RParticle{+q, +r}, rest}:
      +g = e_gen(k, m, RParticle{q, r})
      +nq = q_mul(q_exp_im(q_scale(dt, g)), q)
      Con{RParticle{nq, r}, e_apply(dt, k, m, rest)}

def e_apply_mid(+dt: F32, +k: F32, +m_mid: Mat4, ps: List<&2, RParticle>, ps_mid: List<&2, RParticle>) -> List<&2, RParticle>:
  match ps ps_mid:
    case Con{RParticle{q, r}, pr} Con{RParticle{qm, rm}, mr}:
      +g = e_gen(k, m_mid, RParticle{qm, rm})
      +nq = q_mul(q_exp_im(q_scale(dt, g)), q)
      Con{RParticle{nq, r}, e_apply_mid(dt, k, m_mid, pr, mr)}
    case _ _:
      Nil{}

def e_step(+dt: F32, +k: F32, +ps: List<&2, RParticle>) -> List<&2, RParticle>:
  +m0 = mat4_sum_q(ps)
  +ps_mid = e_apply(F32.mul(0.5, dt), k, m0, ps)
  +m_mid = mat4_sum_q(ps_mid)
  e_apply_mid(dt, k, m_mid, ps, ps_mid)

def e_run(steps: Nat, +dt: F32, +k: F32, ps: List<&2, RParticle>) -> List<&2, RParticle>:
  match steps:
    case 0n: ps
    case 1n+n: e_run(n, dt, k, e_step(dt, k, ps))

# Helpers to track inter-atom agreement P(centroid_A ~= centroid_B) for 6-particle 2-atom contrast:
def atom_inter_p(+ps: List<&2, RParticle>) -> F32:
  +ca = q_add3(r_nth_q(0n, ps), r_nth_q(1n, ps), r_nth_q(2n, ps))
  +cb = q_add3(r_nth_q(3n, ps), r_nth_q(4n, ps), r_nth_q(5n, ps))
  q_prob(ca, cb)

def track_lin_step(+dt: F32, +k: F32, tr: AtomTrack) -> AtomTrack:
  match tr:
    case AtomTrack{ps, pmin, pmax}:
      +nps = r_step_excl(dt, k, ps)
      +pab = atom_inter_p(nps)
      AtomTrack{nps, F32.min(pmin, pab), F32.max(pmax, pab)}

def track_lin_run(steps: Nat, +dt: F32, +k: F32, tr: AtomTrack) -> AtomTrack:
  match steps:
    case 0n: tr
    case 1n+n: track_lin_run(n, dt, k, track_lin_step(dt, k, tr))

def track_e_step(+dt: F32, +k: F32, tr: AtomTrack) -> AtomTrack:
  match tr:
    case AtomTrack{ps, pmin, pmax}:
      +nps = e_step(dt, k, ps)
      +pab = atom_inter_p(nps)
      AtomTrack{nps, F32.min(pmin, pab), F32.max(pmax, pab)}

def track_e_run(steps: Nat, +dt: F32, +k: F32, tr: AtomTrack) -> AtomTrack:
  match steps:
    case 0n: tr
    case 1n+n: track_e_run(n, dt, k, track_e_step(dt, k, tr))

# Winner B (P2_sqrt & P2_LTV_sqrt) 2-body exact glider integrators:
def p2_torque(+k: F32, +q_self: Quat, r_self: Quat, +q_other: Quat) -> Quat:
  +pij = q_prob(q_self, q_other)
  +w = F32.mul(pij, pij)
  +field = q_scale(w, q_other)
  q_scale(k, q_im(q_mul(q_mul(r_self, field), q_conj(q_unit(q_self)))))

def p2_pair_step_1st(+dt: F32, +k: F32, st: InertialPair) -> InertialPair:
  match st:
    case InertialPair{+q1, _, +r1, +q2, _, +r2}:
      +g1_0 = p2_torque(k, q1, r1, q2)
      +g2_0 = p2_torque(k, q2, r2, q1)
      +q1_m = q_mul(q_exp_im(q_scale(F32.mul(0.5, dt), g1_0)), q1)
      +q2_m = q_mul(q_exp_im(q_scale(F32.mul(0.5, dt), g2_0)), q2)
      +g1_m = p2_torque(k, q1_m, r1, q2_m)
      +g2_m = p2_torque(k, q2_m, r2, q1_m)
      +nq1 = q_mul(q_exp_im(q_scale(dt, g1_m)), q1)
      +nq2 = q_mul(q_exp_im(q_scale(dt, g2_m)), q2)
      InertialPair{nq1, g1_m, r1, nq2, g2_m, r2}

def p2_pair_run_1st(steps: Nat, +dt: F32, +k: F32, st: InertialPair) -> InertialPair:
  match steps:
    case 0n: st
    case 1n+n: p2_pair_run_1st(n, dt, k, p2_pair_step_1st(dt, k, st))

def p2_pair_step_2nd(+dt: F32, +k: F32, +gamma: F32, st: InertialPair) -> InertialPair:
  match st:
    case InertialPair{+q1, +om1, +r1, +q2, +om2, +r2}:
      +half = F32.mul(0.5, dt)
      +tau1_0 = p2_torque(k, q1, r1, q2)
      +tau2_0 = p2_torque(k, q2, r2, q1)
      +dom1_0 = q_sub(tau1_0, q_scale(gamma, om1))
      +dom2_0 = q_sub(tau2_0, q_scale(gamma, om2))
      +q1_m = q_mul(q_exp_im(q_scale(half, om1)), q1)
      +q2_m = q_mul(q_exp_im(q_scale(half, om2)), q2)
      +om1_m = q_add(om1, q_scale(half, dom1_0))
      +om2_m = q_add(om2, q_scale(half, dom2_0))
      +tau1_m = p2_torque(k, q1_m, r1, q2_m)
      +tau2_m = p2_torque(k, q2_m, r2, q1_m)
      +dom1_m = q_sub(tau1_m, q_scale(gamma, om1_m))
      +dom2_m = q_sub(tau2_m, q_scale(gamma, om2_m))
      +nq1 = q_mul(q_exp_im(q_scale(dt, om1_m)), q1)
      +nq2 = q_mul(q_exp_im(q_scale(dt, om2_m)), q2)
      +nom1 = q_add(om1, q_scale(dt, dom1_m))
      +nom2 = q_add(om2, q_scale(dt, dom2_m))
      InertialPair{nq1, nom1, r1, nq2, nom2, r2}

def p2_pair_run_2nd(steps: Nat, +dt: F32, +k: F32, +gamma: F32, st: InertialPair) -> InertialPair:
  match steps:
    case 0n: st
    case 1n+n: p2_pair_run_2nd(n, dt, k, gamma, p2_pair_step_2nd(dt, k, gamma, st))

# ==================== PHASE 1 LIVE VERIFICATION TESTS ====================

# Test 1: ZERO-MOTION ISOLATION TEST (1 lone chiral particle under Q_{-i} vs Q).
def exp_isolation() -> IO(Unit):
  +deg120 = F32.div(F32.mul(2.0, F32.pi()), 3.0)
  +q0 = q_rotor(1.0, 0.4, 0.0, 0.0, 1.0)
  +r_chiral = q_rotor(1.0, deg120, 0.0, 0.0, 1.0)
  +lone0 : List<&2, RParticle> = Con{RParticle{q0, r_chiral}, Nil{}}
  +g0_excl = r_gen(1.0, q_sub(r_sum_q(lone0), q0), RParticle{q0, r_chiral})
  +g0_full = r_gen(1.0, r_sum_q(lone0), RParticle{q0, r_chiral})
  +lone_excl = r_run_excl(100n, 0.02, 1.0, lone0)
  +lone_full = r_run_full(100n, 0.02, 1.0, lone0)
  +diff_excl = q_dist(r_nth_q(0n, lone_excl), q0)
  +diff_full = q_dist(r_nth_q(0n, lone_full), q0)
  +ok1 = {F32.is_eq(q_norm(g0_excl), 0.0) && F32.is_eq(diff_excl, 0.0) && F32.is_gt(diff_full, 1.0) && is_finite(diff_full) : Bool}
  do IO<Unit>:
    IO.print("=== 1. ZERO-MOTION ISOLATION TEST (1 lone chiral particle, r = exp(120 deg * k), ZERO omega_i) [" ++ pass_str(ok1) ++ "] ===")
    IO.print("  Under Q_{-i} (purely relational): |Omega(0)| = " ++ F32.show(q_norm(g0_excl)) ++ ", diff after 100 steps (t=2.0) = " ++ F32.show(diff_excl) ++ " (exact 0!)")
    IO.print("  Under Q (with self-pull):         |Omega(0)| = " ++ F32.show(q_norm(g0_full)) ++ " (= sqrt(3)/2), diff after 100 steps = " ++ F32.show(diff_full))

# Test 2: EXACT 2-BODY BIRTH GLIDER THEOREM (ZERO external omega_i, Q_{-i}).
def exp_birth_glider() -> IO(Unit):
  +k : F32 = 1.0
  +q1_0 = q_one()
  +p1_0 : RParticle = RParticle{q1_0, q_one()}
  +p2_0 : RParticle = spawn_birth_axis(q1_0, 1.0, Q{0.0, 0.0, 0.0, 1.0})
  +q2_0 = rp_q(p2_0)
  +r2 = rp_r(p2_0)
  # Birth checks at t = 0:
  +pair0 : List<&2, RParticle> = Con{p1_0, Con{p2_0, Nil{}}}
  +coh0 = r_coherence(pair0)
  +birth_deg = q_angle_deg(q1_0, q2_0)
  +g2_birth = r_gen(k, q1_0, p2_0)
  # Evolve to t = 0.77 (90-degree crossing) and t = 16.0 (steady 60-degree lock) + t = 16.5 (measure spin rate):
  +pair_cross = r_run_excl(77n, 0.01, k, pair0)
  +pair_lock = r_run_excl(1600n, 0.01, k, pair0)
  +pair_spin = r_run_excl(50n, 0.01, k, pair_lock)
  +q1_l = r_nth_q(0n, pair_lock)
  +q2_l = r_nth_q(1n, pair_lock)
  +q1_s = r_nth_q(0n, pair_spin)
  +q2_s = r_nth_q(1n, pair_spin)
  +g1_lock = r_gen(k, q2_l, RParticle{q1_l, q_one()})
  +g2_lock = r_gen(k, q1_l, RParticle{q2_l, r2})
  +omega_meas_1 = F32.div(wrap_pi(F32.sub(q_angle_z(q1_s), q_angle_z(q1_l))), 0.5)
  +omega_meas_2 = F32.div(wrap_pi(F32.sub(q_angle_z(q2_s), q_angle_z(q2_l))), 0.5)
  +exact_omega = F32.mul(F32.sqrt(0.75), k)
  +ok2 = {F32.is_eq(q_norm(g2_birth), 0.0) && F32.is_lt(F32.abs(F32.sub(q_angle_deg(q1_l, q2_l), 60.0)), 0.01) && F32.is_lt(F32.abs(F32.sub(omega_meas_1, exact_omega)), 0.001) && q_is_finite(q1_s) && q_is_finite(q2_s) : Bool}
  do IO<Unit>:
    IO.print("=== 2. EXACT 2-BODY BIRTH GLIDER THEOREM (parent r=1 + 1st birth at 120 deg, ZERO omega_i, Q_{-i}) [" ++ pass_str(ok2) ++ "] ===")
    IO.print("  At birth (t=0): |q1+q2|^2 = " ++ F32.show(coh0) ++ " (exact 1.0), angle = " ++ F32.show(birth_deg) ++ " deg, r2 = " ++ q_show(r2))
    IO.print("  At birth (t=0): Im(r2 * q1 * conj(q_hat_2)) = " ++ q_show(g2_birth) ++ " (norm = " ++ F32.show(q_norm(g2_birth)) ++ ", exact 0!)")
    IO.print("  At t=0.77: angle = " ++ F32.show(q_angle_deg(r_nth_q(0n, pair_cross), r_nth_q(1n, pair_cross))) ++ " deg, excess |Q|^2-S = " ++ F32.show(r_excess(pair_cross)) ++ " (crosses 90 deg -> birth #2!)")
    IO.print("  Locked (t=16.0): angle = " ++ F32.show(q_angle_deg(q1_l, q2_l)) ++ " deg (exact 60.0), cos = " ++ F32.show(q_agree(q1_l, q2_l)) ++ " (exact 0.5), P(1~=2) = " ++ F32.show(q_prob(q1_l, q2_l)))
    IO.print("  Self-spin Omega1 = " ++ q_show(g1_lock) ++ ", Omega2 = " ++ q_show(g2_lock) ++ " (exact sqrt(3)/2*k = " ++ F32.show(exact_omega) ++ ")")
    IO.print("  Measured dtheta/dt over [16.0, 16.5]: p1 = " ++ F32.show(omega_meas_1) ++ ", p2 = " ++ F32.show(omega_meas_2) ++ "  |q1|^2=" ++ F32.show(q_norm2(q1_s)) ++ " |q2|^2=" ++ F32.show(q_norm2(q2_s)))

# Test 3: ORIGIN-FREE RELATIVITY INVARIANCE OF BIRTH-IMPRINTED REACTIONS (q_i -> q_i * u).
def exp_relativity_imprint() -> IO(Unit):
  +qa0 = q_rotor(1.3, 0.5, 1.0, 0.0, 2.0)
  +qb0 = q_rotor(1.7, 1.2, 0.0, 2.0, F32.neg(1.0))
  +big_q0 = q_add(qa0, qb0)
  +qc0 = birth_quat(big_q0, 1.0, 1)
  +r_birth = imprint_reaction(qc0, big_q0)
  +rb = q_rotor(1.0, 0.7, 1.0, F32.neg(1.0), 2.0)
  # Arbitrary 4D unit frame rotation u:
  +u = q_rotor(1.0, 1.9, F32.neg(2.0), 3.0, 1.0)
  +big_q0_rot = q_add(q_mul(qa0, u), q_mul(qb0, u))
  +qc0_rot = q_mul(qc0, u)
  +r_birth_rot = imprint_reaction(qc0_rot, big_q0_rot)
  +diff_rbirth = q_dist(r_birth, r_birth_rot)
  # Full 3-body 4D trajectories under Q_{-i} and Q:
  +ps0 : List<&2, RParticle> = Con{RParticle{qa0, q_one()}, Con{RParticle{qb0, rb}, Con{RParticle{qc0, r_birth}, Nil{}}}}
  +rot0 = r_rotate_all(u, ps0)
  +ps_excl = r_run_excl(200n, 0.02, 1.0, ps0)
  +rot_excl = r_run_excl(200n, 0.02, 1.0, rot0)
  +ps_full = r_run_full(200n, 0.02, 1.0, ps0)
  +rot_full = r_run_full(200n, 0.02, 1.0, rot0)
  +v_diff_excl = F32.abs(F32.sub(r_disagreement(ps_excl), r_disagreement(rot_excl)))
  +ang_diff_excl = F32.abs(F32.sub(q_angle_deg(r_nth_q(0n, ps_excl), r_nth_q(2n, ps_excl)), q_angle_deg(r_nth_q(0n, rot_excl), r_nth_q(2n, rot_excl))))
  +traj_err_excl = q_dist(r_nth_q(2n, rot_excl), q_mul(r_nth_q(2n, ps_excl), u))
  +v_diff_full = F32.abs(F32.sub(r_disagreement(ps_full), r_disagreement(rot_full)))
  +traj_err_full = q_dist(r_nth_q(2n, rot_full), q_mul(r_nth_q(2n, ps_full), u))
  +ok3 = {F32.is_lt(diff_rbirth, 0.00001) && F32.is_lt(v_diff_excl, 0.0001) && F32.is_lt(traj_err_excl, 0.0001) && F32.is_lt(v_diff_full, 0.0001) && F32.is_lt(traj_err_full, 0.0001) : Bool}
  do IO<Unit>:
    IO.print("=== 3. ORIGIN-FREE RELATIVITY INVARIANCE OF BIRTH-IMPRINTED REACTIONS (q_i -> q_i * u) [" ++ pass_str(ok3) ++ "] ===")
    IO.print("  r_birth invariance: diff(r_birth, r_birth_rot) = " ++ F32.show(diff_rbirth))
    IO.print("  Under Q_{-i} (t=4.0): V_orig=" ++ F32.show(r_disagreement(ps_excl)) ++ " vs V_rot=" ++ F32.show(r_disagreement(rot_excl)) ++ " (|dV|=" ++ F32.show(v_diff_excl) ++ ")")
    IO.print("    angle(A,C) orig=" ++ F32.show(q_angle_deg(r_nth_q(0n, ps_excl), r_nth_q(2n, ps_excl))) ++ " vs rot=" ++ F32.show(q_angle_deg(r_nth_q(0n, rot_excl), r_nth_q(2n, rot_excl))) ++ " (|dth|=" ++ F32.show(ang_diff_excl) ++ "), |qC_rot - qC*u|=" ++ F32.show(traj_err_excl))
    IO.print("  Under Q      (t=4.0): |dV|=" ++ F32.show(v_diff_full) ++ ", |qC_rot - qC*u|=" ++ F32.show(traj_err_full))

# Test 4: REACTION COMPOSITION ALGEBRA (r_B * r_A) & TWO-WAY COARSE-GRAINING BY SPECIES.
def exp_reaction_algebra() -> IO(Unit):
  # Part A: 4D non-abelian composition r_B * r_A
  +q0 = q_rotor(1.0, 0.3, 1.0, 0.0, 2.0)
  +r_a = q_rotor(1.0, 0.8, 1.0, 2.0, F32.neg(1.0))
  +r_b = q_rotor(1.0, 1.1, F32.neg(1.0), 1.0, 3.0)
  +q1 = q_mul(r_a, q0)
  +q2 = q_mul(r_b, q1)
  +r_01 = imprint_reaction(q1, q0)
  +r_12 = imprint_reaction(q2, q1)
  +r_02 = imprint_reaction(q2, q0)
  +r_comp = q_mul(r_12, r_01)
  +comp_err = q_dist(r_comp, r_02)
  +noncomm = q_dist(q_mul(r_b, r_a), q_mul(r_a, r_b))
  # Dynamical check: light probe (E=0.01) reacting with r_B * r_A to heavy anchor (E=10.0) at q0 converges to q2!
  +anchor : RParticle = RParticle{q_scale(10.0, q0), q_one()}
  +probe0 : RParticle = RParticle{q_rotor(0.01, F32.neg(0.9), 2.0, F32.neg(1.0), 1.0), q_mul(r_b, r_a)}
  +sys0 : List<&2, RParticle> = Con{anchor, Con{probe0, Nil{}}}
  +sys1 = r_run_excl(200n, 0.01, 1.0, sys0)
  +probe_end = q_unit(r_nth_q(1n, sys1))
  +target_end = q_mul(q_mul(r_b, r_a), q_unit(r_nth_q(0n, sys1)))
  +dyn_prob = q_prob(probe_end, target_end)
  +dyn_err = q_dist(probe_end, target_end)
  # Part B: Two-way coarse-graining for 5 locked unit particles of identical species r
  +u = q_rotor(1.0, 0.9, 1.0, 2.0, F32.neg(1.0))
  +ext = q_rotor(1.7, 0.3, 0.0, 0.0, 1.0)
  +r_chiral = q_rotor(1.0, F32.div(F32.mul(2.0, F32.pi()), 3.0), 0.0, 0.0, 1.0)
  +five_align : List<&2, RParticle> = Con{RParticle{u, q_one()}, Con{RParticle{u, q_one()}, Con{RParticle{u, q_one()}, Con{RParticle{u, q_one()}, Con{RParticle{u, q_one()}, Nil{}}}}}}
  +one_align : List<&2, RParticle> = Con{RParticle{q_scale(5.0, u), q_one()}, Nil{}}
  +five_chiral : List<&2, RParticle> = Con{RParticle{u, r_chiral}, Con{RParticle{u, r_chiral}, Con{RParticle{u, r_chiral}, Con{RParticle{u, r_chiral}, Con{RParticle{u, r_chiral}, Nil{}}}}}}
  +one_chiral : List<&2, RParticle> = Con{RParticle{q_scale(5.0, u), r_chiral}, Nil{}}
  # Side A: pull EXERTED on external probe (species r_chiral)
  +exert_5 = r_gen(1.0, r_sum_q(five_chiral), RParticle{ext, r_chiral})
  +exert_1 = r_gen(1.0, r_sum_q(one_chiral), RParticle{ext, r_chiral})
  +diff_exert = q_dist(exert_5, exert_1)
  # Side B1: aligner species (r=1) felt rate under Q and Q_{-i}
  +a_felt_5_excl = r_gen(1.0, q_add(q_sub(r_sum_q(five_align), u), ext), RParticle{u, q_one()})
  +a_felt_1_excl = r_gen(1.0, ext, RParticle{q_scale(5.0, u), q_one()})
  +diff_align_excl = q_dist(a_felt_5_excl, a_felt_1_excl)
  # Side B2: chiral species (r != 1) felt rate under Q (exact) vs Q_{-i} (emergent (M-1)*k*Im(r) spin)
  +c_felt_5_full = r_gen(1.0, q_add(r_sum_q(five_chiral), ext), RParticle{u, r_chiral})
  +c_felt_1_full = r_gen(1.0, q_add(r_sum_q(one_chiral), ext), RParticle{q_scale(5.0, u), r_chiral})
  +diff_chiral_full = q_dist(c_felt_5_full, c_felt_1_full)
  +c_felt_5_excl = r_gen(1.0, q_add(q_sub(r_sum_q(five_chiral), u), ext), RParticle{u, r_chiral})
  +c_felt_1_excl = r_gen(1.0, ext, RParticle{q_scale(5.0, u), r_chiral})
  +c_spin_gap = q_sub(c_felt_5_excl, c_felt_1_excl)
  +expected_spin_gap = q_scale(4.0, q_im(r_chiral))
  +diff_spin_law = q_dist(c_spin_gap, expected_spin_gap)
  +ok4 = {F32.is_lt(comp_err, 0.00001) && F32.is_gt(noncomm, 0.5) && F32.is_gt(dyn_prob, 0.999) && F32.is_lt(diff_exert, 0.00001) && F32.is_lt(diff_align_excl, 0.00001) && F32.is_lt(diff_chiral_full, 0.00001) && F32.is_lt(diff_spin_law, 0.00001) : Bool}
  do IO<Unit>:
    IO.print("=== 4. REACTION COMPOSITION ALGEBRA (r_B * r_A) & TWO-WAY COARSE-GRAINING [" ++ pass_str(ok4) ++ "] ===")
    IO.print("  Algebraic composition: |r_12*r_01 - r_02| = " ++ F32.show(comp_err) ++ ", non-commutativity |rB*rA - rA*rB| = " ++ F32.show(noncomm))
    IO.print("  Dynamical lock to r_B*r_A*q0: P(probe~=target) = " ++ F32.show(dyn_prob) ++ ", dist = " ++ F32.show(dyn_err))
    IO.print("  Coarse-graining (5 locked units vs 1 heavy E=5):")
    IO.print("    Pull EXERTED on external probe:           diff = " ++ F32.show(diff_exert))
    IO.print("    Aligner (r=1) FELT under Q_{-i}:          diff = " ++ F32.show(diff_align_excl) ++ " (exact!)")
    IO.print("    Chiral (r=120 deg) FELT under Q:          diff = " ++ F32.show(diff_chiral_full) ++ " (exact!)")
    IO.print("    Chiral (r=120 deg) under Q_{-i} spin gap: " ++ q_show(c_spin_gap) ++ " vs (M-1)*Im(r)=" ++ q_show(expected_spin_gap) ++ " (diff=" ++ F32.show(diff_spin_law) ++ ")")

# ==================== PHASE 2A: RH BRIDGE & ONE-SIDED BIRTH CEILING (@rh-bridge) ====================

def report_unit_birth_ceiling(w_end: RTrackWorld) -> IO(Unit):
  match w_end:
    case RTrackWorld{+ps_end, +births, +mr}:
      +n_end = r_count(ps_end)
      +s_end = r_self_energy(ps_end)
      +rat_end = r_rh_ratio(ps_end)
      +alpha_inst = r_alpha_inst_mean(1.0, ps_end)
      +ok5 = {U32.is_eq(births, 73) && F32.is_le(mr, 1.0001) && F32.is_lt(F32.abs(F32.sub(rat_end, 0.993555)), 0.002) && F32.is_gt(alpha_inst, 1.85) && is_finite(alpha_inst) : Bool}
      do IO<Unit>:
        IO.print("=== 5. RH ONE-SIDED BIRTH CEILING & EXPONENTIAL LAW S(t) ~ C*exp(2*k*t) [" ++ pass_str(ok5) ++ "] ===")
        IO.print("  Strict unit births (100 steps dt=0.02 k=1.0, mean-field Q_bar): N=" ++ F32.show(n_end) ++ " (births=" ++ U32.show(births) ++ ", ref 73), S=" ++ F32.show(s_end))
        IO.print("  |Q|/sqrt(S) = " ++ F32.show(rat_end) ++ " (ref 0.993555), max |Q|/sqrt(S) = " ++ F32.show(mr) ++ " (ref 0.999559 <= 1.0!)")
        IO.print("  Instantaneous growth rate alpha_inst = 2*k*<sin^2 theta> = " ++ F32.show(alpha_inst) ++ " (ref 1.91049 -> 2.0)")

def exp_rh_birth_ceiling() -> IO(Unit):
  +qa0 = q_rotor(1.0, 0.2, 0.0, 0.0, 1.0)
  +qb0 = q_rotor(1.0, 1.4, 0.6, 0.0, 0.8)
  +seed_ps : List<&2, RParticle> = Con{RParticle{qa0, q_one()}, Con{RParticle{qb0, q_one()}, Nil{}}}
  w0 : RTrackWorld = RTrackWorld{seed_ps, 0, 0.0}
  report_unit_birth_ceiling(run_unit_birth_world(100n, 0.02, 1.0, 0, w0))

def report_mobius_and_euler(st: MobiusState) -> IO(Unit):
  match st:
    case MobiusState{+q_sum, +s_sum, +mr}:
      +m100 = q_re(q_sum)
      +rat100 = F32.div(q_norm(q_sum), F32.sqrt(s_sum))
      # Exact quaternion reduced-norm Euler identity at p=5, s=2 (x = 0.04)
      +x : F32 = 0.04
      +sqrt5 = F32.sqrt(5.0)
      +c5 = F32.neg(F32.div(1.0, F32.mul(2.0, sqrt5)))
      +s5 = F32.sqrt(F32.sub(1.0, F32.mul(c5, c5)))
      +r5 : Quat = Q{c5, 0.0, 0.0, s5}
      +nrd5 = q_norm2(q_sub(q_one(), q_scale(x, r5)))
      +poly5 = F32.add(1.0, F32.add(F32.div(x, sqrt5), F32.mul(x, x)))
      +diff5 = F32.abs(F32.sub(nrd5, poly5))
      +nrd_ftn = q_norm2(q_sub(q_one(), q_scale(x, q_one())))
      +poly_ftn = F32.add(F32.sub(1.0, F32.mul(2.0, x)), F32.mul(x, x))
      +diff_ftn = F32.abs(F32.sub(nrd_ftn, poly_ftn))
      +ok6 = {F32.is_eq(m100, 1.0) && F32.is_eq(s_sum, 61.0) && F32.is_eq(mr, 1.0) && F32.is_lt(diff5, 0.00001) && F32.is_lt(diff_ftn, 0.00001) : Bool}
      do IO<Unit>:
        IO.print("=== 6. MOBIUS QUATERNION WALK (n=1..100) & REDUCED-NORM EULER IDENTITY [" ++ pass_str(ok6) ++ "] ===")
        IO.print("  Mobius walk (n=1..100): M(100)=" ++ F32.show(m100) ++ " (ref 1), S=Q_sf(100)=" ++ F32.show(s_sum) ++ " (ref 61), |Q|/sqrt(S)=" ++ F32.show(rat100) ++ " (ref 0.128037), max=" ++ F32.show(mr))
        IO.print("  Quat Euler Nrd (p=5, s=2, birth r5): |1 - r5*p^-2|^2 = " ++ F32.show(nrd5) ++ " vs 1+p^-2.5+p^-4 = " ++ F32.show(poly5) ++ " (diff=" ++ F32.show(diff5) ++ ")")
        IO.print("  FTN birth_update (r=1, p=5, s=2):    |1 - 1*p^-2|^2  = " ++ F32.show(nrd_ftn) ++ " vs 1-2p^-2+p^-4 = " ++ F32.show(poly_ftn) ++ " (diff=" ++ F32.show(diff_ftn) ++ ")")

def exp_mobius_and_euler() -> IO(Unit):
  st0 : MobiusState = MobiusState{q_zero(), 0.0, 0.0}
  report_mobius_and_euler(mobius_walk(100n, 1.0, st0))

# ==================== PHASE 2B: COMPUTATION GATES, ARITHMETIC & GLIDER COLLISIONS (@computation-gates) ====================

# Helper: advance single free output particle under fixed global sum field Q_{-out} = qa + qb + qbias:
def run_fixed_field_out(steps: Nat, +dt: F32, +k: F32, +r_sign: F32, +field: Quat, +q: Quat) -> Quat:
  match steps:
    case 0n: q
    case 1n+n:
      +qm = advance_signed(F32.mul(0.5, dt), k, r_sign, q, q, field)
      run_fixed_field_out(n, dt, k, r_sign, field, advance_signed(dt, k, r_sign, q, qm, field))

def run_global_nand(a_bit: Bool, b_bit: Bool) -> F32:
  +u : Quat = q_one()
  +nu : Quat = q_neg(u)
  +qa = Bool.pick(Quat, a_bit, u, nu)
  +qb = Bool.pick(Quat, b_bit, u, nu)
  +qout0 : Quat = Q{0.0, 0.6, 0.0, 0.8}
  +field = q_add3(qa, qb, nu)
  +qend = run_fixed_field_out(400n, 0.02, 1.0, F32.neg(1.0), field, qout0)
  q_prob(qend, u)

def run_unclamped_not(a_bit: Bool) -> F32:
  +u : Quat = q_one()
  +nu : Quat = q_neg(u)
  +qa = q_scale(10.0, Bool.pick(Quat, a_bit, u, nu))
  +qout0 : Quat = Q{0.0, 0.6, 0.0, 0.8}
  +ps0 : List<&2, RParticle> = Con{RParticle{qa, u}, Con{RParticle{qout0, nu}, Nil{}}}
  +ps1 = r_run_excl(200n, 0.02, 1.0, ps0)
  q_prob(r_nth_q(1n, ps1), r_nth_q(0n, ps1))

# Test 7: Global NAND + Unclamped NOT + Composable 11-Node 4-NAND XOR (ZERO pinning!) vs B1 Gauge No-Go!
def exp_gates_nand_xor() -> IO(Unit):
  +u : Quat = q_one()
  # Part A: Single global Q_{-i} NAND & 100% unclamped NOT
  +gn00 = run_global_nand(False{}, False{})
  +gn01 = run_global_nand(False{}, True{})
  +gn10 = run_global_nand(True{}, False{})
  +gn11 = run_global_nand(True{}, True{})
  +unot0 = run_unclamped_not(False{})
  +unot1 = run_unclamped_not(True{})
  # Part B: 11-node unit-mass directed 4-NAND = XOR under A_excl (ZERO pinning!)
  +xa00 = q_prob(xor_out_q(xor_run(500n, 0.02, 1.0, False{}, xor_init(False{}, False{}))), u)
  +xa01 = q_prob(xor_out_q(xor_run(500n, 0.02, 1.0, False{}, xor_init(False{}, True{}))), u)
  +xa10 = q_prob(xor_out_q(xor_run(500n, 0.02, 1.0, False{}, xor_init(True{}, False{}))), u)
  +xa11 = q_prob(xor_out_q(xor_run(500n, 0.02, 1.0, False{}, xor_init(True{}, True{}))), u)
  # Part C: Same 11-node 4-NAND circuit under B1_gauge -> NO-GO collapses to NAND [1,1,1,0]!
  +xb00 = q_prob(xor_out_q(xor_run(500n, 0.02, 1.0, True{}, xor_init(False{}, False{}))), u)
  +xb01 = q_prob(xor_out_q(xor_run(500n, 0.02, 1.0, True{}, xor_init(False{}, True{}))), u)
  +xb10 = q_prob(xor_out_q(xor_run(500n, 0.02, 1.0, True{}, xor_init(True{}, False{}))), u)
  +xb11 = q_prob(xor_out_q(xor_run(500n, 0.02, 1.0, True{}, xor_init(True{}, True{}))), u)
  +ok_gn = {F32.is_gt(gn00, 0.999) && F32.is_gt(gn01, 0.999) && F32.is_gt(gn10, 0.999) && F32.is_lt(gn11, 0.001) && F32.is_lt(unot0, 0.001) && F32.is_lt(unot1, 0.001) : Bool}
  +ok_xa = {F32.is_lt(xa00, 0.001) && F32.is_gt(xa01, 0.999) && F32.is_gt(xa10, 0.999) && F32.is_lt(xa11, 0.001) : Bool}
  +ok_xb = {F32.is_gt(xb00, 0.999) && F32.is_gt(xb01, 0.999) && F32.is_gt(xb10, 0.999) && F32.is_lt(xb11, 0.001) : Bool}
  +ok7 = {ok_gn && ok_xa && ok_xb : Bool}
  do IO<Unit>:
    IO.print("=== 7. CONTINUOUS-TO-DISCRETE LOGIC GATES: GLOBAL NAND & 11-NODE 4-NAND XOR vs B1 NO-GO [" ++ pass_str(ok7) ++ "] ===")
    IO.print("  Global Q_{-i} NAND:        (0,0)=" ++ F32.show(gn00) ++ " (0,1)=" ++ F32.show(gn01) ++ " (1,0)=" ++ F32.show(gn10) ++ " (1,1)=" ++ F32.show(gn11) ++ " | Unclamped NOT P(out~=in): " ++ F32.show(unot0) ++ ", " ++ F32.show(unot1))
    IO.print("  4-NAND XOR (A_excl PASS):  (0,0)=" ++ F32.show(xa00) ++ " (0,1)=" ++ F32.show(xa01) ++ " (1,0)=" ++ F32.show(xa10) ++ " (1,1)=" ++ F32.show(xa11) ++ " [0,1,1,0]")
    IO.print("  4-NAND XOR (B1 NO-GO!):    (0,0)=" ++ F32.show(xb00) ++ " (0,1)=" ++ F32.show(xb01) ++ " (1,0)=" ++ F32.show(xb10) ++ " (1,1)=" ++ F32.show(xb11) ++ " [collapses to NAND!]")

# Test 8: GENUINE DYNAMICAL ARITHMETIC (2+3=5 & 2x3=6, ZERO post-processing!).
def exp_dyn_arithmetic() -> IO(Unit):
  +u : Quat = q_one()
  +nu : Quat = q_neg(u)
  +qi : Quat = Q{0.0, 0.6, 0.0, 0.8}
  +kappa = F32.div(F32.pi(), 12.0)
  # Part A: Lock-strength cluster addition (2 units + 3 units -> |Q|=5) & signed subtraction (3 + (-2) -> |Q|=1)
  +c2a = q_rotor(1.0, 0.2, 0.0, 0.0, 1.0)
  +c2b = q_rotor(1.0, 0.35, 0.0, 1.0, 0.0)
  +c3a = q_rotor(1.0, F32.neg(0.25), 1.0, 0.0, 0.0)
  +c3b = q_rotor(1.0, 0.4, 1.0, 0.0, 1.0)
  +c3c = q_rotor(1.0, F32.neg(0.15), 0.0, 1.0, 1.0)
  +add_ps0 : List<&2, RParticle> = Con{RParticle{c2a, u}, Con{RParticle{c2b, u}, Con{RParticle{c3a, u}, Con{RParticle{c3b, u}, Con{RParticle{c3c, u}, Nil{}}}}}}
  +add_ps1 = r_run_excl(200n, 0.02, 1.0, add_ps0)
  +add_norm = q_norm(r_sum_q(add_ps1))
  +sub_ps0 : List<&2, RParticle> = Con{RParticle{c3a, u}, Con{RParticle{c3b, u}, Con{RParticle{c3c, u}, Con{RParticle{c2a, nu}, Con{RParticle{c2b, nu}, Nil{}}}}}}
  +sub_ps1 = r_run_excl(250n, 0.02, 1.0, sub_ps0)
  +sub_norm = q_norm(r_sum_q(sub_ps1))
  # Part B: Cascaded dynamical twist ODE (0 -> 1 -> 2, 500 steps dt=0.02, NO pre-multiplication!)
  +c0 : Chain3 = Chain3{u, qi, qi}
  +r2k = q_rotor(1.0, F32.mul(2.0, kappa), 0.0, 0.0, 1.0)
  +r3k = q_rotor(1.0, F32.mul(3.0, kappa), 0.0, 0.0, 1.0)
  +r5k = q_rotor(1.0, F32.mul(5.0, kappa), 0.0, 0.0, 1.0)
  +r6k = q_rotor(1.0, F32.mul(6.0, kappa), 0.0, 0.0, 1.0)
  +out_add = chain3_out(chain3_run(500n, 0.02, 1.0, r2k, r3k, c0))
  +out_mul = chain3_out(chain3_run(500n, 0.02, 1.0, r3k, r3k, c0))
  +ang_add = q_angle_deg(out_add, u)
  +p_add = q_prob(out_add, r5k)
  +ang_mul = q_angle_deg(out_mul, u)
  +p_mul = q_prob(out_mul, r6k)
  +ok8 = {F32.is_lt(F32.abs(F32.sub(add_norm, 5.0)), 0.001) && F32.is_lt(F32.abs(F32.sub(sub_norm, 1.0)), 0.005) && F32.is_lt(F32.abs(F32.sub(ang_add, 75.0)), 0.1) && F32.is_gt(p_add, 0.9999) && F32.is_lt(F32.abs(F32.sub(ang_mul, 90.0)), 0.1) && F32.is_gt(p_mul, 0.9999) : Bool}
  do IO<Unit>:
    IO.print("=== 8. GENUINE DYNAMICAL ARITHMETIC (2+3=5 & 2x3=6, ZERO POST-PROCESSING) [" ++ pass_str(ok8) ++ "] ===")
    IO.print("  Cluster lock-strength: 2 + 3 -> |Q| = " ++ F32.show(add_norm) ++ " (exact 5.0),  signed 3 + (-2) -> |Q| = " ++ F32.show(sub_norm) ++ " (exact 1.0)")
    IO.print("  Cascaded ODE 2k + 3k -> 5k: angle = " ++ F32.show(ang_add) ++ " deg (ref 75.0263), P(target 75 deg) = " ++ F32.show(p_add))
    IO.print("  Cascaded ODE 2 x 3k  -> 6k: angle = " ++ F32.show(ang_mul) ++ " deg (ref 90.0188), P(target 90 deg) = " ++ F32.show(p_mul))

# Test 9: GAME-OF-LIFE 2-BODY GLIDER COLLISIONS UNDER GLOBAL Q_{-i} (r_run_excl, dt=0.01, 1200n steps).
def exp_glider_collisions() -> IO(Unit):
  +pi3 = F32.div(F32.pi(), 3.0)
  +pi2 = F32.div(F32.pi(), 2.0)
  +deg120 = F32.mul(2.0, pi3)
  +r_pos = q_rotor(1.0, deg120, 0.0, 0.0, 1.0)
  +r_neg = q_rotor(1.0, deg120, 0.0, 0.0, F32.neg(1.0))
  # Glider A (+k, phase 0, locked 60 deg):
  +qa1 = q_one()
  +qa2 = q_rotor(1.0, pi3, 0.0, 0.0, 1.0)
  # (a) Co-rotating Glider B (+k, phase 90 deg):
  +qb1_co = q_rotor(1.0, pi2, 0.0, 0.0, 1.0)
  +qb2_co = q_mul(q_rotor(1.0, pi3, 0.0, 0.0, 1.0), qb1_co)
  +co0 : List<&2, RParticle> = Con{RParticle{qa1, q_one()}, Con{RParticle{qa2, r_pos}, Con{RParticle{qb1_co, q_one()}, Con{RParticle{qb2_co, r_pos}, Nil{}}}}}
  +co1 = r_run_excl(1200n, 0.01, 1.0, co0)
  +co_q0 = r_nth_q(0n, co1)
  +co_q1 = r_nth_q(1n, co1)
  +co_delta = q_angle_deg(co_q0, co_q1)
  +co_om = q_norm(r_gen(1.0, q_sub(r_sum_q(co1), co_q0), RParticle{co_q0, q_one()}))
  +co_exc = r_excess(co1)
  # (b) Counter-rotating Glider B (-k, phase 90 deg + tiny 4D nudge on q3):
  +qb1_ct = q_rotor(1.0, pi2, 0.0, 0.0, F32.neg(1.0))
  +qb2_ct0 = q_mul(q_rotor(1.0, pi3, 0.0, 0.0, F32.neg(1.0)), qb1_ct)
  +qb2_ct = q_unit(q_add(qb2_ct0, Q{0.0, 0.01, F32.neg(0.01), 0.0}))
  +ct0 : List<&2, RParticle> = Con{RParticle{qa1, q_one()}, Con{RParticle{qa2, r_pos}, Con{RParticle{qb1_ct, q_one()}, Con{RParticle{qb2_ct, r_neg}, Nil{}}}}}
  +ct1 = r_run_excl(1200n, 0.01, 1.0, ct0)
  +ct_q0 = r_nth_q(0n, ct1)
  +ct_q1 = r_nth_q(1n, ct1)
  +ct_delta = q_angle_deg(ct_q0, ct_q1)
  +ct_om = q_norm(r_gen(1.0, q_sub(r_sum_q(ct1), ct_q0), RParticle{ct_q0, q_one()}))
  +ct_exc = r_excess(ct1)
  # (c) Anti-aligner Glider Eater (Conway Eater-1): Glider A (+k) + RParticle{(0,0.6,0,0.8), -1}
  +eat0 : List<&2, RParticle> = Con{RParticle{qa1, q_one()}, Con{RParticle{qa2, r_pos}, Con{RParticle{Q{0.0, 0.6, 0.0, 0.8}, q_neg(q_one())}, Nil{}}}}
  +eat1 = r_run_excl(1200n, 0.01, 1.0, eat0)
  +eat_q0 = r_nth_q(0n, eat1)
  +eat_q1 = r_nth_q(1n, eat1)
  +eat_q2 = r_nth_q(2n, eat1)
  +eat_delta = q_angle_deg(eat_q0, eat_q1)
  +eat_opp = q_angle_deg(eat_q0, eat_q2)
  +eat_om = q_norm(r_gen(1.0, q_sub(r_sum_q(eat1), eat_q0), RParticle{eat_q0, q_one()}))
  +eat_exc = r_excess(eat1)
  +ok_co = {F32.is_lt(F32.abs(F32.sub(co_delta, 85.61)), 0.15) && F32.is_lt(F32.abs(F32.sub(co_om, 1.99426)), 0.005) && F32.is_gt(co_exc, 4.5) : Bool}
  +ok_ct = {F32.is_lt(F32.abs(F32.sub(ct_delta, 92.877)), 0.15) && F32.is_lt(ct_om, 0.001) && F32.is_lt(ct_exc, F32.neg(0.3)) : Bool}
  +ok_eat = {F32.is_lt(eat_delta, 0.1) && F32.is_gt(eat_opp, 179.5) && F32.is_lt(eat_om, 0.002) && F32.is_lt(eat_exc, F32.neg(1.99)) : Bool}
  +ok9 = {ok_co && ok_ct && ok_eat : Bool}
  do IO<Unit>:
    IO.print("=== 9. GAME-OF-LIFE GLIDER COLLISIONS UNDER GLOBAL Q_{-i} (1200 steps dt=0.01) [" ++ pass_str(ok9) ++ "] ===")
    IO.print("  Co-rotating fusion (+k + +k):    Delta=" ++ F32.show(co_delta) ++ " deg (ref 85.6107), Omega=" ++ F32.show(co_om) ++ " (ref 1.99426, 2.3x boost!), excess=" ++ F32.show(co_exc))
    IO.print("  Counter-rot Still Life (+k+-k):  Delta=" ++ F32.show(ct_delta) ++ " deg (ref 92.8773), Omega=" ++ F32.show(ct_om) ++ " (dead stop!), excess=" ++ F32.show(ct_exc))
    IO.print("  Anti-aligner Eater (r=-1):       Delta=" ++ F32.show(eat_delta) ++ " deg, angle(p,eater)=" ++ F32.show(eat_opp) ++ " deg, Omega=" ++ F32.show(eat_om) ++ ", excess=" ++ F32.show(eat_exc))

# ==================== PHASE 2C: MULTI-BODY LOCKING WINNERS (@birth-dynamics) ====================

def report_2atom_contrast(tr_lin: AtomTrack, tr_e: AtomTrack, +r_a: Quat, +r_b: Quat) -> IO(Unit):
  match tr_lin tr_e:
    case AtomTrack{+ps_l, +lmin, +lmax} AtomTrack{+ps_e, +emin, +emax}:
      +lrange = F32.sub(lmax, lmin)
      +erange = F32.sub(emax, emin)
      +l_p01 = q_prob(r_nth_q(0n, ps_l), r_nth_q(1n, ps_l))
      +l_p34 = q_prob(r_nth_q(3n, ps_l), r_nth_q(4n, ps_l))
      +l_p03 = q_prob(r_nth_q(0n, ps_l), r_nth_q(3n, ps_l))
      +l_tot = r_sum_q(ps_l)
      +l_om_a = q_norm(r_gen(1.0, q_sub(l_tot, r_nth_q(0n, ps_l)), RParticle{r_nth_q(0n, ps_l), r_a}))
      +l_om_b = q_norm(r_gen(1.0, q_sub(l_tot, r_nth_q(3n, ps_l)), RParticle{r_nth_q(3n, ps_l), r_b}))
      +e_p01 = q_prob(r_nth_q(0n, ps_e), r_nth_q(1n, ps_e))
      +e_p34 = q_prob(r_nth_q(3n, ps_e), r_nth_q(4n, ps_e))
      +e_p03 = q_prob(r_nth_q(0n, ps_e), r_nth_q(3n, ps_e))
      +e_mat = mat4_sum_q(ps_e)
      +e_om_a = q_norm(e_gen(1.0, e_mat, RParticle{r_nth_q(0n, ps_e), r_a}))
      +e_om_b = q_norm(e_gen(1.0, e_mat, RParticle{r_nth_q(3n, ps_e), r_b}))
      # Exact O(N) E_sqrt invariants: lone isolation + 4D relativity + half-angle spinor + 2-body agreeing glider
      +lone_e : List<&2, RParticle> = Con{RParticle{r_nth_q(0n, ps_e), r_a}, Nil{}}
      +lone_e_om = q_norm(e_gen(1.0, mat4_sum_q(lone_e), RParticle{r_nth_q(0n, ps_e), r_a}))
      +u_rel = q_rotor(1.0, 1.9, F32.neg(2.0), 3.0, 1.0)
      +e_rel_orig = e_run(50n, 0.01, 1.0, ps_e)
      +e_rel_rot = e_run(50n, 0.01, 1.0, r_rotate_all(u_rel, ps_e))
      +e_rel_err = q_dist(r_nth_q(0n, e_rel_rot), q_mul(r_nth_q(0n, e_rel_orig), u_rel))
      +deg120 = F32.div(F32.mul(2.0, F32.pi()), 3.0)
      +r_birth = q_rotor(1.0, deg120, 0.0, 0.0, 1.0)
      +r_half = q_sqrt_unit(r_birth)
      +sqrt_err = q_dist(q_mul(r_half, r_half), r_birth)
      +g2_e0 : List<&2, RParticle> = Con{RParticle{q_one(), q_one()}, Con{RParticle{q_rotor(1.0, F32.div(F32.pi(), 4.0), 0.0, 0.0, 1.0), r_half}, Nil{}}}
      +g2_e1 = e_run(2000n, 0.01, 1.0, g2_e0)
      +g2_ang = q_angle_deg(r_nth_q(0n, g2_e1), r_nth_q(1n, g2_e1))
      +g2_om = q_norm(e_gen(1.0, mat4_sum_q(g2_e1), r_nth(0n, g2_e1)))
      +ok10 = {F32.is_lt(lrange, 0.01) && F32.is_gt(erange, 0.6) && F32.is_gt(e_p01, 0.999) && F32.is_gt(e_p34, 0.999) && F32.is_gt(F32.abs(F32.sub(e_om_a, e_om_b)), 0.3) && F32.is_lt(lone_e_om, 0.000001) && F32.is_lt(e_rel_err, 0.00001) && F32.is_lt(sqrt_err, 0.00001) && F32.is_lt(F32.abs(F32.sub(g2_ang, 30.0)), 0.02) && F32.is_lt(F32.abs(F32.sub(g2_om, 0.4330127)), 0.001) : Bool}
      do IO<Unit>:
        IO.print("=== 10. MULTI-BODY LOCKING WINNER A: EXACT O(N) CORRELATION-TENSOR SPINOR (E_sqrt) vs LINEAR COLLAPSE [" ++ pass_str(ok10) ++ "] ===")
        IO.print("  Invariants: lone E_sqrt |Omega|=" ++ F32.show(lone_e_om) ++ ", 4D rel err=" ++ F32.show(e_rel_err) ++ ", |(sqrt(r))^2-r|=" ++ F32.show(sqrt_err) ++ ", 2-body glider: " ++ F32.show(g2_ang) ++ " deg, Omega=" ++ F32.show(g2_om) ++ " (exact 0.4330127)")
        IO.print("  6-particle 4D 2-Atom Contrast (500 steps dt=0.01, ZERO external omega_i):")
        IO.print("    Linear Q_{-i} [RIGID COLLAPSE]:  P01=" ++ F32.show(l_p01) ++ " P34=" ++ F32.show(l_p34) ++ " | omA=" ++ F32.show(l_om_a) ++ " == omB=" ++ F32.show(l_om_b) ++ " | inter_P_AB in [" ++ F32.show(lmin) ++ ", " ++ F32.show(lmax) ++ "] (range=" ++ F32.show(lrange) ++ ", ref 0.001132)")
        IO.print("    O(N) E_sqrt   [2 FREE 4D ATOMS]: P01=" ++ F32.show(e_p01) ++ " P34=" ++ F32.show(e_p34) ++ " | omA=" ++ F32.show(e_om_a) ++ " != omB=" ++ F32.show(e_om_b) ++ " | inter_P_AB in [" ++ F32.show(emin) ++ ", " ++ F32.show(emax) ++ "] (range=" ++ F32.show(erange) ++ ", ref 0.667135, P03=" ++ F32.show(e_p03) ++ ")")

def exp_multicluster_e_sqrt() -> IO(Unit):
  +ra = q_rotor(1.0, F32.div(F32.pi(), 3.0), 0.0, 0.0, 1.0)
  +rb = q_rotor(1.0, F32.div(F32.pi(), 4.0), 1.0, 0.0, 0.0)
  +q0 = q_rotor(1.0, 0.0, 0.0, 0.0, 1.0)
  +q1 = q_rotor(1.0, 0.25, 0.0, 0.0, 1.0)
  +q2 = q_rotor(1.0, F32.neg(0.20), 0.2, 0.0, 1.0)
  +q3 = q_rotor(1.0, 1.50, 1.0, 0.0, 0.0)
  +q4 = q_rotor(1.0, 1.75, 1.0, 0.1, 0.0)
  +q5 = q_rotor(1.0, 1.30, 1.0, 0.0, 0.2)
  +ps0 : List<&2, RParticle> = Con{RParticle{q0, ra}, Con{RParticle{q1, ra}, Con{RParticle{q2, ra}, Con{RParticle{q3, rb}, Con{RParticle{q4, rb}, Con{RParticle{q5, rb}, Nil{}}}}}}}
  # Burn-in 100 steps, then track inter_P_AB over steps 100..499 (400 steps):
  +lin_burn = r_run_excl(100n, 0.01, 1.0, ps0)
  +tr_lin = track_lin_run(400n, 0.01, 1.0, AtomTrack{lin_burn, 1.0, 0.0})
  +e_burn = e_run(100n, 0.01, 1.0, ps0)
  +tr_e = track_e_run(400n, 0.01, 1.0, AtomTrack{e_burn, 1.0, 0.0})
  report_2atom_contrast(tr_lin, tr_e, ra, rb)

def report_p2_glider(p1: InertialPair, p2: InertialPair) -> IO(Unit):
  match p1 p2:
    case InertialPair{a1, om1, _, a2, _, _} InertialPair{b1, bom1, _, b2, _, _}:
      +ang1 = q_angle_deg(a1, a2)
      +spd1 = q_norm(om1)
      +ang2 = q_angle_deg(b1, b2)
      +spd2 = q_norm(bom1)
      +c15 = F32.cos(F32.div(F32.pi(), 12.0))
      +c15_2 = F32.mul(c15, c15)
      +exact_1 = F32.mul(0.5, F32.mul(c15_2, c15_2))
      +exact_2 = F32.mul(2.0, exact_1)
      +ok11 = {F32.is_lt(F32.abs(F32.sub(ang1, 30.0)), 0.02) && F32.is_lt(F32.abs(F32.sub(spd1, exact_1)), 0.001) && F32.is_lt(F32.abs(F32.sub(ang2, 30.0)), 0.05) && F32.is_lt(F32.abs(F32.sub(spd2, exact_2)), 0.005) : Bool}
      do IO<Unit>:
        IO.print("=== 11. MULTI-BODY LOCKING WINNER B: AGREEMENT-SQUARED SPINOR (P2_sqrt & P2_LTV_sqrt, gamma=0.5) [" ++ pass_str(ok11) ++ "] ===")
        IO.print("  1st-order P2_sqrt (120->30 deg):     angle=" ++ F32.show(ang1) ++ " deg (exact 30.0), Omega=" ++ F32.show(spd1) ++ " (exact 0.5*cos^4(15 deg)=" ++ F32.show(exact_1) ++ ")")
        IO.print("  2nd-order P2_LTV_sqrt (gamma=0.5):   angle=" ++ F32.show(ang2) ++ " deg (exact 30.0), Omega=" ++ F32.show(spd2) ++ " (exact (1/gamma)*tau=" ++ F32.show(exact_2) ++ ")")

def exp_p2_glider() -> IO(Unit):
  +deg120 = F32.div(F32.mul(2.0, F32.pi()), 3.0)
  +q2_0 = q_rotor(1.0, deg120, 0.0, 0.0, 1.0)
  +r2_half = q_sqrt_unit(q2_0)
  +st0 : InertialPair = InertialPair{q_one(), q_zero(), q_one(), q2_0, q_zero(), r2_half}
  +p1_end = p2_pair_run_1st(4000n, 0.01, 1.0, st0)
  +p2_end = p2_pair_run_2nd(4000n, 0.01, 1.0, 0.5, st0)
  report_p2_glider(p1_end, p2_end)

def report_spinor_unification(w_spinor: RTrackWorld, w_full: RTrackWorld) -> IO(Unit):
  match w_spinor w_full:
    case RTrackWorld{+ps_s, +bs_s, +mr_s} RTrackWorld{+ps_f, +bs_f, +mr_f}:
      +n_s = r_count(ps_s)
      +a_s = r_alpha_inst_mean(1.0, ps_s)
      +n_f = r_count(ps_f)
      +a_f = r_alpha_inst_mean(1.0, ps_f)
      +sqrt2 = F32.sqrt(2.0)
      +ok12 = {U32.is_gt(bs_s, 50) && F32.is_le(mr_s, 1.0001) && F32.is_gt(a_s, 1.0) && F32.is_lt(a_s, 1.5) && U32.is_le(bs_f, 4) && F32.is_le(mr_f, 1.0001) && F32.is_lt(a_f, 0.05) : Bool}
      do IO<Unit>:
        IO.print("=== 12. CROSS-THREAD UNIFICATION: alpha(f) = alpha_0*cos(pi*f/2) [f=1/2 SPINOR RESTORES NoBankruptcy vs f=1 BANKRUPTCY] [" ++ pass_str(ok12) ++ "] ===")
        IO.print("  f=1/2 SU(2) spinor r=sqrt(r_birth) (t=3.5): N=" ++ F32.show(n_s) ++ " (births=" ++ U32.show(bs_s) ++ "), max|Q|/sqrt(S)=" ++ F32.show(mr_s) ++ ", alpha_inst=" ++ F32.show(a_s) ++ " (4D band 6*sqrt(2)/7=1.2122 .. sqrt(2)=" ++ F32.show(sqrt2) ++ ")")
        IO.print("  f=1   full imprint r=r_birth       (t=3.5): N=" ++ F32.show(n_f) ++ " (births=" ++ U32.show(bs_f) ++ ", SELF-QUENCHED BANKRUPTCY!), max|Q|/sqrt(S)=" ++ F32.show(mr_f) ++ ", alpha_inst=" ++ F32.show(a_f))

def exp_spinor_unification() -> IO(Unit):
  +qa0 = q_rotor(1.0, 0.2, 0.0, 0.0, 1.0)
  +qb0 = q_rotor(1.0, 1.4, 0.6, 0.0, 0.8)
  +seed_ps : List<&2, RParticle> = Con{RParticle{qa0, q_one()}, Con{RParticle{qb0, q_one()}, Nil{}}}
  +w0 : RTrackWorld = RTrackWorld{seed_ps, 0, 0.0}
  report_spinor_unification(run_unit_birth_world(175n, 0.02, 1.0, 1, w0), run_unit_birth_world(175n, 0.02, 1.0, 2, w0))

def main() -> IO(Unit):
  do IO<Unit>:
    exp_isolation()
    exp_birth_glider()
    exp_relativity_imprint()
    exp_reaction_algebra()
    exp_rh_birth_ceiling()
    exp_mobius_and_euler()
    exp_gates_nand_xor()
    exp_dyn_arithmetic()
    exp_glider_collisions()
    exp_multicluster_e_sqrt()
    exp_p2_glider()
    exp_spinor_unification()
