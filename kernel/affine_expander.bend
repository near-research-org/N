import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./vectors.bend as Vec
import ./matrices.bend as Mat
import ./rotation_maps.bend as RM
import ./finite_fields.bend as FF

# ============================================================================
# Theory of N (`ToN`) — Layer 2c: Affine Point-Line Expander Graph (`F_q^2`)
# (`categories/affine_expander.bend`)
#
# Built directly on `FF.PrimeField` and `RM.RotGraph` in 100% pure,
# zero-axiom Bend 2:
# ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory
# termination.
#   1. Runtime `PrimeEnv` (`is Data`) wrapping any prime `p = 2 + q2` and
#      `N.IsPrime(p)` into `FF.mk_prime_field`, plus derived field laws.
#   2. Base-q indexing, symbolic affine rotation map `affine_rot_graph(+E)`
#      on `q^2` vertices of degree `q` (`rot((x1, x2), i) = ((i, -(x1*i+x2)), x1)`),
#      plus symbolic accessor theorems `affine_rot_graph_n`, `affine_rot_graph_d`.
#   3. Finite-sum combinatorics (splitting, Kronecker delta, bijection invariance)
#      and pure-rational spectral bound `affine_spectral_bound(+E)`:
#      `||W f||^2 <= (1/q) * ||f||^2` for every `f` with `sum(f) == 0`.
#   4. Polymorphic `AffineExpanderCert<p>` and concrete `q = 163` expander
#      `H_163_cert()` / `H_163()` (`26,569` vertices, degree `163`,
#      spectral bound `1/163`) instantiated symbolically via `FF.prime_163()`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Runtime `PrimeEnv` (`FF.PrimeField`) Algebraic Laws
# ----------------------------------------------------------------------------

# Runtime `Data` witness for a prime `q = 2 + q2`, giving access to `FF.mk_prime_field`
# without comptime `~` template specialization (so `q = 163` never expands `163^2` at typecheck time).
type PrimeEnv is Data:
  MkPE{q2: Nat, hp: N.IsPrime(2n+q2)}

def pe_q2(E: PrimeEnv) -> Nat: MkPE{q2, _} = E; q2
def pe_q(E: PrimeEnv) -> Nat: MkPE{q2, _} = E; 2n+q2
def pe_q0(E: PrimeEnv) -> Nat: MkPE{q2, _} = E; 1n+q2
def pe_field(E: PrimeEnv) -> FF.PrimeField: MkPE{q2, hp} = E; FF.mk_prime_field(2n+q2, hp)

def pe_q0_succ(+E: PrimeEnv) -> {1n+pe_q0(E) == pe_q(E) : Nat}:
  match E:
    case MkPE{_, _}: {==}

def pe_field_q(+E: PrimeEnv) -> {FF.PrimeField.q(pe_field(E)) == pe_q(E) : Nat}:
  match E:
    case MkPE{_, _}: {==}

def pe_q_ge2(+E: PrimeEnv) -> N.NatLe(2n, pe_q(E)):
  match E:
    case MkPE{+q2, _}: B.ExIntro{q2, {==}}

def pe_q_ge1(+E: PrimeEnv) -> N.NatLe(1n, pe_q(E)):
  match E:
    case MkPE{+q2, _}: B.ExIntro{1n+q2, {==}}

def pe_zero_lt(+E: PrimeEnv) -> N.NatLt(0n, pe_q(E)):
  match E:
    case MkPE{+q2, _}: B.ExIntro{1n+q2, {==}}

def pe_one_lt(+E: PrimeEnv) -> N.NatLt(1n, pe_q(E)):
  match E:
    case MkPE{+q2, _}: B.ExIntro{q2, {==}}

def pe_qsq_ge1(+q: Nat, hq: N.NatLe(1n, q)) -> N.NatLe(1n, N.nat_mul(q, q)):
  match q hq:
    case 0n B.ExIntro{+d, hd}: B.Empty.elim(N.NatLe(1n, 0n), N.nat_succ_ne_zero(d, hd))
    case 1n+q1 _: B.ExIntro{Nat.add(q1, N.nat_mul(q1, 1n+q1)), {==}}

def pe_add(+E: PrimeEnv, +a: Nat, +b: Nat) -> Nat: FF.PrimeField.fadd(pe_field(E), a, b)
def pe_neg(+E: PrimeEnv, +a: Nat) -> Nat: FF.PrimeField.fneg(pe_field(E), a)
def pe_mul(+E: PrimeEnv, +a: Nat, +b: Nat) -> Nat: FF.PrimeField.fmul(pe_field(E), a, b)
def pe_inv(+E: PrimeEnv, +a: Nat) -> Nat: FF.PrimeField.finv(pe_field(E), a)

def pe_add_lt(+E: PrimeEnv, +a: Nat, +b: Nat, ha: N.NatLt(a, pe_q(E)), hb: N.NatLt(b, pe_q(E))) -> N.NatLt(pe_add(E, a, b), pe_q(E)):
  match E ha hb:
    case MkPE{+q2, +hp} ha0 hb0: FF.PrimeField.fadd_lt(FF.mk_prime_field(2n+q2, hp), a, b, ha0, hb0)

def pe_neg_lt(+E: PrimeEnv, +a: Nat, ha: N.NatLt(a, pe_q(E))) -> N.NatLt(pe_neg(E, a), pe_q(E)):
  match E ha:
    case MkPE{+q2, +hp} ha0: FF.PrimeField.fneg_lt(FF.mk_prime_field(2n+q2, hp), a, ha0)

def pe_mul_lt(+E: PrimeEnv, +a: Nat, +b: Nat, ha: N.NatLt(a, pe_q(E)), hb: N.NatLt(b, pe_q(E))) -> N.NatLt(pe_mul(E, a, b), pe_q(E)):
  match E ha hb:
    case MkPE{+q2, +hp} ha0 hb0: FF.PrimeField.fmul_lt(FF.mk_prime_field(2n+q2, hp), a, b, ha0, hb0)

def pe_inv_lt(+E: PrimeEnv, +a: Nat, ha: N.NatLt(a, pe_q(E))) -> N.NatLt(pe_inv(E, a), pe_q(E)):
  match E ha:
    case MkPE{+q2, +hp} ha0: FF.PrimeField.finv_lt(FF.mk_prime_field(2n+q2, hp), a, ha0)

def pe_add_comm(+E: PrimeEnv, +a: Nat, +b: Nat, ha: N.NatLt(a, pe_q(E)), hb: N.NatLt(b, pe_q(E))) -> {pe_add(E, a, b) == pe_add(E, b, a) : Nat}:
  match E ha hb:
    case MkPE{+q2, +hp} ha0 hb0: FF.PrimeField.fadd_comm(FF.mk_prime_field(2n+q2, hp), a, b, ha0, hb0)

def pe_add_assoc(+E: PrimeEnv, +a: Nat, +b: Nat, +c: Nat, ha: N.NatLt(a, pe_q(E)), hb: N.NatLt(b, pe_q(E)), hc: N.NatLt(c, pe_q(E))) ->
  {pe_add(E, pe_add(E, a, b), c) == pe_add(E, a, pe_add(E, b, c)) : Nat}:
  match E ha hb hc:
    case MkPE{+q2, +hp} ha0 hb0 hc0: FF.PrimeField.fadd_assoc(FF.mk_prime_field(2n+q2, hp), a, b, c, ha0, hb0, hc0)

def pe_add_zero_l(+E: PrimeEnv, +a: Nat, ha: N.NatLt(a, pe_q(E))) -> {pe_add(E, 0n, a) == a : Nat}:
  match E ha:
    case MkPE{+q2, +hp} ha0: FF.PrimeField.fadd_zero_l(FF.mk_prime_field(2n+q2, hp), a, ha0)

def pe_add_neg_r(+E: PrimeEnv, +a: Nat, ha: N.NatLt(a, pe_q(E))) -> {pe_add(E, a, pe_neg(E, a)) == 0n : Nat}:
  match E ha:
    case MkPE{+q2, +hp} ha0: FF.PrimeField.fadd_neg_r(FF.mk_prime_field(2n+q2, hp), a, ha0)

def pe_mul_comm(+E: PrimeEnv, +a: Nat, +b: Nat, ha: N.NatLt(a, pe_q(E)), hb: N.NatLt(b, pe_q(E))) -> {pe_mul(E, a, b) == pe_mul(E, b, a) : Nat}:
  match E ha hb:
    case MkPE{+q2, +hp} ha0 hb0: FF.PrimeField.fmul_comm(FF.mk_prime_field(2n+q2, hp), a, b, ha0, hb0)

def pe_mul_assoc(+E: PrimeEnv, +a: Nat, +b: Nat, +c: Nat, ha: N.NatLt(a, pe_q(E)), hb: N.NatLt(b, pe_q(E)), hc: N.NatLt(c, pe_q(E))) ->
  {pe_mul(E, pe_mul(E, a, b), c) == pe_mul(E, a, pe_mul(E, b, c)) : Nat}:
  match E ha hb hc:
    case MkPE{+q2, +hp} ha0 hb0 hc0: FF.PrimeField.fmul_assoc(FF.mk_prime_field(2n+q2, hp), a, b, c, ha0, hb0, hc0)

def pe_mul_one_l(+E: PrimeEnv, +a: Nat, ha: N.NatLt(a, pe_q(E))) -> {pe_mul(E, 1n, a) == a : Nat}:
  match E ha:
    case MkPE{+q2, +hp} ha0: FF.PrimeField.fmul_one_l(FF.mk_prime_field(2n+q2, hp), a, ha0)

def pe_mul_distrib_l(+E: PrimeEnv, +a: Nat, +b: Nat, +c: Nat, ha: N.NatLt(a, pe_q(E)), hb: N.NatLt(b, pe_q(E)), hc: N.NatLt(c, pe_q(E))) ->
  {pe_mul(E, a, pe_add(E, b, c)) == pe_add(E, pe_mul(E, a, b), pe_mul(E, a, c)) : Nat}:
  match E ha hb hc:
    case MkPE{+q2, +hp} ha0 hb0 hc0: FF.PrimeField.fmul_distrib_l(FF.mk_prime_field(2n+q2, hp), a, b, c, ha0, hb0, hc0)

def pe_mul_inv_r(+E: PrimeEnv, +a: Nat, ha1: N.NatLe(1n, a), ha: N.NatLt(a, pe_q(E))) -> {pe_mul(E, a, pe_inv(E, a)) == 1n : Nat}:
  match E ha:
    case MkPE{+q2, +hp} ha0: FF.PrimeField.fmul_inv_r(FF.mk_prime_field(2n+q2, hp), a, ha1, ha0)

# Derived field laws
def pf_add_zero_r(+E: PrimeEnv, +a: Nat, +ha: N.NatLt(a, pe_q(E))) -> {pe_add(E, a, 0n) == a : Nat}:
  Equal.trans(Nat, pe_add(E, a, 0n), pe_add(E, 0n, a), a,
    pe_add_comm(E, a, 0n, ha, pe_zero_lt(E)), pe_add_zero_l(E, a, ha))

def pf_add_neg_l(+E: PrimeEnv, +a: Nat, +ha: N.NatLt(a, pe_q(E))) -> {pe_add(E, pe_neg(E, a), a) == 0n : Nat}:
  Equal.trans(Nat, pe_add(E, pe_neg(E, a), a), pe_add(E, a, pe_neg(E, a)), 0n,
    pe_add_comm(E, pe_neg(E, a), a, pe_neg_lt(E, a, ha), ha), pe_add_neg_r(E, a, ha))

def pf_neg_unique(+E: PrimeEnv, +a: Nat, +b: Nat, +ha: N.NatLt(a, pe_q(E)), +hb: N.NatLt(b, pe_q(E)),
  h: {pe_add(E, a, b) == 0n : Nat}) -> {pe_neg(E, a) == b : Nat}:
  +na = pe_neg(E, a); +hna = pe_neg_lt(E, a, ha)
  Equal.trans(Nat, na, pe_add(E, na, 0n), b,
    Equal.sym(Nat, pe_add(E, na, 0n), na, pf_add_zero_r(E, na, hna)),
    Equal.trans(Nat, pe_add(E, na, 0n), pe_add(E, na, pe_add(E, a, b)), b,
      Equal.cong(Nat, Nat, t => pe_add(E, na, t), 0n, pe_add(E, a, b), Equal.sym(Nat, pe_add(E, a, b), 0n, h)),
      Equal.trans(Nat, pe_add(E, na, pe_add(E, a, b)), pe_add(E, pe_add(E, na, a), b), b,
        Equal.sym(Nat, pe_add(E, pe_add(E, na, a), b), pe_add(E, na, pe_add(E, a, b)),
          pe_add_assoc(E, na, a, b, hna, ha, hb)),
        Equal.trans(Nat, pe_add(E, pe_add(E, na, a), b), pe_add(E, 0n, b), b,
          Equal.cong(Nat, Nat, t => pe_add(E, t, b), pe_add(E, na, a), 0n, pf_add_neg_l(E, a, ha)),
          pe_add_zero_l(E, b, hb)))))

def pf_neg_neg(+E: PrimeEnv, +a: Nat, +ha: N.NatLt(a, pe_q(E))) -> {pe_neg(E, pe_neg(E, a)) == a : Nat}:
  pf_neg_unique(E, pe_neg(E, a), a, pe_neg_lt(E, a, ha), ha, pf_add_neg_l(E, a, ha))

def pf_neg_invol(+E: PrimeEnv, +a: Nat, +b: Nat, +ha: N.NatLt(a, pe_q(E)), +hb: N.NatLt(b, pe_q(E))) ->
  {pe_neg(E, pe_add(E, a, pe_neg(E, pe_add(E, a, b)))) == b : Nat}:
  +ab = pe_add(E, a, b); +hab = pe_add_lt(E, a, b, ha, hb)
  +nab = pe_neg(E, ab); +hnab = pe_neg_lt(E, ab, hab)
  +hsum = Equal.trans(Nat, pe_add(E, pe_add(E, a, nab), b), pe_add(E, pe_add(E, b, a), nab), 0n,
    Equal.trans(Nat, pe_add(E, pe_add(E, a, nab), b), pe_add(E, b, pe_add(E, a, nab)), pe_add(E, pe_add(E, b, a), nab),
      pe_add_comm(E, pe_add(E, a, nab), b, pe_add_lt(E, a, nab, ha, hnab), hb),
      Equal.sym(Nat, pe_add(E, pe_add(E, b, a), nab), pe_add(E, b, pe_add(E, a, nab)),
        pe_add_assoc(E, b, a, nab, hb, ha, hnab))),
    Equal.trans(Nat, pe_add(E, pe_add(E, b, a), nab), pe_add(E, ab, nab), 0n,
      Equal.cong(Nat, Nat, t => pe_add(E, t, nab), pe_add(E, b, a), ab, pe_add_comm(E, b, a, hb, ha)),
      pe_add_neg_r(E, ab, hab)))
  pf_neg_unique(E, pe_add(E, a, nab), b, pe_add_lt(E, a, nab, ha, hnab), hb, hsum)

def pf_add4(+E: PrimeEnv, +a: Nat, +b: Nat, +c: Nat, +d: Nat,
  +ha: N.NatLt(a, pe_q(E)), +hb: N.NatLt(b, pe_q(E)), +hc: N.NatLt(c, pe_q(E)), +hd: N.NatLt(d, pe_q(E))) ->
  {pe_add(E, pe_add(E, a, b), pe_add(E, c, d)) == pe_add(E, pe_add(E, a, c), pe_add(E, b, d)) : Nat}:
  +hcd = pe_add_lt(E, c, d, hc, hd)
  +h1 = pe_add_assoc(E, a, b, pe_add(E, c, d), ha, hb, hcd)
  +h2 = Equal.cong(Nat, Nat, t => pe_add(E, a, t),
    pe_add(E, b, pe_add(E, c, d)), pe_add(E, c, pe_add(E, b, d)),
    Equal.trans(Nat, pe_add(E, b, pe_add(E, c, d)), pe_add(E, pe_add(E, b, c), d), pe_add(E, c, pe_add(E, b, d)),
      Equal.sym(Nat, pe_add(E, pe_add(E, b, c), d), pe_add(E, b, pe_add(E, c, d)), pe_add_assoc(E, b, c, d, hb, hc, hd)),
      Equal.trans(Nat, pe_add(E, pe_add(E, b, c), d), pe_add(E, pe_add(E, c, b), d), pe_add(E, c, pe_add(E, b, d)),
        Equal.cong(Nat, Nat, t => pe_add(E, t, d), pe_add(E, b, c), pe_add(E, c, b), pe_add_comm(E, b, c, hb, hc)),
        pe_add_assoc(E, c, b, d, hc, hb, hd))))
  +h3 = Equal.sym(Nat, pe_add(E, pe_add(E, a, c), pe_add(E, b, d)),
    pe_add(E, a, pe_add(E, c, pe_add(E, b, d))),
    pe_add_assoc(E, a, c, pe_add(E, b, d), ha, hc, pe_add_lt(E, b, d, hb, hd)))
  Equal.trans(Nat, pe_add(E, pe_add(E, a, b), pe_add(E, c, d)),
    pe_add(E, a, pe_add(E, b, pe_add(E, c, d))),
    pe_add(E, pe_add(E, a, c), pe_add(E, b, d)),
    h1, Equal.trans(Nat, pe_add(E, a, pe_add(E, b, pe_add(E, c, d))),
      pe_add(E, a, pe_add(E, c, pe_add(E, b, d))),
      pe_add(E, pe_add(E, a, c), pe_add(E, b, d)), h2, h3))

def pf_neg_add(+E: PrimeEnv, +a: Nat, +b: Nat, +ha: N.NatLt(a, pe_q(E)), +hb: N.NatLt(b, pe_q(E))) ->
  {pe_neg(E, pe_add(E, a, b)) == pe_add(E, pe_neg(E, a), pe_neg(E, b)) : Nat}:
  +na = pe_neg(E, a); +nb = pe_neg(E, b)
  +hna = pe_neg_lt(E, a, ha); +hnb = pe_neg_lt(E, b, hb)
  +hsum = Equal.trans(Nat, pe_add(E, pe_add(E, a, b), pe_add(E, na, nb)),
    pe_add(E, pe_add(E, a, na), pe_add(E, b, nb)), 0n,
    pf_add4(E, a, b, na, nb, ha, hb, hna, hnb),
    Equal.trans(Nat, pe_add(E, pe_add(E, a, na), pe_add(E, b, nb)), pe_add(E, 0n, 0n), 0n,
      Equal.trans(Nat, pe_add(E, pe_add(E, a, na), pe_add(E, b, nb)),
        pe_add(E, 0n, pe_add(E, b, nb)), pe_add(E, 0n, 0n),
        Equal.cong(Nat, Nat, t => pe_add(E, t, pe_add(E, b, nb)), pe_add(E, a, na), 0n, pe_add_neg_r(E, a, ha)),
        Equal.cong(Nat, Nat, t => pe_add(E, 0n, t), pe_add(E, b, nb), 0n, pe_add_neg_r(E, b, hb))),
      pe_add_zero_l(E, 0n, pe_zero_lt(E))))
  pf_neg_unique(E, pe_add(E, a, b), pe_add(E, na, nb),
    pe_add_lt(E, a, b, ha, hb), pe_add_lt(E, na, nb, hna, hnb), hsum)

def pf_mul_zero_r(+E: PrimeEnv, +a: Nat, +ha: N.NatLt(a, pe_q(E))) -> {pe_mul(E, a, 0n) == 0n : Nat}:
  +z = pe_mul(E, a, 0n); +hz = pe_mul_lt(E, a, 0n, ha, pe_zero_lt(E))
  +nz = pe_neg(E, z); +hnz = pe_neg_lt(E, z, hz)
  +hzz = Equal.trans(Nat, z, pe_mul(E, a, pe_add(E, 0n, 0n)), pe_add(E, z, z),
    Equal.cong(Nat, Nat, t => pe_mul(E, a, t), 0n, pe_add(E, 0n, 0n),
      Equal.sym(Nat, pe_add(E, 0n, 0n), 0n, pe_add_zero_l(E, 0n, pe_zero_lt(E)))),
    pe_mul_distrib_l(E, a, 0n, 0n, ha, pe_zero_lt(E), pe_zero_lt(E)))
  Equal.trans(Nat, z, pe_add(E, 0n, z), 0n,
    Equal.sym(Nat, pe_add(E, 0n, z), z, pe_add_zero_l(E, z, hz)),
    Equal.trans(Nat, pe_add(E, 0n, z), pe_add(E, pe_add(E, nz, z), z), 0n,
      Equal.cong(Nat, Nat, t => pe_add(E, t, z), 0n, pe_add(E, nz, z), Equal.sym(Nat, pe_add(E, nz, z), 0n, pf_add_neg_l(E, z, hz))),
      Equal.trans(Nat, pe_add(E, pe_add(E, nz, z), z), pe_add(E, nz, pe_add(E, z, z)), 0n,
        pe_add_assoc(E, nz, z, z, hnz, hz, hz),
        Equal.trans(Nat, pe_add(E, nz, pe_add(E, z, z)), pe_add(E, nz, z), 0n,
          Equal.cong(Nat, Nat, t => pe_add(E, nz, t), pe_add(E, z, z), z, Equal.sym(Nat, z, pe_add(E, z, z), hzz)),
          pf_add_neg_l(E, z, hz)))))

def pf_mul_neg_r(+E: PrimeEnv, +a: Nat, +b: Nat, +ha: N.NatLt(a, pe_q(E)), +hb: N.NatLt(b, pe_q(E))) ->
  {pe_mul(E, a, pe_neg(E, b)) == pe_neg(E, pe_mul(E, a, b)) : Nat}:
  +nb = pe_neg(E, b); +hnb = pe_neg_lt(E, b, hb)
  +hsum = Equal.trans(Nat, pe_add(E, pe_mul(E, a, b), pe_mul(E, a, nb)),
    pe_mul(E, a, pe_add(E, b, nb)), 0n,
    Equal.sym(Nat, pe_mul(E, a, pe_add(E, b, nb)), pe_add(E, pe_mul(E, a, b), pe_mul(E, a, nb)),
      pe_mul_distrib_l(E, a, b, nb, ha, hb, hnb)),
    Equal.trans(Nat, pe_mul(E, a, pe_add(E, b, nb)), pe_mul(E, a, 0n), 0n,
      Equal.cong(Nat, Nat, t => pe_mul(E, a, t), pe_add(E, b, nb), 0n, pe_add_neg_r(E, b, hb)),
      pf_mul_zero_r(E, a, ha)))
  Equal.sym(Nat, pe_neg(E, pe_mul(E, a, b)), pe_mul(E, a, nb),
    pf_neg_unique(E, pe_mul(E, a, b), pe_mul(E, a, nb),
      pe_mul_lt(E, a, b, ha, hb), pe_mul_lt(E, a, nb, ha, hnb), hsum))

def pf_mul_one_r(+E: PrimeEnv, +a: Nat, +ha: N.NatLt(a, pe_q(E))) -> {pe_mul(E, a, 1n) == a : Nat}:
  Equal.trans(Nat, pe_mul(E, a, 1n), pe_mul(E, 1n, a), a,
    pe_mul_comm(E, a, 1n, ha, pe_one_lt(E)), pe_mul_one_l(E, a, ha))

def pf_mul_inv_l(+E: PrimeEnv, +a: Nat, ha1: N.NatLe(1n, a), +ha: N.NatLt(a, pe_q(E))) -> {pe_mul(E, pe_inv(E, a), a) == 1n : Nat}:
  Equal.trans(Nat, pe_mul(E, pe_inv(E, a), a), pe_mul(E, a, pe_inv(E, a)), 1n,
    pe_mul_comm(E, pe_inv(E, a), a, pe_inv_lt(E, a, ha), ha), pe_mul_inv_r(E, a, ha1, ha))

def pf_sub_zero_imp_eq(+E: PrimeEnv, +a: Nat, +b: Nat, +ha: N.NatLt(a, pe_q(E)), +hb: N.NatLt(b, pe_q(E)),
  h: {pe_add(E, a, pe_neg(E, b)) == 0n : Nat}) -> {a == b : Nat}:
  +hna = pf_neg_unique(E, a, pe_neg(E, b), ha, pe_neg_lt(E, b, hb), h)
  Equal.trans(Nat, a, pe_neg(E, pe_neg(E, a)), b,
    Equal.sym(Nat, pe_neg(E, pe_neg(E, a)), a, pf_neg_neg(E, a, ha)),
    Equal.trans(Nat, pe_neg(E, pe_neg(E, a)), pe_neg(E, pe_neg(E, b)), b,
      Equal.cong(Nat, Nat, t => pe_neg(E, t), pe_neg(E, a), pe_neg(E, b), hna),
      pf_neg_neg(E, b, hb)))

def pf_sub_ge1.go(+d: Nat, hnz: B.Not({d == 0n : Nat})) -> N.NatLe(1n, d):
  match d hnz:
    case 0n h0: B.Empty.elim(N.NatLe(1n, 0n), h0({==}))
    case 1n+d1 _: B.ExIntro{d1, {==}}

def pf_sub_ge1(+E: PrimeEnv, +a: Nat, +b: Nat, +ha: N.NatLt(a, pe_q(E)), +hb: N.NatLt(b, pe_q(E)),
  hne: B.Not({a == b : Nat})) -> N.NatLe(1n, pe_add(E, a, pe_neg(E, b))):
  pf_sub_ge1.go(pe_add(E, a, pe_neg(E, b)), h0 => hne(pf_sub_zero_imp_eq(E, a, b, ha, hb, h0)))

def pf_target(+E: PrimeEnv, +x1: Nat, +x2: Nat, +y1: Nat) -> Nat:
  pe_neg(E, pe_add(E, pe_mul(E, x1, y1), x2))

def pf_target_lt(+E: PrimeEnv, +x1: Nat, +x2: Nat, +y1: Nat,
  +hx1: N.NatLt(x1, pe_q(E)), +hx2: N.NatLt(x2, pe_q(E)), +hy1: N.NatLt(y1, pe_q(E))) ->
  N.NatLt(pf_target(E, x1, x2, y1), pe_q(E)):
  pe_neg_lt(E, pe_add(E, pe_mul(E, x1, y1), x2),
    pe_add_lt(E, pe_mul(E, x1, y1), x2, pe_mul_lt(E, x1, y1, hx1, hy1), hx2))

def pf_target_invol(+E: PrimeEnv, +x1: Nat, +x2: Nat, +y1: Nat,
  +hx1: N.NatLt(x1, pe_q(E)), +hx2: N.NatLt(x2, pe_q(E)), +hy1: N.NatLt(y1, pe_q(E))) ->
  {pf_target(E, x1, pf_target(E, x1, x2, y1), y1) == x2 : Nat}:
  pf_neg_invol(E, pe_mul(E, x1, y1), x2, pe_mul_lt(E, x1, y1, hx1, hy1), hx2)

def pf_target_rot_invol(+E: PrimeEnv, +x1: Nat, +x2: Nat, +i: Nat,
  +hx1: N.NatLt(x1, pe_q(E)), +hx2: N.NatLt(x2, pe_q(E)), +hi: N.NatLt(i, pe_q(E))) ->
  {pf_target(E, i, pf_target(E, x1, x2, i), x1) == x2 : Nat}:
  +t = pf_target(E, x1, x2, i)
  Equal.trans(Nat, pe_neg(E, pe_add(E, pe_mul(E, i, x1), t)),
    pe_neg(E, pe_add(E, pe_mul(E, x1, i), t)), x2,
    Equal.cong(Nat, Nat, s => pe_neg(E, pe_add(E, s, t)), pe_mul(E, i, x1), pe_mul(E, x1, i),
      pe_mul_comm(E, i, x1, hi, hx1)),
    pf_target_invol(E, x1, x2, i, hx1, hx2, hi))

# ----------------------------------------------------------------------------
# 2. Base-q Indexing, Affine Rotation Map & `affine_rot_graph`
# ----------------------------------------------------------------------------

def idx2(+q: Nat, +a: Nat, +b: Nat) -> Nat:
  Nat.add(N.nat_mul(a, q), b)

def idx2_lt(+a: Nat, +q: Nat, +x: Nat, +y: Nat, hx: N.NatLt(x, a), hy: N.NatLt(y, q)) -> N.NatLt(idx2(q, x, y), N.nat_mul(a, q)):
  match hx hy:
    case B.ExIntro{+dx, ex} B.ExIntro{+dy, ey}:
      +h1 = Equal.trans(Nat, 1n+Nat.add(Nat.add(N.nat_mul(x, q), y), Nat.add(dy, N.nat_mul(dx, q))),
        Nat.add(N.nat_mul(x, q), Nat.add(1n+Nat.add(y, dy), N.nat_mul(dx, q))), N.nat_mul(a, q),
        Equal.trans(Nat, 1n+Nat.add(Nat.add(N.nat_mul(x, q), y), Nat.add(dy, N.nat_mul(dx, q))),
          1n+Nat.add(N.nat_mul(x, q), Nat.add(y, Nat.add(dy, N.nat_mul(dx, q)))),
          Nat.add(N.nat_mul(x, q), Nat.add(1n+Nat.add(y, dy), N.nat_mul(dx, q))),
          Equal.cong(Nat, Nat, t => 1n+t, Nat.add(Nat.add(N.nat_mul(x, q), y), Nat.add(dy, N.nat_mul(dx, q))),
            Nat.add(N.nat_mul(x, q), Nat.add(y, Nat.add(dy, N.nat_mul(dx, q)))), N.nat_add_assoc(N.nat_mul(x, q), y, Nat.add(dy, N.nat_mul(dx, q)))),
          Equal.trans(Nat, 1n+Nat.add(N.nat_mul(x, q), Nat.add(y, Nat.add(dy, N.nat_mul(dx, q)))),
            Nat.add(N.nat_mul(x, q), 1n+Nat.add(y, Nat.add(dy, N.nat_mul(dx, q)))),
            Nat.add(N.nat_mul(x, q), Nat.add(1n+Nat.add(y, dy), N.nat_mul(dx, q))),
            Equal.sym(Nat, Nat.add(N.nat_mul(x, q), 1n+Nat.add(y, Nat.add(dy, N.nat_mul(dx, q)))),
              1n+Nat.add(N.nat_mul(x, q), Nat.add(y, Nat.add(dy, N.nat_mul(dx, q)))),
              N.nat_add_succ_r(N.nat_mul(x, q), Nat.add(y, Nat.add(dy, N.nat_mul(dx, q))))),
            Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(x, q), 1n+t), Nat.add(y, Nat.add(dy, N.nat_mul(dx, q))),
              Nat.add(Nat.add(y, dy), N.nat_mul(dx, q)),
              Equal.sym(Nat, Nat.add(Nat.add(y, dy), N.nat_mul(dx, q)), Nat.add(y, Nat.add(dy, N.nat_mul(dx, q))), N.nat_add_assoc(y, dy, N.nat_mul(dx, q)))))),
        Equal.trans(Nat, Nat.add(N.nat_mul(x, q), Nat.add(1n+Nat.add(y, dy), N.nat_mul(dx, q))),
          Nat.add(N.nat_mul(x, q), Nat.add(q, N.nat_mul(dx, q))), N.nat_mul(a, q),
          Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(x, q), Nat.add(t, N.nat_mul(dx, q))), 1n+Nat.add(y, dy), q, ey),
          Equal.trans(Nat, Nat.add(N.nat_mul(x, q), Nat.add(q, N.nat_mul(dx, q))), N.nat_mul(Nat.add(x, 1n+dx), q), N.nat_mul(a, q),
            Equal.sym(Nat, N.nat_mul(Nat.add(x, 1n+dx), q), Nat.add(N.nat_mul(x, q), Nat.add(q, N.nat_mul(dx, q))), N.nat_mul_add_r(x, 1n+dx, q)),
            Equal.cong(Nat, Nat, t => N.nat_mul(t, q), Nat.add(x, 1n+dx), a,
              Equal.trans(Nat, Nat.add(x, 1n+dx), 1n+Nat.add(x, dx), a, N.nat_add_succ_r(x, dx), ex)))))
      B.ExIntro{Nat.add(dy, N.nat_mul(dx, q)), h1}

def div_q_lt.cmp(+q0: Nat, +a: Nat, +k: Nat, hk: N.NatLt(k, N.nat_mul(a, 1n+q0)),
  cmp: B.POr<&2, &2, N.NatLt(FF.nat_div_q(q0, k), a), N.NatLe(a, FF.nat_div_q(q0, k))>) -> N.NatLt(FF.nat_div_q(q0, k), a):
  match cmp:
    case B.OrL{hlt}: hlt
    case B.OrR{B.ExIntro{+d, hd}}:
      +q = {1n+q0 : Nat}; +dk = FF.nat_div_q(q0, k); +rk = FF.nat_rem(q0, k)
      +hle = {B.ExIntro{Nat.add(N.nat_mul(d, q), rk),
        Equal.trans(Nat, Nat.add(N.nat_mul(a, q), Nat.add(N.nat_mul(d, q), rk)), Nat.add(Nat.add(N.nat_mul(a, q), N.nat_mul(d, q)), rk), k,
          Equal.sym(Nat, Nat.add(Nat.add(N.nat_mul(a, q), N.nat_mul(d, q)), rk), Nat.add(N.nat_mul(a, q), Nat.add(N.nat_mul(d, q), rk)),
            N.nat_add_assoc(N.nat_mul(a, q), N.nat_mul(d, q), rk)),
          Equal.trans(Nat, Nat.add(Nat.add(N.nat_mul(a, q), N.nat_mul(d, q)), rk), Nat.add(N.nat_mul(q, dk), rk), k,
            Equal.cong(Nat, Nat, t => Nat.add(t, rk), Nat.add(N.nat_mul(a, q), N.nat_mul(d, q)), N.nat_mul(q, dk),
              Equal.trans(Nat, Nat.add(N.nat_mul(a, q), N.nat_mul(d, q)), N.nat_mul(Nat.add(a, d), q), N.nat_mul(q, dk),
                Equal.sym(Nat, N.nat_mul(Nat.add(a, d), q), Nat.add(N.nat_mul(a, q), N.nat_mul(d, q)), N.nat_mul_add_r(a, d, q)),
                Equal.trans(Nat, N.nat_mul(Nat.add(a, d), q), N.nat_mul(dk, q), N.nat_mul(q, dk),
                  Equal.cong(Nat, Nat, t => N.nat_mul(t, q), Nat.add(a, d), dk, hd), N.nat_mul_comm(dk, q)))),
            FF.nat_div_rem_eq(q0, k)))} : N.NatLe(N.nat_mul(a, q), k)}
      B.Empty.elim(N.NatLt(dk, a), N.nat_lt_not_le(k, N.nat_mul(a, q), hk, hle))

def div_q_lt(+q0: Nat, +a: Nat, +k: Nat, hk: N.NatLt(k, N.nat_mul(a, 1n+q0))) -> N.NatLt(FF.nat_div_q(q0, k), a):
  div_q_lt.cmp(q0, a, k, hk, FF.nat_lt_or_le(FF.nat_div_q(q0, k), a))

def idx2_div_rem(+q0: Nat, +x: Nat, +y: Nat, hy: N.NatLt(y, 1n+q0)) ->
  B.PAnd<&2, &2, {FF.nat_div_q(q0, idx2(1n+q0, x, y)) == x : Nat}, {FF.nat_rem(q0, idx2(1n+q0, x, y)) == y : Nat}>:
  +q = {1n+q0 : Nat}; +k = idx2(q, x, y)
  FF.div_rem_unique(q0, FF.nat_div_q(q0, k), FF.nat_rem(q0, k), x, y, FF.nat_rem_lt(q0, k), hy,
    Equal.trans(Nat, Nat.add(N.nat_mul(q, FF.nat_div_q(q0, k)), FF.nat_rem(q0, k)), k, Nat.add(N.nat_mul(q, x), y),
      FF.nat_div_rem_eq(q0, k), Equal.cong(Nat, Nat, t => Nat.add(t, y), N.nat_mul(x, q), N.nat_mul(q, x), N.nat_mul_comm(x, q))))

def idx2_reconstruct(+q0: Nat, +k: Nat) -> {idx2(1n+q0, FF.nat_div_q(q0, k), FF.nat_rem(q0, k)) == k : Nat}:
  +q = {1n+q0 : Nat}
  Equal.trans(Nat, Nat.add(N.nat_mul(FF.nat_div_q(q0, k), q), FF.nat_rem(q0, k)), Nat.add(N.nat_mul(q, FF.nat_div_q(q0, k)), FF.nat_rem(q0, k)), k,
    Equal.cong(Nat, Nat, t => Nat.add(t, FF.nat_rem(q0, k)), N.nat_mul(FF.nat_div_q(q0, k), q), N.nat_mul(q, FF.nat_div_q(q0, k)),
      N.nat_mul_comm(FF.nat_div_q(q0, k), q)), FF.nat_div_rem_eq(q0, k))

# Affine rotation map on `0 .. q^3 - 1`: `rot((x1, x2), i) = ((i, -(x1*i + x2)), x1)`
def affine_rot(+E: PrimeEnv, +k: Nat) -> Nat:
  +q = pe_q(E); +q0 = pe_q0(E)
  +v = FF.nat_div_q(q0, k); +i = FF.nat_rem(q0, k)
  +x1 = FF.nat_div_q(q0, v); +x2 = FF.nat_rem(q0, v)
  idx2(q, idx2(q, i, pf_target(E, x1, x2, i)), x1)

def affine_rot_triple(+E: PrimeEnv, +x1: Nat, +x2: Nat, +i: Nat,
  +hx1: N.NatLt(x1, pe_q(E)), +hx2: N.NatLt(x2, pe_q(E)), +hi: N.NatLt(i, pe_q(E))) ->
  {affine_rot(E, idx2(pe_q(E), idx2(pe_q(E), x1, x2), i)) ==
   idx2(pe_q(E), idx2(pe_q(E), i, pf_target(E, x1, x2, i)), x1) : Nat}:
  +q = pe_q(E); +q0 = pe_q0(E); +hq0 = pe_q0_succ(E)
  +v0 = idx2(q, x1, x2); +k = idx2(q, v0, i)
  +hi0 = B.Eq.subst(Nat, t => N.NatLt(i, t), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0), hi)
  +hx20 = B.Eq.subst(Nat, t => N.NatLt(x2, t), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0), hx2)
  +hk_eq = Equal.cong(Nat, Nat, t => idx2(t, v0, i), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0))
  +hvi = idx2_div_rem(q0, v0, i, hi0)
  +hv_eq = Equal.trans(Nat, FF.nat_div_q(q0, k), FF.nat_div_q(q0, idx2(1n+q0, v0, i)), v0,
    Equal.cong(Nat, Nat, t => FF.nat_div_q(q0, t), k, idx2(1n+q0, v0, i), hk_eq),
    B.PAnd.fst(&2, &2, {FF.nat_div_q(q0, idx2(1n+q0, v0, i)) == v0 : Nat}, {FF.nat_rem(q0, idx2(1n+q0, v0, i)) == i : Nat}, hvi))
  +hi_eq = Equal.trans(Nat, FF.nat_rem(q0, k), FF.nat_rem(q0, idx2(1n+q0, v0, i)), i,
    Equal.cong(Nat, Nat, t => FF.nat_rem(q0, t), k, idx2(1n+q0, v0, i), hk_eq),
    B.PAnd.snd(&2, &2, {FF.nat_div_q(q0, idx2(1n+q0, v0, i)) == v0 : Nat}, {FF.nat_rem(q0, idx2(1n+q0, v0, i)) == i : Nat}, hvi))
  +hv0_eq = Equal.cong(Nat, Nat, t => idx2(t, x1, x2), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0))
  +hx12 = idx2_div_rem(q0, x1, x2, hx20)
  +hx1_eq = Equal.trans(Nat, FF.nat_div_q(q0, FF.nat_div_q(q0, k)), FF.nat_div_q(q0, idx2(1n+q0, x1, x2)), x1,
    Equal.cong(Nat, Nat, t => FF.nat_div_q(q0, t), FF.nat_div_q(q0, k), idx2(1n+q0, x1, x2), Equal.trans(Nat, FF.nat_div_q(q0, k), v0, idx2(1n+q0, x1, x2), hv_eq, hv0_eq)),
    B.PAnd.fst(&2, &2, {FF.nat_div_q(q0, idx2(1n+q0, x1, x2)) == x1 : Nat}, {FF.nat_rem(q0, idx2(1n+q0, x1, x2)) == x2 : Nat}, hx12))
  +hx2_eq = Equal.trans(Nat, FF.nat_rem(q0, FF.nat_div_q(q0, k)), FF.nat_rem(q0, idx2(1n+q0, x1, x2)), x2,
    Equal.cong(Nat, Nat, t => FF.nat_rem(q0, t), FF.nat_div_q(q0, k), idx2(1n+q0, x1, x2), Equal.trans(Nat, FF.nat_div_q(q0, k), v0, idx2(1n+q0, x1, x2), hv_eq, hv0_eq)),
    B.PAnd.snd(&2, &2, {FF.nat_div_q(q0, idx2(1n+q0, x1, x2)) == x1 : Nat}, {FF.nat_rem(q0, idx2(1n+q0, x1, x2)) == x2 : Nat}, hx12))
  +t1 = FF.nat_div_q(q0, FF.nat_div_q(q0, k)); +t2 = FF.nat_rem(q0, FF.nat_div_q(q0, k)); +ti = FF.nat_rem(q0, k)
  Equal.trans(Nat, idx2(q, idx2(q, ti, pf_target(E, t1, t2, ti)), t1),
    idx2(q, idx2(q, i, pf_target(E, t1, t2, i)), t1),
    idx2(q, idx2(q, i, pf_target(E, x1, x2, i)), x1),
    Equal.cong(Nat, Nat, s => idx2(q, idx2(q, s, pf_target(E, t1, t2, s)), t1), ti, i, hi_eq),
    Equal.trans(Nat, idx2(q, idx2(q, i, pf_target(E, t1, t2, i)), t1),
      idx2(q, idx2(q, i, pf_target(E, x1, t2, i)), x1),
      idx2(q, idx2(q, i, pf_target(E, x1, x2, i)), x1),
      Equal.cong(Nat, Nat, s => idx2(q, idx2(q, i, pf_target(E, s, t2, i)), s), t1, x1, hx1_eq),
      Equal.cong(Nat, Nat, s => idx2(q, idx2(q, i, pf_target(E, x1, s, i)), x1), t2, x2, hx2_eq)))

def affine_rot_lt(+E: PrimeEnv, +k: Nat, hk: N.NatLt(k, N.nat_mul(N.nat_mul(pe_q(E), pe_q(E)), pe_q(E)))) ->
  N.NatLt(affine_rot(E, k), N.nat_mul(N.nat_mul(pe_q(E), pe_q(E)), pe_q(E))):
  +q = pe_q(E); +q0 = pe_q0(E); +hq0 = pe_q0_succ(E)
  +v = FF.nat_div_q(q0, k); +i = FF.nat_rem(q0, k)
  +x1 = FF.nat_div_q(q0, v); +x2 = FF.nat_rem(q0, v)
  +hk0 = B.Eq.subst(Nat, t => N.NatLt(k, N.nat_mul(N.nat_mul(q, q), t)), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0), hk)
  +hv_lt = div_q_lt(q0, N.nat_mul(q, q), k, hk0)
  +hv_lt0 = B.Eq.subst(Nat, t => N.NatLt(v, N.nat_mul(q, t)), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0), hv_lt)
  +hx1 = div_q_lt(q0, q, v, hv_lt0)
  +hx2 = B.Eq.subst(Nat, t => N.NatLt(x2, t), 1n+q0, q, hq0, FF.nat_rem_lt(q0, v))
  +hi = B.Eq.subst(Nat, t => N.NatLt(i, t), 1n+q0, q, hq0, FF.nat_rem_lt(q0, k))
  idx2_lt(N.nat_mul(q, q), q, idx2(q, i, pf_target(E, x1, x2, i)), x1,
    idx2_lt(q, q, i, pf_target(E, x1, x2, i), hi, pf_target_lt(E, x1, x2, i, hx1, hx2, hi)), hx1)

def affine_rot_invol(+E: PrimeEnv, +k: Nat, hk: N.NatLt(k, N.nat_mul(N.nat_mul(pe_q(E), pe_q(E)), pe_q(E)))) ->
  {affine_rot(E, affine_rot(E, k)) == k : Nat}:
  +q = pe_q(E); +q0 = pe_q0(E); +hq0 = pe_q0_succ(E)
  +v = FF.nat_div_q(q0, k); +i = FF.nat_rem(q0, k)
  +x1 = FF.nat_div_q(q0, v); +x2 = FF.nat_rem(q0, v)
  +hk0 = B.Eq.subst(Nat, t => N.NatLt(k, N.nat_mul(N.nat_mul(q, q), t)), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0), hk)
  +hv_lt = div_q_lt(q0, N.nat_mul(q, q), k, hk0)
  +hv_lt0 = B.Eq.subst(Nat, t => N.NatLt(v, N.nat_mul(q, t)), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0), hv_lt)
  +hx1 = div_q_lt(q0, q, v, hv_lt0)
  +hx2 = B.Eq.subst(Nat, t => N.NatLt(x2, t), 1n+q0, q, hq0, FF.nat_rem_lt(q0, v))
  +hi = B.Eq.subst(Nat, t => N.NatLt(i, t), 1n+q0, q, hq0, FF.nat_rem_lt(q0, k))
  +ht = pf_target_lt(E, x1, x2, i, hx1, hx2, hi)
  +hv_rec = Equal.trans(Nat, idx2(q, x1, x2), idx2(1n+q0, x1, x2), v,
    Equal.cong(Nat, Nat, t => idx2(t, x1, x2), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0)), idx2_reconstruct(q0, v))
  +hk_rec = Equal.trans(Nat, idx2(q, idx2(q, x1, x2), i), idx2(1n+q0, v, i), k,
    Equal.trans(Nat, idx2(q, idx2(q, x1, x2), i), idx2(1n+q0, idx2(q, x1, x2), i), idx2(1n+q0, v, i),
      Equal.cong(Nat, Nat, t => idx2(t, idx2(q, x1, x2), i), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0)),
      Equal.cong(Nat, Nat, t => idx2(1n+q0, t, i), idx2(q, x1, x2), v, hv_rec)),
    idx2_reconstruct(q0, k))
  Equal.trans(Nat, affine_rot(E, affine_rot(E, k)),
    idx2(q, idx2(q, x1, pf_target(E, i, pf_target(E, x1, x2, i), x1)), i), k,
    affine_rot_triple(E, i, pf_target(E, x1, x2, i), x1, hi, ht, hx1),
    Equal.trans(Nat, idx2(q, idx2(q, x1, pf_target(E, i, pf_target(E, x1, x2, i), x1)), i), idx2(q, idx2(q, x1, x2), i), k,
      Equal.cong(Nat, Nat, t => idx2(q, idx2(q, x1, t), i), pf_target(E, i, pf_target(E, x1, x2, i), x1), x2,
        pf_target_rot_invol(E, x1, x2, i, hx1, hx2, hi)), hk_rec))

# Entrywise extensionality (`qvec_eq_of_at`, `mat_eq_of_at`) & `qdot_basis`
def vec_drop_succ(+i: Nat, +v: Vec.QVec()) -> {RM.vec_drop(1n+i, v) == Vec.qvec_tail(RM.vec_drop(i, v)) : Vec.QVec()}:
  match i v:
    case 0n Nil{}: {==}
    case 0n Con{_, _}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+i1 Con{_, +t}: vec_drop_succ(i1, t)

def qvec_head_drop(+i: Nat, +v: Vec.QVec()) -> {Vec.qvec_head(RM.vec_drop(i, v)) == Vec.qvec_at(v, i) : B.Q}:
  match i v:
    case 0n Nil{}: {==}
    case 0n Con{_, _}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+i1 Con{_, +t}: qvec_head_drop(i1, t)

def qvec_eq_of_at.go(~Env: Data, ~mkN: @+e: Env -> Nat, ~mkU: @+e: Env -> Vec.QVec(), ~mkV: @+e: Env -> Vec.QVec(),
  ~hat: @+e: Env -> @+j: Nat -> N.NatLt(j, mkN(e)) -> B.Q.eq(Vec.qvec_at(mkU(e), j), Vec.qvec_at(mkV(e), j)),
  +e: Env, +rem: Nat, +off: Nat, +u: Vec.QVec(), +v: Vec.QVec(),
  hu: {RM.vec_len(u) == rem : Nat}, hv: {RM.vec_len(v) == rem : Nat},
  hoff: {Nat.add(off, rem) == mkN(e) : Nat},
  hdu: {RM.vec_drop(off, mkU(e)) == u : Vec.QVec()}, hdv: {RM.vec_drop(off, mkV(e)) == v : Vec.QVec()}) -> Vec.qvec_eq(u, v):
  match rem u v hu hv hoff hdu hdv:
    case 0n Nil{} Nil{} _ _ _ _ _: Unit{}
    case 0n Con{_, xs} _ h0 _ _ _ _: B.Empty.elim(Vec.qvec_eq(u, v), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 0n _ Con{_, ys} _ h0 _ _ _: B.Empty.elim(Vec.qvec_eq(u, v), N.nat_succ_ne_zero(RM.vec_len(ys), h0))
    case 1n+r1 Nil{} _ h0 _ _ _ _: B.Empty.elim(Vec.qvec_eq(Nil{}, v), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 _ Nil{} _ h0 _ _ _: B.Empty.elim(Vec.qvec_eq(u, Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+x, +xs} Con{+y, +ys} h1 h2 +ho +hu0 +hv0:
      +u0 = mkU(e); +v0 = mkV(e); +n0 = mkN(e)
      +hlt = {B.ExIntro{r1, Equal.trans(Nat, 1n+Nat.add(off, r1), Nat.add(off, 1n+r1), n0, Equal.sym(Nat, Nat.add(off, 1n+r1), 1n+Nat.add(off, r1), N.nat_add_succ_r(off, r1)), ho)} : N.NatLt(off, n0)}
      +hx = Equal.trans(B.Q, Vec.qvec_at(u0, off), Vec.qvec_head(RM.vec_drop(off, u0)), x,
        Equal.sym(B.Q, Vec.qvec_head(RM.vec_drop(off, u0)), Vec.qvec_at(u0, off), qvec_head_drop(off, u0)),
        Equal.cong(Vec.QVec(), B.Q, Vec.qvec_head, RM.vec_drop(off, u0), Con{x, xs}, hu0))
      +hy = Equal.trans(B.Q, Vec.qvec_at(v0, off), Vec.qvec_head(RM.vec_drop(off, v0)), y,
        Equal.sym(B.Q, Vec.qvec_head(RM.vec_drop(off, v0)), Vec.qvec_at(v0, off), qvec_head_drop(off, v0)),
        Equal.cong(Vec.QVec(), B.Q, Vec.qvec_head, RM.vec_drop(off, v0), Con{y, ys}, hv0))
      +hxy = B.Eq.subst(B.Q, t => B.Q.eq(t, y), Vec.qvec_at(u0, off), x, hx,
        B.Eq.subst(B.Q, t => B.Q.eq(Vec.qvec_at(u0, off), t), Vec.qvec_at(v0, off), y, hy, hat(e, off, hlt)))
      +ho1 = Equal.trans(Nat, Nat.add(1n+off, r1), Nat.add(off, 1n+r1), n0, Equal.sym(Nat, Nat.add(off, 1n+r1), 1n+Nat.add(off, r1), N.nat_add_succ_r(off, r1)), ho)
      +hdu1 = Equal.trans(Vec.QVec(), RM.vec_drop(1n+off, u0), Vec.qvec_tail(RM.vec_drop(off, u0)), xs,
        vec_drop_succ(off, u0), Equal.cong(Vec.QVec(), Vec.QVec(), Vec.qvec_tail, RM.vec_drop(off, u0), Con{x, xs}, hu0))
      +hdv1 = Equal.trans(Vec.QVec(), RM.vec_drop(1n+off, v0), Vec.qvec_tail(RM.vec_drop(off, v0)), ys,
        vec_drop_succ(off, v0), Equal.cong(Vec.QVec(), Vec.QVec(), Vec.qvec_tail, RM.vec_drop(off, v0), Con{y, ys}, hv0))
      B.AndIntro{hxy, qvec_eq_of_at.go(~Env, ~mkN, ~mkU, ~mkV, ~hat, e, r1, 1n+off, xs, ys,
        N.nat_succ_inj(RM.vec_len(xs), r1, h1), N.nat_succ_inj(RM.vec_len(ys), r1, h2), ho1, hdu1, hdv1)}

def qvec_eq_of_at(~Env: Data, ~mkN: @+e: Env -> Nat, ~mkU: @+e: Env -> Vec.QVec(), ~mkV: @+e: Env -> Vec.QVec(),
  ~hat: @+e: Env -> @+j: Nat -> N.NatLt(j, mkN(e)) -> B.Q.eq(Vec.qvec_at(mkU(e), j), Vec.qvec_at(mkV(e), j)),
  +e: Env, hu: {RM.vec_len(mkU(e)) == mkN(e) : Nat}, hv: {RM.vec_len(mkV(e)) == mkN(e) : Nat}) -> Vec.qvec_eq(mkU(e), mkV(e)):
  qvec_eq_of_at.go(~Env, ~mkN, ~mkU, ~mkV, ~hat, e, mkN(e), 0n, mkU(e), mkV(e), hu, hv, {==}, {==}, {==})

def mat_drop_succ(+i: Nat, +M: Vec.QMat()) -> {Mat.mat_drop(1n+i, M) == Mat.mat_tail(Mat.mat_drop(i, M)) : Vec.QMat()}:
  match i M:
    case 0n Nil{}: {==}
    case 0n Con{_, _}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+i1 Con{_, +t}: mat_drop_succ(i1, t)

def mat_at_head_drop(+i: Nat, +M: Vec.QMat(), +j: Nat) -> {Vec.qvec_at(Mat.mat_head(Mat.mat_drop(i, M)), j) == Mat.mat_at(M, i, j) : B.Q}:
  match i M:
    case 0n Nil{}: {==}
    case 0n Con{_, _}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+i1 Con{_, +t}: mat_at_head_drop(i1, t, j)

def mat_eq_row.go(~Env: Data, ~mkM: @+e: Env -> Nat, ~mkN: @+e: Env -> Nat, ~mkA: @+e: Env -> Vec.QMat(), ~mkB: @+e: Env -> Vec.QMat(),
  ~hat: @+e: Env -> @+i: Nat -> @+j: Nat -> N.NatLt(i, mkM(e)) -> N.NatLt(j, mkN(e)) -> B.Q.eq(Mat.mat_at(mkA(e), i, j), Mat.mat_at(mkB(e), i, j)),
  +e: Env, +off: Nat, +hi: N.NatLt(off, mkM(e)),
  +rA: Vec.QVec(), +rB: Vec.QVec(), +tA: Vec.QMat(), +tB: Vec.QMat(),
  +hda: {Mat.mat_drop(off, mkA(e)) == Con{rA, tA} : Vec.QMat()}, +hdb: {Mat.mat_drop(off, mkB(e)) == Con{rB, tB} : Vec.QMat()},
  +rem: Nat, +joff: Nat, +u: Vec.QVec(), +v: Vec.QVec(),
  hu: {RM.vec_len(u) == rem : Nat}, hv: {RM.vec_len(v) == rem : Nat},
  hjoff: {Nat.add(joff, rem) == mkN(e) : Nat},
  hdu: {RM.vec_drop(joff, rA) == u : Vec.QVec()}, hdv: {RM.vec_drop(joff, rB) == v : Vec.QVec()}) -> Vec.qvec_eq(u, v):
  match rem u v hu hv hjoff hdu hdv:
    case 0n Nil{} Nil{} _ _ _ _ _: Unit{}
    case 0n Con{_, xs} _ h0 _ _ _ _: B.Empty.elim(Vec.qvec_eq(u, v), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 0n _ Con{_, ys} _ h0 _ _ _: B.Empty.elim(Vec.qvec_eq(u, v), N.nat_succ_ne_zero(RM.vec_len(ys), h0))
    case 1n+r1 Nil{} _ h0 _ _ _ _: B.Empty.elim(Vec.qvec_eq(Nil{}, v), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 _ Nil{} _ h0 _ _ _: B.Empty.elim(Vec.qvec_eq(u, Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+x, +xs} Con{+y, +ys} h1 h2 +ho +hu0 +hv0:
      +A0 = mkA(e); +B0 = mkB(e); +n0 = mkN(e)
      +hj = {B.ExIntro{r1, Equal.trans(Nat, 1n+Nat.add(joff, r1), Nat.add(joff, 1n+r1), n0, Equal.sym(Nat, Nat.add(joff, 1n+r1), 1n+Nat.add(joff, r1), N.nat_add_succ_r(joff, r1)), ho)} : N.NatLt(joff, n0)}
      +hx = Equal.trans(B.Q, Mat.mat_at(A0, off, joff), Vec.qvec_at(rA, joff), x,
        Equal.trans(B.Q, Mat.mat_at(A0, off, joff), Vec.qvec_at(Mat.mat_head(Mat.mat_drop(off, A0)), joff), Vec.qvec_at(rA, joff),
          Equal.sym(B.Q, Vec.qvec_at(Mat.mat_head(Mat.mat_drop(off, A0)), joff), Mat.mat_at(A0, off, joff), mat_at_head_drop(off, A0, joff)),
          Equal.cong(Vec.QMat(), B.Q, s => Vec.qvec_at(Mat.mat_head(s), joff), Mat.mat_drop(off, A0), Con{rA, tA}, hda)),
        Equal.trans(B.Q, Vec.qvec_at(rA, joff), Vec.qvec_head(RM.vec_drop(joff, rA)), x,
          Equal.sym(B.Q, Vec.qvec_head(RM.vec_drop(joff, rA)), Vec.qvec_at(rA, joff), qvec_head_drop(joff, rA)),
          Equal.cong(Vec.QVec(), B.Q, Vec.qvec_head, RM.vec_drop(joff, rA), Con{x, xs}, hu0)))
      +hy = Equal.trans(B.Q, Mat.mat_at(B0, off, joff), Vec.qvec_at(rB, joff), y,
        Equal.trans(B.Q, Mat.mat_at(B0, off, joff), Vec.qvec_at(Mat.mat_head(Mat.mat_drop(off, B0)), joff), Vec.qvec_at(rB, joff),
          Equal.sym(B.Q, Vec.qvec_at(Mat.mat_head(Mat.mat_drop(off, B0)), joff), Mat.mat_at(B0, off, joff), mat_at_head_drop(off, B0, joff)),
          Equal.cong(Vec.QMat(), B.Q, s => Vec.qvec_at(Mat.mat_head(s), joff), Mat.mat_drop(off, B0), Con{rB, tB}, hdb)),
        Equal.trans(B.Q, Vec.qvec_at(rB, joff), Vec.qvec_head(RM.vec_drop(joff, rB)), y,
          Equal.sym(B.Q, Vec.qvec_head(RM.vec_drop(joff, rB)), Vec.qvec_at(rB, joff), qvec_head_drop(joff, rB)),
          Equal.cong(Vec.QVec(), B.Q, Vec.qvec_head, RM.vec_drop(joff, rB), Con{y, ys}, hv0)))
      +hxy = B.Eq.subst(B.Q, t => B.Q.eq(t, y), Mat.mat_at(A0, off, joff), x, hx,
        B.Eq.subst(B.Q, t => B.Q.eq(Mat.mat_at(A0, off, joff), t), Mat.mat_at(B0, off, joff), y, hy, hat(e, off, joff, hi, hj)))
      +ho1 = Equal.trans(Nat, Nat.add(1n+joff, r1), Nat.add(joff, 1n+r1), n0, Equal.sym(Nat, Nat.add(joff, 1n+r1), 1n+Nat.add(joff, r1), N.nat_add_succ_r(joff, r1)), ho)
      +hdu1 = Equal.trans(Vec.QVec(), RM.vec_drop(1n+joff, rA), Vec.qvec_tail(RM.vec_drop(joff, rA)), xs,
        vec_drop_succ(joff, rA), Equal.cong(Vec.QVec(), Vec.QVec(), Vec.qvec_tail, RM.vec_drop(joff, rA), Con{x, xs}, hu0))
      +hdv1 = Equal.trans(Vec.QVec(), RM.vec_drop(1n+joff, rB), Vec.qvec_tail(RM.vec_drop(joff, rB)), ys,
        vec_drop_succ(joff, rB), Equal.cong(Vec.QVec(), Vec.QVec(), Vec.qvec_tail, RM.vec_drop(joff, rB), Con{y, ys}, hv0))
      B.AndIntro{hxy, mat_eq_row.go(~Env, ~mkM, ~mkN, ~mkA, ~mkB, ~hat, e, off, hi, rA, rB, tA, tB, hda, hdb, r1, 1n+joff, xs, ys,
        N.nat_succ_inj(RM.vec_len(xs), r1, h1), N.nat_succ_inj(RM.vec_len(ys), r1, h2), ho1, hdu1, hdv1)}

def mat_eq_of_at.go(~Env: Data, ~mkM: @+e: Env -> Nat, ~mkN: @+e: Env -> Nat, ~mkA: @+e: Env -> Vec.QMat(), ~mkB: @+e: Env -> Vec.QMat(),
  ~hat: @+e: Env -> @+i: Nat -> @+j: Nat -> N.NatLt(i, mkM(e)) -> N.NatLt(j, mkN(e)) -> B.Q.eq(Mat.mat_at(mkA(e), i, j), Mat.mat_at(mkB(e), i, j)),
  +e: Env, +rem: Nat, +off: Nat, +A: Vec.QMat(), +Bm: Vec.QMat(),
  hoff: {Nat.add(off, rem) == mkM(e) : Nat},
  hA: Mat.mat_shape(rem, mkN(e), A), hB: Mat.mat_shape(rem, mkN(e), Bm),
  hdA: {Mat.mat_drop(off, mkA(e)) == A : Vec.QMat()}, hdB: {Mat.mat_drop(off, mkB(e)) == Bm : Vec.QMat()}) -> Mat.mat_eq(A, Bm):
  match rem A Bm hoff hA hB hdA hdB:
    case 0n Nil{} Nil{} _ _ _ _ _: Unit{}
    case 0n Con{_, t1} _ _ B.AndIntro{h0, _} _ _ _: B.Empty.elim(Mat.mat_eq(A, Bm), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t1), h0))
    case 0n _ Con{_, t2} _ _ B.AndIntro{h0, _} _ _: B.Empty.elim(Mat.mat_eq(A, Bm), N.nat_succ_ne_zero(Vec.list_len(Vec.QVec(), t2), h0))
    case 1n+r1 Nil{} _ _ B.AndIntro{h0, _} _ _ _: B.Empty.elim(Mat.mat_eq(Nil{}, Bm), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 _ Nil{} _ _ B.AndIntro{h0, _} _ _: B.Empty.elim(Mat.mat_eq(A, Nil{}), N.nat_zero_ne_succ(r1, h0))
    case 1n+r1 Con{+rA, +tA} Con{+rB, +tB} +ho B.AndIntro{hlA, B.AndIntro{hrA, htA}} B.AndIntro{hlB, B.AndIntro{hrB, htB}} +hda +hdb:
      +m0 = mkM(e); +n0 = mkN(e); +A0 = mkA(e); +B0 = mkB(e)
      +hi = {B.ExIntro{r1, Equal.trans(Nat, 1n+Nat.add(off, r1), Nat.add(off, 1n+r1), m0, Equal.sym(Nat, Nat.add(off, 1n+r1), 1n+Nat.add(off, r1), N.nat_add_succ_r(off, r1)), ho)} : N.NatLt(off, m0)}
      +ho1 = Equal.trans(Nat, Nat.add(1n+off, r1), Nat.add(off, 1n+r1), m0, Equal.sym(Nat, Nat.add(off, 1n+r1), 1n+Nat.add(off, r1), N.nat_add_succ_r(off, r1)), ho)
      +hdA1 = Equal.trans(Vec.QMat(), Mat.mat_drop(1n+off, A0), Mat.mat_tail(Mat.mat_drop(off, A0)), tA,
        mat_drop_succ(off, A0), Equal.cong(Vec.QMat(), Vec.QMat(), Mat.mat_tail, Mat.mat_drop(off, A0), Con{rA, tA}, hda))
      +hdB1 = Equal.trans(Vec.QMat(), Mat.mat_drop(1n+off, B0), Mat.mat_tail(Mat.mat_drop(off, B0)), tB,
        mat_drop_succ(off, B0), Equal.cong(Vec.QMat(), Vec.QMat(), Mat.mat_tail, Mat.mat_drop(off, B0), Con{rB, tB}, hdb))
      +hrow = mat_eq_row.go(~Env, ~mkM, ~mkN, ~mkA, ~mkB, ~hat, e, off, hi, rA, rB, tA, tB, hda, hdb, n0, 0n, rA, rB, hrA, hrB, {==}, {==}, {==})
      B.AndIntro{hrow, mat_eq_of_at.go(~Env, ~mkM, ~mkN, ~mkA, ~mkB, ~hat, e, r1, 1n+off, tA, tB, ho1,
        B.AndIntro{N.nat_succ_inj(Vec.list_len(Vec.QVec(), tA), r1, hlA), htA},
        B.AndIntro{N.nat_succ_inj(Vec.list_len(Vec.QVec(), tB), r1, hlB), htB}, hdA1, hdB1)}

def mat_eq_of_at(~Env: Data, ~mkM: @+e: Env -> Nat, ~mkN: @+e: Env -> Nat, ~mkA: @+e: Env -> Vec.QMat(), ~mkB: @+e: Env -> Vec.QMat(),
  ~hat: @+e: Env -> @+i: Nat -> @+j: Nat -> N.NatLt(i, mkM(e)) -> N.NatLt(j, mkN(e)) -> B.Q.eq(Mat.mat_at(mkA(e), i, j), Mat.mat_at(mkB(e), i, j)),
  +e: Env, hA: Mat.mat_shape(mkM(e), mkN(e), mkA(e)), hB: Mat.mat_shape(mkM(e), mkN(e), mkB(e))) -> Mat.mat_eq(mkA(e), mkB(e)):
  mat_eq_of_at.go(~Env, ~mkM, ~mkN, ~mkA, ~mkB, ~hat, e, mkM(e), 0n, mkA(e), mkB(e), {==}, hA, hB, {==}, {==})

def qdot_basis(+n: Nat, +i: Nat, +v: Vec.QVec(), hv: {RM.vec_len(v) == n : Nat}) ->
  B.Q.eq(Vec.qdot(Mat.qvec_basis(n, i), v), Vec.qvec_at(v, i)):
  match n i v hv:
    case 0n _ Nil{} _: B.Q.eq_refl(B.Q.zero())
    case 0n _ Con{_, xs} h0: B.Empty.elim(B.Q.eq(B.Q.zero(), Vec.qvec_at(v, i)), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+m _ Nil{} h0: B.Empty.elim(B.Q.eq(Vec.qdot(Mat.qvec_basis(1n+m, i), Nil{}), B.Q.zero()), N.nat_zero_ne_succ(m, h0))
    case 1n+m 0n Con{+x, +xs} _: RM.qdot_basis0(m, x, xs)
    case 1n+m 1n+i1 Con{+x, +xs} h1:
      B.Q.eq_trans(B.Q.add(B.Q.mul(B.Q.zero(), x), Vec.qdot(Mat.qvec_basis(m, i1), xs)),
        B.Q.add(B.Q.zero(), Vec.qvec_at(xs, i1)), Vec.qvec_at(xs, i1),
        B.Q.add_congr(B.Q.mul(B.Q.zero(), x), B.Q.zero(), Vec.qdot(Mat.qvec_basis(m, i1), xs), Vec.qvec_at(xs, i1),
          B.Q.mul_zero_l(x), qdot_basis(m, i1, xs, N.nat_succ_inj(RM.vec_len(xs), m, h1))),
        B.Q.add_zero_l(Vec.qvec_at(xs, i1)))

def qvec_at_mat_vec_basis(+n: Nat, +M: Vec.QMat(), hall: Vec.AllLen(n, M), +i: Nat, +j: Nat) ->
  B.Q.eq(Vec.qvec_at(RM.mat_vec(M, Mat.qvec_basis(n, j)), i), Mat.mat_at(M, i, j)):
  match M hall i:
    case Nil{} _ _: B.Q.eq_refl(B.Q.zero())
    case Con{+row, _} B.AndIntro{hrow, _} 0n:
      B.Q.eq_trans(Vec.qdot(row, Mat.qvec_basis(n, j)), Vec.qdot(Mat.qvec_basis(n, j), row), Vec.qvec_at(row, j),
        Vec.qdot_comm(row, Mat.qvec_basis(n, j)), qdot_basis(n, j, row, hrow))
    case Con{_, +rest} B.AndIntro{_, hrest} 1n+i1: qvec_at_mat_vec_basis(n, rest, hrest, i1, j)

def qvec_at_zero(+n: Nat, +j: Nat) -> {Vec.qvec_at(Vec.qvec_zero(n), j) == B.Q.zero() : B.Q}:
  match n j:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n+m 1n+j1: qvec_at_zero(m, j1)

def qvec_at_const(+n: Nat, +c: B.Q, +j: Nat, hj: N.NatLt(j, n)) -> {Vec.qvec_at(RM.vec_const(n, c), j) == c : B.Q}:
  match n j hj:
    case 0n _ B.ExIntro{+d, hd}: B.Empty.elim({B.Q.zero() == c : B.Q}, N.nat_succ_ne_zero(Nat.add(j, d), hd))
    case 1n+_ 0n _: {==}
    case 1n+m 1n+j1 B.ExIntro{+d, hd}: qvec_at_const(m, c, j1, B.ExIntro{d, N.nat_succ_inj(1n+Nat.add(j1, d), m, hd)})

def qvec_at_basis(+n: Nat, +a: Nat, +j: Nat, hj: N.NatLt(j, n)) ->
  {Vec.qvec_at(Mat.qvec_basis(n, a), j) == B.Q.if(N.nat_eq_bool(a, j), B.Q.one(), B.Q.zero()) : B.Q}:
  match n a j hj:
    case 0n _ _ B.ExIntro{+d, hd}: B.Empty.elim({B.Q.zero() == B.Q.if(N.nat_eq_bool(a, j), B.Q.one(), B.Q.zero()) : B.Q}, N.nat_succ_ne_zero(Nat.add(j, d), hd))
    case 1n+_ 0n 0n _: {==}
    case 1n+m 0n 1n+j1 _: qvec_at_zero(m, j1)
    case 1n+_ 1n+_ 0n _: {==}
    case 1n+m 1n+a1 1n+j1 B.ExIntro{+d, hd}: qvec_at_basis(m, a1, j1, B.ExIntro{d, N.nat_succ_inj(1n+Nat.add(j1, d), m, hd)})

def mat_at_id_go(+n: Nat, +rem: Nat, +off: Nat, +i: Nat, +j: Nat, hi: N.NatLt(i, rem)) ->
  {Mat.mat_at(Mat.mat_id.go(n, rem, off), i, j) == Vec.qvec_at(Mat.qvec_basis(n, Nat.add(off, i)), j) : B.Q}:
  match rem i hi:
    case 0n _ B.ExIntro{+d, hd}: B.Empty.elim({B.Q.zero() == Vec.qvec_at(Mat.qvec_basis(n, Nat.add(off, i)), j) : B.Q}, N.nat_succ_ne_zero(Nat.add(i, d), hd))
    case 1n+_ 0n _: Equal.cong(Nat, B.Q, t => Vec.qvec_at(Mat.qvec_basis(n, t), j), off, Nat.add(off, 0n), Equal.sym(Nat, Nat.add(off, 0n), off, N.nat_add_zero_r(off)))
    case 1n+r1 1n+i1 B.ExIntro{+d, hd}:
      Equal.trans(B.Q, Mat.mat_at(Mat.mat_id.go(n, r1, 1n+off), i1, j),
        Vec.qvec_at(Mat.qvec_basis(n, Nat.add(1n+off, i1)), j), Vec.qvec_at(Mat.qvec_basis(n, Nat.add(off, 1n+i1)), j),
        mat_at_id_go(n, r1, 1n+off, i1, j, B.ExIntro{d, N.nat_succ_inj(1n+Nat.add(i1, d), r1, hd)}),
        Equal.cong(Nat, B.Q, t => Vec.qvec_at(Mat.qvec_basis(n, t), j), 1n+Nat.add(off, i1), Nat.add(off, 1n+i1),
          Equal.sym(Nat, Nat.add(off, 1n+i1), 1n+Nat.add(off, i1), N.nat_add_succ_r(off, i1))))

# General runtime-parameterized permutation matrix `perm_mat(~Env, ~pi, e, N)`
def perm_mat.go(~Env: Data, ~pi: @+e: Env -> @+i: Nat -> Nat, +e: Env, +N: Nat, +rem: Nat, +row: Nat) -> Vec.QMat():
  match rem:
    case 0n: Nil{}
    case 1n+r1: Con{Mat.qvec_basis(N, pi(e, row)), perm_mat.go(~Env, ~pi, e, N, r1, 1n+row)}

def perm_mat(~Env: Data, ~pi: @+e: Env -> @+i: Nat -> Nat, +e: Env, +N: Nat) -> Vec.QMat():
  perm_mat.go(~Env, ~pi, e, N, N, 0n)

def mat_shape_cons(+r1: Nat, +c: Nat, +row: Vec.QVec(), +rest: Vec.QMat(),
  hrow: {RM.vec_len(row) == c : Nat}, hrest: Mat.mat_shape(r1, c, rest)) -> Mat.mat_shape(1n+r1, c, Con{row, rest}):
  match hrest:
    case B.AndIntro{hl, hall}: B.AndIntro{Equal.cong(Nat, Nat, t => 1n+t, Vec.list_len(Vec.QVec(), rest), r1, hl), B.AndIntro{hrow, hall}}

def perm_mat_go_shape(~Env: Data, ~pi: @+e: Env -> @+i: Nat -> Nat, +e: Env, +N: Nat, +rem: Nat, +row: Nat) -> Mat.mat_shape(rem, N, perm_mat.go(~Env, ~pi, e, N, rem, row)):
  match rem:
    case 0n: B.AndIntro{{==}, Unit{}}
    case 1n+r1: mat_shape_cons(r1, N, Mat.qvec_basis(N, pi(e, row)), perm_mat.go(~Env, ~pi, e, N, r1, 1n+row), Mat.qvec_basis_len(N, pi(e, row)), perm_mat_go_shape(~Env, ~pi, e, N, r1, 1n+row))

def perm_mat_shape(~Env: Data, ~pi: @+e: Env -> @+i: Nat -> Nat, +e: Env, +N: Nat) -> Mat.mat_shape(N, N, perm_mat(~Env, ~pi, e, N)):
  perm_mat_go_shape(~Env, ~pi, e, N, N, 0n)

def mat_at_perm_go(~Env: Data, ~pi: @+e: Env -> @+i: Nat -> Nat, +e: Env, +N: Nat, +rem: Nat, +off: Nat, +i: Nat, +j: Nat, hi: N.NatLt(i, rem)) ->
  {Mat.mat_at(perm_mat.go(~Env, ~pi, e, N, rem, off), i, j) == Vec.qvec_at(Mat.qvec_basis(N, pi(e, Nat.add(off, i))), j) : B.Q}:
  match rem i hi:
    case 0n _ B.ExIntro{+d, hd}: B.Empty.elim({B.Q.zero() == Vec.qvec_at(Mat.qvec_basis(N, pi(e, Nat.add(off, i))), j) : B.Q}, N.nat_succ_ne_zero(Nat.add(i, d), hd))
    case 1n+_ 0n _: Equal.cong(Nat, B.Q, t => Vec.qvec_at(Mat.qvec_basis(N, pi(e, t)), j), off, Nat.add(off, 0n), Equal.sym(Nat, Nat.add(off, 0n), off, N.nat_add_zero_r(off)))
    case 1n+r1 1n+i1 B.ExIntro{+d, hd}:
      Equal.trans(B.Q, Mat.mat_at(perm_mat.go(~Env, ~pi, e, N, r1, 1n+off), i1, j),
        Vec.qvec_at(Mat.qvec_basis(N, pi(e, Nat.add(1n+off, i1))), j), Vec.qvec_at(Mat.qvec_basis(N, pi(e, Nat.add(off, 1n+i1))), j),
        mat_at_perm_go(~Env, ~pi, e, N, r1, 1n+off, i1, j, B.ExIntro{d, N.nat_succ_inj(1n+Nat.add(i1, d), r1, hd)}),
        Equal.cong(Nat, B.Q, t => Vec.qvec_at(Mat.qvec_basis(N, pi(e, t)), j), 1n+Nat.add(off, i1), Nat.add(off, 1n+i1),
          Equal.sym(Nat, Nat.add(off, 1n+i1), 1n+Nat.add(off, i1), N.nat_add_succ_r(off, i1))))

def qvec_at_mat_vec_perm.go(~Env: Data, ~pi: @+e: Env -> @+i: Nat -> Nat, +e: Env, +N: Nat, +rem: Nat, +off: Nat, +v: Vec.QVec(), +hv: {RM.vec_len(v) == N : Nat}, +i: Nat, hi: N.NatLt(i, rem)) ->
  B.Q.eq(Vec.qvec_at(RM.mat_vec(perm_mat.go(~Env, ~pi, e, N, rem, off), v), i), Vec.qvec_at(v, pi(e, Nat.add(off, i)))):
  match rem i hi:
    case 0n _ B.ExIntro{+d, hd}: B.Empty.elim(B.Q.eq(B.Q.zero(), Vec.qvec_at(v, pi(e, Nat.add(off, i)))), N.nat_succ_ne_zero(Nat.add(i, d), hd))
    case 1n+_ 0n _:
      B.Eq.subst(Nat, t => B.Q.eq(Vec.qdot(Mat.qvec_basis(N, pi(e, off)), v), Vec.qvec_at(v, pi(e, t))), off, Nat.add(off, 0n),
        Equal.sym(Nat, Nat.add(off, 0n), off, N.nat_add_zero_r(off)), qdot_basis(N, pi(e, off), v, hv))
    case 1n+r1 1n+i1 B.ExIntro{+d, hd}:
      B.Eq.subst(Nat, t => B.Q.eq(Vec.qvec_at(RM.mat_vec(perm_mat.go(~Env, ~pi, e, N, r1, 1n+off), v), i1), Vec.qvec_at(v, pi(e, t))),
        1n+Nat.add(off, i1), Nat.add(off, 1n+i1), Equal.sym(Nat, Nat.add(off, 1n+i1), 1n+Nat.add(off, i1), N.nat_add_succ_r(off, i1)),
        qvec_at_mat_vec_perm.go(~Env, ~pi, e, N, r1, 1n+off, v, hv, i1, B.ExIntro{d, N.nat_succ_inj(1n+Nat.add(i1, d), r1, hd)}))

def qvec_at_mat_vec_perm(~Env: Data, ~pi: @+e: Env -> @+i: Nat -> Nat, +e: Env, +N: Nat, +v: Vec.QVec(), +hv: {RM.vec_len(v) == N : Nat}, +i: Nat, hi: N.NatLt(i, N)) ->
  B.Q.eq(Vec.qvec_at(RM.mat_vec(perm_mat(~Env, ~pi, e, N), v), i), Vec.qvec_at(v, pi(e, i))):
  qvec_at_mat_vec_perm.go(~Env, ~pi, e, N, N, 0n, v, hv, i, hi)

def affine_A_hat(+E: PrimeEnv) -> Vec.QMat():
  +q = pe_q(E)
  perm_mat(~PrimeEnv, ~affine_rot, E, N.nat_mul(N.nat_mul(q, q), q))

def affine_A_hat_sym(+E: PrimeEnv) ->
  Mat.mat_eq(Mat.mat_transpose(N.nat_mul(N.nat_mul(pe_q(E), pe_q(E)), pe_q(E)), affine_A_hat(E)), affine_A_hat(E)):
  +q = pe_q(E); +N0 = N.nat_mul(N.nat_mul(q, q), q)
  +A = affine_A_hat(E); +hA = perm_mat_shape(~PrimeEnv, ~affine_rot, E, N0)
  mat_eq_of_at(~PrimeEnv,
    ~(+e => N.nat_mul(N.nat_mul(pe_q(e), pe_q(e)), pe_q(e))),
    ~(+e => N.nat_mul(N.nat_mul(pe_q(e), pe_q(e)), pe_q(e))),
    ~(+e => Mat.mat_transpose(N.nat_mul(N.nat_mul(pe_q(e), pe_q(e)), pe_q(e)), affine_A_hat(e))),
    ~affine_A_hat,
    ~(+e => +i => +j => hi => hj =>
      +qf = pe_q(e); +Nf = N.nat_mul(N.nat_mul(qf, qf), qf)
      +Ap = affine_A_hat(e); +hAp = perm_mat_shape(~PrimeEnv, ~affine_rot, e, Nf)
      +hA_all = B.PAnd.snd(&2, &2, {Vec.list_len(Vec.QVec(), Ap) == Nf : Nat}, Vec.AllLen(Nf, Ap), hAp)
      +htr = Mat.mat_at_transpose(Nf, Ap, hA_all, i, j)
      +ri = affine_rot(e, i); +rj = affine_rot(e, j)
      +h1 = Equal.trans(B.Q, Mat.mat_at(Ap, j, i), Vec.qvec_at(Mat.qvec_basis(Nf, rj), i), B.Q.if(N.nat_eq_bool(rj, i), B.Q.one(), B.Q.zero()),
        mat_at_perm_go(~PrimeEnv, ~affine_rot, e, Nf, Nf, 0n, j, i, hj), qvec_at_basis(Nf, rj, i, hi))
      +h2 = Equal.trans(B.Q, Mat.mat_at(Ap, i, j), Vec.qvec_at(Mat.qvec_basis(Nf, ri), j), B.Q.if(N.nat_eq_bool(ri, j), B.Q.one(), B.Q.zero()),
        mat_at_perm_go(~PrimeEnv, ~affine_rot, e, Nf, Nf, 0n, i, j, hi), qvec_at_basis(Nf, ri, j, hj))
      +hbool = B.Bool.eq_of_iff(N.nat_eq_bool(rj, i), N.nat_eq_bool(ri, j),
        ht =>
          +heq = Equal.trans(Nat, ri, affine_rot(e, rj), j, Equal.cong(Nat, Nat, t => affine_rot(e, t), i, rj, Equal.sym(Nat, rj, i, N.nat_eq_bool_true(rj, i, ht))), affine_rot_invol(e, j, hj))
          Equal.trans(Bool, N.nat_eq_bool(ri, j), N.nat_eq_bool(j, j), True{}, Equal.cong(Nat, Bool, t => N.nat_eq_bool(t, j), ri, j, heq), N.nat_eq_bool_refl(j)),
        ht =>
          +heq = Equal.trans(Nat, rj, affine_rot(e, ri), i, Equal.cong(Nat, Nat, t => affine_rot(e, t), j, ri, Equal.sym(Nat, ri, j, N.nat_eq_bool_true(ri, j, ht))), affine_rot_invol(e, i, hi))
          Equal.trans(Bool, N.nat_eq_bool(rj, i), N.nat_eq_bool(i, i), True{}, Equal.cong(Nat, Bool, t => N.nat_eq_bool(t, i), rj, i, heq), N.nat_eq_bool_refl(i)))
      +heq = Equal.trans(B.Q, Mat.mat_at(Mat.mat_transpose(Nf, Ap), i, j), B.Q.if(N.nat_eq_bool(rj, i), B.Q.one(), B.Q.zero()), Mat.mat_at(Ap, i, j),
        Equal.trans(B.Q, Mat.mat_at(Mat.mat_transpose(Nf, Ap), i, j), Mat.mat_at(Ap, j, i), B.Q.if(N.nat_eq_bool(rj, i), B.Q.one(), B.Q.zero()), htr, h1),
        Equal.trans(B.Q, B.Q.if(N.nat_eq_bool(rj, i), B.Q.one(), B.Q.zero()), B.Q.if(N.nat_eq_bool(ri, j), B.Q.one(), B.Q.zero()), Mat.mat_at(Ap, i, j),
          Equal.cong(Bool, B.Q, b => B.Q.if(b, B.Q.one(), B.Q.zero()), N.nat_eq_bool(rj, i), N.nat_eq_bool(ri, j), hbool),
          Equal.sym(B.Q, Mat.mat_at(Ap, i, j), B.Q.if(N.nat_eq_bool(ri, j), B.Q.one(), B.Q.zero()), h2)))
      B.Eq.subst(B.Q, t => B.Q.eq(Mat.mat_at(Mat.mat_transpose(Nf, Ap), i, j), t), Mat.mat_at(Mat.mat_transpose(Nf, Ap), i, j), Mat.mat_at(Ap, i, j), heq, B.Q.eq_refl(Mat.mat_at(Mat.mat_transpose(Nf, Ap), i, j)))),
    E, Mat.mat_shape_transpose(N0, N0, A, hA), hA)

def affine_A_hat_inv(+E: PrimeEnv) ->
  Mat.mat_eq(Mat.mat_mul(N.nat_mul(N.nat_mul(pe_q(E), pe_q(E)), pe_q(E)), affine_A_hat(E), affine_A_hat(E)),
             Mat.mat_id(N.nat_mul(N.nat_mul(pe_q(E), pe_q(E)), pe_q(E)))):
  +q = pe_q(E); +N0 = N.nat_mul(N.nat_mul(q, q), q)
  +A = affine_A_hat(E); +hA = perm_mat_shape(~PrimeEnv, ~affine_rot, E, N0)
  mat_eq_of_at(~PrimeEnv,
    ~(+e => N.nat_mul(N.nat_mul(pe_q(e), pe_q(e)), pe_q(e))),
    ~(+e => N.nat_mul(N.nat_mul(pe_q(e), pe_q(e)), pe_q(e))),
    ~(+e => Mat.mat_mul(N.nat_mul(N.nat_mul(pe_q(e), pe_q(e)), pe_q(e)), affine_A_hat(e), affine_A_hat(e))),
    ~(+e => Mat.mat_id(N.nat_mul(N.nat_mul(pe_q(e), pe_q(e)), pe_q(e)))),
    ~(+e => +i => +j => hi => hj =>
      +qf = pe_q(e); +Nf = N.nat_mul(N.nat_mul(qf, qf), qf)
      +Ap = affine_A_hat(e); +hAp = perm_mat_shape(~PrimeEnv, ~affine_rot, e, Nf)
      +AA = Mat.mat_mul(Nf, Ap, Ap); +hAA = Mat.mat_shape_mul(Nf, Nf, Nf, Ap, Ap, hAp, hAp)
      +hAA_all = B.PAnd.snd(&2, &2, {Vec.list_len(Vec.QVec(), AA) == Nf : Nat}, Vec.AllLen(Nf, AA), hAA)
      +ri = affine_rot(e, i); +hpi = affine_rot_lt(e, i, hi); +bj = Mat.qvec_basis(Nf, j); +hbj = Mat.qvec_basis_len(Nf, j)
      +h1 = B.Q.eq_sym(Vec.qvec_at(RM.mat_vec(AA, bj), i), Mat.mat_at(AA, i, j), qvec_at_mat_vec_basis(Nf, AA, hAA_all, i, j))
      +h2 = Mat.qvec_at_eq_of_eq(RM.mat_vec(AA, bj), RM.mat_vec(Ap, RM.mat_vec(Ap, bj)), RM.mat_vec_mul_assoc(Nf, Nf, Nf, Ap, Ap, bj, hAp, hAp, hbj), i)
      +h3 = qvec_at_mat_vec_perm(~PrimeEnv, ~affine_rot, e, Nf, RM.mat_vec(Ap, bj), RM.mat_vec_len(Nf, Nf, Ap, bj, hAp), i, hi)
      +h4 = qvec_at_mat_vec_perm(~PrimeEnv, ~affine_rot, e, Nf, bj, hbj, ri, hpi)
      +h5 = Equal.trans(B.Q, Vec.qvec_at(bj, affine_rot(e, ri)), Vec.qvec_at(bj, i), Mat.mat_at(Mat.mat_id(Nf), i, j),
        Equal.cong(Nat, B.Q, t => Vec.qvec_at(bj, t), affine_rot(e, ri), i, affine_rot_invol(e, i, hi)),
        Equal.trans(B.Q, Vec.qvec_at(bj, i), B.Q.if(N.nat_eq_bool(j, i), B.Q.one(), B.Q.zero()), Mat.mat_at(Mat.mat_id(Nf), i, j),
          qvec_at_basis(Nf, j, i, hi),
          Equal.trans(B.Q, B.Q.if(N.nat_eq_bool(j, i), B.Q.one(), B.Q.zero()), B.Q.if(N.nat_eq_bool(i, j), B.Q.one(), B.Q.zero()), Mat.mat_at(Mat.mat_id(Nf), i, j),
            Equal.cong(Bool, B.Q, b => B.Q.if(b, B.Q.one(), B.Q.zero()), N.nat_eq_bool(j, i), N.nat_eq_bool(i, j), N.nat_eq_bool_sym(j, i)),
            Equal.trans(B.Q, B.Q.if(N.nat_eq_bool(i, j), B.Q.one(), B.Q.zero()), Vec.qvec_at(Mat.qvec_basis(Nf, i), j), Mat.mat_at(Mat.mat_id(Nf), i, j),
              Equal.sym(B.Q, Vec.qvec_at(Mat.qvec_basis(Nf, i), j), B.Q.if(N.nat_eq_bool(i, j), B.Q.one(), B.Q.zero()), qvec_at_basis(Nf, i, j, hj)),
              Equal.sym(B.Q, Mat.mat_at(Mat.mat_id(Nf), i, j), Vec.qvec_at(Mat.qvec_basis(Nf, i), j), mat_at_id_go(Nf, Nf, 0n, i, j, hi))))))
      B.Q.eq_trans(Mat.mat_at(AA, i, j), Vec.qvec_at(RM.mat_vec(Ap, RM.mat_vec(Ap, bj)), i), Mat.mat_at(Mat.mat_id(Nf), i, j),
        B.Q.eq_trans(Mat.mat_at(AA, i, j), Vec.qvec_at(RM.mat_vec(AA, bj), i), Vec.qvec_at(RM.mat_vec(Ap, RM.mat_vec(Ap, bj)), i), h1, h2),
        B.Q.eq_trans(Vec.qvec_at(RM.mat_vec(Ap, RM.mat_vec(Ap, bj)), i), Vec.qvec_at(bj, affine_rot(e, ri)), Mat.mat_at(Mat.mat_id(Nf), i, j),
          B.Q.eq_trans(Vec.qvec_at(RM.mat_vec(Ap, RM.mat_vec(Ap, bj)), i), Vec.qvec_at(RM.mat_vec(Ap, bj), ri), Vec.qvec_at(bj, affine_rot(e, ri)), h3, h4),
          B.Eq.subst(B.Q, t => B.Q.eq(Vec.qvec_at(bj, affine_rot(e, ri)), t), Vec.qvec_at(bj, affine_rot(e, ri)), Mat.mat_at(Mat.mat_id(Nf), i, j), h5, B.Q.eq_refl(Vec.qvec_at(bj, affine_rot(e, ri))))))),
    E, Mat.mat_shape_mul(N0, N0, N0, A, A, hA, hA), Mat.mat_shape_id(N0))

def affine_A_hat_ones(+E: PrimeEnv) ->
  Vec.qvec_eq(RM.mat_vec(affine_A_hat(E), RM.vec_ones(N.nat_mul(N.nat_mul(pe_q(E), pe_q(E)), pe_q(E)))),
              RM.vec_ones(N.nat_mul(N.nat_mul(pe_q(E), pe_q(E)), pe_q(E)))):
  +q = pe_q(E); +N0 = N.nat_mul(N.nat_mul(q, q), q)
  +A = affine_A_hat(E); +on = RM.vec_ones(N0)
  qvec_eq_of_at(~PrimeEnv,
    ~(+e => N.nat_mul(N.nat_mul(pe_q(e), pe_q(e)), pe_q(e))),
    ~(+e => RM.mat_vec(affine_A_hat(e), RM.vec_ones(N.nat_mul(N.nat_mul(pe_q(e), pe_q(e)), pe_q(e))))),
    ~(+e => RM.vec_ones(N.nat_mul(N.nat_mul(pe_q(e), pe_q(e)), pe_q(e)))),
    ~(+e => +i => hi =>
      +qf = pe_q(e); +Nf = N.nat_mul(N.nat_mul(qf, qf), qf)
      +onp = RM.vec_ones(Nf); +Aon = RM.mat_vec(affine_A_hat(e), onp)
      +h1 = qvec_at_mat_vec_perm(~PrimeEnv, ~affine_rot, e, Nf, onp, RM.vec_ones_len(Nf), i, hi)
      +h2 = Equal.trans(B.Q, Vec.qvec_at(onp, affine_rot(e, i)), B.Q.one(), Vec.qvec_at(onp, i),
        qvec_at_const(Nf, B.Q.one(), affine_rot(e, i), affine_rot_lt(e, i, hi)), Equal.sym(B.Q, Vec.qvec_at(onp, i), B.Q.one(), qvec_at_const(Nf, B.Q.one(), i, hi)))
      B.Eq.subst(B.Q, t => B.Q.eq(Vec.qvec_at(Aon, i), t), Vec.qvec_at(onp, affine_rot(e, i)), Vec.qvec_at(onp, i), h2, h1)),
    E, RM.mat_vec_len(N0, N0, A, on, perm_mat_shape(~PrimeEnv, ~affine_rot, E, N0)), RM.vec_ones_len(N0))

# Walk matrix `affine_W(E)` (block-by-block over y1 = 0..q-1)
def affine_W_row_blocks(+E: PrimeEnv, +x1: Nat, +x2: Nat, +rem: Nat, +y1: Nat) -> Vec.QVec():
  match rem:
    case 0n: Nil{}
    case 1n+r1:
      +q = pe_q(E)
      Vec.list_append(B.Q, Vec.qvec_scale(N.q_inv_nat(q), Mat.qvec_basis(q, pf_target(E, x1, x2, y1))),
        affine_W_row_blocks(E, x1, x2, r1, 1n+y1))

def affine_W_row_blocks_len(+E: PrimeEnv, +x1: Nat, +x2: Nat, +rem: Nat, +y1: Nat) ->
  {RM.vec_len(affine_W_row_blocks(E, x1, x2, rem, y1)) == N.nat_mul(rem, pe_q(E)) : Nat}:
  match rem:
    case 0n: {==}
    case 1n+r1:
      +q = pe_q(E)
      +blk = Vec.qvec_scale(N.q_inv_nat(q), Mat.qvec_basis(q, pf_target(E, x1, x2, y1)))
      +rest = affine_W_row_blocks(E, x1, x2, r1, 1n+y1)
      +hblk = Equal.trans(Nat, RM.vec_len(blk), RM.vec_len(Mat.qvec_basis(q, pf_target(E, x1, x2, y1))), q,
        Vec.qvec_scale_len(N.q_inv_nat(q), Mat.qvec_basis(q, pf_target(E, x1, x2, y1))), Mat.qvec_basis_len(q, pf_target(E, x1, x2, y1)))
      Equal.trans(Nat, RM.vec_len(Vec.list_append(B.Q, blk, rest)), Nat.add(RM.vec_len(blk), RM.vec_len(rest)), Nat.add(q, N.nat_mul(r1, q)),
        Vec.list_len_append(B.Q, blk, rest),
        Equal.trans(Nat, Nat.add(RM.vec_len(blk), RM.vec_len(rest)), Nat.add(q, RM.vec_len(rest)), Nat.add(q, N.nat_mul(r1, q)),
          Equal.cong(Nat, Nat, t => Nat.add(t, RM.vec_len(rest)), RM.vec_len(blk), q, hblk),
          Equal.cong(Nat, Nat, t => Nat.add(q, t), RM.vec_len(rest), N.nat_mul(r1, q), affine_W_row_blocks_len(E, x1, x2, r1, 1n+y1))))

def affine_W.go(+E: PrimeEnv, +rem: Nat, +v: Nat) -> Vec.QMat():
  match rem:
    case 0n: Nil{}
    case 1n+r1:
      +q = pe_q(E); +q0 = pe_q0(E)
      Con{affine_W_row_blocks(E, FF.nat_div_q(q0, v), FF.nat_rem(q0, v), q, 0n), affine_W.go(E, r1, 1n+v)}

def affine_W(+E: PrimeEnv) -> Vec.QMat():
  +q = pe_q(E)
  affine_W.go(E, N.nat_mul(q, q), 0n)

def affine_W_go_shape(+E: PrimeEnv, +rem: Nat, +v: Nat) -> Mat.mat_shape(rem, N.nat_mul(pe_q(E), pe_q(E)), affine_W.go(E, rem, v)):
  match rem:
    case 0n: B.AndIntro{{==}, Unit{}}
    case 1n+r1:
      +q = pe_q(E); +q0 = pe_q0(E)
      mat_shape_cons(r1, N.nat_mul(q, q),
        affine_W_row_blocks(E, FF.nat_div_q(q0, v), FF.nat_rem(q0, v), q, 0n),
        affine_W.go(E, r1, 1n+v),
        affine_W_row_blocks_len(E, FF.nat_div_q(q0, v), FF.nat_rem(q0, v), q, 0n),
        affine_W_go_shape(E, r1, 1n+v))

def affine_W_shape(+E: PrimeEnv) -> Mat.mat_shape(N.nat_mul(pe_q(E), pe_q(E)), N.nat_mul(pe_q(E), pe_q(E)), affine_W(E)):
  +q = pe_q(E)
  affine_W_go_shape(E, N.nat_mul(q, q), 0n)

# Drop/take/lift/avg indexing helpers for `hW_def`
def vec_drop_add(+a: Nat, +b: Nat, +v: Vec.QVec()) -> {RM.vec_drop(Nat.add(a, b), v) == RM.vec_drop(b, RM.vec_drop(a, v)) : Vec.QVec()}:
  match a b v:
    case 0n _ _: {==}
    case 1n+_ 0n Nil{}: {==}
    case 1n+_ 1n+_ Nil{}: {==}
    case 1n+a1 _ Con{_, +t}: vec_drop_add(a1, b, t)

def qvec_at_drop(+a: Nat, +b: Nat, +v: Vec.QVec()) -> {Vec.qvec_at(RM.vec_drop(a, v), b) == Vec.qvec_at(v, Nat.add(a, b)) : B.Q}:
  match a v:
    case 0n _: {==}
    case 1n+a1 Nil{}: {==}
    case 1n+a1 Con{_, +t}: qvec_at_drop(a1, b, t)

def qvec_at_take(+d: Nat, +i: Nat, +v: Vec.QVec(), hi: N.NatLt(i, d)) -> {Vec.qvec_at(RM.vec_take(d, v), i) == Vec.qvec_at(v, i) : B.Q}:
  match d i v hi:
    case 0n _ _ B.ExIntro{+k, hk}: B.Empty.elim({B.Q.zero() == Vec.qvec_at(v, i) : B.Q}, N.nat_succ_ne_zero(Nat.add(i, k), hk))
    case 1n+_ _ Nil{} _: {==}
    case 1n+_ 0n Con{_, _} _: {==}
    case 1n+d1 1n+i1 Con{_, +t} B.ExIntro{+k, hk}: qvec_at_take(d1, i1, t, B.ExIntro{k, N.nat_succ_inj(1n+Nat.add(i1, k), d1, hk)})

def qvec_at_append_l(+u: Vec.QVec(), +v: Vec.QVec(), +j: Nat, hj: N.NatLt(j, RM.vec_len(u))) ->
  {Vec.qvec_at(Vec.list_append(B.Q, u, v), j) == Vec.qvec_at(u, j) : B.Q}:
  match u j hj:
    case Nil{} _ B.ExIntro{+k, hk}: B.Empty.elim({Vec.qvec_at(v, j) == B.Q.zero() : B.Q}, N.nat_succ_ne_zero(Nat.add(j, k), hk))
    case Con{_, _} 0n _: {==}
    case Con{_, +t} 1n+j1 B.ExIntro{+k, hk}: qvec_at_append_l(t, v, j1, B.ExIntro{k, N.nat_succ_inj(1n+Nat.add(j1, k), RM.vec_len(t), hk)})

def qvec_at_append_r(+u: Vec.QVec(), +v: Vec.QVec(), +j: Nat) ->
  {Vec.qvec_at(Vec.list_append(B.Q, u, v), Nat.add(RM.vec_len(u), j)) == Vec.qvec_at(v, j) : B.Q}:
  match u:
    case Nil{}: {==}
    case Con{_, +t}: qvec_at_append_r(t, v, j)

def qvec_at_vec_lift(+d: Nat, +f: Vec.QVec(), +u: Nat, +j: Nat, +hj: N.NatLt(j, d)) ->
  {Vec.qvec_at(RM.vec_lift(d, f), idx2(d, u, j)) == Vec.qvec_at(f, u) : B.Q}:
  match f u:
    case Nil{} _: {==}
    case Con{+x, +rest} 0n:
      +hj_len = B.Eq.subst(Nat, t => N.NatLt(j, t), d, RM.vec_len(RM.vec_const(d, x)), Equal.sym(Nat, RM.vec_len(RM.vec_const(d, x)), d, RM.vec_const_len(d, x)), hj)
      Equal.trans(B.Q, Vec.qvec_at(Vec.list_append(B.Q, RM.vec_const(d, x), RM.vec_lift(d, rest)), j), Vec.qvec_at(RM.vec_const(d, x), j), x,
        qvec_at_append_l(RM.vec_const(d, x), RM.vec_lift(d, rest), j, hj_len), qvec_at_const(d, x, j, hj))
    case Con{+x, +rest} 1n+u1:
      +hr = Equal.trans(B.Q,
        Vec.qvec_at(Vec.list_append(B.Q, RM.vec_const(d, x), RM.vec_lift(d, rest)), Nat.add(d, idx2(d, u1, j))),
        Vec.qvec_at(Vec.list_append(B.Q, RM.vec_const(d, x), RM.vec_lift(d, rest)), Nat.add(RM.vec_len(RM.vec_const(d, x)), idx2(d, u1, j))),
        Vec.qvec_at(RM.vec_lift(d, rest), idx2(d, u1, j)),
        Equal.cong(Nat, B.Q, t => Vec.qvec_at(Vec.list_append(B.Q, RM.vec_const(d, x), RM.vec_lift(d, rest)), Nat.add(t, idx2(d, u1, j))),
          d, RM.vec_len(RM.vec_const(d, x)), Equal.sym(Nat, RM.vec_len(RM.vec_const(d, x)), d, RM.vec_const_len(d, x))),
        qvec_at_append_r(RM.vec_const(d, x), RM.vec_lift(d, rest), idx2(d, u1, j)))
      Equal.trans(B.Q, Vec.qvec_at(Vec.list_append(B.Q, RM.vec_const(d, x), RM.vec_lift(d, rest)), Nat.add(Nat.add(d, N.nat_mul(u1, d)), j)),
        Vec.qvec_at(Vec.list_append(B.Q, RM.vec_const(d, x), RM.vec_lift(d, rest)), Nat.add(d, idx2(d, u1, j))),
        Vec.qvec_at(rest, u1),
        Equal.cong(Nat, B.Q, t => Vec.qvec_at(Vec.list_append(B.Q, RM.vec_const(d, x), RM.vec_lift(d, rest)), t),
          Nat.add(Nat.add(d, N.nat_mul(u1, d)), j), Nat.add(d, idx2(d, u1, j)), N.nat_add_assoc(d, N.nat_mul(u1, d), j)),
        Equal.trans(B.Q, Vec.qvec_at(Vec.list_append(B.Q, RM.vec_const(d, x), RM.vec_lift(d, rest)), Nat.add(d, idx2(d, u1, j))),
          Vec.qvec_at(RM.vec_lift(d, rest), idx2(d, u1, j)), Vec.qvec_at(rest, u1), hr, qvec_at_vec_lift(d, rest, u1, j, hj)))

# Compact runtime sum environments (zero nested `DPair` boilerplate)
type SE is Data:
  MkSE{v: Vec.QVec(), a: Nat, b: Nat, c: Nat, d: Nat}

def se_v(e: SE) -> Vec.QVec(): MkSE{v, _, _, _, _} = e; v
def se_a(e: SE) -> Nat: MkSE{_, a, _, _, _} = e; a
def se_b(e: SE) -> Nat: MkSE{_, _, b, _, _} = e; b
def se_c(e: SE) -> Nat: MkSE{_, _, _, c, _} = e; c
def se_d(e: SE) -> Nat: MkSE{_, _, _, _, d} = e; d

type PESE is Data:
  MkPESE{pe: PrimeEnv, v: Vec.QVec(), a: Nat, b: Nat, c: Nat}

def pese_pe(e: PESE) -> PrimeEnv: MkPESE{pe, _, _, _, _} = e; pe
def pese_v(e: PESE) -> Vec.QVec(): MkPESE{_, v, _, _, _} = e; v
def pese_a(e: PESE) -> Nat: MkPESE{_, _, a, _, _} = e; a
def pese_b(e: PESE) -> Nat: MkPESE{_, _, _, b, _} = e; b
def pese_c(e: PESE) -> Nat: MkPESE{_, _, _, _, c} = e; c

type PEVec is Data:
  MkPEVec{pe: PrimeEnv, v: Vec.QVec(), hv: {RM.vec_len(v) == N.nat_mul(pe_q(pe), pe_q(pe)) : Nat}}

def pev_pe(x: PEVec) -> PrimeEnv: MkPEVec{pe, _, _} = x; pe
def pev_v(x: PEVec) -> Vec.QVec(): MkPEVec{_, v, _} = x; v
def pev_hv(x: PEVec) -> {RM.vec_len(pev_v(x)) == N.nat_mul(pe_q(pev_pe(x)), pe_q(pev_pe(x))) : Nat}: MkPEVec{_, _, hv} = x; hv

def qsum_congr_lt(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> B.Q, ~g: @+e: E2 -> @+i: Nat -> B.Q,
  ~heq: @+e1: E1 -> @+e2: E2 -> @+bd: Nat -> @+i: Nat -> N.NatLt(i, bd) -> B.Q.eq(f(e1, i), g(e2, i)),
  +e1: E1, +e2: E2, +bd: Nat, +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), bd)) ->
  B.Q.eq(Vec.qsum_from(~E1, ~f, e1, len, start), Vec.qsum_from(~E2, ~g, e2, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), bd,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, bd)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), bd,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), bd)}
      B.Q.add_congr(f(e1, start), g(e2, start),
        Vec.qsum_from(~E1, ~f, e1, m, 1n+start), Vec.qsum_from(~E2, ~g, e2, m, 1n+start),
        heq(e1, e2, bd, start, hs), qsum_congr_lt(~E1, ~E2, ~f, ~g, ~heq, e1, e2, bd, m, 1n+start, hle1))

def vec_take_nil(+d: Nat) -> {RM.vec_take(d, Nil{}) == Nil{} : Vec.QVec()}:
  match d:
    case 0n: {==}
    case 1n+_: {==}

def vec_sum_take_eq_qsum.step(+d1: Nat, +off: Nat, +x: Vec.QVec(), +xd: Vec.QVec(),
  hxd: {RM.vec_drop(off, x) == xd : Vec.QVec()},
  ih: B.Q.eq(RM.vec_sum(RM.vec_take(d1, RM.vec_drop(1n+off, x))), Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, d1, 1n+off))) ->
  B.Q.eq(RM.vec_sum(RM.vec_take(1n+d1, xd)), B.Q.add(Vec.qvec_at(x, off), Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, d1, 1n+off))):
  match xd hxd:
    case Nil{} +hnil:
      +h0 = Equal.trans(B.Q, Vec.qvec_at(x, off), Vec.qvec_head(RM.vec_drop(off, x)), B.Q.zero(),
        Equal.sym(B.Q, Vec.qvec_head(RM.vec_drop(off, x)), Vec.qvec_at(x, off), qvec_head_drop(off, x)),
        Equal.cong(Vec.QVec(), B.Q, Vec.qvec_head, RM.vec_drop(off, x), Nil{}, hnil))
      +ht = Equal.trans(Vec.QVec(), RM.vec_drop(1n+off, x), Vec.qvec_tail(RM.vec_drop(off, x)), Nil{},
        vec_drop_succ(off, x), Equal.cong(Vec.QVec(), Vec.QVec(), Vec.qvec_tail, RM.vec_drop(off, x), Nil{}, hnil))
      +ih0 = B.Eq.subst(Vec.QVec(), t => B.Q.eq(RM.vec_sum(RM.vec_take(d1, t)), Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, d1, 1n+off)),
        RM.vec_drop(1n+off, x), Nil{}, ht, ih)
      +hzt = B.Eq.subst(Vec.QVec(), t => B.Q.eq(RM.vec_sum(t), Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, d1, 1n+off)),
        RM.vec_take(d1, Nil{}), Nil{}, vec_take_nil(d1), ih0)
      B.Q.eq_trans(B.Q.zero(), B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.add(Vec.qvec_at(x, off), Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, d1, 1n+off)),
        B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero())),
        B.Q.add_congr(B.Q.zero(), Vec.qvec_at(x, off), B.Q.zero(), Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, d1, 1n+off),
          B.Eq.subst(B.Q, t => B.Q.eq(B.Q.zero(), t), B.Q.zero(), Vec.qvec_at(x, off), Equal.sym(B.Q, Vec.qvec_at(x, off), B.Q.zero(), h0), B.Q.eq_refl(B.Q.zero())), hzt))
    case Con{+a, +as} +hcons:
      +ha = Equal.trans(B.Q, Vec.qvec_at(x, off), Vec.qvec_head(RM.vec_drop(off, x)), a,
        Equal.sym(B.Q, Vec.qvec_head(RM.vec_drop(off, x)), Vec.qvec_at(x, off), qvec_head_drop(off, x)),
        Equal.cong(Vec.QVec(), B.Q, Vec.qvec_head, RM.vec_drop(off, x), Con{a, as}, hcons))
      +ht = Equal.trans(Vec.QVec(), RM.vec_drop(1n+off, x), Vec.qvec_tail(RM.vec_drop(off, x)), as,
        vec_drop_succ(off, x), Equal.cong(Vec.QVec(), Vec.QVec(), Vec.qvec_tail, RM.vec_drop(off, x), Con{a, as}, hcons))
      +ih1 = B.Eq.subst(Vec.QVec(), t => B.Q.eq(RM.vec_sum(RM.vec_take(d1, t)), Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, d1, 1n+off)),
        RM.vec_drop(1n+off, x), as, ht, ih)
      B.Q.add_congr(a, Vec.qvec_at(x, off), RM.vec_sum(RM.vec_take(d1, as)), Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, d1, 1n+off),
        B.Eq.subst(B.Q, t => B.Q.eq(a, t), a, Vec.qvec_at(x, off), Equal.sym(B.Q, Vec.qvec_at(x, off), a, ha), B.Q.eq_refl(a)), ih1)

def vec_sum_take_eq_qsum(+d: Nat, +off: Nat, +x: Vec.QVec()) ->
  B.Q.eq(RM.vec_sum(RM.vec_take(d, RM.vec_drop(off, x))), Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, d, off)):
  match d:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+d1: vec_sum_take_eq_qsum.step(d1, off, x, RM.vec_drop(off, x), {==}, vec_sum_take_eq_qsum(d1, 1n+off, x))

def qsum_at_idx2_zero(+d: Nat, +x: Vec.QVec(), +len: Nat, +start: Nat) ->
  {Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, len, start) ==
   Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{x, d, 0n, 0n, 0n}, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(Vec.qvec_at(x, start), t),
        Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, m, 1n+start),
        Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{x, d, 0n, 0n, 0n}, m, 1n+start),
        qsum_at_idx2_zero(d, x, m, 1n+start))

def qsum_at_idx2_drop(+d: Nat, +v1: Nat, +x: Vec.QVec(), +len: Nat, +start: Nat) ->
  {Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{RM.vec_drop(d, x), d, v1, 0n, 0n}, len, start) ==
   Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{x, d, 1n+v1, 0n, 0n}, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      +h0 = Equal.trans(B.Q, Vec.qvec_at(RM.vec_drop(d, x), idx2(d, v1, start)),
        Vec.qvec_at(x, Nat.add(d, idx2(d, v1, start))), Vec.qvec_at(x, idx2(d, 1n+v1, start)),
        qvec_at_drop(d, idx2(d, v1, start), x),
        Equal.cong(Nat, B.Q, t => Vec.qvec_at(x, t), Nat.add(d, idx2(d, v1, start)), idx2(d, 1n+v1, start),
          Equal.sym(Nat, idx2(d, 1n+v1, start), Nat.add(d, idx2(d, v1, start)), N.nat_add_assoc(d, N.nat_mul(v1, d), start))))
      Equal.trans(B.Q,
        B.Q.add(Vec.qvec_at(RM.vec_drop(d, x), idx2(d, v1, start)), Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{RM.vec_drop(d, x), d, v1, 0n, 0n}, m, 1n+start)),
        B.Q.add(Vec.qvec_at(x, idx2(d, 1n+v1, start)), Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{RM.vec_drop(d, x), d, v1, 0n, 0n}, m, 1n+start)),
        B.Q.add(Vec.qvec_at(x, idx2(d, 1n+v1, start)), Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{x, d, 1n+v1, 0n, 0n}, m, 1n+start)),
        Equal.cong(B.Q, B.Q, t => B.Q.add(t, Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{RM.vec_drop(d, x), d, v1, 0n, 0n}, m, 1n+start)),
          Vec.qvec_at(RM.vec_drop(d, x), idx2(d, v1, start)), Vec.qvec_at(x, idx2(d, 1n+v1, start)), h0),
        Equal.cong(B.Q, B.Q, t => B.Q.add(Vec.qvec_at(x, idx2(d, 1n+v1, start)), t),
          Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{RM.vec_drop(d, x), d, v1, 0n, 0n}, m, 1n+start),
          Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{x, d, 1n+v1, 0n, 0n}, m, 1n+start),
          qsum_at_idx2_drop(d, v1, x, m, 1n+start)))

def qvec_at_vec_avg(+n: Nat, +d: Nat, +x: Vec.QVec(), +v: Nat, hv: N.NatLt(v, n)) ->
  B.Q.eq(Vec.qvec_at(RM.vec_avg(n, d, x), v),
         B.Q.mul(N.q_inv_nat(d), Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{x, d, v, 0n, 0n}, d, 0n))):
  match n v hv:
    case 0n _ B.ExIntro{+k, hk}:
      B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.mul(N.q_inv_nat(d), Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{x, d, v, 0n, 0n}, d, 0n))),
        N.nat_succ_ne_zero(Nat.add(v, k), hk))
    case 1n+_ 0n _:
      +h = B.Eq.subst(B.Q, t => B.Q.eq(RM.vec_sum(RM.vec_take(d, x)), t),
        Vec.qsum_from(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), x, d, 0n),
        Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{x, d, 0n, 0n, 0n}, d, 0n),
        qsum_at_idx2_zero(d, x, d, 0n), vec_sum_take_eq_qsum(d, 0n, x))
      B.Q.mul_congr_r(N.q_inv_nat(d), RM.vec_sum(RM.vec_take(d, x)),
        Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{x, d, 0n, 0n, 0n}, d, 0n), h)
    case 1n+n1 1n+v1 B.ExIntro{+k, hk}:
      +ih = qvec_at_vec_avg(n1, d, RM.vec_drop(d, x), v1, B.ExIntro{k, N.nat_succ_inj(1n+Nat.add(v1, k), n1, hk)})
      B.Eq.subst(B.Q, t => B.Q.eq(Vec.qvec_at(RM.vec_avg(n1, d, RM.vec_drop(d, x)), v1), B.Q.mul(N.q_inv_nat(d), t)),
        Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{RM.vec_drop(d, x), d, v1, 0n, 0n}, d, 0n),
        Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{x, d, 1n+v1, 0n, 0n}, d, 0n),
        qsum_at_idx2_drop(d, v1, x, d, 0n), ih)

# Canonical affine neighbor sum: `T_sum(E, f, x1, x2, rem, y1) = sum_{i=y1}^{y1+rem-1} f(i, -(x1*i+x2))`
def affine_T_sum(+E: PrimeEnv, +f: Vec.QVec(), +x1: Nat, +x2: Nat, +rem: Nat, +y1: Nat) -> B.Q:
  Vec.qsum_from(~PESE, ~(+e => +i => Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), i, pf_target(pese_pe(e), pese_a(e), pese_b(e), i)))),
    MkPESE{E, f, x1, x2, 0n}, rem, y1)

def qdot_affine_W_blocks(+E: PrimeEnv, +x1: Nat, +x2: Nat, +hx1: N.NatLt(x1, pe_q(E)), +hx2: N.NatLt(x2, pe_q(E)),
  +rem: Nat, +y1: Nat, +f: Vec.QVec(),
  +hf: {RM.vec_len(f) == N.nat_mul(pe_q(E), pe_q(E)) : Nat},
  hsum: {Nat.add(y1, rem) == pe_q(E) : Nat}) ->
  B.Q.eq(Vec.qdot(affine_W_row_blocks(E, x1, x2, rem, y1), RM.vec_drop(N.nat_mul(y1, pe_q(E)), f)),
         B.Q.mul(N.q_inv_nat(pe_q(E)), affine_T_sum(E, f, x1, x2, rem, y1))):
  match rem hsum:
    case 0n _: B.Q.eq_sym(B.Q.mul(N.q_inv_nat(pe_q(E)), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(N.q_inv_nat(pe_q(E))))
    case 1n+r1 +hs1:
      +q = pe_q(E); +qi = N.q_inv_nat(q); +t = pf_target(E, x1, x2, y1)
      +frem = RM.vec_drop(N.nat_mul(y1, q), f)
      +hfrem_len = RM.vec_drop_len(N.nat_mul(y1, q), N.nat_mul(1n+r1, q), f,
        Equal.trans(Nat, RM.vec_len(f), N.nat_mul(q, q), Nat.add(N.nat_mul(y1, q), N.nat_mul(1n+r1, q)), hf,
          Equal.trans(Nat, N.nat_mul(q, q), N.nat_mul(Nat.add(y1, 1n+r1), q), Nat.add(N.nat_mul(y1, q), N.nat_mul(1n+r1, q)),
            Equal.cong(Nat, Nat, s => N.nat_mul(s, q), q, Nat.add(y1, 1n+r1), Equal.sym(Nat, Nat.add(y1, 1n+r1), q, hs1)),
            N.nat_mul_add_r(y1, 1n+r1, q))))
      +f0 = RM.vec_take(q, frem); +fr = RM.vec_drop(q, frem)
      +hf0_len = RM.vec_take_len(q, N.nat_mul(r1, q), frem, hfrem_len)
      +blk = Vec.qvec_scale(qi, Mat.qvec_basis(q, t)); +rest = affine_W_row_blocks(E, x1, x2, r1, 1n+y1)
      +hblk_len = Equal.trans(Nat, RM.vec_len(blk), RM.vec_len(Mat.qvec_basis(q, t)), RM.vec_len(f0),
        Vec.qvec_scale_len(qi, Mat.qvec_basis(q, t)),
        Equal.trans(Nat, RM.vec_len(Mat.qvec_basis(q, t)), q, RM.vec_len(f0), Mat.qvec_basis_len(q, t), Equal.sym(Nat, RM.vec_len(f0), q, hf0_len)))
      +hsplit = Equal.cong(Vec.QVec(), B.Q, s => Vec.qdot(Vec.list_append(B.Q, blk, rest), s), Vec.list_append(B.Q, f0, fr), frem, RM.vec_take_drop_append(q, frem))
      +hd1 = B.Eq.subst(B.Q, s => B.Q.eq(s, B.Q.add(Vec.qdot(blk, f0), Vec.qdot(rest, fr))),
        Vec.qdot(Vec.list_append(B.Q, blk, rest), Vec.list_append(B.Q, f0, fr)), Vec.qdot(Vec.list_append(B.Q, blk, rest), frem),
        hsplit, Vec.qdot_append(blk, rest, f0, fr, hblk_len))
      +hy1_lt = {B.ExIntro{r1, Equal.trans(Nat, 1n+Nat.add(y1, r1), Nat.add(y1, 1n+r1), q,
        Equal.sym(Nat, Nat.add(y1, 1n+r1), 1n+Nat.add(y1, r1), N.nat_add_succ_r(y1, r1)), hs1)} : N.NatLt(y1, q)}
      +ht_lt = pf_target_lt(E, x1, x2, y1, hx1, hx2, hy1_lt)
      +hf0_at = Equal.trans(B.Q, Vec.qvec_at(f0, t), Vec.qvec_at(frem, t), Vec.qvec_at(f, idx2(q, y1, t)),
        qvec_at_take(q, t, frem, ht_lt), qvec_at_drop(N.nat_mul(y1, q), t, f))
      +hhead = B.Eq.subst(B.Q, s => B.Q.eq(Vec.qdot(blk, f0), B.Q.mul(qi, s)), Vec.qvec_at(f0, t), Vec.qvec_at(f, idx2(q, y1, t)), hf0_at,
        B.Q.eq_trans(Vec.qdot(blk, f0), B.Q.mul(qi, Vec.qdot(Mat.qvec_basis(q, t), f0)), B.Q.mul(qi, Vec.qvec_at(f0, t)),
          Vec.qdot_scale_l(qi, Mat.qvec_basis(q, t), f0), B.Q.mul_congr_r(qi, Vec.qdot(Mat.qvec_basis(q, t), f0), Vec.qvec_at(f0, t), qdot_basis(q, t, f0, hf0_len))))
      +hdrop_eq = Equal.trans(Vec.QVec(), fr, RM.vec_drop(Nat.add(N.nat_mul(y1, q), q), f), RM.vec_drop(N.nat_mul(1n+y1, q), f),
        Equal.sym(Vec.QVec(), RM.vec_drop(Nat.add(N.nat_mul(y1, q), q), f), fr, vec_drop_add(N.nat_mul(y1, q), q, f)),
        Equal.cong(Nat, Vec.QVec(), s => RM.vec_drop(s, f), Nat.add(N.nat_mul(y1, q), q), Nat.add(q, N.nat_mul(y1, q)), N.nat_add_comm(N.nat_mul(y1, q), q)))
      +hs_next = Equal.trans(Nat, Nat.add(1n+y1, r1), Nat.add(y1, 1n+r1), q,
        Equal.sym(Nat, Nat.add(y1, 1n+r1), 1n+Nat.add(y1, r1), N.nat_add_succ_r(y1, r1)), hs1)
      +htail = B.Eq.subst(Vec.QVec(), s => B.Q.eq(Vec.qdot(rest, s), B.Q.mul(qi, affine_T_sum(E, f, x1, x2, r1, 1n+y1))),
        RM.vec_drop(N.nat_mul(1n+y1, q), f), fr, Equal.sym(Vec.QVec(), fr, RM.vec_drop(N.nat_mul(1n+y1, q), f), hdrop_eq),
        qdot_affine_W_blocks(E, x1, x2, hx1, hx2, r1, 1n+y1, f, hf, hs_next))
      +ft = Vec.qvec_at(f, idx2(q, y1, t)); +fs = affine_T_sum(E, f, x1, x2, r1, 1n+y1)
      B.Q.eq_trans(Vec.qdot(Vec.list_append(B.Q, blk, rest), frem), B.Q.add(Vec.qdot(blk, f0), Vec.qdot(rest, fr)), B.Q.mul(qi, B.Q.add(ft, fs)), hd1,
        B.Q.eq_trans(B.Q.add(Vec.qdot(blk, f0), Vec.qdot(rest, fr)), B.Q.add(B.Q.mul(qi, ft), B.Q.mul(qi, fs)), B.Q.mul(qi, B.Q.add(ft, fs)),
          B.Q.add_congr(Vec.qdot(blk, f0), B.Q.mul(qi, ft), Vec.qdot(rest, fr), B.Q.mul(qi, fs), hhead, htail),
          B.Q.eq_sym(B.Q.mul(qi, B.Q.add(ft, fs)), B.Q.add(B.Q.mul(qi, ft), B.Q.mul(qi, fs)), B.Q.mul_add(qi, ft, fs))))

def qvec_at_mat_vec_W.go(+E: PrimeEnv, +rem: Nat, +off: Nat, +f: Vec.QVec(), +v: Nat, hv: N.NatLt(v, rem)) ->
  {Vec.qvec_at(RM.mat_vec(affine_W.go(E, rem, off), f), v) ==
   Vec.qdot(affine_W_row_blocks(E, FF.nat_div_q(pe_q0(E), Nat.add(off, v)), FF.nat_rem(pe_q0(E), Nat.add(off, v)), pe_q(E), 0n), f) : B.Q}:
  match rem v hv:
    case 0n _ B.ExIntro{+d, hd}:
      B.Empty.elim({B.Q.zero() == Vec.qdot(affine_W_row_blocks(E, FF.nat_div_q(pe_q0(E), Nat.add(off, v)), FF.nat_rem(pe_q0(E), Nat.add(off, v)), pe_q(E), 0n), f) : B.Q},
        N.nat_succ_ne_zero(Nat.add(v, d), hd))
    case 1n+_ 0n _:
      Equal.cong(Nat, B.Q, t => Vec.qdot(affine_W_row_blocks(E, FF.nat_div_q(pe_q0(E), t), FF.nat_rem(pe_q0(E), t), pe_q(E), 0n), f),
        off, Nat.add(off, 0n), Equal.sym(Nat, Nat.add(off, 0n), off, N.nat_add_zero_r(off)))
    case 1n+r1 1n+v1 B.ExIntro{+d, hd}:
      Equal.trans(B.Q, Vec.qvec_at(RM.mat_vec(affine_W.go(E, r1, 1n+off), f), v1),
        Vec.qdot(affine_W_row_blocks(E, FF.nat_div_q(pe_q0(E), Nat.add(1n+off, v1)), FF.nat_rem(pe_q0(E), Nat.add(1n+off, v1)), pe_q(E), 0n), f),
        Vec.qdot(affine_W_row_blocks(E, FF.nat_div_q(pe_q0(E), Nat.add(off, 1n+v1)), FF.nat_rem(pe_q0(E), Nat.add(off, 1n+v1)), pe_q(E), 0n), f),
        qvec_at_mat_vec_W.go(E, r1, 1n+off, f, v1, B.ExIntro{d, N.nat_succ_inj(1n+Nat.add(v1, d), r1, hd)}),
        Equal.cong(Nat, B.Q, t => Vec.qdot(affine_W_row_blocks(E, FF.nat_div_q(pe_q0(E), t), FF.nat_rem(pe_q0(E), t), pe_q(E), 0n), f),
          1n+Nat.add(off, v1), Nat.add(off, 1n+v1), Equal.sym(Nat, Nat.add(off, 1n+v1), 1n+Nat.add(off, v1), N.nat_add_succ_r(off, v1))))

def qvec_at_mat_vec_W(+E: PrimeEnv, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(pe_q(E), pe_q(E)) : Nat},
  +x1: Nat, +x2: Nat, +hx1: N.NatLt(x1, pe_q(E)), +hx2: N.NatLt(x2, pe_q(E))) ->
  B.Q.eq(Vec.qvec_at(RM.mat_vec(affine_W(E), f), idx2(pe_q(E), x1, x2)),
         B.Q.mul(N.q_inv_nat(pe_q(E)), affine_T_sum(E, f, x1, x2, pe_q(E), 0n))):
  +q = pe_q(E); +q0 = pe_q0(E); +hq0 = pe_q0_succ(E); +v = idx2(q, x1, x2)
  +hv = idx2_lt(q, q, x1, x2, hx1, hx2)
  +hx20 = B.Eq.subst(Nat, t => N.NatLt(x2, t), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0), hx2)
  +hv0 = Equal.cong(Nat, Nat, t => idx2(t, x1, x2), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0))
  +hpair = idx2_div_rem(q0, x1, x2, hx20)
  +hdx1 = Equal.trans(Nat, FF.nat_div_q(q0, v), FF.nat_div_q(q0, idx2(1n+q0, x1, x2)), x1,
    Equal.cong(Nat, Nat, t => FF.nat_div_q(q0, t), v, idx2(1n+q0, x1, x2), hv0),
    B.PAnd.fst(&2, &2, {FF.nat_div_q(q0, idx2(1n+q0, x1, x2)) == x1 : Nat}, {FF.nat_rem(q0, idx2(1n+q0, x1, x2)) == x2 : Nat}, hpair))
  +hdx2 = Equal.trans(Nat, FF.nat_rem(q0, v), FF.nat_rem(q0, idx2(1n+q0, x1, x2)), x2,
    Equal.cong(Nat, Nat, t => FF.nat_rem(q0, t), v, idx2(1n+q0, x1, x2), hv0),
    B.PAnd.snd(&2, &2, {FF.nat_div_q(q0, idx2(1n+q0, x1, x2)) == x1 : Nat}, {FF.nat_rem(q0, idx2(1n+q0, x1, x2)) == x2 : Nat}, hpair))
  +hrow = Equal.trans(B.Q, Vec.qvec_at(RM.mat_vec(affine_W(E), f), v),
    Vec.qdot(affine_W_row_blocks(E, FF.nat_div_q(q0, v), FF.nat_rem(q0, v), q, 0n), f),
    Vec.qdot(affine_W_row_blocks(E, x1, x2, q, 0n), f),
    qvec_at_mat_vec_W.go(E, N.nat_mul(q, q), 0n, f, v, hv),
    Equal.trans(B.Q, Vec.qdot(affine_W_row_blocks(E, FF.nat_div_q(q0, v), FF.nat_rem(q0, v), q, 0n), f),
      Vec.qdot(affine_W_row_blocks(E, x1, FF.nat_rem(q0, v), q, 0n), f),
      Vec.qdot(affine_W_row_blocks(E, x1, x2, q, 0n), f),
      Equal.cong(Nat, B.Q, s => Vec.qdot(affine_W_row_blocks(E, s, FF.nat_rem(q0, v), q, 0n), f), FF.nat_div_q(q0, v), x1, hdx1),
      Equal.cong(Nat, B.Q, s => Vec.qdot(affine_W_row_blocks(E, x1, s, q, 0n), f), FF.nat_rem(q0, v), x2, hdx2)))
  B.Eq.subst(B.Q, s => B.Q.eq(s, B.Q.mul(N.q_inv_nat(q), affine_T_sum(E, f, x1, x2, q, 0n))),
    Vec.qdot(affine_W_row_blocks(E, x1, x2, q, 0n), f), Vec.qvec_at(RM.mat_vec(affine_W(E), f), v),
    Equal.sym(B.Q, Vec.qvec_at(RM.mat_vec(affine_W(E), f), v), Vec.qdot(affine_W_row_blocks(E, x1, x2, q, 0n), f), hrow),
    qdot_affine_W_blocks(E, x1, x2, hx1, hx2, q, 0n, f, hf, {==}))

def affine_W_def.sum(+E: PrimeEnv, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(pe_q(E), pe_q(E)) : Nat},
  +v: Nat, +x1: Nat, +x2: Nat, +hv: N.NatLt(v, N.nat_mul(pe_q(E), pe_q(E))),
  +hx1: N.NatLt(x1, pe_q(E)), +hx2: N.NatLt(x2, pe_q(E)), +hv_rec: {idx2(pe_q(E), x1, x2) == v : Nat},
  +rem: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, rem), pe_q(E))) ->
  B.Q.eq(
    Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))),
      MkSE{RM.mat_vec(affine_A_hat(E), RM.vec_lift(pe_q(E), f)), pe_q(E), v, 0n, 0n}, rem, start),
    affine_T_sum(E, f, x1, x2, rem, start)):
  match rem hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+r1 B.ExIntro{+d, +hd}:
      +q = pe_q(E); +n = N.nat_mul(q, q); +nd = N.nat_mul(n, q)
      +lf = RM.vec_lift(q, f); +Alf = RM.mat_vec(affine_A_hat(E), lf)
      +hlf = RM.vec_lift_len_of(n, q, f, hf)
      +hi = {B.ExIntro{Nat.add(r1, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(r1, d)), Nat.add(Nat.add(start, 1n+r1), d), q,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(r1, d)), 1n+Nat.add(Nat.add(start, r1), d), Nat.add(Nat.add(start, 1n+r1), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(r1, d)), Nat.add(Nat.add(start, r1), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, r1), d), Nat.add(start, Nat.add(r1, d)), N.nat_add_assoc(start, r1, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, r1), Nat.add(start, 1n+r1),
              Equal.sym(Nat, Nat.add(start, 1n+r1), 1n+Nat.add(start, r1), N.nat_add_succ_r(start, r1)))), hd)} : N.NatLt(start, q)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, r1), d), Nat.add(Nat.add(start, 1n+r1), d), q,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, r1), Nat.add(start, 1n+r1),
          Equal.sym(Nat, Nat.add(start, 1n+r1), 1n+Nat.add(start, r1), N.nat_add_succ_r(start, r1))), hd)} : N.NatLe(Nat.add(1n+start, r1), q)}
      +hvi_lt = idx2_lt(n, q, v, start, hv, hi)
      +h1 = qvec_at_mat_vec_perm(~PrimeEnv, ~affine_rot, E, nd, lf, hlf, idx2(q, v, start), hvi_lt)
      +hrot = Equal.trans(Nat, affine_rot(E, idx2(q, v, start)), affine_rot(E, idx2(q, idx2(q, x1, x2), start)),
        idx2(q, idx2(q, start, pf_target(E, x1, x2, start)), x1),
        Equal.cong(Nat, Nat, t => affine_rot(E, idx2(q, t, start)), v, idx2(q, x1, x2), Equal.sym(Nat, idx2(q, x1, x2), v, hv_rec)),
        affine_rot_triple(E, x1, x2, start, hx1, hx2, hi))
      +h2 = Equal.trans(B.Q, Vec.qvec_at(lf, affine_rot(E, idx2(q, v, start))),
        Vec.qvec_at(lf, idx2(q, idx2(q, start, pf_target(E, x1, x2, start)), x1)),
        Vec.qvec_at(f, idx2(q, start, pf_target(E, x1, x2, start))),
        Equal.cong(Nat, B.Q, t => Vec.qvec_at(lf, t), affine_rot(E, idx2(q, v, start)), idx2(q, idx2(q, start, pf_target(E, x1, x2, start)), x1), hrot),
        qvec_at_vec_lift(q, f, idx2(q, start, pf_target(E, x1, x2, start)), x1, hx1))
      +hhead = B.Eq.subst(B.Q, t => B.Q.eq(Vec.qvec_at(Alf, idx2(q, v, start)), t),
        Vec.qvec_at(lf, affine_rot(E, idx2(q, v, start))), Vec.qvec_at(f, idx2(q, start, pf_target(E, x1, x2, start))), h2, h1)
      B.Q.add_congr(Vec.qvec_at(Alf, idx2(q, v, start)), Vec.qvec_at(f, idx2(q, start, pf_target(E, x1, x2, start))),
        Vec.qsum_from(~SE, ~(+e => +i => Vec.qvec_at(se_v(e), idx2(se_a(e), se_b(e), i))), MkSE{Alf, q, v, 0n, 0n}, r1, 1n+start),
        affine_T_sum(E, f, x1, x2, r1, 1n+start),
        hhead, affine_W_def.sum(E, f, hf, v, x1, x2, hv, hx1, hx2, hv_rec, r1, 1n+start, hle1))

def affine_W_def(+E: PrimeEnv, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(pe_q(E), pe_q(E)) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(affine_W(E), f), RM.vec_avg(N.nat_mul(pe_q(E), pe_q(E)), pe_q(E), RM.mat_vec(affine_A_hat(E), RM.vec_lift(pe_q(E), f)))):
  +q = pe_q(E); +n = N.nat_mul(q, q)
  qvec_eq_of_at(~PEVec, ~(+e => N.nat_mul(pe_q(pev_pe(e)), pe_q(pev_pe(e)))),
    ~(+e => RM.mat_vec(affine_W(pev_pe(e)), pev_v(e))),
    ~(+e => RM.vec_avg(N.nat_mul(pe_q(pev_pe(e)), pe_q(pev_pe(e))), pe_q(pev_pe(e)), RM.mat_vec(affine_A_hat(pev_pe(e)), RM.vec_lift(pe_q(pev_pe(e)), pev_v(e))))),
    ~(+e => +v => hv =>
      +E0 = pev_pe(e); +f0 = pev_v(e); +hf0 = pev_hv(e); +q1 = pe_q(E0); +n1 = N.nat_mul(q1, q1); +q0 = pe_q0(E0); +hq0 = pe_q0_succ(E0)
      +Alf = RM.mat_vec(affine_A_hat(E0), RM.vec_lift(q1, f0)); +Wf = RM.mat_vec(affine_W(E0), f0); +avg = RM.vec_avg(n1, q1, Alf)
      +x1 = FF.nat_div_q(q0, v); +x2 = FF.nat_rem(q0, v)
      +hv0 = B.Eq.subst(Nat, t => N.NatLt(v, N.nat_mul(q1, t)), q1, 1n+q0, Equal.sym(Nat, 1n+q0, q1, hq0), hv)
      +hx1 = div_q_lt(q0, q1, v, hv0)
      +hx2 = B.Eq.subst(Nat, t => N.NatLt(x2, t), 1n+q0, q1, hq0, FF.nat_rem_lt(q0, v))
      +hv_rec = Equal.trans(Nat, idx2(q1, x1, x2), idx2(1n+q0, x1, x2), v,
        Equal.cong(Nat, Nat, t => idx2(t, x1, x2), q1, 1n+q0, Equal.sym(Nat, 1n+q0, q1, hq0)), idx2_reconstruct(q0, v))
      +hL = B.Eq.subst(Nat, t => B.Q.eq(Vec.qvec_at(Wf, t), B.Q.mul(N.q_inv_nat(q1), affine_T_sum(E0, f0, x1, x2, q1, 0n))),
        idx2(q1, x1, x2), v, hv_rec, qvec_at_mat_vec_W(E0, f0, hf0, x1, x2, hx1, hx2))
      +hR = B.Q.eq_trans(Vec.qvec_at(avg, v),
        B.Q.mul(N.q_inv_nat(q1), Vec.qsum_from(~SE, ~(+s => +i => Vec.qvec_at(se_v(s), idx2(se_a(s), se_b(s), i))), MkSE{Alf, q1, v, 0n, 0n}, q1, 0n)),
        B.Q.mul(N.q_inv_nat(q1), affine_T_sum(E0, f0, x1, x2, q1, 0n)),
        qvec_at_vec_avg(n1, q1, Alf, v, hv),
        B.Q.mul_congr_r(N.q_inv_nat(q1),
          Vec.qsum_from(~SE, ~(+s => +i => Vec.qvec_at(se_v(s), idx2(se_a(s), se_b(s), i))), MkSE{Alf, q1, v, 0n, 0n}, q1, 0n),
          affine_T_sum(E0, f0, x1, x2, q1, 0n),
          affine_W_def.sum(E0, f0, hf0, v, x1, x2, hv, hx1, hx2, hv_rec, q1, 0n, N.nat_le_refl(q1))))
      B.Q.eq_trans(Vec.qvec_at(Wf, v), B.Q.mul(N.q_inv_nat(q1), affine_T_sum(E0, f0, x1, x2, q1, 0n)), Vec.qvec_at(avg, v),
        hL, B.Q.eq_sym(Vec.qvec_at(avg, v), B.Q.mul(N.q_inv_nat(q1), affine_T_sum(E0, f0, x1, x2, q1, 0n)), hR))),
    MkPEVec{E, f, hf}, RM.mat_vec_len(n, n, affine_W(E), f, affine_W_shape(E)), RM.vec_avg_len(n, q, RM.mat_vec(affine_A_hat(E), RM.vec_lift(q, f))))

def affine_rot_graph(+E: PrimeEnv) -> RM.RotGraph:
  +q = pe_q(E); +n = N.nat_mul(q, q); +nd = N.nat_mul(n, q)
  RM.MkRotGraph{
    n, q, pe_qsq_ge1(q, pe_q_ge1(E)), pe_q_ge1(E),
    affine_A_hat(E),
    perm_mat_shape(~PrimeEnv, ~affine_rot, E, nd),
    affine_A_hat_sym(E),
    affine_A_hat_inv(E),
    affine_A_hat_ones(E),
    affine_W(E),
    affine_W_shape(E),
    +f => hf => affine_W_def(E, f, hf)
  }

def affine_rot_graph_n(+E: PrimeEnv) -> {RM.RotGraph.n(affine_rot_graph(E)) == N.nat_mul(pe_q(E), pe_q(E)) : Nat}:
  {==}

def affine_rot_graph_d(+E: PrimeEnv) -> {RM.RotGraph.d(affine_rot_graph(E)) == pe_q(E) : Nat}:
  {==}

def affine_rot_graph_W(+E: PrimeEnv) -> {RM.RotGraph.W(affine_rot_graph(E)) == affine_W(E) : Vec.QMat()}:
  {==}

# ----------------------------------------------------------------------------
# 3. Finite-Sum Combinatorics: Splitting, Kronecker Delta & Bijection Invariance
# ----------------------------------------------------------------------------

def qsum_from_nonneg(~Env: Data, ~f: @+e: Env -> @+i: Nat -> B.Q,
  ~hnn: @+e: Env -> @+i: Nat -> B.Q.nonneg(f(e, i)),
  +e: Env, +len: Nat, +start: Nat) -> B.Q.nonneg(Vec.qsum_from(~Env, ~f, e, len, start)):
  match len:
    case 0n: B.Q.nonneg_zero()
    case 1n+m: B.Q.add_nonneg(f(e, start), Vec.qsum_from(~Env, ~f, e, m, 1n+start),
      hnn(e, start), qsum_from_nonneg(~Env, ~f, ~hnn, e, m, 1n+start))

def qsum_from_const(+c: B.Q, +len: Nat, +start: Nat) ->
  B.Q.eq(Vec.qsum_from(~B.Q, ~(+x => _ => x), c, len, start), B.Q.mul(N.q_of_nat(len), c)):
  match len:
    case 0n: B.Q.eq_sym(B.Q.mul(B.Q.zero(), c), B.Q.zero(), B.Q.mul_zero_l(c))
    case 1n+m:
      R.Ring.q_eq_ideal({Con{c, Con{Vec.qsum_from(~B.Q, ~(+x => _ => x), c, m, 1n+start), Con{N.q_of_nat(m), Con{N.q_of_nat(1n+m), Nil{}}}}} : R.QEnv()},
        R.QAdd{R.QV{0}, R.QV{1}}, R.QMul{R.QV{3}, R.QV{0}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{2}, R.QV{0}}, qsum_from_const(c, m, 1n+start)},
        Con{R.EqHyp{R.QNeg{R.QV{0}}, R.QV{3}, R.QAdd{R.QC{B.Q.one()}, R.QV{2}}, N.q_of_nat_succ(m)}, Nil{}}}, {==})

def qsum_from_split(~Env: Data, ~f: @+e: Env -> @+i: Nat -> B.Q, +e: Env, +a: Nat, +b: Nat, +start: Nat) ->
  B.Q.eq(Vec.qsum_from(~Env, ~f, e, Nat.add(a, b), start),
         B.Q.add(Vec.qsum_from(~Env, ~f, e, a, start), Vec.qsum_from(~Env, ~f, e, b, Nat.add(start, a)))):
  match a:
    case 0n:
      +hs = Equal.cong(Nat, B.Q, t => Vec.qsum_from(~Env, ~f, e, b, t), start, Nat.add(start, 0n), Equal.sym(Nat, Nat.add(start, 0n), start, N.nat_add_zero_r(start)))
      B.Q.eq_sym(B.Q.add(B.Q.zero(), Vec.qsum_from(~Env, ~f, e, b, Nat.add(start, 0n))), Vec.qsum_from(~Env, ~f, e, b, start),
        B.Eq.subst(B.Q, t => B.Q.eq(B.Q.add(B.Q.zero(), t), Vec.qsum_from(~Env, ~f, e, b, start)),
          Vec.qsum_from(~Env, ~f, e, b, start), Vec.qsum_from(~Env, ~f, e, b, Nat.add(start, 0n)), hs,
          B.Q.add_zero_l(Vec.qsum_from(~Env, ~f, e, b, start))))
    case 1n+a1:
      +x = f(e, start)
      +s1 = Vec.qsum_from(~Env, ~f, e, a1, 1n+start)
      +s2 = Vec.qsum_from(~Env, ~f, e, b, Nat.add(1n+start, a1))
      +s2r = Vec.qsum_from(~Env, ~f, e, b, Nat.add(start, 1n+a1))
      +hs2 = Equal.cong(Nat, B.Q, t => Vec.qsum_from(~Env, ~f, e, b, t), 1n+Nat.add(start, a1), Nat.add(start, 1n+a1),
        Equal.sym(Nat, Nat.add(start, 1n+a1), 1n+Nat.add(start, a1), N.nat_add_succ_r(start, a1)))
      +ih = B.Eq.subst(B.Q, t => B.Q.eq(Vec.qsum_from(~Env, ~f, e, Nat.add(a1, b), 1n+start), B.Q.add(s1, t)), s2, s2r, hs2,
        qsum_from_split(~Env, ~f, e, a1, b, 1n+start))
      B.Q.eq_trans(B.Q.add(x, Vec.qsum_from(~Env, ~f, e, Nat.add(a1, b), 1n+start)),
        B.Q.add(x, B.Q.add(s1, s2r)), B.Q.add(B.Q.add(x, s1), s2r),
        B.Q.add_congr(x, x, Vec.qsum_from(~Env, ~f, e, Nat.add(a1, b), 1n+start), B.Q.add(s1, s2r), B.Q.eq_refl(x), ih),
        B.Q.eq_sym(B.Q.add(B.Q.add(x, s1), s2r), B.Q.add(x, B.Q.add(s1, s2r)), B.Q.add_assoc(x, s1, s2r)))

def qsum_i_congr_from(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> @+j: Nat -> B.Q, ~g: @+e: E2 -> @+j: Nat -> B.Q,
  ~heq: @+e1: E1 -> @+e2: E2 -> @+i: Nat -> @+bd: Nat -> @+j: Nat -> N.NatLt(j, bd) -> B.Q.eq(f(e1, i, j), g(e2, j)),
  +e1: E1, +e2: E2, +i: Nat, +bd: Nat, +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), bd)) ->
  B.Q.eq(Vec.qsum_i(~E1, ~f, e1, i, len, start), Vec.qsum_from(~E2, ~g, e2, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), bd,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, bd)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), bd,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), bd)}
      B.Q.add_congr(f(e1, i, start), g(e2, start),
        Vec.qsum_i(~E1, ~f, e1, i, m, 1n+start), Vec.qsum_from(~E2, ~g, e2, m, 1n+start),
        heq(e1, e2, i, bd, start, hs), qsum_i_congr_from(~E1, ~E2, ~f, ~g, ~heq, e1, e2, i, bd, m, 1n+start, hle1))

def qsum_j_congr_from(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> @+j: Nat -> B.Q, ~g: @+e: E2 -> @+i: Nat -> B.Q,
  ~heq: @+e1: E1 -> @+e2: E2 -> @+j: Nat -> @+bd: Nat -> @+i: Nat -> N.NatLt(i, bd) -> B.Q.eq(f(e1, i, j), g(e2, i)),
  +e1: E1, +e2: E2, +j: Nat, +bd: Nat, +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), bd)) ->
  B.Q.eq(Vec.qsum_j(~E1, ~f, e1, j, len, start), Vec.qsum_from(~E2, ~g, e2, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), bd,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, bd)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), bd,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), bd)}
      B.Q.add_congr(f(e1, start, j), g(e2, start),
        Vec.qsum_j(~E1, ~f, e1, j, m, 1n+start), Vec.qsum_from(~E2, ~g, e2, m, 1n+start),
        heq(e1, e2, j, bd, start, hs), qsum_j_congr_from(~E1, ~E2, ~f, ~g, ~heq, e1, e2, j, bd, m, 1n+start, hle1))

def qsum_ij_congr_from(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> @+j: Nat -> B.Q, ~g: @+e: E2 -> @+i: Nat -> B.Q,
  ~hrow: @+e1: E1 -> @+e2: E2 -> @+n2: Nat -> @+bd: Nat -> @+i: Nat -> N.NatLt(i, bd) -> B.Q.eq(Vec.qsum_i(~E1, ~f, e1, i, n2, 0n), g(e2, i)),
  +e1: E1, +e2: E2, +bd: Nat, +len: Nat, +start: Nat, +n2: Nat, hle: N.NatLe(Nat.add(start, len), bd)) ->
  B.Q.eq(Vec.qsum_ij(~E1, ~f, e1, len, start, n2, 0n), Vec.qsum_from(~E2, ~g, e2, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), bd,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, bd)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), bd,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), bd)}
      B.Q.add_congr(Vec.qsum_i(~E1, ~f, e1, start, n2, 0n), g(e2, start),
        Vec.qsum_ij(~E1, ~f, e1, m, 1n+start, n2, 0n), Vec.qsum_from(~E2, ~g, e2, m, 1n+start),
        hrow(e1, e2, n2, bd, start, hs), qsum_ij_congr_from(~E1, ~E2, ~f, ~g, ~hrow, e1, e2, bd, m, 1n+start, n2, hle1))

def qsum_ji_congr_from(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> @+j: Nat -> B.Q, ~g: @+e: E2 -> @+j: Nat -> B.Q,
  ~hcol: @+e1: E1 -> @+e2: E2 -> @+n1: Nat -> @+bd: Nat -> @+j: Nat -> N.NatLt(j, bd) -> B.Q.eq(Vec.qsum_j(~E1, ~f, e1, j, n1, 0n), g(e2, j)),
  +e1: E1, +e2: E2, +bd: Nat, +n1: Nat, +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), bd)) ->
  B.Q.eq(Vec.qsum_ji(~E1, ~f, e1, n1, 0n, len, start), Vec.qsum_from(~E2, ~g, e2, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), bd,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, bd)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), bd,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), bd)}
      B.Q.add_congr(Vec.qsum_j(~E1, ~f, e1, start, n1, 0n), g(e2, start),
        Vec.qsum_ji(~E1, ~f, e1, n1, 0n, m, 1n+start), Vec.qsum_from(~E2, ~g, e2, m, 1n+start),
        hcol(e1, e2, n1, bd, start, hs), qsum_ji_congr_from(~E1, ~E2, ~f, ~g, ~hcol, e1, e2, bd, n1, m, 1n+start, hle1))

def qsum_i_congr_lt(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> @+j: Nat -> B.Q, ~g: @+e: E2 -> @+i: Nat -> @+j: Nat -> B.Q,
  ~heq: @+e1: E1 -> @+e2: E2 -> @+bd1: Nat -> @+bd2: Nat -> @+i: Nat -> @+j: Nat -> N.NatLt(i, bd1) -> N.NatLt(j, bd2) -> B.Q.eq(f(e1, i, j), g(e2, i, j)),
  +e1: E1, +e2: E2, +bd1: Nat, +bd2: Nat, +i: Nat, +hi: N.NatLt(i, bd1), +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), bd2)) ->
  B.Q.eq(Vec.qsum_i(~E1, ~f, e1, i, len, start), Vec.qsum_i(~E2, ~g, e2, i, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), bd2,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, bd2)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), bd2,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), bd2)}
      B.Q.add_congr(f(e1, i, start), g(e2, i, start),
        Vec.qsum_i(~E1, ~f, e1, i, m, 1n+start), Vec.qsum_i(~E2, ~g, e2, i, m, 1n+start),
        heq(e1, e2, bd1, bd2, i, start, hi, hs), qsum_i_congr_lt(~E1, ~E2, ~f, ~g, ~heq, e1, e2, bd1, bd2, i, hi, m, 1n+start, hle1))

def qsum_ij_congr_lt(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> @+j: Nat -> B.Q, ~g: @+e: E2 -> @+i: Nat -> @+j: Nat -> B.Q,
  ~heq: @+e1: E1 -> @+e2: E2 -> @+bd1: Nat -> @+bd2: Nat -> @+i: Nat -> @+j: Nat -> N.NatLt(i, bd1) -> N.NatLt(j, bd2) -> B.Q.eq(f(e1, i, j), g(e2, i, j)),
  +e1: E1, +e2: E2, +bd1: Nat, +bd2: Nat, +n1: Nat, +s1: Nat, +n2: Nat, +s2: Nat,
  hle1: N.NatLe(Nat.add(s1, n1), bd1), +hle2: N.NatLe(Nat.add(s2, n2), bd2)) ->
  B.Q.eq(Vec.qsum_ij(~E1, ~f, e1, n1, s1, n2, s2), Vec.qsum_ij(~E2, ~g, e2, n1, s1, n2, s2)):
  match n1 hle1:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m1 B.ExIntro{+d, +hd}:
      +hs1 = {B.ExIntro{Nat.add(m1, d),
        Equal.trans(Nat, 1n+Nat.add(s1, Nat.add(m1, d)), Nat.add(Nat.add(s1, 1n+m1), d), bd1,
          Equal.trans(Nat, 1n+Nat.add(s1, Nat.add(m1, d)), 1n+Nat.add(Nat.add(s1, m1), d), Nat.add(Nat.add(s1, 1n+m1), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(s1, Nat.add(m1, d)), Nat.add(Nat.add(s1, m1), d),
              Equal.sym(Nat, Nat.add(Nat.add(s1, m1), d), Nat.add(s1, Nat.add(m1, d)), N.nat_add_assoc(s1, m1, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(s1, m1), Nat.add(s1, 1n+m1),
              Equal.sym(Nat, Nat.add(s1, 1n+m1), 1n+Nat.add(s1, m1), N.nat_add_succ_r(s1, m1)))), hd)} : N.NatLt(s1, bd1)}
      +hle1n = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+s1, m1), d), Nat.add(Nat.add(s1, 1n+m1), d), bd1,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(s1, m1), Nat.add(s1, 1n+m1),
          Equal.sym(Nat, Nat.add(s1, 1n+m1), 1n+Nat.add(s1, m1), N.nat_add_succ_r(s1, m1))), hd)} : N.NatLe(Nat.add(1n+s1, m1), bd1)}
      B.Q.add_congr(Vec.qsum_i(~E1, ~f, e1, s1, n2, s2), Vec.qsum_i(~E2, ~g, e2, s1, n2, s2),
        Vec.qsum_ij(~E1, ~f, e1, m1, 1n+s1, n2, s2), Vec.qsum_ij(~E2, ~g, e2, m1, 1n+s1, n2, s2),
        qsum_i_congr_lt(~E1, ~E2, ~f, ~g, ~heq, e1, e2, bd1, bd2, s1, hs1, n2, s2, hle2),
        qsum_ij_congr_lt(~E1, ~E2, ~f, ~g, ~heq, e1, e2, bd1, bd2, m1, 1n+s1, n2, s2, hle1n, hle2))

def qsum_from_eq_qsum_i_idx2(~Env: Data, ~f: @+e: Env -> @+k: Nat -> B.Q, +e: Env, +q: Nat, +a0: Nat, +len: Nat, +b0: Nat) ->
  {Vec.qsum_from(~Env, ~f, e, len, idx2(q, a0, b0)) ==
   Vec.qsum_i(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, a0, len, b0) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(f(e, idx2(q, a0, b0)), t),
        Vec.qsum_from(~Env, ~f, e, m, 1n+idx2(q, a0, b0)),
        Vec.qsum_i(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, a0, m, 1n+b0),
        Equal.trans(B.Q,
          Vec.qsum_from(~Env, ~f, e, m, 1n+idx2(q, a0, b0)),
          Vec.qsum_from(~Env, ~f, e, m, idx2(q, a0, 1n+b0)),
          Vec.qsum_i(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, a0, m, 1n+b0),
          Equal.cong(Nat, B.Q, t => Vec.qsum_from(~Env, ~f, e, m, t), 1n+idx2(q, a0, b0), idx2(q, a0, 1n+b0),
            Equal.sym(Nat, idx2(q, a0, 1n+b0), 1n+idx2(q, a0, b0), N.nat_add_succ_r(N.nat_mul(a0, q), b0))),
          qsum_from_eq_qsum_i_idx2(~Env, ~f, e, q, a0, m, 1n+b0)))

def qsum_split_mul.go(~Env: Data, ~f: @+e: Env -> @+k: Nat -> B.Q, +e: Env, +q: Nat, +m: Nat, +a0: Nat) ->
  B.Q.eq(
    Vec.qsum_from(~Env, ~f, e, N.nat_mul(m, q), N.nat_mul(a0, q)),
    Vec.qsum_ij(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, m, a0, q, 0n)):
  match m:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m1:
      +hsp = qsum_from_split(~Env, ~f, e, q, N.nat_mul(m1, q), N.nat_mul(a0, q))
      +h1eq = Equal.trans(B.Q,
        Vec.qsum_from(~Env, ~f, e, q, N.nat_mul(a0, q)),
        Vec.qsum_from(~Env, ~f, e, q, idx2(q, a0, 0n)),
        Vec.qsum_i(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, a0, q, 0n),
        Equal.cong(Nat, B.Q, t => Vec.qsum_from(~Env, ~f, e, q, t), N.nat_mul(a0, q), idx2(q, a0, 0n), Equal.sym(Nat, idx2(q, a0, 0n), N.nat_mul(a0, q), N.nat_add_zero_r(N.nat_mul(a0, q)))),
        qsum_from_eq_qsum_i_idx2(~Env, ~f, e, q, a0, q, 0n))
      +h1 = B.Eq.subst(B.Q, t => B.Q.eq(Vec.qsum_from(~Env, ~f, e, q, N.nat_mul(a0, q)), t),
        Vec.qsum_from(~Env, ~f, e, q, N.nat_mul(a0, q)),
        Vec.qsum_i(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, a0, q, 0n),
        h1eq, B.Q.eq_refl(Vec.qsum_from(~Env, ~f, e, q, N.nat_mul(a0, q))))
      +hshift = Equal.cong(Nat, B.Q, t => Vec.qsum_from(~Env, ~f, e, N.nat_mul(m1, q), t),
        Nat.add(N.nat_mul(a0, q), q), N.nat_mul(1n+a0, q), N.nat_add_comm(N.nat_mul(a0, q), q))
      +h2 = B.Eq.subst(B.Q, t => B.Q.eq(t, Vec.qsum_ij(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, m1, 1n+a0, q, 0n)),
        Vec.qsum_from(~Env, ~f, e, N.nat_mul(m1, q), N.nat_mul(1n+a0, q)),
        Vec.qsum_from(~Env, ~f, e, N.nat_mul(m1, q), Nat.add(N.nat_mul(a0, q), q)),
        Equal.sym(B.Q, Vec.qsum_from(~Env, ~f, e, N.nat_mul(m1, q), Nat.add(N.nat_mul(a0, q), q)), Vec.qsum_from(~Env, ~f, e, N.nat_mul(m1, q), N.nat_mul(1n+a0, q)), hshift),
        qsum_split_mul.go(~Env, ~f, e, q, m1, 1n+a0))
      B.Q.eq_trans(
        Vec.qsum_from(~Env, ~f, e, Nat.add(q, N.nat_mul(m1, q)), N.nat_mul(a0, q)),
        B.Q.add(Vec.qsum_from(~Env, ~f, e, q, N.nat_mul(a0, q)), Vec.qsum_from(~Env, ~f, e, N.nat_mul(m1, q), Nat.add(N.nat_mul(a0, q), q))),
        B.Q.add(
          Vec.qsum_i(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, a0, q, 0n),
          Vec.qsum_ij(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, m1, 1n+a0, q, 0n)),
        hsp, B.Q.add_congr(
          Vec.qsum_from(~Env, ~f, e, q, N.nat_mul(a0, q)),
          Vec.qsum_i(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, a0, q, 0n),
          Vec.qsum_from(~Env, ~f, e, N.nat_mul(m1, q), Nat.add(N.nat_mul(a0, q), q)),
          Vec.qsum_ij(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, m1, 1n+a0, q, 0n),
          h1, h2))

def qsum_split_mul(~Env: Data, ~f: @+e: Env -> @+k: Nat -> B.Q, +e: Env, +m: Nat, +q: Nat) ->
  B.Q.eq(
    Vec.qsum(~Env, ~f, e, N.nat_mul(m, q)),
    Vec.qsum_ij(~Vec.DPair<Env, Nat>, ~(+p => +a => +b => f(Vec.DPair.fst(Env, Nat, p), idx2(Vec.DPair.snd(Env, Nat, p), a, b))), Vec.MkDPair{e, q}, m, 0n, q, 0n)):
  qsum_split_mul.go(~Env, ~f, e, q, m, 0n)

def qsum_i_mul_l(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> B.Q, ~g: @+e: E2 -> @+j: Nat -> B.Q,
  +e1: E1, +e2: E2, +i: Nat, +n2: Nat, +s2: Nat) ->
  B.Q.eq(
    B.Q.mul(f(e1, i), Vec.qsum_from(~E2, ~g, e2, n2, s2)),
    Vec.qsum_i(~Vec.DPair<E1, E2>, ~(+p => +u => +j => B.Q.mul(f(Vec.DPair.fst(E1, E2, p), u), g(Vec.DPair.snd(E1, E2, p), j))), Vec.MkDPair{e1, e2}, i, n2, s2)):
  match n2:
    case 0n: B.Q.mul_zero_r(f(e1, i))
    case 1n+m2:
      B.Q.eq_trans(B.Q.mul(f(e1, i), B.Q.add(g(e2, s2), Vec.qsum_from(~E2, ~g, e2, m2, 1n+s2))),
        B.Q.add(B.Q.mul(f(e1, i), g(e2, s2)), B.Q.mul(f(e1, i), Vec.qsum_from(~E2, ~g, e2, m2, 1n+s2))),
        B.Q.add(B.Q.mul(f(e1, i), g(e2, s2)), Vec.qsum_i(~Vec.DPair<E1, E2>, ~(+p => +u => +j => B.Q.mul(f(Vec.DPair.fst(E1, E2, p), u), g(Vec.DPair.snd(E1, E2, p), j))), Vec.MkDPair{e1, e2}, i, m2, 1n+s2)),
        B.Q.mul_add(f(e1, i), g(e2, s2), Vec.qsum_from(~E2, ~g, e2, m2, 1n+s2)),
        B.Q.add_congr(B.Q.mul(f(e1, i), g(e2, s2)), B.Q.mul(f(e1, i), g(e2, s2)),
          B.Q.mul(f(e1, i), Vec.qsum_from(~E2, ~g, e2, m2, 1n+s2)),
          Vec.qsum_i(~Vec.DPair<E1, E2>, ~(+p => +u => +j => B.Q.mul(f(Vec.DPair.fst(E1, E2, p), u), g(Vec.DPair.snd(E1, E2, p), j))), Vec.MkDPair{e1, e2}, i, m2, 1n+s2),
          B.Q.eq_refl(B.Q.mul(f(e1, i), g(e2, s2))), qsum_i_mul_l(~E1, ~E2, ~f, ~g, e1, e2, i, m2, 1n+s2)))

# Product of two finite sums: `(sum_i f(i)) * (sum_j g(j)) == sum_{i,j} f(i) * g(j)`
def qsum_mul_prod(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> B.Q, ~g: @+e: E2 -> @+j: Nat -> B.Q,
  +e1: E1, +e2: E2, +n1: Nat, +s1: Nat, +n2: Nat, +s2: Nat) ->
  B.Q.eq(
    B.Q.mul(Vec.qsum_from(~E1, ~f, e1, n1, s1), Vec.qsum_from(~E2, ~g, e2, n2, s2)),
    Vec.qsum_ij(~Vec.DPair<E1, E2>, ~(+p => +i => +j => B.Q.mul(f(Vec.DPair.fst(E1, E2, p), i), g(Vec.DPair.snd(E1, E2, p), j))), Vec.MkDPair{e1, e2}, n1, s1, n2, s2)):
  match n1:
    case 0n: B.Q.mul_zero_l(Vec.qsum_from(~E2, ~g, e2, n2, s2))
    case 1n+m1:
      +x = f(e1, s1); +r1 = Vec.qsum_from(~E1, ~f, e1, m1, 1n+s1); +s = Vec.qsum_from(~E2, ~g, e2, n2, s2)
      +hdist = B.Q.eq_trans(B.Q.mul(B.Q.add(x, r1), s), B.Q.mul(s, B.Q.add(x, r1)), B.Q.add(B.Q.mul(x, s), B.Q.mul(r1, s)),
        B.Q.mul_comm(B.Q.add(x, r1), s),
        B.Q.eq_trans(B.Q.mul(s, B.Q.add(x, r1)), B.Q.add(B.Q.mul(s, x), B.Q.mul(s, r1)), B.Q.add(B.Q.mul(x, s), B.Q.mul(r1, s)),
          B.Q.mul_add(s, x, r1), B.Q.add_congr(B.Q.mul(s, x), B.Q.mul(x, s), B.Q.mul(s, r1), B.Q.mul(r1, s), B.Q.mul_comm(s, x), B.Q.mul_comm(s, r1))))
      B.Q.eq_trans(B.Q.mul(B.Q.add(x, r1), s), B.Q.add(B.Q.mul(x, s), B.Q.mul(r1, s)),
        B.Q.add(
          Vec.qsum_i(~Vec.DPair<E1, E2>, ~(+p => +i => +j => B.Q.mul(f(Vec.DPair.fst(E1, E2, p), i), g(Vec.DPair.snd(E1, E2, p), j))), Vec.MkDPair{e1, e2}, s1, n2, s2),
          Vec.qsum_ij(~Vec.DPair<E1, E2>, ~(+p => +i => +j => B.Q.mul(f(Vec.DPair.fst(E1, E2, p), i), g(Vec.DPair.snd(E1, E2, p), j))), Vec.MkDPair{e1, e2}, m1, 1n+s1, n2, s2)),
        hdist, B.Q.add_congr(B.Q.mul(x, s),
          Vec.qsum_i(~Vec.DPair<E1, E2>, ~(+p => +i => +j => B.Q.mul(f(Vec.DPair.fst(E1, E2, p), i), g(Vec.DPair.snd(E1, E2, p), j))), Vec.MkDPair{e1, e2}, s1, n2, s2),
          B.Q.mul(r1, s),
          Vec.qsum_ij(~Vec.DPair<E1, E2>, ~(+p => +i => +j => B.Q.mul(f(Vec.DPair.fst(E1, E2, p), i), g(Vec.DPair.snd(E1, E2, p), j))), Vec.MkDPair{e1, e2}, m1, 1n+s1, n2, s2),
          qsum_i_mul_l(~E1, ~E2, ~f, ~g, e1, e2, s1, n2, s2), qsum_mul_prod(~E1, ~E2, ~f, ~g, e1, e2, m1, 1n+s1, n2, s2)))

# Kronecker delta finite sum: `sum_{j=start}^{start+len-1} ite(a == j, g(e, j), 0) == g(e, a)`
def nat_lt_succ_of_lt(+a: Nat, +b: Nat, h: N.NatLt(a, b)) -> N.NatLt(a, 1n+b):
  match h:
    case B.ExIntro{+d, hd}:
      B.ExIntro{1n+d, Equal.trans(Nat, 1n+Nat.add(a, 1n+d), 1n+(1n+Nat.add(a, d)), 1n+b,
        Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, 1n+d), 1n+Nat.add(a, d), N.nat_add_succ_r(a, d)),
        Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(a, d), b, hd))}

def nat_le_succ_of_le_ne(+a: Nat, +b: Nat, hle: N.NatLe(a, b), hne: B.Not({a == b : Nat})) -> N.NatLe(1n+a, b):
  match hle:
    case B.ExIntro{+d, hd}:
      match d hd:
        case 0n h0: B.Empty.elim(N.NatLe(1n+a, b), hne(Equal.trans(Nat, a, Nat.add(a, 0n), b, Equal.sym(Nat, Nat.add(a, 0n), a, N.nat_add_zero_r(a)), h0)))
        case 1n+d1 h1: B.ExIntro{d1, Equal.trans(Nat, 1n+Nat.add(a, d1), Nat.add(a, 1n+d1), b, Equal.sym(Nat, Nat.add(a, 1n+d1), 1n+Nat.add(a, d1), N.nat_add_succ_r(a, d1)), h1)}

def qsum_kronecker_out(~Env: Data, ~g: @+e: Env -> @+j: Nat -> B.Q, +e: Env, +a: Nat, +len: Nat, +start: Nat,
  +hlt: N.NatLt(a, start)) ->
  B.Q.eq(Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, a}, len, start), B.Q.zero()):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      hne = {heq => N.nat_lt_irrefl(start, B.Eq.subst(Nat, t => N.NatLt(t, start), a, start, heq, hlt)) : B.Not({a == start : Nat})}
      +hf = N.nat_eq_bool_of_ne(a, start, hne)
      +h0 = Equal.cong(Bool, B.Q, b => B.Q.if(b, g(e, start), B.Q.zero()), N.nat_eq_bool(a, start), False{}, hf)
      +h0q = B.Eq.subst(B.Q, t => B.Q.eq(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()), t),
        B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()), B.Q.zero(), h0, B.Q.eq_refl(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero())))
      B.Q.eq_trans(
        B.Q.add(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()),
          Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, a}, m, 1n+start)),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()), B.Q.zero(),
          Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, a}, m, 1n+start),
          B.Q.zero(), h0q, qsum_kronecker_out(~Env, ~g, e, a, m, 1n+start, nat_lt_succ_of_lt(a, start, hlt))),
        B.Q.add_zero_r(B.Q.zero()))

def qsum_kronecker_in.step(~Env: Data, ~g: @+e: Env -> @+j: Nat -> B.Q, +e: Env, +a: Nat, +m: Nat, +start: Nat,
  hge: N.NatLe(start, a), hlt: N.NatLt(a, Nat.add(start, 1n+m)),
  ih: N.NatLe(1n+start, a) -> N.NatLt(a, Nat.add(1n+start, m)) ->
    B.Q.eq(Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, a}, m, 1n+start), g(e, a)),
  bb: Bool, +hb: {N.nat_eq_bool(a, start) == bb : Bool}) ->
  B.Q.eq(
    B.Q.add(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()),
      Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, a}, m, 1n+start)),
    g(e, a)):
  match bb hb:
    case True{} +ht:
      +heq = N.nat_eq_bool_true(a, start, ht)
      +hhead_eq = Equal.trans(B.Q, B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()), g(e, start), g(e, a),
        Equal.cong(Bool, B.Q, b => B.Q.if(b, g(e, start), B.Q.zero()), N.nat_eq_bool(a, start), True{}, ht),
        Equal.cong(Nat, B.Q, t => g(e, t), start, a, Equal.sym(Nat, a, start, heq)))
      +hhead = B.Eq.subst(B.Q, t => B.Q.eq(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()), t),
        B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()), g(e, a), hhead_eq, B.Q.eq_refl(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero())))
      +ha_lt = {B.ExIntro{0n, Equal.trans(Nat, 1n+Nat.add(a, 0n), 1n+a, 1n+start,
        Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, 0n), a, N.nat_add_zero_r(a)),
        Equal.cong(Nat, Nat, t => 1n+t, a, start, heq))} : N.NatLt(a, 1n+start)}
      +htail = qsum_kronecker_out(~Env, ~g, e, a, m, 1n+start, ha_lt)
      B.Q.eq_trans(
        B.Q.add(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()),
          Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, a}, m, 1n+start)),
        B.Q.add(g(e, a), B.Q.zero()), g(e, a),
        B.Q.add_congr(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()), g(e, a),
          Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, a}, m, 1n+start),
          B.Q.zero(), hhead, htail),
        B.Q.add_zero_r(g(e, a)))
    case False{} +hf:
      hne = {heq => N.nat_eq_bool_false(a, start, hf, Equal.sym(Nat, start, a, heq)) : B.Not({start == a : Nat})}
      +hge1 = nat_le_succ_of_le_ne(start, a, hge, hne)
      +hlt1 = B.Eq.subst(Nat, t => N.NatLt(a, t), Nat.add(start, 1n+m), Nat.add(1n+start, m), N.nat_add_succ_r(start, m), hlt)
      +hhead_eq = Equal.cong(Bool, B.Q, b => B.Q.if(b, g(e, start), B.Q.zero()), N.nat_eq_bool(a, start), False{}, hf)
      +hhead = B.Eq.subst(B.Q, t => B.Q.eq(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()), t),
        B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()), B.Q.zero(), hhead_eq, B.Q.eq_refl(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero())))
      B.Q.eq_trans(
        B.Q.add(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()),
          Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, a}, m, 1n+start)),
        B.Q.add(B.Q.zero(), g(e, a)), g(e, a),
        B.Q.add_congr(B.Q.if(N.nat_eq_bool(a, start), g(e, start), B.Q.zero()), B.Q.zero(),
          Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, a}, m, 1n+start),
          g(e, a), hhead, ih(hge1, hlt1)),
        B.Q.add_zero_l(g(e, a)))

def qsum_kronecker_in(~Env: Data, ~g: @+e: Env -> @+j: Nat -> B.Q, +e: Env, +a: Nat, +len: Nat, +start: Nat,
  hge: N.NatLe(start, a), hlt: N.NatLt(a, Nat.add(start, len))) ->
  B.Q.eq(Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, a}, len, start), g(e, a)):
  match len hlt:
    case 0n hlt0:
      +hlt_s = B.Eq.subst(Nat, t => N.NatLt(a, t), Nat.add(start, 0n), start, N.nat_add_zero_r(start), hlt0)
      B.Empty.elim(B.Q.eq(B.Q.zero(), g(e, a)), N.nat_lt_not_le(a, start, hlt_s, hge))
    case 1n+m hlt1:
      qsum_kronecker_in.step(~Env, ~g, e, a, m, start, hge, hlt1,
        hge1 => hlt2 => qsum_kronecker_in(~Env, ~g, e, a, m, 1n+start, hge1, hlt2),
        N.nat_eq_bool(a, start), {==})

def qsum_kronecker(~Env: Data, ~g: @+e: Env -> @+j: Nat -> B.Q, +e: Env, +a: Nat, +n: Nat, ha: N.NatLt(a, n)) ->
  B.Q.eq(Vec.qsum(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, a}, n), g(e, a)):
  qsum_kronecker_in(~Env, ~g, e, a, n, 0n, B.ExIntro{a, {==}}, ha)

# Bijection invariance of finite sums via Kronecker indicator + `Vec.qsum_ij_swap`!
def qsum_i_kron_eq(~Env: Data, ~pi: @+e: Env -> @+i: Nat -> Nat, ~g: @+e: Env -> @+j: Nat -> B.Q,
  +e: Env, +i: Nat, +len: Nat, +start: Nat) ->
  {Vec.qsum_i(~Env, ~(+x => +u => +j => B.Q.if(N.nat_eq_bool(pi(x, u), j), g(x, j), B.Q.zero())), e, i, len, start) ==
   Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, pi(e, i)}, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(B.Q.if(N.nat_eq_bool(pi(e, i), start), g(e, start), B.Q.zero()), t),
        Vec.qsum_i(~Env, ~(+x => +u => +j => B.Q.if(N.nat_eq_bool(pi(x, u), j), g(x, j), B.Q.zero())), e, i, m, 1n+start),
        Vec.qsum_from(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, pi(e, i)}, m, 1n+start),
        qsum_i_kron_eq(~Env, ~pi, ~g, e, i, m, 1n+start))

def qsum_bijection.L(~Env: Data, ~mkN: @+e: Env -> Nat, ~pi: @+e: Env -> @+i: Nat -> Nat, ~g: @+e: Env -> @+j: Nat -> B.Q,
  ~hpi_lt: @+e: Env -> @+i: Nat -> N.NatLt(i, mkN(e)) -> N.NatLt(pi(e, i), mkN(e)),
  +e: Env, +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), mkN(e))) ->
  B.Q.eq(
    Vec.qsum_ij(~Env, ~(+x => +i => +j => B.Q.if(N.nat_eq_bool(pi(x, i), j), g(x, j), B.Q.zero())), e, len, start, mkN(e), 0n),
    Vec.qsum_from(~Env, ~(+x => +i => g(x, pi(x, i))), e, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +n = mkN(e)
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), n,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, n)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), n,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), n)}
      +hrow = B.Eq.subst(B.Q, t => B.Q.eq(t, g(e, pi(e, start))),
        Vec.qsum(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, pi(e, start)}, n),
        Vec.qsum_i(~Env, ~(+x => +u => +j => B.Q.if(N.nat_eq_bool(pi(x, u), j), g(x, j), B.Q.zero())), e, start, n, 0n),
        Equal.sym(B.Q,
          Vec.qsum_i(~Env, ~(+x => +u => +j => B.Q.if(N.nat_eq_bool(pi(x, u), j), g(x, j), B.Q.zero())), e, start, n, 0n),
          Vec.qsum(~Vec.DPair<Env, Nat>, ~(+p => +j => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(Env, Nat, p), j), g(Vec.DPair.fst(Env, Nat, p), j), B.Q.zero())), Vec.MkDPair{e, pi(e, start)}, n),
          qsum_i_kron_eq(~Env, ~pi, ~g, e, start, n, 0n)),
        qsum_kronecker(~Env, ~g, e, pi(e, start), n, hpi_lt(e, start, hs)))
      B.Q.add_congr(
        Vec.qsum_i(~Env, ~(+x => +u => +j => B.Q.if(N.nat_eq_bool(pi(x, u), j), g(x, j), B.Q.zero())), e, start, n, 0n), g(e, pi(e, start)),
        Vec.qsum_ij(~Env, ~(+x => +i => +j => B.Q.if(N.nat_eq_bool(pi(x, i), j), g(x, j), B.Q.zero())), e, m, 1n+start, n, 0n),
        Vec.qsum_from(~Env, ~(+x => +i => g(x, pi(x, i))), e, m, 1n+start),
        hrow, qsum_bijection.L(~Env, ~mkN, ~pi, ~g, ~hpi_lt, e, m, 1n+start, hle1))

def qsum_j_kron_rw(~Env: Data, ~mkN: @+e: Env -> Nat, ~pi: @+e: Env -> @+i: Nat -> Nat, ~inv: @+e: Env -> @+j: Nat -> Nat, ~g: @+e: Env -> @+j: Nat -> B.Q,
  ~hinv_pi: @+e: Env -> @+i: Nat -> N.NatLt(i, mkN(e)) -> {inv(e, pi(e, i)) == i : Nat},
  ~hpi_inv: @+e: Env -> @+j: Nat -> N.NatLt(j, mkN(e)) -> {pi(e, inv(e, j)) == j : Nat},
  +e: Env, +j: Nat, +hj: N.NatLt(j, mkN(e)), +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), mkN(e))) ->
  B.Q.eq(
    Vec.qsum_j(~Env, ~(+x => +i => +u => B.Q.if(N.nat_eq_bool(pi(x, i), u), g(x, u), B.Q.zero())), e, j, len, start),
    Vec.qsum_from(~Vec.DPair<B.Q, Nat>, ~(+p => +i => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(B.Q, Nat, p), i), Vec.DPair.fst(B.Q, Nat, p), B.Q.zero())), Vec.MkDPair{g(e, j), inv(e, j)}, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +n = mkN(e)
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), n,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, n)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), n,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), n)}
      +hb = B.Bool.eq_of_iff(N.nat_eq_bool(pi(e, start), j), N.nat_eq_bool(inv(e, j), start),
        ht =>
          +heq = Equal.trans(Nat, inv(e, j), inv(e, pi(e, start)), start,
            Equal.cong(Nat, Nat, t => inv(e, t), j, pi(e, start), Equal.sym(Nat, pi(e, start), j, N.nat_eq_bool_true(pi(e, start), j, ht))),
            hinv_pi(e, start, hs))
          Equal.trans(Bool, N.nat_eq_bool(inv(e, j), start), N.nat_eq_bool(start, start), True{},
            Equal.cong(Nat, Bool, t => N.nat_eq_bool(t, start), inv(e, j), start, heq), N.nat_eq_bool_refl(start)),
        ht =>
          +heq = Equal.trans(Nat, pi(e, start), pi(e, inv(e, j)), j,
            Equal.cong(Nat, Nat, t => pi(e, t), start, inv(e, j), Equal.sym(Nat, inv(e, j), start, N.nat_eq_bool_true(inv(e, j), start, ht))),
            hpi_inv(e, j, hj))
          Equal.trans(Bool, N.nat_eq_bool(pi(e, start), j), N.nat_eq_bool(j, j), True{},
            Equal.cong(Nat, Bool, t => N.nat_eq_bool(t, j), pi(e, start), j, heq), N.nat_eq_bool_refl(j)))
      +hq = Equal.cong(Bool, B.Q, b => B.Q.if(b, g(e, j), B.Q.zero()), N.nat_eq_bool(pi(e, start), j), N.nat_eq_bool(inv(e, j), start), hb)
      +hh = B.Eq.subst(B.Q, t => B.Q.eq(B.Q.if(N.nat_eq_bool(pi(e, start), j), g(e, j), B.Q.zero()), t),
        B.Q.if(N.nat_eq_bool(pi(e, start), j), g(e, j), B.Q.zero()),
        B.Q.if(N.nat_eq_bool(inv(e, j), start), g(e, j), B.Q.zero()), hq,
        B.Q.eq_refl(B.Q.if(N.nat_eq_bool(pi(e, start), j), g(e, j), B.Q.zero())))
      B.Q.add_congr(
        B.Q.if(N.nat_eq_bool(pi(e, start), j), g(e, j), B.Q.zero()),
        B.Q.if(N.nat_eq_bool(inv(e, j), start), g(e, j), B.Q.zero()),
        Vec.qsum_j(~Env, ~(+x => +i => +u => B.Q.if(N.nat_eq_bool(pi(x, i), u), g(x, u), B.Q.zero())), e, j, m, 1n+start),
        Vec.qsum_from(~Vec.DPair<B.Q, Nat>, ~(+p => +i => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(B.Q, Nat, p), i), Vec.DPair.fst(B.Q, Nat, p), B.Q.zero())), Vec.MkDPair{g(e, j), inv(e, j)}, m, 1n+start),
        hh, qsum_j_kron_rw(~Env, ~mkN, ~pi, ~inv, ~g, ~hinv_pi, ~hpi_inv, e, j, hj, m, 1n+start, hle1))

def qsum_bijection.R(~Env: Data, ~mkN: @+e: Env -> Nat, ~pi: @+e: Env -> @+i: Nat -> Nat, ~inv: @+e: Env -> @+j: Nat -> Nat, ~g: @+e: Env -> @+j: Nat -> B.Q,
  ~hinv_lt: @+e: Env -> @+j: Nat -> N.NatLt(j, mkN(e)) -> N.NatLt(inv(e, j), mkN(e)),
  ~hinv_pi: @+e: Env -> @+i: Nat -> N.NatLt(i, mkN(e)) -> {inv(e, pi(e, i)) == i : Nat},
  ~hpi_inv: @+e: Env -> @+j: Nat -> N.NatLt(j, mkN(e)) -> {pi(e, inv(e, j)) == j : Nat},
  +e: Env, +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), mkN(e))) ->
  B.Q.eq(
    Vec.qsum_ji(~Env, ~(+x => +i => +j => B.Q.if(N.nat_eq_bool(pi(x, i), j), g(x, j), B.Q.zero())), e, mkN(e), 0n, len, start),
    Vec.qsum_from(~Env, ~g, e, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +n = mkN(e)
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), n,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, n)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), n,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), n)}
      +hcol = B.Q.eq_trans(
        Vec.qsum_j(~Env, ~(+x => +i => +u => B.Q.if(N.nat_eq_bool(pi(x, i), u), g(x, u), B.Q.zero())), e, start, n, 0n),
        Vec.qsum(~Vec.DPair<B.Q, Nat>, ~(+p => +i => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(B.Q, Nat, p), i), Vec.DPair.fst(B.Q, Nat, p), B.Q.zero())), Vec.MkDPair{g(e, start), inv(e, start)}, n),
        g(e, start),
        qsum_j_kron_rw(~Env, ~mkN, ~pi, ~inv, ~g, ~hinv_pi, ~hpi_inv, e, start, hs, n, 0n, N.nat_le_refl(n)),
        qsum_kronecker(~B.Q, ~(+c => _ => c), g(e, start), inv(e, start), n, hinv_lt(e, start, hs)))
      B.Q.add_congr(
        Vec.qsum_j(~Env, ~(+x => +i => +u => B.Q.if(N.nat_eq_bool(pi(x, i), u), g(x, u), B.Q.zero())), e, start, n, 0n), g(e, start),
        Vec.qsum_ji(~Env, ~(+x => +i => +j => B.Q.if(N.nat_eq_bool(pi(x, i), j), g(x, j), B.Q.zero())), e, n, 0n, m, 1n+start),
        Vec.qsum_from(~Env, ~g, e, m, 1n+start),
        hcol, qsum_bijection.R(~Env, ~mkN, ~pi, ~inv, ~g, ~hinv_lt, ~hinv_pi, ~hpi_inv, e, m, 1n+start, hle1))

def qsum_bijection(~Env: Data, ~mkN: @+e: Env -> Nat,
  ~pi: @+e: Env -> @+i: Nat -> Nat, ~inv: @+e: Env -> @+j: Nat -> Nat,
  ~g: @+e: Env -> @+j: Nat -> B.Q,
  ~hpi_lt: @+e: Env -> @+i: Nat -> N.NatLt(i, mkN(e)) -> N.NatLt(pi(e, i), mkN(e)),
  ~hinv_lt: @+e: Env -> @+j: Nat -> N.NatLt(j, mkN(e)) -> N.NatLt(inv(e, j), mkN(e)),
  ~hinv_pi: @+e: Env -> @+i: Nat -> N.NatLt(i, mkN(e)) -> {inv(e, pi(e, i)) == i : Nat},
  ~hpi_inv: @+e: Env -> @+j: Nat -> N.NatLt(j, mkN(e)) -> {pi(e, inv(e, j)) == j : Nat},
  +e: Env) ->
  B.Q.eq(Vec.qsum(~Env, ~(+x => +i => g(x, pi(x, i))), e, mkN(e)), Vec.qsum(~Env, ~g, e, mkN(e))):
  +n = mkN(e)
  B.Q.eq_t3(
    Vec.qsum(~Env, ~(+x => +i => g(x, pi(x, i))), e, n),
    Vec.qsum_ij(~Env, ~(+x => +i => +j => B.Q.if(N.nat_eq_bool(pi(x, i), j), g(x, j), B.Q.zero())), e, n, 0n, n, 0n),
    Vec.qsum_ji(~Env, ~(+x => +i => +j => B.Q.if(N.nat_eq_bool(pi(x, i), j), g(x, j), B.Q.zero())), e, n, 0n, n, 0n),
    Vec.qsum(~Env, ~g, e, n),
    B.Q.eq_sym(
      Vec.qsum_ij(~Env, ~(+x => +i => +j => B.Q.if(N.nat_eq_bool(pi(x, i), j), g(x, j), B.Q.zero())), e, n, 0n, n, 0n),
      Vec.qsum(~Env, ~(+x => +i => g(x, pi(x, i))), e, n),
      qsum_bijection.L(~Env, ~mkN, ~pi, ~g, ~hpi_lt, e, n, 0n, N.nat_le_refl(n))),
    Vec.qsum_ij_swap(~Env, ~(+x => +i => +j => B.Q.if(N.nat_eq_bool(pi(x, i), j), g(x, j), B.Q.zero())), e, n, 0n, n, 0n),
    qsum_bijection.R(~Env, ~mkN, ~pi, ~inv, ~g, ~hinv_lt, ~hinv_pi, ~hpi_inv, e, n, 0n, N.nat_le_refl(n)))

def vec_take_self(+n: Nat, +v: Vec.QVec(), hv: {RM.vec_len(v) == n : Nat}) -> {RM.vec_take(n, v) == v : Vec.QVec()}:
  match n v hv:
    case 0n Nil{} _: {==}
    case 0n Con{_, xs} h0: B.Empty.elim({Nil{} == v : Vec.QVec()}, N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+m Nil{} h0: B.Empty.elim({Nil{} == Nil{} : Vec.QVec()}, N.nat_zero_ne_succ(m, h0))
    case 1n+m Con{+x, +xs} h1: Equal.cong(Vec.QVec(), Vec.QVec(), t => Con{x, t}, RM.vec_take(m, xs), xs, vec_take_self(m, xs, N.nat_succ_inj(RM.vec_len(xs), m, h1)))

def vec_sum_eq_qsum(+n: Nat, +v: Vec.QVec(), hv: {RM.vec_len(v) == n : Nat}) ->
  B.Q.eq(RM.vec_sum(v), Vec.qsum(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), v, n)):
  B.Eq.subst(Vec.QVec(), t => B.Q.eq(RM.vec_sum(t), Vec.qsum(~Vec.QVec(), ~(+w => +i => Vec.qvec_at(w, i)), v, n)),
    RM.vec_take(n, v), v, vec_take_self(n, v, hv), vec_sum_take_eq_qsum(n, 0n, v))

# ----------------------------------------------------------------------------
# 4. Pure-Rational Spectral Bound `affine_spectral_bound` (`||W f||^2 <= (1/q) ||f||^2`)
# ----------------------------------------------------------------------------

# Base-q decomposition shortcuts for `PrimeEnv`
def pe_div_idx2(+E: PrimeEnv, +a: Nat, +b: Nat, hb: N.NatLt(b, pe_q(E))) ->
  {FF.nat_div_q(pe_q0(E), idx2(pe_q(E), a, b)) == a : Nat}:
  +q = pe_q(E); +q0 = pe_q0(E); +hq0 = pe_q0_succ(E)
  +hb0 = B.Eq.subst(Nat, t => N.NatLt(b, t), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0), hb)
  Equal.trans(Nat, FF.nat_div_q(q0, idx2(q, a, b)), FF.nat_div_q(q0, idx2(1n+q0, a, b)), a,
    Equal.cong(Nat, Nat, t => FF.nat_div_q(q0, idx2(t, a, b)), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0)),
    B.PAnd.fst(&2, &2, {FF.nat_div_q(q0, idx2(1n+q0, a, b)) == a : Nat}, {FF.nat_rem(q0, idx2(1n+q0, a, b)) == b : Nat}, idx2_div_rem(q0, a, b, hb0)))

def pe_rem_idx2(+E: PrimeEnv, +a: Nat, +b: Nat, hb: N.NatLt(b, pe_q(E))) ->
  {FF.nat_rem(pe_q0(E), idx2(pe_q(E), a, b)) == b : Nat}:
  +q = pe_q(E); +q0 = pe_q0(E); +hq0 = pe_q0_succ(E)
  +hb0 = B.Eq.subst(Nat, t => N.NatLt(b, t), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0), hb)
  Equal.trans(Nat, FF.nat_rem(q0, idx2(q, a, b)), FF.nat_rem(q0, idx2(1n+q0, a, b)), b,
    Equal.cong(Nat, Nat, t => FF.nat_rem(q0, idx2(t, a, b)), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0)),
    B.PAnd.snd(&2, &2, {FF.nat_div_q(q0, idx2(1n+q0, a, b)) == a : Nat}, {FF.nat_rem(q0, idx2(1n+q0, a, b)) == b : Nat}, idx2_div_rem(q0, a, b, hb0)))

def pe_div_lt(+E: PrimeEnv, +k: Nat, hk: N.NatLt(k, N.nat_mul(pe_q(E), pe_q(E)))) ->
  N.NatLt(FF.nat_div_q(pe_q0(E), k), pe_q(E)):
  +q = pe_q(E); +q0 = pe_q0(E); +hq0 = pe_q0_succ(E)
  div_q_lt(q0, q, k, B.Eq.subst(Nat, t => N.NatLt(k, N.nat_mul(q, t)), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0), hk))

def pe_rem_lt(+E: PrimeEnv, +k: Nat) -> N.NatLt(FF.nat_rem(pe_q0(E), k), pe_q(E)):
  B.Eq.subst(Nat, t => N.NatLt(FF.nat_rem(pe_q0(E), k), t), 1n+pe_q0(E), pe_q(E), pe_q0_succ(E), FF.nat_rem_lt(pe_q0(E), k))

def pe_idx2_rec(+E: PrimeEnv, +k: Nat) -> {idx2(pe_q(E), FF.nat_div_q(pe_q0(E), k), FF.nat_rem(pe_q0(E), k)) == k : Nat}:
  +q = pe_q(E); +q0 = pe_q0(E); +hq0 = pe_q0_succ(E)
  Equal.trans(Nat, idx2(q, FF.nat_div_q(q0, k), FF.nat_rem(q0, k)), idx2(1n+q0, FF.nat_div_q(q0, k), FF.nat_rem(q0, k)), k,
    Equal.cong(Nat, Nat, t => idx2(t, FF.nat_div_q(q0, k), FF.nat_rem(q0, k)), q, 1n+q0, Equal.sym(Nat, 1n+q0, q, hq0)),
    idx2_reconstruct(q0, k))

# Off-diagonal bijection `(x1, x2) <-> (-(x1*y1+x2), -(x1*z1+x2))` for `y1 != z1`
def pf_target_sub_eq(+E: PrimeEnv, +x1: Nat, +x2: Nat, +y1: Nat, +z1: Nat,
  +hx1: N.NatLt(x1, pe_q(E)), +hx2: N.NatLt(x2, pe_q(E)), +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E))) ->
  {pe_add(E, pf_target(E, x1, x2, y1), pe_neg(E, pf_target(E, x1, x2, z1))) == pe_mul(E, x1, pe_add(E, z1, pe_neg(E, y1))) : Nat}:
  +xy = pe_mul(E, x1, y1); +hxy = pe_mul_lt(E, x1, y1, hx1, hy1)
  +xz = pe_mul(E, x1, z1); +hxz = pe_mul_lt(E, x1, z1, hx1, hz1)
  +nxy = pe_neg(E, xy); +hnxy = pe_neg_lt(E, xy, hxy)
  +nx2 = pe_neg(E, x2); +hnx2 = pe_neg_lt(E, x2, hx2)
  +ny1 = pe_neg(E, y1); +hny1 = pe_neg_lt(E, y1, hy1)
  +h1 = Equal.trans(Nat,
    pe_add(E, pf_target(E, x1, x2, y1), pe_neg(E, pf_target(E, x1, x2, z1))),
    pe_add(E, pe_add(E, nxy, nx2), pe_add(E, xz, x2)),
    pe_add(E, pe_add(E, nxy, xz), pe_add(E, nx2, x2)),
    Equal.trans(Nat,
      pe_add(E, pf_target(E, x1, x2, y1), pe_neg(E, pf_target(E, x1, x2, z1))),
      pe_add(E, pe_add(E, nxy, nx2), pe_neg(E, pf_target(E, x1, x2, z1))),
      pe_add(E, pe_add(E, nxy, nx2), pe_add(E, xz, x2)),
      Equal.cong(Nat, Nat, t => pe_add(E, t, pe_neg(E, pf_target(E, x1, x2, z1))), pf_target(E, x1, x2, y1), pe_add(E, nxy, nx2), pf_neg_add(E, xy, x2, hxy, hx2)),
      Equal.cong(Nat, Nat, t => pe_add(E, pe_add(E, nxy, nx2), t), pe_neg(E, pf_target(E, x1, x2, z1)), pe_add(E, xz, x2), pf_neg_neg(E, pe_add(E, xz, x2), pe_add_lt(E, xz, x2, hxz, hx2)))),
    pf_add4(E, nxy, nx2, xz, x2, hnxy, hnx2, hxz, hx2))
  +h2 = Equal.trans(Nat,
    pe_add(E, pe_add(E, nxy, xz), pe_add(E, nx2, x2)),
    pe_add(E, pe_add(E, nxy, xz), 0n),
    pe_add(E, xz, nxy),
    Equal.cong(Nat, Nat, t => pe_add(E, pe_add(E, nxy, xz), t), pe_add(E, nx2, x2), 0n, pf_add_neg_l(E, x2, hx2)),
    Equal.trans(Nat, pe_add(E, pe_add(E, nxy, xz), 0n), pe_add(E, nxy, xz), pe_add(E, xz, nxy),
      pf_add_zero_r(E, pe_add(E, nxy, xz), pe_add_lt(E, nxy, xz, hnxy, hxz)),
      pe_add_comm(E, nxy, xz, hnxy, hxz)))
  +h3 = Equal.trans(Nat, pe_add(E, xz, nxy), pe_add(E, xz, pe_mul(E, x1, ny1)), pe_mul(E, x1, pe_add(E, z1, ny1)),
    Equal.cong(Nat, Nat, t => pe_add(E, xz, t), nxy, pe_mul(E, x1, ny1), Equal.sym(Nat, pe_mul(E, x1, ny1), nxy, pf_mul_neg_r(E, x1, y1, hx1, hy1))),
    Equal.sym(Nat, pe_mul(E, x1, pe_add(E, z1, ny1)), pe_add(E, xz, pe_mul(E, x1, ny1)), pe_mul_distrib_l(E, x1, z1, ny1, hx1, hz1, hny1)))
  Equal.trans(Nat, pe_add(E, pf_target(E, x1, x2, y1), pe_neg(E, pf_target(E, x1, x2, z1))),
    pe_add(E, pe_add(E, nxy, xz), pe_add(E, nx2, x2)), pe_mul(E, x1, pe_add(E, z1, ny1)),
    h1, Equal.trans(Nat, pe_add(E, pe_add(E, nxy, xz), pe_add(E, nx2, x2)), pe_add(E, xz, nxy), pe_mul(E, x1, pe_add(E, z1, ny1)), h2, h3))

def pf_target_inv_z(+E: PrimeEnv, +y1: Nat, +z1: Nat, +u: Nat, +w: Nat,
  +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E)), +hu: N.NatLt(u, pe_q(E)), +hw: N.NatLt(w, pe_q(E)),
  +hne: {N.nat_eq_bool(y1, z1) == False{} : Bool}) ->
  {pf_target(E, pe_mul(E, pe_add(E, u, pe_neg(E, w)), pe_inv(E, pe_add(E, z1, pe_neg(E, y1)))),
     pf_target(E, pe_mul(E, pe_add(E, u, pe_neg(E, w)), pe_inv(E, pe_add(E, z1, pe_neg(E, y1)))), u, y1), z1) == w : Nat}:
  +ny1 = pe_neg(E, y1); +hny1 = pe_neg_lt(E, y1, hy1)
  +nw = pe_neg(E, w); +hnw = pe_neg_lt(E, w, hw)
  +nu = pe_neg(E, u); +hnu = pe_neg_lt(E, u, hu)
  +d = pe_add(E, z1, ny1); +hd = pe_add_lt(E, z1, ny1, hz1, hny1)
  +hd1 = pf_sub_ge1(E, z1, y1, hz1, hy1, h => N.nat_eq_bool_false(y1, z1, hne, Equal.sym(Nat, z1, y1, h)))
  +dinv = pe_inv(E, d); +hdinv = pe_inv_lt(E, d, hd)
  +uw = pe_add(E, u, nw); +huw = pe_add_lt(E, u, nw, hu, hnw)
  +x1 = pe_mul(E, uw, dinv); +hx1 = pe_mul_lt(E, uw, dinv, huw, hdinv)
  +x2 = pf_target(E, x1, u, y1); +hx2 = pf_target_lt(E, x1, u, y1, hx1, hu, hy1)
  +xy = pe_mul(E, x1, y1); +hxy = pe_mul_lt(E, x1, y1, hx1, hy1)
  +xz = pe_mul(E, x1, z1); +hxz = pe_mul_lt(E, x1, z1, hx1, hz1)
  +nxy = pe_neg(E, xy); +hnxy = pe_neg_lt(E, xy, hxy)
  # `x1 * z1 + (-(x1 * y1)) == u + (-w)`
  +hxd = Equal.trans(Nat, pe_mul(E, x1, d), pe_mul(E, uw, pe_mul(E, dinv, d)), uw,
    pe_mul_assoc(E, uw, dinv, d, huw, hdinv, hd),
    Equal.trans(Nat, pe_mul(E, uw, pe_mul(E, dinv, d)), pe_mul(E, uw, 1n), uw,
      Equal.cong(Nat, Nat, t => pe_mul(E, uw, t), pe_mul(E, dinv, d), 1n, pf_mul_inv_l(E, d, hd1, hd)),
      pf_mul_one_r(E, uw, huw)))
  +hxz_nxy = Equal.trans(Nat, pe_add(E, xz, nxy), pe_mul(E, x1, d), uw,
    Equal.trans(Nat, pe_add(E, xz, nxy), pe_add(E, xz, pe_mul(E, x1, ny1)), pe_mul(E, x1, d),
      Equal.cong(Nat, Nat, t => pe_add(E, xz, t), nxy, pe_mul(E, x1, ny1), Equal.sym(Nat, pe_mul(E, x1, ny1), nxy, pf_mul_neg_r(E, x1, y1, hx1, hy1))),
      Equal.sym(Nat, pe_mul(E, x1, d), pe_add(E, xz, pe_mul(E, x1, ny1)), pe_mul_distrib_l(E, x1, z1, ny1, hx1, hz1, hny1))),
    hxd)
  # `(x1 * z1 + x2) + w == 0`
  +hx2_eq = pf_neg_add(E, xy, u, hxy, hu)
  +hsum = Equal.trans(Nat,
    pe_add(E, pe_add(E, xz, x2), w),
    pe_add(E, pe_add(E, xz, nxy), pe_add(E, nu, w)),
    0n,
    Equal.trans(Nat,
      pe_add(E, pe_add(E, xz, x2), w),
      pe_add(E, pe_add(E, pe_add(E, xz, nxy), nu), w),
      pe_add(E, pe_add(E, xz, nxy), pe_add(E, nu, w)),
      Equal.cong(Nat, Nat, t => pe_add(E, t, w), pe_add(E, xz, x2), pe_add(E, pe_add(E, xz, nxy), nu),
        Equal.trans(Nat, pe_add(E, xz, x2), pe_add(E, xz, pe_add(E, nxy, nu)), pe_add(E, pe_add(E, xz, nxy), nu),
          Equal.cong(Nat, Nat, t => pe_add(E, xz, t), x2, pe_add(E, nxy, nu), hx2_eq),
          Equal.sym(Nat, pe_add(E, pe_add(E, xz, nxy), nu), pe_add(E, xz, pe_add(E, nxy, nu)), pe_add_assoc(E, xz, nxy, nu, hxz, hnxy, hnu)))),
      pe_add_assoc(E, pe_add(E, xz, nxy), nu, w, pe_add_lt(E, xz, nxy, hxz, hnxy), hnu, hw)),
    Equal.trans(Nat,
      pe_add(E, pe_add(E, xz, nxy), pe_add(E, nu, w)),
      pe_add(E, pe_add(E, u, nu), pe_add(E, nw, w)),
      0n,
      Equal.trans(Nat,
        pe_add(E, pe_add(E, xz, nxy), pe_add(E, nu, w)),
        pe_add(E, uw, pe_add(E, nu, w)),
        pe_add(E, pe_add(E, u, nu), pe_add(E, nw, w)),
        Equal.cong(Nat, Nat, t => pe_add(E, t, pe_add(E, nu, w)), pe_add(E, xz, nxy), uw, hxz_nxy),
        pf_add4(E, u, nw, nu, w, hu, hnw, hnu, hw)),
      Equal.trans(Nat, pe_add(E, pe_add(E, u, nu), pe_add(E, nw, w)), pe_add(E, 0n, 0n), 0n,
        Equal.trans(Nat, pe_add(E, pe_add(E, u, nu), pe_add(E, nw, w)), pe_add(E, 0n, pe_add(E, nw, w)), pe_add(E, 0n, 0n),
          Equal.cong(Nat, Nat, t => pe_add(E, t, pe_add(E, nw, w)), pe_add(E, u, nu), 0n, pe_add_neg_r(E, u, hu)),
          Equal.cong(Nat, Nat, t => pe_add(E, 0n, t), pe_add(E, nw, w), 0n, pf_add_neg_l(E, w, hw))),
        pe_add_zero_l(E, 0n, pe_zero_lt(E)))))
  pf_neg_unique(E, pe_add(E, xz, x2), w, pe_add_lt(E, xz, x2, hxz, hx2), hw, hsum)

def phi_fwd(+E: PrimeEnv, +y1: Nat, +z1: Nat, +k: Nat) -> Nat:
  +q = pe_q(E); +q0 = pe_q0(E)
  +x1 = FF.nat_div_q(q0, k); +x2 = FF.nat_rem(q0, k)
  idx2(q, pf_target(E, x1, x2, y1), pf_target(E, x1, x2, z1))

def phi_inv(+E: PrimeEnv, +y1: Nat, +z1: Nat, +r: Nat) -> Nat:
  +q = pe_q(E); +q0 = pe_q0(E)
  +u = FF.nat_div_q(q0, r); +w = FF.nat_rem(q0, r)
  +dinv = pe_inv(E, pe_add(E, z1, pe_neg(E, y1)))
  +x1 = pe_mul(E, pe_add(E, u, pe_neg(E, w)), dinv)
  idx2(q, x1, pf_target(E, x1, u, y1))

def phi_fwd_lt(+E: PrimeEnv, +y1: Nat, +z1: Nat, +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E)),
  +k: Nat, hk: N.NatLt(k, N.nat_mul(pe_q(E), pe_q(E)))) ->
  N.NatLt(phi_fwd(E, y1, z1, k), N.nat_mul(pe_q(E), pe_q(E))):
  +q = pe_q(E); +q0 = pe_q0(E)
  +x1 = FF.nat_div_q(q0, k); +x2 = FF.nat_rem(q0, k)
  +hx1 = pe_div_lt(E, k, hk); +hx2 = pe_rem_lt(E, k)
  idx2_lt(q, q, pf_target(E, x1, x2, y1), pf_target(E, x1, x2, z1),
    pf_target_lt(E, x1, x2, y1, hx1, hx2, hy1), pf_target_lt(E, x1, x2, z1, hx1, hx2, hz1))

def phi_inv_lt(+E: PrimeEnv, +y1: Nat, +z1: Nat, +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E)),
  +r: Nat, hr: N.NatLt(r, N.nat_mul(pe_q(E), pe_q(E)))) ->
  N.NatLt(phi_inv(E, y1, z1, r), N.nat_mul(pe_q(E), pe_q(E))):
  +q = pe_q(E); +q0 = pe_q0(E)
  +u = FF.nat_div_q(q0, r); +w = FF.nat_rem(q0, r)
  +hu = pe_div_lt(E, r, hr); +hw = pe_rem_lt(E, r)
  +d = pe_add(E, z1, pe_neg(E, y1)); +hd = pe_add_lt(E, z1, pe_neg(E, y1), hz1, pe_neg_lt(E, y1, hy1))
  +dinv = pe_inv(E, d); +hdinv = pe_inv_lt(E, d, hd)
  +uw = pe_add(E, u, pe_neg(E, w)); +huw = pe_add_lt(E, u, pe_neg(E, w), hu, pe_neg_lt(E, w, hw))
  +x1 = pe_mul(E, uw, dinv); +hx1 = pe_mul_lt(E, uw, dinv, huw, hdinv)
  idx2_lt(q, q, x1, pf_target(E, x1, u, y1), hx1, pf_target_lt(E, x1, u, y1, hx1, hu, hy1))

def phi_inv_fwd(+E: PrimeEnv, +y1: Nat, +z1: Nat, +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E)),
  +hne: {N.nat_eq_bool(y1, z1) == False{} : Bool}, +k: Nat, hk: N.NatLt(k, N.nat_mul(pe_q(E), pe_q(E)))) ->
  {phi_inv(E, y1, z1, phi_fwd(E, y1, z1, k)) == k : Nat}:
  +q = pe_q(E); +q0 = pe_q0(E)
  +x1 = FF.nat_div_q(q0, k); +x2 = FF.nat_rem(q0, k)
  +hx1 = pe_div_lt(E, k, hk); +hx2 = pe_rem_lt(E, k)
  +u = pf_target(E, x1, x2, y1); +w = pf_target(E, x1, x2, z1)
  +hu = pf_target_lt(E, x1, x2, y1, hx1, hx2, hy1); +hw = pf_target_lt(E, x1, x2, z1, hx1, hx2, hz1)
  +r = idx2(q, u, w)
  +hu_eq = pe_div_idx2(E, u, w, hw); +hw_eq = pe_rem_idx2(E, u, w, hw)
  +d = pe_add(E, z1, pe_neg(E, y1)); +hd = pe_add_lt(E, z1, pe_neg(E, y1), hz1, pe_neg_lt(E, y1, hy1))
  +hd1 = pf_sub_ge1(E, z1, y1, hz1, hy1, h => N.nat_eq_bool_false(y1, z1, hne, Equal.sym(Nat, z1, y1, h)))
  +dinv = pe_inv(E, d); +hdinv = pe_inv_lt(E, d, hd)
  +hx1_rec = Equal.trans(Nat, pe_mul(E, pe_add(E, u, pe_neg(E, w)), dinv), pe_mul(E, pe_mul(E, x1, d), dinv), x1,
    Equal.cong(Nat, Nat, t => pe_mul(E, t, dinv), pe_add(E, u, pe_neg(E, w)), pe_mul(E, x1, d), pf_target_sub_eq(E, x1, x2, y1, z1, hx1, hx2, hy1, hz1)),
    Equal.trans(Nat, pe_mul(E, pe_mul(E, x1, d), dinv), pe_mul(E, x1, pe_mul(E, d, dinv)), x1,
      pe_mul_assoc(E, x1, d, dinv, hx1, hd, hdinv),
      Equal.trans(Nat, pe_mul(E, x1, pe_mul(E, d, dinv)), pe_mul(E, x1, 1n), x1,
        Equal.cong(Nat, Nat, t => pe_mul(E, x1, t), pe_mul(E, d, dinv), 1n, pe_mul_inv_r(E, d, hd1, hd)),
        pf_mul_one_r(E, x1, hx1))))
  +h1 = Equal.trans(Nat,
    phi_inv(E, y1, z1, r),
    idx2(q, pe_mul(E, pe_add(E, u, pe_neg(E, w)), dinv), pf_target(E, pe_mul(E, pe_add(E, u, pe_neg(E, w)), dinv), u, y1)),
    idx2(q, x1, pf_target(E, x1, u, y1)),
    Equal.trans(Nat,
      phi_inv(E, y1, z1, r),
      idx2(q, pe_mul(E, pe_add(E, u, pe_neg(E, FF.nat_rem(q0, r))), dinv), pf_target(E, pe_mul(E, pe_add(E, u, pe_neg(E, FF.nat_rem(q0, r))), dinv), u, y1)),
      idx2(q, pe_mul(E, pe_add(E, u, pe_neg(E, w)), dinv), pf_target(E, pe_mul(E, pe_add(E, u, pe_neg(E, w)), dinv), u, y1)),
      Equal.cong(Nat, Nat, s => idx2(q, pe_mul(E, pe_add(E, s, pe_neg(E, FF.nat_rem(q0, r))), dinv), pf_target(E, pe_mul(E, pe_add(E, s, pe_neg(E, FF.nat_rem(q0, r))), dinv), s, y1)),
        FF.nat_div_q(q0, r), u, hu_eq),
      Equal.cong(Nat, Nat, s => idx2(q, pe_mul(E, pe_add(E, u, pe_neg(E, s)), dinv), pf_target(E, pe_mul(E, pe_add(E, u, pe_neg(E, s)), dinv), u, y1)),
        FF.nat_rem(q0, r), w, hw_eq)),
    Equal.cong(Nat, Nat, s => idx2(q, s, pf_target(E, s, u, y1)), pe_mul(E, pe_add(E, u, pe_neg(E, w)), dinv), x1, hx1_rec))
  Equal.trans(Nat, phi_inv(E, y1, z1, r), idx2(q, x1, pf_target(E, x1, u, y1)), k, h1,
    Equal.trans(Nat, idx2(q, x1, pf_target(E, x1, u, y1)), idx2(q, x1, x2), k,
      Equal.cong(Nat, Nat, s => idx2(q, x1, s), pf_target(E, x1, u, y1), x2, pf_target_invol(E, x1, x2, y1, hx1, hx2, hy1)),
      pe_idx2_rec(E, k)))

def phi_fwd_inv(+E: PrimeEnv, +y1: Nat, +z1: Nat, +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E)),
  +hne: {N.nat_eq_bool(y1, z1) == False{} : Bool}, +r: Nat, hr: N.NatLt(r, N.nat_mul(pe_q(E), pe_q(E)))) ->
  {phi_fwd(E, y1, z1, phi_inv(E, y1, z1, r)) == r : Nat}:
  +q = pe_q(E); +q0 = pe_q0(E)
  +u = FF.nat_div_q(q0, r); +w = FF.nat_rem(q0, r)
  +hu = pe_div_lt(E, r, hr); +hw = pe_rem_lt(E, r)
  +d = pe_add(E, z1, pe_neg(E, y1)); +hd = pe_add_lt(E, z1, pe_neg(E, y1), hz1, pe_neg_lt(E, y1, hy1))
  +dinv = pe_inv(E, d); +hdinv = pe_inv_lt(E, d, hd)
  +uw = pe_add(E, u, pe_neg(E, w)); +huw = pe_add_lt(E, u, pe_neg(E, w), hu, pe_neg_lt(E, w, hw))
  +x1 = pe_mul(E, uw, dinv); +hx1 = pe_mul_lt(E, uw, dinv, huw, hdinv)
  +x2 = pf_target(E, x1, u, y1); +hx2 = pf_target_lt(E, x1, u, y1, hx1, hu, hy1)
  +k = idx2(q, x1, x2)
  +hx1_eq = pe_div_idx2(E, x1, x2, hx2); +hx2_eq = pe_rem_idx2(E, x1, x2, hx2)
  +h1 = Equal.trans(Nat, phi_fwd(E, y1, z1, k), idx2(q, pf_target(E, x1, x2, y1), pf_target(E, x1, x2, z1)), idx2(q, u, w),
    Equal.trans(Nat, phi_fwd(E, y1, z1, k),
      idx2(q, pf_target(E, x1, FF.nat_rem(q0, k), y1), pf_target(E, x1, FF.nat_rem(q0, k), z1)),
      idx2(q, pf_target(E, x1, x2, y1), pf_target(E, x1, x2, z1)),
      Equal.cong(Nat, Nat, s => idx2(q, pf_target(E, s, FF.nat_rem(q0, k), y1), pf_target(E, s, FF.nat_rem(q0, k), z1)), FF.nat_div_q(q0, k), x1, hx1_eq),
      Equal.cong(Nat, Nat, s => idx2(q, pf_target(E, x1, s, y1), pf_target(E, x1, s, z1)), FF.nat_rem(q0, k), x2, hx2_eq)),
    Equal.trans(Nat, idx2(q, pf_target(E, x1, x2, y1), pf_target(E, x1, x2, z1)), idx2(q, u, pf_target(E, x1, x2, z1)), idx2(q, u, w),
      Equal.cong(Nat, Nat, s => idx2(q, s, pf_target(E, x1, x2, z1)), pf_target(E, x1, x2, y1), u, pf_target_invol(E, x1, u, y1, hx1, hu, hy1)),
      Equal.cong(Nat, Nat, s => idx2(q, u, s), pf_target(E, x1, x2, z1), w, pf_target_inv_z(E, y1, z1, u, w, hy1, hz1, hu, hw, hne))))
  Equal.trans(Nat, phi_fwd(E, y1, z1, k), idx2(q, u, w), r, h1, pe_idx2_rec(E, r))

# Spectral sum terms
def affine_slice_sum(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat) -> B.Q:
  Vec.qsum(~PESE, ~(+e => +u => Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), pese_a(e), u))), MkPESE{E, f, y1, 0n, 0n}, pe_q(E))

def affine_slice_norm_sq(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat) -> B.Q:
  Vec.qsum(~PESE, ~(+e => +u => B.Q.sq(Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), pese_a(e), u)))), MkPESE{E, f, y1, 0n, 0n}, pe_q(E))

def affine_quad_term(+e: PESE, +k: Nat, +m: Nat) -> B.Q:
  +E = pese_pe(e); +f = pese_v(e); +q = pe_q(E); +q0 = pe_q0(E)
  +x1 = FF.nat_div_q(q0, k); +x2 = FF.nat_rem(q0, k)
  +y1 = FF.nat_div_q(q0, m); +z1 = FF.nat_rem(q0, m)
  B.Q.mul(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, x2, y1))),
          Vec.qvec_at(f, idx2(q, z1, pf_target(E, x1, x2, z1))))

def affine_I_sum(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +z1: Nat) -> B.Q:
  +q = pe_q(E)
  Vec.qsum_j(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, idx2(q, y1, z1), N.nat_mul(q, q), 0n)

# Environments for diagonal (`y1 == z1`) and off-diagonal (`y1 != z1`) bijections
type DiagEnv is Data:
  MkDiagEnv{pe: PrimeEnv, f: Vec.QVec(), x1: Nat, y1: Nat, hx1: N.NatLt(x1, pe_q(pe)), hy1: N.NatLt(y1, pe_q(pe))}

def de_pe(e: DiagEnv) -> PrimeEnv: MkDiagEnv{pe, _, _, _, _, _} = e; pe
def de_f(e: DiagEnv) -> Vec.QVec(): MkDiagEnv{_, f, _, _, _, _} = e; f
def de_x1(e: DiagEnv) -> Nat: MkDiagEnv{_, _, x1, _, _, _} = e; x1
def de_y1(e: DiagEnv) -> Nat: MkDiagEnv{_, _, _, y1, _, _} = e; y1
def de_hx1(e: DiagEnv) -> N.NatLt(de_x1(e), pe_q(de_pe(e))): MkDiagEnv{_, _, _, _, h, _} = e; h
def de_hy1(e: DiagEnv) -> N.NatLt(de_y1(e), pe_q(de_pe(e))): MkDiagEnv{_, _, _, _, _, h} = e; h

type OffDiagEnv is Data:
  MkOffDiagEnv{pe: PrimeEnv, f: Vec.QVec(), y1: Nat, z1: Nat,
    hy1: N.NatLt(y1, pe_q(pe)), hz1: N.NatLt(z1, pe_q(pe)), hne: {N.nat_eq_bool(y1, z1) == False{} : Bool}}

def ode_pe(e: OffDiagEnv) -> PrimeEnv: MkOffDiagEnv{pe, _, _, _, _, _, _} = e; pe
def ode_f(e: OffDiagEnv) -> Vec.QVec(): MkOffDiagEnv{_, f, _, _, _, _, _} = e; f
def ode_y1(e: OffDiagEnv) -> Nat: MkOffDiagEnv{_, _, y1, _, _, _, _} = e; y1
def ode_z1(e: OffDiagEnv) -> Nat: MkOffDiagEnv{_, _, _, z1, _, _, _} = e; z1
def ode_hy1(e: OffDiagEnv) -> N.NatLt(ode_y1(e), pe_q(ode_pe(e))): MkOffDiagEnv{_, _, _, _, h, _, _} = e; h
def ode_hz1(e: OffDiagEnv) -> N.NatLt(ode_z1(e), pe_q(ode_pe(e))): MkOffDiagEnv{_, _, _, _, _, h, _} = e; h
def ode_hne(e: OffDiagEnv) -> {N.nat_eq_bool(ode_y1(e), ode_z1(e)) == False{} : Bool}: MkOffDiagEnv{_, _, _, _, _, _, h} = e; h

type Y1Env is Data:
  MkY1Env{pe: PrimeEnv, f: Vec.QVec(), y1: Nat, hy1: N.NatLt(y1, pe_q(pe))}

def y1e_pe(e: Y1Env) -> PrimeEnv: MkY1Env{pe, _, _, _} = e; pe
def y1e_f(e: Y1Env) -> Vec.QVec(): MkY1Env{_, f, _, _} = e; f
def y1e_y1(e: Y1Env) -> Nat: MkY1Env{_, _, y1, _} = e; y1
def y1e_hy1(e: Y1Env) -> N.NatLt(y1e_y1(e), pe_q(y1e_pe(e))): MkY1Env{_, _, _, h} = e; h

def q_eq_of_eq(+a: B.Q, +b: B.Q, h: {a == b : B.Q}) -> B.Q.eq(a, b):
  B.Eq.subst(B.Q, t => B.Q.eq(a, t), a, b, h, B.Q.eq_refl(a))

def q_sq_mul(+a: B.Q, +b: B.Q) -> B.Q.eq(B.Q.sq(B.Q.mul(a, b)), B.Q.mul(B.Q.sq(a), B.Q.sq(b))):
  R.Ring.q_eq({Con{a, Con{b, Nil{}}} : R.QEnv()}, R.QExpr.sq(R.QMul{R.QV{0}, R.QV{1}}), R.QMul{R.QExpr.sq(R.QV{0}), R.QExpr.sq(R.QV{1})}, {==})

def qsum_i_scale_l(~Env: Data, ~f: @+e: Env -> @+i: Nat -> @+j: Nat -> B.Q, +c: B.Q, +e: Env, +i: Nat, +len: Nat, +start: Nat) ->
  B.Q.eq(
    Vec.qsum_i(~Vec.DPair<B.Q, Env>, ~(+p => +u => +j => B.Q.mul(Vec.DPair.fst(B.Q, Env, p), f(Vec.DPair.snd(B.Q, Env, p), u, j))), Vec.MkDPair{c, e}, i, len, start),
    B.Q.mul(c, Vec.qsum_i(~Env, ~f, e, i, len, start))):
  match len:
    case 0n: B.Q.eq_sym(B.Q.mul(c, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(c))
    case 1n+m:
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(c, f(e, i, start)),
          Vec.qsum_i(~Vec.DPair<B.Q, Env>, ~(+p => +u => +j => B.Q.mul(Vec.DPair.fst(B.Q, Env, p), f(Vec.DPair.snd(B.Q, Env, p), u, j))), Vec.MkDPair{c, e}, i, m, 1n+start)),
        B.Q.add(B.Q.mul(c, f(e, i, start)), B.Q.mul(c, Vec.qsum_i(~Env, ~f, e, i, m, 1n+start))),
        B.Q.mul(c, B.Q.add(f(e, i, start), Vec.qsum_i(~Env, ~f, e, i, m, 1n+start))),
        B.Q.add_congr(B.Q.mul(c, f(e, i, start)), B.Q.mul(c, f(e, i, start)),
          Vec.qsum_i(~Vec.DPair<B.Q, Env>, ~(+p => +u => +j => B.Q.mul(Vec.DPair.fst(B.Q, Env, p), f(Vec.DPair.snd(B.Q, Env, p), u, j))), Vec.MkDPair{c, e}, i, m, 1n+start),
          B.Q.mul(c, Vec.qsum_i(~Env, ~f, e, i, m, 1n+start)),
          B.Q.eq_refl(B.Q.mul(c, f(e, i, start))), qsum_i_scale_l(~Env, ~f, c, e, i, m, 1n+start)),
        B.Q.eq_sym(B.Q.mul(c, B.Q.add(f(e, i, start), Vec.qsum_i(~Env, ~f, e, i, m, 1n+start))),
          B.Q.add(B.Q.mul(c, f(e, i, start)), B.Q.mul(c, Vec.qsum_i(~Env, ~f, e, i, m, 1n+start))),
          B.Q.mul_add(c, f(e, i, start), Vec.qsum_i(~Env, ~f, e, i, m, 1n+start))))

def qsum_ij_scale_l(~Env: Data, ~f: @+e: Env -> @+i: Nat -> @+j: Nat -> B.Q, +c: B.Q, +e: Env, +n1: Nat, +s1: Nat, +n2: Nat, +s2: Nat) ->
  B.Q.eq(
    Vec.qsum_ij(~Vec.DPair<B.Q, Env>, ~(+p => +i => +j => B.Q.mul(Vec.DPair.fst(B.Q, Env, p), f(Vec.DPair.snd(B.Q, Env, p), i, j))), Vec.MkDPair{c, e}, n1, s1, n2, s2),
    B.Q.mul(c, Vec.qsum_ij(~Env, ~f, e, n1, s1, n2, s2))):
  match n1:
    case 0n: B.Q.eq_sym(B.Q.mul(c, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(c))
    case 1n+m1:
      B.Q.eq_trans(
        B.Q.add(
          Vec.qsum_i(~Vec.DPair<B.Q, Env>, ~(+p => +u => +j => B.Q.mul(Vec.DPair.fst(B.Q, Env, p), f(Vec.DPair.snd(B.Q, Env, p), u, j))), Vec.MkDPair{c, e}, s1, n2, s2),
          Vec.qsum_ij(~Vec.DPair<B.Q, Env>, ~(+p => +i => +j => B.Q.mul(Vec.DPair.fst(B.Q, Env, p), f(Vec.DPair.snd(B.Q, Env, p), i, j))), Vec.MkDPair{c, e}, m1, 1n+s1, n2, s2)),
        B.Q.add(B.Q.mul(c, Vec.qsum_i(~Env, ~f, e, s1, n2, s2)), B.Q.mul(c, Vec.qsum_ij(~Env, ~f, e, m1, 1n+s1, n2, s2))),
        B.Q.mul(c, B.Q.add(Vec.qsum_i(~Env, ~f, e, s1, n2, s2), Vec.qsum_ij(~Env, ~f, e, m1, 1n+s1, n2, s2))),
        B.Q.add_congr(
          Vec.qsum_i(~Vec.DPair<B.Q, Env>, ~(+p => +u => +j => B.Q.mul(Vec.DPair.fst(B.Q, Env, p), f(Vec.DPair.snd(B.Q, Env, p), u, j))), Vec.MkDPair{c, e}, s1, n2, s2),
          B.Q.mul(c, Vec.qsum_i(~Env, ~f, e, s1, n2, s2)),
          Vec.qsum_ij(~Vec.DPair<B.Q, Env>, ~(+p => +i => +j => B.Q.mul(Vec.DPair.fst(B.Q, Env, p), f(Vec.DPair.snd(B.Q, Env, p), i, j))), Vec.MkDPair{c, e}, m1, 1n+s1, n2, s2),
          B.Q.mul(c, Vec.qsum_ij(~Env, ~f, e, m1, 1n+s1, n2, s2)),
          qsum_i_scale_l(~Env, ~f, c, e, s1, n2, s2), qsum_ij_scale_l(~Env, ~f, c, e, m1, 1n+s1, n2, s2)),
        B.Q.eq_sym(B.Q.mul(c, B.Q.add(Vec.qsum_i(~Env, ~f, e, s1, n2, s2), Vec.qsum_ij(~Env, ~f, e, m1, 1n+s1, n2, s2))),
          B.Q.add(B.Q.mul(c, Vec.qsum_i(~Env, ~f, e, s1, n2, s2)), B.Q.mul(c, Vec.qsum_ij(~Env, ~f, e, m1, 1n+s1, n2, s2))),
          B.Q.mul_add(c, Vec.qsum_i(~Env, ~f, e, s1, n2, s2), Vec.qsum_ij(~Env, ~f, e, m1, 1n+s1, n2, s2))))

def qsum_i_add(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> @+j: Nat -> B.Q, ~g: @+e: E2 -> @+i: Nat -> @+j: Nat -> B.Q,
  +e1: E1, +e2: E2, +i: Nat, +len: Nat, +start: Nat) ->
  B.Q.eq(
    Vec.qsum_i(~Vec.DPair<E1, E2>, ~(+p => +u => +j => B.Q.add(f(Vec.DPair.fst(E1, E2, p), u, j), g(Vec.DPair.snd(E1, E2, p), u, j))), Vec.MkDPair{e1, e2}, i, len, start),
    B.Q.add(Vec.qsum_i(~E1, ~f, e1, i, len, start), Vec.qsum_i(~E2, ~g, e2, i, len, start))):
  match len:
    case 0n: B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case 1n+m:
      B.Q.eq_trans(
        B.Q.add(B.Q.add(f(e1, i, start), g(e2, i, start)),
          Vec.qsum_i(~Vec.DPair<E1, E2>, ~(+p => +u => +j => B.Q.add(f(Vec.DPair.fst(E1, E2, p), u, j), g(Vec.DPair.snd(E1, E2, p), u, j))), Vec.MkDPair{e1, e2}, i, m, 1n+start)),
        B.Q.add(B.Q.add(f(e1, i, start), g(e2, i, start)), B.Q.add(Vec.qsum_i(~E1, ~f, e1, i, m, 1n+start), Vec.qsum_i(~E2, ~g, e2, i, m, 1n+start))),
        B.Q.add(B.Q.add(f(e1, i, start), Vec.qsum_i(~E1, ~f, e1, i, m, 1n+start)), B.Q.add(g(e2, i, start), Vec.qsum_i(~E2, ~g, e2, i, m, 1n+start))),
        B.Q.add_congr(B.Q.add(f(e1, i, start), g(e2, i, start)), B.Q.add(f(e1, i, start), g(e2, i, start)),
          Vec.qsum_i(~Vec.DPair<E1, E2>, ~(+p => +u => +j => B.Q.add(f(Vec.DPair.fst(E1, E2, p), u, j), g(Vec.DPair.snd(E1, E2, p), u, j))), Vec.MkDPair{e1, e2}, i, m, 1n+start),
          B.Q.add(Vec.qsum_i(~E1, ~f, e1, i, m, 1n+start), Vec.qsum_i(~E2, ~g, e2, i, m, 1n+start)),
          B.Q.eq_refl(B.Q.add(f(e1, i, start), g(e2, i, start))), qsum_i_add(~E1, ~E2, ~f, ~g, e1, e2, i, m, 1n+start)),
        B.Q.add4(f(e1, i, start), g(e2, i, start), Vec.qsum_i(~E1, ~f, e1, i, m, 1n+start), Vec.qsum_i(~E2, ~g, e2, i, m, 1n+start)))

def qsum_ij_add(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> @+j: Nat -> B.Q, ~g: @+e: E2 -> @+i: Nat -> @+j: Nat -> B.Q,
  +e1: E1, +e2: E2, +n1: Nat, +s1: Nat, +n2: Nat, +s2: Nat) ->
  B.Q.eq(
    Vec.qsum_ij(~Vec.DPair<E1, E2>, ~(+p => +i => +j => B.Q.add(f(Vec.DPair.fst(E1, E2, p), i, j), g(Vec.DPair.snd(E1, E2, p), i, j))), Vec.MkDPair{e1, e2}, n1, s1, n2, s2),
    B.Q.add(Vec.qsum_ij(~E1, ~f, e1, n1, s1, n2, s2), Vec.qsum_ij(~E2, ~g, e2, n1, s1, n2, s2))):
  match n1:
    case 0n: B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case 1n+m1:
      B.Q.eq_trans(
        B.Q.add(
          Vec.qsum_i(~Vec.DPair<E1, E2>, ~(+p => +u => +j => B.Q.add(f(Vec.DPair.fst(E1, E2, p), u, j), g(Vec.DPair.snd(E1, E2, p), u, j))), Vec.MkDPair{e1, e2}, s1, n2, s2),
          Vec.qsum_ij(~Vec.DPair<E1, E2>, ~(+p => +i => +j => B.Q.add(f(Vec.DPair.fst(E1, E2, p), i, j), g(Vec.DPair.snd(E1, E2, p), i, j))), Vec.MkDPair{e1, e2}, m1, 1n+s1, n2, s2)),
        B.Q.add(B.Q.add(Vec.qsum_i(~E1, ~f, e1, s1, n2, s2), Vec.qsum_i(~E2, ~g, e2, s1, n2, s2)),
          B.Q.add(Vec.qsum_ij(~E1, ~f, e1, m1, 1n+s1, n2, s2), Vec.qsum_ij(~E2, ~g, e2, m1, 1n+s1, n2, s2))),
        B.Q.add(B.Q.add(Vec.qsum_i(~E1, ~f, e1, s1, n2, s2), Vec.qsum_ij(~E1, ~f, e1, m1, 1n+s1, n2, s2)),
          B.Q.add(Vec.qsum_i(~E2, ~g, e2, s1, n2, s2), Vec.qsum_ij(~E2, ~g, e2, m1, 1n+s1, n2, s2))),
        B.Q.add_congr(
          Vec.qsum_i(~Vec.DPair<E1, E2>, ~(+p => +u => +j => B.Q.add(f(Vec.DPair.fst(E1, E2, p), u, j), g(Vec.DPair.snd(E1, E2, p), u, j))), Vec.MkDPair{e1, e2}, s1, n2, s2),
          B.Q.add(Vec.qsum_i(~E1, ~f, e1, s1, n2, s2), Vec.qsum_i(~E2, ~g, e2, s1, n2, s2)),
          Vec.qsum_ij(~Vec.DPair<E1, E2>, ~(+p => +i => +j => B.Q.add(f(Vec.DPair.fst(E1, E2, p), i, j), g(Vec.DPair.snd(E1, E2, p), i, j))), Vec.MkDPair{e1, e2}, m1, 1n+s1, n2, s2),
          B.Q.add(Vec.qsum_ij(~E1, ~f, e1, m1, 1n+s1, n2, s2), Vec.qsum_ij(~E2, ~g, e2, m1, 1n+s1, n2, s2)),
          qsum_i_add(~E1, ~E2, ~f, ~g, e1, e2, s1, n2, s2), qsum_ij_add(~E1, ~E2, ~f, ~g, e1, e2, m1, 1n+s1, n2, s2)),
        B.Q.add4(Vec.qsum_i(~E1, ~f, e1, s1, n2, s2), Vec.qsum_i(~E2, ~g, e2, s1, n2, s2),
          Vec.qsum_ij(~E1, ~f, e1, m1, 1n+s1, n2, s2), Vec.qsum_ij(~E2, ~g, e2, m1, 1n+s1, n2, s2)))

# Lemma 4.1 (Diagonal): `I(y1, y1) == q * sum_u f(y1, u)^2`
def diag_k_term(+e: PESE, +k: Nat) -> B.Q:
  +E = pese_pe(e); +q = pe_q(E); +q0 = pe_q0(E); +y1 = pese_a(e)
  B.Q.sq(Vec.qvec_at(pese_v(e), idx2(q, y1, pf_target(E, FF.nat_div_q(q0, k), FF.nat_rem(q0, k), y1))))

def affine_I_diag.to_k(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +hy1: N.NatLt(y1, pe_q(E)), +len: Nat, +start: Nat) ->
  B.Q.eq(
    Vec.qsum_j(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, idx2(pe_q(E), y1, y1), len, start),
    Vec.qsum_from(~PESE, ~diag_k_term, MkPESE{E, f, y1, 0n, 0n}, len, start)):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      +q = pe_q(E); +q0 = pe_q0(E); +mm = idx2(q, y1, y1)
      +x1 = FF.nat_div_q(q0, start); +x2 = FF.nat_rem(q0, start)
      +hd1 = pe_div_idx2(E, y1, y1, hy1); +hr1 = pe_rem_idx2(E, y1, y1, hy1)
      +heq = Equal.trans(B.Q,
        affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, start, mm),
        B.Q.mul(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, x2, y1))), Vec.qvec_at(f, idx2(q, FF.nat_rem(q0, mm), pf_target(E, x1, x2, FF.nat_rem(q0, mm))))),
        diag_k_term(MkPESE{E, f, y1, 0n, 0n}, start),
        Equal.cong(Nat, B.Q, t => B.Q.mul(Vec.qvec_at(f, idx2(q, t, pf_target(E, x1, x2, t))), Vec.qvec_at(f, idx2(q, FF.nat_rem(q0, mm), pf_target(E, x1, x2, FF.nat_rem(q0, mm))))), FF.nat_div_q(q0, mm), y1, hd1),
        Equal.cong(Nat, B.Q, t => B.Q.mul(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, x2, y1))), Vec.qvec_at(f, idx2(q, t, pf_target(E, x1, x2, t)))), FF.nat_rem(q0, mm), y1, hr1))
      B.Q.add_congr(affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, start, mm), diag_k_term(MkPESE{E, f, y1, 0n, 0n}, start),
        Vec.qsum_j(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, mm, m, 1n+start),
        Vec.qsum_from(~PESE, ~diag_k_term, MkPESE{E, f, y1, 0n, 0n}, m, 1n+start),
        q_eq_of_eq(affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, start, mm), diag_k_term(MkPESE{E, f, y1, 0n, 0n}, start), heq),
        affine_I_diag.to_k(E, f, y1, hy1, m, 1n+start))

def affine_I_diag.row_rw(+E: PrimeEnv, +f: Vec.QVec(), +x1: Nat, +y1: Nat, +hx1: N.NatLt(x1, pe_q(E)), +hy1: N.NatLt(y1, pe_q(E)),
  +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), pe_q(E))) ->
  B.Q.eq(
    Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => diag_k_term(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
      Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, pe_q(E)}, x1, len, start),
    Vec.qsum_from(~DiagEnv, ~(+e => +x2 => B.Q.sq(Vec.qvec_at(de_f(e), idx2(pe_q(de_pe(e)), de_y1(e), pf_target(de_pe(e), de_x1(e), x2, de_y1(e)))))),
      MkDiagEnv{E, f, x1, y1, hx1, hy1}, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +q = pe_q(E); +q0 = pe_q0(E); +kk = idx2(q, x1, start)
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), q,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, q)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), q,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), q)}
      +heq = Equal.trans(B.Q, diag_k_term(MkPESE{E, f, y1, 0n, 0n}, kk),
        B.Q.sq(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, FF.nat_rem(q0, kk), y1)))),
        B.Q.sq(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, start, y1)))),
        Equal.cong(Nat, B.Q, t => B.Q.sq(Vec.qvec_at(f, idx2(q, y1, pf_target(E, t, FF.nat_rem(q0, kk), y1)))), FF.nat_div_q(q0, kk), x1, pe_div_idx2(E, x1, start, hs)),
        Equal.cong(Nat, B.Q, t => B.Q.sq(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, t, y1)))), FF.nat_rem(q0, kk), start, pe_rem_idx2(E, x1, start, hs)))
      B.Q.add_congr(diag_k_term(MkPESE{E, f, y1, 0n, 0n}, kk), B.Q.sq(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, start, y1)))),
        Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => diag_k_term(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
          Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, q}, x1, m, 1n+start),
        Vec.qsum_from(~DiagEnv, ~(+e => +x2 => B.Q.sq(Vec.qvec_at(de_f(e), idx2(pe_q(de_pe(e)), de_y1(e), pf_target(de_pe(e), de_x1(e), x2, de_y1(e)))))),
          MkDiagEnv{E, f, x1, y1, hx1, hy1}, m, 1n+start),
        q_eq_of_eq(diag_k_term(MkPESE{E, f, y1, 0n, 0n}, kk), B.Q.sq(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, start, y1)))), heq),
        affine_I_diag.row_rw(E, f, x1, y1, hx1, hy1, m, 1n+start, hle1))

def affine_I_diag.to_slice(+E: PrimeEnv, +f: Vec.QVec(), +x1: Nat, +y1: Nat, +hx1: N.NatLt(x1, pe_q(E)), +hy1: N.NatLt(y1, pe_q(E)), +len: Nat, +start: Nat) ->
  {Vec.qsum_from(~DiagEnv, ~(+e => +u => B.Q.sq(Vec.qvec_at(de_f(e), idx2(pe_q(de_pe(e)), de_y1(e), u)))), MkDiagEnv{E, f, x1, y1, hx1, hy1}, len, start) ==
   Vec.qsum_from(~PESE, ~(+e => +u => B.Q.sq(Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), pese_a(e), u)))), MkPESE{E, f, y1, 0n, 0n}, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(B.Q.sq(Vec.qvec_at(f, idx2(pe_q(E), y1, start))), t),
        Vec.qsum_from(~DiagEnv, ~(+e => +u => B.Q.sq(Vec.qvec_at(de_f(e), idx2(pe_q(de_pe(e)), de_y1(e), u)))), MkDiagEnv{E, f, x1, y1, hx1, hy1}, m, 1n+start),
        Vec.qsum_from(~PESE, ~(+e => +u => B.Q.sq(Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), pese_a(e), u)))), MkPESE{E, f, y1, 0n, 0n}, m, 1n+start),
        affine_I_diag.to_slice(E, f, x1, y1, hx1, hy1, m, 1n+start))

def affine_I_diag.outer(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +hy1: N.NatLt(y1, pe_q(E)),
  +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), pe_q(E))) ->
  B.Q.eq(
    Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => diag_k_term(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
      Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, pe_q(E)}, len, start, pe_q(E), 0n),
    Vec.qsum_from(~B.Q, ~(+c => _ => c), affine_slice_norm_sq(E, f, y1), len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +q = pe_q(E)
      +hx1 = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), q,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, q)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), q,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), q)}
      +de = {MkDiagEnv{E, f, start, y1, hx1, hy1} : DiagEnv}
      +hrow = B.Q.eq_t3(
        Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => diag_k_term(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
          Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, q}, start, q, 0n),
        Vec.qsum(~DiagEnv, ~(+e => +x2 => B.Q.sq(Vec.qvec_at(de_f(e), idx2(pe_q(de_pe(e)), de_y1(e), pf_target(de_pe(e), de_x1(e), x2, de_y1(e)))))), de, q),
        Vec.qsum(~DiagEnv, ~(+e => +u => B.Q.sq(Vec.qvec_at(de_f(e), idx2(pe_q(de_pe(e)), de_y1(e), u)))), de, q),
        affine_slice_norm_sq(E, f, y1),
        affine_I_diag.row_rw(E, f, start, y1, hx1, hy1, q, 0n, N.nat_le_refl(q)),
        qsum_bijection(~DiagEnv, ~(+e => pe_q(de_pe(e))),
          ~(+e => +x2 => pf_target(de_pe(e), de_x1(e), x2, de_y1(e))),
          ~(+e => +u => pf_target(de_pe(e), de_x1(e), u, de_y1(e))),
          ~(+e => +u => B.Q.sq(Vec.qvec_at(de_f(e), idx2(pe_q(de_pe(e)), de_y1(e), u)))),
          ~(+e => +x2 => hx2 => pf_target_lt(de_pe(e), de_x1(e), x2, de_y1(e), de_hx1(e), hx2, de_hy1(e))),
          ~(+e => +u => hu => pf_target_lt(de_pe(e), de_x1(e), u, de_y1(e), de_hx1(e), hu, de_hy1(e))),
          ~(+e => +x2 => hx2 => pf_target_invol(de_pe(e), de_x1(e), x2, de_y1(e), de_hx1(e), hx2, de_hy1(e))),
          ~(+e => +u => hu => pf_target_invol(de_pe(e), de_x1(e), u, de_y1(e), de_hx1(e), hu, de_hy1(e))),
          de),
        q_eq_of_eq(
          Vec.qsum(~DiagEnv, ~(+e => +u => B.Q.sq(Vec.qvec_at(de_f(e), idx2(pe_q(de_pe(e)), de_y1(e), u)))), de, q),
          affine_slice_norm_sq(E, f, y1), affine_I_diag.to_slice(E, f, start, y1, hx1, hy1, q, 0n)))
      B.Q.add_congr(
        Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => diag_k_term(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
          Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, q}, start, q, 0n),
        affine_slice_norm_sq(E, f, y1),
        Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => diag_k_term(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
          Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, q}, m, 1n+start, q, 0n),
        Vec.qsum_from(~B.Q, ~(+c => _ => c), affine_slice_norm_sq(E, f, y1), m, 1n+start),
        hrow, affine_I_diag.outer(E, f, y1, hy1, m, 1n+start, hle1))

def affine_I_diag(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +hy1: N.NatLt(y1, pe_q(E))) ->
  B.Q.eq(affine_I_sum(E, f, y1, y1), B.Q.mul(N.q_of_nat(pe_q(E)), affine_slice_norm_sq(E, f, y1))):
  +q = pe_q(E)
  B.Q.eq_trans(affine_I_sum(E, f, y1, y1),
    Vec.qsum(~B.Q, ~(+c => _ => c), affine_slice_norm_sq(E, f, y1), q),
    B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)),
    B.Q.eq_t3(affine_I_sum(E, f, y1, y1),
      Vec.qsum(~PESE, ~diag_k_term, MkPESE{E, f, y1, 0n, 0n}, N.nat_mul(q, q)),
      Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => diag_k_term(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
        Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, q}, q, 0n, q, 0n),
      Vec.qsum(~B.Q, ~(+c => _ => c), affine_slice_norm_sq(E, f, y1), q),
      affine_I_diag.to_k(E, f, y1, hy1, N.nat_mul(q, q), 0n),
      qsum_split_mul(~PESE, ~diag_k_term, MkPESE{E, f, y1, 0n, 0n}, q, q),
      affine_I_diag.outer(E, f, y1, hy1, q, 0n, N.nat_le_refl(q))),
    qsum_from_const(affine_slice_norm_sq(E, f, y1), q, 0n))

# Lemma 4.2 (Off-diagonal): `y1 != z1 -> I(y1, z1) == S(y1) * S(z1)`
def offdiag_g(+e: OffDiagEnv, +r: Nat) -> B.Q:
  +E = ode_pe(e); +q = pe_q(E); +q0 = pe_q0(E)
  B.Q.mul(Vec.qvec_at(ode_f(e), idx2(q, ode_y1(e), FF.nat_div_q(q0, r))),
          Vec.qvec_at(ode_f(e), idx2(q, ode_z1(e), FF.nat_rem(q0, r))))

def affine_I_offdiag.to_phi(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +z1: Nat,
  +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E)), +hne: {N.nat_eq_bool(y1, z1) == False{} : Bool},
  +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), N.nat_mul(pe_q(E), pe_q(E)))) ->
  B.Q.eq(
    Vec.qsum_j(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, idx2(pe_q(E), y1, z1), len, start),
    Vec.qsum_from(~OffDiagEnv, ~(+e => +k => offdiag_g(e, phi_fwd(ode_pe(e), ode_y1(e), ode_z1(e), k))), MkOffDiagEnv{E, f, y1, z1, hy1, hz1, hne}, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +q = pe_q(E); +q0 = pe_q0(E); +nn = N.nat_mul(q, q); +mm = idx2(q, y1, z1)
      +ode = {MkOffDiagEnv{E, f, y1, z1, hy1, hz1, hne} : OffDiagEnv}
      +hk = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), nn,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, nn)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), nn,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), nn)}
      +x1 = FF.nat_div_q(q0, start); +x2 = FF.nat_rem(q0, start)
      +hx1 = pe_div_lt(E, start, hk); +hx2 = pe_rem_lt(E, start)
      +tu = pf_target(E, x1, x2, y1); +tw = pf_target(E, x1, x2, z1)
      +htw = pf_target_lt(E, x1, x2, z1, hx1, hx2, hz1)
      +rr = idx2(q, tu, tw)
      +heq1 = Equal.trans(B.Q,
        affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, start, mm),
        B.Q.mul(Vec.qvec_at(f, idx2(q, y1, tu)), Vec.qvec_at(f, idx2(q, FF.nat_rem(q0, mm), pf_target(E, x1, x2, FF.nat_rem(q0, mm))))),
        B.Q.mul(Vec.qvec_at(f, idx2(q, y1, tu)), Vec.qvec_at(f, idx2(q, z1, tw))),
        Equal.cong(Nat, B.Q, t => B.Q.mul(Vec.qvec_at(f, idx2(q, t, pf_target(E, x1, x2, t))), Vec.qvec_at(f, idx2(q, FF.nat_rem(q0, mm), pf_target(E, x1, x2, FF.nat_rem(q0, mm))))),
          FF.nat_div_q(q0, mm), y1, pe_div_idx2(E, y1, z1, hz1)),
        Equal.cong(Nat, B.Q, t => B.Q.mul(Vec.qvec_at(f, idx2(q, y1, tu)), Vec.qvec_at(f, idx2(q, t, pf_target(E, x1, x2, t)))),
          FF.nat_rem(q0, mm), z1, pe_rem_idx2(E, y1, z1, hz1)))
      +heq2 = Equal.trans(B.Q,
        offdiag_g(ode, rr),
        B.Q.mul(Vec.qvec_at(f, idx2(q, y1, tu)), Vec.qvec_at(f, idx2(q, z1, FF.nat_rem(q0, rr)))),
        B.Q.mul(Vec.qvec_at(f, idx2(q, y1, tu)), Vec.qvec_at(f, idx2(q, z1, tw))),
        Equal.cong(Nat, B.Q, t => B.Q.mul(Vec.qvec_at(f, idx2(q, y1, t)), Vec.qvec_at(f, idx2(q, z1, FF.nat_rem(q0, rr)))), FF.nat_div_q(q0, rr), tu, pe_div_idx2(E, tu, tw, htw)),
        Equal.cong(Nat, B.Q, t => B.Q.mul(Vec.qvec_at(f, idx2(q, y1, tu)), Vec.qvec_at(f, idx2(q, z1, t))), FF.nat_rem(q0, rr), tw, pe_rem_idx2(E, tu, tw, htw)))
      +heq = Equal.trans(B.Q, affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, start, mm),
        B.Q.mul(Vec.qvec_at(f, idx2(q, y1, tu)), Vec.qvec_at(f, idx2(q, z1, tw))), offdiag_g(ode, rr),
        heq1, Equal.sym(B.Q, offdiag_g(ode, rr), B.Q.mul(Vec.qvec_at(f, idx2(q, y1, tu)), Vec.qvec_at(f, idx2(q, z1, tw))), heq2))
      B.Q.add_congr(affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, start, mm), offdiag_g(ode, rr),
        Vec.qsum_j(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, mm, m, 1n+start),
        Vec.qsum_from(~OffDiagEnv, ~(+e => +k => offdiag_g(e, phi_fwd(ode_pe(e), ode_y1(e), ode_z1(e), k))), ode, m, 1n+start),
        q_eq_of_eq(affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, start, mm), offdiag_g(ode, rr), heq),
        affine_I_offdiag.to_phi(E, f, y1, z1, hy1, hz1, hne, m, 1n+start, hle1))

def affine_I_offdiag.inner_rw(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +z1: Nat,
  +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E)), +hne: {N.nat_eq_bool(y1, z1) == False{} : Bool},
  +u: Nat, +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), pe_q(E))) ->
  B.Q.eq(
    Vec.qsum_i(~Vec.DPair<OffDiagEnv, Nat>, ~(+p => +a => +b => offdiag_g(Vec.DPair.fst(OffDiagEnv, Nat, p), idx2(Vec.DPair.snd(OffDiagEnv, Nat, p), a, b))),
      Vec.MkDPair{MkOffDiagEnv{E, f, y1, z1, hy1, hz1, hne}, pe_q(E)}, u, len, start),
    Vec.qsum_i(~Vec.DPair<PESE, PESE>,
      ~(+p => +a => +b => B.Q.mul(Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), pese_a(Vec.DPair.fst(PESE, PESE, p)), a)),
                                  Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), pese_a(Vec.DPair.snd(PESE, PESE, p)), b)))),
      Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, MkPESE{E, f, z1, 0n, 0n}}, u, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +q = pe_q(E); +q0 = pe_q0(E); +ode = {MkOffDiagEnv{E, f, y1, z1, hy1, hz1, hne} : OffDiagEnv}; +rr = idx2(q, u, start)
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), q,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, q)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), q,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), q)}
      +heq = Equal.trans(B.Q, offdiag_g(ode, rr),
        B.Q.mul(Vec.qvec_at(f, idx2(q, y1, u)), Vec.qvec_at(f, idx2(q, z1, FF.nat_rem(q0, rr)))),
        B.Q.mul(Vec.qvec_at(f, idx2(q, y1, u)), Vec.qvec_at(f, idx2(q, z1, start))),
        Equal.cong(Nat, B.Q, t => B.Q.mul(Vec.qvec_at(f, idx2(q, y1, t)), Vec.qvec_at(f, idx2(q, z1, FF.nat_rem(q0, rr)))), FF.nat_div_q(q0, rr), u, pe_div_idx2(E, u, start, hs)),
        Equal.cong(Nat, B.Q, t => B.Q.mul(Vec.qvec_at(f, idx2(q, y1, u)), Vec.qvec_at(f, idx2(q, z1, t))), FF.nat_rem(q0, rr), start, pe_rem_idx2(E, u, start, hs)))
      B.Q.add_congr(offdiag_g(ode, rr), B.Q.mul(Vec.qvec_at(f, idx2(q, y1, u)), Vec.qvec_at(f, idx2(q, z1, start))),
        Vec.qsum_i(~Vec.DPair<OffDiagEnv, Nat>, ~(+p => +a => +b => offdiag_g(Vec.DPair.fst(OffDiagEnv, Nat, p), idx2(Vec.DPair.snd(OffDiagEnv, Nat, p), a, b))), Vec.MkDPair{ode, q}, u, m, 1n+start),
        Vec.qsum_i(~Vec.DPair<PESE, PESE>,
          ~(+p => +a => +b => B.Q.mul(Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), pese_a(Vec.DPair.fst(PESE, PESE, p)), a)),
                                      Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), pese_a(Vec.DPair.snd(PESE, PESE, p)), b)))),
          Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, MkPESE{E, f, z1, 0n, 0n}}, u, m, 1n+start),
        q_eq_of_eq(offdiag_g(ode, rr), B.Q.mul(Vec.qvec_at(f, idx2(q, y1, u)), Vec.qvec_at(f, idx2(q, z1, start))), heq),
        affine_I_offdiag.inner_rw(E, f, y1, z1, hy1, hz1, hne, u, m, 1n+start, hle1))

def affine_I_offdiag.outer_rw(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +z1: Nat,
  +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E)), +hne: {N.nat_eq_bool(y1, z1) == False{} : Bool},
  +len: Nat, +start: Nat) ->
  B.Q.eq(
    Vec.qsum_ij(~Vec.DPair<OffDiagEnv, Nat>, ~(+p => +a => +b => offdiag_g(Vec.DPair.fst(OffDiagEnv, Nat, p), idx2(Vec.DPair.snd(OffDiagEnv, Nat, p), a, b))),
      Vec.MkDPair{MkOffDiagEnv{E, f, y1, z1, hy1, hz1, hne}, pe_q(E)}, len, start, pe_q(E), 0n),
    Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
      ~(+p => +a => +b => B.Q.mul(Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), pese_a(Vec.DPair.fst(PESE, PESE, p)), a)),
                                  Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), pese_a(Vec.DPair.snd(PESE, PESE, p)), b)))),
      Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, MkPESE{E, f, z1, 0n, 0n}}, len, start, pe_q(E), 0n)):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      +q = pe_q(E); +ode = {MkOffDiagEnv{E, f, y1, z1, hy1, hz1, hne} : OffDiagEnv}
      B.Q.add_congr(
        Vec.qsum_i(~Vec.DPair<OffDiagEnv, Nat>, ~(+p => +a => +b => offdiag_g(Vec.DPair.fst(OffDiagEnv, Nat, p), idx2(Vec.DPair.snd(OffDiagEnv, Nat, p), a, b))), Vec.MkDPair{ode, q}, start, q, 0n),
        Vec.qsum_i(~Vec.DPair<PESE, PESE>,
          ~(+p => +a => +b => B.Q.mul(Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), pese_a(Vec.DPair.fst(PESE, PESE, p)), a)),
                                      Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), pese_a(Vec.DPair.snd(PESE, PESE, p)), b)))),
          Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, MkPESE{E, f, z1, 0n, 0n}}, start, q, 0n),
        Vec.qsum_ij(~Vec.DPair<OffDiagEnv, Nat>, ~(+p => +a => +b => offdiag_g(Vec.DPair.fst(OffDiagEnv, Nat, p), idx2(Vec.DPair.snd(OffDiagEnv, Nat, p), a, b))), Vec.MkDPair{ode, q}, m, 1n+start, q, 0n),
        Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
          ~(+p => +a => +b => B.Q.mul(Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), pese_a(Vec.DPair.fst(PESE, PESE, p)), a)),
                                      Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), pese_a(Vec.DPair.snd(PESE, PESE, p)), b)))),
          Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, MkPESE{E, f, z1, 0n, 0n}}, m, 1n+start, q, 0n),
        affine_I_offdiag.inner_rw(E, f, y1, z1, hy1, hz1, hne, start, q, 0n, N.nat_le_refl(q)),
        affine_I_offdiag.outer_rw(E, f, y1, z1, hy1, hz1, hne, m, 1n+start))

def affine_I_offdiag(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +z1: Nat,
  +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E)), +hne: {N.nat_eq_bool(y1, z1) == False{} : Bool}) ->
  B.Q.eq(affine_I_sum(E, f, y1, z1), B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1))):
  +q = pe_q(E); +nn = N.nat_mul(q, q); +ode = {MkOffDiagEnv{E, f, y1, z1, hy1, hz1, hne} : OffDiagEnv}
  +h12 = B.Q.eq_t3(affine_I_sum(E, f, y1, z1),
    Vec.qsum(~OffDiagEnv, ~(+e => +k => offdiag_g(e, phi_fwd(ode_pe(e), ode_y1(e), ode_z1(e), k))), ode, nn),
    Vec.qsum(~OffDiagEnv, ~offdiag_g, ode, nn),
    Vec.qsum_ij(~Vec.DPair<OffDiagEnv, Nat>, ~(+p => +a => +b => offdiag_g(Vec.DPair.fst(OffDiagEnv, Nat, p), idx2(Vec.DPair.snd(OffDiagEnv, Nat, p), a, b))), Vec.MkDPair{ode, q}, q, 0n, q, 0n),
    affine_I_offdiag.to_phi(E, f, y1, z1, hy1, hz1, hne, nn, 0n, N.nat_le_refl(nn)),
    qsum_bijection(~OffDiagEnv, ~(+e => N.nat_mul(pe_q(ode_pe(e)), pe_q(ode_pe(e)))),
      ~(+e => +k => phi_fwd(ode_pe(e), ode_y1(e), ode_z1(e), k)),
      ~(+e => +r => phi_inv(ode_pe(e), ode_y1(e), ode_z1(e), r)),
      ~offdiag_g,
      ~(+e => +k => hk => phi_fwd_lt(ode_pe(e), ode_y1(e), ode_z1(e), ode_hy1(e), ode_hz1(e), k, hk)),
      ~(+e => +r => hr => phi_inv_lt(ode_pe(e), ode_y1(e), ode_z1(e), ode_hy1(e), ode_hz1(e), r, hr)),
      ~(+e => +k => hk => phi_inv_fwd(ode_pe(e), ode_y1(e), ode_z1(e), ode_hy1(e), ode_hz1(e), ode_hne(e), k, hk)),
      ~(+e => +r => hr => phi_fwd_inv(ode_pe(e), ode_y1(e), ode_z1(e), ode_hy1(e), ode_hz1(e), ode_hne(e), r, hr)),
      ode),
    qsum_split_mul(~OffDiagEnv, ~offdiag_g, ode, q, q))
  B.Q.eq_t3(affine_I_sum(E, f, y1, z1),
    Vec.qsum_ij(~Vec.DPair<OffDiagEnv, Nat>, ~(+p => +a => +b => offdiag_g(Vec.DPair.fst(OffDiagEnv, Nat, p), idx2(Vec.DPair.snd(OffDiagEnv, Nat, p), a, b))), Vec.MkDPair{ode, q}, q, 0n, q, 0n),
    Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
      ~(+p => +a => +b => B.Q.mul(Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), pese_a(Vec.DPair.fst(PESE, PESE, p)), a)),
                                  Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), pese_a(Vec.DPair.snd(PESE, PESE, p)), b)))),
      Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, MkPESE{E, f, z1, 0n, 0n}}, q, 0n, q, 0n),
    B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)),
    h12,
    affine_I_offdiag.outer_rw(E, f, y1, z1, hy1, hz1, hne, q, 0n),
    B.Q.eq_sym(B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)),
      Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
        ~(+p => +a => +b => B.Q.mul(Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), pese_a(Vec.DPair.fst(PESE, PESE, p)), a)),
                                    Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), pese_a(Vec.DPair.snd(PESE, PESE, p)), b)))),
        Vec.MkDPair{MkPESE{E, f, y1, 0n, 0n}, MkPESE{E, f, z1, 0n, 0n}}, q, 0n, q, 0n),
      qsum_mul_prod(~PESE, ~PESE,
        ~(+e => +u => Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), pese_a(e), u))),
        ~(+e => +w => Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), pese_a(e), w))),
        MkPESE{E, f, y1, 0n, 0n}, MkPESE{E, f, z1, 0n, 0n}, q, 0n, q, 0n)))

# Lemma 4.3 (Unified pair identity without subtraction)
def affine_I_pair_identity.go(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +z1: Nat,
  +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E)), bb: Bool, +hb: {N.nat_eq_bool(y1, z1) == bb : Bool}) ->
  B.Q.eq(
    B.Q.add(affine_I_sum(E, f, y1, z1), B.Q.if(N.nat_eq_bool(y1, z1), B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero())),
    B.Q.add(B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)), B.Q.if(N.nat_eq_bool(y1, z1), B.Q.mul(N.q_of_nat(pe_q(E)), affine_slice_norm_sq(E, f, y1)), B.Q.zero()))):
  match bb hb:
    case True{} +ht:
      +q = pe_q(E)
      +heq = N.nat_eq_bool_true(y1, z1, ht)
      +hI = B.Eq.subst(Nat, t => B.Q.eq(affine_I_sum(E, f, y1, t), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1))), y1, z1, heq, affine_I_diag(E, f, y1, hy1))
      +hS = q_eq_of_eq(B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)),
        Equal.cong(Nat, B.Q, t => B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, t)), y1, z1, heq))
      +hL = q_eq_of_eq(B.Q.if(N.nat_eq_bool(y1, z1), B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero()), B.Q.sq(affine_slice_sum(E, f, y1)),
        Equal.cong(Bool, B.Q, b => B.Q.if(b, B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero()), N.nat_eq_bool(y1, z1), True{}, ht))
      +hR = q_eq_of_eq(B.Q.if(N.nat_eq_bool(y1, z1), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.zero()), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)),
        Equal.cong(Bool, B.Q, b => B.Q.if(b, B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.zero()), N.nat_eq_bool(y1, z1), True{}, ht))
      B.Q.eq_t3(
        B.Q.add(affine_I_sum(E, f, y1, z1), B.Q.if(N.nat_eq_bool(y1, z1), B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero())),
        B.Q.add(B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1))),
        B.Q.add(B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1))),
        B.Q.add(B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)), B.Q.if(N.nat_eq_bool(y1, z1), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.zero())),
        B.Q.add_congr(affine_I_sum(E, f, y1, z1), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)),
          B.Q.if(N.nat_eq_bool(y1, z1), B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero()), B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)),
          hI, B.Q.eq_trans(B.Q.if(N.nat_eq_bool(y1, z1), B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero()), B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)), hL, hS)),
        B.Q.add_comm(B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1))),
        B.Q.add_congr(B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)), B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)),
          B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.if(N.nat_eq_bool(y1, z1), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.zero()),
          B.Q.eq_refl(B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1))),
          B.Q.eq_sym(B.Q.if(N.nat_eq_bool(y1, z1), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.zero()), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), hR)))
    case False{} +hf:
      +q = pe_q(E)
      +hL = q_eq_of_eq(B.Q.if(N.nat_eq_bool(y1, z1), B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero()), B.Q.zero(),
        Equal.cong(Bool, B.Q, b => B.Q.if(b, B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero()), N.nat_eq_bool(y1, z1), False{}, hf))
      +hR = q_eq_of_eq(B.Q.if(N.nat_eq_bool(y1, z1), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.zero()), B.Q.zero(),
        Equal.cong(Bool, B.Q, b => B.Q.if(b, B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.zero()), N.nat_eq_bool(y1, z1), False{}, hf))
      B.Q.add_congr(affine_I_sum(E, f, y1, z1), B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)),
        B.Q.if(N.nat_eq_bool(y1, z1), B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero()),
        B.Q.if(N.nat_eq_bool(y1, z1), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.zero()),
        affine_I_offdiag(E, f, y1, z1, hy1, hz1, hf),
        B.Q.eq_trans(B.Q.if(N.nat_eq_bool(y1, z1), B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero()), B.Q.zero(),
          B.Q.if(N.nat_eq_bool(y1, z1), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.zero()),
          hL, B.Q.eq_sym(B.Q.if(N.nat_eq_bool(y1, z1), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.zero()), B.Q.zero(), hR)))

def affine_I_pair_identity(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +z1: Nat,
  +hy1: N.NatLt(y1, pe_q(E)), +hz1: N.NatLt(z1, pe_q(E))) ->
  B.Q.eq(
    B.Q.add(affine_I_sum(E, f, y1, z1), B.Q.if(N.nat_eq_bool(y1, z1), B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero())),
    B.Q.add(B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, z1)), B.Q.if(N.nat_eq_bool(y1, z1), B.Q.mul(N.q_of_nat(pe_q(E)), affine_slice_norm_sq(E, f, y1)), B.Q.zero()))):
  affine_I_pair_identity.go(E, f, y1, z1, hy1, hz1, N.nat_eq_bool(y1, z1), {==})

# Lemma 4.4 (Fubini swap): `sum_{x1, x2} T(x1, x2)^2 == sum_{y1, z1} I(y1, z1)`
def affine_T_sq_total(+E: PrimeEnv, +f: Vec.QVec()) -> B.Q:
  Vec.qsum_ij(~PESE, ~(+e => +x1 => +x2 => B.Q.sq(affine_T_sum(pese_pe(e), pese_v(e), x1, x2, pe_q(pese_pe(e)), 0n))), MkPESE{E, f, 0n, 0n, 0n}, pe_q(E), 0n, pe_q(E), 0n)

def affine_I_total(+E: PrimeEnv, +f: Vec.QVec()) -> B.Q:
  Vec.qsum_ij(~PESE, ~(+e => +y1 => +z1 => affine_I_sum(pese_pe(e), pese_v(e), y1, z1)), MkPESE{E, f, 0n, 0n, 0n}, pe_q(E), 0n, pe_q(E), 0n)

def affine_T_sq_k(+e: PESE, +k: Nat) -> B.Q:
  +E = pese_pe(e); +q = pe_q(E); +q0 = pe_q0(E)
  B.Q.sq(affine_T_sum(E, pese_v(e), FF.nat_div_q(q0, k), FF.nat_rem(q0, k), q, 0n))

def affine_T_sq_ij_rw.in(+E: PrimeEnv, +f: Vec.QVec(), +x1: Nat, +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), pe_q(E))) ->
  B.Q.eq(
    Vec.qsum_i(~PESE, ~(+e => +a => +b => B.Q.sq(affine_T_sum(pese_pe(e), pese_v(e), a, b, pe_q(pese_pe(e)), 0n))), MkPESE{E, f, 0n, 0n, 0n}, x1, len, start),
    Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_T_sq_k(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))), Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)}, x1, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +q = pe_q(E); +q0 = pe_q0(E); +kk = idx2(q, x1, start)
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), q,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, q)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), q,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), q)}
      +heq = Equal.trans(B.Q,
        affine_T_sq_k(MkPESE{E, f, 0n, 0n, 0n}, kk),
        B.Q.sq(affine_T_sum(E, f, x1, FF.nat_rem(q0, kk), q, 0n)),
        B.Q.sq(affine_T_sum(E, f, x1, start, q, 0n)),
        Equal.cong(Nat, B.Q, t => B.Q.sq(affine_T_sum(E, f, t, FF.nat_rem(q0, kk), q, 0n)), FF.nat_div_q(q0, kk), x1, pe_div_idx2(E, x1, start, hs)),
        Equal.cong(Nat, B.Q, t => B.Q.sq(affine_T_sum(E, f, x1, t, q, 0n)), FF.nat_rem(q0, kk), start, pe_rem_idx2(E, x1, start, hs)))
      B.Q.add_congr(B.Q.sq(affine_T_sum(E, f, x1, start, q, 0n)), affine_T_sq_k(MkPESE{E, f, 0n, 0n, 0n}, kk),
        Vec.qsum_i(~PESE, ~(+e => +a => +b => B.Q.sq(affine_T_sum(pese_pe(e), pese_v(e), a, b, pe_q(pese_pe(e)), 0n))), MkPESE{E, f, 0n, 0n, 0n}, x1, m, 1n+start),
        Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_T_sq_k(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))), Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, q}, x1, m, 1n+start),
        B.Q.eq_sym(affine_T_sq_k(MkPESE{E, f, 0n, 0n, 0n}, kk), B.Q.sq(affine_T_sum(E, f, x1, start, q, 0n)), q_eq_of_eq(affine_T_sq_k(MkPESE{E, f, 0n, 0n, 0n}, kk), B.Q.sq(affine_T_sum(E, f, x1, start, q, 0n)), heq)),
        affine_T_sq_ij_rw.in(E, f, x1, m, 1n+start, hle1))

def affine_T_sq_ij_rw(+E: PrimeEnv, +f: Vec.QVec(), +len: Nat, +start: Nat) ->
  B.Q.eq(
    Vec.qsum_ij(~PESE, ~(+e => +a => +b => B.Q.sq(affine_T_sum(pese_pe(e), pese_v(e), a, b, pe_q(pese_pe(e)), 0n))), MkPESE{E, f, 0n, 0n, 0n}, len, start, pe_q(E), 0n),
    Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_T_sq_k(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))), Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)}, len, start, pe_q(E), 0n)):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      +q = pe_q(E)
      B.Q.add_congr(
        Vec.qsum_i(~PESE, ~(+e => +a => +b => B.Q.sq(affine_T_sum(pese_pe(e), pese_v(e), a, b, pe_q(pese_pe(e)), 0n))), MkPESE{E, f, 0n, 0n, 0n}, start, q, 0n),
        Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_T_sq_k(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))), Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, q}, start, q, 0n),
        Vec.qsum_ij(~PESE, ~(+e => +a => +b => B.Q.sq(affine_T_sum(pese_pe(e), pese_v(e), a, b, pe_q(pese_pe(e)), 0n))), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start, q, 0n),
        Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_T_sq_k(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))), Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, q}, m, 1n+start, q, 0n),
        affine_T_sq_ij_rw.in(E, f, start, q, 0n, N.nat_le_refl(q)),
        affine_T_sq_ij_rw(E, f, m, 1n+start))

def affine_T_sq_k_to_i.in(+E: PrimeEnv, +f: Vec.QVec(), +k: Nat, +y1: Nat, +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), pe_q(E))) ->
  B.Q.eq(
    Vec.qsum_i(~Vec.DPair<PESE, PESE>,
      ~(+p => +i => +j => B.Q.mul(
        Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), i, pf_target(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_a(Vec.DPair.fst(PESE, PESE, p)), pese_b(Vec.DPair.fst(PESE, PESE, p)), i))),
        Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), j, pf_target(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_a(Vec.DPair.snd(PESE, PESE, p)), pese_b(Vec.DPair.snd(PESE, PESE, p)), j))))),
      Vec.MkDPair{MkPESE{E, f, FF.nat_div_q(pe_q0(E), k), FF.nat_rem(pe_q0(E), k), 0n}, MkPESE{E, f, FF.nat_div_q(pe_q0(E), k), FF.nat_rem(pe_q0(E), k), 0n}}, y1, len, start),
    Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_quad_term(MkPESE{pese_pe(Vec.DPair.fst(PESE, Nat, p)), pese_v(Vec.DPair.fst(PESE, Nat, p)), 0n, 0n, 0n}, pese_a(Vec.DPair.fst(PESE, Nat, p)), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
      Vec.MkDPair{MkPESE{E, f, k, 0n, 0n}, pe_q(E)}, y1, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +q = pe_q(E); +q0 = pe_q0(E); +x1 = FF.nat_div_q(q0, k); +x2 = FF.nat_rem(q0, k); +mm = idx2(q, y1, start)
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), q,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, q)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), q,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), q)}
      +heq = Equal.trans(B.Q,
        affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, k, mm),
        B.Q.mul(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, x2, y1))), Vec.qvec_at(f, idx2(q, FF.nat_rem(q0, mm), pf_target(E, x1, x2, FF.nat_rem(q0, mm))))),
        B.Q.mul(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, x2, y1))), Vec.qvec_at(f, idx2(q, start, pf_target(E, x1, x2, start)))),
        Equal.cong(Nat, B.Q, t => B.Q.mul(Vec.qvec_at(f, idx2(q, t, pf_target(E, x1, x2, t))), Vec.qvec_at(f, idx2(q, FF.nat_rem(q0, mm), pf_target(E, x1, x2, FF.nat_rem(q0, mm))))),
          FF.nat_div_q(q0, mm), y1, pe_div_idx2(E, y1, start, hs)),
        Equal.cong(Nat, B.Q, t => B.Q.mul(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, x2, y1))), Vec.qvec_at(f, idx2(q, t, pf_target(E, x1, x2, t)))),
          FF.nat_rem(q0, mm), start, pe_rem_idx2(E, y1, start, hs)))
      B.Q.add_congr(
        B.Q.mul(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, x2, y1))), Vec.qvec_at(f, idx2(q, start, pf_target(E, x1, x2, start)))),
        affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, k, mm),
        Vec.qsum_i(~Vec.DPair<PESE, PESE>,
          ~(+p => +i => +j => B.Q.mul(
            Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), i, pf_target(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_a(Vec.DPair.fst(PESE, PESE, p)), pese_b(Vec.DPair.fst(PESE, PESE, p)), i))),
            Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), j, pf_target(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_a(Vec.DPair.snd(PESE, PESE, p)), pese_b(Vec.DPair.snd(PESE, PESE, p)), j))))),
          Vec.MkDPair{MkPESE{E, f, x1, x2, 0n}, MkPESE{E, f, x1, x2, 0n}}, y1, m, 1n+start),
        Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_quad_term(MkPESE{pese_pe(Vec.DPair.fst(PESE, Nat, p)), pese_v(Vec.DPair.fst(PESE, Nat, p)), 0n, 0n, 0n}, pese_a(Vec.DPair.fst(PESE, Nat, p)), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
          Vec.MkDPair{MkPESE{E, f, k, 0n, 0n}, q}, y1, m, 1n+start),
        B.Q.eq_sym(affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, k, mm),
          B.Q.mul(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, x2, y1))), Vec.qvec_at(f, idx2(q, start, pf_target(E, x1, x2, start)))),
          q_eq_of_eq(affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, k, mm), B.Q.mul(Vec.qvec_at(f, idx2(q, y1, pf_target(E, x1, x2, y1))), Vec.qvec_at(f, idx2(q, start, pf_target(E, x1, x2, start)))), heq)),
        affine_T_sq_k_to_i.in(E, f, k, y1, m, 1n+start, hle1))

def affine_T_sq_k_to_i.out(+E: PrimeEnv, +f: Vec.QVec(), +k: Nat, +len: Nat, +start: Nat) ->
  B.Q.eq(
    Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
      ~(+p => +i => +j => B.Q.mul(
        Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), i, pf_target(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_a(Vec.DPair.fst(PESE, PESE, p)), pese_b(Vec.DPair.fst(PESE, PESE, p)), i))),
        Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), j, pf_target(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_a(Vec.DPair.snd(PESE, PESE, p)), pese_b(Vec.DPair.snd(PESE, PESE, p)), j))))),
      Vec.MkDPair{MkPESE{E, f, FF.nat_div_q(pe_q0(E), k), FF.nat_rem(pe_q0(E), k), 0n}, MkPESE{E, f, FF.nat_div_q(pe_q0(E), k), FF.nat_rem(pe_q0(E), k), 0n}}, len, start, pe_q(E), 0n),
    Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_quad_term(MkPESE{pese_pe(Vec.DPair.fst(PESE, Nat, p)), pese_v(Vec.DPair.fst(PESE, Nat, p)), 0n, 0n, 0n}, pese_a(Vec.DPair.fst(PESE, Nat, p)), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
      Vec.MkDPair{MkPESE{E, f, k, 0n, 0n}, pe_q(E)}, len, start, pe_q(E), 0n)):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      +q = pe_q(E); +q0 = pe_q0(E); +x1 = FF.nat_div_q(q0, k); +x2 = FF.nat_rem(q0, k)
      B.Q.add_congr(
        Vec.qsum_i(~Vec.DPair<PESE, PESE>,
          ~(+p => +i => +j => B.Q.mul(
            Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), i, pf_target(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_a(Vec.DPair.fst(PESE, PESE, p)), pese_b(Vec.DPair.fst(PESE, PESE, p)), i))),
            Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), j, pf_target(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_a(Vec.DPair.snd(PESE, PESE, p)), pese_b(Vec.DPair.snd(PESE, PESE, p)), j))))),
          Vec.MkDPair{MkPESE{E, f, x1, x2, 0n}, MkPESE{E, f, x1, x2, 0n}}, start, q, 0n),
        Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_quad_term(MkPESE{pese_pe(Vec.DPair.fst(PESE, Nat, p)), pese_v(Vec.DPair.fst(PESE, Nat, p)), 0n, 0n, 0n}, pese_a(Vec.DPair.fst(PESE, Nat, p)), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
          Vec.MkDPair{MkPESE{E, f, k, 0n, 0n}, q}, start, q, 0n),
        Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
          ~(+p => +i => +j => B.Q.mul(
            Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), i, pf_target(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_a(Vec.DPair.fst(PESE, PESE, p)), pese_b(Vec.DPair.fst(PESE, PESE, p)), i))),
            Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), j, pf_target(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_a(Vec.DPair.snd(PESE, PESE, p)), pese_b(Vec.DPair.snd(PESE, PESE, p)), j))))),
          Vec.MkDPair{MkPESE{E, f, x1, x2, 0n}, MkPESE{E, f, x1, x2, 0n}}, m, 1n+start, q, 0n),
        Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_quad_term(MkPESE{pese_pe(Vec.DPair.fst(PESE, Nat, p)), pese_v(Vec.DPair.fst(PESE, Nat, p)), 0n, 0n, 0n}, pese_a(Vec.DPair.fst(PESE, Nat, p)), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
          Vec.MkDPair{MkPESE{E, f, k, 0n, 0n}, q}, m, 1n+start, q, 0n),
        affine_T_sq_k_to_i.in(E, f, k, start, q, 0n, N.nat_le_refl(q)),
        affine_T_sq_k_to_i.out(E, f, k, m, 1n+start))

def quad_from_eq_i(+E: PrimeEnv, +f: Vec.QVec(), +k: Nat, +len: Nat, +start: Nat) ->
  {Vec.qsum_from(~PESE, ~(+e => +m => affine_quad_term(MkPESE{pese_pe(e), pese_v(e), 0n, 0n, 0n}, pese_a(e), m)), MkPESE{E, f, k, 0n, 0n}, len, start) ==
   Vec.qsum_i(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, k, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(affine_quad_term(MkPESE{E, f, 0n, 0n, 0n}, k, start), t),
        Vec.qsum_from(~PESE, ~(+e => +mm => affine_quad_term(MkPESE{pese_pe(e), pese_v(e), 0n, 0n, 0n}, pese_a(e), mm)), MkPESE{E, f, k, 0n, 0n}, m, 1n+start),
        Vec.qsum_i(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, k, m, 1n+start),
        quad_from_eq_i(E, f, k, m, 1n+start))

def affine_T_sq_k_eq_quad_i(+E: PrimeEnv, +f: Vec.QVec(), +k: Nat) ->
  B.Q.eq(affine_T_sq_k(MkPESE{E, f, 0n, 0n, 0n}, k), Vec.qsum_i(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, k, N.nat_mul(pe_q(E), pe_q(E)), 0n)):
  +q = pe_q(E); +q0 = pe_q0(E); +x1 = FF.nat_div_q(q0, k); +x2 = FF.nat_rem(q0, k); +nn = N.nat_mul(q, q)
  +h1 = qsum_mul_prod(~PESE, ~PESE,
    ~(+e => +i => Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), i, pf_target(pese_pe(e), pese_a(e), pese_b(e), i)))),
    ~(+e => +j => Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), j, pf_target(pese_pe(e), pese_a(e), pese_b(e), j)))),
    MkPESE{E, f, x1, x2, 0n}, MkPESE{E, f, x1, x2, 0n}, q, 0n, q, 0n)
  +h2 = affine_T_sq_k_to_i.out(E, f, k, q, 0n)
  +h3 = B.Q.eq_sym(
    Vec.qsum(~PESE, ~(+e => +m => affine_quad_term(MkPESE{pese_pe(e), pese_v(e), 0n, 0n, 0n}, pese_a(e), m)), MkPESE{E, f, k, 0n, 0n}, nn),
    Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_quad_term(MkPESE{pese_pe(Vec.DPair.fst(PESE, Nat, p)), pese_v(Vec.DPair.fst(PESE, Nat, p)), 0n, 0n, 0n}, pese_a(Vec.DPair.fst(PESE, Nat, p)), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
      Vec.MkDPair{MkPESE{E, f, k, 0n, 0n}, q}, q, 0n, q, 0n),
    qsum_split_mul(~PESE, ~(+e => +m => affine_quad_term(MkPESE{pese_pe(e), pese_v(e), 0n, 0n, 0n}, pese_a(e), m)), MkPESE{E, f, k, 0n, 0n}, q, q))
  +h4 = q_eq_of_eq(
    Vec.qsum(~PESE, ~(+e => +m => affine_quad_term(MkPESE{pese_pe(e), pese_v(e), 0n, 0n, 0n}, pese_a(e), m)), MkPESE{E, f, k, 0n, 0n}, nn),
    Vec.qsum_i(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, k, nn, 0n),
    quad_from_eq_i(E, f, k, nn, 0n))
  B.Q.eq_trans(affine_T_sq_k(MkPESE{E, f, 0n, 0n, 0n}, k),
    Vec.qsum(~PESE, ~(+e => +m => affine_quad_term(MkPESE{pese_pe(e), pese_v(e), 0n, 0n, 0n}, pese_a(e), m)), MkPESE{E, f, k, 0n, 0n}, nn),
    Vec.qsum_i(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, k, nn, 0n),
    B.Q.eq_t3(affine_T_sq_k(MkPESE{E, f, 0n, 0n, 0n}, k),
      Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
        ~(+p => +i => +j => B.Q.mul(
          Vec.qvec_at(pese_v(Vec.DPair.fst(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.fst(PESE, PESE, p))), i, pf_target(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_a(Vec.DPair.fst(PESE, PESE, p)), pese_b(Vec.DPair.fst(PESE, PESE, p)), i))),
          Vec.qvec_at(pese_v(Vec.DPair.snd(PESE, PESE, p)), idx2(pe_q(pese_pe(Vec.DPair.snd(PESE, PESE, p))), j, pf_target(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_a(Vec.DPair.snd(PESE, PESE, p)), pese_b(Vec.DPair.snd(PESE, PESE, p)), j))))),
        Vec.MkDPair{MkPESE{E, f, x1, x2, 0n}, MkPESE{E, f, x1, x2, 0n}}, q, 0n, q, 0n),
      Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_quad_term(MkPESE{pese_pe(Vec.DPair.fst(PESE, Nat, p)), pese_v(Vec.DPair.fst(PESE, Nat, p)), 0n, 0n, 0n}, pese_a(Vec.DPair.fst(PESE, Nat, p)), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))),
        Vec.MkDPair{MkPESE{E, f, k, 0n, 0n}, q}, q, 0n, q, 0n),
      Vec.qsum(~PESE, ~(+e => +m => affine_quad_term(MkPESE{pese_pe(e), pese_v(e), 0n, 0n, 0n}, pese_a(e), m)), MkPESE{E, f, k, 0n, 0n}, nn),
      h1, h2, h3), h4)

def affine_T_sq_sum_to_ij(+E: PrimeEnv, +f: Vec.QVec(), +len: Nat, +start: Nat) ->
  B.Q.eq(
    Vec.qsum_from(~PESE, ~affine_T_sq_k, MkPESE{E, f, 0n, 0n, 0n}, len, start),
    Vec.qsum_ij(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, len, start, N.nat_mul(pe_q(E), pe_q(E)), 0n)):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      B.Q.add_congr(affine_T_sq_k(MkPESE{E, f, 0n, 0n, 0n}, start),
        Vec.qsum_i(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, start, N.nat_mul(pe_q(E), pe_q(E)), 0n),
        Vec.qsum_from(~PESE, ~affine_T_sq_k, MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start),
        Vec.qsum_ij(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start, N.nat_mul(pe_q(E), pe_q(E)), 0n),
        affine_T_sq_k_eq_quad_i(E, f, start), affine_T_sq_sum_to_ij(E, f, m, 1n+start))

def quad_ji_eq_from(+E: PrimeEnv, +f: Vec.QVec(), +len: Nat, +start: Nat) ->
  {Vec.qsum_ji(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, N.nat_mul(pe_q(E), pe_q(E)), 0n, len, start) ==
   Vec.qsum_from(~PESE, ~(+e => +m => Vec.qsum_j(~PESE, ~affine_quad_term, e, m, N.nat_mul(pe_q(pese_pe(e)), pe_q(pese_pe(e))), 0n)), MkPESE{E, f, 0n, 0n, 0n}, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(Vec.qsum_j(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, start, N.nat_mul(pe_q(E), pe_q(E)), 0n), t),
        Vec.qsum_ji(~PESE, ~affine_quad_term, MkPESE{E, f, 0n, 0n, 0n}, N.nat_mul(pe_q(E), pe_q(E)), 0n, m, 1n+start),
        Vec.qsum_from(~PESE, ~(+e => +mm => Vec.qsum_j(~PESE, ~affine_quad_term, e, mm, N.nat_mul(pe_q(pese_pe(e)), pe_q(pese_pe(e))), 0n)), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start),
        quad_ji_eq_from(E, f, m, 1n+start))

def quad_ij_eq_I_total.in(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +len: Nat, +start: Nat) ->
  {Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => Vec.qsum_j(~PESE, ~affine_quad_term, Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b), N.nat_mul(pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p))), pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p)))), 0n)),
     Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)}, y1, len, start) ==
   Vec.qsum_i(~PESE, ~(+e => +a => +b => affine_I_sum(pese_pe(e), pese_v(e), a, b)), MkPESE{E, f, 0n, 0n, 0n}, y1, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(affine_I_sum(E, f, y1, start), t),
        Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => Vec.qsum_j(~PESE, ~affine_quad_term, Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b), N.nat_mul(pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p))), pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p)))), 0n)),
          Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)}, y1, m, 1n+start),
        Vec.qsum_i(~PESE, ~(+e => +a => +b => affine_I_sum(pese_pe(e), pese_v(e), a, b)), MkPESE{E, f, 0n, 0n, 0n}, y1, m, 1n+start),
        quad_ij_eq_I_total.in(E, f, y1, m, 1n+start))

def quad_ij_eq_I_total(+E: PrimeEnv, +f: Vec.QVec(), +len: Nat, +start: Nat) ->
  {Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => Vec.qsum_j(~PESE, ~affine_quad_term, Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b), N.nat_mul(pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p))), pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p)))), 0n)),
     Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)}, len, start, pe_q(E), 0n) ==
   Vec.qsum_ij(~PESE, ~(+e => +a => +b => affine_I_sum(pese_pe(e), pese_v(e), a, b)), MkPESE{E, f, 0n, 0n, 0n}, len, start, pe_q(E), 0n) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.trans(B.Q,
        B.Q.add(
          Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => Vec.qsum_j(~PESE, ~affine_quad_term, Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b), N.nat_mul(pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p))), pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p)))), 0n)),
            Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)}, start, pe_q(E), 0n),
          Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => Vec.qsum_j(~PESE, ~affine_quad_term, Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b), N.nat_mul(pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p))), pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p)))), 0n)),
            Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)}, m, 1n+start, pe_q(E), 0n)),
        B.Q.add(
          Vec.qsum_i(~PESE, ~(+e => +a => +b => affine_I_sum(pese_pe(e), pese_v(e), a, b)), MkPESE{E, f, 0n, 0n, 0n}, start, pe_q(E), 0n),
          Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => Vec.qsum_j(~PESE, ~affine_quad_term, Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b), N.nat_mul(pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p))), pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p)))), 0n)),
            Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)}, m, 1n+start, pe_q(E), 0n)),
        B.Q.add(
          Vec.qsum_i(~PESE, ~(+e => +a => +b => affine_I_sum(pese_pe(e), pese_v(e), a, b)), MkPESE{E, f, 0n, 0n, 0n}, start, pe_q(E), 0n),
          Vec.qsum_ij(~PESE, ~(+e => +a => +b => affine_I_sum(pese_pe(e), pese_v(e), a, b)), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start, pe_q(E), 0n)),
        Equal.cong(B.Q, B.Q, t => B.Q.add(t, Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => Vec.qsum_j(~PESE, ~affine_quad_term, Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b), N.nat_mul(pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p))), pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p)))), 0n)),
          Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)}, m, 1n+start, pe_q(E), 0n)),
          Vec.qsum_i(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => Vec.qsum_j(~PESE, ~affine_quad_term, Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b), N.nat_mul(pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p))), pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p)))), 0n)),
            Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)}, start, pe_q(E), 0n),
          Vec.qsum_i(~PESE, ~(+e => +a => +b => affine_I_sum(pese_pe(e), pese_v(e), a, b)), MkPESE{E, f, 0n, 0n, 0n}, start, pe_q(E), 0n),
          quad_ij_eq_I_total.in(E, f, start, pe_q(E), 0n)),
        Equal.cong(B.Q, B.Q, t => B.Q.add(Vec.qsum_i(~PESE, ~(+e => +a => +b => affine_I_sum(pese_pe(e), pese_v(e), a, b)), MkPESE{E, f, 0n, 0n, 0n}, start, pe_q(E), 0n), t),
          Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => Vec.qsum_j(~PESE, ~affine_quad_term, Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b), N.nat_mul(pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p))), pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p)))), 0n)),
            Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)}, m, 1n+start, pe_q(E), 0n),
          Vec.qsum_ij(~PESE, ~(+e => +a => +b => affine_I_sum(pese_pe(e), pese_v(e), a, b)), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start, pe_q(E), 0n),
          quad_ij_eq_I_total(E, f, m, 1n+start)))

def affine_T_sq_sum_eq_I_sum(+E: PrimeEnv, +f: Vec.QVec()) -> B.Q.eq(affine_T_sq_total(E, f), affine_I_total(E, f)):
  +q = pe_q(E); +nn = N.nat_mul(q, q); +e0 = {MkPESE{E, f, 0n, 0n, 0n} : PESE}
  +hA = B.Q.eq_trans(affine_T_sq_total(E, f), Vec.qsum(~PESE, ~affine_T_sq_k, e0, nn),
    Vec.qsum_ij(~PESE, ~affine_quad_term, e0, nn, 0n, nn, 0n),
    B.Q.eq_trans(affine_T_sq_total(E, f),
      Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_T_sq_k(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))), Vec.MkDPair{e0, q}, q, 0n, q, 0n),
      Vec.qsum(~PESE, ~affine_T_sq_k, e0, nn),
      affine_T_sq_ij_rw(E, f, q, 0n),
      B.Q.eq_sym(Vec.qsum(~PESE, ~affine_T_sq_k, e0, nn),
        Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => affine_T_sq_k(Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b))), Vec.MkDPair{e0, q}, q, 0n, q, 0n),
        qsum_split_mul(~PESE, ~affine_T_sq_k, e0, q, q))),
    affine_T_sq_sum_to_ij(E, f, nn, 0n))
  +hB = Vec.qsum_ij_swap(~PESE, ~affine_quad_term, e0, nn, 0n, nn, 0n)
  +hC = B.Q.eq_t3(
    Vec.qsum_ji(~PESE, ~affine_quad_term, e0, nn, 0n, nn, 0n),
    Vec.qsum(~PESE, ~(+e => +m => Vec.qsum_j(~PESE, ~affine_quad_term, e, m, N.nat_mul(pe_q(pese_pe(e)), pe_q(pese_pe(e))), 0n)), e0, nn),
    Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => Vec.qsum_j(~PESE, ~affine_quad_term, Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b), N.nat_mul(pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p))), pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p)))), 0n)), Vec.MkDPair{e0, q}, q, 0n, q, 0n),
    affine_I_total(E, f),
    q_eq_of_eq(
      Vec.qsum_ji(~PESE, ~affine_quad_term, e0, nn, 0n, nn, 0n),
      Vec.qsum(~PESE, ~(+e => +m => Vec.qsum_j(~PESE, ~affine_quad_term, e, m, N.nat_mul(pe_q(pese_pe(e)), pe_q(pese_pe(e))), 0n)), e0, nn),
      quad_ji_eq_from(E, f, nn, 0n)),
    qsum_split_mul(~PESE, ~(+e => +m => Vec.qsum_j(~PESE, ~affine_quad_term, e, m, N.nat_mul(pe_q(pese_pe(e)), pe_q(pese_pe(e))), 0n)), e0, q, q),
    q_eq_of_eq(
      Vec.qsum_ij(~Vec.DPair<PESE, Nat>, ~(+p => +a => +b => Vec.qsum_j(~PESE, ~affine_quad_term, Vec.DPair.fst(PESE, Nat, p), idx2(Vec.DPair.snd(PESE, Nat, p), a, b), N.nat_mul(pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p))), pe_q(pese_pe(Vec.DPair.fst(PESE, Nat, p)))), 0n)), Vec.MkDPair{e0, q}, q, 0n, q, 0n),
      affine_I_total(E, f), quad_ij_eq_I_total(E, f, q, 0n)))
  B.Q.eq_t3(affine_T_sq_total(E, f),
    Vec.qsum_ij(~PESE, ~affine_quad_term, e0, nn, 0n, nn, 0n),
    Vec.qsum_ji(~PESE, ~affine_quad_term, e0, nn, 0n, nn, 0n),
    affine_I_total(E, f), hA, hB, hC)

# Lemma 4.5 (Energy identity): `sum_{x1, x2} T(x1, x2)^2 + sum_{y1} S(y1)^2 == q * ||f||^2`
def qsum_i_kron_const(+c: B.Q, +y1: Nat, +len: Nat, +start: Nat) ->
  {Vec.qsum_i(~B.Q, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), x, B.Q.zero())), c, y1, len, start) ==
   Vec.qsum_from(~Vec.DPair<B.Q, Nat>, ~(+p => +b => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(B.Q, Nat, p), b), Vec.DPair.fst(B.Q, Nat, p), B.Q.zero())), Vec.MkDPair{c, y1}, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(B.Q.if(N.nat_eq_bool(y1, start), c, B.Q.zero()), t),
        Vec.qsum_i(~B.Q, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), x, B.Q.zero())), c, y1, m, 1n+start),
        Vec.qsum_from(~Vec.DPair<B.Q, Nat>, ~(+p => +b => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(B.Q, Nat, p), b), Vec.DPair.fst(B.Q, Nat, p), B.Q.zero())), Vec.MkDPair{c, y1}, m, 1n+start),
        qsum_i_kron_const(c, y1, m, 1n+start))

def qsum_i_kron_dep(~Env: Data, ~h: @+e: Env -> @+i: Nat -> B.Q, +e: Env, +y1: Nat, +len: Nat, +start: Nat) ->
  {Vec.qsum_i(~Env, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), h(x, a), B.Q.zero())), e, y1, len, start) ==
   Vec.qsum_i(~B.Q, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), x, B.Q.zero())), h(e, y1), y1, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(B.Q.if(N.nat_eq_bool(y1, start), h(e, y1), B.Q.zero()), t),
        Vec.qsum_i(~Env, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), h(x, a), B.Q.zero())), e, y1, m, 1n+start),
        Vec.qsum_i(~B.Q, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), x, B.Q.zero())), h(e, y1), y1, m, 1n+start),
        qsum_i_kron_dep(~Env, ~h, e, y1, m, 1n+start))

def qsum_ij_kron_diag(~Env: Data, ~h: @+e: Env -> @+i: Nat -> B.Q, +e: Env, +n: Nat, +len: Nat, +start: Nat,
  hle: N.NatLe(Nat.add(start, len), n)) ->
  B.Q.eq(
    Vec.qsum_ij(~Env, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), h(x, a), B.Q.zero())), e, len, start, n, 0n),
    Vec.qsum_from(~Env, ~h, e, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +hs = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), n,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, n)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), n,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), n)}
      +hrow_eq = Equal.trans(B.Q,
        Vec.qsum_i(~Env, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), h(x, a), B.Q.zero())), e, start, n, 0n),
        Vec.qsum_i(~B.Q, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), x, B.Q.zero())), h(e, start), start, n, 0n),
        Vec.qsum(~Vec.DPair<B.Q, Nat>, ~(+p => +b => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(B.Q, Nat, p), b), Vec.DPair.fst(B.Q, Nat, p), B.Q.zero())), Vec.MkDPair{h(e, start), start}, n),
        qsum_i_kron_dep(~Env, ~h, e, start, n, 0n), qsum_i_kron_const(h(e, start), start, n, 0n))
      +hrow = B.Eq.subst(B.Q, t => B.Q.eq(t, h(e, start)),
        Vec.qsum(~Vec.DPair<B.Q, Nat>, ~(+p => +b => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(B.Q, Nat, p), b), Vec.DPair.fst(B.Q, Nat, p), B.Q.zero())), Vec.MkDPair{h(e, start), start}, n),
        Vec.qsum_i(~Env, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), h(x, a), B.Q.zero())), e, start, n, 0n),
        Equal.sym(B.Q,
          Vec.qsum_i(~Env, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), h(x, a), B.Q.zero())), e, start, n, 0n),
          Vec.qsum(~Vec.DPair<B.Q, Nat>, ~(+p => +b => B.Q.if(N.nat_eq_bool(Vec.DPair.snd(B.Q, Nat, p), b), Vec.DPair.fst(B.Q, Nat, p), B.Q.zero())), Vec.MkDPair{h(e, start), start}, n),
          hrow_eq),
        qsum_kronecker(~B.Q, ~(+c => _ => c), h(e, start), start, n, hs))
      B.Q.add_congr(
        Vec.qsum_i(~Env, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), h(x, a), B.Q.zero())), e, start, n, 0n), h(e, start),
        Vec.qsum_ij(~Env, ~(+x => +a => +b => B.Q.if(N.nat_eq_bool(a, b), h(x, a), B.Q.zero())), e, m, 1n+start, n, 0n),
        Vec.qsum_from(~Env, ~h, e, m, 1n+start),
        hrow, qsum_ij_kron_diag(~Env, ~h, e, n, m, 1n+start, hle1))

def slice_sum_total_eq_vec_sum.in(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +len: Nat, +start: Nat) ->
  {Vec.qsum_from(~PESE, ~(+e => +u => Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), pese_a(e), u))), MkPESE{E, f, y1, 0n, 0n}, len, start) ==
   Vec.qsum_i(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, pe_q(E)}, y1, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(Vec.qvec_at(f, idx2(pe_q(E), y1, start)), t),
        Vec.qsum_from(~PESE, ~(+e => +u => Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), pese_a(e), u))), MkPESE{E, f, y1, 0n, 0n}, m, 1n+start),
        Vec.qsum_i(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, pe_q(E)}, y1, m, 1n+start),
        slice_sum_total_eq_vec_sum.in(E, f, y1, m, 1n+start))

def slice_sum_total_eq_vec_sum.out(+E: PrimeEnv, +f: Vec.QVec(), +len: Nat, +start: Nat) ->
  {Vec.qsum_from(~PESE, ~(+e => +y1 => affine_slice_sum(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, len, start) ==
   Vec.qsum_ij(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, pe_q(E)}, len, start, pe_q(E), 0n) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.trans(B.Q,
        B.Q.add(affine_slice_sum(E, f, start), Vec.qsum_from(~PESE, ~(+e => +y1 => affine_slice_sum(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start)),
        B.Q.add(Vec.qsum_i(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, pe_q(E)}, start, pe_q(E), 0n),
          Vec.qsum_from(~PESE, ~(+e => +y1 => affine_slice_sum(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start)),
        B.Q.add(Vec.qsum_i(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, pe_q(E)}, start, pe_q(E), 0n),
          Vec.qsum_ij(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, pe_q(E)}, m, 1n+start, pe_q(E), 0n)),
        Equal.cong(B.Q, B.Q, t => B.Q.add(t, Vec.qsum_from(~PESE, ~(+e => +y1 => affine_slice_sum(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start)),
          affine_slice_sum(E, f, start),
          Vec.qsum_i(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, pe_q(E)}, start, pe_q(E), 0n),
          slice_sum_total_eq_vec_sum.in(E, f, start, pe_q(E), 0n)),
        Equal.cong(B.Q, B.Q, t => B.Q.add(Vec.qsum_i(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, pe_q(E)}, start, pe_q(E), 0n), t),
          Vec.qsum_from(~PESE, ~(+e => +y1 => affine_slice_sum(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start),
          Vec.qsum_ij(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, pe_q(E)}, m, 1n+start, pe_q(E), 0n),
          slice_sum_total_eq_vec_sum.out(E, f, m, 1n+start)))

def slice_sum_total_eq_vec_sum(+E: PrimeEnv, +f: Vec.QVec(), hf: {RM.vec_len(f) == N.nat_mul(pe_q(E), pe_q(E)) : Nat}) ->
  B.Q.eq(Vec.qsum(~PESE, ~(+e => +y1 => affine_slice_sum(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)), RM.vec_sum(f)):
  +q = pe_q(E); +nn = N.nat_mul(q, q)
  B.Q.eq_t3(
    Vec.qsum(~PESE, ~(+e => +y1 => affine_slice_sum(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, q),
    Vec.qsum_ij(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, q}, q, 0n, q, 0n),
    Vec.qsum(~Vec.QVec(), ~(+w => +k => Vec.qvec_at(w, k)), f, nn),
    RM.vec_sum(f),
    q_eq_of_eq(
      Vec.qsum(~PESE, ~(+e => +y1 => affine_slice_sum(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, q),
      Vec.qsum_ij(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, q}, q, 0n, q, 0n),
      slice_sum_total_eq_vec_sum.out(E, f, q, 0n)),
    B.Q.eq_sym(Vec.qsum(~Vec.QVec(), ~(+w => +k => Vec.qvec_at(w, k)), f, nn),
      Vec.qsum_ij(~Vec.DPair<Vec.QVec(), Nat>, ~(+p => +a => +b => Vec.qvec_at(Vec.DPair.fst(Vec.QVec(), Nat, p), idx2(Vec.DPair.snd(Vec.QVec(), Nat, p), a, b))), Vec.MkDPair{f, q}, q, 0n, q, 0n),
      qsum_split_mul(~Vec.QVec(), ~(+w => +k => Vec.qvec_at(w, k)), f, q, q)),
    B.Q.eq_sym(RM.vec_sum(f), Vec.qsum(~Vec.QVec(), ~(+w => +k => Vec.qvec_at(w, k)), f, nn), vec_sum_eq_qsum(nn, f, hf)))

def slice_norm_sq_total.in(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +len: Nat, +start: Nat) ->
  {Vec.qsum_from(~PESE, ~(+e => +u => B.Q.sq(Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), pese_a(e), u)))), MkPESE{E, f, y1, 0n, 0n}, len, start) ==
   Vec.qsum_i(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
     ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
     Vec.MkDPair{Vec.MkDPair{f, f}, pe_q(E)}, y1, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(B.Q.sq(Vec.qvec_at(f, idx2(pe_q(E), y1, start))), t),
        Vec.qsum_from(~PESE, ~(+e => +u => B.Q.sq(Vec.qvec_at(pese_v(e), idx2(pe_q(pese_pe(e)), pese_a(e), u)))), MkPESE{E, f, y1, 0n, 0n}, m, 1n+start),
        Vec.qsum_i(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
          ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
          Vec.MkDPair{Vec.MkDPair{f, f}, pe_q(E)}, y1, m, 1n+start),
        slice_norm_sq_total.in(E, f, y1, m, 1n+start))

def slice_norm_sq_total.out(+E: PrimeEnv, +f: Vec.QVec(), +len: Nat, +start: Nat) ->
  {Vec.qsum_from(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, len, start) ==
   Vec.qsum_ij(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
     ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
     Vec.MkDPair{Vec.MkDPair{f, f}, pe_q(E)}, len, start, pe_q(E), 0n) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.trans(B.Q,
        B.Q.add(affine_slice_norm_sq(E, f, start), Vec.qsum_from(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start)),
        B.Q.add(Vec.qsum_i(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
          ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
          Vec.MkDPair{Vec.MkDPair{f, f}, pe_q(E)}, start, pe_q(E), 0n),
          Vec.qsum_from(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start)),
        B.Q.add(Vec.qsum_i(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
          ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
          Vec.MkDPair{Vec.MkDPair{f, f}, pe_q(E)}, start, pe_q(E), 0n),
          Vec.qsum_ij(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
            ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
            Vec.MkDPair{Vec.MkDPair{f, f}, pe_q(E)}, m, 1n+start, pe_q(E), 0n)),
        Equal.cong(B.Q, B.Q, t => B.Q.add(t, Vec.qsum_from(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start)),
          affine_slice_norm_sq(E, f, start),
          Vec.qsum_i(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
            ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
            Vec.MkDPair{Vec.MkDPair{f, f}, pe_q(E)}, start, pe_q(E), 0n),
          slice_norm_sq_total.in(E, f, start, pe_q(E), 0n)),
        Equal.cong(B.Q, B.Q, t => B.Q.add(Vec.qsum_i(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
          ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
          Vec.MkDPair{Vec.MkDPair{f, f}, pe_q(E)}, start, pe_q(E), 0n), t),
          Vec.qsum_from(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start),
          Vec.qsum_ij(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
            ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
            Vec.MkDPair{Vec.MkDPair{f, f}, pe_q(E)}, m, 1n+start, pe_q(E), 0n),
          slice_norm_sq_total.out(E, f, m, 1n+start)))

def slice_norm_sq_total_eq_norm_sq(+E: PrimeEnv, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(pe_q(E), pe_q(E)) : Nat}) ->
  B.Q.eq(Vec.qsum(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, pe_q(E)), RM.norm_sq(f)):
  +q = pe_q(E); +nn = N.nat_mul(q, q)
  B.Q.eq_t3(
    Vec.qsum(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, q),
    Vec.qsum_ij(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
      ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
      Vec.MkDPair{Vec.MkDPair{f, f}, q}, q, 0n, q, 0n),
    Vec.qsum(~Vec.DPair<Vec.QVec(), Vec.QVec()>, ~Vec.qdot_term, Vec.MkDPair{f, f}, nn),
    RM.norm_sq(f),
    q_eq_of_eq(
      Vec.qsum(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), MkPESE{E, f, 0n, 0n, 0n}, q),
      Vec.qsum_ij(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
        ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
        Vec.MkDPair{Vec.MkDPair{f, f}, q}, q, 0n, q, 0n),
      slice_norm_sq_total.out(E, f, q, 0n)),
    B.Q.eq_sym(Vec.qsum(~Vec.DPair<Vec.QVec(), Vec.QVec()>, ~Vec.qdot_term, Vec.MkDPair{f, f}, nn),
      Vec.qsum_ij(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
        ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
        Vec.MkDPair{Vec.MkDPair{f, f}, q}, q, 0n, q, 0n),
      qsum_split_mul(~Vec.DPair<Vec.QVec(), Vec.QVec()>, ~Vec.qdot_term, Vec.MkDPair{f, f}, q, q)),
    B.Q.eq_sym(RM.norm_sq(f), Vec.qsum(~Vec.DPair<Vec.QVec(), Vec.QVec()>, ~Vec.qdot_term, Vec.MkDPair{f, f}, nn), Vec.qdot_eq_qsum(nn, f, f, hf, hf)))

def affine_pair_sum_eq.in(+E: PrimeEnv, +f: Vec.QVec(), +y1: Nat, +hy1: N.NatLt(y1, pe_q(E)), +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), pe_q(E))) ->
  B.Q.eq(
    Vec.qsum_i(~Vec.DPair<PESE, PESE>,
      ~(+p => +a => +b => B.Q.add(affine_I_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a, b),
        B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), a)), B.Q.zero()))),
      Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, MkPESE{E, f, 0n, 0n, 0n}}, y1, len, start),
    Vec.qsum_i(~Vec.DPair<Vec.DPair<PESE, PESE>, PESE>,
      ~(+p => +a => +b => B.Q.add(
        B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), a),
                affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), b)),
        B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)))), affine_slice_norm_sq(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), pese_v(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), a)), B.Q.zero()))),
      Vec.MkDPair{Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, MkPESE{E, f, 0n, 0n, 0n}}, MkPESE{E, f, 0n, 0n, 0n}}, y1, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +q = pe_q(E); +e0 = {MkPESE{E, f, 0n, 0n, 0n} : PESE}
      +hz1 = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), q,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, q)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), q,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), q)}
      B.Q.add_congr(
        B.Q.add(affine_I_sum(E, f, y1, start), B.Q.if(N.nat_eq_bool(y1, start), B.Q.sq(affine_slice_sum(E, f, y1)), B.Q.zero())),
        B.Q.add(B.Q.mul(affine_slice_sum(E, f, y1), affine_slice_sum(E, f, start)), B.Q.if(N.nat_eq_bool(y1, start), B.Q.mul(N.q_of_nat(q), affine_slice_norm_sq(E, f, y1)), B.Q.zero())),
        Vec.qsum_i(~Vec.DPair<PESE, PESE>,
          ~(+p => +a => +b => B.Q.add(affine_I_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a, b),
            B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), a)), B.Q.zero()))),
          Vec.MkDPair{e0, e0}, y1, m, 1n+start),
        Vec.qsum_i(~Vec.DPair<Vec.DPair<PESE, PESE>, PESE>,
          ~(+p => +a => +b => B.Q.add(
            B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), a),
                    affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), b)),
            B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)))), affine_slice_norm_sq(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), pese_v(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), a)), B.Q.zero()))),
          Vec.MkDPair{Vec.MkDPair{e0, e0}, e0}, y1, m, 1n+start),
        affine_I_pair_identity(E, f, y1, start, hy1, hz1),
        affine_pair_sum_eq.in(E, f, y1, hy1, m, 1n+start, hle1))

def affine_pair_sum_eq(+E: PrimeEnv, +f: Vec.QVec(), +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), pe_q(E))) ->
  B.Q.eq(
    Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
      ~(+p => +a => +b => B.Q.add(affine_I_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a, b),
        B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), a)), B.Q.zero()))),
      Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, MkPESE{E, f, 0n, 0n, 0n}}, len, start, pe_q(E), 0n),
    Vec.qsum_ij(~Vec.DPair<Vec.DPair<PESE, PESE>, PESE>,
      ~(+p => +a => +b => B.Q.add(
        B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), a),
                affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), b)),
        B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)))), affine_slice_norm_sq(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), pese_v(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), a)), B.Q.zero()))),
      Vec.MkDPair{Vec.MkDPair{MkPESE{E, f, 0n, 0n, 0n}, MkPESE{E, f, 0n, 0n, 0n}}, MkPESE{E, f, 0n, 0n, 0n}}, len, start, pe_q(E), 0n)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +q = pe_q(E); +e0 = {MkPESE{E, f, 0n, 0n, 0n} : PESE}
      +hy1 = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), q,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, q)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), q,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), q)}
      B.Q.add_congr(
        Vec.qsum_i(~Vec.DPair<PESE, PESE>,
          ~(+p => +a => +b => B.Q.add(affine_I_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a, b),
            B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), a)), B.Q.zero()))),
          Vec.MkDPair{e0, e0}, start, q, 0n),
        Vec.qsum_i(~Vec.DPair<Vec.DPair<PESE, PESE>, PESE>,
          ~(+p => +a => +b => B.Q.add(
            B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), a),
                    affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), b)),
            B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)))), affine_slice_norm_sq(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), pese_v(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), a)), B.Q.zero()))),
          Vec.MkDPair{Vec.MkDPair{e0, e0}, e0}, start, q, 0n),
        Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
          ~(+p => +a => +b => B.Q.add(affine_I_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a, b),
            B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), a)), B.Q.zero()))),
          Vec.MkDPair{e0, e0}, m, 1n+start, q, 0n),
        Vec.qsum_ij(~Vec.DPair<Vec.DPair<PESE, PESE>, PESE>,
          ~(+p => +a => +b => B.Q.add(
            B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), a),
                    affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), b)),
            B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)))), affine_slice_norm_sq(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), pese_v(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), a)), B.Q.zero()))),
          Vec.MkDPair{Vec.MkDPair{e0, e0}, e0}, m, 1n+start, q, 0n),
        affine_pair_sum_eq.in(E, f, start, hy1, q, 0n, N.nat_le_refl(q)),
        affine_pair_sum_eq(E, f, m, 1n+start, hle1))

def affine_q_mul_slice_norm_eq(+E: PrimeEnv, +f: Vec.QVec(), +len: Nat, +start: Nat) ->
  {Vec.qsum_from(~PESE, ~(+e => +y1 => B.Q.mul(N.q_of_nat(pe_q(pese_pe(e))), affine_slice_norm_sq(pese_pe(e), pese_v(e), y1))), MkPESE{E, f, 0n, 0n, 0n}, len, start) ==
   Vec.qsum_from(~Vec.DPair<B.Q, PESE>, ~(+p => +y1 => B.Q.mul(Vec.DPair.fst(B.Q, PESE, p), affine_slice_norm_sq(pese_pe(Vec.DPair.snd(B.Q, PESE, p)), pese_v(Vec.DPair.snd(B.Q, PESE, p)), y1))),
     Vec.MkDPair{N.q_of_nat(pe_q(E)), MkPESE{E, f, 0n, 0n, 0n}}, len, start) : B.Q}:
  match len:
    case 0n: {==}
    case 1n+m:
      Equal.cong(B.Q, B.Q, t => B.Q.add(B.Q.mul(N.q_of_nat(pe_q(E)), affine_slice_norm_sq(E, f, start)), t),
        Vec.qsum_from(~PESE, ~(+e => +y1 => B.Q.mul(N.q_of_nat(pe_q(pese_pe(e))), affine_slice_norm_sq(pese_pe(e), pese_v(e), y1))), MkPESE{E, f, 0n, 0n, 0n}, m, 1n+start),
        Vec.qsum_from(~Vec.DPair<B.Q, PESE>, ~(+p => +y1 => B.Q.mul(Vec.DPair.fst(B.Q, PESE, p), affine_slice_norm_sq(pese_pe(Vec.DPair.snd(B.Q, PESE, p)), pese_v(Vec.DPair.snd(B.Q, PESE, p)), y1))),
          Vec.MkDPair{N.q_of_nat(pe_q(E)), MkPESE{E, f, 0n, 0n, 0n}}, m, 1n+start),
        affine_q_mul_slice_norm_eq(E, f, m, 1n+start))

def affine_energy_identity(+E: PrimeEnv, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(pe_q(E), pe_q(E)) : Nat}, horth: RM.orth_const(f)) ->
  B.Q.eq(B.Q.add(affine_T_sq_total(E, f), Vec.qsum(~PESE, ~(+e => +y1 => B.Q.sq(affine_slice_sum(pese_pe(e), pese_v(e), y1))), MkPESE{E, f, 0n, 0n, 0n}, pe_q(E))),
         B.Q.mul(N.q_of_nat(pe_q(E)), RM.norm_sq(f))):
  +q = pe_q(E); +e0 = {MkPESE{E, f, 0n, 0n, 0n} : PESE}
  +sumS2 = Vec.qsum(~PESE, ~(+e => +y1 => B.Q.sq(affine_slice_sum(pese_pe(e), pese_v(e), y1))), e0, q)
  +sumS = Vec.qsum(~PESE, ~(+e => +y1 => affine_slice_sum(pese_pe(e), pese_v(e), y1)), e0, q)
  +hL = B.Q.eq_trans(B.Q.add(affine_T_sq_total(E, f), sumS2),
    B.Q.add(affine_I_total(E, f), Vec.qsum_ij(~PESE, ~(+e => +a => +b => B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(e), pese_v(e), a)), B.Q.zero())), e0, q, 0n, q, 0n)),
    Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
      ~(+p => +a => +b => B.Q.add(affine_I_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a, b),
        B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), a)), B.Q.zero()))),
      Vec.MkDPair{e0, e0}, q, 0n, q, 0n),
    B.Q.add_congr(affine_T_sq_total(E, f), affine_I_total(E, f), sumS2,
      Vec.qsum_ij(~PESE, ~(+e => +a => +b => B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(e), pese_v(e), a)), B.Q.zero())), e0, q, 0n, q, 0n),
      affine_T_sq_sum_eq_I_sum(E, f),
      B.Q.eq_sym(Vec.qsum_ij(~PESE, ~(+e => +a => +b => B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(e), pese_v(e), a)), B.Q.zero())), e0, q, 0n, q, 0n), sumS2,
        qsum_ij_kron_diag(~PESE, ~(+e => +y1 => B.Q.sq(affine_slice_sum(pese_pe(e), pese_v(e), y1))), e0, q, q, 0n, N.nat_le_refl(q)))),
    B.Q.eq_sym(
      Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
        ~(+p => +a => +b => B.Q.add(affine_I_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a, b),
          B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), a)), B.Q.zero()))),
        Vec.MkDPair{e0, e0}, q, 0n, q, 0n),
      B.Q.add(affine_I_total(E, f), Vec.qsum_ij(~PESE, ~(+e => +a => +b => B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(e), pese_v(e), a)), B.Q.zero())), e0, q, 0n, q, 0n)),
      qsum_ij_add(~PESE, ~PESE,
        ~(+e => +a => +b => affine_I_sum(pese_pe(e), pese_v(e), a, b)),
        ~(+e => +a => +b => B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(e), pese_v(e), a)), B.Q.zero())),
        e0, e0, q, 0n, q, 0n)))
  +hS0 = B.Q.eq_trans(sumS, RM.vec_sum(f), B.Q.zero(), slice_sum_total_eq_vec_sum(E, f, hf), horth)
  +hSS0 = B.Q.eq_t3(
    Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
      ~(+p => +a => +b => B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a),
                                  affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), b))),
      Vec.MkDPair{e0, e0}, q, 0n, q, 0n),
    B.Q.sq(sumS), B.Q.sq(B.Q.zero()), B.Q.zero(),
    B.Q.eq_sym(B.Q.sq(sumS),
      Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
        ~(+p => +a => +b => B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a),
                                    affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), b))),
        Vec.MkDPair{e0, e0}, q, 0n, q, 0n),
      qsum_mul_prod(~PESE, ~PESE,
        ~(+e => +y1 => affine_slice_sum(pese_pe(e), pese_v(e), y1)),
        ~(+e => +z1 => affine_slice_sum(pese_pe(e), pese_v(e), z1)), e0, e0, q, 0n, q, 0n)),
    B.Q.mul_congr(sumS, B.Q.zero(), sumS, B.Q.zero(), hS0, hS0), B.Q.mul_zero_l(B.Q.zero()))
  +hQnorm = B.Q.eq_trans(
    Vec.qsum_ij(~PESE, ~(+e => +a => +b => B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(e))), affine_slice_norm_sq(pese_pe(e), pese_v(e), a)), B.Q.zero())), e0, q, 0n, q, 0n),
    B.Q.mul(N.q_of_nat(q), Vec.qsum(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), e0, q)),
    B.Q.mul(N.q_of_nat(q), RM.norm_sq(f)),
    B.Q.eq_t3(
      Vec.qsum_ij(~PESE, ~(+e => +a => +b => B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(e))), affine_slice_norm_sq(pese_pe(e), pese_v(e), a)), B.Q.zero())), e0, q, 0n, q, 0n),
      Vec.qsum(~PESE, ~(+e => +y1 => B.Q.mul(N.q_of_nat(pe_q(pese_pe(e))), affine_slice_norm_sq(pese_pe(e), pese_v(e), y1))), e0, q),
      Vec.qsum(~Vec.DPair<B.Q, PESE>, ~(+p => +y1 => B.Q.mul(Vec.DPair.fst(B.Q, PESE, p), affine_slice_norm_sq(pese_pe(Vec.DPair.snd(B.Q, PESE, p)), pese_v(Vec.DPair.snd(B.Q, PESE, p)), y1))), Vec.MkDPair{N.q_of_nat(q), e0}, q),
      B.Q.mul(N.q_of_nat(q), Vec.qsum(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), e0, q)),
      qsum_ij_kron_diag(~PESE, ~(+e => +y1 => B.Q.mul(N.q_of_nat(pe_q(pese_pe(e))), affine_slice_norm_sq(pese_pe(e), pese_v(e), y1))), e0, q, q, 0n, N.nat_le_refl(q)),
      q_eq_of_eq(
        Vec.qsum(~PESE, ~(+e => +y1 => B.Q.mul(N.q_of_nat(pe_q(pese_pe(e))), affine_slice_norm_sq(pese_pe(e), pese_v(e), y1))), e0, q),
        Vec.qsum(~Vec.DPair<B.Q, PESE>, ~(+p => +y1 => B.Q.mul(Vec.DPair.fst(B.Q, PESE, p), affine_slice_norm_sq(pese_pe(Vec.DPair.snd(B.Q, PESE, p)), pese_v(Vec.DPair.snd(B.Q, PESE, p)), y1))), Vec.MkDPair{N.q_of_nat(q), e0}, q),
        affine_q_mul_slice_norm_eq(E, f, q, 0n)),
      Vec.qsum_from_mul_l(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), N.q_of_nat(q), e0, q, 0n)),
    B.Q.mul_congr_r(N.q_of_nat(q), Vec.qsum(~PESE, ~(+e => +y1 => affine_slice_norm_sq(pese_pe(e), pese_v(e), y1)), e0, q), RM.norm_sq(f), slice_norm_sq_total_eq_norm_sq(E, f, hf)))
  +hR = B.Q.eq_t3(
    Vec.qsum_ij(~Vec.DPair<Vec.DPair<PESE, PESE>, PESE>,
      ~(+p => +a => +b => B.Q.add(
        B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), a),
                affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), b)),
        B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)))), affine_slice_norm_sq(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), pese_v(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), a)), B.Q.zero()))),
      Vec.MkDPair{Vec.MkDPair{e0, e0}, e0}, q, 0n, q, 0n),
    B.Q.add(
      Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
        ~(+p => +a => +b => B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a),
                                    affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), b))),
        Vec.MkDPair{e0, e0}, q, 0n, q, 0n),
      Vec.qsum_ij(~PESE, ~(+e => +a => +b => B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(e))), affine_slice_norm_sq(pese_pe(e), pese_v(e), a)), B.Q.zero())), e0, q, 0n, q, 0n)),
    B.Q.add(B.Q.zero(), B.Q.mul(N.q_of_nat(q), RM.norm_sq(f))),
    B.Q.mul(N.q_of_nat(q), RM.norm_sq(f)),
    qsum_ij_add(~Vec.DPair<PESE, PESE>, ~PESE,
      ~(+p => +a => +b => B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a),
                                  affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), b))),
      ~(+e => +a => +b => B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(e))), affine_slice_norm_sq(pese_pe(e), pese_v(e), a)), B.Q.zero())),
      Vec.MkDPair{e0, e0}, e0, q, 0n, q, 0n),
    B.Q.add_congr(
      Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
        ~(+p => +a => +b => B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a),
                                    affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), b))),
        Vec.MkDPair{e0, e0}, q, 0n, q, 0n), B.Q.zero(),
      Vec.qsum_ij(~PESE, ~(+e => +a => +b => B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(e))), affine_slice_norm_sq(pese_pe(e), pese_v(e), a)), B.Q.zero())), e0, q, 0n, q, 0n),
      B.Q.mul(N.q_of_nat(q), RM.norm_sq(f)), hSS0, hQnorm),
    B.Q.add_zero_l(B.Q.mul(N.q_of_nat(q), RM.norm_sq(f))))
  B.Q.eq_t3(B.Q.add(affine_T_sq_total(E, f), sumS2),
    Vec.qsum_ij(~Vec.DPair<PESE, PESE>,
      ~(+p => +a => +b => B.Q.add(affine_I_sum(pese_pe(Vec.DPair.fst(PESE, PESE, p)), pese_v(Vec.DPair.fst(PESE, PESE, p)), a, b),
        B.Q.if(N.nat_eq_bool(a, b), B.Q.sq(affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, p)), pese_v(Vec.DPair.snd(PESE, PESE, p)), a)), B.Q.zero()))),
      Vec.MkDPair{e0, e0}, q, 0n, q, 0n),
    Vec.qsum_ij(~Vec.DPair<Vec.DPair<PESE, PESE>, PESE>,
      ~(+p => +a => +b => B.Q.add(
        B.Q.mul(affine_slice_sum(pese_pe(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.fst(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), a),
                affine_slice_sum(pese_pe(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), pese_v(Vec.DPair.snd(PESE, PESE, Vec.DPair.fst(Vec.DPair<PESE, PESE>, PESE, p))), b)),
        B.Q.if(N.nat_eq_bool(a, b), B.Q.mul(N.q_of_nat(pe_q(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)))), affine_slice_norm_sq(pese_pe(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), pese_v(Vec.DPair.snd(Vec.DPair<PESE, PESE>, PESE, p)), a)), B.Q.zero()))),
      Vec.MkDPair{Vec.MkDPair{e0, e0}, e0}, q, 0n, q, 0n),
    B.Q.mul(N.q_of_nat(q), RM.norm_sq(f)), hL, affine_pair_sum_eq(E, f, q, 0n, N.nat_le_refl(q)), hR)

# Lemma 4.6: `||W f||^2 == (1/q)^2 * sum_{x1, x2} T(x1, x2)^2`
def affine_W_norm_sq.in(+E: PrimeEnv, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(pe_q(E), pe_q(E)) : Nat},
  +x1: Nat, +hx1: N.NatLt(x1, pe_q(E)), +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), pe_q(E))) ->
  B.Q.eq(
    Vec.qsum_i(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
      ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
      Vec.MkDPair{Vec.MkDPair{RM.mat_vec(affine_W(E), f), RM.mat_vec(affine_W(E), f)}, pe_q(E)}, x1, len, start),
    Vec.qsum_i(~Vec.DPair<B.Q, PESE>,
      ~(+p => +a => +b => B.Q.mul(Vec.DPair.fst(B.Q, PESE, p), B.Q.sq(affine_T_sum(pese_pe(Vec.DPair.snd(B.Q, PESE, p)), pese_v(Vec.DPair.snd(B.Q, PESE, p)), a, b, pe_q(pese_pe(Vec.DPair.snd(B.Q, PESE, p))), 0n)))),
      Vec.MkDPair{B.Q.sq(N.q_inv_nat(pe_q(E))), MkPESE{E, f, 0n, 0n, 0n}}, x1, len, start)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +q = pe_q(E); +Wf = RM.mat_vec(affine_W(E), f); +qi = N.q_inv_nat(q); +e0 = {MkPESE{E, f, 0n, 0n, 0n} : PESE}
      +hx2 = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), q,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, q)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), q,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), q)}
      +hat = qvec_at_mat_vec_W(E, f, hf, x1, start, hx1, hx2)
      +hhead = B.Q.eq_trans(B.Q.sq(Vec.qvec_at(Wf, idx2(q, x1, start))),
        B.Q.sq(B.Q.mul(qi, affine_T_sum(E, f, x1, start, q, 0n))),
        B.Q.mul(B.Q.sq(qi), B.Q.sq(affine_T_sum(E, f, x1, start, q, 0n))),
        B.Q.mul_congr(Vec.qvec_at(Wf, idx2(q, x1, start)), B.Q.mul(qi, affine_T_sum(E, f, x1, start, q, 0n)),
          Vec.qvec_at(Wf, idx2(q, x1, start)), B.Q.mul(qi, affine_T_sum(E, f, x1, start, q, 0n)), hat, hat),
        q_sq_mul(qi, affine_T_sum(E, f, x1, start, q, 0n)))
      B.Q.add_congr(B.Q.sq(Vec.qvec_at(Wf, idx2(q, x1, start))), B.Q.mul(B.Q.sq(qi), B.Q.sq(affine_T_sum(E, f, x1, start, q, 0n))),
        Vec.qsum_i(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
          ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
          Vec.MkDPair{Vec.MkDPair{Wf, Wf}, q}, x1, m, 1n+start),
        Vec.qsum_i(~Vec.DPair<B.Q, PESE>,
          ~(+p => +a => +b => B.Q.mul(Vec.DPair.fst(B.Q, PESE, p), B.Q.sq(affine_T_sum(pese_pe(Vec.DPair.snd(B.Q, PESE, p)), pese_v(Vec.DPair.snd(B.Q, PESE, p)), a, b, pe_q(pese_pe(Vec.DPair.snd(B.Q, PESE, p))), 0n)))),
          Vec.MkDPair{B.Q.sq(qi), e0}, x1, m, 1n+start),
        hhead, affine_W_norm_sq.in(E, f, hf, x1, hx1, m, 1n+start, hle1))

def affine_W_norm_sq.out(+E: PrimeEnv, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(pe_q(E), pe_q(E)) : Nat},
  +len: Nat, +start: Nat, hle: N.NatLe(Nat.add(start, len), pe_q(E))) ->
  B.Q.eq(
    Vec.qsum_ij(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
      ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
      Vec.MkDPair{Vec.MkDPair{RM.mat_vec(affine_W(E), f), RM.mat_vec(affine_W(E), f)}, pe_q(E)}, len, start, pe_q(E), 0n),
    Vec.qsum_ij(~Vec.DPair<B.Q, PESE>,
      ~(+p => +a => +b => B.Q.mul(Vec.DPair.fst(B.Q, PESE, p), B.Q.sq(affine_T_sum(pese_pe(Vec.DPair.snd(B.Q, PESE, p)), pese_v(Vec.DPair.snd(B.Q, PESE, p)), a, b, pe_q(pese_pe(Vec.DPair.snd(B.Q, PESE, p))), 0n)))),
      Vec.MkDPair{B.Q.sq(N.q_inv_nat(pe_q(E))), MkPESE{E, f, 0n, 0n, 0n}}, len, start, pe_q(E), 0n)):
  match len hle:
    case 0n _: B.Q.eq_refl(B.Q.zero())
    case 1n+m B.ExIntro{+d, +hd}:
      +q = pe_q(E); +Wf = RM.mat_vec(affine_W(E), f); +qi = N.q_inv_nat(q); +e0 = {MkPESE{E, f, 0n, 0n, 0n} : PESE}
      +hx1 = {B.ExIntro{Nat.add(m, d),
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, 1n+m), d), q,
          Equal.trans(Nat, 1n+Nat.add(start, Nat.add(m, d)), 1n+Nat.add(Nat.add(start, m), d), Nat.add(Nat.add(start, 1n+m), d),
            Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, Nat.add(m, d)), Nat.add(Nat.add(start, m), d),
              Equal.sym(Nat, Nat.add(Nat.add(start, m), d), Nat.add(start, Nat.add(m, d)), N.nat_add_assoc(start, m, d))),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
              Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m)))), hd)} : N.NatLt(start, q)}
      +hle1 = {B.ExIntro{d, Equal.trans(Nat, Nat.add(Nat.add(1n+start, m), d), Nat.add(Nat.add(start, 1n+m), d), q,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), 1n+Nat.add(start, m), Nat.add(start, 1n+m),
          Equal.sym(Nat, Nat.add(start, 1n+m), 1n+Nat.add(start, m), N.nat_add_succ_r(start, m))), hd)} : N.NatLe(Nat.add(1n+start, m), q)}
      B.Q.add_congr(
        Vec.qsum_i(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
          ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
          Vec.MkDPair{Vec.MkDPair{Wf, Wf}, q}, start, q, 0n),
        Vec.qsum_i(~Vec.DPair<B.Q, PESE>,
          ~(+p => +a => +b => B.Q.mul(Vec.DPair.fst(B.Q, PESE, p), B.Q.sq(affine_T_sum(pese_pe(Vec.DPair.snd(B.Q, PESE, p)), pese_v(Vec.DPair.snd(B.Q, PESE, p)), a, b, pe_q(pese_pe(Vec.DPair.snd(B.Q, PESE, p))), 0n)))),
          Vec.MkDPair{B.Q.sq(qi), e0}, start, q, 0n),
        Vec.qsum_ij(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
          ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
          Vec.MkDPair{Vec.MkDPair{Wf, Wf}, q}, m, 1n+start, q, 0n),
        Vec.qsum_ij(~Vec.DPair<B.Q, PESE>,
          ~(+p => +a => +b => B.Q.mul(Vec.DPair.fst(B.Q, PESE, p), B.Q.sq(affine_T_sum(pese_pe(Vec.DPair.snd(B.Q, PESE, p)), pese_v(Vec.DPair.snd(B.Q, PESE, p)), a, b, pe_q(pese_pe(Vec.DPair.snd(B.Q, PESE, p))), 0n)))),
          Vec.MkDPair{B.Q.sq(qi), e0}, m, 1n+start, q, 0n),
        affine_W_norm_sq.in(E, f, hf, start, hx1, q, 0n, N.nat_le_refl(q)),
        affine_W_norm_sq.out(E, f, hf, m, 1n+start, hle1))

def affine_W_norm_sq_eq(+E: PrimeEnv, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(pe_q(E), pe_q(E)) : Nat}) ->
  B.Q.eq(RM.norm_sq(RM.mat_vec(affine_W(E), f)), B.Q.mul(B.Q.sq(N.q_inv_nat(pe_q(E))), affine_T_sq_total(E, f))):
  +q = pe_q(E); +nn = N.nat_mul(q, q); +Wf = RM.mat_vec(affine_W(E), f); +hWf = RM.mat_vec_len(nn, nn, affine_W(E), f, affine_W_shape(E))
  +qi = N.q_inv_nat(q); +e0 = {MkPESE{E, f, 0n, 0n, 0n} : PESE}
  B.Q.eq_trans(RM.norm_sq(Wf),
    Vec.qsum_ij(~Vec.DPair<B.Q, PESE>,
      ~(+p => +a => +b => B.Q.mul(Vec.DPair.fst(B.Q, PESE, p), B.Q.sq(affine_T_sum(pese_pe(Vec.DPair.snd(B.Q, PESE, p)), pese_v(Vec.DPair.snd(B.Q, PESE, p)), a, b, pe_q(pese_pe(Vec.DPair.snd(B.Q, PESE, p))), 0n)))),
      Vec.MkDPair{B.Q.sq(qi), e0}, q, 0n, q, 0n),
    B.Q.mul(B.Q.sq(qi), affine_T_sq_total(E, f)),
    B.Q.eq_t3(RM.norm_sq(Wf),
      Vec.qsum(~Vec.DPair<Vec.QVec(), Vec.QVec()>, ~Vec.qdot_term, Vec.MkDPair{Wf, Wf}, nn),
      Vec.qsum_ij(~Vec.DPair<Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat>,
        ~(+p => +a => +b => Vec.qdot_term(Vec.DPair.fst(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), idx2(Vec.DPair.snd(Vec.DPair<Vec.QVec(), Vec.QVec()>, Nat, p), a, b))),
        Vec.MkDPair{Vec.MkDPair{Wf, Wf}, q}, q, 0n, q, 0n),
      Vec.qsum_ij(~Vec.DPair<B.Q, PESE>,
        ~(+p => +a => +b => B.Q.mul(Vec.DPair.fst(B.Q, PESE, p), B.Q.sq(affine_T_sum(pese_pe(Vec.DPair.snd(B.Q, PESE, p)), pese_v(Vec.DPair.snd(B.Q, PESE, p)), a, b, pe_q(pese_pe(Vec.DPair.snd(B.Q, PESE, p))), 0n)))),
        Vec.MkDPair{B.Q.sq(qi), e0}, q, 0n, q, 0n),
      Vec.qdot_eq_qsum(nn, Wf, Wf, hWf, hWf),
      qsum_split_mul(~Vec.DPair<Vec.QVec(), Vec.QVec()>, ~Vec.qdot_term, Vec.MkDPair{Wf, Wf}, q, q),
      affine_W_norm_sq.out(E, f, hf, q, 0n, N.nat_le_refl(q))),
    qsum_ij_scale_l(~PESE, ~(+e => +a => +b => B.Q.sq(affine_T_sum(pese_pe(e), pese_v(e), a, b, pe_q(pese_pe(e)), 0n))), B.Q.sq(qi), e0, q, 0n, q, 0n))

# Main Theorem: Symbolic Spectral Bound `HasSpectralBound(H_q, 1/q)`
def affine_spectral_bound.apply(+E: PrimeEnv, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(pe_q(E), pe_q(E)) : Nat}, horth: RM.orth_const(f)) ->
  B.Q.le(RM.norm_sq(RM.mat_vec(affine_W(E), f)), B.Q.mul(N.q_inv_nat(pe_q(E)), RM.norm_sq(f))):
  +q = pe_q(E); +qq = N.q_of_nat(q); +qi = N.q_inv_nat(q); +e0 = {MkPESE{E, f, 0n, 0n, 0n} : PESE}
  +T2 = affine_T_sq_total(E, f)
  +S2 = Vec.qsum(~PESE, ~(+e => +y1 => B.Q.sq(affine_slice_sum(pese_pe(e), pese_v(e), y1))), e0, q)
  +nf = RM.norm_sq(f); +Wf = RM.mat_vec(affine_W(E), f)
  +hS2_nn = qsum_from_nonneg(~PESE, ~(+e => +y1 => B.Q.sq(affine_slice_sum(pese_pe(e), pese_v(e), y1))),
    ~(+e => +y1 => B.Q.sq_nonneg(affine_slice_sum(pese_pe(e), pese_v(e), y1))), e0, q, 0n)
  +hT2_le = B.Q.le_rw(B.Q.add(T2, B.Q.zero()), T2, B.Q.add(T2, S2), B.Q.mul(qq, nf),
    B.Q.add_zero_r(T2), affine_energy_identity(E, f, hf, horth),
    B.Q.le_add_le(T2, T2, B.Q.zero(), S2, B.Q.le_refl(T2), hS2_nn))
  +hmul = B.Q.le_mul_nonneg(T2, B.Q.mul(qq, nf), B.Q.sq(qi), hT2_le, B.Q.sq_nonneg(qi))
  +hL_eq = B.Q.eq_trans(B.Q.mul(T2, B.Q.sq(qi)), B.Q.mul(B.Q.sq(qi), T2), RM.norm_sq(Wf),
    B.Q.mul_comm(T2, B.Q.sq(qi)), B.Q.eq_sym(RM.norm_sq(Wf), B.Q.mul(B.Q.sq(qi), T2), affine_W_norm_sq_eq(E, f, hf)))
  +hR_eq = R.Ring.q_eq_ideal({Con{qq, Con{qi, Con{nf, Nil{}}}} : R.QEnv()},
    R.QMul{R.QMul{R.QV{0}, R.QV{2}}, R.QExpr.sq(R.QV{1})}, R.QMul{R.QV{1}, R.QV{2}},
    Con{R.EqHyp{R.QMul{R.QV{1}, R.QV{2}}, R.QMul{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, N.q_of_nat_mul_inv(q, pe_q_ge1(E))}, Nil{}}, {==})
  B.Q.le_rw(B.Q.mul(T2, B.Q.sq(qi)), RM.norm_sq(Wf), B.Q.mul(B.Q.mul(qq, nf), B.Q.sq(qi)), B.Q.mul(qi, nf), hL_eq, hR_eq, hmul)

def affine_spectral_bound(+E: PrimeEnv) ->
  RM.HasSpectralBound(RM.RotGraph.n(affine_rot_graph(E)), RM.RotGraph.W(affine_rot_graph(E)), N.q_inv_nat(pe_q(E))):
  +f => hf => horth => affine_spectral_bound.apply(E, f, hf, horth)

# ----------------------------------------------------------------------------
# 5. Polymorphic `AffineExpanderCert<q>` & Concrete `q = 163` Expander `H_163`
# ----------------------------------------------------------------------------

type AffineExpanderCert<-q: Nat> is Type:
  MkAffineExpanderCert{
    G: RM.RotGraph,
    hn_eq: {RM.RotGraph.n(G) == N.nat_mul(q, q) : Nat},
    hd_eq: {RM.RotGraph.d(G) == q : Nat},
    hspec: RM.HasSpectralBound(RM.RotGraph.n(G), RM.RotGraph.W(G), N.q_inv_nat(q))
  }

def AffineExpanderCert.G(-q: Nat, c: AffineExpanderCert<q>) -> RM.RotGraph:
  MkAffineExpanderCert{G, _, _, _} = c; G

def AffineExpanderCert.hn_eq(-q: Nat, c: AffineExpanderCert<q>) -> {RM.RotGraph.n(AffineExpanderCert.G(q, c)) == N.nat_mul(q, q) : Nat}:
  MkAffineExpanderCert{_, h, _, _} = c; h

def AffineExpanderCert.hd_eq(-q: Nat, c: AffineExpanderCert<q>) -> {RM.RotGraph.d(AffineExpanderCert.G(q, c)) == q : Nat}:
  MkAffineExpanderCert{_, _, h, _} = c; h

def AffineExpanderCert.hspec(-q: Nat, c: AffineExpanderCert<q>) ->
  RM.HasSpectralBound(RM.RotGraph.n(AffineExpanderCert.G(q, c)), RM.RotGraph.W(AffineExpanderCert.G(q, c)), N.q_inv_nat(q)):
  MkAffineExpanderCert{_, _, _, h} = c; h

def affine_expander_of_prime(+p: Nat, +hp: N.IsPrime(p)) -> AffineExpanderCert<p>:
  match p hp:
    case 0n hf: B.Empty.elim(AffineExpanderCert<0n>, N.bool_false_ne_true(hf))
    case 1n hf: B.Empty.elim(AffineExpanderCert<1n>, N.bool_false_ne_true(hf))
    case 2n+q2 hp2:
      +E = {MkPE{q2, hp2} : PrimeEnv}
      MkAffineExpanderCert{
        affine_rot_graph(E),
        affine_rot_graph_n(E),
        affine_rot_graph_d(E),
        affine_spectral_bound(E)
      }

def pe_163() -> PrimeEnv:
  MkPE{161n, FF.prime_163()}

def H_163_cert() -> AffineExpanderCert<163n>:
  affine_expander_of_prime(163n, FF.prime_163())

def H_163() -> RM.RotGraph:
  affine_rot_graph(pe_163())

def H_163_d_eq() -> {RM.RotGraph.d(H_163()) == 163n : Nat}:
  affine_rot_graph_d(pe_163())

def q_inv_163() -> B.Q:
  N.q_inv_nat(163n)
