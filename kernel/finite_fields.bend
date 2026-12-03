import Base
import ./rationals.bend as B
import ./naturals.bend as N

# ============================================================================
# Theory of N (`ToN`) — Category Island: Finite Prime Fields (`F_p`)
# (`categories/finite_fields.bend`)
#
# Built directly on `categories/rationals.bend` and `categories/naturals.bend`
# in 100% pure, zero-axiom Bend 2:
# ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory
# termination.
#   1. Natural subtraction, order helpers & Euclidean modular arithmetic
#      (`nat_div_q`, `nat_rem`, uniqueness & congruence laws `rem_*`).
#   2. General `PrimeField` record (`is Type`) with closure bounds and full
#      field laws on `{0 .. q-1}`, plus projections `PrimeField.*`.
#   3. Generic constructive `mk_prime_field(+p: Nat, hp: N.IsPrime(p))`
#      computing multiplicative inverses symbolically via `N.gcd_bezout`.
#   4. Fast concrete primality certificate `prime_163()` (11 trial checks
#      d = 2..12 since 13*13 = 169 > 163), `field_163()`, `field_163_q_eq()`,
#      and `q_163_ge_160()`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Order Helpers & Euclidean Modular Arithmetic
# ----------------------------------------------------------------------------

def nat_lt_or_le.go(+a: Nat, +b: Nat,
  cmp: B.POr<&2, &2, {a == b : Nat}, B.POr<&2, &2, N.NatLt(a, b), N.NatLt(b, a)>>) ->
  B.POr<&2, &2, N.NatLt(a, b), N.NatLe(b, a)>:
  match cmp:
    case B.OrL{heq}: B.OrR{B.ExIntro{0n, Equal.trans(Nat, Nat.add(b, 0n), b, a, N.nat_add_zero_r(b), Equal.sym(Nat, a, b, heq))}}
    case B.OrR{B.OrL{hlt}}: B.OrL{hlt}
    case B.OrR{B.OrR{hgt}}: B.OrR{N.nat_le_of_lt(b, a, hgt)}

def nat_lt_or_le(+a: Nat, +b: Nat) -> B.POr<&2, &2, N.NatLt(a, b), N.NatLe(b, a)>:
  nat_lt_or_le.go(a, b, N.nat_trichotomy(a, b))

def dr_q(+q0: Nat, +n: Nat, dr: N.DivRem<1n+q0, n>) -> Nat: N.DR{k, _, _, _} = dr; k
def dr_r(+q0: Nat, +n: Nat, dr: N.DivRem<1n+q0, n>) -> Nat: N.DR{_, r, _, _} = dr; r
def dr_r_lt(+q0: Nat, +n: Nat, dr: N.DivRem<1n+q0, n>) -> N.NatLt(dr_r(q0, n, dr), 1n+q0): N.DR{_, _, hlt, _} = dr; hlt
def dr_eq(+q0: Nat, +n: Nat, dr: N.DivRem<1n+q0, n>) -> {Nat.add(N.nat_mul(1n+q0, dr_q(q0, n, dr)), dr_r(q0, n, dr)) == n : Nat}: N.DR{_, _, _, heq} = dr; heq

def nat_div_q(+q0: Nat, +n: Nat) -> Nat: dr_q(q0, n, N.nat_div_rem(q0, n))
def nat_rem(+q0: Nat, +n: Nat) -> Nat: dr_r(q0, n, N.nat_div_rem(q0, n))
def nat_rem_lt(+q0: Nat, +n: Nat) -> N.NatLt(nat_rem(q0, n), 1n+q0): dr_r_lt(q0, n, N.nat_div_rem(q0, n))
def nat_div_rem_eq(+q0: Nat, +n: Nat) -> {Nat.add(N.nat_mul(1n+q0, nat_div_q(q0, n)), nat_rem(q0, n)) == n : Nat}: dr_eq(q0, n, N.nat_div_rem(q0, n))

def div_rem_unique.lt(+q0: Nat, +k1: Nat, +r1: Nat, +k2: Nat, +r2: Nat, +d: Nat,
  hr1: N.NatLt(r1, 1n+q0), heq: {Nat.add(N.nat_mul(1n+q0, k1), r1) == Nat.add(N.nat_mul(1n+q0, k2), r2) : Nat},
  hk: {1n+Nat.add(k1, d) == k2 : Nat}) -> Empty:
  +q = {1n+q0 : Nat}
  +hk2 = Equal.trans(Nat, Nat.add(k1, 1n+d), 1n+Nat.add(k1, d), k2, N.nat_add_succ_r(k1, d), hk)
  +hsum = {
    %N.nat_add_assoc(q, N.nat_mul(q, d), r2) : {Nat.add(N.nat_mul(q, k1), r1) == Nat.add(N.nat_mul(q, k1), _) : Nat}
    %N.nat_add_assoc(N.nat_mul(q, k1), Nat.add(q, N.nat_mul(q, d)), r2) : {Nat.add(N.nat_mul(q, k1), r1) == _ : Nat}
    %N.nat_mul_succ_r(q, d) : {Nat.add(N.nat_mul(q, k1), r1) == Nat.add(Nat.add(N.nat_mul(q, k1), _), r2) : Nat}
    %N.nat_mul_add_l(q, k1, 1n+d) : {Nat.add(N.nat_mul(q, k1), r1) == Nat.add(_, r2) : Nat}
    %Equal.sym(Nat, Nat.add(k1, 1n+d), k2, hk2) : {Nat.add(N.nat_mul(q, k1), r1) == Nat.add(N.nat_mul(q, _), r2) : Nat}
    heq
  : {Nat.add(N.nat_mul(q, k1), r1) == Nat.add(N.nat_mul(q, k1), Nat.add(q, Nat.add(N.nat_mul(q, d), r2))) : Nat}}
  +hr1_ge = {B.ExIntro{Nat.add(N.nat_mul(q, d), r2),
    Equal.sym(Nat, r1, Nat.add(q, Nat.add(N.nat_mul(q, d), r2)), N.nat_add_cancel_l(N.nat_mul(q, k1), r1, Nat.add(q, Nat.add(N.nat_mul(q, d), r2)), hsum))} : N.NatLe(q, r1)}
  N.nat_lt_not_le(r1, q, hr1, hr1_ge)

def div_rem_unique.cmp(+q0: Nat, +k1: Nat, +r1: Nat, +k2: Nat, +r2: Nat,
  hr1: N.NatLt(r1, 1n+q0), hr2: N.NatLt(r2, 1n+q0),
  heq: {Nat.add(N.nat_mul(1n+q0, k1), r1) == Nat.add(N.nat_mul(1n+q0, k2), r2) : Nat},
  cmp: B.POr<&2, &2, {k1 == k2 : Nat}, B.POr<&2, &2, N.NatLt(k1, k2), N.NatLt(k2, k1)>>) ->
  B.PAnd<&2, &2, {k1 == k2 : Nat}, {r1 == r2 : Nat}>:
  match cmp:
    case B.OrL{+hk}:
      +hr = N.nat_add_cancel_l(N.nat_mul(1n+q0, k1), r1, r2,
        Equal.trans(Nat, Nat.add(N.nat_mul(1n+q0, k1), r1), Nat.add(N.nat_mul(1n+q0, k2), r2), Nat.add(N.nat_mul(1n+q0, k1), r2),
          heq, Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(1n+q0, t), r2), k2, k1, Equal.sym(Nat, k1, k2, hk))))
      B.AndIntro{hk, hr}
    case B.OrR{B.OrL{B.ExIntro{+d, hd}}}:
      B.Empty.elim(B.PAnd<&2, &2, {k1 == k2 : Nat}, {r1 == r2 : Nat}>, div_rem_unique.lt(q0, k1, r1, k2, r2, d, hr1, heq, hd))
    case B.OrR{B.OrR{B.ExIntro{+d, hd}}}:
      B.Empty.elim(B.PAnd<&2, &2, {k1 == k2 : Nat}, {r1 == r2 : Nat}>,
        div_rem_unique.lt(q0, k2, r2, k1, r1, d, hr2, Equal.sym(Nat, Nat.add(N.nat_mul(1n+q0, k1), r1), Nat.add(N.nat_mul(1n+q0, k2), r2), heq), hd))

def div_rem_unique(+q0: Nat, +k1: Nat, +r1: Nat, +k2: Nat, +r2: Nat,
  hr1: N.NatLt(r1, 1n+q0), hr2: N.NatLt(r2, 1n+q0),
  heq: {Nat.add(N.nat_mul(1n+q0, k1), r1) == Nat.add(N.nat_mul(1n+q0, k2), r2) : Nat}) ->
  B.PAnd<&2, &2, {k1 == k2 : Nat}, {r1 == r2 : Nat}>:
  div_rem_unique.cmp(q0, k1, r1, k2, r2, hr1, hr2, heq, N.nat_trichotomy(k1, k2))

def rem_of_decomp(+q0: Nat, +n: Nat, +k: Nat, +r: Nat, hr: N.NatLt(r, 1n+q0),
  heq: {Nat.add(N.nat_mul(1n+q0, k), r) == n : Nat}) -> {nat_rem(q0, n) == r : Nat}:
  B.PAnd.snd(&2, &2, {nat_div_q(q0, n) == k : Nat}, {nat_rem(q0, n) == r : Nat},
    div_rem_unique(q0, nat_div_q(q0, n), nat_rem(q0, n), k, r, nat_rem_lt(q0, n), hr,
      Equal.trans(Nat, Nat.add(N.nat_mul(1n+q0, nat_div_q(q0, n)), nat_rem(q0, n)), n, Nat.add(N.nat_mul(1n+q0, k), r),
        nat_div_rem_eq(q0, n), Equal.sym(Nat, Nat.add(N.nat_mul(1n+q0, k), r), n, heq))))

def rem_small(+q0: Nat, +a: Nat, ha: N.NatLt(a, 1n+q0)) -> {nat_rem(q0, a) == a : Nat}:
  rem_of_decomp(q0, a, 0n, a, ha,
    Equal.cong(Nat, Nat, t => Nat.add(t, a), N.nat_mul(1n+q0, 0n), 0n, N.nat_mul_zero_r(1n+q0)))

def rem_add_mul(+q0: Nat, +k: Nat, +a: Nat) -> {nat_rem(q0, Nat.add(N.nat_mul(1n+q0, k), a)) == nat_rem(q0, a) : Nat}:
  +q = {1n+q0 : Nat}; +ka = nat_div_q(q0, a); +ra = nat_rem(q0, a)
  +heq = {
    %nat_div_rem_eq(q0, a) : {Nat.add(N.nat_mul(q, Nat.add(k, ka)), ra) == Nat.add(N.nat_mul(q, k), _) : Nat}
    %N.nat_add_assoc(N.nat_mul(q, k), N.nat_mul(q, ka), ra) : {Nat.add(N.nat_mul(q, Nat.add(k, ka)), ra) == _ : Nat}
    %N.nat_mul_add_l(q, k, ka) : {Nat.add(N.nat_mul(q, Nat.add(k, ka)), ra) == Nat.add(_, ra) : Nat}
    {==}
  : {Nat.add(N.nat_mul(q, Nat.add(k, ka)), ra) == Nat.add(N.nat_mul(q, k), a) : Nat}}
  rem_of_decomp(q0, Nat.add(N.nat_mul(q, k), a), Nat.add(k, ka), ra, nat_rem_lt(q0, a), heq)

def rem_zero_mul(+q0: Nat, +k: Nat) -> {nat_rem(q0, N.nat_mul(1n+q0, k)) == 0n : Nat}:
  %N.nat_add_zero_r(N.nat_mul(1n+q0, k)) : {nat_rem(q0, _) == 0n : Nat}
  rem_add_mul(q0, k, 0n)

def rem_add_l(+q0: Nat, +a: Nat, +b: Nat) -> {nat_rem(q0, Nat.add(nat_rem(q0, a), b)) == nat_rem(q0, Nat.add(a, b)) : Nat}:
  +q = {1n+q0 : Nat}; +ka = nat_div_q(q0, a); +ra = nat_rem(q0, a)
  %nat_div_rem_eq(q0, a) : {nat_rem(q0, Nat.add(ra, b)) == nat_rem(q0, Nat.add(_, b)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(N.nat_mul(q, ka), ra), b), Nat.add(N.nat_mul(q, ka), Nat.add(ra, b)), N.nat_add_assoc(N.nat_mul(q, ka), ra, b)) : {nat_rem(q0, Nat.add(ra, b)) == nat_rem(q0, _) : Nat}
  Equal.sym(Nat, nat_rem(q0, Nat.add(N.nat_mul(q, ka), Nat.add(ra, b))), nat_rem(q0, Nat.add(ra, b)), rem_add_mul(q0, ka, Nat.add(ra, b)))

def rem_add_r(+q0: Nat, +a: Nat, +b: Nat) -> {nat_rem(q0, Nat.add(a, nat_rem(q0, b))) == nat_rem(q0, Nat.add(a, b)) : Nat}:
  %N.nat_add_comm(nat_rem(q0, b), a) : {nat_rem(q0, _) == nat_rem(q0, Nat.add(a, b)) : Nat}
  %N.nat_add_comm(b, a) : {nat_rem(q0, Nat.add(nat_rem(q0, b), a)) == nat_rem(q0, _) : Nat}
  rem_add_l(q0, b, a)

def rem_mul_l(+q0: Nat, +a: Nat, +b: Nat) -> {nat_rem(q0, N.nat_mul(nat_rem(q0, a), b)) == nat_rem(q0, N.nat_mul(a, b)) : Nat}:
  +q = {1n+q0 : Nat}; +ka = nat_div_q(q0, a); +ra = nat_rem(q0, a)
  %nat_div_rem_eq(q0, a) : {nat_rem(q0, N.nat_mul(ra, b)) == nat_rem(q0, N.nat_mul(_, b)) : Nat}
  %Equal.sym(Nat, N.nat_mul(Nat.add(N.nat_mul(q, ka), ra), b), Nat.add(N.nat_mul(N.nat_mul(q, ka), b), N.nat_mul(ra, b)), N.nat_mul_add_r(N.nat_mul(q, ka), ra, b)) : {nat_rem(q0, N.nat_mul(ra, b)) == nat_rem(q0, _) : Nat}
  %Equal.sym(Nat, N.nat_mul(N.nat_mul(q, ka), b), N.nat_mul(q, N.nat_mul(ka, b)), N.nat_mul_assoc(q, ka, b)) : {nat_rem(q0, N.nat_mul(ra, b)) == nat_rem(q0, Nat.add(_, N.nat_mul(ra, b))) : Nat}
  Equal.sym(Nat, nat_rem(q0, Nat.add(N.nat_mul(q, N.nat_mul(ka, b)), N.nat_mul(ra, b))), nat_rem(q0, N.nat_mul(ra, b)), rem_add_mul(q0, N.nat_mul(ka, b), N.nat_mul(ra, b)))

def rem_mul_r(+q0: Nat, +a: Nat, +b: Nat) -> {nat_rem(q0, N.nat_mul(a, nat_rem(q0, b))) == nat_rem(q0, N.nat_mul(a, b)) : Nat}:
  %N.nat_mul_comm(nat_rem(q0, b), a) : {nat_rem(q0, _) == nat_rem(q0, N.nat_mul(a, b)) : Nat}
  %N.nat_mul_comm(b, a) : {nat_rem(q0, N.nat_mul(nat_rem(q0, b), a)) == nat_rem(q0, _) : Nat}
  rem_mul_l(q0, b, a)

# ----------------------------------------------------------------------------
# 2. `PrimeField` Record, Projections & Convenience Bounds
# ----------------------------------------------------------------------------

type PrimeField is Type:
  MkPrimeField{
    q: Nat,
    hq_ge2: N.NatLe(2n, q),
    fadd: @+a: Nat -> @+b: Nat -> Nat,
    fneg: @+a: Nat -> Nat,
    fmul: @+a: Nat -> @+b: Nat -> Nat,
    finv: @+a: Nat -> Nat,
    fadd_lt: @+a: Nat -> @+b: Nat -> N.NatLt(a, q) -> N.NatLt(b, q) -> N.NatLt(fadd(a, b), q),
    fneg_lt: @+a: Nat -> N.NatLt(a, q) -> N.NatLt(fneg(a), q),
    fmul_lt: @+a: Nat -> @+b: Nat -> N.NatLt(a, q) -> N.NatLt(b, q) -> N.NatLt(fmul(a, b), q),
    finv_lt: @+a: Nat -> N.NatLt(a, q) -> N.NatLt(finv(a), q),
    fadd_comm: @+a: Nat -> @+b: Nat -> N.NatLt(a, q) -> N.NatLt(b, q) -> {fadd(a, b) == fadd(b, a) : Nat},
    fadd_assoc: @+a: Nat -> @+b: Nat -> @+c: Nat -> N.NatLt(a, q) -> N.NatLt(b, q) -> N.NatLt(c, q) ->
      {fadd(fadd(a, b), c) == fadd(a, fadd(b, c)) : Nat},
    fadd_zero_l: @+a: Nat -> N.NatLt(a, q) -> {fadd(0n, a) == a : Nat},
    fadd_neg_r: @+a: Nat -> N.NatLt(a, q) -> {fadd(a, fneg(a)) == 0n : Nat},
    fmul_comm: @+a: Nat -> @+b: Nat -> N.NatLt(a, q) -> N.NatLt(b, q) -> {fmul(a, b) == fmul(b, a) : Nat},
    fmul_assoc: @+a: Nat -> @+b: Nat -> @+c: Nat -> N.NatLt(a, q) -> N.NatLt(b, q) -> N.NatLt(c, q) ->
      {fmul(fmul(a, b), c) == fmul(a, fmul(b, c)) : Nat},
    fmul_one_l: @+a: Nat -> N.NatLt(a, q) -> {fmul(1n, a) == a : Nat},
    fmul_distrib_l: @+a: Nat -> @+b: Nat -> @+c: Nat -> N.NatLt(a, q) -> N.NatLt(b, q) -> N.NatLt(c, q) ->
      {fmul(a, fadd(b, c)) == fadd(fmul(a, b), fmul(a, c)) : Nat},
    fmul_inv_r: @+a: Nat -> N.NatLe(1n, a) -> N.NatLt(a, q) -> {fmul(a, finv(a)) == 1n : Nat}
  }

def PrimeField.q(F: PrimeField) -> Nat: MkPrimeField{q, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = F; q
def PrimeField.hq_ge2(F: PrimeField) -> N.NatLe(2n, PrimeField.q(F)): MkPrimeField{_, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = F; h
def PrimeField.fadd(F: PrimeField, +a: Nat, +b: Nat) -> Nat: MkPrimeField{_, _, f, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = F; f(a, b)
def PrimeField.fneg(F: PrimeField, +a: Nat) -> Nat: MkPrimeField{_, _, _, f, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = F; f(a)
def PrimeField.fmul(F: PrimeField, +a: Nat, +b: Nat) -> Nat: MkPrimeField{_, _, _, _, f, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = F; f(a, b)
def PrimeField.finv(F: PrimeField, +a: Nat) -> Nat: MkPrimeField{_, _, _, _, _, f, _, _, _, _, _, _, _, _, _, _, _, _, _} = F; f(a)
def PrimeField.fadd_lt(F: PrimeField, +a: Nat, +b: Nat, ha: N.NatLt(a, PrimeField.q(F)), hb: N.NatLt(b, PrimeField.q(F))) ->
  N.NatLt(PrimeField.fadd(F, a, b), PrimeField.q(F)): MkPrimeField{_, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _} = F; h(a, b, ha, hb)
def PrimeField.fneg_lt(F: PrimeField, +a: Nat, ha: N.NatLt(a, PrimeField.q(F))) ->
  N.NatLt(PrimeField.fneg(F, a), PrimeField.q(F)): MkPrimeField{_, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _} = F; h(a, ha)
def PrimeField.fmul_lt(F: PrimeField, +a: Nat, +b: Nat, ha: N.NatLt(a, PrimeField.q(F)), hb: N.NatLt(b, PrimeField.q(F))) ->
  N.NatLt(PrimeField.fmul(F, a, b), PrimeField.q(F)): MkPrimeField{_, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _} = F; h(a, b, ha, hb)
def PrimeField.finv_lt(F: PrimeField, +a: Nat, ha: N.NatLt(a, PrimeField.q(F))) ->
  N.NatLt(PrimeField.finv(F, a), PrimeField.q(F)): MkPrimeField{_, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _} = F; h(a, ha)
def PrimeField.fadd_comm(F: PrimeField, +a: Nat, +b: Nat, ha: N.NatLt(a, PrimeField.q(F)), hb: N.NatLt(b, PrimeField.q(F))) ->
  {PrimeField.fadd(F, a, b) == PrimeField.fadd(F, b, a) : Nat}: MkPrimeField{_, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _} = F; h(a, b, ha, hb)
def PrimeField.fadd_assoc(F: PrimeField, +a: Nat, +b: Nat, +c: Nat, ha: N.NatLt(a, PrimeField.q(F)), hb: N.NatLt(b, PrimeField.q(F)), hc: N.NatLt(c, PrimeField.q(F))) ->
  {PrimeField.fadd(F, PrimeField.fadd(F, a, b), c) == PrimeField.fadd(F, a, PrimeField.fadd(F, b, c)) : Nat}: MkPrimeField{_, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _} = F; h(a, b, c, ha, hb, hc)
def PrimeField.fadd_zero_l(F: PrimeField, +a: Nat, ha: N.NatLt(a, PrimeField.q(F))) ->
  {PrimeField.fadd(F, 0n, a) == a : Nat}: MkPrimeField{_, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _} = F; h(a, ha)
def PrimeField.fadd_neg_r(F: PrimeField, +a: Nat, ha: N.NatLt(a, PrimeField.q(F))) ->
  {PrimeField.fadd(F, a, PrimeField.fneg(F, a)) == 0n : Nat}: MkPrimeField{_, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _} = F; h(a, ha)
def PrimeField.fmul_comm(F: PrimeField, +a: Nat, +b: Nat, ha: N.NatLt(a, PrimeField.q(F)), hb: N.NatLt(b, PrimeField.q(F))) ->
  {PrimeField.fmul(F, a, b) == PrimeField.fmul(F, b, a) : Nat}: MkPrimeField{_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _} = F; h(a, b, ha, hb)
def PrimeField.fmul_assoc(F: PrimeField, +a: Nat, +b: Nat, +c: Nat, ha: N.NatLt(a, PrimeField.q(F)), hb: N.NatLt(b, PrimeField.q(F)), hc: N.NatLt(c, PrimeField.q(F))) ->
  {PrimeField.fmul(F, PrimeField.fmul(F, a, b), c) == PrimeField.fmul(F, a, PrimeField.fmul(F, b, c)) : Nat}: MkPrimeField{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _} = F; h(a, b, c, ha, hb, hc)
def PrimeField.fmul_one_l(F: PrimeField, +a: Nat, ha: N.NatLt(a, PrimeField.q(F))) ->
  {PrimeField.fmul(F, 1n, a) == a : Nat}: MkPrimeField{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _} = F; h(a, ha)
def PrimeField.fmul_distrib_l(F: PrimeField, +a: Nat, +b: Nat, +c: Nat, ha: N.NatLt(a, PrimeField.q(F)), hb: N.NatLt(b, PrimeField.q(F)), hc: N.NatLt(c, PrimeField.q(F))) ->
  {PrimeField.fmul(F, a, PrimeField.fadd(F, b, c)) == PrimeField.fadd(F, PrimeField.fmul(F, a, b), PrimeField.fmul(F, a, c)) : Nat}: MkPrimeField{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _} = F; h(a, b, c, ha, hb, hc)
def PrimeField.fmul_inv_r(F: PrimeField, +a: Nat, ha1: N.NatLe(1n, a), ha: N.NatLt(a, PrimeField.q(F))) ->
  {PrimeField.fmul(F, a, PrimeField.finv(F, a)) == 1n : Nat}: MkPrimeField{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h} = F; h(a, ha1, ha)

def PrimeField.hq_ge1(F: PrimeField) -> N.NatLe(1n, PrimeField.q(F)):
  MkPrimeField{q, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = F
  N.nat_le_trans(1n, 2n, q, B.ExIntro{1n, {==}}, h)

def PrimeField.zero_lt(F: PrimeField) -> N.NatLt(0n, PrimeField.q(F)):
  MkPrimeField{_, B.ExIntro{+d, hd}, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = F
  B.ExIntro{1n+d, hd}

def PrimeField.one_lt(F: PrimeField) -> N.NatLt(1n, PrimeField.q(F)):
  MkPrimeField{_, B.ExIntro{+d, hd}, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = F
  B.ExIntro{d, hd}

# ----------------------------------------------------------------------------
# 3. Generic Constructive `mk_prime_field` via `N.gcd_bezout` & `N.IsPrime`
# ----------------------------------------------------------------------------

def mod_neg(+q2: Nat, +a: Nat) -> Nat:
  nat_rem(1n+q2, N.nat_sub(2n+q2, nat_rem(1n+q2, a)))

def mod_inv.of_bg(+q2: Nat, +a: Nat, bg: N.BezoutGcd<2n+q2, a>) -> Nat:
  match bg:
    case N.BG{_, _, _, _, _, _, v, B.OrL{_}}: mod_neg(q2, nat_rem(1n+q2, v))
    case N.BG{_, _, _, _, _, _, v, B.OrR{_}}: nat_rem(1n+q2, v)

def mod_inv(+q2: Nat, +a: Nat) -> Nat:
  mod_inv.of_bg(q2, a, N.gcd_bezout(2n+q2, a))

def mod_inv_lt.of_bg(+q2: Nat, +a: Nat, bg: N.BezoutGcd<2n+q2, a>) -> N.NatLt(mod_inv.of_bg(q2, a, bg), 2n+q2):
  match bg:
    case N.BG{_, _, _, _, _, _, v, B.OrL{_}}: nat_rem_lt(1n+q2, N.nat_sub(2n+q2, nat_rem(1n+q2, nat_rem(1n+q2, v))))
    case N.BG{_, _, _, _, _, _, v, B.OrR{_}}: nat_rem_lt(1n+q2, v)

def mod_inv_law.go(+q2: Nat, +a: Nat,
  hndiv: @+d: Nat -> N.NatLe(2n, d) -> N.NatLt(d, 2n+q2) -> B.Not(N.Divides(d, 2n+q2)),
  ha1: N.NatLe(1n, a), ha: N.NatLt(a, 2n+q2), bg: N.BezoutGcd<2n+q2, a>) ->
  {nat_rem(1n+q2, N.nat_mul(a, mod_inv.of_bg(q2, a, bg))) == 1n : Nat}:
  match bg:
    case N.BG{+g, +kq, +ka, hkq, hka, +u, +v, hbez}:
      match g hkq hka hbez:
        case 0n hkq0 _ hbz:
          B.Empty.elim({nat_rem(1n+q2, N.nat_mul(a, mod_inv.of_bg(q2, a, N.BG{0n, kq, ka, hkq0, hka, u, v, hbz}))) == 1n : Nat},
            N.nat_zero_ne_succ(1n+q2, hkq0))
        case 2n+g2 hkq2 hka2 hbz:
          +hg_lt_q = N.nat_le_lt_trans(2n+g2, a, 2n+q2, N.div_le(2n+g2, a, ha1, B.ExIntro{ka, hka2}), ha)
          B.Empty.elim({nat_rem(1n+q2, N.nat_mul(a, mod_inv.of_bg(q2, a, N.BG{2n+g2, kq, ka, hkq2, hka2, u, v, hbz}))) == 1n : Nat},
            hndiv(2n+g2, B.ExIntro{g2, {==}}, hg_lt_q, B.ExIntro{kq, hkq2}))
        case 1n _ _ hbez1:
          match hbez1:
            case B.OrR{hr}:
              +q = {2n+q2 : Nat}; +q0 = {1n+q2 : Nat}
              %Equal.sym(Nat, nat_rem(q0, N.nat_mul(a, nat_rem(q0, v))), nat_rem(q0, N.nat_mul(a, v)), rem_mul_r(q0, a, v)) : {_ == 1n : Nat}
              %N.nat_mul_comm(v, a) : {nat_rem(q0, _) == 1n : Nat}
              %Equal.sym(Nat, N.nat_mul(v, a), 1n+N.nat_mul(u, q), hr) : {nat_rem(q0, _) == 1n : Nat}
              %N.nat_add_comm(N.nat_mul(u, q), 1n) : {nat_rem(q0, _) == 1n : Nat}
              %N.nat_mul_comm(q, u) : {nat_rem(q0, Nat.add(_, 1n)) == 1n : Nat}
              %Equal.sym(Nat, nat_rem(q0, Nat.add(N.nat_mul(q, u), 1n)), nat_rem(q0, 1n), rem_add_mul(q0, u, 1n)) : {_ == 1n : Nat}
              rem_small(q0, 1n, B.ExIntro{q2, {==}})
            case B.OrL{hl}:
              +q = {2n+q2 : Nat}; +q0 = {1n+q2 : Nat}
              +rv = nat_rem(q0, v); +s = N.nat_sub(q, rv)
              +hs_eq = N.nat_add_sub_of_le(rv, q, N.nat_le_of_lt(rv, q, nat_rem_lt(q0, v)))
              +hsum0 = {
                %rem_add_l(q0, N.nat_mul(a, v), N.nat_mul(a, s)) : {_ == 0n : Nat}
                %rem_mul_r(q0, a, v) : {nat_rem(q0, Nat.add(_, N.nat_mul(a, s))) == 0n : Nat}
                %Equal.sym(Nat, nat_rem(q0, Nat.add(nat_rem(q0, N.nat_mul(a, rv)), N.nat_mul(a, s))),
                  nat_rem(q0, Nat.add(N.nat_mul(a, rv), N.nat_mul(a, s))), rem_add_l(q0, N.nat_mul(a, rv), N.nat_mul(a, s))) : {_ == 0n : Nat}
                %N.nat_mul_add_l(a, rv, s) : {nat_rem(q0, _) == 0n : Nat}
                %Equal.sym(Nat, Nat.add(rv, s), q, hs_eq) : {nat_rem(q0, N.nat_mul(a, _)) == 0n : Nat}
                %N.nat_mul_comm(q, a) : {nat_rem(q0, _) == 0n : Nat}
                rem_zero_mul(q0, a)
              : {nat_rem(q0, Nat.add(N.nat_mul(a, v), N.nat_mul(a, s))) == 0n : Nat}}
              +h1 = {
                %rem_add_r(q0, 1n, Nat.add(N.nat_mul(a, v), N.nat_mul(a, s))) : {_ == 1n : Nat}
                %Equal.sym(Nat, nat_rem(q0, Nat.add(N.nat_mul(a, v), N.nat_mul(a, s))), 0n, hsum0) : {nat_rem(q0, 1n+_) == 1n : Nat}
                rem_small(q0, 1n, B.ExIntro{q2, {==}})
              : {nat_rem(q0, 1n+Nat.add(N.nat_mul(a, v), N.nat_mul(a, s))) == 1n : Nat}}
              +hneg = Equal.cong(Nat, Nat, t => nat_rem(q0, N.nat_sub(q, t)), nat_rem(q0, rv), rv, rem_small(q0, rv, nat_rem_lt(q0, v)))
              %Equal.sym(Nat, mod_neg(q2, rv), nat_rem(q0, s), hneg) : {nat_rem(q0, N.nat_mul(a, _)) == 1n : Nat}
              %Equal.sym(Nat, nat_rem(q0, N.nat_mul(a, nat_rem(q0, s))), nat_rem(q0, N.nat_mul(a, s)), rem_mul_r(q0, a, s)) : {_ == 1n : Nat}
              %rem_add_mul(q0, u, N.nat_mul(a, s)) : {_ == 1n : Nat}
              %N.nat_mul_comm(u, q) : {nat_rem(q0, Nat.add(_, N.nat_mul(a, s))) == 1n : Nat}
              %Equal.sym(Nat, N.nat_mul(u, q), 1n+N.nat_mul(v, a), hl) : {nat_rem(q0, Nat.add(_, N.nat_mul(a, s))) == 1n : Nat}
              %N.nat_mul_comm(a, v) : {nat_rem(q0, 1n+Nat.add(_, N.nat_mul(a, s))) == 1n : Nat}
              h1

def prime_field_of_no_div(+q2: Nat,
  hndiv: @+d: Nat -> N.NatLe(2n, d) -> N.NatLt(d, 2n+q2) -> B.Not(N.Divides(d, 2n+q2))) -> PrimeField:
  +q = {2n+q2 : Nat}; +q0 = {1n+q2 : Nat}
  MkPrimeField{
    q, B.ExIntro{q2, {==}},
    +a => +b => nat_rem(q0, Nat.add(a, b)),
    +a => mod_neg(q2, a),
    +a => +b => nat_rem(q0, N.nat_mul(a, b)),
    +a => mod_inv(q2, a),
    +a => +b => _ => _ => nat_rem_lt(q0, Nat.add(a, b)),
    +a => _ => nat_rem_lt(q0, N.nat_sub(q, nat_rem(q0, a))),
    +a => +b => _ => _ => nat_rem_lt(q0, N.nat_mul(a, b)),
    +a => _ => mod_inv_lt.of_bg(q2, a, N.gcd_bezout(q, a)),
    +a => +b => _ => _ => Equal.cong(Nat, Nat, t => nat_rem(q0, t), Nat.add(a, b), Nat.add(b, a), N.nat_add_comm(a, b)),
    +a => +b => +c => _ => _ => _ =>
      %Equal.sym(Nat, nat_rem(q0, Nat.add(nat_rem(q0, Nat.add(a, b)), c)), nat_rem(q0, Nat.add(Nat.add(a, b), c)), rem_add_l(q0, Nat.add(a, b), c)) : {_ == nat_rem(q0, Nat.add(a, nat_rem(q0, Nat.add(b, c)))) : Nat}
      %Equal.sym(Nat, nat_rem(q0, Nat.add(a, nat_rem(q0, Nat.add(b, c)))), nat_rem(q0, Nat.add(a, Nat.add(b, c))), rem_add_r(q0, a, Nat.add(b, c))) : {nat_rem(q0, Nat.add(Nat.add(a, b), c)) == _ : Nat}
      Equal.cong(Nat, Nat, t => nat_rem(q0, t), Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), N.nat_add_assoc(a, b, c)),
    +a => +ha => rem_small(q0, a, ha),
    +a => +ha =>
      %Equal.sym(Nat, nat_rem(q0, a), a, rem_small(q0, a, ha)) : {nat_rem(q0, Nat.add(a, nat_rem(q0, N.nat_sub(q, _)))) == 0n : Nat}
      %Equal.sym(Nat, nat_rem(q0, Nat.add(a, nat_rem(q0, N.nat_sub(q, a)))), nat_rem(q0, Nat.add(a, N.nat_sub(q, a))), rem_add_r(q0, a, N.nat_sub(q, a))) : {_ == 0n : Nat}
      %Equal.sym(Nat, Nat.add(a, N.nat_sub(q, a)), q, N.nat_add_sub_of_le(a, q, N.nat_le_of_lt(a, q, ha))) : {nat_rem(q0, _) == 0n : Nat}
      %N.nat_mul_one_r(q) : {nat_rem(q0, _) == 0n : Nat}
      rem_zero_mul(q0, 1n),
    +a => +b => _ => _ => Equal.cong(Nat, Nat, t => nat_rem(q0, t), N.nat_mul(a, b), N.nat_mul(b, a), N.nat_mul_comm(a, b)),
    +a => +b => +c => _ => _ => _ =>
      %Equal.sym(Nat, nat_rem(q0, N.nat_mul(nat_rem(q0, N.nat_mul(a, b)), c)), nat_rem(q0, N.nat_mul(N.nat_mul(a, b), c)), rem_mul_l(q0, N.nat_mul(a, b), c)) : {_ == nat_rem(q0, N.nat_mul(a, nat_rem(q0, N.nat_mul(b, c)))) : Nat}
      %Equal.sym(Nat, nat_rem(q0, N.nat_mul(a, nat_rem(q0, N.nat_mul(b, c)))), nat_rem(q0, N.nat_mul(a, N.nat_mul(b, c))), rem_mul_r(q0, a, N.nat_mul(b, c))) : {nat_rem(q0, N.nat_mul(N.nat_mul(a, b), c)) == _ : Nat}
      Equal.cong(Nat, Nat, t => nat_rem(q0, t), N.nat_mul(N.nat_mul(a, b), c), N.nat_mul(a, N.nat_mul(b, c)), N.nat_mul_assoc(a, b, c)),
    +a => +ha =>
      %Equal.sym(Nat, Nat.add(a, 0n), a, N.nat_add_zero_r(a)) : {nat_rem(q0, _) == a : Nat}
      rem_small(q0, a, ha),
    +a => +b => +c => _ => _ => _ =>
      %Equal.sym(Nat, nat_rem(q0, N.nat_mul(a, nat_rem(q0, Nat.add(b, c)))), nat_rem(q0, N.nat_mul(a, Nat.add(b, c))), rem_mul_r(q0, a, Nat.add(b, c))) : {_ == nat_rem(q0, Nat.add(nat_rem(q0, N.nat_mul(a, b)), nat_rem(q0, N.nat_mul(a, c)))) : Nat}
      %Equal.sym(Nat, nat_rem(q0, Nat.add(nat_rem(q0, N.nat_mul(a, b)), nat_rem(q0, N.nat_mul(a, c)))), nat_rem(q0, Nat.add(nat_rem(q0, N.nat_mul(a, b)), N.nat_mul(a, c))), rem_add_r(q0, nat_rem(q0, N.nat_mul(a, b)), N.nat_mul(a, c))) : {nat_rem(q0, N.nat_mul(a, Nat.add(b, c))) == _ : Nat}
      %Equal.sym(Nat, nat_rem(q0, Nat.add(nat_rem(q0, N.nat_mul(a, b)), N.nat_mul(a, c))), nat_rem(q0, Nat.add(N.nat_mul(a, b), N.nat_mul(a, c))), rem_add_l(q0, N.nat_mul(a, b), N.nat_mul(a, c))) : {nat_rem(q0, N.nat_mul(a, Nat.add(b, c))) == _ : Nat}
      Equal.cong(Nat, Nat, t => nat_rem(q0, t), N.nat_mul(a, Nat.add(b, c)), Nat.add(N.nat_mul(a, b), N.nat_mul(a, c)), N.nat_mul_add_l(a, b, c)),
    +a => ha1 => ha => mod_inv_law.go(q2, a, hndiv, ha1, ha, N.gcd_bezout(q, a))
  }

def mk_prime_field(+p: Nat, hp: N.IsPrime(p)) -> PrimeField:
  match p hp:
    case 0n hf: B.Empty.elim(PrimeField, N.bool_false_ne_true(hf))
    case 1n hf: B.Empty.elim(PrimeField, N.bool_false_ne_true(hf))
    case 2n+q2 hp2: prime_field_of_no_div(q2, +d => hd2 => hdlt => hdiv => N.has_no_div_range_sound(q2, 0n, 2n+q2, d, hp2, hd2, hdlt, hdiv))

# ----------------------------------------------------------------------------
# 4. Fast Concrete Primality Witness `prime_163()` & `field_163()`
# ----------------------------------------------------------------------------

# Single 11-step check (d = 2..12) since 13*13 = 169 > 163.
def no_div_163_small() -> {N.has_no_div_range(11n, 0n, 163n) == True{} : Bool}:
  {==}

def nat_mul_ge13_gt163(+a: Nat, +b: Nat, h: {N.nat_mul(Nat.add(13n, a), Nat.add(13n, b)) == 163n : Nat}) -> Empty:
  +h1 = {
    %N.nat_add_assoc(169n, N.nat_mul(13n, b), N.nat_mul(a, Nat.add(13n, b))) : {_ == 163n : Nat}
    %N.nat_mul_add_l(13n, 13n, b) : {Nat.add(_, N.nat_mul(a, Nat.add(13n, b))) == 163n : Nat}
    %N.nat_mul_add_r(13n, a, Nat.add(13n, b)) : {_ == 163n : Nat}
    h
  : {Nat.add(169n, Nat.add(N.nat_mul(13n, b), N.nat_mul(a, Nat.add(13n, b)))) == 163n : Nat}}
  N.nat_lt_not_le(163n, 169n, B.ExIntro{5n, {==}}, B.ExIntro{Nat.add(N.nat_mul(13n, b), N.nat_mul(a, Nat.add(13n, b))), h1})

def prime_163_no_div.q(+d: Nat, +q: Nat, +k: Nat, hd: {Nat.add(13n, k) == d : Nat},
  hdlt: N.NatLt(d, 163n), hmul: {N.nat_mul(d, q) == 163n : Nat},
  cmpq: B.POr<&2, &2, N.NatLt(q, 13n), N.NatLe(13n, q)>) -> Empty:
  match q hmul cmpq:
    case 0n h0 _: N.nat_zero_ne_succ(162n, Equal.trans(Nat, 0n, N.nat_mul(d, 0n), 163n, Equal.sym(Nat, N.nat_mul(d, 0n), 0n, N.nat_mul_zero_r(d)), h0))
    case 1n h1 _:
      +hd_eq = Equal.trans(Nat, d, N.nat_mul(d, 1n), 163n, Equal.sym(Nat, N.nat_mul(d, 1n), d, N.nat_mul_one_r(d)), h1)
      N.nat_lt_irrefl(163n, B.Eq.subst(Nat, t => N.NatLt(t, 163n), d, 163n, hd_eq, hdlt))
    case 2n+q2 h2 B.OrL{hq13}:
      N.has_no_div_range_sound(11n, 0n, 163n, 2n+q2, no_div_163_small(), B.ExIntro{q2, {==}}, hq13,
        B.ExIntro{d, Equal.trans(Nat, N.nat_mul(2n+q2, d), N.nat_mul(d, 2n+q2), 163n, N.nat_mul_comm(2n+q2, d), h2)})
    case 2n+q2 h2 B.OrR{B.ExIntro{+j, hj}}:
      nat_mul_ge13_gt163(k, j,
        Equal.trans(Nat, N.nat_mul(Nat.add(13n, k), Nat.add(13n, j)), N.nat_mul(d, 2n+q2), 163n,
          Equal.trans(Nat, N.nat_mul(Nat.add(13n, k), Nat.add(13n, j)), N.nat_mul(d, Nat.add(13n, j)), N.nat_mul(d, 2n+q2),
            Equal.cong(Nat, Nat, t => N.nat_mul(t, Nat.add(13n, j)), Nat.add(13n, k), d, hd),
            Equal.cong(Nat, Nat, t => N.nat_mul(d, t), Nat.add(13n, j), 2n+q2, hj)), h2))

def prime_163_no_div.go(+d: Nat, hd2: N.NatLe(2n, d), hdlt: N.NatLt(d, 163n), hdiv: N.Divides(d, 163n),
  cmp: B.POr<&2, &2, N.NatLt(d, 13n), N.NatLe(13n, d)>) -> Empty:
  match hdiv cmp:
    case hd B.OrL{hd13}: N.has_no_div_range_sound(11n, 0n, 163n, d, no_div_163_small(), hd2, hd13, hd)
    case B.ExIntro{+q, hmul} B.OrR{B.ExIntro{+k, hk}}: prime_163_no_div.q(d, q, k, hk, hdlt, hmul, nat_lt_or_le(q, 13n))

def prime_163_no_div(+d: Nat, hd2: N.NatLe(2n, d), hdlt: N.NatLt(d, 163n), hdiv: N.Divides(d, 163n)) -> Empty:
  prime_163_no_div.go(d, hd2, hdlt, hdiv, nat_lt_or_le(d, 13n))

def is_prime_of_no_div(+p2: Nat, hnone: N.no_div_in_range(0n, p2, 2n+p2)) -> N.IsPrime(2n+p2):
  N.has_no_div_range_complete(p2, 0n, 2n+p2, hnone)

def prime_163() -> N.IsPrime(163n):
  is_prime_of_no_div(161n, prime_163_no_div)

def field_163() -> PrimeField:
  mk_prime_field(163n, prime_163())

def field_163_q_eq() -> {PrimeField.q(field_163()) == 163n : Nat}:
  {==}

def q_163_ge_160() -> N.NatLe(160n, PrimeField.q(field_163())):
  B.ExIntro{3n, {==}}
