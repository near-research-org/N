import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./spacetime.bend as ST

# ============================================================================
# Theory of N (`ToN`) - Category Island: Constructive Modular Arithmetic,
# Finite Fourier Orthogonality & Coset-Incidence Counting
# (`categories/modular_arith.bend`)
#
# Built directly on `rationals.bend`, `polynomials.bend`, `naturals.bend`, and
# `spacetime.bend` in 100% pure, terminating, constructive Bend 2 (no holes,
# no unsafe escapes, no classical postulates, mandatory termination).
#
# Contents:
#   1. General Modular Arithmetic `Z/mZ` (`m >= 1`): `mod_red`, `ModEq`,
#      `mod_neg`, `mod_add`, `mod_sub`, `mod_mul`, `mod_pow`, congruence and
#      commutative ring laws, units `IsUnitMod`, Bezout `mod_inv`, unit closure
#      and cancellation, prime fields `F_p`, and Constructive CRT (`crt_exists`,
#      `crt_unique`).
#   2. Abstract `CommRing` / `IsDomain` (instantiated to `B.Q`, `ST.C2`,
#      `Z/mZ`, `F_p`), exact geometric-series identity (`geom_sum_identity`),
#      character orthogonality (`cyclic_ortho_zero`, `cyclic_ortho_one`),
#      primitive-root orthogonality, and Finite Fourier / Cyclic Twist
#      Extraction (`cyclic_twist_extraction`).
#   3. Coset-Incidence Counting Lemma (`coset_incidence_count`) for moduli
#      `N0 | N1` (`N1 = N0 * K`) — combinatorial core of `remainder_eq`.
#   4. Concrete computational non-vacuity witnesses.
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Foundational `Nat` / `Bool` / `List` Helpers
# ----------------------------------------------------------------------------

type Pair2<-A: Data, -B: Data> is Data:
  MkPair{fst: A, snd: B}

type Triple2<-A: Data, -B: Data, -C: Data> is Data:
  MkTriple{t1: A, t2: B, t3: C}

def pair_fst(-A: Data, -B: Data, p: Pair2<A, B>) -> A:
  match p:
    case MkPair{x, _}: x

def pair_snd(-A: Data, -B: Data, p: Pair2<A, B>) -> B:
  match p:
    case MkPair{_, y}: y

def triple_1(-A: Data, -B: Data, -C: Data, t: Triple2<A, B, C>) -> A:
  match t:
    case MkTriple{x, _, _}: x

def triple_2(-A: Data, -B: Data, -C: Data, t: Triple2<A, B, C>) -> B:
  match t:
    case MkTriple{_, y, _}: y

def triple_3(-A: Data, -B: Data, -C: Data, t: Triple2<A, B, C>) -> C:
  match t:
    case MkTriple{_, _, z}: z

def bool_or(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}: True{}
    case False{}: b

def nat_if(-A: Data, b: Bool, t: A, f: A) -> A:
  match b:
    case True{}: t
    case False{}: f

def nat_eq_bool(+a: Nat, +b: Nat) -> Bool:
  match a b:
    case 0n 0n: True{}
    case 0n 1n+_: False{}
    case 1n+_ 0n: False{}
    case 1n+a1 1n+b1: nat_eq_bool(a1, b1)

def nat_eq_bool_refl(+a: Nat) -> {nat_eq_bool(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+a1: nat_eq_bool_refl(a1)

def nat_eq_bool_sound(+a: Nat, +b: Nat, h: {nat_eq_bool(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+b1 hf: B.Empty.elim({0n == 1n+b1 : Nat}, N.bool_false_ne_true(hf))
    case 1n+a1 0n hf: B.Empty.elim({1n+a1 == 0n : Nat}, N.bool_false_ne_true(hf))
    case 1n+a1 1n+b1 h1: Equal.cong(Nat, Nat, t => 1n+t, a1, b1, nat_eq_bool_sound(a1, b1, h1))

def nat_eq_bool_complete(+a: Nat, +b: Nat, h: {a == b : Nat}) -> {nat_eq_bool(a, b) == True{} : Bool}:
  %h : {nat_eq_bool(a, _) == True{} : Bool}
  nat_eq_bool_refl(a)

def nat_eq_bool_false_ne(+a: Nat, +b: Nat, hf: {nat_eq_bool(a, b) == False{} : Bool}, heq: {a == b : Nat}) -> Empty:
  N.bool_false_ne_true(Equal.trans(Bool, False{}, nat_eq_bool(a, b), True{},
    Equal.sym(Bool, nat_eq_bool(a, b), False{}, hf), nat_eq_bool_complete(a, b, heq)))

def nat_eq_bool_ne_false.go(+a: Nat, +b: Nat, b0: Bool, hb: {nat_eq_bool(a, b) == b0 : Bool}, hne: B.Not({a == b : Nat})) ->
  {nat_eq_bool(a, b) == False{} : Bool}:
  match b0 hb:
    case True{} ht: B.Empty.elim({nat_eq_bool(a, b) == False{} : Bool}, hne(nat_eq_bool_sound(a, b, ht)))
    case False{} hf: hf

def nat_eq_bool_ne_false(+a: Nat, +b: Nat, hne: B.Not({a == b : Nat})) -> {nat_eq_bool(a, b) == False{} : Bool}:
  nat_eq_bool_ne_false.go(a, b, nat_eq_bool(a, b), {==}, hne)

def nat_sub(+a: Nat, +b: Nat) -> Nat:
  match a b:
    case 0n _: 0n
    case 1n+a1 0n: 1n+a1
    case 1n+a1 1n+b1: nat_sub(a1, b1)

def nat_add_sub_of_le(+a: Nat, +b: Nat, hle: N.NatLe(b, a)) -> {Nat.add(b, nat_sub(a, b)) == a : Nat}:
  match a b hle:
    case 0n 0n _: {==}
    case 0n 1n+b1 B.ExIntro{+d, hd}:
      B.Empty.elim({Nat.add(1n+b1, 0n) == 0n : Nat}, N.nat_succ_ne_zero(Nat.add(b1, d), hd))
    case 1n+a1 0n _: {==}
    case 1n+a1 1n+b1 B.ExIntro{+d, hd}:
      Equal.cong(Nat, Nat, t => 1n+t, Nat.add(b1, nat_sub(a1, b1)), a1,
        nat_add_sub_of_le(a1, b1, B.ExIntro{d, N.nat_succ_inj(Nat.add(b1, d), a1, hd)}))

def nat_lt_succ_imp_le(+a: Nat, +b: Nat, hlt: N.NatLt(a, 1n+b)) -> N.NatLe(a, b):
  match hlt:
    case B.ExIntro{+d, hd}: B.ExIntro{d, N.nat_succ_inj(Nat.add(a, d), b, hd)}

def nat_le_imp_lt_succ(+a: Nat, +b: Nat, hle: N.NatLe(a, b)) -> N.NatLt(a, 1n+b):
  match hle:
    case B.ExIntro{+d, hd}: B.ExIntro{d, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, d), b, hd)}

def nat_lt_trans(+a: Nat, +b: Nat, +c: Nat, h1: N.NatLt(a, b), h2: N.NatLt(b, c)) -> N.NatLt(a, c):
  match h1 h2:
    case B.ExIntro{+d1, e1} B.ExIntro{+d2, e2}:
      B.ExIntro{Nat.add(d1, 1n+d2),
        Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d1, 1n+d2)), Nat.add(1n+Nat.add(a, d1), 1n+d2), c,
          Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, Nat.add(d1, 1n+d2)), Nat.add(Nat.add(a, d1), 1n+d2),
            Equal.sym(Nat, Nat.add(Nat.add(a, d1), 1n+d2), Nat.add(a, Nat.add(d1, 1n+d2)), N.nat_add_assoc(a, d1, 1n+d2))),
          Equal.trans(Nat, Nat.add(1n+Nat.add(a, d1), 1n+d2), Nat.add(b, 1n+d2), c,
            Equal.cong(Nat, Nat, t => Nat.add(t, 1n+d2), 1n+Nat.add(a, d1), b, e1),
            Equal.trans(Nat, Nat.add(b, 1n+d2), 1n+Nat.add(b, d2), c, N.nat_add_succ_r(b, d2), e2)))}

def nat_lt_le_trans(+a: Nat, +b: Nat, +c: Nat, h1: N.NatLt(a, b), h2: N.NatLe(b, c)) -> N.NatLt(a, c):
  match h1 h2:
    case B.ExIntro{+d1, e1} B.ExIntro{+d2, e2}:
      B.ExIntro{Nat.add(d1, d2),
        Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d1, d2)), Nat.add(1n+Nat.add(a, d1), d2), c,
          Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, Nat.add(d1, d2)), Nat.add(Nat.add(a, d1), d2),
            Equal.sym(Nat, Nat.add(Nat.add(a, d1), d2), Nat.add(a, Nat.add(d1, d2)), N.nat_add_assoc(a, d1, d2))),
          Equal.trans(Nat, Nat.add(1n+Nat.add(a, d1), d2), Nat.add(b, d2), c,
            Equal.cong(Nat, Nat, t => Nat.add(t, d2), 1n+Nat.add(a, d1), b, e1), e2))}

def nat_le_add_le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: N.NatLe(a, b), h2: N.NatLe(c, d)) ->
  N.NatLe(Nat.add(a, c), Nat.add(b, d)):
  match h1 h2:
    case B.ExIntro{+k1, e1} B.ExIntro{+k2, e2}:
      B.ExIntro{Nat.add(k1, k2),
        Equal.trans(Nat, Nat.add(Nat.add(a, c), Nat.add(k1, k2)), Nat.add(Nat.add(a, k1), Nat.add(c, k2)), Nat.add(b, d),
          Equal.trans(Nat, Nat.add(Nat.add(a, c), Nat.add(k1, k2)), Nat.add(a, Nat.add(c, Nat.add(k1, k2))), Nat.add(Nat.add(a, k1), Nat.add(c, k2)),
            N.nat_add_assoc(a, c, Nat.add(k1, k2)),
            Equal.trans(Nat, Nat.add(a, Nat.add(c, Nat.add(k1, k2))), Nat.add(a, Nat.add(k1, Nat.add(c, k2))), Nat.add(Nat.add(a, k1), Nat.add(c, k2)),
              Equal.cong(Nat, Nat, t => Nat.add(a, t), Nat.add(c, Nat.add(k1, k2)), Nat.add(k1, Nat.add(c, k2)),
                Equal.trans(Nat, Nat.add(c, Nat.add(k1, k2)), Nat.add(Nat.add(c, k1), k2), Nat.add(k1, Nat.add(c, k2)),
                  Equal.sym(Nat, Nat.add(Nat.add(c, k1), k2), Nat.add(c, Nat.add(k1, k2)), N.nat_add_assoc(c, k1, k2)),
                  Equal.trans(Nat, Nat.add(Nat.add(c, k1), k2), Nat.add(Nat.add(k1, c), k2), Nat.add(k1, Nat.add(c, k2)),
                    Equal.cong(Nat, Nat, t => Nat.add(t, k2), Nat.add(c, k1), Nat.add(k1, c), N.nat_add_comm(c, k1)),
                    N.nat_add_assoc(k1, c, k2)))),
              Equal.sym(Nat, Nat.add(Nat.add(a, k1), Nat.add(c, k2)), Nat.add(a, Nat.add(k1, Nat.add(c, k2))),
                N.nat_add_assoc(a, k1, Nat.add(c, k2))))),
          Equal.trans(Nat, Nat.add(Nat.add(a, k1), Nat.add(c, k2)), Nat.add(b, Nat.add(c, k2)), Nat.add(b, d),
            Equal.cong(Nat, Nat, t => Nat.add(t, Nat.add(c, k2)), Nat.add(a, k1), b, e1),
            Equal.cong(Nat, Nat, t => Nat.add(b, t), Nat.add(c, k2), d, e2)))}

def nat_mul_pos(+a: Nat, +b: Nat, ha: N.NatLe(1n, a), hb: N.NatLe(1n, b)) -> N.NatLe(1n, N.nat_mul(a, b)):
  match ha hb:
    case B.ExIntro{+a0, ea} B.ExIntro{+b0, eb}:
      B.ExIntro{Nat.add(b0, N.nat_mul(a0, 1n+b0)),
        Equal.trans(Nat, N.nat_mul(1n+a0, 1n+b0), N.nat_mul(a, 1n+b0), N.nat_mul(a, b),
          Equal.cong(Nat, Nat, t => N.nat_mul(t, 1n+b0), 1n+a0, a, ea),
          Equal.cong(Nat, Nat, t => N.nat_mul(a, t), 1n+b0, b, eb))}

def nat_ge1_of_ge2(+a: Nat, h: N.NatLe(2n, a)) -> N.NatLe(1n, a):
  N.nat_le_trans(1n, 2n, a, B.ExIntro{1n, {==}}, h)

def nat_ge1_of_lt(+a: Nat, +m: Nat, h: N.NatLt(a, m)) -> N.NatLe(1n, m):
  match h:
    case B.ExIntro{+d, hd}: B.ExIntro{Nat.add(a, d), hd}

def nat_ge1_of_ne0(+k: Nat, h: B.Not({k == 0n : Nat})) -> N.NatLe(1n, k):
  match k h:
    case 0n h0: B.Empty.elim(N.NatLe(1n, 0n), h0({==}))
    case 1n+k1 _: B.ExIntro{k1, {==}}

def nat_lt_rew_l(+a1: Nat, +a2: Nat, +b: Nat, h: {a1 == a2 : Nat}, hlt: N.NatLt(a1, b)) -> N.NatLt(a2, b):
  %h : N.NatLt(_, b)
  hlt

def nat_le_of_succ_le(+a: Nat, +b: Nat, h: N.NatLe(1n+a, b)) -> N.NatLe(a, b):
  match h:
    case B.ExIntro{+d, hd}:
      B.ExIntro{1n+d, Equal.trans(Nat, Nat.add(a, 1n+d), 1n+Nat.add(a, d), b, N.nat_add_succ_r(a, d), hd)}

def nat_lt_of_succ_le(+a: Nat, +b: Nat, h: N.NatLe(1n+a, b)) -> N.NatLt(a, b):
  match h:
    case B.ExIntro{+d, hd}: B.ExIntro{d, hd}

def nat_add_swap_mid(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)),
    N.nat_add_assoc(a, b, Nat.add(c, d)),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(a, Nat.add(c, Nat.add(b, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)),
      Equal.cong(Nat, Nat, t => Nat.add(a, t), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)),
        Equal.trans(Nat, Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(b, c), d), Nat.add(c, Nat.add(b, d)),
          Equal.sym(Nat, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), N.nat_add_assoc(b, c, d)),
          Equal.trans(Nat, Nat.add(Nat.add(b, c), d), Nat.add(Nat.add(c, b), d), Nat.add(c, Nat.add(b, d)),
            Equal.cong(Nat, Nat, t => Nat.add(t, d), Nat.add(b, c), Nat.add(c, b), N.nat_add_comm(b, c)),
            N.nat_add_assoc(c, b, d)))),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))),
        N.nat_add_assoc(a, c, Nat.add(b, d)))))

# ----------------------------------------------------------------------------
# 1. General Modular Arithmetic `Z/mZ` (`m >= 1`)
# ----------------------------------------------------------------------------

def div_rem_q(-d: Nat, -a: Nat, dr: N.DivRem<d, a>) -> Nat:
  match dr:
    case N.DR{q, _, _, _}: q

def div_rem_r(-d: Nat, -a: Nat, dr: N.DivRem<d, a>) -> Nat:
  match dr:
    case N.DR{_, r, _, _}: r

def div_quot(+m: Nat, +a: Nat) -> Nat:
  match m:
    case 0n: 0n
    case 1n+m0: div_rem_q(1n+m0, a, N.nat_div_rem(m0, a))

def mod_red(+m: Nat, +a: Nat) -> Nat:
  match m:
    case 0n: a
    case 1n+m0: div_rem_r(1n+m0, a, N.nat_div_rem(m0, a))

def mod_red_lt.go(+d: Nat, +a: Nat, dr: N.DivRem<d, a>) -> N.NatLt(div_rem_r(d, a, dr), d):
  match dr:
    case N.DR{_, _, hlt, _}: hlt

def mod_red_lt(+m: Nat, +a: Nat, hm: N.NatLe(1n, m)) -> N.NatLt(mod_red(m, a), m):
  match m hm:
    case 0n B.ExIntro{+d, hd}: B.Empty.elim(N.NatLt(a, 0n), N.nat_succ_ne_zero(d, hd))
    case 1n+m0 _: mod_red_lt.go(1n+m0, a, N.nat_div_rem(m0, a))

def mod_red_spec.go(+d: Nat, +a: Nat, dr: N.DivRem<d, a>) ->
  {Nat.add(N.nat_mul(d, div_rem_q(d, a, dr)), div_rem_r(d, a, dr)) == a : Nat}:
  match dr:
    case N.DR{_, _, _, heq}: heq

def mod_red_spec(+m: Nat, +a: Nat) ->
  {Nat.add(N.nat_mul(m, div_quot(m, a)), mod_red(m, a)) == a : Nat}:
  match m:
    case 0n: {==}
    case 1n+m0: mod_red_spec.go(1n+m0, a, N.nat_div_rem(m0, a))

def div_rem_unique.lt(+m: Nat, +q1: Nat, +r1: Nat, +q2: Nat, +r2: Nat, +d: Nat,
  hlt1: N.NatLt(r1, m), hq: {1n+Nat.add(q1, d) == q2 : Nat},
  heq: {Nat.add(N.nat_mul(m, q1), r1) == Nat.add(N.nat_mul(m, q2), r2) : Nat}) -> Empty:
  +hq2 = Equal.trans(Nat, N.nat_mul(m, q2), N.nat_mul(m, Nat.add(q1, 1n+d)),
    Nat.add(N.nat_mul(m, q1), Nat.add(m, N.nat_mul(m, d))),
    Equal.cong(Nat, Nat, t => N.nat_mul(m, t), q2, Nat.add(q1, 1n+d),
      Equal.trans(Nat, q2, 1n+Nat.add(q1, d), Nat.add(q1, 1n+d),
        Equal.sym(Nat, 1n+Nat.add(q1, d), q2, hq),
        Equal.sym(Nat, Nat.add(q1, 1n+d), 1n+Nat.add(q1, d), N.nat_add_succ_r(q1, d)))),
    Equal.trans(Nat, N.nat_mul(m, Nat.add(q1, 1n+d)), Nat.add(N.nat_mul(m, q1), N.nat_mul(m, 1n+d)),
      Nat.add(N.nat_mul(m, q1), Nat.add(m, N.nat_mul(m, d))),
      N.nat_mul_add_l(m, q1, 1n+d),
      Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(m, q1), t), N.nat_mul(m, 1n+d), Nat.add(m, N.nat_mul(m, d)), N.nat_mul_succ_r(m, d))))
  +hr1 = N.nat_add_cancel_l(N.nat_mul(m, q1), r1, Nat.add(m, Nat.add(N.nat_mul(m, d), r2)),
    Equal.trans(Nat, Nat.add(N.nat_mul(m, q1), r1), Nat.add(N.nat_mul(m, q2), r2),
      Nat.add(N.nat_mul(m, q1), Nat.add(m, Nat.add(N.nat_mul(m, d), r2))),
      heq,
      Equal.trans(Nat, Nat.add(N.nat_mul(m, q2), r2),
        Nat.add(Nat.add(N.nat_mul(m, q1), Nat.add(m, N.nat_mul(m, d))), r2),
        Nat.add(N.nat_mul(m, q1), Nat.add(m, Nat.add(N.nat_mul(m, d), r2))),
        Equal.cong(Nat, Nat, t => Nat.add(t, r2), N.nat_mul(m, q2), Nat.add(N.nat_mul(m, q1), Nat.add(m, N.nat_mul(m, d))), hq2),
        Equal.trans(Nat, Nat.add(Nat.add(N.nat_mul(m, q1), Nat.add(m, N.nat_mul(m, d))), r2),
          Nat.add(N.nat_mul(m, q1), Nat.add(Nat.add(m, N.nat_mul(m, d)), r2)),
          Nat.add(N.nat_mul(m, q1), Nat.add(m, Nat.add(N.nat_mul(m, d), r2))),
          N.nat_add_assoc(N.nat_mul(m, q1), Nat.add(m, N.nat_mul(m, d)), r2),
          Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(m, q1), t),
            Nat.add(Nat.add(m, N.nat_mul(m, d)), r2), Nat.add(m, Nat.add(N.nat_mul(m, d), r2)),
            N.nat_add_assoc(m, N.nat_mul(m, d), r2))))))
  N.nat_lt_not_le(r1, m, hlt1, B.ExIntro{Nat.add(N.nat_mul(m, d), r2), Equal.sym(Nat, r1, Nat.add(m, Nat.add(N.nat_mul(m, d), r2)), hr1)})

def div_rem_unique.go(+m: Nat, +q1: Nat, +r1: Nat, +q2: Nat, +r2: Nat,
  hlt1: N.NatLt(r1, m), hlt2: N.NatLt(r2, m),
  heq: {Nat.add(N.nat_mul(m, q1), r1) == Nat.add(N.nat_mul(m, q2), r2) : Nat},
  cmp: B.POr<&2, &2, {q1 == q2 : Nat}, B.POr<&2, &2, N.NatLt(q1, q2), N.NatLt(q2, q1)>>) ->
  B.PAnd<&2, &2, {q1 == q2 : Nat}, {r1 == r2 : Nat}>:
  match cmp:
    case B.OrL{+hq}:
      +heq2 = Equal.trans(Nat, Nat.add(N.nat_mul(m, q1), r1), Nat.add(N.nat_mul(m, q2), r2), Nat.add(N.nat_mul(m, q1), r2),
        heq, Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(m, t), r2), q2, q1, Equal.sym(Nat, q1, q2, hq)))
      B.AndIntro{hq, N.nat_add_cancel_l(N.nat_mul(m, q1), r1, r2, heq2)}
    case B.OrR{B.OrL{B.ExIntro{+d, hd}}}:
      B.Empty.elim(B.PAnd<&2, &2, {q1 == q2 : Nat}, {r1 == r2 : Nat}>,
        div_rem_unique.lt(m, q1, r1, q2, r2, d, hlt1, hd, heq))
    case B.OrR{B.OrR{B.ExIntro{+d, hd}}}:
      B.Empty.elim(B.PAnd<&2, &2, {q1 == q2 : Nat}, {r1 == r2 : Nat}>,
        div_rem_unique.lt(m, q2, r2, q1, r1, d, hlt2, hd,
          Equal.sym(Nat, Nat.add(N.nat_mul(m, q1), r1), Nat.add(N.nat_mul(m, q2), r2), heq)))

def div_rem_unique(+m: Nat, +q1: Nat, +r1: Nat, +q2: Nat, +r2: Nat,
  hlt1: N.NatLt(r1, m), hlt2: N.NatLt(r2, m),
  heq: {Nat.add(N.nat_mul(m, q1), r1) == Nat.add(N.nat_mul(m, q2), r2) : Nat}) ->
  B.PAnd<&2, &2, {q1 == q2 : Nat}, {r1 == r2 : Nat}>:
  div_rem_unique.go(m, q1, r1, q2, r2, hlt1, hlt2, heq, N.nat_trichotomy(q1, q2))

def mod_red_of_eq_rem(+m: Nat, +a: Nat, +q: Nat, +r: Nat, +hlt: N.NatLt(r, m),
  heq: {Nat.add(N.nat_mul(m, q), r) == a : Nat}) -> {mod_red(m, a) == r : Nat}:
  +hm = nat_ge1_of_lt(r, m, hlt)
  B.PAnd.snd(&2, &2, {div_quot(m, a) == q : Nat}, {mod_red(m, a) == r : Nat},
    div_rem_unique(m, div_quot(m, a), mod_red(m, a), q, r, mod_red_lt(m, a, hm), hlt,
      Equal.trans(Nat, Nat.add(N.nat_mul(m, div_quot(m, a)), mod_red(m, a)), a, Nat.add(N.nat_mul(m, q), r),
        mod_red_spec(m, a), Equal.sym(Nat, Nat.add(N.nat_mul(m, q), r), a, heq))))

def mod_red_of_lt(+m: Nat, +r: Nat, hlt: N.NatLt(r, m)) -> {mod_red(m, r) == r : Nat}:
  mod_red_of_eq_rem(m, r, 0n, r, hlt,
    Equal.cong(Nat, Nat, t => Nat.add(t, r), N.nat_mul(m, 0n), 0n, N.nat_mul_zero_r(m)))

def mod_red_idem(+m: Nat, +a: Nat, hm: N.NatLe(1n, m)) -> {mod_red(m, mod_red(m, a)) == mod_red(m, a) : Nat}:
  mod_red_of_lt(m, mod_red(m, a), mod_red_lt(m, a, hm))

def mod_red_zero(+m: Nat) -> {mod_red(m, 0n) == 0n : Nat}:
  match m:
    case 0n: {==}
    case 1n+_: {==}

def mod_red_add_mul(+m: Nat, +a: Nat, +k: Nat, hm: N.NatLe(1n, m)) ->
  {mod_red(m, Nat.add(a, N.nat_mul(m, k))) == mod_red(m, a) : Nat}:
  +qa = div_quot(m, a)
  +ra = mod_red(m, a)
  +heq = Equal.trans(Nat, Nat.add(N.nat_mul(m, Nat.add(qa, k)), ra),
    Nat.add(Nat.add(N.nat_mul(m, qa), N.nat_mul(m, k)), ra), Nat.add(a, N.nat_mul(m, k)),
    Equal.cong(Nat, Nat, t => Nat.add(t, ra), N.nat_mul(m, Nat.add(qa, k)), Nat.add(N.nat_mul(m, qa), N.nat_mul(m, k)), N.nat_mul_add_l(m, qa, k)),
    Equal.trans(Nat, Nat.add(Nat.add(N.nat_mul(m, qa), N.nat_mul(m, k)), ra),
      Nat.add(Nat.add(N.nat_mul(m, qa), ra), N.nat_mul(m, k)), Nat.add(a, N.nat_mul(m, k)),
      Equal.trans(Nat, Nat.add(Nat.add(N.nat_mul(m, qa), N.nat_mul(m, k)), ra),
        Nat.add(N.nat_mul(m, qa), Nat.add(N.nat_mul(m, k), ra)), Nat.add(Nat.add(N.nat_mul(m, qa), ra), N.nat_mul(m, k)),
        N.nat_add_assoc(N.nat_mul(m, qa), N.nat_mul(m, k), ra),
        Equal.trans(Nat, Nat.add(N.nat_mul(m, qa), Nat.add(N.nat_mul(m, k), ra)),
          Nat.add(N.nat_mul(m, qa), Nat.add(ra, N.nat_mul(m, k))), Nat.add(Nat.add(N.nat_mul(m, qa), ra), N.nat_mul(m, k)),
          Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(m, qa), t), Nat.add(N.nat_mul(m, k), ra), Nat.add(ra, N.nat_mul(m, k)),
            N.nat_add_comm(N.nat_mul(m, k), ra)),
          Equal.sym(Nat, Nat.add(Nat.add(N.nat_mul(m, qa), ra), N.nat_mul(m, k)),
            Nat.add(N.nat_mul(m, qa), Nat.add(ra, N.nat_mul(m, k))), N.nat_add_assoc(N.nat_mul(m, qa), ra, N.nat_mul(m, k))))),
      Equal.cong(Nat, Nat, t => Nat.add(t, N.nat_mul(m, k)), Nat.add(N.nat_mul(m, qa), ra), a, mod_red_spec(m, a))))
  mod_red_of_eq_rem(m, Nat.add(a, N.nat_mul(m, k)), Nat.add(qa, k), ra, mod_red_lt(m, a, hm), heq)

def mod_red_mul_self(+m: Nat, +k: Nat, hm: N.NatLe(1n, m)) -> {mod_red(m, N.nat_mul(m, k)) == 0n : Nat}:
  Equal.trans(Nat, mod_red(m, N.nat_mul(m, k)), mod_red(m, 0n), 0n,
    mod_red_add_mul(m, 0n, k, hm), mod_red_zero(m))

def mod_red_self(+m: Nat, hm: N.NatLe(1n, m)) -> {mod_red(m, m) == 0n : Nat}:
  Equal.trans(Nat, mod_red(m, m), mod_red(m, N.nat_mul(m, 1n)), 0n,
    Equal.cong(Nat, Nat, t => mod_red(m, t), m, N.nat_mul(m, 1n), Equal.sym(Nat, N.nat_mul(m, 1n), m, N.nat_mul_one_r(m))),
    mod_red_mul_self(m, 1n, hm))

# Congruence relation `ModEq` & operations
def ModEq(m: Nat, a: Nat, b: Nat) -> Data:
  {mod_red(m, a) == mod_red(m, b) : Nat}

def mod_eq_bool(+m: Nat, +a: Nat, +b: Nat) -> Bool:
  nat_eq_bool(mod_red(m, a), mod_red(m, b))

def mod_eq_bool_sound(+m: Nat, +a: Nat, +b: Nat, h: {mod_eq_bool(m, a, b) == True{} : Bool}) -> ModEq(m, a, b):
  nat_eq_bool_sound(mod_red(m, a), mod_red(m, b), h)

def mod_eq_bool_complete(+m: Nat, +a: Nat, +b: Nat, h: ModEq(m, a, b)) -> {mod_eq_bool(m, a, b) == True{} : Bool}:
  nat_eq_bool_complete(mod_red(m, a), mod_red(m, b), h)

def mod_eq_bool_false_ne(+m: Nat, +a: Nat, +b: Nat, hf: {mod_eq_bool(m, a, b) == False{} : Bool}, h: ModEq(m, a, b)) -> Empty:
  nat_eq_bool_false_ne(mod_red(m, a), mod_red(m, b), hf, h)

def mod_eq_dec.go(+m: Nat, +a: Nat, +b: Nat, b0: Bool, hb: {mod_eq_bool(m, a, b) == b0 : Bool}) ->
  B.POr<&2, &0, ModEq(m, a, b), B.Not(ModEq(m, a, b))>:
  match b0 hb:
    case True{} ht: B.OrL{mod_eq_bool_sound(m, a, b, ht)}
    case False{} hf: B.OrR{heq => mod_eq_bool_false_ne(m, a, b, hf, heq)}

def mod_eq_dec(+m: Nat, +a: Nat, +b: Nat) -> B.POr<&2, &0, ModEq(m, a, b), B.Not(ModEq(m, a, b))>:
  mod_eq_dec.go(m, a, b, mod_eq_bool(m, a, b), {==})

def mod_eq_refl(+m: Nat, +a: Nat) -> ModEq(m, a, a):
  {==}

def mod_eq_sym(+m: Nat, +a: Nat, +b: Nat, h: ModEq(m, a, b)) -> ModEq(m, b, a):
  Equal.sym(Nat, mod_red(m, a), mod_red(m, b), h)

def mod_eq_trans(+m: Nat, +a: Nat, +b: Nat, +c: Nat, h1: ModEq(m, a, b), h2: ModEq(m, b, c)) -> ModEq(m, a, c):
  Equal.trans(Nat, mod_red(m, a), mod_red(m, b), mod_red(m, c), h1, h2)

def mod_eq_of_eq(+m: Nat, +a: Nat, +b: Nat, h: {a == b : Nat}) -> ModEq(m, a, b):
  Equal.cong(Nat, Nat, t => mod_red(m, t), a, b, h)

def mod_eq_lt_imp_eq(+m: Nat, +a: Nat, +b: Nat, ha: N.NatLt(a, m), hb: N.NatLt(b, m), h: ModEq(m, a, b)) -> {a == b : Nat}:
  Equal.trans(Nat, a, mod_red(m, a), b,
    Equal.sym(Nat, mod_red(m, a), a, mod_red_of_lt(m, a, ha)),
    Equal.trans(Nat, mod_red(m, a), mod_red(m, b), b, h, mod_red_of_lt(m, b, hb)))

def mod_eq_zero_imp_div(+m: Nat, +a: Nat, h: ModEq(m, a, 0n)) -> N.Divides(m, a):
  +hr0 = Equal.trans(Nat, mod_red(m, a), mod_red(m, 0n), 0n, h, mod_red_zero(m))
  B.ExIntro{div_quot(m, a),
    Equal.trans(Nat, N.nat_mul(m, div_quot(m, a)), Nat.add(N.nat_mul(m, div_quot(m, a)), 0n), a,
      Equal.sym(Nat, Nat.add(N.nat_mul(m, div_quot(m, a)), 0n), N.nat_mul(m, div_quot(m, a)), N.nat_add_zero_r(N.nat_mul(m, div_quot(m, a)))),
      Equal.trans(Nat, Nat.add(N.nat_mul(m, div_quot(m, a)), 0n), Nat.add(N.nat_mul(m, div_quot(m, a)), mod_red(m, a)), a,
        Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(m, div_quot(m, a)), t), 0n, mod_red(m, a), Equal.sym(Nat, mod_red(m, a), 0n, hr0)),
        mod_red_spec(m, a)))}

def mod_eq_zero_of_div(+m: Nat, +a: Nat, hm: N.NatLe(1n, m), h: N.Divides(m, a)) -> ModEq(m, a, 0n):
  match h:
    case B.ExIntro{+q, hq}:
      Equal.trans(Nat, mod_red(m, a), 0n, mod_red(m, 0n),
        Equal.trans(Nat, mod_red(m, a), mod_red(m, N.nat_mul(m, q)), 0n,
          Equal.cong(Nat, Nat, t => mod_red(m, t), a, N.nat_mul(m, q), Equal.sym(Nat, N.nat_mul(m, q), a, hq)),
          mod_red_mul_self(m, q, hm)),
        Equal.sym(Nat, mod_red(m, 0n), 0n, mod_red_zero(m)))

def mod_eq_diff_div(+m: Nat, +a: Nat, +b: Nat, +d: Nat, had: {Nat.add(a, d) == b : Nat}, heq: ModEq(m, a, b)) -> N.Divides(m, d):
  +qa = div_quot(m, a)
  +qb = div_quot(m, b)
  +ra = mod_red(m, a)
  +hsum = Equal.trans(Nat, Nat.add(Nat.add(N.nat_mul(m, qa), d), ra), Nat.add(Nat.add(N.nat_mul(m, qa), ra), d),
    Nat.add(N.nat_mul(m, qb), ra),
    Equal.trans(Nat, Nat.add(Nat.add(N.nat_mul(m, qa), d), ra), Nat.add(N.nat_mul(m, qa), Nat.add(d, ra)), Nat.add(Nat.add(N.nat_mul(m, qa), ra), d),
      N.nat_add_assoc(N.nat_mul(m, qa), d, ra),
      Equal.trans(Nat, Nat.add(N.nat_mul(m, qa), Nat.add(d, ra)), Nat.add(N.nat_mul(m, qa), Nat.add(ra, d)), Nat.add(Nat.add(N.nat_mul(m, qa), ra), d),
        Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(m, qa), t), Nat.add(d, ra), Nat.add(ra, d), N.nat_add_comm(d, ra)),
        Equal.sym(Nat, Nat.add(Nat.add(N.nat_mul(m, qa), ra), d), Nat.add(N.nat_mul(m, qa), Nat.add(ra, d)), N.nat_add_assoc(N.nat_mul(m, qa), ra, d)))),
    Equal.trans(Nat, Nat.add(Nat.add(N.nat_mul(m, qa), ra), d), b, Nat.add(N.nat_mul(m, qb), ra),
      Equal.trans(Nat, Nat.add(Nat.add(N.nat_mul(m, qa), ra), d), Nat.add(a, d), b,
        Equal.cong(Nat, Nat, t => Nat.add(t, d), Nat.add(N.nat_mul(m, qa), ra), a, mod_red_spec(m, a)), had),
      Equal.trans(Nat, b, Nat.add(N.nat_mul(m, qb), mod_red(m, b)), Nat.add(N.nat_mul(m, qb), ra),
        Equal.sym(Nat, Nat.add(N.nat_mul(m, qb), mod_red(m, b)), b, mod_red_spec(m, b)),
        Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(m, qb), t), mod_red(m, b), ra, Equal.sym(Nat, ra, mod_red(m, b), heq)))))
  N.div_sub_eq(m, N.nat_mul(m, qa), d, B.ExIntro{qa, {==}},
    B.ExIntro{qb, Equal.sym(Nat, Nat.add(N.nat_mul(m, qa), d), N.nat_mul(m, qb),
      N.nat_add_cancel_r(ra, Nat.add(N.nat_mul(m, qa), d), N.nat_mul(m, qb), hsum))})

def mod_eq_of_diff_div(+m: Nat, +a: Nat, +b: Nat, +d: Nat, hm: N.NatLe(1n, m),
  had: {Nat.add(a, d) == b : Nat}, hdiv: N.Divides(m, d)) -> ModEq(m, a, b):
  match hdiv:
    case B.ExIntro{+k, hk}:
      Equal.sym(Nat, mod_red(m, b), mod_red(m, a),
        Equal.trans(Nat, mod_red(m, b), mod_red(m, Nat.add(a, N.nat_mul(m, k))), mod_red(m, a),
          Equal.cong(Nat, Nat, t => mod_red(m, t), b, Nat.add(a, N.nat_mul(m, k)),
            Equal.trans(Nat, b, Nat.add(a, d), Nat.add(a, N.nat_mul(m, k)),
              Equal.sym(Nat, Nat.add(a, d), b, had),
              Equal.cong(Nat, Nat, t => Nat.add(a, t), d, N.nat_mul(m, k), Equal.sym(Nat, N.nat_mul(m, k), d, hk)))),
          mod_red_add_mul(m, a, k, hm)))

def mod_eq_of_div_mod.go(+d: Nat, +m: Nat, +a: Nat, +b: Nat, hd: N.NatLe(1n, d),
  hdm: N.Divides(d, m), heq: ModEq(m, a, b), cmp: B.POr<&2, &2, N.NatLe(a, b), N.NatLe(b, a)>) -> ModEq(d, a, b):
  match cmp:
    case B.OrL{B.ExIntro{+diff, +hdiff}}:
      mod_eq_of_diff_div(d, a, b, diff, hd, hdiff, N.div_trans(d, m, diff, hdm, mod_eq_diff_div(m, a, b, diff, hdiff, heq)))
    case B.OrR{B.ExIntro{+diff, +hdiff}}:
      mod_eq_sym(d, b, a,
        mod_eq_of_diff_div(d, b, a, diff, hd, hdiff, N.div_trans(d, m, diff, hdm, mod_eq_diff_div(m, b, a, diff, hdiff, mod_eq_sym(m, a, b, heq)))))

def mod_eq_of_div_mod(+d: Nat, +m: Nat, +a: Nat, +b: Nat, hd: N.NatLe(1n, d),
  hdm: N.Divides(d, m), heq: ModEq(m, a, b)) -> ModEq(d, a, b):
  mod_eq_of_div_mod.go(d, m, a, b, hd, hdm, heq, N.nat_le_total(a, b))

# Reduction inside addition and multiplication
def mod_red_add_red(+m: Nat, +a: Nat, +b: Nat, hm: N.NatLe(1n, m)) ->
  {mod_red(m, Nat.add(a, b)) == mod_red(m, Nat.add(mod_red(m, a), mod_red(m, b))) : Nat}:
  +qa = div_quot(m, a)
  +qb = div_quot(m, b)
  +ra = mod_red(m, a)
  +rb = mod_red(m, b)
  +heq = Equal.trans(Nat, Nat.add(a, b), Nat.add(Nat.add(N.nat_mul(m, qa), ra), Nat.add(N.nat_mul(m, qb), rb)),
    Nat.add(Nat.add(ra, rb), N.nat_mul(m, Nat.add(qa, qb))),
    Equal.trans(Nat, Nat.add(a, b), Nat.add(Nat.add(N.nat_mul(m, qa), ra), b),
      Nat.add(Nat.add(N.nat_mul(m, qa), ra), Nat.add(N.nat_mul(m, qb), rb)),
      Equal.cong(Nat, Nat, t => Nat.add(t, b), a, Nat.add(N.nat_mul(m, qa), ra), Equal.sym(Nat, Nat.add(N.nat_mul(m, qa), ra), a, mod_red_spec(m, a))),
      Equal.cong(Nat, Nat, t => Nat.add(Nat.add(N.nat_mul(m, qa), ra), t), b, Nat.add(N.nat_mul(m, qb), rb), Equal.sym(Nat, Nat.add(N.nat_mul(m, qb), rb), b, mod_red_spec(m, b)))),
    Equal.trans(Nat, Nat.add(Nat.add(N.nat_mul(m, qa), ra), Nat.add(N.nat_mul(m, qb), rb)),
      Nat.add(Nat.add(N.nat_mul(m, qa), N.nat_mul(m, qb)), Nat.add(ra, rb)),
      Nat.add(Nat.add(ra, rb), N.nat_mul(m, Nat.add(qa, qb))),
      nat_add_swap_mid(N.nat_mul(m, qa), ra, N.nat_mul(m, qb), rb),
      Equal.trans(Nat, Nat.add(Nat.add(N.nat_mul(m, qa), N.nat_mul(m, qb)), Nat.add(ra, rb)),
        Nat.add(Nat.add(ra, rb), Nat.add(N.nat_mul(m, qa), N.nat_mul(m, qb))),
        Nat.add(Nat.add(ra, rb), N.nat_mul(m, Nat.add(qa, qb))),
        N.nat_add_comm(Nat.add(N.nat_mul(m, qa), N.nat_mul(m, qb)), Nat.add(ra, rb)),
        Equal.cong(Nat, Nat, t => Nat.add(Nat.add(ra, rb), t), Nat.add(N.nat_mul(m, qa), N.nat_mul(m, qb)), N.nat_mul(m, Nat.add(qa, qb)),
          Equal.sym(Nat, N.nat_mul(m, Nat.add(qa, qb)), Nat.add(N.nat_mul(m, qa), N.nat_mul(m, qb)), N.nat_mul_add_l(m, qa, qb))))))
  Equal.trans(Nat, mod_red(m, Nat.add(a, b)), mod_red(m, Nat.add(Nat.add(ra, rb), N.nat_mul(m, Nat.add(qa, qb)))),
    mod_red(m, Nat.add(ra, rb)),
    Equal.cong(Nat, Nat, t => mod_red(m, t), Nat.add(a, b), Nat.add(Nat.add(ra, rb), N.nat_mul(m, Nat.add(qa, qb))), heq),
    mod_red_add_mul(m, Nat.add(ra, rb), Nat.add(qa, qb), hm))

def mod_red_mul_red(+m: Nat, +a: Nat, +b: Nat, hm: N.NatLe(1n, m)) ->
  {mod_red(m, N.nat_mul(a, b)) == mod_red(m, N.nat_mul(mod_red(m, a), mod_red(m, b))) : Nat}:
  +qa = div_quot(m, a)
  +qb = div_quot(m, b)
  +ra = mod_red(m, a)
  +rb = mod_red(m, b)
  +k = Nat.add(N.nat_mul(qa, b), N.nat_mul(ra, qb))
  +heq1 = Equal.trans(Nat, N.nat_mul(a, b), N.nat_mul(Nat.add(N.nat_mul(m, qa), ra), b),
    Nat.add(N.nat_mul(N.nat_mul(m, qa), b), N.nat_mul(ra, b)),
    Equal.cong(Nat, Nat, t => N.nat_mul(t, b), a, Nat.add(N.nat_mul(m, qa), ra),
      Equal.sym(Nat, Nat.add(N.nat_mul(m, qa), ra), a, mod_red_spec(m, a))),
    N.nat_mul_add_r(N.nat_mul(m, qa), ra, b))
  +heq2 = Equal.trans(Nat, N.nat_mul(ra, b), N.nat_mul(ra, Nat.add(N.nat_mul(m, qb), rb)),
    Nat.add(N.nat_mul(m, N.nat_mul(ra, qb)), N.nat_mul(ra, rb)),
    Equal.cong(Nat, Nat, t => N.nat_mul(ra, t), b, Nat.add(N.nat_mul(m, qb), rb),
      Equal.sym(Nat, Nat.add(N.nat_mul(m, qb), rb), b, mod_red_spec(m, b))),
    Equal.trans(Nat, N.nat_mul(ra, Nat.add(N.nat_mul(m, qb), rb)),
      Nat.add(N.nat_mul(ra, N.nat_mul(m, qb)), N.nat_mul(ra, rb)),
      Nat.add(N.nat_mul(m, N.nat_mul(ra, qb)), N.nat_mul(ra, rb)),
      N.nat_mul_add_l(ra, N.nat_mul(m, qb), rb),
      Equal.cong(Nat, Nat, t => Nat.add(t, N.nat_mul(ra, rb)), N.nat_mul(ra, N.nat_mul(m, qb)), N.nat_mul(m, N.nat_mul(ra, qb)),
        Equal.trans(Nat, N.nat_mul(ra, N.nat_mul(m, qb)), N.nat_mul(N.nat_mul(ra, m), qb), N.nat_mul(m, N.nat_mul(ra, qb)),
          Equal.sym(Nat, N.nat_mul(N.nat_mul(ra, m), qb), N.nat_mul(ra, N.nat_mul(m, qb)), N.nat_mul_assoc(ra, m, qb)),
          Equal.trans(Nat, N.nat_mul(N.nat_mul(ra, m), qb), N.nat_mul(N.nat_mul(m, ra), qb), N.nat_mul(m, N.nat_mul(ra, qb)),
            Equal.cong(Nat, Nat, t => N.nat_mul(t, qb), N.nat_mul(ra, m), N.nat_mul(m, ra), N.nat_mul_comm(ra, m)),
            N.nat_mul_assoc(m, ra, qb))))))
  +heq = Equal.trans(Nat, N.nat_mul(a, b),
    Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), Nat.add(N.nat_mul(m, N.nat_mul(ra, qb)), N.nat_mul(ra, rb))),
    Nat.add(N.nat_mul(ra, rb), N.nat_mul(m, k)),
    Equal.trans(Nat, N.nat_mul(a, b), Nat.add(N.nat_mul(N.nat_mul(m, qa), b), N.nat_mul(ra, b)),
      Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), Nat.add(N.nat_mul(m, N.nat_mul(ra, qb)), N.nat_mul(ra, rb))),
      heq1,
      Equal.trans(Nat, Nat.add(N.nat_mul(N.nat_mul(m, qa), b), N.nat_mul(ra, b)),
        Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), N.nat_mul(ra, b)),
        Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), Nat.add(N.nat_mul(m, N.nat_mul(ra, qb)), N.nat_mul(ra, rb))),
        Equal.cong(Nat, Nat, t => Nat.add(t, N.nat_mul(ra, b)), N.nat_mul(N.nat_mul(m, qa), b), N.nat_mul(m, N.nat_mul(qa, b)), N.nat_mul_assoc(m, qa, b)),
        Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), t), N.nat_mul(ra, b), Nat.add(N.nat_mul(m, N.nat_mul(ra, qb)), N.nat_mul(ra, rb)), heq2))),
    Equal.trans(Nat, Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), Nat.add(N.nat_mul(m, N.nat_mul(ra, qb)), N.nat_mul(ra, rb))),
      Nat.add(N.nat_mul(m, k), N.nat_mul(ra, rb)),
      Nat.add(N.nat_mul(ra, rb), N.nat_mul(m, k)),
      Equal.trans(Nat, Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), Nat.add(N.nat_mul(m, N.nat_mul(ra, qb)), N.nat_mul(ra, rb))),
        Nat.add(Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), N.nat_mul(m, N.nat_mul(ra, qb))), N.nat_mul(ra, rb)),
        Nat.add(N.nat_mul(m, k), N.nat_mul(ra, rb)),
        Equal.sym(Nat, Nat.add(Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), N.nat_mul(m, N.nat_mul(ra, qb))), N.nat_mul(ra, rb)),
          Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), Nat.add(N.nat_mul(m, N.nat_mul(ra, qb)), N.nat_mul(ra, rb))),
          N.nat_add_assoc(N.nat_mul(m, N.nat_mul(qa, b)), N.nat_mul(m, N.nat_mul(ra, qb)), N.nat_mul(ra, rb))),
        Equal.cong(Nat, Nat, t => Nat.add(t, N.nat_mul(ra, rb)),
          Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), N.nat_mul(m, N.nat_mul(ra, qb))), N.nat_mul(m, k),
          Equal.sym(Nat, N.nat_mul(m, k), Nat.add(N.nat_mul(m, N.nat_mul(qa, b)), N.nat_mul(m, N.nat_mul(ra, qb))),
            N.nat_mul_add_l(m, N.nat_mul(qa, b), N.nat_mul(ra, qb))))),
      N.nat_add_comm(N.nat_mul(m, k), N.nat_mul(ra, rb))))
  Equal.trans(Nat, mod_red(m, N.nat_mul(a, b)), mod_red(m, Nat.add(N.nat_mul(ra, rb), N.nat_mul(m, k))),
    mod_red(m, N.nat_mul(ra, rb)),
    Equal.cong(Nat, Nat, t => mod_red(m, t), N.nat_mul(a, b), Nat.add(N.nat_mul(ra, rb), N.nat_mul(m, k)), heq),
    mod_red_add_mul(m, N.nat_mul(ra, rb), k, hm))

# Modular arithmetic operations
def mod_neg(+m: Nat, +a: Nat) -> Nat:
  mod_red(m, nat_sub(m, mod_red(m, a)))

def mod_add(+m: Nat, +a: Nat, +b: Nat) -> Nat:
  mod_red(m, Nat.add(a, b))

def mod_sub(+m: Nat, +a: Nat, +b: Nat) -> Nat:
  mod_red(m, Nat.add(a, mod_neg(m, b)))

def mod_mul(+m: Nat, +a: Nat, +b: Nat) -> Nat:
  mod_red(m, N.nat_mul(a, b))

def mod_pow(+m: Nat, +a: Nat, +e: Nat) -> Nat:
  match e:
    case 0n: mod_red(m, 1n)
    case 1n+e1: mod_mul(m, a, mod_pow(m, a, e1))

def mod_neg_lt(+m: Nat, +a: Nat, hm: N.NatLe(1n, m)) -> N.NatLt(mod_neg(m, a), m):
  mod_red_lt(m, nat_sub(m, mod_red(m, a)), hm)

def mod_add_lt(+m: Nat, +a: Nat, +b: Nat, hm: N.NatLe(1n, m)) -> N.NatLt(mod_add(m, a, b), m):
  mod_red_lt(m, Nat.add(a, b), hm)

def mod_sub_lt(+m: Nat, +a: Nat, +b: Nat, hm: N.NatLe(1n, m)) -> N.NatLt(mod_sub(m, a, b), m):
  mod_red_lt(m, Nat.add(a, mod_neg(m, b)), hm)

def mod_mul_lt(+m: Nat, +a: Nat, +b: Nat, hm: N.NatLe(1n, m)) -> N.NatLt(mod_mul(m, a, b), m):
  mod_red_lt(m, N.nat_mul(a, b), hm)

def mod_pow_lt(+m: Nat, +a: Nat, +e: Nat, hm: N.NatLe(1n, m)) -> N.NatLt(mod_pow(m, a, e), m):
  match e:
    case 0n: mod_red_lt(m, 1n, hm)
    case 1n+e1: mod_mul_lt(m, a, mod_pow(m, a, e1), hm)

# Congruence laws
def mod_add_congr(+m: Nat, +a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, +hm: N.NatLe(1n, m),
  ha: ModEq(m, a1, a2), hb: ModEq(m, b1, b2)) -> ModEq(m, Nat.add(a1, b1), Nat.add(a2, b2)):
  Equal.trans(Nat, mod_red(m, Nat.add(a1, b1)), mod_red(m, Nat.add(mod_red(m, a1), mod_red(m, b1))), mod_red(m, Nat.add(a2, b2)),
    mod_red_add_red(m, a1, b1, hm),
    Equal.trans(Nat, mod_red(m, Nat.add(mod_red(m, a1), mod_red(m, b1))), mod_red(m, Nat.add(mod_red(m, a2), mod_red(m, b2))), mod_red(m, Nat.add(a2, b2)),
      Equal.trans(Nat, mod_red(m, Nat.add(mod_red(m, a1), mod_red(m, b1))), mod_red(m, Nat.add(mod_red(m, a2), mod_red(m, b1))),
        mod_red(m, Nat.add(mod_red(m, a2), mod_red(m, b2))),
        Equal.cong(Nat, Nat, t => mod_red(m, Nat.add(t, mod_red(m, b1))), mod_red(m, a1), mod_red(m, a2), ha),
        Equal.cong(Nat, Nat, t => mod_red(m, Nat.add(mod_red(m, a2), t)), mod_red(m, b1), mod_red(m, b2), hb)),
      Equal.sym(Nat, mod_red(m, Nat.add(a2, b2)), mod_red(m, Nat.add(mod_red(m, a2), mod_red(m, b2))), mod_red_add_red(m, a2, b2, hm))))

def mod_mul_congr(+m: Nat, +a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, +hm: N.NatLe(1n, m),
  ha: ModEq(m, a1, a2), hb: ModEq(m, b1, b2)) -> ModEq(m, N.nat_mul(a1, b1), N.nat_mul(a2, b2)):
  Equal.trans(Nat, mod_red(m, N.nat_mul(a1, b1)), mod_red(m, N.nat_mul(mod_red(m, a1), mod_red(m, b1))), mod_red(m, N.nat_mul(a2, b2)),
    mod_red_mul_red(m, a1, b1, hm),
    Equal.trans(Nat, mod_red(m, N.nat_mul(mod_red(m, a1), mod_red(m, b1))), mod_red(m, N.nat_mul(mod_red(m, a2), mod_red(m, b2))), mod_red(m, N.nat_mul(a2, b2)),
      Equal.trans(Nat, mod_red(m, N.nat_mul(mod_red(m, a1), mod_red(m, b1))), mod_red(m, N.nat_mul(mod_red(m, a2), mod_red(m, b1))),
        mod_red(m, N.nat_mul(mod_red(m, a2), mod_red(m, b2))),
        Equal.cong(Nat, Nat, t => mod_red(m, N.nat_mul(t, mod_red(m, b1))), mod_red(m, a1), mod_red(m, a2), ha),
        Equal.cong(Nat, Nat, t => mod_red(m, N.nat_mul(mod_red(m, a2), t)), mod_red(m, b1), mod_red(m, b2), hb)),
      Equal.sym(Nat, mod_red(m, N.nat_mul(a2, b2)), mod_red(m, N.nat_mul(mod_red(m, a2), mod_red(m, b2))), mod_red_mul_red(m, a2, b2, hm))))

def mod_neg_congr(+m: Nat, +a1: Nat, +a2: Nat, ha: ModEq(m, a1, a2)) -> {mod_neg(m, a1) == mod_neg(m, a2) : Nat}:
  Equal.cong(Nat, Nat, t => mod_red(m, nat_sub(m, t)), mod_red(m, a1), mod_red(m, a2), ha)

def mod_neg_mod_eq(+m: Nat, +a1: Nat, +a2: Nat, ha: ModEq(m, a1, a2)) -> ModEq(m, mod_neg(m, a1), mod_neg(m, a2)):
  mod_eq_of_eq(m, mod_neg(m, a1), mod_neg(m, a2), mod_neg_congr(m, a1, a2, ha))

def mod_add_op_congr(+m: Nat, +a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, +hm: N.NatLe(1n, m),
  ha: ModEq(m, a1, a2), hb: ModEq(m, b1, b2)) -> ModEq(m, mod_add(m, a1, b1), mod_add(m, a2, b2)):
  mod_eq_of_eq(m, mod_add(m, a1, b1), mod_add(m, a2, b2), mod_add_congr(m, a1, a2, b1, b2, hm, ha, hb))

def mod_sub_congr(+m: Nat, +a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, +hm: N.NatLe(1n, m),
  ha: ModEq(m, a1, a2), hb: ModEq(m, b1, b2)) -> {mod_sub(m, a1, b1) == mod_sub(m, a2, b2) : Nat}:
  mod_add_congr(m, a1, a2, mod_neg(m, b1), mod_neg(m, b2), hm, ha, mod_neg_mod_eq(m, b1, b2, hb))

def mod_sub_op_congr(+m: Nat, +a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, +hm: N.NatLe(1n, m),
  ha: ModEq(m, a1, a2), hb: ModEq(m, b1, b2)) -> ModEq(m, mod_sub(m, a1, b1), mod_sub(m, a2, b2)):
  mod_eq_of_eq(m, mod_sub(m, a1, b1), mod_sub(m, a2, b2), mod_sub_congr(m, a1, a2, b1, b2, hm, ha, hb))

def mod_mul_op_congr(+m: Nat, +a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, +hm: N.NatLe(1n, m),
  ha: ModEq(m, a1, a2), hb: ModEq(m, b1, b2)) -> ModEq(m, mod_mul(m, a1, b1), mod_mul(m, a2, b2)):
  mod_eq_of_eq(m, mod_mul(m, a1, b1), mod_mul(m, a2, b2), mod_mul_congr(m, a1, a2, b1, b2, hm, ha, hb))

def mod_pow_congr(+m: Nat, +a1: Nat, +a2: Nat, +e: Nat, +hm: N.NatLe(1n, m), +ha: ModEq(m, a1, a2)) ->
  {mod_pow(m, a1, e) == mod_pow(m, a2, e) : Nat}:
  match e:
    case 0n: {==}
    case 1n+e1:
      mod_mul_congr(m, a1, a2, mod_pow(m, a1, e1), mod_pow(m, a2, e1), hm, ha,
        mod_eq_of_eq(m, mod_pow(m, a1, e1), mod_pow(m, a2, e1), mod_pow_congr(m, a1, a2, e1, hm, ha)))

# Commutative ring laws mod `m`
def mod_add_neg_r(+m: Nat, +a: Nat, +hm: N.NatLe(1n, m)) -> ModEq(m, Nat.add(a, mod_neg(m, a)), 0n):
  +ra = mod_red(m, a)
  +hle = N.nat_le_of_lt(ra, m, mod_red_lt(m, a, hm))
  +hsum = nat_add_sub_of_le(m, ra, hle)
  mod_eq_trans(m, Nat.add(a, mod_neg(m, a)), Nat.add(ra, nat_sub(m, ra)), 0n,
    mod_add_congr(m, a, ra, mod_neg(m, a), nat_sub(m, ra), hm,
      Equal.sym(Nat, mod_red(m, ra), ra, mod_red_idem(m, a, hm)),
      mod_red_idem(m, nat_sub(m, ra), hm)),
    Equal.trans(Nat, mod_red(m, Nat.add(ra, nat_sub(m, ra))), 0n, mod_red(m, 0n),
      Equal.trans(Nat, mod_red(m, Nat.add(ra, nat_sub(m, ra))), mod_red(m, m), 0n,
        Equal.cong(Nat, Nat, t => mod_red(m, t), Nat.add(ra, nat_sub(m, ra)), m, hsum),
        mod_red_self(m, hm)),
      Equal.sym(Nat, mod_red(m, 0n), 0n, mod_red_zero(m))))

def mod_add_neg_l(+m: Nat, +a: Nat, hm: N.NatLe(1n, m)) -> ModEq(m, Nat.add(mod_neg(m, a), a), 0n):
  mod_eq_trans(m, Nat.add(mod_neg(m, a), a), Nat.add(a, mod_neg(m, a)), 0n,
    mod_eq_of_eq(m, Nat.add(mod_neg(m, a), a), Nat.add(a, mod_neg(m, a)), N.nat_add_comm(mod_neg(m, a), a)),
    mod_add_neg_r(m, a, hm))

def mod_add_comm(+m: Nat, +a: Nat, +b: Nat) -> ModEq(m, Nat.add(a, b), Nat.add(b, a)):
  mod_eq_of_eq(m, Nat.add(a, b), Nat.add(b, a), N.nat_add_comm(a, b))

def mod_add_assoc(+m: Nat, +a: Nat, +b: Nat, +c: Nat) -> ModEq(m, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c))):
  mod_eq_of_eq(m, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), N.nat_add_assoc(a, b, c))

def mod_add_zero_l(+m: Nat, +a: Nat) -> ModEq(m, Nat.add(0n, a), a): {==}

def mod_add_zero_r(+m: Nat, +a: Nat) -> ModEq(m, Nat.add(a, 0n), a):
  mod_eq_of_eq(m, Nat.add(a, 0n), a, N.nat_add_zero_r(a))

def mod_mul_comm(+m: Nat, +a: Nat, +b: Nat) -> ModEq(m, N.nat_mul(a, b), N.nat_mul(b, a)):
  mod_eq_of_eq(m, N.nat_mul(a, b), N.nat_mul(b, a), N.nat_mul_comm(a, b))

def mod_mul_assoc(+m: Nat, +a: Nat, +b: Nat, +c: Nat) -> ModEq(m, N.nat_mul(N.nat_mul(a, b), c), N.nat_mul(a, N.nat_mul(b, c))):
  mod_eq_of_eq(m, N.nat_mul(N.nat_mul(a, b), c), N.nat_mul(a, N.nat_mul(b, c)), N.nat_mul_assoc(a, b, c))

def mod_mul_one_l(+m: Nat, +a: Nat) -> ModEq(m, N.nat_mul(1n, a), a):
  mod_eq_of_eq(m, N.nat_mul(1n, a), a, N.nat_add_zero_r(a))

def mod_mul_one_r(+m: Nat, +a: Nat) -> ModEq(m, N.nat_mul(a, 1n), a):
  mod_eq_of_eq(m, N.nat_mul(a, 1n), a, N.nat_mul_one_r(a))

def mod_mul_zero_l(+m: Nat, +a: Nat) -> ModEq(m, N.nat_mul(0n, a), 0n): {==}

def mod_mul_zero_r(+m: Nat, +a: Nat) -> ModEq(m, N.nat_mul(a, 0n), 0n):
  mod_eq_of_eq(m, N.nat_mul(a, 0n), 0n, N.nat_mul_zero_r(a))

def mod_mul_add_l(+m: Nat, +a: Nat, +b: Nat, +c: Nat) ->
  ModEq(m, N.nat_mul(a, Nat.add(b, c)), Nat.add(N.nat_mul(a, b), N.nat_mul(a, c))):
  mod_eq_of_eq(m, N.nat_mul(a, Nat.add(b, c)), Nat.add(N.nat_mul(a, b), N.nat_mul(a, c)), N.nat_mul_add_l(a, b, c))

def mod_mul_add_r(+m: Nat, +a: Nat, +b: Nat, +c: Nat) ->
  ModEq(m, N.nat_mul(Nat.add(a, b), c), Nat.add(N.nat_mul(a, c), N.nat_mul(b, c))):
  mod_eq_of_eq(m, N.nat_mul(Nat.add(a, b), c), Nat.add(N.nat_mul(a, c), N.nat_mul(b, c)), N.nat_mul_add_r(a, b, c))

def mod_add_cancel_l(+m: Nat, +k: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m),
  h: ModEq(m, Nat.add(k, a), Nat.add(k, b))) -> ModEq(m, a, b):
  +nk = mod_neg(m, k)
  +h1 = mod_add_congr(m, nk, nk, Nat.add(k, a), Nat.add(k, b), hm, mod_eq_refl(m, nk), h)
  +hl = mod_eq_trans(m, a, Nat.add(0n, a), Nat.add(nk, Nat.add(k, a)),
    {==},
    mod_eq_trans(m, Nat.add(0n, a), Nat.add(Nat.add(nk, k), a), Nat.add(nk, Nat.add(k, a)),
      mod_add_congr(m, 0n, Nat.add(nk, k), a, a, hm, mod_eq_sym(m, Nat.add(nk, k), 0n, mod_add_neg_l(m, k, hm)), mod_eq_refl(m, a)),
      mod_add_assoc(m, nk, k, a)))
  +hr = mod_eq_trans(m, Nat.add(nk, Nat.add(k, b)), Nat.add(Nat.add(nk, k), b), b,
    mod_eq_sym(m, Nat.add(Nat.add(nk, k), b), Nat.add(nk, Nat.add(k, b)), mod_add_assoc(m, nk, k, b)),
    mod_eq_trans(m, Nat.add(Nat.add(nk, k), b), Nat.add(0n, b), b,
      mod_add_congr(m, Nat.add(nk, k), 0n, b, b, hm, mod_add_neg_l(m, k, hm), mod_eq_refl(m, b)),
      {==}))
  mod_eq_trans(m, a, Nat.add(nk, Nat.add(k, a)), b, hl,
    mod_eq_trans(m, Nat.add(nk, Nat.add(k, a)), Nat.add(nk, Nat.add(k, b)), b, h1, hr))

def mod_add_cancel_r(+m: Nat, +k: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m),
  h: ModEq(m, Nat.add(a, k), Nat.add(b, k))) -> ModEq(m, a, b):
  mod_add_cancel_l(m, k, a, b, hm,
    mod_eq_trans(m, Nat.add(k, a), Nat.add(a, k), Nat.add(k, b),
      mod_add_comm(m, k, a),
      mod_eq_trans(m, Nat.add(a, k), Nat.add(b, k), Nat.add(k, b), h, mod_add_comm(m, b, k))))

def mod_sub_add_cancel(+m: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m)) ->
  ModEq(m, Nat.add(mod_sub(m, a, b), b), a):
  mod_eq_trans(m, Nat.add(mod_sub(m, a, b), b), Nat.add(Nat.add(a, mod_neg(m, b)), b), a,
    mod_add_congr(m, mod_sub(m, a, b), Nat.add(a, mod_neg(m, b)), b, b, hm,
      mod_red_idem(m, Nat.add(a, mod_neg(m, b)), hm), mod_eq_refl(m, b)),
    mod_eq_trans(m, Nat.add(Nat.add(a, mod_neg(m, b)), b), Nat.add(a, Nat.add(mod_neg(m, b), b)), a,
      mod_add_assoc(m, a, mod_neg(m, b), b),
      mod_eq_trans(m, Nat.add(a, Nat.add(mod_neg(m, b), b)), Nat.add(a, 0n), a,
        mod_add_congr(m, a, a, Nat.add(mod_neg(m, b), b), 0n, hm, mod_eq_refl(m, a), mod_add_neg_l(m, b, hm)),
        mod_add_zero_r(m, a))))

def mod_add_sub_cancel(+m: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m)) ->
  ModEq(m, mod_sub(m, Nat.add(a, b), b), a):
  mod_add_cancel_r(m, b, mod_sub(m, Nat.add(a, b), b), a, hm, mod_sub_add_cancel(m, Nat.add(a, b), b, hm))

def mod_sub_eq_zero_imp_eq(+m: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m), h: ModEq(m, mod_sub(m, a, b), 0n)) ->
  ModEq(m, a, b):
  mod_eq_trans(m, a, Nat.add(mod_sub(m, a, b), b), b,
    mod_eq_sym(m, Nat.add(mod_sub(m, a, b), b), a, mod_sub_add_cancel(m, a, b, hm)),
    mod_eq_trans(m, Nat.add(mod_sub(m, a, b), b), Nat.add(0n, b), b,
      mod_add_congr(m, mod_sub(m, a, b), 0n, b, b, hm, h, mod_eq_refl(m, b)), {==}))

def mod_eq_imp_sub_zero(+m: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m), h: ModEq(m, a, b)) ->
  ModEq(m, mod_sub(m, a, b), 0n):
  mod_add_cancel_r(m, b, mod_sub(m, a, b), 0n, hm,
    mod_eq_trans(m, Nat.add(mod_sub(m, a, b), b), a, Nat.add(0n, b),
      mod_sub_add_cancel(m, a, b, hm), h))

def mod_neg_unique(+m: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m), h: ModEq(m, Nat.add(a, b), 0n)) ->
  ModEq(m, b, mod_neg(m, a)):
  mod_add_cancel_l(m, a, b, mod_neg(m, a), hm,
    mod_eq_trans(m, Nat.add(a, b), 0n, Nat.add(a, mod_neg(m, a)), h, mod_eq_sym(m, Nat.add(a, mod_neg(m, a)), 0n, mod_add_neg_r(m, a, hm))))

def mod_neg_neg(+m: Nat, +a: Nat, +hm: N.NatLe(1n, m)) -> ModEq(m, mod_neg(m, mod_neg(m, a)), a):
  mod_eq_sym(m, a, mod_neg(m, mod_neg(m, a)), mod_neg_unique(m, mod_neg(m, a), a, hm, mod_add_neg_l(m, a, hm)))

def mod_mul_neg_r(+m: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m)) ->
  ModEq(m, N.nat_mul(a, mod_neg(m, b)), mod_neg(m, N.nat_mul(a, b))):
  mod_neg_unique(m, N.nat_mul(a, b), N.nat_mul(a, mod_neg(m, b)), hm,
    mod_eq_trans(m, Nat.add(N.nat_mul(a, b), N.nat_mul(a, mod_neg(m, b))), N.nat_mul(a, Nat.add(b, mod_neg(m, b))), 0n,
      mod_eq_sym(m, N.nat_mul(a, Nat.add(b, mod_neg(m, b))), Nat.add(N.nat_mul(a, b), N.nat_mul(a, mod_neg(m, b))),
        mod_mul_add_l(m, a, b, mod_neg(m, b))),
      mod_eq_trans(m, N.nat_mul(a, Nat.add(b, mod_neg(m, b))), N.nat_mul(a, 0n), 0n,
        mod_mul_congr(m, a, a, Nat.add(b, mod_neg(m, b)), 0n, hm, mod_eq_refl(m, a), mod_add_neg_r(m, b, hm)),
        mod_mul_zero_r(m, a))))

def mod_mul_neg_l(+m: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m)) ->
  ModEq(m, N.nat_mul(mod_neg(m, a), b), mod_neg(m, N.nat_mul(a, b))):
  mod_eq_trans(m, N.nat_mul(mod_neg(m, a), b), N.nat_mul(b, mod_neg(m, a)), mod_neg(m, N.nat_mul(a, b)),
    mod_mul_comm(m, mod_neg(m, a), b),
    mod_eq_trans(m, N.nat_mul(b, mod_neg(m, a)), mod_neg(m, N.nat_mul(b, a)), mod_neg(m, N.nat_mul(a, b)),
      mod_mul_neg_r(m, b, a, hm), mod_neg_mod_eq(m, N.nat_mul(b, a), N.nat_mul(a, b), mod_mul_comm(m, b, a))))

def mod_mul_neg_neg(+m: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m)) ->
  ModEq(m, N.nat_mul(mod_neg(m, a), mod_neg(m, b)), N.nat_mul(a, b)):
  mod_eq_trans(m, N.nat_mul(mod_neg(m, a), mod_neg(m, b)), mod_neg(m, N.nat_mul(a, mod_neg(m, b))), N.nat_mul(a, b),
    mod_mul_neg_l(m, a, mod_neg(m, b), hm),
    mod_eq_trans(m, mod_neg(m, N.nat_mul(a, mod_neg(m, b))), mod_neg(m, mod_neg(m, N.nat_mul(a, b))), N.nat_mul(a, b),
      mod_neg_mod_eq(m, N.nat_mul(a, mod_neg(m, b)), mod_neg(m, N.nat_mul(a, b)), mod_mul_neg_r(m, a, b, hm)),
      mod_neg_neg(m, N.nat_mul(a, b), hm)))

def mod_pow_add(+m: Nat, +a: Nat, +e1: Nat, +e2: Nat, +hm: N.NatLe(1n, m)) ->
  ModEq(m, mod_pow(m, a, Nat.add(e1, e2)), N.nat_mul(mod_pow(m, a, e1), mod_pow(m, a, e2))):
  match e1:
    case 0n:
      mod_eq_sym(m, N.nat_mul(mod_red(m, 1n), mod_pow(m, a, e2)), mod_pow(m, a, e2),
        mod_eq_trans(m, N.nat_mul(mod_red(m, 1n), mod_pow(m, a, e2)), N.nat_mul(1n, mod_pow(m, a, e2)), mod_pow(m, a, e2),
          mod_mul_congr(m, mod_red(m, 1n), 1n, mod_pow(m, a, e2), mod_pow(m, a, e2), hm, mod_red_idem(m, 1n, hm), mod_eq_refl(m, mod_pow(m, a, e2))),
          mod_mul_one_l(m, mod_pow(m, a, e2))))
    case 1n+k:
      +ih = mod_pow_add(m, a, k, e2, hm)
      mod_eq_trans(m, mod_mul(m, a, mod_pow(m, a, Nat.add(k, e2))), N.nat_mul(a, mod_pow(m, a, Nat.add(k, e2))),
        N.nat_mul(mod_mul(m, a, mod_pow(m, a, k)), mod_pow(m, a, e2)),
        mod_red_idem(m, N.nat_mul(a, mod_pow(m, a, Nat.add(k, e2))), hm),
        mod_eq_trans(m, N.nat_mul(a, mod_pow(m, a, Nat.add(k, e2))), N.nat_mul(a, N.nat_mul(mod_pow(m, a, k), mod_pow(m, a, e2))),
          N.nat_mul(mod_mul(m, a, mod_pow(m, a, k)), mod_pow(m, a, e2)),
          mod_mul_congr(m, a, a, mod_pow(m, a, Nat.add(k, e2)), N.nat_mul(mod_pow(m, a, k), mod_pow(m, a, e2)), hm, mod_eq_refl(m, a), ih),
          mod_eq_trans(m, N.nat_mul(a, N.nat_mul(mod_pow(m, a, k), mod_pow(m, a, e2))),
            N.nat_mul(N.nat_mul(a, mod_pow(m, a, k)), mod_pow(m, a, e2)),
            N.nat_mul(mod_mul(m, a, mod_pow(m, a, k)), mod_pow(m, a, e2)),
            mod_eq_sym(m, N.nat_mul(N.nat_mul(a, mod_pow(m, a, k)), mod_pow(m, a, e2)),
              N.nat_mul(a, N.nat_mul(mod_pow(m, a, k), mod_pow(m, a, e2))), mod_mul_assoc(m, a, mod_pow(m, a, k), mod_pow(m, a, e2))),
            mod_mul_congr(m, N.nat_mul(a, mod_pow(m, a, k)), mod_mul(m, a, mod_pow(m, a, k)),
              mod_pow(m, a, e2), mod_pow(m, a, e2), hm,
              mod_eq_sym(m, mod_mul(m, a, mod_pow(m, a, k)), N.nat_mul(a, mod_pow(m, a, k)), mod_red_idem(m, N.nat_mul(a, mod_pow(m, a, k)), hm)),
              mod_eq_refl(m, mod_pow(m, a, e2))))))

# ----------------------------------------------------------------------------
# 1b. Units (`IsUnitMod`), Bezout Modular Inverse (`mod_inv`), Closure & Cancel
# ----------------------------------------------------------------------------

def bg_gcd(-a: Nat, -b: Nat, bg: N.BezoutGcd<a, b>) -> Nat:
  match bg:
    case N.BG{g, _, _, _, _, _, _, _}: g

def nat_gcd(+a: Nat, +b: Nat) -> Nat:
  bg_gcd(a, b, N.gcd_bezout(a, b))

def IsUnitMod(m: Nat, a: Nat) -> Data:
  {nat_gcd(a, m) == 1n : Nat}

def is_unit_mod_bool(+m: Nat, +a: Nat) -> Bool:
  nat_eq_bool(nat_gcd(a, m), 1n)

def is_unit_mod_bool_sound(+m: Nat, +a: Nat, h: {is_unit_mod_bool(m, a) == True{} : Bool}) -> IsUnitMod(m, a):
  nat_eq_bool_sound(nat_gcd(a, m), 1n, h)

def is_unit_mod_bool_complete(+m: Nat, +a: Nat, h: IsUnitMod(m, a)) -> {is_unit_mod_bool(m, a) == True{} : Bool}:
  nat_eq_bool_complete(nat_gcd(a, m), 1n, h)

def gcd_div_l.go(+a: Nat, +b: Nat, bg: N.BezoutGcd<a, b>) -> N.Divides(bg_gcd(a, b, bg), a):
  match bg:
    case N.BG{_, ka, _, hka, _, _, _, _}: B.ExIntro{ka, hka}

def gcd_div_r.go(+a: Nat, +b: Nat, bg: N.BezoutGcd<a, b>) -> N.Divides(bg_gcd(a, b, bg), b):
  match bg:
    case N.BG{_, _, kb, _, hkb, _, _, _}: B.ExIntro{kb, hkb}

def gcd_div_l(+a: Nat, +b: Nat) -> N.Divides(nat_gcd(a, b), a):
  gcd_div_l.go(a, b, N.gcd_bezout(a, b))

def gcd_div_r(+a: Nat, +b: Nat) -> N.Divides(nat_gcd(a, b), b):
  gcd_div_r.go(a, b, N.gcd_bezout(a, b))

def gcd_eq_one_of_bezout(+a: Nat, +b: Nat, hcop: N.IsBezoutCoprime(a, b)) -> {nat_gcd(a, b) == 1n : Nat}:
  match hcop:
    case B.ExIntro{+u, B.ExIntro{+v, hbez}}:
      match hbez:
        case B.OrL{hl}:
          +g = nat_gcd(a, b)
          +hga = gcd_div_l(a, b)
          +hgb = gcd_div_r(a, b)
          +hd1 = N.div_sub_eq(g, N.nat_mul(v, b), 1n, N.div_mul_l(g, v, b, hgb),
            N.div_rew_r(g, N.nat_mul(u, a), Nat.add(N.nat_mul(v, b), 1n),
              Equal.trans(Nat, N.nat_mul(u, a), 1n+N.nat_mul(v, b), Nat.add(N.nat_mul(v, b), 1n),
                hl, N.nat_add_comm(1n, N.nat_mul(v, b))),
              N.div_mul_l(g, u, a, hga)))
          N.div_one_eq_one(g, hd1)
        case B.OrR{hr}:
          +g = nat_gcd(a, b)
          +hga = gcd_div_l(a, b)
          +hgb = gcd_div_r(a, b)
          +hd1 = N.div_sub_eq(g, N.nat_mul(u, a), 1n, N.div_mul_l(g, u, a, hga),
            N.div_rew_r(g, N.nat_mul(v, b), Nat.add(N.nat_mul(u, a), 1n),
              Equal.trans(Nat, N.nat_mul(v, b), 1n+N.nat_mul(u, a), Nat.add(N.nat_mul(u, a), 1n),
                hr, N.nat_add_comm(1n, N.nat_mul(u, a))),
              N.div_mul_l(g, v, b, hgb)))
          N.div_one_eq_one(g, hd1)

def bezout_of_gcd_eq_one.go(+a: Nat, +b: Nat, bg: N.BezoutGcd<a, b>, h: {bg_gcd(a, b, bg) == 1n : Nat}) ->
  N.IsBezoutCoprime(a, b):
  match bg h:
    case N.BG{+g, _, _, _, _, +u, +v, hbez} hg1:
      B.ExIntro{u, B.ExIntro{v, N.bezout_rew_g(a, b, u, v, g, hg1, hbez)}}

def bezout_of_gcd_eq_one(+a: Nat, +b: Nat, h: {nat_gcd(a, b) == 1n : Nat}) -> N.IsBezoutCoprime(a, b):
  bezout_of_gcd_eq_one.go(a, b, N.gcd_bezout(a, b), h)

def bezout_coprime_sym(+a: Nat, +b: Nat, h: N.IsBezoutCoprime(a, b)) -> N.IsBezoutCoprime(b, a):
  match h:
    case B.ExIntro{+u, B.ExIntro{+v, B.OrL{hl}}}: B.ExIntro{v, B.ExIntro{u, B.OrR{hl}}}
    case B.ExIntro{+u, B.ExIntro{+v, B.OrR{hr}}}: B.ExIntro{v, B.ExIntro{u, B.OrL{hr}}}

# Constructive modular inverse built directly from `N.gcd_bezout(a, m)`
def mod_inv.of_bg(+m: Nat, -a: Nat, bg: N.BezoutGcd<a, m>) -> Nat:
  match bg:
    case N.BG{_, _, _, _, _, u, _, hbez}:
      match hbez:
        case B.OrL{_}: mod_red(m, u)
        case B.OrR{_}: mod_neg(m, u)

def mod_inv(+m: Nat, +a: Nat) -> Nat:
  mod_inv.of_bg(m, a, N.gcd_bezout(a, m))

def mod_inv_lt.go(+m: Nat, -a: Nat, hm: N.NatLe(1n, m), bg: N.BezoutGcd<a, m>) -> N.NatLt(mod_inv.of_bg(m, a, bg), m):
  match bg:
    case N.BG{_, _, _, _, _, +u, _, hbez}:
      match hbez:
        case B.OrL{_}: mod_red_lt(m, u, hm)
        case B.OrR{_}: mod_neg_lt(m, u, hm)

def mod_inv_lt(+m: Nat, +a: Nat, hm: N.NatLe(1n, m)) -> N.NatLt(mod_inv(m, a), m):
  mod_inv_lt.go(m, a, hm, N.gcd_bezout(a, m))

def mod_inv_mul.go(+m: Nat, +a: Nat, +hm: N.NatLe(1n, m), bg: N.BezoutGcd<a, m>, h: {bg_gcd(a, m, bg) == 1n : Nat}) ->
  ModEq(m, N.nat_mul(a, mod_inv.of_bg(m, a, bg)), 1n):
  match bg h:
    case N.BG{+g, _, _, _, _, +u, +v, hbez} hg1:
      match hbez:
        case B.OrL{hl}:
          +hl1 = Equal.trans(Nat, N.nat_mul(u, a), Nat.add(g, N.nat_mul(v, m)), Nat.add(1n, N.nat_mul(v, m)),
            hl, Equal.cong(Nat, Nat, t => Nat.add(t, N.nat_mul(v, m)), g, 1n, hg1))
          +h1 = Equal.trans(Nat, N.nat_mul(a, u), N.nat_mul(u, a), Nat.add(1n, N.nat_mul(m, v)),
            N.nat_mul_comm(a, u),
            Equal.trans(Nat, N.nat_mul(u, a), Nat.add(1n, N.nat_mul(v, m)), Nat.add(1n, N.nat_mul(m, v)),
              hl1, Equal.cong(Nat, Nat, t => Nat.add(1n, t), N.nat_mul(v, m), N.nat_mul(m, v), N.nat_mul_comm(v, m))))
          mod_eq_trans(m, N.nat_mul(a, mod_red(m, u)), N.nat_mul(a, u), 1n,
            mod_mul_congr(m, a, a, mod_red(m, u), u, hm, mod_eq_refl(m, a), mod_red_idem(m, u, hm)),
            Equal.trans(Nat, mod_red(m, N.nat_mul(a, u)), mod_red(m, Nat.add(1n, N.nat_mul(m, v))), mod_red(m, 1n),
              Equal.cong(Nat, Nat, t => mod_red(m, t), N.nat_mul(a, u), Nat.add(1n, N.nat_mul(m, v)), h1),
              mod_red_add_mul(m, 1n, v, hm)))
        case B.OrR{hr}:
          +hr1 = Equal.trans(Nat, N.nat_mul(v, m), Nat.add(g, N.nat_mul(u, a)), Nat.add(1n, N.nat_mul(u, a)),
            hr, Equal.cong(Nat, Nat, t => Nat.add(t, N.nat_mul(u, a)), g, 1n, hg1))
          +h1 = Equal.trans(Nat, Nat.add(1n, N.nat_mul(a, u)), Nat.add(1n, N.nat_mul(u, a)), N.nat_mul(m, v),
            Equal.cong(Nat, Nat, t => Nat.add(1n, t), N.nat_mul(a, u), N.nat_mul(u, a), N.nat_mul_comm(a, u)),
            Equal.trans(Nat, Nat.add(1n, N.nat_mul(u, a)), N.nat_mul(v, m), N.nat_mul(m, v),
              Equal.sym(Nat, N.nat_mul(v, m), Nat.add(1n, N.nat_mul(u, a)), hr1), N.nat_mul_comm(v, m)))
          +hau_neg1 = mod_eq_sym(m, 1n, mod_neg(m, N.nat_mul(a, u)),
            mod_neg_unique(m, N.nat_mul(a, u), 1n, hm,
              mod_eq_trans(m, Nat.add(N.nat_mul(a, u), 1n), Nat.add(1n, N.nat_mul(a, u)), 0n,
                mod_add_comm(m, N.nat_mul(a, u), 1n),
                Equal.trans(Nat, mod_red(m, Nat.add(1n, N.nat_mul(a, u))), 0n, mod_red(m, 0n),
                  Equal.trans(Nat, mod_red(m, Nat.add(1n, N.nat_mul(a, u))), mod_red(m, N.nat_mul(m, v)), 0n,
                    Equal.cong(Nat, Nat, t => mod_red(m, t), Nat.add(1n, N.nat_mul(a, u)), N.nat_mul(m, v), h1),
                    mod_red_mul_self(m, v, hm)),
                  Equal.sym(Nat, mod_red(m, 0n), 0n, mod_red_zero(m))))))
          mod_eq_trans(m, N.nat_mul(a, mod_neg(m, u)), mod_neg(m, N.nat_mul(a, u)), 1n,
            mod_mul_neg_r(m, a, u, hm), hau_neg1)

def mod_inv_mul(+m: Nat, +a: Nat, hm: N.NatLe(1n, m), hu: IsUnitMod(m, a)) ->
  ModEq(m, N.nat_mul(a, mod_inv(m, a)), 1n):
  mod_inv_mul.go(m, a, hm, N.gcd_bezout(a, m), hu)

def mod_mul_inv(+m: Nat, +a: Nat, hm: N.NatLe(1n, m), hu: IsUnitMod(m, a)) ->
  ModEq(m, N.nat_mul(mod_inv(m, a), a), 1n):
  mod_eq_trans(m, N.nat_mul(mod_inv(m, a), a), N.nat_mul(a, mod_inv(m, a)), 1n,
    mod_mul_comm(m, mod_inv(m, a), a), mod_inv_mul(m, a, hm, hu))

# Any `a` with a multiplicative inverse mod `m >= 1` is a unit (`gcd(a, m) == 1`)!
def is_unit_of_mul_inv(+m: Nat, +a: Nat, +w: Nat, hm: N.NatLe(1n, m), hinv: ModEq(m, N.nat_mul(a, w), 1n)) ->
  IsUnitMod(m, a):
  match m hm hinv:
    case 0n B.ExIntro{+d, hd} _:
      B.Empty.elim(IsUnitMod(0n, a), N.nat_succ_ne_zero(d, hd))
    case 1n _ _:
      N.div_one_eq_one(nat_gcd(a, 1n), gcd_div_r(a, 1n))
    case 2n+m2 _ hinv2:
      +m2p = {2n+m2 : Nat}
      +g = nat_gcd(a, m2p)
      +hga = gcd_div_l(a, m2p)
      +hgm = gcd_div_r(a, m2p)
      +hr1 = Equal.trans(Nat, mod_red(m2p, N.nat_mul(a, w)), mod_red(m2p, 1n), 1n,
        hinv2, mod_red_of_lt(m2p, 1n, B.ExIntro{m2, {==}}))
      +hq = div_quot(m2p, N.nat_mul(a, w))
      +hspec = Equal.trans(Nat, Nat.add(N.nat_mul(m2p, hq), 1n),
        Nat.add(N.nat_mul(m2p, hq), mod_red(m2p, N.nat_mul(a, w))), N.nat_mul(a, w),
        Equal.cong(Nat, Nat, t => Nat.add(N.nat_mul(m2p, hq), t), 1n, mod_red(m2p, N.nat_mul(a, w)),
          Equal.sym(Nat, mod_red(m2p, N.nat_mul(a, w)), 1n, hr1)),
        mod_red_spec(m2p, N.nat_mul(a, w)))
      +hd1 = N.div_sub_eq(g, N.nat_mul(m2p, hq), 1n, N.div_mul_r(g, m2p, hq, hgm),
        N.div_rew_r(g, N.nat_mul(a, w), Nat.add(N.nat_mul(m2p, hq), 1n),
          Equal.sym(Nat, Nat.add(N.nat_mul(m2p, hq), 1n), N.nat_mul(a, w), hspec),
          N.div_mul_r(g, a, w, hga)))
      N.div_one_eq_one(g, hd1)

def unit_one(+m: Nat, hm: N.NatLe(1n, m)) -> IsUnitMod(m, 1n):
  is_unit_of_mul_inv(m, 1n, 1n, hm, {==})

def unit_congr(+m: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m), ha: IsUnitMod(m, a), heq: ModEq(m, a, b)) ->
  IsUnitMod(m, b):
  is_unit_of_mul_inv(m, b, mod_inv(m, a), hm,
    mod_eq_trans(m, N.nat_mul(b, mod_inv(m, a)), N.nat_mul(a, mod_inv(m, a)), 1n,
      mod_mul_congr(m, b, a, mod_inv(m, a), mod_inv(m, a), hm, mod_eq_sym(m, a, b, heq), mod_eq_refl(m, mod_inv(m, a))),
      mod_inv_mul(m, a, hm, ha)))

def unit_mul(+m: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m), ha: IsUnitMod(m, a), hb: IsUnitMod(m, b)) ->
  IsUnitMod(m, N.nat_mul(a, b)):
  +ia = mod_inv(m, a)
  +ib = mod_inv(m, b)
  +hinv = mod_eq_trans(m, N.nat_mul(N.nat_mul(a, b), N.nat_mul(ib, ia)),
    N.nat_mul(a, N.nat_mul(N.nat_mul(b, ib), ia)), 1n,
    mod_eq_trans(m, N.nat_mul(N.nat_mul(a, b), N.nat_mul(ib, ia)),
      N.nat_mul(a, N.nat_mul(b, N.nat_mul(ib, ia))), N.nat_mul(a, N.nat_mul(N.nat_mul(b, ib), ia)),
      mod_mul_assoc(m, a, b, N.nat_mul(ib, ia)),
      mod_mul_congr(m, a, a, N.nat_mul(b, N.nat_mul(ib, ia)), N.nat_mul(N.nat_mul(b, ib), ia), hm,
        mod_eq_refl(m, a), mod_eq_sym(m, N.nat_mul(N.nat_mul(b, ib), ia), N.nat_mul(b, N.nat_mul(ib, ia)), mod_mul_assoc(m, b, ib, ia)))),
    mod_eq_trans(m, N.nat_mul(a, N.nat_mul(N.nat_mul(b, ib), ia)), N.nat_mul(a, ia), 1n,
      mod_mul_congr(m, a, a, N.nat_mul(N.nat_mul(b, ib), ia), ia, hm, mod_eq_refl(m, a),
        mod_eq_trans(m, N.nat_mul(N.nat_mul(b, ib), ia), N.nat_mul(1n, ia), ia,
          mod_mul_congr(m, N.nat_mul(b, ib), 1n, ia, ia, hm, mod_inv_mul(m, b, hm, hb), mod_eq_refl(m, ia)),
          mod_mul_one_l(m, ia))),
      mod_inv_mul(m, a, hm, ha)))
  is_unit_of_mul_inv(m, N.nat_mul(a, b), N.nat_mul(ib, ia), hm, hinv)

def unit_mod_mul(+m: Nat, +a: Nat, +b: Nat, +hm: N.NatLe(1n, m), ha: IsUnitMod(m, a), hb: IsUnitMod(m, b)) ->
  IsUnitMod(m, mod_mul(m, a, b)):
  unit_congr(m, N.nat_mul(a, b), mod_mul(m, a, b), hm, unit_mul(m, a, b, hm, ha, hb),
    mod_eq_sym(m, mod_mul(m, a, b), N.nat_mul(a, b), mod_red_idem(m, N.nat_mul(a, b), hm)))

def unit_inv(+m: Nat, +a: Nat, +hm: N.NatLe(1n, m), ha: IsUnitMod(m, a)) -> IsUnitMod(m, mod_inv(m, a)):
  is_unit_of_mul_inv(m, mod_inv(m, a), a, hm, mod_mul_inv(m, a, hm, ha))

def unit_neg(+m: Nat, +a: Nat, +hm: N.NatLe(1n, m), ha: IsUnitMod(m, a)) -> IsUnitMod(m, mod_neg(m, a)):
  is_unit_of_mul_inv(m, mod_neg(m, a), mod_neg(m, mod_inv(m, a)), hm,
    mod_eq_trans(m, N.nat_mul(mod_neg(m, a), mod_neg(m, mod_inv(m, a))), N.nat_mul(a, mod_inv(m, a)), 1n,
      mod_mul_neg_neg(m, a, mod_inv(m, a), hm), mod_inv_mul(m, a, hm, ha)))

def unit_cancel_l(+m: Nat, +a: Nat, +b: Nat, +c: Nat, +hm: N.NatLe(1n, m),
  +hu: IsUnitMod(m, a), heq: ModEq(m, N.nat_mul(a, b), N.nat_mul(a, c))) -> ModEq(m, b, c):
  +ia = mod_inv(m, a)
  +h1 = mod_mul_congr(m, ia, ia, N.nat_mul(a, b), N.nat_mul(a, c), hm, mod_eq_refl(m, ia), heq)
  +hl = mod_eq_trans(m, b, N.nat_mul(1n, b), N.nat_mul(ia, N.nat_mul(a, b)),
    mod_eq_sym(m, N.nat_mul(1n, b), b, mod_mul_one_l(m, b)),
    mod_eq_trans(m, N.nat_mul(1n, b), N.nat_mul(N.nat_mul(ia, a), b), N.nat_mul(ia, N.nat_mul(a, b)),
      mod_mul_congr(m, 1n, N.nat_mul(ia, a), b, b, hm, mod_eq_sym(m, N.nat_mul(ia, a), 1n, mod_mul_inv(m, a, hm, hu)), mod_eq_refl(m, b)),
      mod_mul_assoc(m, ia, a, b)))
  +hr = mod_eq_trans(m, N.nat_mul(ia, N.nat_mul(a, c)), N.nat_mul(N.nat_mul(ia, a), c), c,
    mod_eq_sym(m, N.nat_mul(N.nat_mul(ia, a), c), N.nat_mul(ia, N.nat_mul(a, c)), mod_mul_assoc(m, ia, a, c)),
    mod_eq_trans(m, N.nat_mul(N.nat_mul(ia, a), c), N.nat_mul(1n, c), c,
      mod_mul_congr(m, N.nat_mul(ia, a), 1n, c, c, hm, mod_mul_inv(m, a, hm, hu), mod_eq_refl(m, c)),
      mod_mul_one_l(m, c)))
  mod_eq_trans(m, b, N.nat_mul(ia, N.nat_mul(a, b)), c, hl,
    mod_eq_trans(m, N.nat_mul(ia, N.nat_mul(a, b)), N.nat_mul(ia, N.nat_mul(a, c)), c, h1, hr))

def unit_cancel_r(+m: Nat, +a: Nat, +b: Nat, +c: Nat, hm: N.NatLe(1n, m),
  hu: IsUnitMod(m, c), heq: ModEq(m, N.nat_mul(a, c), N.nat_mul(b, c))) -> ModEq(m, a, b):
  unit_cancel_l(m, c, a, b, hm, hu,
    mod_eq_trans(m, N.nat_mul(c, a), N.nat_mul(a, c), N.nat_mul(c, b),
      mod_mul_comm(m, c, a),
      mod_eq_trans(m, N.nat_mul(a, c), N.nat_mul(b, c), N.nat_mul(c, b), heq, mod_mul_comm(m, b, c))))

# ----------------------------------------------------------------------------
# 1c. Prime Fields `F_p` (`N.IsPrime(p)`)
# ----------------------------------------------------------------------------

def prime_ge1(+p: Nat, +hp: N.IsPrime(p)) -> N.NatLe(1n, p):
  nat_ge1_of_ge2(p, N.prime_ge2(p, hp))

def fp_nonzero_is_unit.go(+p: Nat, +a: Nat, hndiv: B.Not(N.Divides(p, a)),
  d: B.POr<&2, &2, N.Divides(p, a), N.IsBezoutCoprime(p, a)>) -> IsUnitMod(p, a):
  match d:
    case B.OrL{hdiv}: B.Empty.elim(IsUnitMod(p, a), hndiv(hdiv))
    case B.OrR{hcop}: gcd_eq_one_of_bezout(a, p, bezout_coprime_sym(p, a, hcop))

def fp_nonzero_is_unit(+p: Nat, +hp: N.IsPrime(p), +a: Nat, hndiv: B.Not(N.Divides(p, a))) -> IsUnitMod(p, a):
  fp_nonzero_is_unit.go(p, a, hndiv, N.prime_divides_or_coprime(p, hp, a))

def fp_mod_nonzero_is_unit(+p: Nat, +hp: N.IsPrime(p), +a: Nat, hnz: B.Not(ModEq(p, a, 0n))) -> IsUnitMod(p, a):
  fp_nonzero_is_unit(p, hp, a, hdiv => hnz(mod_eq_zero_of_div(p, a, prime_ge1(p, hp), hdiv)))

def fp_mul_zero_imp.go(+p: Nat, +a: Nat, +b: Nat, hp1: N.NatLe(1n, p),
  d: B.POr<&2, &2, N.Divides(p, a), N.Divides(p, b)>) ->
  B.POr<&2, &2, ModEq(p, a, 0n), ModEq(p, b, 0n)>:
  match d:
    case B.OrL{ha}: B.OrL{mod_eq_zero_of_div(p, a, hp1, ha)}
    case B.OrR{hb}: B.OrR{mod_eq_zero_of_div(p, b, hp1, hb)}

def fp_mul_zero_imp(+p: Nat, +hp: N.IsPrime(p), +a: Nat, +b: Nat, hz: ModEq(p, N.nat_mul(a, b), 0n)) ->
  B.POr<&2, &2, ModEq(p, a, 0n), ModEq(p, b, 0n)>:
  fp_mul_zero_imp.go(p, a, b, prime_ge1(p, hp), N.prime_divides_mul(p, hp, a, b, mod_eq_zero_imp_div(p, N.nat_mul(a, b), hz)))

def fp_inv_law(+p: Nat, +hp: N.IsPrime(p), +a: Nat, hnz: B.Not(ModEq(p, a, 0n))) ->
  ModEq(p, N.nat_mul(a, mod_inv(p, a)), 1n):
  mod_inv_mul(p, a, prime_ge1(p, hp), fp_mod_nonzero_is_unit(p, hp, a, hnz))

# ----------------------------------------------------------------------------
# 1d. Constructive Chinese Remainder Theorem (`crt_exists`, `crt_unique`)
# ----------------------------------------------------------------------------

type CRTWitness<-m: Nat, -n: Nat, -a: Nat, -b: Nat> is Data:
  CRT{
    x: Nat,
    hlt: N.NatLt(x, N.nat_mul(m, n)),
    hm_eq: ModEq(m, x, a),
    hn_eq: ModEq(n, x, b)
  }

def crt_val(+m: Nat, +n: Nat, +a: Nat, +b: Nat) -> Nat:
  +t = mod_mul(n, mod_sub(n, b, a), mod_inv(n, m))
  mod_red(N.nat_mul(m, n), Nat.add(a, N.nat_mul(m, t)))

def crt_exists(+m: Nat, +n: Nat, +a: Nat, +b: Nat,
  +hm: N.NatLe(1n, m), +hn: N.NatLe(1n, n), hcop: {nat_gcd(m, n) == 1n : Nat}) -> CRTWitness<m, n, a, b>:
  +mn = N.nat_mul(m, n)
  +hmn = nat_mul_pos(m, n, hm, hn)
  +t = mod_mul(n, mod_sub(n, b, a), mod_inv(n, m))
  +raw = Nat.add(a, N.nat_mul(m, t))
  +x = mod_red(mn, raw)
  +hx_raw_mn = mod_red_idem(mn, raw, hmn)
  +hm_div = {B.ExIntro{n, {==}} : N.Divides(m, mn)}
  +hn_div = {B.ExIntro{m, N.nat_mul_comm(n, m)} : N.Divides(n, mn)}
  +hx_raw_m = mod_eq_of_div_mod(m, mn, x, raw, hm, hm_div, hx_raw_mn)
  +hx_raw_n = mod_eq_of_div_mod(n, mn, x, raw, hn, hn_div, hx_raw_mn)
  +hraw_a = mod_red_add_mul(m, a, t, hm)
  +hmt = mod_eq_trans(n, N.nat_mul(m, t), N.nat_mul(m, N.nat_mul(mod_sub(n, b, a), mod_inv(n, m))), mod_sub(n, b, a),
    mod_mul_congr(n, m, m, t, N.nat_mul(mod_sub(n, b, a), mod_inv(n, m)), hn,
      mod_eq_refl(n, m), mod_red_idem(n, N.nat_mul(mod_sub(n, b, a), mod_inv(n, m)), hn)),
    mod_eq_trans(n, N.nat_mul(m, N.nat_mul(mod_sub(n, b, a), mod_inv(n, m))),
      N.nat_mul(N.nat_mul(m, mod_inv(n, m)), mod_sub(n, b, a)), mod_sub(n, b, a),
      mod_eq_trans(n, N.nat_mul(m, N.nat_mul(mod_sub(n, b, a), mod_inv(n, m))),
        N.nat_mul(m, N.nat_mul(mod_inv(n, m), mod_sub(n, b, a))), N.nat_mul(N.nat_mul(m, mod_inv(n, m)), mod_sub(n, b, a)),
        mod_mul_congr(n, m, m, N.nat_mul(mod_sub(n, b, a), mod_inv(n, m)), N.nat_mul(mod_inv(n, m), mod_sub(n, b, a)), hn,
          mod_eq_refl(n, m), mod_mul_comm(n, mod_sub(n, b, a), mod_inv(n, m))),
        mod_eq_sym(n, N.nat_mul(N.nat_mul(m, mod_inv(n, m)), mod_sub(n, b, a)),
          N.nat_mul(m, N.nat_mul(mod_inv(n, m), mod_sub(n, b, a))), mod_mul_assoc(n, m, mod_inv(n, m), mod_sub(n, b, a)))),
      mod_eq_trans(n, N.nat_mul(N.nat_mul(m, mod_inv(n, m)), mod_sub(n, b, a)), N.nat_mul(1n, mod_sub(n, b, a)), mod_sub(n, b, a),
        mod_mul_congr(n, N.nat_mul(m, mod_inv(n, m)), 1n, mod_sub(n, b, a), mod_sub(n, b, a), hn,
          mod_inv_mul(n, m, hn, hcop), mod_eq_refl(n, mod_sub(n, b, a))),
        mod_mul_one_l(n, mod_sub(n, b, a)))))
  +hraw_b = mod_eq_trans(n, raw, Nat.add(a, mod_sub(n, b, a)), b,
    mod_add_congr(n, a, a, N.nat_mul(m, t), mod_sub(n, b, a), hn, mod_eq_refl(n, a), hmt),
    mod_eq_trans(n, Nat.add(a, mod_sub(n, b, a)), Nat.add(mod_sub(n, b, a), a), b,
      mod_add_comm(n, a, mod_sub(n, b, a)), mod_sub_add_cancel(n, b, a, hn)))
  CRT{
    x,
    mod_red_lt(mn, raw, hmn),
    mod_eq_trans(m, x, raw, a, hx_raw_m, hraw_a),
    mod_eq_trans(n, x, raw, b, hx_raw_n, hraw_b)
  }

def crt_unique.le2(+m: Nat, +n: Nat, +x: Nat, +y: Nat, +d: Nat, +k: Nat,
  hmn: N.NatLe(1n, N.nat_mul(m, n)), hxd: {Nat.add(x, d) == y : Nat},
  hk: {N.nat_mul(m, k) == d : Nat}, hnk: N.Divides(n, k)) -> ModEq(N.nat_mul(m, n), x, y):
  match hnk:
    case B.ExIntro{+j, hj}:
      +hmn_d = {B.ExIntro{j, Equal.trans(Nat, N.nat_mul(N.nat_mul(m, n), j), N.nat_mul(m, N.nat_mul(n, j)), d,
        N.nat_mul_assoc(m, n, j),
        Equal.trans(Nat, N.nat_mul(m, N.nat_mul(n, j)), N.nat_mul(m, k), d,
          Equal.cong(Nat, Nat, t => N.nat_mul(m, t), N.nat_mul(n, j), k, hj), hk))} : N.Divides(N.nat_mul(m, n), d)}
      mod_eq_of_diff_div(N.nat_mul(m, n), x, y, d, hmn, hxd, hmn_d)

def crt_unique.le1(+m: Nat, +n: Nat, +x: Nat, +y: Nat, +d: Nat,
  hmn: N.NatLe(1n, N.nat_mul(m, n)), hcop: {nat_gcd(m, n) == 1n : Nat},
  hxd: {Nat.add(x, d) == y : Nat}, hmd: N.Divides(m, d), hnd: N.Divides(n, d)) -> ModEq(N.nat_mul(m, n), x, y):
  match hmd:
    case B.ExIntro{+k, +hk}:
      +hnd_mk = N.div_rew_r(n, d, N.nat_mul(m, k), Equal.sym(Nat, N.nat_mul(m, k), d, hk), hnd)
      crt_unique.le2(m, n, x, y, d, k, hmn, hxd, hk,
        N.coprime_divides_mul(n, m, k, bezout_coprime_sym(m, n, bezout_of_gcd_eq_one(m, n, hcop)), hnd_mk))

def crt_unique.le(+m: Nat, +n: Nat, +x: Nat, +y: Nat, +d: Nat,
  hmn: N.NatLe(1n, N.nat_mul(m, n)), hcop: {nat_gcd(m, n) == 1n : Nat},
  +hxd: {Nat.add(x, d) == y : Nat}, hm_eq: ModEq(m, x, y), hn_eq: ModEq(n, x, y)) -> ModEq(N.nat_mul(m, n), x, y):
  crt_unique.le1(m, n, x, y, d, hmn, hcop, hxd, mod_eq_diff_div(m, x, y, d, hxd, hm_eq), mod_eq_diff_div(n, x, y, d, hxd, hn_eq))

def crt_unique.go(+m: Nat, +n: Nat, +x: Nat, +y: Nat,
  hmn: N.NatLe(1n, N.nat_mul(m, n)), hcop: {nat_gcd(m, n) == 1n : Nat},
  hm_eq: ModEq(m, x, y), hn_eq: ModEq(n, x, y),
  cmp: B.POr<&2, &2, N.NatLe(x, y), N.NatLe(y, x)>) -> ModEq(N.nat_mul(m, n), x, y):
  match cmp:
    case B.OrL{B.ExIntro{+d, hd}}: crt_unique.le(m, n, x, y, d, hmn, hcop, hd, hm_eq, hn_eq)
    case B.OrR{B.ExIntro{+d, hd}}:
      mod_eq_sym(N.nat_mul(m, n), y, x,
        crt_unique.le(m, n, y, x, d, hmn, hcop, hd, mod_eq_sym(m, x, y, hm_eq), mod_eq_sym(n, x, y, hn_eq)))

def crt_unique(+m: Nat, +n: Nat, +x: Nat, +y: Nat,
  hm: N.NatLe(1n, m), hn: N.NatLe(1n, n), hcop: {nat_gcd(m, n) == 1n : Nat},
  hm_eq: ModEq(m, x, y), hn_eq: ModEq(n, x, y)) -> ModEq(N.nat_mul(m, n), x, y):
  crt_unique.go(m, n, x, y, nat_mul_pos(m, n, hm, hn), hcop, hm_eq, hn_eq, N.nat_le_total(x, y))

def crt_unique_lt(+m: Nat, +n: Nat, +x: Nat, +y: Nat,
  hm: N.NatLe(1n, m), hn: N.NatLe(1n, n), hcop: {nat_gcd(m, n) == 1n : Nat},
  hx: N.NatLt(x, N.nat_mul(m, n)), hy: N.NatLt(y, N.nat_mul(m, n)),
  hm_eq: ModEq(m, x, y), hn_eq: ModEq(n, x, y)) -> {x == y : Nat}:
  mod_eq_lt_imp_eq(N.nat_mul(m, n), x, y, hx, hy, crt_unique(m, n, x, y, hm, hn, hcop, hm_eq, hn_eq))


def mod_pow_mul_base(+m: Nat, +a: Nat, +b: Nat, +e: Nat, +hm: N.NatLe(1n, m)) ->
  ModEq(m, mod_pow(m, N.nat_mul(a, b), e), N.nat_mul(mod_pow(m, a, e), mod_pow(m, b, e))):
  match e:
    case 0n:
      mod_eq_sym(m, N.nat_mul(mod_red(m, 1n), mod_red(m, 1n)), mod_red(m, 1n),
        mod_eq_trans(m, N.nat_mul(mod_red(m, 1n), mod_red(m, 1n)), N.nat_mul(1n, 1n), mod_red(m, 1n),
          mod_mul_congr(m, mod_red(m, 1n), 1n, mod_red(m, 1n), 1n, hm, mod_red_idem(m, 1n, hm), mod_red_idem(m, 1n, hm)),
          mod_eq_sym(m, mod_red(m, 1n), 1n, mod_red_idem(m, 1n, hm))))
    case 1n+e1:
      +pa = mod_pow(m, a, e1)
      +pb = mod_pow(m, b, e1)
      +pab = mod_pow(m, N.nat_mul(a, b), e1)
      +ih = mod_pow_mul_base(m, a, b, e1, hm)
      +s1 = mod_eq_trans(m, mod_mul(m, N.nat_mul(a, b), pab), N.nat_mul(N.nat_mul(a, b), pab),
        N.nat_mul(N.nat_mul(a, b), N.nat_mul(pa, pb)),
        mod_red_idem(m, N.nat_mul(N.nat_mul(a, b), pab), hm),
        mod_mul_congr(m, N.nat_mul(a, b), N.nat_mul(a, b), pab, N.nat_mul(pa, pb), hm, mod_eq_refl(m, N.nat_mul(a, b)), ih))
      +s2 = mod_eq_trans(m, N.nat_mul(N.nat_mul(a, b), N.nat_mul(pa, pb)),
        N.nat_mul(a, N.nat_mul(b, N.nat_mul(pa, pb))), N.nat_mul(N.nat_mul(a, pa), N.nat_mul(b, pb)),
        mod_mul_assoc(m, a, b, N.nat_mul(pa, pb)),
        mod_eq_trans(m, N.nat_mul(a, N.nat_mul(b, N.nat_mul(pa, pb))),
          N.nat_mul(a, N.nat_mul(pa, N.nat_mul(b, pb))), N.nat_mul(N.nat_mul(a, pa), N.nat_mul(b, pb)),
          mod_mul_congr(m, a, a, N.nat_mul(b, N.nat_mul(pa, pb)), N.nat_mul(pa, N.nat_mul(b, pb)), hm,
            mod_eq_refl(m, a),
            mod_eq_trans(m, N.nat_mul(b, N.nat_mul(pa, pb)), N.nat_mul(N.nat_mul(b, pa), pb), N.nat_mul(pa, N.nat_mul(b, pb)),
              mod_eq_sym(m, N.nat_mul(N.nat_mul(b, pa), pb), N.nat_mul(b, N.nat_mul(pa, pb)), mod_mul_assoc(m, b, pa, pb)),
              mod_eq_trans(m, N.nat_mul(N.nat_mul(b, pa), pb), N.nat_mul(N.nat_mul(pa, b), pb), N.nat_mul(pa, N.nat_mul(b, pb)),
                mod_mul_congr(m, N.nat_mul(b, pa), N.nat_mul(pa, b), pb, pb, hm, mod_mul_comm(m, b, pa), mod_eq_refl(m, pb)),
                mod_mul_assoc(m, pa, b, pb)))),
          mod_eq_sym(m, N.nat_mul(N.nat_mul(a, pa), N.nat_mul(b, pb)),
            N.nat_mul(a, N.nat_mul(pa, N.nat_mul(b, pb))), mod_mul_assoc(m, a, pa, N.nat_mul(b, pb)))))
      +s3 = mod_mul_congr(m, N.nat_mul(a, pa), mod_mul(m, a, pa), N.nat_mul(b, pb), mod_mul(m, b, pb), hm,
        mod_eq_sym(m, mod_mul(m, a, pa), N.nat_mul(a, pa), mod_red_idem(m, N.nat_mul(a, pa), hm)),
        mod_eq_sym(m, mod_mul(m, b, pb), N.nat_mul(b, pb), mod_red_idem(m, N.nat_mul(b, pb), hm)))
      mod_eq_trans(m, mod_mul(m, N.nat_mul(a, b), pab), N.nat_mul(N.nat_mul(a, b), N.nat_mul(pa, pb)),
        N.nat_mul(mod_mul(m, a, pa), mod_mul(m, b, pb)), s1,
        mod_eq_trans(m, N.nat_mul(N.nat_mul(a, b), N.nat_mul(pa, pb)), N.nat_mul(N.nat_mul(a, pa), N.nat_mul(b, pb)),
          N.nat_mul(mod_mul(m, a, pa), mod_mul(m, b, pb)), s2, s3))

# ============================================================================
# 2. Commutative Rings, Geometric Series Orthogonality & Fourier Extraction
# ============================================================================

type CommRing is Type:
  CommRing{
    Car: Data,
    req: Car -> Car -> Data,
    req_refl: @a: Car -> req(a, a),
    req_sym: @a: Car -> @b: Car -> req(a, b) -> req(b, a),
    req_trans: @a: Car -> @b: Car -> @c: Car -> req(a, b) -> req(b, c) -> req(a, c),
    rzero: Car,
    rone: Car,
    radd: Car -> Car -> Car,
    rneg: Car -> Car,
    rmul: Car -> Car -> Car,
    radd_congr: @a1: Car -> @a2: Car -> @b1: Car -> @b2: Car -> req(a1, a2) -> req(b1, b2) -> req(radd(a1, b1), radd(a2, b2)),
    rneg_congr: @a1: Car -> @a2: Car -> req(a1, a2) -> req(rneg(a1), rneg(a2)),
    rmul_congr: @a1: Car -> @a2: Car -> @b1: Car -> @b2: Car -> req(a1, a2) -> req(b1, b2) -> req(rmul(a1, b1), rmul(a2, b2)),
    radd_comm: @a: Car -> @b: Car -> req(radd(a, b), radd(b, a)),
    radd_assoc: @a: Car -> @b: Car -> @c: Car -> req(radd(radd(a, b), c), radd(a, radd(b, c))),
    radd_zero_l: @a: Car -> req(radd(rzero, a), a),
    radd_neg_r: @a: Car -> req(radd(a, rneg(a)), rzero),
    rmul_comm: @a: Car -> @b: Car -> req(rmul(a, b), rmul(b, a)),
    rmul_assoc: @a: Car -> @b: Car -> @c: Car -> req(rmul(rmul(a, b), c), rmul(a, rmul(b, c))),
    rmul_one_l: @a: Car -> req(rmul(rone, a), a),
    rmul_add_l: @a: Car -> @b: Car -> @c: Car -> req(rmul(a, radd(b, c)), radd(rmul(a, b), rmul(a, c)))
  }

def CommRing.Car(CR: CommRing) -> Data: CommRing{Car, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = CR; Car
def CommRing.req(CR: CommRing, a: CommRing.Car(CR), b: CommRing.Car(CR)) -> Data: CommRing{_, req, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = CR; req(a, b)
def CommRing.req_refl(CR: CommRing, +a: CommRing.Car(CR)) -> CommRing.req(CR, a, a): CommRing{_, _, req_refl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = CR; req_refl(a)
def CommRing.req_sym(CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR), h: CommRing.req(CR, a, b)) -> CommRing.req(CR, b, a): CommRing{_, _, _, req_sym, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = CR; req_sym(a, b, h)
def CommRing.req_trans(CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR), +c: CommRing.Car(CR), h1: CommRing.req(CR, a, b), h2: CommRing.req(CR, b, c)) -> CommRing.req(CR, a, c): CommRing{_, _, _, _, req_trans, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = CR; req_trans(a, b, c, h1, h2)
def CommRing.rzero(CR: CommRing) -> CommRing.Car(CR): CommRing{_, _, _, _, _, rzero, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = CR; rzero
def CommRing.rone(CR: CommRing) -> CommRing.Car(CR): CommRing{_, _, _, _, _, _, rone, _, _, _, _, _, _, _, _, _, _, _, _, _, _} = CR; rone
def CommRing.radd(CR: CommRing, a: CommRing.Car(CR), b: CommRing.Car(CR)) -> CommRing.Car(CR): CommRing{_, _, _, _, _, _, _, radd, _, _, _, _, _, _, _, _, _, _, _, _, _} = CR; radd(a, b)
def CommRing.rneg(CR: CommRing, a: CommRing.Car(CR)) -> CommRing.Car(CR): CommRing{_, _, _, _, _, _, _, _, rneg, _, _, _, _, _, _, _, _, _, _, _, _} = CR; rneg(a)
def CommRing.rmul(CR: CommRing, a: CommRing.Car(CR), b: CommRing.Car(CR)) -> CommRing.Car(CR): CommRing{_, _, _, _, _, _, _, _, _, rmul, _, _, _, _, _, _, _, _, _, _, _} = CR; rmul(a, b)
def CommRing.radd_congr(CR: CommRing, +a1: CommRing.Car(CR), +a2: CommRing.Car(CR), +b1: CommRing.Car(CR), +b2: CommRing.Car(CR), ha: CommRing.req(CR, a1, a2), hb: CommRing.req(CR, b1, b2)) -> CommRing.req(CR, CommRing.radd(CR, a1, b1), CommRing.radd(CR, a2, b2)): CommRing{_, _, _, _, _, _, _, _, _, _, radd_congr, _, _, _, _, _, _, _, _, _, _} = CR; radd_congr(a1, a2, b1, b2, ha, hb)
def CommRing.rneg_congr(CR: CommRing, +a1: CommRing.Car(CR), +a2: CommRing.Car(CR), ha: CommRing.req(CR, a1, a2)) -> CommRing.req(CR, CommRing.rneg(CR, a1), CommRing.rneg(CR, a2)): CommRing{_, _, _, _, _, _, _, _, _, _, _, rneg_congr, _, _, _, _, _, _, _, _, _} = CR; rneg_congr(a1, a2, ha)
def CommRing.rmul_congr(CR: CommRing, +a1: CommRing.Car(CR), +a2: CommRing.Car(CR), +b1: CommRing.Car(CR), +b2: CommRing.Car(CR), ha: CommRing.req(CR, a1, a2), hb: CommRing.req(CR, b1, b2)) -> CommRing.req(CR, CommRing.rmul(CR, a1, b1), CommRing.rmul(CR, a2, b2)): CommRing{_, _, _, _, _, _, _, _, _, _, _, _, rmul_congr, _, _, _, _, _, _, _, _} = CR; rmul_congr(a1, a2, b1, b2, ha, hb)
def CommRing.radd_comm(CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.radd(CR, a, b), CommRing.radd(CR, b, a)): CommRing{_, _, _, _, _, _, _, _, _, _, _, _, _, radd_comm, _, _, _, _, _, _, _} = CR; radd_comm(a, b)
def CommRing.radd_assoc(CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR), +c: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.radd(CR, CommRing.radd(CR, a, b), c), CommRing.radd(CR, a, CommRing.radd(CR, b, c))): CommRing{_, _, _, _, _, _, _, _, _, _, _, _, _, _, radd_assoc, _, _, _, _, _, _} = CR; radd_assoc(a, b, c)
def CommRing.radd_zero_l(CR: CommRing, +a: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.radd(CR, CommRing.rzero(CR), a), a): CommRing{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, radd_zero_l, _, _, _, _, _} = CR; radd_zero_l(a)
def CommRing.radd_neg_r(CR: CommRing, +a: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.radd(CR, a, CommRing.rneg(CR, a)), CommRing.rzero(CR)): CommRing{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, radd_neg_r, _, _, _, _} = CR; radd_neg_r(a)
def CommRing.rmul_comm(CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.rmul(CR, a, b), CommRing.rmul(CR, b, a)): CommRing{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rmul_comm, _, _, _} = CR; rmul_comm(a, b)
def CommRing.rmul_assoc(CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR), +c: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.rmul(CR, CommRing.rmul(CR, a, b), c), CommRing.rmul(CR, a, CommRing.rmul(CR, b, c))): CommRing{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rmul_assoc, _, _} = CR; rmul_assoc(a, b, c)
def CommRing.rmul_one_l(CR: CommRing, +a: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.rmul(CR, CommRing.rone(CR), a), a): CommRing{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rmul_one_l, _} = CR; rmul_one_l(a)
def CommRing.rmul_add_l(CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR), +c: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.rmul(CR, a, CommRing.radd(CR, b, c)), CommRing.radd(CR, CommRing.rmul(CR, a, b), CommRing.rmul(CR, a, c))): CommRing{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rmul_add_l} = CR; rmul_add_l(a, b, c)

type IsDomain<-CR: CommRing> is Type:
  IsDomain{
    mul_cancel_zero: @a: CommRing.Car(CR) -> @b: CommRing.Car(CR) ->
      CommRing.req(CR, CommRing.rmul(CR, a, b), CommRing.rzero(CR)) ->
      B.Not(CommRing.req(CR, a, CommRing.rzero(CR))) ->
      CommRing.req(CR, b, CommRing.rzero(CR))
  }

def IsDomain.mul_cancel_zero(-CR: CommRing, D: IsDomain<CR>, +a: CommRing.Car(CR), +b: CommRing.Car(CR),
  hab: CommRing.req(CR, CommRing.rmul(CR, a, b), CommRing.rzero(CR)),
  ha: B.Not(CommRing.req(CR, a, CommRing.rzero(CR)))) -> CommRing.req(CR, b, CommRing.rzero(CR)):
  IsDomain{f} = D
  f(a, b, hab, ha)

# Derived ring laws over any `~CR: CommRing`
def rsub(~CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR)) -> CommRing.Car(CR):
  CommRing.radd(CR, a, CommRing.rneg(CR, b))

def rsub_congr(~CR: CommRing, +a1: CommRing.Car(CR), +a2: CommRing.Car(CR), +b1: CommRing.Car(CR), +b2: CommRing.Car(CR),
  ha: CommRing.req(CR, a1, a2), hb: CommRing.req(CR, b1, b2)) -> CommRing.req(CR, rsub(~CR, a1, b1), rsub(~CR, a2, b2)):
  CommRing.radd_congr(CR, a1, a2, CommRing.rneg(CR, b1), CommRing.rneg(CR, b2), ha, CommRing.rneg_congr(CR, b1, b2, hb))

def radd_zero_r(~CR: CommRing, +a: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.radd(CR, a, CommRing.rzero(CR)), a):
  CommRing.req_trans(CR, CommRing.radd(CR, a, CommRing.rzero(CR)), CommRing.radd(CR, CommRing.rzero(CR), a), a,
    CommRing.radd_comm(CR, a, CommRing.rzero(CR)), CommRing.radd_zero_l(CR, a))

def radd_neg_l(~CR: CommRing, +a: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.radd(CR, CommRing.rneg(CR, a), a), CommRing.rzero(CR)):
  CommRing.req_trans(CR, CommRing.radd(CR, CommRing.rneg(CR, a), a), CommRing.radd(CR, a, CommRing.rneg(CR, a)), CommRing.rzero(CR),
    CommRing.radd_comm(CR, CommRing.rneg(CR, a), a), CommRing.radd_neg_r(CR, a))

def radd_cancel_l(~CR: CommRing, +k: CommRing.Car(CR), +a: CommRing.Car(CR), +b: CommRing.Car(CR),
  h: CommRing.req(CR, CommRing.radd(CR, k, a), CommRing.radd(CR, k, b))) -> CommRing.req(CR, a, b):
  +nk = CommRing.rneg(CR, k)
  +z = CommRing.rzero(CR)
  +hl = CommRing.req_trans(CR, a, CommRing.radd(CR, z, a), CommRing.radd(CR, nk, CommRing.radd(CR, k, a)),
    CommRing.req_sym(CR, CommRing.radd(CR, z, a), a, CommRing.radd_zero_l(CR, a)),
    CommRing.req_trans(CR, CommRing.radd(CR, z, a), CommRing.radd(CR, CommRing.radd(CR, nk, k), a), CommRing.radd(CR, nk, CommRing.radd(CR, k, a)),
      CommRing.radd_congr(CR, z, CommRing.radd(CR, nk, k), a, a, CommRing.req_sym(CR, CommRing.radd(CR, nk, k), z, radd_neg_l(~CR, k)), CommRing.req_refl(CR, a)),
      CommRing.radd_assoc(CR, nk, k, a)))
  +h1 = CommRing.radd_congr(CR, nk, nk, CommRing.radd(CR, k, a), CommRing.radd(CR, k, b), CommRing.req_refl(CR, nk), h)
  +hr = CommRing.req_trans(CR, CommRing.radd(CR, nk, CommRing.radd(CR, k, b)), CommRing.radd(CR, CommRing.radd(CR, nk, k), b), b,
    CommRing.req_sym(CR, CommRing.radd(CR, CommRing.radd(CR, nk, k), b), CommRing.radd(CR, nk, CommRing.radd(CR, k, b)), CommRing.radd_assoc(CR, nk, k, b)),
    CommRing.req_trans(CR, CommRing.radd(CR, CommRing.radd(CR, nk, k), b), CommRing.radd(CR, z, b), b,
      CommRing.radd_congr(CR, CommRing.radd(CR, nk, k), z, b, b, radd_neg_l(~CR, k), CommRing.req_refl(CR, b)),
      CommRing.radd_zero_l(CR, b)))
  CommRing.req_trans(CR, a, CommRing.radd(CR, nk, CommRing.radd(CR, k, a)), b, hl,
    CommRing.req_trans(CR, CommRing.radd(CR, nk, CommRing.radd(CR, k, a)), CommRing.radd(CR, nk, CommRing.radd(CR, k, b)), b, h1, hr))

def radd_cancel_r(~CR: CommRing, +k: CommRing.Car(CR), +a: CommRing.Car(CR), +b: CommRing.Car(CR),
  h: CommRing.req(CR, CommRing.radd(CR, a, k), CommRing.radd(CR, b, k))) -> CommRing.req(CR, a, b):
  radd_cancel_l(~CR, k, a, b,
    CommRing.req_trans(CR, CommRing.radd(CR, k, a), CommRing.radd(CR, a, k), CommRing.radd(CR, k, b),
      CommRing.radd_comm(CR, k, a),
      CommRing.req_trans(CR, CommRing.radd(CR, a, k), CommRing.radd(CR, b, k), CommRing.radd(CR, k, b), h, CommRing.radd_comm(CR, b, k))))

def rsub_self(~CR: CommRing, +a: CommRing.Car(CR)) -> CommRing.req(CR, rsub(~CR, a, a), CommRing.rzero(CR)):
  CommRing.radd_neg_r(CR, a)

def rsub_eq_zero_imp_eq(~CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR),
  h: CommRing.req(CR, rsub(~CR, a, b), CommRing.rzero(CR))) -> CommRing.req(CR, a, b):
  +h1 = CommRing.req_trans(CR, a, CommRing.radd(CR, a, CommRing.rzero(CR)), CommRing.radd(CR, rsub(~CR, a, b), b),
    CommRing.req_sym(CR, CommRing.radd(CR, a, CommRing.rzero(CR)), a, radd_zero_r(~CR, a)),
    CommRing.req_trans(CR, CommRing.radd(CR, a, CommRing.rzero(CR)), CommRing.radd(CR, a, CommRing.radd(CR, CommRing.rneg(CR, b), b)),
      CommRing.radd(CR, rsub(~CR, a, b), b),
      CommRing.radd_congr(CR, a, a, CommRing.rzero(CR), CommRing.radd(CR, CommRing.rneg(CR, b), b),
        CommRing.req_refl(CR, a), CommRing.req_sym(CR, CommRing.radd(CR, CommRing.rneg(CR, b), b), CommRing.rzero(CR), radd_neg_l(~CR, b))),
      CommRing.req_sym(CR, CommRing.radd(CR, rsub(~CR, a, b), b), CommRing.radd(CR, a, CommRing.radd(CR, CommRing.rneg(CR, b), b)),
        CommRing.radd_assoc(CR, a, CommRing.rneg(CR, b), b))))
  CommRing.req_trans(CR, a, CommRing.radd(CR, rsub(~CR, a, b), b), b, h1,
    CommRing.req_trans(CR, CommRing.radd(CR, rsub(~CR, a, b), b), CommRing.radd(CR, CommRing.rzero(CR), b), b,
      CommRing.radd_congr(CR, rsub(~CR, a, b), CommRing.rzero(CR), b, b, h, CommRing.req_refl(CR, b)),
      CommRing.radd_zero_l(CR, b)))

def rneg_unique(~CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR),
  h: CommRing.req(CR, CommRing.radd(CR, a, b), CommRing.rzero(CR))) -> CommRing.req(CR, b, CommRing.rneg(CR, a)):
  radd_cancel_l(~CR, a, b, CommRing.rneg(CR, a),
    CommRing.req_trans(CR, CommRing.radd(CR, a, b), CommRing.rzero(CR), CommRing.radd(CR, a, CommRing.rneg(CR, a)),
      h, CommRing.req_sym(CR, CommRing.radd(CR, a, CommRing.rneg(CR, a)), CommRing.rzero(CR), CommRing.radd_neg_r(CR, a))))

def rmul_one_r(~CR: CommRing, +a: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.rmul(CR, a, CommRing.rone(CR)), a):
  CommRing.req_trans(CR, CommRing.rmul(CR, a, CommRing.rone(CR)), CommRing.rmul(CR, CommRing.rone(CR), a), a,
    CommRing.rmul_comm(CR, a, CommRing.rone(CR)), CommRing.rmul_one_l(CR, a))

def rmul_add_r(~CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR), +c: CommRing.Car(CR)) ->
  CommRing.req(CR, CommRing.rmul(CR, CommRing.radd(CR, a, b), c), CommRing.radd(CR, CommRing.rmul(CR, a, c), CommRing.rmul(CR, b, c))):
  CommRing.req_trans(CR, CommRing.rmul(CR, CommRing.radd(CR, a, b), c), CommRing.rmul(CR, c, CommRing.radd(CR, a, b)),
    CommRing.radd(CR, CommRing.rmul(CR, a, c), CommRing.rmul(CR, b, c)),
    CommRing.rmul_comm(CR, CommRing.radd(CR, a, b), c),
    CommRing.req_trans(CR, CommRing.rmul(CR, c, CommRing.radd(CR, a, b)),
      CommRing.radd(CR, CommRing.rmul(CR, c, a), CommRing.rmul(CR, c, b)),
      CommRing.radd(CR, CommRing.rmul(CR, a, c), CommRing.rmul(CR, b, c)),
      CommRing.rmul_add_l(CR, c, a, b),
      CommRing.radd_congr(CR, CommRing.rmul(CR, c, a), CommRing.rmul(CR, a, c),
        CommRing.rmul(CR, c, b), CommRing.rmul(CR, b, c), CommRing.rmul_comm(CR, c, a), CommRing.rmul_comm(CR, c, b))))

def rmul_zero_r(~CR: CommRing, +a: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.rmul(CR, a, CommRing.rzero(CR)), CommRing.rzero(CR)):
  +z = CommRing.rzero(CR)
  +az = CommRing.rmul(CR, a, z)
  radd_cancel_l(~CR, az, az, z,
    CommRing.req_trans(CR, CommRing.radd(CR, az, az), CommRing.rmul(CR, a, CommRing.radd(CR, z, z)), CommRing.radd(CR, az, z),
      CommRing.req_sym(CR, CommRing.rmul(CR, a, CommRing.radd(CR, z, z)), CommRing.radd(CR, az, az), CommRing.rmul_add_l(CR, a, z, z)),
      CommRing.req_trans(CR, CommRing.rmul(CR, a, CommRing.radd(CR, z, z)), az, CommRing.radd(CR, az, z),
        CommRing.rmul_congr(CR, a, a, CommRing.radd(CR, z, z), z, CommRing.req_refl(CR, a), CommRing.radd_zero_l(CR, z)),
        CommRing.req_sym(CR, CommRing.radd(CR, az, z), az, radd_zero_r(~CR, az)))))

def rmul_zero_l(~CR: CommRing, +a: CommRing.Car(CR)) -> CommRing.req(CR, CommRing.rmul(CR, CommRing.rzero(CR), a), CommRing.rzero(CR)):
  CommRing.req_trans(CR, CommRing.rmul(CR, CommRing.rzero(CR), a), CommRing.rmul(CR, a, CommRing.rzero(CR)), CommRing.rzero(CR),
    CommRing.rmul_comm(CR, CommRing.rzero(CR), a), rmul_zero_r(~CR, a))

def rmul_neg_r(~CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR)) ->
  CommRing.req(CR, CommRing.rmul(CR, a, CommRing.rneg(CR, b)), CommRing.rneg(CR, CommRing.rmul(CR, a, b))):
  rneg_unique(~CR, CommRing.rmul(CR, a, b), CommRing.rmul(CR, a, CommRing.rneg(CR, b)),
    CommRing.req_trans(CR, CommRing.radd(CR, CommRing.rmul(CR, a, b), CommRing.rmul(CR, a, CommRing.rneg(CR, b))),
      CommRing.rmul(CR, a, CommRing.radd(CR, b, CommRing.rneg(CR, b))), CommRing.rzero(CR),
      CommRing.req_sym(CR, CommRing.rmul(CR, a, CommRing.radd(CR, b, CommRing.rneg(CR, b))),
        CommRing.radd(CR, CommRing.rmul(CR, a, b), CommRing.rmul(CR, a, CommRing.rneg(CR, b))),
        CommRing.rmul_add_l(CR, a, b, CommRing.rneg(CR, b))),
      CommRing.req_trans(CR, CommRing.rmul(CR, a, CommRing.radd(CR, b, CommRing.rneg(CR, b))),
        CommRing.rmul(CR, a, CommRing.rzero(CR)), CommRing.rzero(CR),
        CommRing.rmul_congr(CR, a, a, CommRing.radd(CR, b, CommRing.rneg(CR, b)), CommRing.rzero(CR),
          CommRing.req_refl(CR, a), CommRing.radd_neg_r(CR, b)),
        rmul_zero_r(~CR, a))))

def rmul_neg_l(~CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR)) ->
  CommRing.req(CR, CommRing.rmul(CR, CommRing.rneg(CR, a), b), CommRing.rneg(CR, CommRing.rmul(CR, a, b))):
  CommRing.req_trans(CR, CommRing.rmul(CR, CommRing.rneg(CR, a), b), CommRing.rmul(CR, b, CommRing.rneg(CR, a)),
    CommRing.rneg(CR, CommRing.rmul(CR, a, b)),
    CommRing.rmul_comm(CR, CommRing.rneg(CR, a), b),
    CommRing.req_trans(CR, CommRing.rmul(CR, b, CommRing.rneg(CR, a)), CommRing.rneg(CR, CommRing.rmul(CR, b, a)),
      CommRing.rneg(CR, CommRing.rmul(CR, a, b)),
      rmul_neg_r(~CR, b, a), CommRing.rneg_congr(CR, CommRing.rmul(CR, b, a), CommRing.rmul(CR, a, b), CommRing.rmul_comm(CR, b, a))))

def rmul_sub_r(~CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR), +c: CommRing.Car(CR)) ->
  CommRing.req(CR, CommRing.rmul(CR, rsub(~CR, a, b), c), rsub(~CR, CommRing.rmul(CR, a, c), CommRing.rmul(CR, b, c))):
  CommRing.req_trans(CR, CommRing.rmul(CR, CommRing.radd(CR, a, CommRing.rneg(CR, b)), c),
    CommRing.radd(CR, CommRing.rmul(CR, a, c), CommRing.rmul(CR, CommRing.rneg(CR, b), c)),
    rsub(~CR, CommRing.rmul(CR, a, c), CommRing.rmul(CR, b, c)),
    rmul_add_r(~CR, a, CommRing.rneg(CR, b), c),
    CommRing.radd_congr(CR, CommRing.rmul(CR, a, c), CommRing.rmul(CR, a, c),
      CommRing.rmul(CR, CommRing.rneg(CR, b), c), CommRing.rneg(CR, CommRing.rmul(CR, b, c)),
      CommRing.req_refl(CR, CommRing.rmul(CR, a, c)), rmul_neg_l(~CR, b, c)))

def radd_swap_mid(~CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR), +c: CommRing.Car(CR), +d: CommRing.Car(CR)) ->
  CommRing.req(CR, CommRing.radd(CR, CommRing.radd(CR, a, b), CommRing.radd(CR, c, d)),
                   CommRing.radd(CR, CommRing.radd(CR, a, c), CommRing.radd(CR, b, d))):
  CommRing.req_trans(CR, CommRing.radd(CR, CommRing.radd(CR, a, b), CommRing.radd(CR, c, d)),
    CommRing.radd(CR, a, CommRing.radd(CR, b, CommRing.radd(CR, c, d))),
    CommRing.radd(CR, CommRing.radd(CR, a, c), CommRing.radd(CR, b, d)),
    CommRing.radd_assoc(CR, a, b, CommRing.radd(CR, c, d)),
    CommRing.req_trans(CR, CommRing.radd(CR, a, CommRing.radd(CR, b, CommRing.radd(CR, c, d))),
      CommRing.radd(CR, a, CommRing.radd(CR, c, CommRing.radd(CR, b, d))),
      CommRing.radd(CR, CommRing.radd(CR, a, c), CommRing.radd(CR, b, d)),
      CommRing.radd_congr(CR, a, a, CommRing.radd(CR, b, CommRing.radd(CR, c, d)), CommRing.radd(CR, c, CommRing.radd(CR, b, d)),
        CommRing.req_refl(CR, a),
        CommRing.req_trans(CR, CommRing.radd(CR, b, CommRing.radd(CR, c, d)),
          CommRing.radd(CR, CommRing.radd(CR, b, c), d), CommRing.radd(CR, c, CommRing.radd(CR, b, d)),
          CommRing.req_sym(CR, CommRing.radd(CR, CommRing.radd(CR, b, c), d), CommRing.radd(CR, b, CommRing.radd(CR, c, d)), CommRing.radd_assoc(CR, b, c, d)),
          CommRing.req_trans(CR, CommRing.radd(CR, CommRing.radd(CR, b, c), d),
            CommRing.radd(CR, CommRing.radd(CR, c, b), d), CommRing.radd(CR, c, CommRing.radd(CR, b, d)),
            CommRing.radd_congr(CR, CommRing.radd(CR, b, c), CommRing.radd(CR, c, b), d, d, CommRing.radd_comm(CR, b, c), CommRing.req_refl(CR, d)),
            CommRing.radd_assoc(CR, c, b, d)))),
      CommRing.req_sym(CR, CommRing.radd(CR, CommRing.radd(CR, a, c), CommRing.radd(CR, b, d)),
        CommRing.radd(CR, a, CommRing.radd(CR, c, CommRing.radd(CR, b, d))),
        CommRing.radd_assoc(CR, a, c, CommRing.radd(CR, b, d)))))

# Ring natural embedding, powers, finite sums & geometric series
def rnat(~CR: CommRing, +n: Nat) -> CommRing.Car(CR):
  match n:
    case 0n: CommRing.rzero(CR)
    case 1n+k: CommRing.radd(CR, CommRing.rone(CR), rnat(~CR, k))

def rpow(~CR: CommRing, +w: CommRing.Car(CR), +n: Nat) -> CommRing.Car(CR):
  match n:
    case 0n: CommRing.rone(CR)
    case 1n+k: CommRing.rmul(CR, w, rpow(~CR, w, k))

def rpow_congr(~CR: CommRing, +w1: CommRing.Car(CR), +w2: CommRing.Car(CR), +n: Nat, +hw: CommRing.req(CR, w1, w2)) ->
  CommRing.req(CR, rpow(~CR, w1, n), rpow(~CR, w2, n)):
  match n:
    case 0n: CommRing.req_refl(CR, CommRing.rone(CR))
    case 1n+k:
      CommRing.rmul_congr(CR, w1, w2, rpow(~CR, w1, k), rpow(~CR, w2, k), hw, rpow_congr(~CR, w1, w2, k, hw))

def rpow_one(~CR: CommRing, +n: Nat) -> CommRing.req(CR, rpow(~CR, CommRing.rone(CR), n), CommRing.rone(CR)):
  match n:
    case 0n: CommRing.req_refl(CR, CommRing.rone(CR))
    case 1n+k:
      CommRing.req_trans(CR, CommRing.rmul(CR, CommRing.rone(CR), rpow(~CR, CommRing.rone(CR), k)),
        rpow(~CR, CommRing.rone(CR), k), CommRing.rone(CR),
        CommRing.rmul_one_l(CR, rpow(~CR, CommRing.rone(CR), k)), rpow_one(~CR, k))

def rpow_add(~CR: CommRing, +w: CommRing.Car(CR), +a: Nat, +b: Nat) ->
  CommRing.req(CR, rpow(~CR, w, Nat.add(a, b)), CommRing.rmul(CR, rpow(~CR, w, a), rpow(~CR, w, b))):
  match a:
    case 0n: CommRing.req_sym(CR, CommRing.rmul(CR, CommRing.rone(CR), rpow(~CR, w, b)), rpow(~CR, w, b), CommRing.rmul_one_l(CR, rpow(~CR, w, b)))
    case 1n+a1:
      CommRing.req_trans(CR, CommRing.rmul(CR, w, rpow(~CR, w, Nat.add(a1, b))),
        CommRing.rmul(CR, w, CommRing.rmul(CR, rpow(~CR, w, a1), rpow(~CR, w, b))),
        CommRing.rmul(CR, CommRing.rmul(CR, w, rpow(~CR, w, a1)), rpow(~CR, w, b)),
        CommRing.rmul_congr(CR, w, w, rpow(~CR, w, Nat.add(a1, b)), CommRing.rmul(CR, rpow(~CR, w, a1), rpow(~CR, w, b)),
          CommRing.req_refl(CR, w), rpow_add(~CR, w, a1, b)),
        CommRing.req_sym(CR, CommRing.rmul(CR, CommRing.rmul(CR, w, rpow(~CR, w, a1)), rpow(~CR, w, b)),
          CommRing.rmul(CR, w, CommRing.rmul(CR, rpow(~CR, w, a1), rpow(~CR, w, b))),
          CommRing.rmul_assoc(CR, w, rpow(~CR, w, a1), rpow(~CR, w, b))))

def rpow_mul(~CR: CommRing, +w: CommRing.Car(CR), +a: Nat, +b: Nat) ->
  CommRing.req(CR, rpow(~CR, w, N.nat_mul(a, b)), rpow(~CR, rpow(~CR, w, b), a)):
  match a:
    case 0n: CommRing.req_refl(CR, CommRing.rone(CR))
    case 1n+a1:
      CommRing.req_trans(CR, rpow(~CR, w, Nat.add(b, N.nat_mul(a1, b))),
        CommRing.rmul(CR, rpow(~CR, w, b), rpow(~CR, w, N.nat_mul(a1, b))),
        CommRing.rmul(CR, rpow(~CR, w, b), rpow(~CR, rpow(~CR, w, b), a1)),
        rpow_add(~CR, w, b, N.nat_mul(a1, b)),
        CommRing.rmul_congr(CR, rpow(~CR, w, b), rpow(~CR, w, b),
          rpow(~CR, w, N.nat_mul(a1, b)), rpow(~CR, rpow(~CR, w, b), a1),
          CommRing.req_refl(CR, rpow(~CR, w, b)), rpow_mul(~CR, w, a1, b)))

def req_of_eq(~CR: CommRing, +a: CommRing.Car(CR), +b: CommRing.Car(CR), h: {a == b : CommRing.Car(CR)}) ->
  CommRing.req(CR, a, b):
  %h : CommRing.req(CR, a, _)
  CommRing.req_refl(CR, a)

def rsum_env(~CR: CommRing, ~E: Data, ~f: E -> Nat -> CommRing.Car(CR), +e: E, +n: Nat) -> CommRing.Car(CR):
  match n:
    case 0n: CommRing.rzero(CR)
    case 1n+k: CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, k), f(e, k))

def rsum_congr.le(~CR: CommRing, ~E: Data,
  ~f: E -> Nat -> CommRing.Car(CR), ~g: E -> Nat -> CommRing.Car(CR),
  ~h: @+e: E -> @+b: Nat -> @+k: Nat -> N.NatLt(k, b) -> CommRing.req(CR, f(e, k), g(e, k)),
  +e: E, +b: Nat, +n: Nat, +hle: N.NatLe(n, b)) ->
  CommRing.req(CR, rsum_env(~CR, ~E, ~f, e, n), rsum_env(~CR, ~E, ~g, e, n)):
  match n hle:
    case 0n _: CommRing.req_refl(CR, CommRing.rzero(CR))
    case 1n+m +hle1:
      +ih = rsum_congr.le(~CR, ~E, ~f, ~g, ~h, e, b, m, nat_le_of_succ_le(m, b, hle1))
      +hlast = h(e, b, m, nat_lt_of_succ_le(m, b, hle1))
      CommRing.radd_congr(CR, rsum_env(~CR, ~E, ~f, e, m), rsum_env(~CR, ~E, ~g, e, m), f(e, m), g(e, m), ih, hlast)

def rsum_congr(~CR: CommRing, ~E: Data,
  ~f: E -> Nat -> CommRing.Car(CR), ~g: E -> Nat -> CommRing.Car(CR),
  ~h: @+e: E -> @+b: Nat -> @+k: Nat -> N.NatLt(k, b) -> CommRing.req(CR, f(e, k), g(e, k)),
  +e: E, +n: Nat) ->
  CommRing.req(CR, rsum_env(~CR, ~E, ~f, e, n), rsum_env(~CR, ~E, ~g, e, n)):
  rsum_congr.le(~CR, ~E, ~f, ~g, ~h, e, n, n, N.nat_le_refl(n))

def rsum_zero.le(~CR: CommRing, ~E: Data,
  ~f: E -> Nat -> CommRing.Car(CR),
  ~hz: @+e: E -> @+b: Nat -> @+k: Nat -> N.NatLt(k, b) -> CommRing.req(CR, f(e, k), CommRing.rzero(CR)),
  +e: E, +b: Nat, +n: Nat, +hle: N.NatLe(n, b)) ->
  CommRing.req(CR, rsum_env(~CR, ~E, ~f, e, n), CommRing.rzero(CR)):
  match n hle:
    case 0n _: CommRing.req_refl(CR, CommRing.rzero(CR))
    case 1n+m +hle1:
      +ih = rsum_zero.le(~CR, ~E, ~f, ~hz, e, b, m, nat_le_of_succ_le(m, b, hle1))
      +hlast = hz(e, b, m, nat_lt_of_succ_le(m, b, hle1))
      CommRing.req_trans(CR, CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, m), f(e, m)),
        CommRing.radd(CR, CommRing.rzero(CR), CommRing.rzero(CR)), CommRing.rzero(CR),
        CommRing.radd_congr(CR, rsum_env(~CR, ~E, ~f, e, m), CommRing.rzero(CR), f(e, m), CommRing.rzero(CR), ih, hlast),
        CommRing.radd_zero_l(CR, CommRing.rzero(CR)))

def rsum_zero(~CR: CommRing, ~E: Data,
  ~f: E -> Nat -> CommRing.Car(CR),
  ~hz: @+e: E -> @+b: Nat -> @+k: Nat -> N.NatLt(k, b) -> CommRing.req(CR, f(e, k), CommRing.rzero(CR)),
  +e: E, +n: Nat) ->
  CommRing.req(CR, rsum_env(~CR, ~E, ~f, e, n), CommRing.rzero(CR)):
  rsum_zero.le(~CR, ~E, ~f, ~hz, e, n, n, N.nat_le_refl(n))

def rsum_add(~CR: CommRing, ~E: Data,
  ~f: E -> Nat -> CommRing.Car(CR), ~g: E -> Nat -> CommRing.Car(CR), +e: E, +n: Nat) ->
  CommRing.req(CR, rsum_env(~CR, ~E, ~ee => k => CommRing.radd(CR, f(ee, k), g(ee, k)), e, n),
                   CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, n), rsum_env(~CR, ~E, ~g, e, n))):
  match n:
    case 0n: CommRing.req_sym(CR, CommRing.radd(CR, CommRing.rzero(CR), CommRing.rzero(CR)), CommRing.rzero(CR), CommRing.radd_zero_l(CR, CommRing.rzero(CR)))
    case 1n+m:
      +ih = rsum_add(~CR, ~E, ~f, ~g, e, m)
      CommRing.req_trans(CR, CommRing.radd(CR, rsum_env(~CR, ~E, ~ee => k => CommRing.radd(CR, f(ee, k), g(ee, k)), e, m), CommRing.radd(CR, f(e, m), g(e, m))),
        CommRing.radd(CR, CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, m), rsum_env(~CR, ~E, ~g, e, m)), CommRing.radd(CR, f(e, m), g(e, m))),
        CommRing.radd(CR, CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, m), f(e, m)), CommRing.radd(CR, rsum_env(~CR, ~E, ~g, e, m), g(e, m))),
        CommRing.radd_congr(CR, rsum_env(~CR, ~E, ~ee => k => CommRing.radd(CR, f(ee, k), g(ee, k)), e, m),
          CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, m), rsum_env(~CR, ~E, ~g, e, m)),
          CommRing.radd(CR, f(e, m), g(e, m)), CommRing.radd(CR, f(e, m), g(e, m)), ih, CommRing.req_refl(CR, CommRing.radd(CR, f(e, m), g(e, m)))),
        radd_swap_mid(~CR, rsum_env(~CR, ~E, ~f, e, m), rsum_env(~CR, ~E, ~g, e, m), f(e, m), g(e, m)))

def rsum_mul_l(~CR: CommRing, ~E: Data,
  ~c_of: E -> CommRing.Car(CR), ~f: E -> Nat -> CommRing.Car(CR), +e: E, +n: Nat) ->
  CommRing.req(CR, CommRing.rmul(CR, c_of(e), rsum_env(~CR, ~E, ~f, e, n)),
                   rsum_env(~CR, ~E, ~ee => k => CommRing.rmul(CR, c_of(ee), f(ee, k)), e, n)):
  match n:
    case 0n: rmul_zero_r(~CR, c_of(e))
    case 1n+m:
      CommRing.req_trans(CR, CommRing.rmul(CR, c_of(e), CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, m), f(e, m))),
        CommRing.radd(CR, CommRing.rmul(CR, c_of(e), rsum_env(~CR, ~E, ~f, e, m)), CommRing.rmul(CR, c_of(e), f(e, m))),
        CommRing.radd(CR, rsum_env(~CR, ~E, ~ee => k => CommRing.rmul(CR, c_of(ee), f(ee, k)), e, m), CommRing.rmul(CR, c_of(e), f(e, m))),
        CommRing.rmul_add_l(CR, c_of(e), rsum_env(~CR, ~E, ~f, e, m), f(e, m)),
        CommRing.radd_congr(CR, CommRing.rmul(CR, c_of(e), rsum_env(~CR, ~E, ~f, e, m)),
          rsum_env(~CR, ~E, ~ee => k => CommRing.rmul(CR, c_of(ee), f(ee, k)), e, m),
          CommRing.rmul(CR, c_of(e), f(e, m)), CommRing.rmul(CR, c_of(e), f(e, m)),
          rsum_mul_l(~CR, ~E, ~c_of, ~f, e, m), CommRing.req_refl(CR, CommRing.rmul(CR, c_of(e), f(e, m)))))

def rsum_congr2.le(~CR: CommRing, ~E1: Data, ~E2: Data,
  ~f1: E1 -> Nat -> CommRing.Car(CR), ~f2: E2 -> Nat -> CommRing.Car(CR),
  ~h: @+e1: E1 -> @+e2: E2 -> @+b: Nat -> @+k: Nat -> N.NatLt(k, b) -> CommRing.req(CR, f1(e1, k), f2(e2, k)),
  +e1: E1, +e2: E2, +b: Nat, +n: Nat, +hle: N.NatLe(n, b)) ->
  CommRing.req(CR, rsum_env(~CR, ~E1, ~f1, e1, n), rsum_env(~CR, ~E2, ~f2, e2, n)):
  match n hle:
    case 0n _: CommRing.req_refl(CR, CommRing.rzero(CR))
    case 1n+m +hle1:
      +ih = rsum_congr2.le(~CR, ~E1, ~E2, ~f1, ~f2, ~h, e1, e2, b, m, nat_le_of_succ_le(m, b, hle1))
      +hlast = h(e1, e2, b, m, nat_lt_of_succ_le(m, b, hle1))
      CommRing.radd_congr(CR, rsum_env(~CR, ~E1, ~f1, e1, m), rsum_env(~CR, ~E2, ~f2, e2, m), f1(e1, m), f2(e2, m), ih, hlast)

def rsum_congr2(~CR: CommRing, ~E1: Data, ~E2: Data,
  ~f1: E1 -> Nat -> CommRing.Car(CR), ~f2: E2 -> Nat -> CommRing.Car(CR),
  ~h: @+e1: E1 -> @+e2: E2 -> @+b: Nat -> @+k: Nat -> N.NatLt(k, b) -> CommRing.req(CR, f1(e1, k), f2(e2, k)),
  +e1: E1, +e2: E2, +n: Nat) ->
  CommRing.req(CR, rsum_env(~CR, ~E1, ~f1, e1, n), rsum_env(~CR, ~E2, ~f2, e2, n)):
  rsum_congr2.le(~CR, ~E1, ~E2, ~f1, ~f2, ~h, e1, e2, n, n, N.nat_le_refl(n))

def rsum_map_env(~CR: CommRing, ~E1: Data, ~E2: Data, ~proj: E1 -> E2,
  ~f: E2 -> Nat -> CommRing.Car(CR), +e1: E1, +n: Nat) ->
  CommRing.req(CR, rsum_env(~CR, ~E1, ~x => k => f(proj(x), k), e1, n), rsum_env(~CR, ~E2, ~f, proj(e1), n)):
  match n:
    case 0n: CommRing.req_refl(CR, CommRing.rzero(CR))
    case 1n+m:
      CommRing.radd_congr(CR,
        rsum_env(~CR, ~E1, ~x => k => f(proj(x), k), e1, m),
        rsum_env(~CR, ~E2, ~f, proj(e1), m),
        f(proj(e1), m), f(proj(e1), m),
        rsum_map_env(~CR, ~E1, ~E2, ~proj, ~f, e1, m),
        CommRing.req_refl(CR, f(proj(e1), m)))

def rsum_swap.zero(~CR: CommRing, ~E: Data, ~F: E -> Nat -> Nat -> CommRing.Car(CR), +e: E, +gN: Nat) ->
  CommRing.req(CR,
    rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, 0n}, gN),
    CommRing.rzero(CR)):
  match gN:
    case 0n: CommRing.req_refl(CR, CommRing.rzero(CR))
    case 1n+g1:
      +ih = rsum_swap.zero(~CR, ~E, ~F, e, g1)
      CommRing.req_trans(CR,
        CommRing.radd(CR, rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, 0n}, g1), CommRing.rzero(CR)),
        CommRing.radd(CR, CommRing.rzero(CR), CommRing.rzero(CR)), CommRing.rzero(CR),
        CommRing.radd_congr(CR,
          rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, 0n}, g1),
          CommRing.rzero(CR), CommRing.rzero(CR), CommRing.rzero(CR), ih, CommRing.req_refl(CR, CommRing.rzero(CR))),
        CommRing.radd_zero_l(CR, CommRing.rzero(CR)))

def rsum_swap.step(~CR: CommRing, ~E: Data, ~F: E -> Nat -> Nat -> CommRing.Car(CR), +e: E, +t1: Nat, +gN: Nat) ->
  CommRing.req(CR,
    CommRing.radd(CR,
      rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, t1}, gN),
      rsum_env(~CR, ~Pair2<E, Nat>, ~q => g => F(pair_fst(E, Nat, q), pair_snd(E, Nat, q), g), MkPair{e, t1}, gN)),
    rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, 1n+t1}, gN)):
  match gN:
    case 0n: CommRing.radd_zero_l(CR, CommRing.rzero(CR))
    case 1n+g1:
      +ih = rsum_swap.step(~CR, ~E, ~F, e, t1, g1)
      +sA = rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, t1}, g1)
      +tA = rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{e, g1}, t1)
      +sB = rsum_env(~CR, ~Pair2<E, Nat>, ~q => g => F(pair_fst(E, Nat, q), pair_snd(E, Nat, q), g), MkPair{e, t1}, g1)
      +tB = F(e, t1, g1)
      +sC = rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, 1n+t1}, g1)
      CommRing.req_trans(CR,
        CommRing.radd(CR, CommRing.radd(CR, sA, tA), CommRing.radd(CR, sB, tB)),
        CommRing.radd(CR, CommRing.radd(CR, sA, sB), CommRing.radd(CR, tA, tB)),
        CommRing.radd(CR, sC, CommRing.radd(CR, tA, tB)),
        radd_swap_mid(~CR, sA, tA, sB, tB),
        CommRing.radd_congr(CR, CommRing.radd(CR, sA, sB), sC, CommRing.radd(CR, tA, tB), CommRing.radd(CR, tA, tB),
          ih, CommRing.req_refl(CR, CommRing.radd(CR, tA, tB))))

def rsum_swap(~CR: CommRing, ~E: Data, ~F: E -> Nat -> Nat -> CommRing.Car(CR), +e: E, +tN: Nat, +gN: Nat) ->
  CommRing.req(CR,
    rsum_env(~CR, ~Pair2<E, Nat>, ~p => t => rsum_env(~CR, ~Pair2<E, Nat>, ~q => g => F(pair_fst(E, Nat, q), pair_snd(E, Nat, q), g), MkPair{pair_fst(E, Nat, p), t}, pair_snd(E, Nat, p)), MkPair{e, gN}, tN),
    rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, tN}, gN)):
  match tN:
    case 0n:
      CommRing.req_sym(CR,
        rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, 0n}, gN),
        CommRing.rzero(CR), rsum_swap.zero(~CR, ~E, ~F, e, gN))
    case 1n+t1:
      +ih = rsum_swap(~CR, ~E, ~F, e, t1, gN)
      CommRing.req_trans(CR,
        CommRing.radd(CR,
          rsum_env(~CR, ~Pair2<E, Nat>, ~p => t => rsum_env(~CR, ~Pair2<E, Nat>, ~q => g => F(pair_fst(E, Nat, q), pair_snd(E, Nat, q), g), MkPair{pair_fst(E, Nat, p), t}, pair_snd(E, Nat, p)), MkPair{e, gN}, t1),
          rsum_env(~CR, ~Pair2<E, Nat>, ~q => g => F(pair_fst(E, Nat, q), pair_snd(E, Nat, q), g), MkPair{e, t1}, gN)),
        CommRing.radd(CR,
          rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, t1}, gN),
          rsum_env(~CR, ~Pair2<E, Nat>, ~q => g => F(pair_fst(E, Nat, q), pair_snd(E, Nat, q), g), MkPair{e, t1}, gN)),
        rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, 1n+t1}, gN),
        CommRing.radd_congr(CR,
          rsum_env(~CR, ~Pair2<E, Nat>, ~p => t => rsum_env(~CR, ~Pair2<E, Nat>, ~q => g => F(pair_fst(E, Nat, q), pair_snd(E, Nat, q), g), MkPair{pair_fst(E, Nat, p), t}, pair_snd(E, Nat, p)), MkPair{e, gN}, t1),
          rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => rsum_env(~CR, ~Pair2<E, Nat>, ~q => t => F(pair_fst(E, Nat, q), t, pair_snd(E, Nat, q)), MkPair{pair_fst(E, Nat, p), g}, pair_snd(E, Nat, p)), MkPair{e, t1}, gN),
          rsum_env(~CR, ~Pair2<E, Nat>, ~q => g => F(pair_fst(E, Nat, q), pair_snd(E, Nat, q), g), MkPair{e, t1}, gN),
          rsum_env(~CR, ~Pair2<E, Nat>, ~q => g => F(pair_fst(E, Nat, q), pair_snd(E, Nat, q), g), MkPair{e, t1}, gN),
          ih, CommRing.req_refl(CR, rsum_env(~CR, ~Pair2<E, Nat>, ~q => g => F(pair_fst(E, Nat, q), pair_snd(E, Nat, q), g), MkPair{e, t1}, gN))),
        rsum_swap.step(~CR, ~E, ~F, e, t1, gN))

# Kronecker-delta sum extraction: if `f(e, g) = 0` for all `g < n_of(e)` with `g != g0_of(e)`, then `sum_{g<n_of(e)} f(e, g) = f(e, g0_of(e))`
def rsum_kronecker.zero_below(~CR: CommRing, ~E: Data, ~n_of: E -> Nat, ~g0_of: E -> Nat,
  ~f: E -> Nat -> CommRing.Car(CR),
  ~hz: @+e: E -> @+g: Nat -> N.NatLt(g, n_of(e)) -> B.Not({g == g0_of(e) : Nat}) -> CommRing.req(CR, f(e, g), CommRing.rzero(CR)),
  +e: E, +m: Nat, +hle: N.NatLe(m, n_of(e)), +heq: {g0_of(e) == m : Nat}, +k: Nat, +hk: N.NatLe(k, m)) ->
  CommRing.req(CR, rsum_env(~CR, ~E, ~f, e, k), CommRing.rzero(CR)):
  match k hk:
    case 0n _: CommRing.req_refl(CR, CommRing.rzero(CR))
    case 1n+k1 +hk1:
      +ih = rsum_kronecker.zero_below(~CR, ~E, ~n_of, ~g0_of, ~f, ~hz, e, m, hle, heq, k1, nat_le_of_succ_le(k1, m, hk1))
      +hk1_lt_m = nat_lt_of_succ_le(k1, m, hk1)
      +hlast = hz(e, k1, nat_lt_le_trans(k1, m, n_of(e), hk1_lt_m, hle),
        hk1_g0 => N.nat_lt_irrefl(m, nat_lt_rew_l(k1, m, m, Equal.trans(Nat, k1, g0_of(e), m, hk1_g0, heq), hk1_lt_m)))
      CommRing.req_trans(CR, CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, k1), f(e, k1)),
        CommRing.radd(CR, CommRing.rzero(CR), CommRing.rzero(CR)), CommRing.rzero(CR),
        CommRing.radd_congr(CR, rsum_env(~CR, ~E, ~f, e, k1), CommRing.rzero(CR), f(e, k1), CommRing.rzero(CR), ih, hlast),
        CommRing.radd_zero_l(CR, CommRing.rzero(CR)))

def rsum_kronecker.step(~CR: CommRing, ~E: Data, ~n_of: E -> Nat, ~g0_of: E -> Nat,
  ~f: E -> Nat -> CommRing.Car(CR),
  ~hz: @+e: E -> @+g: Nat -> N.NatLt(g, n_of(e)) -> B.Not({g == g0_of(e) : Nat}) -> CommRing.req(CR, f(e, g), CommRing.rzero(CR)),
  +e: E, +m: Nat, +hle1: N.NatLe(1n+m, n_of(e)), hg0: N.NatLt(g0_of(e), 1n+m),
  ih: N.NatLe(m, n_of(e)) -> N.NatLt(g0_of(e), m) -> CommRing.req(CR, rsum_env(~CR, ~E, ~f, e, m), f(e, g0_of(e))),
  cmp: B.POr<&2, &2, {g0_of(e) == m : Nat}, B.POr<&2, &2, N.NatLt(g0_of(e), m), N.NatLt(m, g0_of(e))>>) ->
  CommRing.req(CR, CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, m), f(e, m)), f(e, g0_of(e))):
  match cmp:
    case B.OrL{+heq}:
      +hsum0 = rsum_kronecker.zero_below(~CR, ~E, ~n_of, ~g0_of, ~f, ~hz, e, m, nat_le_of_succ_le(m, n_of(e), hle1), heq, m, N.nat_le_refl(m))
      +hfm_req = req_of_eq(~CR, f(e, m), f(e, g0_of(e)), Equal.cong(Nat, CommRing.Car(CR), k => f(e, k), m, g0_of(e), Equal.sym(Nat, g0_of(e), m, heq)))
      CommRing.req_trans(CR, CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, m), f(e, m)), CommRing.radd(CR, CommRing.rzero(CR), f(e, g0_of(e))), f(e, g0_of(e)),
        CommRing.radd_congr(CR, rsum_env(~CR, ~E, ~f, e, m), CommRing.rzero(CR), f(e, m), f(e, g0_of(e)), hsum0, hfm_req),
        CommRing.radd_zero_l(CR, f(e, g0_of(e))))
    case B.OrR{B.OrL{+hlt_m}}:
      +hsub = ih(nat_le_of_succ_le(m, n_of(e), hle1), hlt_m)
      +hfm0 = hz(e, m, nat_lt_of_succ_le(m, n_of(e), hle1),
        hm_g0 => N.nat_lt_irrefl(m, nat_lt_rew_l(g0_of(e), m, m, Equal.sym(Nat, m, g0_of(e), hm_g0), hlt_m)))
      CommRing.req_trans(CR, CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, m), f(e, m)), CommRing.radd(CR, f(e, g0_of(e)), CommRing.rzero(CR)), f(e, g0_of(e)),
        CommRing.radd_congr(CR, rsum_env(~CR, ~E, ~f, e, m), f(e, g0_of(e)), f(e, m), CommRing.rzero(CR), hsub, hfm0),
        radd_zero_r(~CR, f(e, g0_of(e))))
    case B.OrR{B.OrR{hgt_m}}:
      B.Empty.elim(CommRing.req(CR, CommRing.radd(CR, rsum_env(~CR, ~E, ~f, e, m), f(e, m)), f(e, g0_of(e))),
        N.nat_lt_not_le(m, g0_of(e), hgt_m, nat_lt_succ_imp_le(g0_of(e), m, hg0)))

def rsum_kronecker.le(~CR: CommRing, ~E: Data, ~n_of: E -> Nat, ~g0_of: E -> Nat,
  ~f: E -> Nat -> CommRing.Car(CR),
  ~hz: @+e: E -> @+g: Nat -> N.NatLt(g, n_of(e)) -> B.Not({g == g0_of(e) : Nat}) -> CommRing.req(CR, f(e, g), CommRing.rzero(CR)),
  +e: E, +n: Nat, +hle: N.NatLe(n, n_of(e)), hg0: N.NatLt(g0_of(e), n)) ->
  CommRing.req(CR, rsum_env(~CR, ~E, ~f, e, n), f(e, g0_of(e))):
  match n hle hg0:
    case 0n _ B.ExIntro{+d, hd}:
      B.Empty.elim(CommRing.req(CR, CommRing.rzero(CR), f(e, g0_of(e))), N.nat_succ_ne_zero(Nat.add(g0_of(e), d), hd))
    case 1n+m +hle1 hg0_m:
      rsum_kronecker.step(~CR, ~E, ~n_of, ~g0_of, ~f, ~hz, e, m, hle1, hg0_m,
        hl => hg => rsum_kronecker.le(~CR, ~E, ~n_of, ~g0_of, ~f, ~hz, e, m, hl, hg),
        N.nat_trichotomy(g0_of(e), m))

def rsum_kronecker(~CR: CommRing, ~E: Data, ~n_of: E -> Nat, ~g0_of: E -> Nat,
  ~f: E -> Nat -> CommRing.Car(CR),
  ~hz: @+e: E -> @+g: Nat -> N.NatLt(g, n_of(e)) -> B.Not({g == g0_of(e) : Nat}) -> CommRing.req(CR, f(e, g), CommRing.rzero(CR)),
  +e: E, hg0: N.NatLt(g0_of(e), n_of(e))) ->
  CommRing.req(CR, rsum_env(~CR, ~E, ~f, e, n_of(e)), f(e, g0_of(e))):
  rsum_kronecker.le(~CR, ~E, ~n_of, ~g0_of, ~f, ~hz, e, n_of(e), N.nat_le_refl(n_of(e)), hg0)

# Exact Geometric Series Identity & Character Orthogonality
def geom_sum(~CR: CommRing, +w: CommRing.Car(CR), +n: Nat) -> CommRing.Car(CR):
  rsum_env(~CR, ~CommRing.Car(CR), ~ww => k => rpow(~CR, ww, k), w, n)

def geom_sum_identity(~CR: CommRing, +w: CommRing.Car(CR), +n: Nat) ->
  CommRing.req(CR, CommRing.rmul(CR, rsub(~CR, w, CommRing.rone(CR)), geom_sum(~CR, w, n)),
                   rsub(~CR, rpow(~CR, w, n), CommRing.rone(CR))):
  match n:
    case 0n:
      +one = CommRing.rone(CR)
      +wm1 = rsub(~CR, w, one)
      CommRing.req_trans(CR, CommRing.rmul(CR, wm1, CommRing.rzero(CR)), CommRing.rzero(CR), rsub(~CR, one, one),
        rmul_zero_r(~CR, wm1), CommRing.req_sym(CR, rsub(~CR, one, one), CommRing.rzero(CR), rsub_self(~CR, one)))
    case 1n+k:
      +one = CommRing.rone(CR)
      +wm1 = rsub(~CR, w, one)
      +wk = rpow(~CR, w, k)
      +wk1 = CommRing.rmul(CR, w, wk)
      +ih = geom_sum_identity(~CR, w, k)
      +s1 = CommRing.rmul_add_l(CR, wm1, geom_sum(~CR, w, k), wk)
      +s2 = CommRing.radd_congr(CR, CommRing.rmul(CR, wm1, geom_sum(~CR, w, k)), rsub(~CR, wk, one),
        CommRing.rmul(CR, wm1, wk), rsub(~CR, wk1, wk), ih,
        CommRing.req_trans(CR, CommRing.rmul(CR, wm1, wk), rsub(~CR, wk1, CommRing.rmul(CR, one, wk)), rsub(~CR, wk1, wk),
          rmul_sub_r(~CR, w, one, wk),
          rsub_congr(~CR, wk1, wk1, CommRing.rmul(CR, one, wk), wk, CommRing.req_refl(CR, wk1), CommRing.rmul_one_l(CR, wk))))
      # (wk - 1) + (wk1 - wk) == wk1 - 1
      +s3 = CommRing.req_trans(CR, CommRing.radd(CR, rsub(~CR, wk, one), rsub(~CR, wk1, wk)),
        CommRing.radd(CR, CommRing.radd(CR, wk, CommRing.rneg(CR, wk)), CommRing.radd(CR, wk1, CommRing.rneg(CR, one))),
        rsub(~CR, wk1, one),
        CommRing.req_trans(CR, CommRing.radd(CR, CommRing.radd(CR, wk, CommRing.rneg(CR, one)), CommRing.radd(CR, wk1, CommRing.rneg(CR, wk))),
          CommRing.radd(CR, CommRing.radd(CR, wk, CommRing.rneg(CR, one)), CommRing.radd(CR, CommRing.rneg(CR, wk), wk1)),
          CommRing.radd(CR, CommRing.radd(CR, wk, CommRing.rneg(CR, wk)), CommRing.radd(CR, wk1, CommRing.rneg(CR, one))),
          CommRing.radd_congr(CR, rsub(~CR, wk, one), rsub(~CR, wk, one),
            rsub(~CR, wk1, wk), CommRing.radd(CR, CommRing.rneg(CR, wk), wk1),
            CommRing.req_refl(CR, rsub(~CR, wk, one)), CommRing.radd_comm(CR, wk1, CommRing.rneg(CR, wk))),
          CommRing.req_trans(CR, CommRing.radd(CR, CommRing.radd(CR, wk, CommRing.rneg(CR, one)), CommRing.radd(CR, CommRing.rneg(CR, wk), wk1)),
            CommRing.radd(CR, CommRing.radd(CR, wk, CommRing.rneg(CR, wk)), CommRing.radd(CR, CommRing.rneg(CR, one), wk1)),
            CommRing.radd(CR, CommRing.radd(CR, wk, CommRing.rneg(CR, wk)), CommRing.radd(CR, wk1, CommRing.rneg(CR, one))),
            radd_swap_mid(~CR, wk, CommRing.rneg(CR, one), CommRing.rneg(CR, wk), wk1),
            CommRing.radd_congr(CR, CommRing.radd(CR, wk, CommRing.rneg(CR, wk)), CommRing.radd(CR, wk, CommRing.rneg(CR, wk)),
              CommRing.radd(CR, CommRing.rneg(CR, one), wk1), rsub(~CR, wk1, one),
              CommRing.req_refl(CR, CommRing.radd(CR, wk, CommRing.rneg(CR, wk))), CommRing.radd_comm(CR, CommRing.rneg(CR, one), wk1)))),
        CommRing.req_trans(CR, CommRing.radd(CR, CommRing.radd(CR, wk, CommRing.rneg(CR, wk)), rsub(~CR, wk1, one)),
          CommRing.radd(CR, CommRing.rzero(CR), rsub(~CR, wk1, one)), rsub(~CR, wk1, one),
          CommRing.radd_congr(CR, CommRing.radd(CR, wk, CommRing.rneg(CR, wk)), CommRing.rzero(CR),
            rsub(~CR, wk1, one), rsub(~CR, wk1, one), CommRing.radd_neg_r(CR, wk), CommRing.req_refl(CR, rsub(~CR, wk1, one))),
          CommRing.radd_zero_l(CR, rsub(~CR, wk1, one))))
      CommRing.req_trans(CR, CommRing.rmul(CR, wm1, CommRing.radd(CR, geom_sum(~CR, w, k), wk)),
        CommRing.radd(CR, CommRing.rmul(CR, wm1, geom_sum(~CR, w, k)), CommRing.rmul(CR, wm1, wk)),
        rsub(~CR, wk1, one), s1,
        CommRing.req_trans(CR, CommRing.radd(CR, CommRing.rmul(CR, wm1, geom_sum(~CR, w, k)), CommRing.rmul(CR, wm1, wk)),
          CommRing.radd(CR, rsub(~CR, wk, one), rsub(~CR, wk1, wk)), rsub(~CR, wk1, one), s2, s3))

def cyclic_ortho_one(~CR: CommRing, +w: CommRing.Car(CR), +n: Nat,
  +hw: CommRing.req(CR, w, CommRing.rone(CR))) -> CommRing.req(CR, geom_sum(~CR, w, n), rnat(~CR, n)):
  match n:
    case 0n: CommRing.req_refl(CR, CommRing.rzero(CR))
    case 1n+k:
      +ih = cyclic_ortho_one(~CR, w, k, hw)
      +hpow = CommRing.req_trans(CR, rpow(~CR, w, k), rpow(~CR, CommRing.rone(CR), k), CommRing.rone(CR),
        rpow_congr(~CR, w, CommRing.rone(CR), k, hw), rpow_one(~CR, k))
      CommRing.req_trans(CR, CommRing.radd(CR, geom_sum(~CR, w, k), rpow(~CR, w, k)),
        CommRing.radd(CR, rnat(~CR, k), CommRing.rone(CR)), CommRing.radd(CR, CommRing.rone(CR), rnat(~CR, k)),
        CommRing.radd_congr(CR, geom_sum(~CR, w, k), rnat(~CR, k), rpow(~CR, w, k), CommRing.rone(CR), ih, hpow),
        CommRing.radd_comm(CR, rnat(~CR, k), CommRing.rone(CR)))

def cyclic_ortho_zero(~CR: CommRing, ~D: IsDomain<CR>, +w: CommRing.Car(CR), +n: Nat,
  hroot: CommRing.req(CR, rpow(~CR, w, n), CommRing.rone(CR)),
  hne: B.Not(CommRing.req(CR, w, CommRing.rone(CR)))) -> CommRing.req(CR, geom_sum(~CR, w, n), CommRing.rzero(CR)):
  +one = CommRing.rone(CR)
  +wm1 = rsub(~CR, w, one)
  +hprod0 = CommRing.req_trans(CR, CommRing.rmul(CR, wm1, geom_sum(~CR, w, n)), rsub(~CR, rpow(~CR, w, n), one), CommRing.rzero(CR),
    geom_sum_identity(~CR, w, n),
    CommRing.req_trans(CR, rsub(~CR, rpow(~CR, w, n), one), rsub(~CR, one, one), CommRing.rzero(CR),
      rsub_congr(~CR, rpow(~CR, w, n), one, one, one, hroot, CommRing.req_refl(CR, one)),
      rsub_self(~CR, one)))
  IsDomain.mul_cancel_zero(CR, D, wm1, geom_sum(~CR, w, n), hprod0,
    hz => hne(rsub_eq_zero_imp_eq(~CR, w, one, hz)))

# Finite Fourier Inversion / Cyclic Twist Extraction over ANY `CommRing`:
#   sum_{t=0}^{N-1} chi_inv(t, g0) * (sum_{g=0}^{N-1} a(g) * chi(t, g)) == N * a(g0)
def twist_inner(~CR: CommRing, ~E: Data, ~a: E -> Nat -> CommRing.Car(CR), ~chi: E -> Nat -> Nat -> CommRing.Car(CR),
  +e: E, +n: Nat, +t: Nat) -> CommRing.Car(CR):
  rsum_env(~CR, ~Pair2<E, Nat>, ~p => g => CommRing.rmul(CR, a(pair_fst(E, Nat, p), g), chi(pair_fst(E, Nat, p), pair_snd(E, Nat, p), g)), MkPair{e, t}, n)

def twist_extract(~CR: CommRing, ~E: Data,
  ~a: E -> Nat -> CommRing.Car(CR),
  ~chi: E -> Nat -> Nat -> CommRing.Car(CR),
  ~chi_inv: E -> Nat -> Nat -> CommRing.Car(CR),
  +e: E, +n: Nat, +g0: Nat) -> CommRing.Car(CR):
  rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
    ~p => t => CommRing.rmul(CR,
      chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p)), t, pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p))),
      twist_inner(~CR, ~E, ~a, ~chi, pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p)), pair_snd(Pair2<E, Nat>, Nat, p), t)),
    MkPair{MkPair{e, g0}, n}, n)

def char_inner_prod(~CR: CommRing, ~E: Data,
  ~chi: E -> Nat -> Nat -> CommRing.Car(CR),
  ~chi_inv: E -> Nat -> Nat -> CommRing.Car(CR),
  +e: E, +n: Nat, +g0: Nat, +g: Nat) -> CommRing.Car(CR):
  rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
    ~p => t => CommRing.rmul(CR,
      chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p)), t, pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p))),
      chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p)), t, pair_snd(Pair2<E, Nat>, Nat, p))),
    MkPair{MkPair{e, g0}, g}, n)

def cyclic_twist_extraction.s1_g(~CR: CommRing, ~E: Data,
  ~a: E -> Nat -> CommRing.Car(CR), ~chi: E -> Nat -> Nat -> CommRing.Car(CR), ~chi_inv: E -> Nat -> Nat -> CommRing.Car(CR),
  +p: Pair2<Pair2<E, Nat>, Nat>, +t: Nat) -> CommRing.Car(CR):
  rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
    ~q => g => CommRing.rmul(CR,
      chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q), pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q))),
      CommRing.rmul(CR, a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), g),
        chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q), g))),
    MkPair{pair_fst(Pair2<E, Nat>, Nat, p), t}, pair_snd(Pair2<E, Nat>, Nat, p))

def cyclic_twist_extraction.s2_g(~CR: CommRing, ~E: Data,
  ~a: E -> Nat -> CommRing.Car(CR), ~chi: E -> Nat -> Nat -> CommRing.Car(CR), ~chi_inv: E -> Nat -> Nat -> CommRing.Car(CR),
  +p: Pair2<Pair2<E, Nat>, Nat>, +g: Nat) -> CommRing.Car(CR):
  rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
    ~q => t => CommRing.rmul(CR,
      chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q))),
      CommRing.rmul(CR, a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q)),
        chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(Pair2<E, Nat>, Nat, q)))),
    MkPair{pair_fst(Pair2<E, Nat>, Nat, p), g}, pair_snd(Pair2<E, Nat>, Nat, p))

def cyclic_twist_extraction.s3_g(~CR: CommRing, ~E: Data,
  ~a: E -> Nat -> CommRing.Car(CR), ~chi: E -> Nat -> Nat -> CommRing.Car(CR), ~chi_inv: E -> Nat -> Nat -> CommRing.Car(CR),
  +p: Pair2<Pair2<E, Nat>, Nat>, +g: Nat) -> CommRing.Car(CR):
  +e = pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p))
  +g0 = pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p))
  +n = pair_snd(Pair2<E, Nat>, Nat, p)
  CommRing.rmul(CR, a(e, g), char_inner_prod(~CR, ~E, ~chi, ~chi_inv, e, n, g0, g))

def cyclic_twist_extraction.s3_term(~CR: CommRing, ~E: Data,
  ~a: E -> Nat -> CommRing.Car(CR), ~chi: E -> Nat -> Nat -> CommRing.Car(CR), ~chi_inv: E -> Nat -> Nat -> CommRing.Car(CR),
  +p: Pair2<Pair2<E, Nat>, Nat>, +g: Nat) ->
  CommRing.req(CR, cyclic_twist_extraction.s2_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, g),
                   cyclic_twist_extraction.s3_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, g)):
  match p:
    case MkPair{MkPair{+ee, +gg0}, +nn}:
      +q0 = {MkPair{MkPair{ee, gg0}, g} : Pair2<Pair2<E, Nat>, Nat>}
      CommRing.req_trans(CR,
        rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
          ~q => t => CommRing.rmul(CR, chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q))),
            CommRing.rmul(CR, a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q)),
                              chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(Pair2<E, Nat>, Nat, q)))),
          q0, nn),
        rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
          ~q => t => CommRing.rmul(CR, a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q)),
            CommRing.rmul(CR, chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q))),
                              chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(Pair2<E, Nat>, Nat, q)))),
          q0, nn),
        CommRing.rmul(CR, a(ee, g), char_inner_prod(~CR, ~E, ~chi, ~chi_inv, ee, nn, gg0, g)),
        rsum_congr(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
          ~q => t => CommRing.rmul(CR, chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q))),
            CommRing.rmul(CR, a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q)),
                              chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(Pair2<E, Nat>, Nat, q)))),
          ~q => t => CommRing.rmul(CR, a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q)),
            CommRing.rmul(CR, chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q))),
                              chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(Pair2<E, Nat>, Nat, q)))),
          ~q => bb => t => _ =>
            +e1 = pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q))
            +g1 = pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q))
            +g2 = pair_snd(Pair2<E, Nat>, Nat, q)
            CommRing.req_trans(CR, CommRing.rmul(CR, chi_inv(e1, t, g1), CommRing.rmul(CR, a(e1, g2), chi(e1, t, g2))),
              CommRing.rmul(CR, CommRing.rmul(CR, chi_inv(e1, t, g1), a(e1, g2)), chi(e1, t, g2)),
              CommRing.rmul(CR, a(e1, g2), CommRing.rmul(CR, chi_inv(e1, t, g1), chi(e1, t, g2))),
              CommRing.req_sym(CR, CommRing.rmul(CR, CommRing.rmul(CR, chi_inv(e1, t, g1), a(e1, g2)), chi(e1, t, g2)),
                CommRing.rmul(CR, chi_inv(e1, t, g1), CommRing.rmul(CR, a(e1, g2), chi(e1, t, g2))),
                CommRing.rmul_assoc(CR, chi_inv(e1, t, g1), a(e1, g2), chi(e1, t, g2))),
              CommRing.req_trans(CR, CommRing.rmul(CR, CommRing.rmul(CR, chi_inv(e1, t, g1), a(e1, g2)), chi(e1, t, g2)),
                CommRing.rmul(CR, CommRing.rmul(CR, a(e1, g2), chi_inv(e1, t, g1)), chi(e1, t, g2)),
                CommRing.rmul(CR, a(e1, g2), CommRing.rmul(CR, chi_inv(e1, t, g1), chi(e1, t, g2))),
                CommRing.rmul_congr(CR, CommRing.rmul(CR, chi_inv(e1, t, g1), a(e1, g2)), CommRing.rmul(CR, a(e1, g2), chi_inv(e1, t, g1)),
                  chi(e1, t, g2), chi(e1, t, g2), CommRing.rmul_comm(CR, chi_inv(e1, t, g1), a(e1, g2)), CommRing.req_refl(CR, chi(e1, t, g2))),
                CommRing.rmul_assoc(CR, a(e1, g2), chi_inv(e1, t, g1), chi(e1, t, g2)))),
          q0, nn),
        CommRing.req_sym(CR, CommRing.rmul(CR, a(ee, g), char_inner_prod(~CR, ~E, ~chi, ~chi_inv, ee, nn, gg0, g)),
          rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
            ~q => t => CommRing.rmul(CR, a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q)),
              CommRing.rmul(CR, chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q))),
                                chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(Pair2<E, Nat>, Nat, q)))),
            q0, nn),
          rsum_mul_l(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
            ~q => a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q)),
            ~q => t => CommRing.rmul(CR, chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q))),
                                         chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), t, pair_snd(Pair2<E, Nat>, Nat, q))),
            q0, nn)))

def cyclic_twist_extraction(
  ~CR: CommRing,
  ~E: Data,
  ~a: E -> Nat -> CommRing.Car(CR),
  ~chi: E -> Nat -> Nat -> CommRing.Car(CR),
  ~chi_inv: E -> Nat -> Nat -> CommRing.Car(CR),
  ~hortho_ne: @+e: E -> @+n: Nat -> @+g0: Nat -> @+g: Nat ->
    N.NatLt(g, n) -> B.Not({g == g0 : Nat}) ->
    CommRing.req(CR, char_inner_prod(~CR, ~E, ~chi, ~chi_inv, e, n, g0, g), CommRing.rzero(CR)),
  +e: E, +n: Nat, +g0: Nat,
  hg0: N.NatLt(g0, n),
  hortho_eq: CommRing.req(CR, char_inner_prod(~CR, ~E, ~chi, ~chi_inv, e, n, g0, g0), rnat(~CR, n))
) ->
  CommRing.req(CR, twist_extract(~CR, ~E, ~a, ~chi, ~chi_inv, e, n, g0), CommRing.rmul(CR, rnat(~CR, n), a(e, g0))):
  +p0 = {MkPair{MkPair{e, g0}, n} : Pair2<Pair2<E, Nat>, Nat>}
  +s1 = rsum_congr(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
    ~p => t => CommRing.rmul(CR,
      chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p)), t, pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p))),
      twist_inner(~CR, ~E, ~a, ~chi, pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p)), pair_snd(Pair2<E, Nat>, Nat, p), t)),
    ~p => t => cyclic_twist_extraction.s1_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, t),
    ~p => b => t => _ =>
      +ee = pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p))
      +gg0 = pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p))
      +nn = pair_snd(Pair2<E, Nat>, Nat, p)
      +q0 = {MkPair{pair_fst(Pair2<E, Nat>, Nat, p), t} : Pair2<Pair2<E, Nat>, Nat>}
      +hmul = rsum_mul_l(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
        ~q => chi_inv(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q), pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q))),
        ~q => g => CommRing.rmul(CR, a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), g),
          chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q), g)),
        q0, nn)
      +hmap = rsum_map_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>, ~Pair2<E, Nat>,
        ~q => MkPair{pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q)},
        ~r => g => CommRing.rmul(CR, a(pair_fst(E, Nat, r), g), chi(pair_fst(E, Nat, r), pair_snd(E, Nat, r), g)),
        q0, nn)
      CommRing.req_trans(CR,
        CommRing.rmul(CR, chi_inv(ee, t, gg0), twist_inner(~CR, ~E, ~a, ~chi, ee, nn, t)),
        CommRing.rmul(CR, chi_inv(ee, t, gg0), rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
          ~q => g => CommRing.rmul(CR, a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), g),
            chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q), g)), q0, nn)),
        cyclic_twist_extraction.s1_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, t),
        CommRing.rmul_congr(CR, chi_inv(ee, t, gg0), chi_inv(ee, t, gg0),
          twist_inner(~CR, ~E, ~a, ~chi, ee, nn, t),
          rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
            ~q => g => CommRing.rmul(CR, a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), g),
              chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q), g)), q0, nn),
          CommRing.req_refl(CR, chi_inv(ee, t, gg0)),
          CommRing.req_sym(CR,
            rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
              ~q => g => CommRing.rmul(CR, a(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), g),
                chi(pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, q)), pair_snd(Pair2<E, Nat>, Nat, q), g)), q0, nn),
            twist_inner(~CR, ~E, ~a, ~chi, ee, nn, t), hmap)),
        hmul),
    p0, n)
  +s2 = rsum_swap(~CR, ~Pair2<E, Nat>,
    ~p => t => g => CommRing.rmul(CR, chi_inv(pair_fst(E, Nat, p), t, pair_snd(E, Nat, p)),
      CommRing.rmul(CR, a(pair_fst(E, Nat, p), g), chi(pair_fst(E, Nat, p), t, g))),
    MkPair{e, g0}, n, n)
  +s3 = rsum_congr(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
    ~p => g => cyclic_twist_extraction.s2_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, g),
    ~p => g => cyclic_twist_extraction.s3_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, g),
    ~p => b => g => _ => cyclic_twist_extraction.s3_term(~CR, ~E, ~a, ~chi, ~chi_inv, p, g),
    p0, n)
  +s4 = rsum_kronecker(~CR, ~Pair2<Pair2<E, Nat>, Nat>,
    ~p => pair_snd(Pair2<E, Nat>, Nat, p),
    ~p => pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p)),
    ~p => g => cyclic_twist_extraction.s3_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, g),
    ~p => g => hlt => hne =>
      +ee = pair_fst(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p))
      +gg0 = pair_snd(E, Nat, pair_fst(Pair2<E, Nat>, Nat, p))
      +nn = pair_snd(Pair2<E, Nat>, Nat, p)
      CommRing.req_trans(CR, CommRing.rmul(CR, a(ee, g), char_inner_prod(~CR, ~E, ~chi, ~chi_inv, ee, nn, gg0, g)),
        CommRing.rmul(CR, a(ee, g), CommRing.rzero(CR)), CommRing.rzero(CR),
        CommRing.rmul_congr(CR, a(ee, g), a(ee, g), char_inner_prod(~CR, ~E, ~chi, ~chi_inv, ee, nn, gg0, g), CommRing.rzero(CR),
          CommRing.req_refl(CR, a(ee, g)), hortho_ne(ee, nn, gg0, g, hlt, hne)),
        rmul_zero_r(~CR, a(ee, g))),
    p0, hg0)
  +s5 = CommRing.req_trans(CR, CommRing.rmul(CR, a(e, g0), char_inner_prod(~CR, ~E, ~chi, ~chi_inv, e, n, g0, g0)),
    CommRing.rmul(CR, a(e, g0), rnat(~CR, n)), CommRing.rmul(CR, rnat(~CR, n), a(e, g0)),
    CommRing.rmul_congr(CR, a(e, g0), a(e, g0), char_inner_prod(~CR, ~E, ~chi, ~chi_inv, e, n, g0, g0), rnat(~CR, n),
      CommRing.req_refl(CR, a(e, g0)), hortho_eq),
    CommRing.rmul_comm(CR, a(e, g0), rnat(~CR, n)))
  CommRing.req_trans(CR,
    twist_extract(~CR, ~E, ~a, ~chi, ~chi_inv, e, n, g0),
    rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>, ~p => t => cyclic_twist_extraction.s1_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, t), p0, n),
    CommRing.rmul(CR, rnat(~CR, n), a(e, g0)), s1,
    CommRing.req_trans(CR,
      rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>, ~p => t => cyclic_twist_extraction.s1_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, t), p0, n),
      rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>, ~p => g => cyclic_twist_extraction.s2_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, g), p0, n),
      CommRing.rmul(CR, rnat(~CR, n), a(e, g0)), s2,
      CommRing.req_trans(CR,
        rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>, ~p => g => cyclic_twist_extraction.s2_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, g), p0, n),
        rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>, ~p => g => cyclic_twist_extraction.s3_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, g), p0, n),
        CommRing.rmul(CR, rnat(~CR, n), a(e, g0)), s3,
        CommRing.req_trans(CR,
          rsum_env(~CR, ~Pair2<Pair2<E, Nat>, Nat>, ~p => g => cyclic_twist_extraction.s3_g(~CR, ~E, ~a, ~chi, ~chi_inv, p, g), p0, n),
          cyclic_twist_extraction.s3_g(~CR, ~E, ~a, ~chi, ~chi_inv, p0, g0),
          CommRing.rmul(CR, rnat(~CR, n), a(e, g0)), s4, s5))))

# Primitive N-th root of unity -> cyclic character orthogonality bridge
def rpow_exp_eq(~CR: CommRing, +w: CommRing.Car(CR), +e1: Nat, +e2: Nat, h: {e1 == e2 : Nat}) ->
  CommRing.req(CR, rpow(~CR, w, e1), rpow(~CR, w, e2)):
  req_of_eq(~CR, rpow(~CR, w, e1), rpow(~CR, w, e2), Equal.cong(Nat, CommRing.Car(CR), e => rpow(~CR, w, e), e1, e2, h))

def rpow_mod_root(~CR: CommRing, +w: CommRing.Car(CR), +n: Nat, +e: Nat,
  hroot: CommRing.req(CR, rpow(~CR, w, n), CommRing.rone(CR))) ->
  CommRing.req(CR, rpow(~CR, w, e), rpow(~CR, w, mod_red(n, e))):
  +q = div_quot(n, e)
  +r = mod_red(n, e)
  +he1 = rpow_exp_eq(~CR, w, e, Nat.add(N.nat_mul(n, q), r), Equal.sym(Nat, Nat.add(N.nat_mul(n, q), r), e, mod_red_spec(n, e)))
  +hnq = CommRing.req_trans(CR, rpow(~CR, w, N.nat_mul(n, q)), rpow(~CR, rpow(~CR, w, n), q), CommRing.rone(CR),
    CommRing.req_trans(CR, rpow(~CR, w, N.nat_mul(n, q)), rpow(~CR, w, N.nat_mul(q, n)), rpow(~CR, rpow(~CR, w, n), q),
      rpow_exp_eq(~CR, w, N.nat_mul(n, q), N.nat_mul(q, n), N.nat_mul_comm(n, q)),
      rpow_mul(~CR, w, q, n)),
    CommRing.req_trans(CR, rpow(~CR, rpow(~CR, w, n), q), rpow(~CR, CommRing.rone(CR), q), CommRing.rone(CR),
      rpow_congr(~CR, rpow(~CR, w, n), CommRing.rone(CR), q, hroot), rpow_one(~CR, q)))
  CommRing.req_trans(CR, rpow(~CR, w, e), rpow(~CR, w, Nat.add(N.nat_mul(n, q), r)), rpow(~CR, w, r), he1,
    CommRing.req_trans(CR, rpow(~CR, w, Nat.add(N.nat_mul(n, q), r)),
      CommRing.rmul(CR, rpow(~CR, w, N.nat_mul(n, q)), rpow(~CR, w, r)), rpow(~CR, w, r),
      rpow_add(~CR, w, N.nat_mul(n, q), r),
      CommRing.req_trans(CR, CommRing.rmul(CR, rpow(~CR, w, N.nat_mul(n, q)), rpow(~CR, w, r)),
        CommRing.rmul(CR, CommRing.rone(CR), rpow(~CR, w, r)), rpow(~CR, w, r),
        CommRing.rmul_congr(CR, rpow(~CR, w, N.nat_mul(n, q)), CommRing.rone(CR), rpow(~CR, w, r), rpow(~CR, w, r),
          hnq, CommRing.req_refl(CR, rpow(~CR, w, r))),
        CommRing.rmul_one_l(CR, rpow(~CR, w, r)))))

def root_chi(~CR: CommRing, +p: Pair2<CommRing.Car(CR), Nat>, +t: Nat, +g: Nat) -> CommRing.Car(CR):
  rpow(~CR, pair_fst(CommRing.Car(CR), Nat, p), N.nat_mul(t, g))

def root_chi_inv(~CR: CommRing, +p: Pair2<CommRing.Car(CR), Nat>, +t: Nat, +g: Nat) -> CommRing.Car(CR):
  rpow(~CR, pair_fst(CommRing.Car(CR), Nat, p), N.nat_mul(t, nat_sub(pair_snd(CommRing.Car(CR), Nat, p), g)))

type RootOrthoEnv<-CR: CommRing> is Data:
  ROE{
    w: CommRing.Car(CR),
    n: Nat,
    g0: Nat,
    g: Nat,
    hroot: CommRing.req(CR, rpow(~CR, w, n), CommRing.rone(CR)),
    hg0: N.NatLt(g0, n)
  }

def roe_w(-CR: CommRing, r: RootOrthoEnv<CR>) -> CommRing.Car(CR): match r: case ROE{w, _, _, _, _, _}: w
def roe_n(-CR: CommRing, r: RootOrthoEnv<CR>) -> Nat: match r: case ROE{_, n, _, _, _, _}: n
def roe_g0(-CR: CommRing, r: RootOrthoEnv<CR>) -> Nat: match r: case ROE{_, _, g0, _, _, _}: g0
def roe_g(-CR: CommRing, r: RootOrthoEnv<CR>) -> Nat: match r: case ROE{_, _, _, g, _, _}: g

def cyclic_char_ortho_eq.term(~CR: CommRing, +r: RootOrthoEnv<CR>, +t: Nat) ->
  CommRing.req(CR,
    CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))),
                      rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g0(CR, r)))),
    rpow(~CR, CommRing.rone(CR), t)):
  match r:
    case ROE{+w, +n, +g0, _, +hroot, hg0}:
      +hsub = nat_add_sub_of_le(n, g0, N.nat_le_of_lt(g0, n, hg0))
      +hexp = Equal.trans(Nat, Nat.add(N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g0)),
        N.nat_mul(t, Nat.add(nat_sub(n, g0), g0)), N.nat_mul(t, n),
        Equal.sym(Nat, N.nat_mul(t, Nat.add(nat_sub(n, g0), g0)), Nat.add(N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g0)),
          N.nat_mul_add_l(t, nat_sub(n, g0), g0)),
        Equal.cong(Nat, Nat, s => N.nat_mul(t, s), Nat.add(nat_sub(n, g0), g0), n,
          Equal.trans(Nat, Nat.add(nat_sub(n, g0), g0), Nat.add(g0, nat_sub(n, g0)), n, N.nat_add_comm(nat_sub(n, g0), g0), hsub)))
      +h1 = CommRing.req_sym(CR, rpow(~CR, w, Nat.add(N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g0))),
        CommRing.rmul(CR, rpow(~CR, w, N.nat_mul(t, nat_sub(n, g0))), rpow(~CR, w, N.nat_mul(t, g0))),
        rpow_add(~CR, w, N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g0)))
      +h2 = rpow_exp_eq(~CR, w, Nat.add(N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g0)), N.nat_mul(t, n), hexp)
      +h3 = CommRing.req_trans(CR, rpow(~CR, w, N.nat_mul(t, n)), rpow(~CR, rpow(~CR, w, n), t), rpow(~CR, CommRing.rone(CR), t),
        rpow_mul(~CR, w, t, n), rpow_congr(~CR, rpow(~CR, w, n), CommRing.rone(CR), t, hroot))
      CommRing.req_trans(CR, CommRing.rmul(CR, rpow(~CR, w, N.nat_mul(t, nat_sub(n, g0))), rpow(~CR, w, N.nat_mul(t, g0))),
        rpow(~CR, w, Nat.add(N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g0))), rpow(~CR, CommRing.rone(CR), t), h1,
        CommRing.req_trans(CR, rpow(~CR, w, Nat.add(N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g0))), rpow(~CR, w, N.nat_mul(t, n)), rpow(~CR, CommRing.rone(CR), t), h2, h3))

def cyclic_char_ortho_eq(~CR: CommRing, +w: CommRing.Car(CR), +n: Nat, +g0: Nat,
  hg0: N.NatLt(g0, n), +hroot: CommRing.req(CR, rpow(~CR, w, n), CommRing.rone(CR))) ->
  CommRing.req(CR, char_inner_prod(~CR, ~Pair2<CommRing.Car(CR), Nat>, ~p => t => g => root_chi(~CR, p, t, g), ~p => t => g => root_chi_inv(~CR, p, t, g), MkPair{w, n}, n, g0, g0),
                   rnat(~CR, n)):
  +env = {ROE{w, n, g0, g0, hroot, hg0} : RootOrthoEnv<CR>}
  +hmap_l = rsum_map_env(~CR, ~RootOrthoEnv<CR>, ~Pair2<Pair2<Pair2<CommRing.Car(CR), Nat>, Nat>, Nat>,
    ~r => MkPair{MkPair{MkPair{roe_w(CR, r), roe_n(CR, r)}, roe_g0(CR, r)}, roe_g0(CR, r)},
    ~p => t => CommRing.rmul(CR,
      root_chi_inv(~CR, pair_fst(Pair2<CommRing.Car(CR), Nat>, Nat, pair_fst(Pair2<Pair2<CommRing.Car(CR), Nat>, Nat>, Nat, p)), t, pair_snd(Pair2<CommRing.Car(CR), Nat>, Nat, pair_fst(Pair2<Pair2<CommRing.Car(CR), Nat>, Nat>, Nat, p))),
      root_chi(~CR, pair_fst(Pair2<CommRing.Car(CR), Nat>, Nat, pair_fst(Pair2<Pair2<CommRing.Car(CR), Nat>, Nat>, Nat, p)), t, pair_snd(Pair2<Pair2<CommRing.Car(CR), Nat>, Nat>, Nat, p))),
    env, n)
  +hsum = rsum_congr(~CR, ~RootOrthoEnv<CR>,
    ~r => t => CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))),
                                 rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g0(CR, r)))),
    ~r => t => rpow(~CR, CommRing.rone(CR), t),
    ~r => b => t => _ => cyclic_char_ortho_eq.term(~CR, r, t),
    env, n)
  +hmap_r = rsum_map_env(~CR, ~RootOrthoEnv<CR>, ~CommRing.Car(CR),
    ~_ => CommRing.rone(CR),
    ~ww => t => rpow(~CR, ww, t),
    env, n)
  CommRing.req_trans(CR,
    char_inner_prod(~CR, ~Pair2<CommRing.Car(CR), Nat>, ~p => t => g => root_chi(~CR, p, t, g), ~p => t => g => root_chi_inv(~CR, p, t, g), MkPair{w, n}, n, g0, g0),
    rsum_env(~CR, ~RootOrthoEnv<CR>, ~r => t => CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))), rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g0(CR, r)))), env, n),
    rnat(~CR, n),
    CommRing.req_sym(CR,
      rsum_env(~CR, ~RootOrthoEnv<CR>, ~r => t => CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))), rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g0(CR, r)))), env, n),
      char_inner_prod(~CR, ~Pair2<CommRing.Car(CR), Nat>, ~p => t => g => root_chi(~CR, p, t, g), ~p => t => g => root_chi_inv(~CR, p, t, g), MkPair{w, n}, n, g0, g0),
      hmap_l),
    CommRing.req_trans(CR,
      rsum_env(~CR, ~RootOrthoEnv<CR>, ~r => t => CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))), rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g0(CR, r)))), env, n),
      geom_sum(~CR, CommRing.rone(CR), n),
      rnat(~CR, n),
      CommRing.req_trans(CR,
        rsum_env(~CR, ~RootOrthoEnv<CR>, ~r => t => CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))), rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g0(CR, r)))), env, n),
        rsum_env(~CR, ~RootOrthoEnv<CR>, ~r => t => rpow(~CR, CommRing.rone(CR), t), env, n),
        geom_sum(~CR, CommRing.rone(CR), n), hsum, hmap_r),
      cyclic_ortho_one(~CR, CommRing.rone(CR), n, CommRing.req_refl(CR, CommRing.rone(CR)))))

def cyclic_char_ortho_ne.term(~CR: CommRing, +r: RootOrthoEnv<CR>, +t: Nat) ->
  CommRing.req(CR,
    CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))),
                      rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g(CR, r)))),
    rpow(~CR, rpow(~CR, roe_w(CR, r), mod_red(roe_n(CR, r), Nat.add(nat_sub(roe_n(CR, r), roe_g0(CR, r)), roe_g(CR, r)))), t)):
  match r:
    case ROE{+w, +n, +g0, +g, +hroot, _}:
      +s = Nat.add(nat_sub(n, g0), g)
      +d = mod_red(n, s)
      +wd = rpow(~CR, w, d)
      +h1 = CommRing.req_sym(CR, rpow(~CR, w, Nat.add(N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g))),
        CommRing.rmul(CR, rpow(~CR, w, N.nat_mul(t, nat_sub(n, g0))), rpow(~CR, w, N.nat_mul(t, g))),
        rpow_add(~CR, w, N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g)))
      +hexp = Equal.sym(Nat, N.nat_mul(t, s), Nat.add(N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g)), N.nat_mul_add_l(t, nat_sub(n, g0), g))
      +h2 = rpow_exp_eq(~CR, w, Nat.add(N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g)), N.nat_mul(t, s), hexp)
      +h3 = CommRing.req_trans(CR, rpow(~CR, w, N.nat_mul(t, s)), rpow(~CR, rpow(~CR, w, s), t), rpow(~CR, wd, t),
        rpow_mul(~CR, w, t, s), rpow_congr(~CR, rpow(~CR, w, s), wd, t, rpow_mod_root(~CR, w, n, s, hroot)))
      CommRing.req_trans(CR, CommRing.rmul(CR, rpow(~CR, w, N.nat_mul(t, nat_sub(n, g0))), rpow(~CR, w, N.nat_mul(t, g))),
        rpow(~CR, w, Nat.add(N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g))), rpow(~CR, wd, t), h1,
        CommRing.req_trans(CR, rpow(~CR, w, Nat.add(N.nat_mul(t, nat_sub(n, g0)), N.nat_mul(t, g))), rpow(~CR, w, N.nat_mul(t, s)), rpow(~CR, wd, t), h2, h3))

def cyclic_char_ortho_ne(~CR: CommRing, ~D: IsDomain<CR>, +w: CommRing.Car(CR), +n: Nat, +g0: Nat, +g: Nat,
  +hn: N.NatLe(1n, n), +hg0: N.NatLt(g0, n), hg: N.NatLt(g, n), hne: B.Not({g == g0 : Nat}),
  +hroot: CommRing.req(CR, rpow(~CR, w, n), CommRing.rone(CR)),
  hprim: @+k: Nat -> N.NatLe(1n, k) -> N.NatLt(k, n) -> B.Not(CommRing.req(CR, rpow(~CR, w, k), CommRing.rone(CR)))) ->
  CommRing.req(CR, char_inner_prod(~CR, ~Pair2<CommRing.Car(CR), Nat>, ~p => t => gg => root_chi(~CR, p, t, gg), ~p => t => gg => root_chi_inv(~CR, p, t, gg), MkPair{w, n}, n, g0, g),
                   CommRing.rzero(CR)):
  +s = Nat.add(nat_sub(n, g0), g)
  +d = mod_red(n, s)
  +wd = rpow(~CR, w, d)
  +env = {ROE{w, n, g0, g, hroot, hg0} : RootOrthoEnv<CR>}
  +hmap_l = rsum_map_env(~CR, ~RootOrthoEnv<CR>, ~Pair2<Pair2<Pair2<CommRing.Car(CR), Nat>, Nat>, Nat>,
    ~r => MkPair{MkPair{MkPair{roe_w(CR, r), roe_n(CR, r)}, roe_g0(CR, r)}, roe_g(CR, r)},
    ~p => t => CommRing.rmul(CR,
      root_chi_inv(~CR, pair_fst(Pair2<CommRing.Car(CR), Nat>, Nat, pair_fst(Pair2<Pair2<CommRing.Car(CR), Nat>, Nat>, Nat, p)), t, pair_snd(Pair2<CommRing.Car(CR), Nat>, Nat, pair_fst(Pair2<Pair2<CommRing.Car(CR), Nat>, Nat>, Nat, p))),
      root_chi(~CR, pair_fst(Pair2<CommRing.Car(CR), Nat>, Nat, pair_fst(Pair2<Pair2<CommRing.Car(CR), Nat>, Nat>, Nat, p)), t, pair_snd(Pair2<Pair2<CommRing.Car(CR), Nat>, Nat>, Nat, p))),
    env, n)
  +hsum = rsum_congr(~CR, ~RootOrthoEnv<CR>,
    ~r => t => CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))),
                                 rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g(CR, r)))),
    ~r => t => rpow(~CR, rpow(~CR, roe_w(CR, r), mod_red(roe_n(CR, r), Nat.add(nat_sub(roe_n(CR, r), roe_g0(CR, r)), roe_g(CR, r)))), t),
    ~r => b => t => _ => cyclic_char_ortho_ne.term(~CR, r, t),
    env, n)
  +hmap_r = rsum_map_env(~CR, ~RootOrthoEnv<CR>, ~CommRing.Car(CR),
    ~r => rpow(~CR, roe_w(CR, r), mod_red(roe_n(CR, r), Nat.add(nat_sub(roe_n(CR, r), roe_g0(CR, r)), roe_g(CR, r)))),
    ~ww => t => rpow(~CR, ww, t),
    env, n)
  +hwd_root = CommRing.req_trans(CR, rpow(~CR, wd, n), rpow(~CR, w, N.nat_mul(n, d)), CommRing.rone(CR),
    CommRing.req_sym(CR, rpow(~CR, w, N.nat_mul(n, d)), rpow(~CR, wd, n), rpow_mul(~CR, w, n, d)),
    CommRing.req_trans(CR, rpow(~CR, w, N.nat_mul(n, d)), rpow(~CR, rpow(~CR, w, n), d), CommRing.rone(CR),
      CommRing.req_trans(CR, rpow(~CR, w, N.nat_mul(n, d)), rpow(~CR, w, N.nat_mul(d, n)), rpow(~CR, rpow(~CR, w, n), d),
        rpow_exp_eq(~CR, w, N.nat_mul(n, d), N.nat_mul(d, n), N.nat_mul_comm(n, d)),
        rpow_mul(~CR, w, d, n)),
      CommRing.req_trans(CR, rpow(~CR, rpow(~CR, w, n), d), rpow(~CR, CommRing.rone(CR), d), CommRing.rone(CR),
        rpow_congr(~CR, rpow(~CR, w, n), CommRing.rone(CR), d, hroot), rpow_one(~CR, d))))
  hd_ne0 = {hd0 =>
    +hsub = nat_add_sub_of_le(n, g0, N.nat_le_of_lt(g0, n, hg0))
    +hsn = Equal.trans(Nat, Nat.add(g0, s), Nat.add(n, g), Nat.add(g, n),
      Equal.trans(Nat, Nat.add(g0, Nat.add(nat_sub(n, g0), g)), Nat.add(Nat.add(g0, nat_sub(n, g0)), g), Nat.add(n, g),
        Equal.sym(Nat, Nat.add(Nat.add(g0, nat_sub(n, g0)), g), Nat.add(g0, Nat.add(nat_sub(n, g0), g)), N.nat_add_assoc(g0, nat_sub(n, g0), g)),
        Equal.cong(Nat, Nat, t => Nat.add(t, g), Nat.add(g0, nat_sub(n, g0)), n, hsub)),
      N.nat_add_comm(n, g))
    +hs0 = Equal.trans(Nat, mod_red(n, s), 0n, mod_red(n, 0n), hd0, Equal.sym(Nat, mod_red(n, 0n), 0n, mod_red_zero(n)))
    +hgg0 = mod_eq_trans(n, g, Nat.add(g, N.nat_mul(n, 1n)), g0,
      mod_eq_sym(n, Nat.add(g, N.nat_mul(n, 1n)), g, mod_red_add_mul(n, g, 1n, hn)),
      mod_eq_trans(n, Nat.add(g, N.nat_mul(n, 1n)), Nat.add(g0, s), g0,
        mod_eq_of_eq(n, Nat.add(g, N.nat_mul(n, 1n)), Nat.add(g0, s),
          Equal.trans(Nat, Nat.add(g, N.nat_mul(n, 1n)), Nat.add(g, n), Nat.add(g0, s),
            Equal.cong(Nat, Nat, t => Nat.add(g, t), N.nat_mul(n, 1n), n, N.nat_mul_one_r(n)),
            Equal.sym(Nat, Nat.add(g0, s), Nat.add(g, n), hsn))),
        mod_eq_trans(n, Nat.add(g0, s), Nat.add(g0, 0n), g0,
          mod_add_congr(n, g0, g0, s, 0n, hn, mod_eq_refl(n, g0), hs0), mod_add_zero_r(n, g0))))
    hne(mod_eq_lt_imp_eq(n, g, g0, hg, hg0, hgg0)) : B.Not({d == 0n : Nat})}
  +hd_ge1 = nat_ge1_of_ne0(d, hd_ne0)
  CommRing.req_trans(CR,
    char_inner_prod(~CR, ~Pair2<CommRing.Car(CR), Nat>, ~p => t => gg => root_chi(~CR, p, t, gg), ~p => t => gg => root_chi_inv(~CR, p, t, gg), MkPair{w, n}, n, g0, g),
    rsum_env(~CR, ~RootOrthoEnv<CR>, ~r => t => CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))), rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g(CR, r)))), env, n),
    CommRing.rzero(CR),
    CommRing.req_sym(CR,
      rsum_env(~CR, ~RootOrthoEnv<CR>, ~r => t => CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))), rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g(CR, r)))), env, n),
      char_inner_prod(~CR, ~Pair2<CommRing.Car(CR), Nat>, ~p => t => gg => root_chi(~CR, p, t, gg), ~p => t => gg => root_chi_inv(~CR, p, t, gg), MkPair{w, n}, n, g0, g),
      hmap_l),
    CommRing.req_trans(CR,
      rsum_env(~CR, ~RootOrthoEnv<CR>, ~r => t => CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))), rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g(CR, r)))), env, n),
      geom_sum(~CR, wd, n), CommRing.rzero(CR),
      CommRing.req_trans(CR,
        rsum_env(~CR, ~RootOrthoEnv<CR>, ~r => t => CommRing.rmul(CR, rpow(~CR, roe_w(CR, r), N.nat_mul(t, nat_sub(roe_n(CR, r), roe_g0(CR, r)))), rpow(~CR, roe_w(CR, r), N.nat_mul(t, roe_g(CR, r)))), env, n),
        rsum_env(~CR, ~RootOrthoEnv<CR>, ~r => t => rpow(~CR, rpow(~CR, roe_w(CR, r), mod_red(roe_n(CR, r), Nat.add(nat_sub(roe_n(CR, r), roe_g0(CR, r)), roe_g(CR, r)))), t), env, n),
        geom_sum(~CR, wd, n), hsum, hmap_r),
      cyclic_ortho_zero(~CR, ~D, wd, n, hwd_root, hprim(d, hd_ge1, mod_red_lt(n, s, hn)))))

# ----------------------------------------------------------------------------
# 2b. Concrete Commutative Ring & Domain Instances (`B.Q`, `ST.C2`, `Z/mZ`, `F_p`)
# ----------------------------------------------------------------------------

# Instance 1: Exact Rationals `B.Q`
def QRing() -> CommRing:
  CommRing{
    B.Q,
    a => b => B.Q.eq(a, b),
    a => B.Q.eq_refl(a),
    a => b => h => B.Q.eq_sym(a, b, h),
    a => b => c => h1 => h2 => B.Q.eq_trans(a, b, c, h1, h2),
    B.Q.zero(),
    B.Q.one(),
    a => b => B.Q.add(a, b),
    a => B.Q.neg(a),
    a => b => B.Q.mul(a, b),
    a1 => a2 => b1 => b2 => ha => hb => B.Q.add_congr(a1, a2, b1, b2, ha, hb),
    a1 => a2 => ha => B.Q.neg_congr(a1, a2, ha),
    a1 => a2 => b1 => b2 => ha => hb => B.Q.mul_congr(a1, a2, b1, b2, ha, hb),
    a => b => B.Q.add_comm(a, b),
    a => b => c => B.Q.add_assoc(a, b, c),
    a => B.Q.add_zero_l(a),
    a => B.Q.add_neg_self(a),
    a => b => B.Q.mul_comm(a, b),
    a => b => c => B.Q.mul_assoc(a, b, c),
    a => B.Q.mul_one_l(a),
    a => b => c => B.Q.mul_add(a, b, c)
  }

def q_mul_cancel_zero.go(+a: B.Q, +b: B.Q, hab: B.Q.eq(B.Q.mul(a, b), B.Q.zero()),
  ha: B.Not(B.Q.eq(a, B.Q.zero())),
  tri: B.POr<&2, &2, B.Q.lt(B.Q.zero(), a), B.POr<&2, &2, B.Q.eq(B.Q.zero(), a), B.Q.lt(a, B.Q.zero())>>) ->
  B.Q.eq(b, B.Q.zero()):
  match tri:
    case B.OrL{hpos}: B.Q.mul_pos_eq_zero(a, b, hpos, hab)
    case B.OrR{B.OrL{heq}}: B.Empty.elim(B.Q.eq(b, B.Q.zero()), ha(B.Q.eq_sym(B.Q.zero(), a, heq)))
    case B.OrR{B.OrR{hneg}}:
      +hpos = B.Q.pos_of_neg_lt(a, hneg)
      +hnab = B.Q.eq_trans(B.Q.mul(B.Q.neg(a), b), B.Q.neg(B.Q.mul(a, b)), B.Q.zero(),
        B.Q.mul_neg_l(a, b),
        B.Q.eq_trans(B.Q.neg(B.Q.mul(a, b)), B.Q.neg(B.Q.zero()), B.Q.zero(),
          B.Q.neg_congr(B.Q.mul(a, b), B.Q.zero(), hab), {==}))
      B.Q.mul_pos_eq_zero(B.Q.neg(a), b, hpos, hnab)

def q_mul_cancel_zero(+a: B.Q, +b: B.Q, hab: B.Q.eq(B.Q.mul(a, b), B.Q.zero()),
  ha: B.Not(B.Q.eq(a, B.Q.zero()))) -> B.Q.eq(b, B.Q.zero()):
  q_mul_cancel_zero.go(a, b, hab, ha, B.Q.tri(B.Q.zero(), a))

def QDomain() -> IsDomain<QRing()>:
  IsDomain{a => b => hab => ha => q_mul_cancel_zero(a, b, hab, ha)}

# Instance 2: Gaussian Complex Rationals `ST.C2`
def c2_eq_refl(+z: ST.C2) -> ST.C2.eq(z, z):
  B.AndIntro{B.Q.eq_refl(ST.C2.re(z)), B.Q.eq_refl(ST.C2.im(z))}

def c2_eq_sym(+z1: ST.C2, +z2: ST.C2, h: ST.C2.eq(z1, z2)) -> ST.C2.eq(z2, z1):
  match h:
    case B.AndIntro{hr, hi}: B.AndIntro{B.Q.eq_sym(ST.C2.re(z1), ST.C2.re(z2), hr), B.Q.eq_sym(ST.C2.im(z1), ST.C2.im(z2), hi)}

def c2_eq_trans(+z1: ST.C2, +z2: ST.C2, +z3: ST.C2, h1: ST.C2.eq(z1, z2), h2: ST.C2.eq(z2, z3)) -> ST.C2.eq(z1, z3):
  match h1 h2:
    case B.AndIntro{hr1, hi1} B.AndIntro{hr2, hi2}:
      B.AndIntro{B.Q.eq_trans(ST.C2.re(z1), ST.C2.re(z2), ST.C2.re(z3), hr1, hr2),
                 B.Q.eq_trans(ST.C2.im(z1), ST.C2.im(z2), ST.C2.im(z3), hi1, hi2)}

def c2_add_congr(+z1: ST.C2, +z2: ST.C2, +w1: ST.C2, +w2: ST.C2, hz: ST.C2.eq(z1, z2), hw: ST.C2.eq(w1, w2)) ->
  ST.C2.eq(ST.C2.add(z1, w1), ST.C2.add(z2, w2)):
  match z1 z2 w1 w2 hz hw:
    case ST.C2{+a1, +b1} ST.C2{+a2, +b2} ST.C2{+c1, +d1} ST.C2{+c2, +d2} B.AndIntro{ha, hb} B.AndIntro{hc, hd}:
      B.AndIntro{B.Q.add_congr(a1, a2, c1, c2, ha, hc), B.Q.add_congr(b1, b2, d1, d2, hb, hd)}

def c2_neg_congr(+z1: ST.C2, +z2: ST.C2, hz: ST.C2.eq(z1, z2)) -> ST.C2.eq(ST.C2.neg(z1), ST.C2.neg(z2)):
  match z1 z2 hz:
    case ST.C2{+a1, +b1} ST.C2{+a2, +b2} B.AndIntro{ha, hb}:
      B.AndIntro{B.Q.neg_congr(a1, a2, ha), B.Q.neg_congr(b1, b2, hb)}

def c2_mul_congr(+z1: ST.C2, +z2: ST.C2, +w1: ST.C2, +w2: ST.C2, hz: ST.C2.eq(z1, z2), hw: ST.C2.eq(w1, w2)) ->
  ST.C2.eq(ST.C2.mul(z1, w1), ST.C2.mul(z2, w2)):
  match z1 z2 w1 w2 hz hw:
    case ST.C2{+a1, +b1} ST.C2{+a2, +b2} ST.C2{+c1, +d1} ST.C2{+c2, +d2} B.AndIntro{+ha, +hb} B.AndIntro{+hc, +hd}:
      B.AndIntro{
        B.Q.sub_congr(B.Q.mul(a1, c1), B.Q.mul(a2, c2), B.Q.mul(b1, d1), B.Q.mul(b2, d2),
          B.Q.mul_congr(a1, a2, c1, c2, ha, hc), B.Q.mul_congr(b1, b2, d1, d2, hb, hd)),
        B.Q.add_congr(B.Q.mul(a1, d1), B.Q.mul(a2, d2), B.Q.mul(b1, c1), B.Q.mul(b2, c2),
          B.Q.mul_congr(a1, a2, d1, d2, ha, hd), B.Q.mul_congr(b1, b2, c1, c2, hb, hc))}

def c2_add_comm(+z1: ST.C2, +z2: ST.C2) -> ST.C2.eq(ST.C2.add(z1, z2), ST.C2.add(z2, z1)):
  match z1 z2:
    case ST.C2{+a, +b} ST.C2{+c, +d}: B.AndIntro{B.Q.add_comm(a, c), B.Q.add_comm(b, d)}

def c2_add_assoc(+z1: ST.C2, +z2: ST.C2, +z3: ST.C2) -> ST.C2.eq(ST.C2.add(ST.C2.add(z1, z2), z3), ST.C2.add(z1, ST.C2.add(z2, z3))):
  match z1 z2 z3:
    case ST.C2{+a, +b} ST.C2{+c, +d} ST.C2{+e, +f}: B.AndIntro{B.Q.add_assoc(a, c, e), B.Q.add_assoc(b, d, f)}

def c2_add_zero_l(+z: ST.C2) -> ST.C2.eq(ST.C2.add(ST.C2.zero(), z), z):
  match z:
    case ST.C2{+a, +b}: B.AndIntro{B.Q.add_zero_l(a), B.Q.add_zero_l(b)}

def c2_add_neg_r(+z: ST.C2) -> ST.C2.eq(ST.C2.add(z, ST.C2.neg(z)), ST.C2.zero()):
  match z:
    case ST.C2{+a, +b}: B.AndIntro{B.Q.add_neg_self(a), B.Q.add_neg_self(b)}

def c2_mul_comm(+z1: ST.C2, +z2: ST.C2) -> ST.C2.eq(ST.C2.mul(z1, z2), ST.C2.mul(z2, z1)):
  match z1 z2:
    case ST.C2{+a, +b} ST.C2{+c, +d}:
      +env = {Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()}
      +e1 = ST.C2Expr.vars(0, 1)
      +e2 = ST.C2Expr.vars(2, 3)
      B.AndIntro{
        R.Ring.q_eq(env, ST.C2Expr.re(ST.C2Expr.mul(e1, e2)), ST.C2Expr.re(ST.C2Expr.mul(e2, e1)), {==}),
        R.Ring.q_eq(env, ST.C2Expr.im(ST.C2Expr.mul(e1, e2)), ST.C2Expr.im(ST.C2Expr.mul(e2, e1)), {==})}

def c2_mul_one_l(+z: ST.C2) -> ST.C2.eq(ST.C2.mul(ST.C2.one(), z), z):
  match z:
    case ST.C2{+a, +b}:
      +env = {Con{a, Con{b, Nil{}}} : R.QEnv()}
      B.AndIntro{
        R.Ring.q_eq(env, R.QSub{R.QMul{R.QC{B.Q.one()}, R.QV{0}}, R.QMul{R.QC{B.Q.zero()}, R.QV{1}}}, R.QV{0}, {==}),
        R.Ring.q_eq(env, R.QAdd{R.QMul{R.QC{B.Q.one()}, R.QV{1}}, R.QMul{R.QC{B.Q.zero()}, R.QV{0}}}, R.QV{1}, {==})}

def c2_mul_add_l(+z1: ST.C2, +z2: ST.C2, +z3: ST.C2) ->
  ST.C2.eq(ST.C2.mul(z1, ST.C2.add(z2, z3)), ST.C2.add(ST.C2.mul(z1, z2), ST.C2.mul(z1, z3))):
  match z1 z2 z3:
    case ST.C2{+a, +b} ST.C2{+c, +d} ST.C2{+e, +f}:
      +env = {Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Nil{}}}}}}} : R.QEnv()}
      B.AndIntro{
        R.Ring.q_eq(env,
          R.QSub{R.QMul{R.QV{0}, R.QAdd{R.QV{2}, R.QV{4}}}, R.QMul{R.QV{1}, R.QAdd{R.QV{3}, R.QV{5}}}},
          R.QAdd{R.QSub{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{1}, R.QV{3}}}, R.QSub{R.QMul{R.QV{0}, R.QV{4}}, R.QMul{R.QV{1}, R.QV{5}}}},
          {==}),
        R.Ring.q_eq(env,
          R.QAdd{R.QMul{R.QV{0}, R.QAdd{R.QV{3}, R.QV{5}}}, R.QMul{R.QV{1}, R.QAdd{R.QV{2}, R.QV{4}}}},
          R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QV{1}, R.QV{2}}}, R.QAdd{R.QMul{R.QV{0}, R.QV{5}}, R.QMul{R.QV{1}, R.QV{4}}}},
          {==})}

def C2Ring() -> CommRing:
  CommRing{
    ST.C2,
    z1 => z2 => ST.C2.eq(z1, z2),
    z => c2_eq_refl(z),
    z1 => z2 => h => c2_eq_sym(z1, z2, h),
    z1 => z2 => z3 => h1 => h2 => c2_eq_trans(z1, z2, z3, h1, h2),
    ST.C2.zero(),
    ST.C2.one(),
    z1 => z2 => ST.C2.add(z1, z2),
    z => ST.C2.neg(z),
    z1 => z2 => ST.C2.mul(z1, z2),
    z1 => z2 => w1 => w2 => hz => hw => c2_add_congr(z1, z2, w1, w2, hz, hw),
    z1 => z2 => hz => c2_neg_congr(z1, z2, hz),
    z1 => z2 => w1 => w2 => hz => hw => c2_mul_congr(z1, z2, w1, w2, hz, hw),
    z1 => z2 => c2_add_comm(z1, z2),
    z1 => z2 => z3 => c2_add_assoc(z1, z2, z3),
    z => c2_add_zero_l(z),
    z => c2_add_neg_r(z),
    z1 => z2 => c2_mul_comm(z1, z2),
    z1 => z2 => z3 => ST.dim2_assoc(z1, z2, z3),
    z => c2_mul_one_l(z),
    z1 => z2 => z3 => c2_mul_add_l(z1, z2, z3)
  }

def q_sq_eq_zero.go(+x: B.Q, hsq: B.Q.eq(B.Q.sq(x), B.Q.zero()),
  tri: B.POr<&2, &2, B.Q.lt(B.Q.zero(), x), B.POr<&2, &2, B.Q.eq(B.Q.zero(), x), B.Q.lt(x, B.Q.zero())>>) ->
  B.Q.eq(x, B.Q.zero()):
  match tri:
    case B.OrL{hpos}: B.Q.mul_pos_eq_zero(x, x, hpos, hsq)
    case B.OrR{B.OrL{heq}}: B.Q.eq_sym(B.Q.zero(), x, heq)
    case B.OrR{B.OrR{hneg}}:
      q_mul_cancel_zero(x, x, hsq, hx0 => B.Q.lt_not_le(x, B.Q.zero(), hneg, B.Q.le_of_eq(B.Q.zero(), x, B.Q.eq_sym(x, B.Q.zero(), hx0))))

def q_sq_eq_zero(+x: B.Q, hsq: B.Q.eq(B.Q.sq(x), B.Q.zero())) -> B.Q.eq(x, B.Q.zero()):
  q_sq_eq_zero.go(x, hsq, B.Q.tri(B.Q.zero(), x))

def c2_norm_sq_eq_zero_imp_zero(+z: ST.C2, h: B.Q.eq(ST.C2.norm_sq(z), B.Q.zero())) -> ST.C2.eq(z, ST.C2.zero()):
  match z h:
    case ST.C2{+a, +b} +hz:
      +ha2 = B.Q.add_nonneg_eq_zero_left(B.Q.sq(a), B.Q.sq(b), B.Q.sq_nonneg(a), B.Q.sq_nonneg(b), hz)
      +hb2 = B.Q.add_nonneg_eq_zero_right(B.Q.sq(a), B.Q.sq(b), B.Q.sq_nonneg(a), B.Q.sq_nonneg(b), hz)
      B.AndIntro{q_sq_eq_zero(a, ha2), q_sq_eq_zero(b, hb2)}

def c2_norm_sq_congr(+z1: ST.C2, +z2: ST.C2, h: ST.C2.eq(z1, z2)) -> B.Q.eq(ST.C2.norm_sq(z1), ST.C2.norm_sq(z2)):
  match z1 z2 h:
    case ST.C2{+a1, +b1} ST.C2{+a2, +b2} B.AndIntro{+ha, +hb}:
      B.Q.add_congr(B.Q.sq(a1), B.Q.sq(a2), B.Q.sq(b1), B.Q.sq(b2),
        B.Q.mul_congr(a1, a2, a1, a2, ha, ha), B.Q.mul_congr(b1, b2, b1, b2, hb, hb))

def c2_mul_cancel_zero(+z1: ST.C2, +z2: ST.C2, h12: ST.C2.eq(ST.C2.mul(z1, z2), ST.C2.zero()),
  hz1: B.Not(ST.C2.eq(z1, ST.C2.zero()))) -> ST.C2.eq(z2, ST.C2.zero()):
  +hnorm_prod = B.Q.eq_trans(B.Q.mul(ST.C2.norm_sq(z1), ST.C2.norm_sq(z2)),
    ST.C2.norm_sq(ST.C2.mul(z1, z2)), B.Q.zero(),
    B.Q.eq_sym(ST.C2.norm_sq(ST.C2.mul(z1, z2)), B.Q.mul(ST.C2.norm_sq(z1), ST.C2.norm_sq(z2)), ST.dim2_norm_mul(z1, z2)),
    B.Q.eq_trans(ST.C2.norm_sq(ST.C2.mul(z1, z2)), ST.C2.norm_sq(ST.C2.zero()), B.Q.zero(),
      c2_norm_sq_congr(ST.C2.mul(z1, z2), ST.C2.zero(), h12), {==}))
  +hnorm2 = q_mul_cancel_zero(ST.C2.norm_sq(z1), ST.C2.norm_sq(z2), hnorm_prod,
    hn1 => hz1(c2_norm_sq_eq_zero_imp_zero(z1, hn1)))
  c2_norm_sq_eq_zero_imp_zero(z2, hnorm2)

def C2Domain() -> IsDomain<C2Ring()>:
  IsDomain{z1 => z2 => h12 => hz1 => c2_mul_cancel_zero(z1, z2, h12, hz1)}

# Instance 3: Modular Ring `Z/mZ` (`m >= 1`) & Prime Field Domain `F_p`
def ZModRing(+m: Nat, +hm: N.NatLe(1n, m)) -> CommRing:
  CommRing{
    Nat,
    a => b => ModEq(m, a, b),
    a => mod_eq_refl(m, a),
    a => b => h => mod_eq_sym(m, a, b, h),
    a => b => c => h1 => h2 => mod_eq_trans(m, a, b, c, h1, h2),
    0n,
    1n,
    a => b => Nat.add(a, b),
    a => mod_neg(m, a),
    a => b => N.nat_mul(a, b),
    a1 => a2 => b1 => b2 => ha => hb => mod_add_congr(m, a1, a2, b1, b2, hm, ha, hb),
    a1 => a2 => ha => mod_neg_mod_eq(m, a1, a2, ha),
    a1 => a2 => b1 => b2 => ha => hb => mod_mul_congr(m, a1, a2, b1, b2, hm, ha, hb),
    a => b => mod_add_comm(m, a, b),
    a => b => c => mod_add_assoc(m, a, b, c),
    a => mod_add_zero_l(m, a),
    a => mod_add_neg_r(m, a, hm),
    a => b => mod_mul_comm(m, a, b),
    a => b => c => mod_mul_assoc(m, a, b, c),
    a => mod_mul_one_l(m, a),
    a => b => c => mod_mul_add_l(m, a, b, c)
  }

def fp_domain_cancel.go(+p: Nat, +a: Nat, +b: Nat, ha: B.Not(ModEq(p, a, 0n)),
  d: B.POr<&2, &2, ModEq(p, a, 0n), ModEq(p, b, 0n)>) -> ModEq(p, b, 0n):
  match d:
    case B.OrL{ha0}: B.Empty.elim(ModEq(p, b, 0n), ha(ha0))
    case B.OrR{hb0}: hb0

def FpDomain(+p: Nat, +hp: N.IsPrime(p)) -> IsDomain<ZModRing(p, prime_ge1(p, hp))>:
  IsDomain{+a => +b => hab => ha => fp_domain_cancel.go(p, a, b, ha, fp_mul_zero_imp(p, hp, a, b, hab))}

# Direct `B.Q` and `ST.C2` geometric-series orthogonality wrappers
def q_cyclic_ortho_one(+w: B.Q, +n: Nat, hw: B.Q.eq(w, B.Q.one())) ->
  B.Q.eq(geom_sum(~QRing(), w, n), rnat(~QRing(), n)):
  cyclic_ortho_one(~QRing(), w, n, hw)

def q_cyclic_ortho_zero(+w: B.Q, +n: Nat, hroot: B.Q.eq(rpow(~QRing(), w, n), B.Q.one()),
  hne: B.Not(B.Q.eq(w, B.Q.one()))) -> B.Q.eq(geom_sum(~QRing(), w, n), B.Q.zero()):
  cyclic_ortho_zero(~QRing(), ~QDomain(), w, n, hroot, hne)

def c2_cyclic_ortho_one(+w: ST.C2, +n: Nat, hw: ST.C2.eq(w, ST.C2.one())) ->
  ST.C2.eq(geom_sum(~C2Ring(), w, n), rnat(~C2Ring(), n)):
  cyclic_ortho_one(~C2Ring(), w, n, hw)

def c2_cyclic_ortho_zero(+w: ST.C2, +n: Nat, hroot: ST.C2.eq(rpow(~C2Ring(), w, n), ST.C2.one()),
  hne: B.Not(ST.C2.eq(w, ST.C2.one()))) -> ST.C2.eq(geom_sum(~C2Ring(), w, n), ST.C2.zero()):
  cyclic_ortho_zero(~C2Ring(), ~C2Domain(), w, n, hroot, hne)

# ============================================================================
# 3. Finite List Counting & Coset-Incidence Counting Lemma (`coset_incidence_count`)
# ============================================================================

def list_len(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_, rest}: 1n+list_len(rest)

def list_mem_bool(+x: Nat, xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{h, rest}: bool_or(nat_eq_bool(x, h), list_mem_bool(x, rest))

def ListMem(x: Nat, xs: List<&2, Nat>) -> Data:
  {list_mem_bool(x, xs) == True{} : Bool}

def NoDup(xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+x, rest}: B.PAnd<&2, &2, {list_mem_bool(x, rest) == False{} : Bool}, NoDup(rest)>

def SubList(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{x, rest}: B.PAnd<&2, &2, ListMem(x, ys), SubList(rest, ys)>

def bool_or_true_l(+b: Bool) -> {bool_or(True{}, b) == True{} : Bool}: {==}

def bool_or_true_r(+a: Bool, +b: Bool, hb: {b == True{} : Bool}) -> {bool_or(a, b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: hb

def bool_or_false_l(+a: Bool, +b: Bool, h: {bool_or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a h:
    case True{} ht: ht
    case False{} _: {==}

def bool_or_false_r(+a: Bool, +b: Bool, h: {bool_or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a h:
    case True{} ht: B.Empty.elim({b == False{} : Bool}, N.bool_false_ne_true(Equal.sym(Bool, True{}, False{}, ht)))
    case False{} hf: hf

def bool_or_elim(+a: Bool, +b: Bool, h: {bool_or(a, b) == True{} : Bool}) ->
  B.POr<&2, &2, {a == True{} : Bool}, {b == True{} : Bool}>:
  match a h:
    case True{} _: B.OrL{{==}}
    case False{} hb: B.OrR{hb}

def bool_and_intro(+a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) ->
  {N.bool_and(a, b) == True{} : Bool}:
  match a ha:
    case True{} _: hb
    case False{} hf: B.Empty.elim({False{} == True{} : Bool}, N.bool_false_ne_true(hf))

def bool_eq_of_iff.go(+a: Bool, +b: Bool,
  hfwd: {a == True{} : Bool} -> {b == True{} : Bool},
  hbwd: {b == True{} : Bool} -> {a == True{} : Bool}) -> {a == b : Bool}:
  match a b hfwd hbwd:
    case True{} True{} _ _: {==}
    case False{} False{} _ _: {==}
    case True{} False{} f _: Equal.sym(Bool, False{}, True{}, f({==}))
    case False{} True{} _ g: g({==})

def list_mem_head(+x: Nat, rest: List<&2, Nat>) -> ListMem(x, Con{x, rest}):
  Equal.cong(Bool, Bool, t => bool_or(t, list_mem_bool(x, rest)), nat_eq_bool(x, x), True{}, nat_eq_bool_refl(x))

def list_mem_tail(+x: Nat, +h: Nat, rest: List<&2, Nat>, hm: ListMem(x, rest)) -> ListMem(x, Con{h, rest}):
  bool_or_true_r(nat_eq_bool(x, h), list_mem_bool(x, rest), hm)

def sublist_cons_r(+h: Nat, xs: List<&2, Nat>, +ys: List<&2, Nat>, hsub: SubList(xs, ys)) -> SubList(xs, Con{h, ys}):
  match xs hsub:
    case Nil{} _: Unit{}
    case Con{+x, rest} B.AndIntro{hx, hrest}:
      B.AndIntro{list_mem_tail(x, h, ys, hx), sublist_cons_r(h, rest, ys, hrest)}

def sublist_refl(xs: List<&2, Nat>) -> SubList(xs, xs):
  match xs:
    case Nil{}: Unit{}
    case Con{+x, +rest}: B.AndIntro{list_mem_head(x, rest), sublist_cons_r(x, rest, rest, sublist_refl(rest))}

def range_down(+n: Nat) -> List<&2, Nat>:
  match n:
    case 0n: Nil{}
    case 1n+k: Con{k, range_down(k)}

def range_down_mem_lt.go(+x: Nat, +k: Nat,
  rec: ListMem(x, range_down(k)) -> N.NatLt(x, k),
  s: B.POr<&2, &2, {nat_eq_bool(x, k) == True{} : Bool}, ListMem(x, range_down(k))>) -> N.NatLt(x, 1n+k):
  match s:
    case B.OrL{heq}:
      +hxk = nat_eq_bool_sound(x, k, heq)
      B.ExIntro{0n, Equal.cong(Nat, Nat, t => 1n+t, Nat.add(x, 0n), k,
        Equal.trans(Nat, Nat.add(x, 0n), x, k, N.nat_add_zero_r(x), hxk))}
    case B.OrR{hm}:
      nat_lt_le_trans(x, k, 1n+k, rec(hm), B.ExIntro{1n, N.nat_add_comm(k, 1n)})

def range_down_mem_lt(+n: Nat, +x: Nat, h: ListMem(x, range_down(n))) -> N.NatLt(x, n):
  match n h:
    case 0n hf: B.Empty.elim(N.NatLt(x, 0n), N.bool_false_ne_true(hf))
    case 1n+k hk:
      range_down_mem_lt.go(x, k, hm => range_down_mem_lt(k, x, hm),
        bool_or_elim(nat_eq_bool(x, k), list_mem_bool(x, range_down(k)), hk))

def range_down_lt_mem.go(+x: Nat, +k: Nat,
  rec: N.NatLt(x, k) -> ListMem(x, range_down(k)),
  hlt: N.NatLt(x, 1n+k),
  cmp: B.POr<&2, &2, {x == k : Nat}, B.POr<&2, &2, N.NatLt(x, k), N.NatLt(k, x)>>) ->
  ListMem(x, Con{k, range_down(k)}):
  match cmp:
    case B.OrL{heq}:
      Equal.cong(Bool, Bool, t => bool_or(t, list_mem_bool(x, range_down(k))), nat_eq_bool(x, k), True{}, nat_eq_bool_complete(x, k, heq))
    case B.OrR{B.OrL{hlt_k}}:
      list_mem_tail(x, k, range_down(k), rec(hlt_k))
    case B.OrR{B.OrR{hgt_k}}:
      B.Empty.elim(ListMem(x, Con{k, range_down(k)}), N.nat_lt_not_le(k, x, hgt_k, nat_lt_succ_imp_le(x, k, hlt)))

def range_down_lt_mem(+n: Nat, +x: Nat, hlt: N.NatLt(x, n)) -> ListMem(x, range_down(n)):
  match n hlt:
    case 0n B.ExIntro{+d, hd}: B.Empty.elim(ListMem(x, Nil{}), N.nat_succ_ne_zero(Nat.add(x, d), hd))
    case 1n+k hlt1:
      range_down_lt_mem.go(x, k, h => range_down_lt_mem(k, x, h), hlt1, N.nat_trichotomy(x, k))

def range_down_not_mem_self.go(+k: Nat, b: Bool, hb: {list_mem_bool(k, range_down(k)) == b : Bool}) ->
  {list_mem_bool(k, range_down(k)) == False{} : Bool}:
  match b hb:
    case True{} ht: B.Empty.elim({list_mem_bool(k, range_down(k)) == False{} : Bool}, N.nat_lt_irrefl(k, range_down_mem_lt(k, k, ht)))
    case False{} hf: hf

def range_down_nodup(+n: Nat) -> NoDup(range_down(n)):
  match n:
    case 0n: Unit{}
    case 1n+k:
      B.AndIntro{range_down_not_mem_self.go(k, list_mem_bool(k, range_down(k)), {==}), range_down_nodup(k)}

# Filtering and Counting with closed `~E: Data` environment templates
def list_filter(~E: Data, ~pred: E -> Nat -> Bool, +e: E, xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}: Nil{}
    case Con{+x, +rest}:
      nat_if(List<&2, Nat>, pred(e, x), Con{x, list_filter(~E, ~pred, e, rest)}, list_filter(~E, ~pred, e, rest))

def list_filter_mem_sound.tail(~E: Data, ~pred: E -> Nat -> Bool, +e: E, +y: Nat, +x: Nat, +rest: List<&2, Nat>,
  pr: B.PAnd<&2, &2, ListMem(y, rest), {pred(e, y) == True{} : Bool}>) ->
  B.PAnd<&2, &2, ListMem(y, Con{x, rest}), {pred(e, y) == True{} : Bool}>:
  match pr:
    case B.AndIntro{hm, hp}: B.AndIntro{list_mem_tail(y, x, rest, hm), hp}

def list_filter_mem_sound.or(~E: Data, ~pred: E -> Nat -> Bool, +e: E, +y: Nat, +x: Nat, +rest: List<&2, Nat>,
  rec: ListMem(y, list_filter(~E, ~pred, e, rest)) -> B.PAnd<&2, &2, ListMem(y, rest), {pred(e, y) == True{} : Bool}>,
  hpx: {pred(e, x) == True{} : Bool},
  s: B.POr<&2, &2, {nat_eq_bool(y, x) == True{} : Bool}, ListMem(y, list_filter(~E, ~pred, e, rest))>) ->
  B.PAnd<&2, &2, ListMem(y, Con{x, rest}), {pred(e, y) == True{} : Bool}>:
  match s:
    case B.OrL{+heq}:
      +hyx = nat_eq_bool_sound(y, x, heq)
      B.AndIntro{
        Equal.cong(Bool, Bool, t => bool_or(t, list_mem_bool(y, rest)), nat_eq_bool(y, x), True{}, heq),
        Equal.trans(Bool, pred(e, y), pred(e, x), True{}, Equal.cong(Nat, Bool, t => pred(e, t), y, x, hyx), hpx)}
    case B.OrR{hm}: list_filter_mem_sound.tail(~E, ~pred, e, y, x, rest, rec(hm))

def list_filter_mem_sound.step(~E: Data, ~pred: E -> Nat -> Bool, +e: E, +y: Nat, +x: Nat, +rest: List<&2, Nat>,
  rec: ListMem(y, list_filter(~E, ~pred, e, rest)) -> B.PAnd<&2, &2, ListMem(y, rest), {pred(e, y) == True{} : Bool}>,
  b: Bool, hb: {pred(e, x) == b : Bool},
  hmem: ListMem(y, nat_if(List<&2, Nat>, b, Con{x, list_filter(~E, ~pred, e, rest)}, list_filter(~E, ~pred, e, rest)))) ->
  B.PAnd<&2, &2, ListMem(y, Con{x, rest}), {pred(e, y) == True{} : Bool}>:
  match b hb hmem:
    case True{} hpx ht:
      list_filter_mem_sound.or(~E, ~pred, e, y, x, rest, rec, hpx,
        bool_or_elim(nat_eq_bool(y, x), list_mem_bool(y, list_filter(~E, ~pred, e, rest)), ht))
    case False{} _ hf:
      list_filter_mem_sound.tail(~E, ~pred, e, y, x, rest, rec(hf))

def list_filter_mem_sound(~E: Data, ~pred: E -> Nat -> Bool, +e: E, +y: Nat, xs: List<&2, Nat>,
  hmem: ListMem(y, list_filter(~E, ~pred, e, xs))) ->
  B.PAnd<&2, &2, ListMem(y, xs), {pred(e, y) == True{} : Bool}>:
  match xs hmem:
    case Nil{} hf: B.Empty.elim(B.PAnd<&2, &2, ListMem(y, Nil{}), {pred(e, y) == True{} : Bool}>, N.bool_false_ne_true(hf))
    case Con{+x, +rest} h1:
      list_filter_mem_sound.step(~E, ~pred, e, y, x, rest,
        hm => list_filter_mem_sound(~E, ~pred, e, y, rest, hm),
        pred(e, x), {==}, h1)

def list_filter_mem_complete.step(~E: Data, ~pred: E -> Nat -> Bool, +e: E, +y: Nat, +x: Nat, +rest: List<&2, Nat>,
  rec: ListMem(y, rest) -> {pred(e, y) == True{} : Bool} -> ListMem(y, list_filter(~E, ~pred, e, rest)),
  b: Bool, hb: {pred(e, x) == b : Bool},
  hpy: {pred(e, y) == True{} : Bool},
  s: B.POr<&2, &2, {nat_eq_bool(y, x) == True{} : Bool}, ListMem(y, rest)>) ->
  ListMem(y, nat_if(List<&2, Nat>, b, Con{x, list_filter(~E, ~pred, e, rest)}, list_filter(~E, ~pred, e, rest))):
  match b hb s:
    case True{} _ B.OrL{heq}:
      Equal.cong(Bool, Bool, t => bool_or(t, list_mem_bool(y, list_filter(~E, ~pred, e, rest))), nat_eq_bool(y, x), True{}, heq)
    case True{} _ B.OrR{hm}:
      list_mem_tail(y, x, list_filter(~E, ~pred, e, rest), rec(hm, hpy))
    case False{} hpx_f B.OrL{heq}:
      +hyx = nat_eq_bool_sound(y, x, heq)
      B.Empty.elim(ListMem(y, list_filter(~E, ~pred, e, rest)),
        N.bool_false_ne_true(Equal.trans(Bool, False{}, pred(e, x), True{},
          Equal.sym(Bool, pred(e, x), False{}, hpx_f),
          Equal.trans(Bool, pred(e, x), pred(e, y), True{}, Equal.cong(Nat, Bool, t => pred(e, t), x, y, Equal.sym(Nat, y, x, hyx)), hpy))))
    case False{} _ B.OrR{hm}:
      rec(hm, hpy)

def list_filter_mem_complete(~E: Data, ~pred: E -> Nat -> Bool, +e: E, +y: Nat, xs: List<&2, Nat>,
  hmem: ListMem(y, xs), hpy: {pred(e, y) == True{} : Bool}) ->
  ListMem(y, list_filter(~E, ~pred, e, xs)):
  match xs hmem:
    case Nil{} hf: B.Empty.elim(ListMem(y, Nil{}), N.bool_false_ne_true(hf))
    case Con{+x, +rest} h1:
      list_filter_mem_complete.step(~E, ~pred, e, y, x, rest,
        hm => hp => list_filter_mem_complete(~E, ~pred, e, y, rest, hm, hp),
        pred(e, x), {==}, hpy, bool_or_elim(nat_eq_bool(y, x), list_mem_bool(y, rest), h1))

def list_filter_not_mem.go(~E: Data, ~pred: E -> Nat -> Bool, +e: E, +x: Nat, +rest: List<&2, Nat>,
  hnm: {list_mem_bool(x, rest) == False{} : Bool},
  b: Bool, hb: {list_mem_bool(x, list_filter(~E, ~pred, e, rest)) == b : Bool}) ->
  {list_mem_bool(x, list_filter(~E, ~pred, e, rest)) == False{} : Bool}:
  match b hb:
    case True{} ht:
      +hmem = B.PAnd.fst(&2, &2, ListMem(x, rest), {pred(e, x) == True{} : Bool}, list_filter_mem_sound(~E, ~pred, e, x, rest, ht))
      B.Empty.elim({list_mem_bool(x, list_filter(~E, ~pred, e, rest)) == False{} : Bool},
        N.bool_false_ne_true(Equal.trans(Bool, False{}, list_mem_bool(x, rest), True{},
          Equal.sym(Bool, list_mem_bool(x, rest), False{}, hnm), hmem)))
    case False{} hf: hf

def list_filter_nodup.step(~E: Data, ~pred: E -> Nat -> Bool, +e: E, +x: Nat, +rest: List<&2, Nat>,
  hnm: {list_mem_bool(x, rest) == False{} : Bool},
  hnd: NoDup(list_filter(~E, ~pred, e, rest)), b: Bool) ->
  NoDup(nat_if(List<&2, Nat>, b, Con{x, list_filter(~E, ~pred, e, rest)}, list_filter(~E, ~pred, e, rest))):
  match b:
    case True{}:
      B.AndIntro{list_filter_not_mem.go(~E, ~pred, e, x, rest, hnm, list_mem_bool(x, list_filter(~E, ~pred, e, rest)), {==}), hnd}
    case False{}: hnd

def list_filter_nodup(~E: Data, ~pred: E -> Nat -> Bool, +e: E, xs: List<&2, Nat>, hnd: NoDup(xs)) ->
  NoDup(list_filter(~E, ~pred, e, xs)):
  match xs hnd:
    case Nil{} _: Unit{}
    case Con{+x, +rest} B.AndIntro{hnm, hndr}:
      list_filter_nodup.step(~E, ~pred, e, x, rest, hnm, list_filter_nodup(~E, ~pred, e, rest, hndr), pred(e, x))

# Counting elements matching a boolean predicate
def count_if(~E: Data, ~pred: E -> Nat -> Bool, +e: E, xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{x, +rest}:
      nat_if(Nat, pred(e, x), 1n+count_if(~E, ~pred, e, rest), count_if(~E, ~pred, e, rest))

def count_if_zero.sub(~E: Data, ~pred: E -> Nat -> Bool, ~orig: E -> List<&2, Nat>,
  ~hf: @+e: E -> @+x: Nat -> ListMem(x, orig(e)) -> {pred(e, x) == False{} : Bool},
  +e: E, xs: List<&2, Nat>, hsub: SubList(xs, orig(e))) -> {count_if(~E, ~pred, e, xs) == 0n : Nat}:
  match xs hsub:
    case Nil{} _: {==}
    case Con{+x, +rest} B.AndIntro{hx, hrest}:
      +hpx = hf(e, x, hx)
      +ih = count_if_zero.sub(~E, ~pred, ~orig, ~hf, e, rest, hrest)
      Equal.trans(Nat, nat_if(Nat, pred(e, x), 1n+count_if(~E, ~pred, e, rest), count_if(~E, ~pred, e, rest)),
        count_if(~E, ~pred, e, rest), 0n,
        Equal.cong(Bool, Nat, b => nat_if(Nat, b, 1n+count_if(~E, ~pred, e, rest), count_if(~E, ~pred, e, rest)), pred(e, x), False{}, hpx),
        ih)

def count_if_zero(~E: Data, ~pred: E -> Nat -> Bool, ~orig: E -> List<&2, Nat>,
  ~hf: @+e: E -> @+x: Nat -> ListMem(x, orig(e)) -> {pred(e, x) == False{} : Bool},
  +e: E) -> {count_if(~E, ~pred, e, orig(e)) == 0n : Nat}:
  count_if_zero.sub(~E, ~pred, ~orig, ~hf, e, orig(e), sublist_refl(orig(e)))

def count_if_ext.sub(~E: Data, ~p1: E -> Nat -> Bool, ~p2: E -> Nat -> Bool, ~orig: E -> List<&2, Nat>,
  ~heq: @+e: E -> @+x: Nat -> ListMem(x, orig(e)) -> {p1(e, x) == p2(e, x) : Bool},
  +e: E, xs: List<&2, Nat>, hsub: SubList(xs, orig(e))) ->
  {count_if(~E, ~p1, e, xs) == count_if(~E, ~p2, e, xs) : Nat}:
  match xs hsub:
    case Nil{} _: {==}
    case Con{+x, +rest} B.AndIntro{hx, hrest}:
      +hb = heq(e, x, hx)
      +ih = count_if_ext.sub(~E, ~p1, ~p2, ~orig, ~heq, e, rest, hrest)
      Equal.trans(Nat,
        nat_if(Nat, p1(e, x), 1n+count_if(~E, ~p1, e, rest), count_if(~E, ~p1, e, rest)),
        nat_if(Nat, p2(e, x), 1n+count_if(~E, ~p1, e, rest), count_if(~E, ~p1, e, rest)),
        nat_if(Nat, p2(e, x), 1n+count_if(~E, ~p2, e, rest), count_if(~E, ~p2, e, rest)),
        Equal.cong(Bool, Nat, b => nat_if(Nat, b, 1n+count_if(~E, ~p1, e, rest), count_if(~E, ~p1, e, rest)), p1(e, x), p2(e, x), hb),
        Equal.cong(Nat, Nat, k => nat_if(Nat, p2(e, x), 1n+k, k), count_if(~E, ~p1, e, rest), count_if(~E, ~p2, e, rest), ih))

def count_if_ext(~E: Data, ~p1: E -> Nat -> Bool, ~p2: E -> Nat -> Bool, ~orig: E -> List<&2, Nat>,
  ~heq: @+e: E -> @+x: Nat -> ListMem(x, orig(e)) -> {p1(e, x) == p2(e, x) : Bool},
  +e: E) -> {count_if(~E, ~p1, e, orig(e)) == count_if(~E, ~p2, e, orig(e)) : Nat}:
  count_if_ext.sub(~E, ~p1, ~p2, ~orig, ~heq, e, orig(e), sublist_refl(orig(e)))

def count_if_disjoint_or.step(+c1: Nat, +c2: Nat, b1: Bool, b2: Bool,
  hdisj: {b1 == True{} : Bool} -> {b2 == True{} : Bool} -> Empty) ->
  {nat_if(Nat, bool_or(b1, b2), 1n+Nat.add(c1, c2), Nat.add(c1, c2)) ==
   Nat.add(nat_if(Nat, b1, 1n+c1, c1), nat_if(Nat, b2, 1n+c2, c2)) : Nat}:
  match b1 b2 hdisj:
    case True{} True{} hd: B.Empty.elim({1n+Nat.add(c1, c2) == Nat.add(1n+c1, 1n+c2) : Nat}, hd({==}, {==}))
    case True{} False{} _: {==}
    case False{} True{} _: Equal.sym(Nat, Nat.add(c1, 1n+c2), 1n+Nat.add(c1, c2), N.nat_add_succ_r(c1, c2))
    case False{} False{} _: {==}

def count_if_disjoint_or.sub(~E: Data, ~p1: E -> Nat -> Bool, ~p2: E -> Nat -> Bool, ~orig: E -> List<&2, Nat>,
  ~hdisj: @+e: E -> @+x: Nat -> ListMem(x, orig(e)) -> {p1(e, x) == True{} : Bool} -> {p2(e, x) == True{} : Bool} -> Empty,
  +e: E, xs: List<&2, Nat>, hsub: SubList(xs, orig(e))) ->
  {count_if(~E, ~ee => x => bool_or(p1(ee, x), p2(ee, x)), e, xs) ==
   Nat.add(count_if(~E, ~p1, e, xs), count_if(~E, ~p2, e, xs)) : Nat}:
  match xs hsub:
    case Nil{} _: {==}
    case Con{+x, +rest} B.AndIntro{hx, hrest}:
      +ih = count_if_disjoint_or.sub(~E, ~p1, ~p2, ~orig, ~hdisj, e, rest, hrest)
      +c1 = count_if(~E, ~p1, e, rest)
      +c2 = count_if(~E, ~p2, e, rest)
      Equal.trans(Nat,
        nat_if(Nat, bool_or(p1(e, x), p2(e, x)), 1n+count_if(~E, ~ee => z => bool_or(p1(ee, z), p2(ee, z)), e, rest),
          count_if(~E, ~ee => z => bool_or(p1(ee, z), p2(ee, z)), e, rest)),
        nat_if(Nat, bool_or(p1(e, x), p2(e, x)), 1n+Nat.add(c1, c2), Nat.add(c1, c2)),
        Nat.add(nat_if(Nat, p1(e, x), 1n+c1, c1), nat_if(Nat, p2(e, x), 1n+c2, c2)),
        Equal.cong(Nat, Nat, k => nat_if(Nat, bool_or(p1(e, x), p2(e, x)), 1n+k, k),
          count_if(~E, ~ee => z => bool_or(p1(ee, z), p2(ee, z)), e, rest), Nat.add(c1, c2), ih),
        count_if_disjoint_or.step(c1, c2, p1(e, x), p2(e, x), h1 => h2 => hdisj(e, x, hx, h1, h2)))

def count_if_disjoint_or(~E: Data, ~p1: E -> Nat -> Bool, ~p2: E -> Nat -> Bool, ~orig: E -> List<&2, Nat>,
  ~hdisj: @+e: E -> @+x: Nat -> ListMem(x, orig(e)) -> {p1(e, x) == True{} : Bool} -> {p2(e, x) == True{} : Bool} -> Empty,
  +e: E) ->
  {count_if(~E, ~ee => x => bool_or(p1(ee, x), p2(ee, x)), e, orig(e)) ==
   Nat.add(count_if(~E, ~p1, e, orig(e)), count_if(~E, ~p2, e, orig(e))) : Nat}:
  count_if_disjoint_or.sub(~E, ~p1, ~p2, ~orig, ~hdisj, e, orig(e), sublist_refl(orig(e)))

def count_eq_not_mem(+x0: Nat, xs: List<&2, Nat>, hnm: {list_mem_bool(x0, xs) == False{} : Bool}) ->
  {count_if(~Nat, ~k => x => nat_eq_bool(x, k), x0, xs) == 0n : Nat}:
  match xs hnm:
    case Nil{} _: {==}
    case Con{+h, +rest} +hf:
      +hxh_f = bool_or_false_l(nat_eq_bool(x0, h), list_mem_bool(x0, rest), hf)
      +hrest_f = bool_or_false_r(nat_eq_bool(x0, h), list_mem_bool(x0, rest), hf)
      +hhx_f = nat_eq_bool_ne_false(h, x0, heq => nat_eq_bool_false_ne(x0, h, hxh_f, Equal.sym(Nat, h, x0, heq)))
      Equal.trans(Nat,
        nat_if(Nat, nat_eq_bool(h, x0), 1n+count_if(~Nat, ~k => x => nat_eq_bool(x, k), x0, rest), count_if(~Nat, ~k => x => nat_eq_bool(x, k), x0, rest)),
        count_if(~Nat, ~k => x => nat_eq_bool(x, k), x0, rest), 0n,
        Equal.cong(Bool, Nat, b => nat_if(Nat, b, 1n+count_if(~Nat, ~k => x => nat_eq_bool(x, k), x0, rest), count_if(~Nat, ~k => x => nat_eq_bool(x, k), x0, rest)),
          nat_eq_bool(h, x0), False{}, hhx_f),
        count_eq_not_mem(x0, rest, hrest_f))

def count_eq_mem.step(+x0: Nat, +h: Nat, +rest: List<&2, Nat>,
  hnm_h: {list_mem_bool(h, rest) == False{} : Bool},
  hnd_r: NoDup(rest),
  rec: ListMem(x0, rest) -> {count_if(~Nat, ~k => x => nat_eq_bool(x, k), x0, rest) == 1n : Nat},
  b: Bool, hb: {nat_eq_bool(h, x0) == b : Bool},
  hmem: ListMem(x0, Con{h, rest})) ->
  {nat_if(Nat, b, 1n+count_if(~Nat, ~k => x => nat_eq_bool(x, k), x0, rest), count_if(~Nat, ~k => x => nat_eq_bool(x, k), x0, rest)) == 1n : Nat}:
  match b hb:
    case True{} ht:
      +hhx = nat_eq_bool_sound(h, x0, ht)
      +hnm_x0 = Equal.trans(Bool, list_mem_bool(x0, rest), list_mem_bool(h, rest), False{},
        Equal.cong(Nat, Bool, t => list_mem_bool(t, rest), x0, h, Equal.sym(Nat, h, x0, hhx)), hnm_h)
      Equal.cong(Nat, Nat, t => 1n+t, count_if(~Nat, ~k => x => nat_eq_bool(x, k), x0, rest), 0n, count_eq_not_mem(x0, rest, hnm_x0))
    case False{} hf:
      +hxh_f = nat_eq_bool_ne_false(x0, h, heq => nat_eq_bool_false_ne(h, x0, hf, Equal.sym(Nat, x0, h, heq)))
      +hm_r = Equal.trans(Bool, list_mem_bool(x0, rest), bool_or(nat_eq_bool(x0, h), list_mem_bool(x0, rest)), True{},
        Equal.cong(Bool, Bool, t => bool_or(t, list_mem_bool(x0, rest)), False{}, nat_eq_bool(x0, h),
          Equal.sym(Bool, nat_eq_bool(x0, h), False{}, hxh_f)),
        hmem)
      rec(hm_r)

def count_eq_mem(+x0: Nat, xs: List<&2, Nat>, hnd: NoDup(xs), hmem: ListMem(x0, xs)) ->
  {count_if(~Nat, ~k => x => nat_eq_bool(x, k), x0, xs) == 1n : Nat}:
  match xs hnd hmem:
    case Nil{} _ hf: B.Empty.elim({0n == 1n : Nat}, N.bool_false_ne_true(hf))
    case Con{+h, +rest} B.AndIntro{hnm_h, +hnd_r} hm1:
      count_eq_mem.step(x0, h, rest, hnm_h, hnd_r, hm => count_eq_mem(x0, rest, hnd_r, hm), nat_eq_bool(h, x0), {==}, hm1)

# ----------------------------------------------------------------------------
# 3b. Coset-Incidence Counting Lemma (`coset_incidence_count`)
# ----------------------------------------------------------------------------

def tops_pred(+p: Pair2<Nat, Nat>, +tau: Nat) -> Bool:
  +n0 = pair_fst(Nat, Nat, p)
  +n1 = pair_snd(Nat, Nat, p)
  N.bool_and(is_unit_mod_bool(n1, tau), mod_eq_bool(n0, tau, 1n))

def tops_list(+n0: Nat, +k: Nat) -> List<&2, Nat>:
  +n1 = N.nat_mul(n0, k)
  list_filter(~Pair2<Nat, Nat>, ~p => tau => tops_pred(p, tau), MkPair{n0, n1}, range_down(n1))

def tops_nodup(+n0: Nat, +k: Nat) -> NoDup(tops_list(n0, k)):
  list_filter_nodup(~Pair2<Nat, Nat>, ~p => tau => tops_pred(p, tau), MkPair{n0, N.nat_mul(n0, k)},
    range_down(N.nat_mul(n0, k)), range_down_nodup(N.nat_mul(n0, k)))

def IsTopElem(n0: Nat, n1: Nat, tau: Nat) -> Data:
  B.PAnd<&2, &2, N.NatLt(tau, n1), B.PAnd<&2, &2, IsUnitMod(n1, tau), ModEq(n0, tau, 1n)>>

def tops_mem_sound.unp(+n0: Nat, +n1: Nat, +tau: Nat,
  pr: B.PAnd<&2, &2, ListMem(tau, range_down(n1)), {tops_pred(MkPair{n0, n1}, tau) == True{} : Bool}>) ->
  IsTopElem(n0, n1, tau):
  match pr:
    case B.AndIntro{hmem, +hp}:
      B.AndIntro{range_down_mem_lt(n1, tau, hmem),
        B.AndIntro{
          is_unit_mod_bool_sound(n1, tau, N.bool_and_left(is_unit_mod_bool(n1, tau), mod_eq_bool(n0, tau, 1n), hp)),
          mod_eq_bool_sound(n0, tau, 1n, N.bool_and_right(is_unit_mod_bool(n1, tau), mod_eq_bool(n0, tau, 1n), hp))}}

def tops_mem_sound(+n0: Nat, +k: Nat, +tau: Nat, hm: ListMem(tau, tops_list(n0, k))) ->
  IsTopElem(n0, N.nat_mul(n0, k), tau):
  tops_mem_sound.unp(n0, N.nat_mul(n0, k), tau,
    list_filter_mem_sound(~Pair2<Nat, Nat>, ~p => t => tops_pred(p, t), MkPair{n0, N.nat_mul(n0, k)}, tau,
      range_down(N.nat_mul(n0, k)), hm))

def tops_mem_complete(+n0: Nat, +k: Nat, +tau: Nat, ht: IsTopElem(n0, N.nat_mul(n0, k), tau)) ->
  ListMem(tau, tops_list(n0, k)):
  match ht:
    case B.AndIntro{hlt, B.AndIntro{hu, heq}}:
      list_filter_mem_complete(~Pair2<Nat, Nat>, ~p => t => tops_pred(p, t), MkPair{n0, N.nat_mul(n0, k)}, tau,
        range_down(N.nat_mul(n0, k)), range_down_lt_mem(N.nat_mul(n0, k), tau, hlt),
        bool_and_intro(is_unit_mod_bool(N.nat_mul(n0, k), tau), mod_eq_bool(n0, tau, 1n),
          is_unit_mod_bool_complete(N.nat_mul(n0, k), tau, hu), mod_eq_bool_complete(n0, tau, 1n, heq)))

def IsThickElem(n0: Nat, n1: Nat, sigma: Nat) -> Data:
  B.PAnd<&2, &2, N.NatLt(sigma, n1), B.PAnd<&2, &2, IsUnitMod(n1, sigma), ModEq(n0, sigma, mod_neg(n0, 1n))>>

def IsThickSubset(n0: Nat, n1: Nat, thick: List<&2, Nat>) -> Data:
  match thick:
    case Nil{}: Unit
    case Con{s, rest}: B.PAnd<&2, &2, IsThickElem(n0, n1, s), IsThickSubset(n0, n1, rest)>

def thick_mem_sound.step(+n0: Nat, +n1: Nat, +x: Nat, +s: Nat, +rest: List<&2, Nat>,
  hs: IsThickElem(n0, n1, s), rec: ListMem(x, rest) -> IsThickElem(n0, n1, x),
  sp: B.POr<&2, &2, {nat_eq_bool(x, s) == True{} : Bool}, ListMem(x, rest)>) -> IsThickElem(n0, n1, x):
  match sp:
    case B.OrL{heq}:
      +hxs = nat_eq_bool_sound(x, s, heq)
      %Equal.sym(Nat, x, s, hxs) : IsThickElem(n0, n1, _)
      hs
    case B.OrR{hm}: rec(hm)

def thick_mem_sound(+n0: Nat, +n1: Nat, +x: Nat, thick: List<&2, Nat>,
  hth: IsThickSubset(n0, n1, thick), hm: ListMem(x, thick)) -> IsThickElem(n0, n1, x):
  match thick hth hm:
    case Nil{} _ hf: B.Empty.elim(IsThickElem(n0, n1, x), N.bool_false_ne_true(hf))
    case Con{+s, +rest} B.AndIntro{hs, hrest} h1:
      thick_mem_sound.step(n0, n1, x, s, rest, hs, h => thick_mem_sound(n0, n1, x, rest, hrest, h),
        bool_or_elim(nat_eq_bool(x, s), list_mem_bool(x, rest), h1))

# Coset map `F(tau) = (-nu * tau) mod N1` and inverse `G(sigma) = (-nu^{-1} * sigma) mod N1`
def coset_map(+n1: Nat, +nu: Nat, +tau: Nat) -> Nat:
  mod_neg(n1, mod_mul(n1, nu, tau))

def coset_inv_map(+n1: Nat, +nu: Nat, +sigma: Nat) -> Nat:
  mod_neg(n1, mod_mul(n1, mod_inv(n1, nu), sigma))

def coset_hit_count(+n1: Nat, tops: List<&2, Nat>, +thick: List<&2, Nat>, +nu: Nat) -> Nat:
  count_if(~Triple2<Nat, Nat, List<&2, Nat>>,
    ~tr => tau => list_mem_bool(coset_map(triple_1(Nat, Nat, List<&2, Nat>, tr), triple_2(Nat, Nat, List<&2, Nat>, tr), tau),
                                triple_3(Nat, Nat, List<&2, Nat>, tr)),
    MkTriple{n1, nu, thick}, tops)

def coset_map_inv_l(+n1: Nat, +nu: Nat, +tau: Nat, +hn1: N.NatLe(1n, n1),
  hnu: IsUnitMod(n1, nu), htau: N.NatLt(tau, n1)) ->
  {coset_inv_map(n1, nu, coset_map(n1, nu, tau)) == tau : Nat}:
  +inu = mod_inv(n1, nu)
  +p = mod_mul(n1, nu, tau)
  +hneg = mod_eq_trans(n1, coset_inv_map(n1, nu, mod_neg(n1, p)), mod_neg(n1, N.nat_mul(inu, mod_neg(n1, p))),
    N.nat_mul(inu, p),
    mod_neg_mod_eq(n1, mod_mul(n1, inu, mod_neg(n1, p)), N.nat_mul(inu, mod_neg(n1, p)),
      mod_red_idem(n1, N.nat_mul(inu, mod_neg(n1, p)), hn1)),
    mod_eq_trans(n1, mod_neg(n1, N.nat_mul(inu, mod_neg(n1, p))), mod_neg(n1, mod_neg(n1, N.nat_mul(inu, p))),
      N.nat_mul(inu, p),
      mod_neg_mod_eq(n1, N.nat_mul(inu, mod_neg(n1, p)), mod_neg(n1, N.nat_mul(inu, p)), mod_mul_neg_r(n1, inu, p, hn1)),
      mod_neg_neg(n1, N.nat_mul(inu, p), hn1)))
  +hmod = mod_eq_trans(n1, coset_inv_map(n1, nu, coset_map(n1, nu, tau)), N.nat_mul(inu, p), tau, hneg,
    mod_eq_trans(n1, N.nat_mul(inu, p), N.nat_mul(inu, N.nat_mul(nu, tau)), tau,
      mod_mul_congr(n1, inu, inu, p, N.nat_mul(nu, tau), hn1, mod_eq_refl(n1, inu), mod_red_idem(n1, N.nat_mul(nu, tau), hn1)),
      mod_eq_trans(n1, N.nat_mul(inu, N.nat_mul(nu, tau)), N.nat_mul(N.nat_mul(inu, nu), tau), tau,
        mod_eq_sym(n1, N.nat_mul(N.nat_mul(inu, nu), tau), N.nat_mul(inu, N.nat_mul(nu, tau)), mod_mul_assoc(n1, inu, nu, tau)),
        mod_eq_trans(n1, N.nat_mul(N.nat_mul(inu, nu), tau), N.nat_mul(1n, tau), tau,
          mod_mul_congr(n1, N.nat_mul(inu, nu), 1n, tau, tau, hn1, mod_mul_inv(n1, nu, hn1, hnu), mod_eq_refl(n1, tau)),
          mod_mul_one_l(n1, tau)))))
  mod_eq_lt_imp_eq(n1, coset_inv_map(n1, nu, coset_map(n1, nu, tau)), tau, mod_neg_lt(n1, mod_mul(n1, inu, mod_neg(n1, p)), hn1), htau, hmod)

def coset_map_inv_r(+n1: Nat, +nu: Nat, +sigma: Nat, +hn1: N.NatLe(1n, n1),
  hnu: IsUnitMod(n1, nu), hsig: N.NatLt(sigma, n1)) ->
  {coset_map(n1, nu, coset_inv_map(n1, nu, sigma)) == sigma : Nat}:
  +inu = mod_inv(n1, nu)
  +p = mod_mul(n1, inu, sigma)
  +hneg = mod_eq_trans(n1, coset_map(n1, nu, mod_neg(n1, p)), mod_neg(n1, N.nat_mul(nu, mod_neg(n1, p))),
    N.nat_mul(nu, p),
    mod_neg_mod_eq(n1, mod_mul(n1, nu, mod_neg(n1, p)), N.nat_mul(nu, mod_neg(n1, p)),
      mod_red_idem(n1, N.nat_mul(nu, mod_neg(n1, p)), hn1)),
    mod_eq_trans(n1, mod_neg(n1, N.nat_mul(nu, mod_neg(n1, p))), mod_neg(n1, mod_neg(n1, N.nat_mul(nu, p))),
      N.nat_mul(nu, p),
      mod_neg_mod_eq(n1, N.nat_mul(nu, mod_neg(n1, p)), mod_neg(n1, N.nat_mul(nu, p)), mod_mul_neg_r(n1, nu, p, hn1)),
      mod_neg_neg(n1, N.nat_mul(nu, p), hn1)))
  +hmod = mod_eq_trans(n1, coset_map(n1, nu, coset_inv_map(n1, nu, sigma)), N.nat_mul(nu, p), sigma, hneg,
    mod_eq_trans(n1, N.nat_mul(nu, p), N.nat_mul(nu, N.nat_mul(inu, sigma)), sigma,
      mod_mul_congr(n1, nu, nu, p, N.nat_mul(inu, sigma), hn1, mod_eq_refl(n1, nu), mod_red_idem(n1, N.nat_mul(inu, sigma), hn1)),
      mod_eq_trans(n1, N.nat_mul(nu, N.nat_mul(inu, sigma)), N.nat_mul(N.nat_mul(nu, inu), sigma), sigma,
        mod_eq_sym(n1, N.nat_mul(N.nat_mul(nu, inu), sigma), N.nat_mul(nu, N.nat_mul(inu, sigma)), mod_mul_assoc(n1, nu, inu, sigma)),
        mod_eq_trans(n1, N.nat_mul(N.nat_mul(nu, inu), sigma), N.nat_mul(1n, sigma), sigma,
          mod_mul_congr(n1, N.nat_mul(nu, inu), 1n, sigma, sigma, hn1, mod_inv_mul(n1, nu, hn1, hnu), mod_eq_refl(n1, sigma)),
          mod_mul_one_l(n1, sigma)))))
  mod_eq_lt_imp_eq(n1, coset_map(n1, nu, coset_inv_map(n1, nu, sigma)), sigma, mod_neg_lt(n1, mod_mul(n1, nu, mod_neg(n1, p)), hn1), hsig, hmod)

# Key residue congruence: if `sigma ≡ -1 (mod N0)`, `tau ≡ 1 (mod N0)`, and `sigma = (-nu*tau) mod (N0*K)`, then `nu ≡ 1 (mod N0)`!
def coset_hit_forces_nu_one(+n0: Nat, +k: Nat, +nu: Nat, +tau: Nat,
  +hn0: N.NatLe(1n, n0), +hk: N.NatLe(1n, k),
  htau: ModEq(n0, tau, 1n), hsig: ModEq(n0, coset_map(N.nat_mul(n0, k), nu, tau), mod_neg(n0, 1n))) ->
  ModEq(n0, nu, 1n):
  +n1 = N.nat_mul(n0, k)
  +hn1 = nat_mul_pos(n0, k, hn0, hk)
  +sig = coset_map(n1, nu, tau)
  +hsum_n1 = mod_eq_trans(n1, Nat.add(sig, N.nat_mul(nu, tau)), Nat.add(mod_neg(n1, mod_mul(n1, nu, tau)), mod_mul(n1, nu, tau)), 0n,
    mod_add_congr(n1, sig, sig, N.nat_mul(nu, tau), mod_mul(n1, nu, tau), hn1,
      mod_eq_refl(n1, sig), mod_eq_sym(n1, mod_mul(n1, nu, tau), N.nat_mul(nu, tau), mod_red_idem(n1, N.nat_mul(nu, tau), hn1))),
    mod_add_neg_l(n1, mod_mul(n1, nu, tau), hn1))
  +hsum_n0 = mod_eq_of_div_mod(n0, n1, Nat.add(sig, N.nat_mul(nu, tau)), 0n, hn0, B.ExIntro{k, {==}}, hsum_n1)
  +hneg1_nu = mod_eq_trans(n0, Nat.add(mod_neg(n0, 1n), nu), Nat.add(sig, N.nat_mul(nu, tau)), 0n,
    mod_add_congr(n0, mod_neg(n0, 1n), sig, nu, N.nat_mul(nu, tau), hn0,
      mod_eq_sym(n0, sig, mod_neg(n0, 1n), hsig),
      mod_eq_trans(n0, nu, N.nat_mul(nu, 1n), N.nat_mul(nu, tau),
        mod_eq_sym(n0, N.nat_mul(nu, 1n), nu, mod_mul_one_r(n0, nu)),
        mod_mul_congr(n0, nu, nu, 1n, tau, hn0, mod_eq_refl(n0, nu), mod_eq_sym(n0, tau, 1n, htau)))),
    hsum_n0)
  mod_add_cancel_l(n0, mod_neg(n0, 1n), nu, 1n, hn0,
    mod_eq_trans(n0, Nat.add(mod_neg(n0, 1n), nu), 0n, Nat.add(mod_neg(n0, 1n), 1n),
      hneg1_nu, mod_eq_sym(n0, Nat.add(mod_neg(n0, 1n), 1n), 0n, mod_add_neg_l(n0, 1n, hn0))))

# If `nu ≡ 1 (mod N0)`, `nu` unit mod `N1 = N0*K`, and `sigma` is a thick element, then `G(sigma) = (-nu^{-1} * sigma) mod N1` lies in `tops`!
def coset_inv_lands_in_tops(+n0: Nat, +k: Nat, +nu: Nat, +sigma: Nat,
  +hn0: N.NatLe(1n, n0), +hk: N.NatLe(1n, k),
  +hnu: IsUnitMod(N.nat_mul(n0, k), nu), hnu1: ModEq(n0, nu, 1n),
  hsig: IsThickElem(n0, N.nat_mul(n0, k), sigma)) ->
  ListMem(coset_inv_map(N.nat_mul(n0, k), nu, sigma), tops_list(n0, k)):
  match hsig:
    case B.AndIntro{_, B.AndIntro{hsig_u, hsig_neg1}}:
      +n1 = N.nat_mul(n0, k)
      +hn1 = nat_mul_pos(n0, k, hn0, hk)
      +inu = mod_inv(n1, nu)
      +tau = coset_inv_map(n1, nu, sigma)
      +hlt = mod_neg_lt(n1, mod_mul(n1, inu, sigma), hn1)
      +hu = unit_neg(n1, mod_mul(n1, inu, sigma), hn1, unit_mod_mul(n1, inu, sigma, hn1, unit_inv(n1, nu, hn1, hnu), hsig_u))
      +hinu1 = mod_eq_trans(n0, inu, N.nat_mul(1n, inu), 1n,
        mod_eq_sym(n0, N.nat_mul(1n, inu), inu, mod_mul_one_l(n0, inu)),
        mod_eq_trans(n0, N.nat_mul(1n, inu), N.nat_mul(nu, inu), 1n,
          mod_mul_congr(n0, 1n, nu, inu, inu, hn0, mod_eq_sym(n0, nu, 1n, hnu1), mod_eq_refl(n0, inu)),
          mod_eq_of_div_mod(n0, n1, N.nat_mul(nu, inu), 1n, hn0, B.ExIntro{k, {==}}, mod_inv_mul(n1, nu, hn1, hnu))))
      +hsum_n1 = mod_eq_trans(n1, Nat.add(tau, N.nat_mul(inu, sigma)), Nat.add(mod_neg(n1, mod_mul(n1, inu, sigma)), mod_mul(n1, inu, sigma)), 0n,
        mod_add_congr(n1, tau, tau, N.nat_mul(inu, sigma), mod_mul(n1, inu, sigma), hn1,
          mod_eq_refl(n1, tau), mod_eq_sym(n1, mod_mul(n1, inu, sigma), N.nat_mul(inu, sigma), mod_red_idem(n1, N.nat_mul(inu, sigma), hn1))),
        mod_add_neg_l(n1, mod_mul(n1, inu, sigma), hn1))
      +hsum_n0 = mod_eq_of_div_mod(n0, n1, Nat.add(tau, N.nat_mul(inu, sigma)), 0n, hn0, B.ExIntro{k, {==}}, hsum_n1)
      +htau_neg1 = mod_eq_trans(n0, Nat.add(tau, mod_neg(n0, 1n)), Nat.add(tau, N.nat_mul(inu, sigma)), 0n,
        mod_add_congr(n0, tau, tau, mod_neg(n0, 1n), N.nat_mul(inu, sigma), hn0, mod_eq_refl(n0, tau),
          mod_eq_trans(n0, mod_neg(n0, 1n), sigma, N.nat_mul(inu, sigma),
            mod_eq_sym(n0, sigma, mod_neg(n0, 1n), hsig_neg1),
            mod_eq_trans(n0, sigma, N.nat_mul(1n, sigma), N.nat_mul(inu, sigma),
              mod_eq_sym(n0, N.nat_mul(1n, sigma), sigma, mod_mul_one_l(n0, sigma)),
              mod_mul_congr(n0, 1n, inu, sigma, sigma, hn0, mod_eq_sym(n0, inu, 1n, hinu1), mod_eq_refl(n0, sigma))))),
        hsum_n0)
      +htau1 = mod_add_cancel_r(n0, mod_neg(n0, 1n), tau, 1n, hn0,
        mod_eq_trans(n0, Nat.add(tau, mod_neg(n0, 1n)), 0n, Nat.add(1n, mod_neg(n0, 1n)),
          htau_neg1, mod_eq_sym(n0, Nat.add(1n, mod_neg(n0, 1n)), 0n, mod_add_neg_r(n0, 1n, hn0))))
      tops_mem_complete(n0, k, tau, B.AndIntro{hlt, B.AndIntro{hu, htau1}})

# Case 1: When `nu ≢ 1 (mod N0)`, the incidence count is identically 0!
def coset_incidence_count_ne.false(+n0: Nat, +k: Nat, +nu: Nat, +thick: List<&2, Nat>, +tau: Nat,
  +hn0: N.NatLe(1n, n0), +hk: N.NatLe(1n, k),
  hth: IsThickSubset(n0, N.nat_mul(n0, k), thick), hne_b: {mod_eq_bool(n0, nu, 1n) == False{} : Bool},
  htop: ListMem(tau, tops_list(n0, k)),
  b: Bool, hb: {list_mem_bool(coset_map(N.nat_mul(n0, k), nu, tau), thick) == b : Bool}) ->
  {list_mem_bool(coset_map(N.nat_mul(n0, k), nu, tau), thick) == False{} : Bool}:
  match b hb:
    case True{} ht:
      +n1 = N.nat_mul(n0, k)
      +sig = coset_map(n1, nu, tau)
      +htop_e = tops_mem_sound(n0, k, tau, htop)
      +htau1 = B.PAnd.snd(&2, &2, IsUnitMod(n1, tau), ModEq(n0, tau, 1n),
        B.PAnd.snd(&2, &2, N.NatLt(tau, n1), B.PAnd<&2, &2, IsUnitMod(n1, tau), ModEq(n0, tau, 1n)>, htop_e))
      +hsig_e = thick_mem_sound(n0, n1, sig, thick, hth, ht)
      +hsig_neg1 = B.PAnd.snd(&2, &2, IsUnitMod(n1, sig), ModEq(n0, sig, mod_neg(n0, 1n)),
        B.PAnd.snd(&2, &2, N.NatLt(sig, n1), B.PAnd<&2, &2, IsUnitMod(n1, sig), ModEq(n0, sig, mod_neg(n0, 1n))>, hsig_e))
      B.Empty.elim({list_mem_bool(sig, thick) == False{} : Bool},
        mod_eq_bool_false_ne(n0, nu, 1n, hne_b, coset_hit_forces_nu_one(n0, k, nu, tau, hn0, hk, htau1, hsig_neg1)))
    case False{} hf: hf

def coset_incidence_count_ne.sub(+n0: Nat, +k: Nat, +nu: Nat, +thick: List<&2, Nat>,
  +hn0: N.NatLe(1n, n0), +hk: N.NatLe(1n, k),
  +hth: IsThickSubset(n0, N.nat_mul(n0, k), thick), +hne_b: {mod_eq_bool(n0, nu, 1n) == False{} : Bool},
  xs: List<&2, Nat>, hsub: SubList(xs, tops_list(n0, k))) ->
  {coset_hit_count(N.nat_mul(n0, k), xs, thick, nu) == 0n : Nat}:
  match xs hsub:
    case Nil{} _: {==}
    case Con{+tau, +rest} B.AndIntro{htau, hrest}:
      +n1 = N.nat_mul(n0, k)
      +hf = coset_incidence_count_ne.false(n0, k, nu, thick, tau, hn0, hk, hth, hne_b, htau, list_mem_bool(coset_map(n1, nu, tau), thick), {==})
      +ih = coset_incidence_count_ne.sub(n0, k, nu, thick, hn0, hk, hth, hne_b, rest, hrest)
      Equal.trans(Nat,
        nat_if(Nat, list_mem_bool(coset_map(n1, nu, tau), thick), 1n+coset_hit_count(n1, rest, thick, nu), coset_hit_count(n1, rest, thick, nu)),
        coset_hit_count(n1, rest, thick, nu), 0n,
        Equal.cong(Bool, Nat, b => nat_if(Nat, b, 1n+coset_hit_count(n1, rest, thick, nu), coset_hit_count(n1, rest, thick, nu)),
          list_mem_bool(coset_map(n1, nu, tau), thick), False{}, hf),
        ih)

def coset_incidence_count_ne(+n0: Nat, +k: Nat, +nu: Nat, +thick: List<&2, Nat>,
  +hn0: N.NatLe(1n, n0), +hk: N.NatLe(1n, k),
  +hth: IsThickSubset(n0, N.nat_mul(n0, k), thick), hne: B.Not(ModEq(n0, nu, 1n))) ->
  {coset_hit_count(N.nat_mul(n0, k), tops_list(n0, k), thick, nu) == 0n : Nat}:
  +hne_b = nat_eq_bool_ne_false(mod_red(n0, nu), mod_red(n0, 1n), hne)
  coset_incidence_count_ne.sub(n0, k, nu, thick, hn0, hk, hth, hne_b, tops_list(n0, k), sublist_refl(tops_list(n0, k)))

# Case 2: When `nu ≡ 1 (mod N0)` (and `nu` is a unit mod `N1 = N0*K`), the incidence count equals `#thick`!
type CosetSingleEnv is Data:
  CSE{
    n0: Nat,
    k: Nat,
    nu: Nat,
    s0: Nat,
    hn0: N.NatLe(1n, n0),
    hk: N.NatLe(1n, k),
    hnu: IsUnitMod(N.nat_mul(n0, k), nu),
    hs0_lt: N.NatLt(s0, N.nat_mul(n0, k))
  }

def cse_n0(e: CosetSingleEnv) -> Nat: match e: case CSE{n0, _, _, _, _, _, _, _}: n0
def cse_k(e: CosetSingleEnv) -> Nat: match e: case CSE{_, k, _, _, _, _, _, _}: k
def cse_nu(e: CosetSingleEnv) -> Nat: match e: case CSE{_, _, nu, _, _, _, _, _}: nu
def cse_s0(e: CosetSingleEnv) -> Nat: match e: case CSE{_, _, _, s0, _, _, _, _}: s0

def coset_single_hit_iff(+e: CosetSingleEnv, +tau: Nat, htop: ListMem(tau, tops_list(cse_n0(e), cse_k(e)))) ->
  {nat_eq_bool(coset_map(N.nat_mul(cse_n0(e), cse_k(e)), cse_nu(e), tau), cse_s0(e)) ==
   nat_eq_bool(tau, coset_inv_map(N.nat_mul(cse_n0(e), cse_k(e)), cse_nu(e), cse_s0(e))) : Bool}:
  match e htop:
    case CSE{+n0, +k, +nu, +s0, +hn0, +hk, +hnu, +hs0_lt} htop1:
      +n1 = N.nat_mul(n0, k)
      +hn1 = nat_mul_pos(n0, k, hn0, hk)
      +htau_lt = B.PAnd.fst(&2, &2, N.NatLt(tau, n1), B.PAnd<&2, &2, IsUnitMod(n1, tau), ModEq(n0, tau, 1n)>, tops_mem_sound(n0, k, tau, htop1))
      bool_eq_of_iff.go(
        nat_eq_bool(coset_map(n1, nu, tau), s0),
        nat_eq_bool(tau, coset_inv_map(n1, nu, s0)),
        hfwd =>
          +h1 = nat_eq_bool_sound(coset_map(n1, nu, tau), s0, hfwd)
          nat_eq_bool_complete(tau, coset_inv_map(n1, nu, s0),
            Equal.trans(Nat, tau, coset_inv_map(n1, nu, coset_map(n1, nu, tau)), coset_inv_map(n1, nu, s0),
              Equal.sym(Nat, coset_inv_map(n1, nu, coset_map(n1, nu, tau)), tau, coset_map_inv_l(n1, nu, tau, hn1, hnu, htau_lt)),
              Equal.cong(Nat, Nat, t => coset_inv_map(n1, nu, t), coset_map(n1, nu, tau), s0, h1))),
        hbwd =>
          +h2 = nat_eq_bool_sound(tau, coset_inv_map(n1, nu, s0), hbwd)
          nat_eq_bool_complete(coset_map(n1, nu, tau), s0,
            Equal.trans(Nat, coset_map(n1, nu, tau), coset_map(n1, nu, coset_inv_map(n1, nu, s0)), s0,
              Equal.cong(Nat, Nat, t => coset_map(n1, nu, t), tau, coset_inv_map(n1, nu, s0), h2),
              coset_map_inv_r(n1, nu, s0, hn1, hnu, hs0_lt))))

type CosetSplitEnv is Data:
  CSpE{
    n0: Nat,
    k: Nat,
    nu: Nat,
    s0: Nat,
    rest: List<&2, Nat>,
    hnm: {list_mem_bool(s0, rest) == False{} : Bool}
  }

def cspe_n0(e: CosetSplitEnv) -> Nat: match e: case CSpE{n0, _, _, _, _, _}: n0
def cspe_k(e: CosetSplitEnv) -> Nat: match e: case CSpE{_, k, _, _, _, _}: k
def cspe_nu(e: CosetSplitEnv) -> Nat: match e: case CSpE{_, _, nu, _, _, _}: nu
def cspe_s0(e: CosetSplitEnv) -> Nat: match e: case CSpE{_, _, _, s0, _, _}: s0
def cspe_rest(e: CosetSplitEnv) -> List<&2, Nat>: match e: case CSpE{_, _, _, _, rest, _}: rest

def coset_split_disj(+e: CosetSplitEnv, +tau: Nat,
  h1: {nat_eq_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_s0(e)) == True{} : Bool},
  h2: {list_mem_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_rest(e)) == True{} : Bool}) -> Empty:
  match e h1 h2:
    case CSpE{+n0, +k, +nu, +s0, +rest, hnm} heq hm:
      +hmap = nat_eq_bool_sound(coset_map(N.nat_mul(n0, k), nu, tau), s0, heq)
      +hs0_in = Equal.trans(Bool, list_mem_bool(s0, rest), list_mem_bool(coset_map(N.nat_mul(n0, k), nu, tau), rest), True{},
        Equal.cong(Nat, Bool, t => list_mem_bool(t, rest), s0, coset_map(N.nat_mul(n0, k), nu, tau), Equal.sym(Nat, coset_map(N.nat_mul(n0, k), nu, tau), s0, hmap)),
        hm)
      N.bool_false_ne_true(Equal.trans(Bool, False{}, list_mem_bool(s0, rest), True{},
        Equal.sym(Bool, list_mem_bool(s0, rest), False{}, hnm), hs0_in))

def count_if_map_env(~E1: Data, ~E2: Data, ~proj: E1 -> E2, ~pred: E2 -> Nat -> Bool, +e1: E1, xs: List<&2, Nat>) ->
  {count_if(~E1, ~x => t => pred(proj(x), t), e1, xs) == count_if(~E2, ~pred, proj(e1), xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +rest}:
      Equal.cong(Nat, Nat, m => nat_if(Nat, pred(proj(e1), h), 1n+m, m),
        count_if(~E1, ~x => t => pred(proj(x), t), e1, rest),
        count_if(~E2, ~pred, proj(e1), rest),
        count_if_map_env(~E1, ~E2, ~proj, ~pred, e1, rest))

def coset_hit_count_nil(+n1: Nat, +nu: Nat, xs: List<&2, Nat>) ->
  {coset_hit_count(n1, xs, Nil{}, nu) == 0n : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, rest}: coset_hit_count_nil(n1, nu, rest)

def coset_incidence_count_eq(+n0: Nat, +k: Nat, +nu: Nat, thick: List<&2, Nat>,
  +hn0: N.NatLe(1n, n0), +hk: N.NatLe(1n, k),
  +hnu: IsUnitMod(N.nat_mul(n0, k), nu), +hnu1: ModEq(n0, nu, 1n),
  hnd: NoDup(thick), hth: IsThickSubset(n0, N.nat_mul(n0, k), thick)) ->
  {coset_hit_count(N.nat_mul(n0, k), tops_list(n0, k), thick, nu) == list_len(thick) : Nat}:
  match thick hnd hth:
    case Nil{} _ _: coset_hit_count_nil(N.nat_mul(n0, k), nu, tops_list(n0, k))
    case Con{+s0, +rest} B.AndIntro{hnm, hnd_r} B.AndIntro{+hs0, hth_r}:
      +n1 = N.nat_mul(n0, k)
      +tops = tops_list(n0, k)
      +sp_env = {CSpE{n0, k, nu, s0, rest, hnm} : CosetSplitEnv}
      +hmap_all = count_if_map_env(~CosetSplitEnv, ~Triple2<Nat, Nat, List<&2, Nat>>,
        ~e => MkTriple{N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), Con{cspe_s0(e), cspe_rest(e)}},
        ~tr => tau => list_mem_bool(coset_map(triple_1(Nat, Nat, List<&2, Nat>, tr), triple_2(Nat, Nat, List<&2, Nat>, tr), tau),
                                    triple_3(Nat, Nat, List<&2, Nat>, tr)),
        sp_env, tops)
      +hsplit = count_if_disjoint_or(~CosetSplitEnv,
        ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_s0(e)),
        ~e => tau => list_mem_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_rest(e)),
        ~e => tops_list(cspe_n0(e), cspe_k(e)),
        ~e => tau => _ => h1 => h2 => coset_split_disj(e, tau, h1, h2),
        sp_env)
      +hs0_lt = B.PAnd.fst(&2, &2, N.NatLt(s0, n1), B.PAnd<&2, &2, IsUnitMod(n1, s0), ModEq(n0, s0, mod_neg(n0, 1n))>, hs0)
      +cse = {CSE{n0, k, nu, s0, hn0, hk, hnu, hs0_lt} : CosetSingleEnv}
      +tau0 = coset_inv_map(n1, nu, s0)
      +hmap_s0_a = count_if_map_env(~CosetSplitEnv, ~Triple2<Nat, Nat, Nat>,
        ~e => MkTriple{N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), cspe_s0(e)},
        ~tr => tau => nat_eq_bool(coset_map(triple_1(Nat, Nat, Nat, tr), triple_2(Nat, Nat, Nat, tr), tau), triple_3(Nat, Nat, Nat, tr)),
        sp_env, tops)
      +hmap_s0_b = count_if_map_env(~CosetSingleEnv, ~Triple2<Nat, Nat, Nat>,
        ~e => MkTriple{N.nat_mul(cse_n0(e), cse_k(e)), cse_nu(e), cse_s0(e)},
        ~tr => tau => nat_eq_bool(coset_map(triple_1(Nat, Nat, Nat, tr), triple_2(Nat, Nat, Nat, tr), tau), triple_3(Nat, Nat, Nat, tr)),
        cse, tops)
      +hext_s0 = count_if_ext(~CosetSingleEnv,
        ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cse_n0(e), cse_k(e)), cse_nu(e), tau), cse_s0(e)),
        ~e => tau => nat_eq_bool(tau, coset_inv_map(N.nat_mul(cse_n0(e), cse_k(e)), cse_nu(e), cse_s0(e))),
        ~e => tops_list(cse_n0(e), cse_k(e)),
        ~e => tau => htop => coset_single_hit_iff(e, tau, htop),
        cse)
      +hmap_tau0 = count_if_map_env(~CosetSingleEnv, ~Nat,
        ~e => coset_inv_map(N.nat_mul(cse_n0(e), cse_k(e)), cse_nu(e), cse_s0(e)),
        ~k0 => tau => nat_eq_bool(tau, k0),
        cse, tops)
      +hcnt_s0 = Equal.trans(Nat,
        count_if(~CosetSplitEnv, ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_s0(e)), sp_env, tops),
        count_if(~Nat, ~k0 => tau => nat_eq_bool(tau, k0), tau0, tops), 1n,
        Equal.trans(Nat,
          count_if(~CosetSplitEnv, ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_s0(e)), sp_env, tops),
          count_if(~CosetSingleEnv, ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cse_n0(e), cse_k(e)), cse_nu(e), tau), cse_s0(e)), cse, tops),
          count_if(~Nat, ~k0 => tau => nat_eq_bool(tau, k0), tau0, tops),
          Equal.trans(Nat,
            count_if(~CosetSplitEnv, ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_s0(e)), sp_env, tops),
            count_if(~Triple2<Nat, Nat, Nat>, ~tr => tau => nat_eq_bool(coset_map(triple_1(Nat, Nat, Nat, tr), triple_2(Nat, Nat, Nat, tr), tau), triple_3(Nat, Nat, Nat, tr)), MkTriple{n1, nu, s0}, tops),
            count_if(~CosetSingleEnv, ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cse_n0(e), cse_k(e)), cse_nu(e), tau), cse_s0(e)), cse, tops),
            hmap_s0_a,
            Equal.sym(Nat,
              count_if(~CosetSingleEnv, ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cse_n0(e), cse_k(e)), cse_nu(e), tau), cse_s0(e)), cse, tops),
              count_if(~Triple2<Nat, Nat, Nat>, ~tr => tau => nat_eq_bool(coset_map(triple_1(Nat, Nat, Nat, tr), triple_2(Nat, Nat, Nat, tr), tau), triple_3(Nat, Nat, Nat, tr)), MkTriple{n1, nu, s0}, tops),
              hmap_s0_b)),
          Equal.trans(Nat,
            count_if(~CosetSingleEnv, ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cse_n0(e), cse_k(e)), cse_nu(e), tau), cse_s0(e)), cse, tops),
            count_if(~CosetSingleEnv, ~e => tau => nat_eq_bool(tau, coset_inv_map(N.nat_mul(cse_n0(e), cse_k(e)), cse_nu(e), cse_s0(e))), cse, tops),
            count_if(~Nat, ~k0 => tau => nat_eq_bool(tau, k0), tau0, tops),
            hext_s0, hmap_tau0)),
        count_eq_mem(tau0, tops, tops_nodup(n0, k), coset_inv_lands_in_tops(n0, k, nu, s0, hn0, hk, hnu, hnu1, hs0)))
      +hmap_rest = count_if_map_env(~CosetSplitEnv, ~Triple2<Nat, Nat, List<&2, Nat>>,
        ~e => MkTriple{N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), cspe_rest(e)},
        ~tr => tau => list_mem_bool(coset_map(triple_1(Nat, Nat, List<&2, Nat>, tr), triple_2(Nat, Nat, List<&2, Nat>, tr), tau),
                                    triple_3(Nat, Nat, List<&2, Nat>, tr)),
        sp_env, tops)
      +hcnt_rest = Equal.trans(Nat,
        count_if(~CosetSplitEnv, ~e => tau => list_mem_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_rest(e)), sp_env, tops),
        coset_hit_count(n1, tops, rest, nu), list_len(rest),
        hmap_rest,
        coset_incidence_count_eq(n0, k, nu, rest, hn0, hk, hnu, hnu1, hnd_r, hth_r))
      Equal.trans(Nat, coset_hit_count(n1, tops, Con{s0, rest}, nu),
        Nat.add(count_if(~CosetSplitEnv, ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_s0(e)), sp_env, tops),
                count_if(~CosetSplitEnv, ~e => tau => list_mem_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_rest(e)), sp_env, tops)),
        1n+list_len(rest),
        Equal.trans(Nat, coset_hit_count(n1, tops, Con{s0, rest}, nu),
          count_if(~CosetSplitEnv, ~e => tau => bool_or(nat_eq_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_s0(e)),
                                                        list_mem_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_rest(e))), sp_env, tops),
          Nat.add(count_if(~CosetSplitEnv, ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_s0(e)), sp_env, tops),
                  count_if(~CosetSplitEnv, ~e => tau => list_mem_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_rest(e)), sp_env, tops)),
          Equal.sym(Nat,
            count_if(~CosetSplitEnv, ~e => tau => bool_or(nat_eq_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_s0(e)),
                                                          list_mem_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_rest(e))), sp_env, tops),
            coset_hit_count(n1, tops, Con{s0, rest}, nu), hmap_all),
          hsplit),
        Equal.trans(Nat,
          Nat.add(count_if(~CosetSplitEnv, ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_s0(e)), sp_env, tops),
                  count_if(~CosetSplitEnv, ~e => tau => list_mem_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_rest(e)), sp_env, tops)),
          Nat.add(1n, count_if(~CosetSplitEnv, ~e => tau => list_mem_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_rest(e)), sp_env, tops)),
          1n+list_len(rest),
          Equal.cong(Nat, Nat, t => Nat.add(t, count_if(~CosetSplitEnv, ~e => tau => list_mem_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_rest(e)), sp_env, tops)),
            count_if(~CosetSplitEnv, ~e => tau => nat_eq_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_s0(e)), sp_env, tops), 1n, hcnt_s0),
          Equal.cong(Nat, Nat, t => 1n+t,
            count_if(~CosetSplitEnv, ~e => tau => list_mem_bool(coset_map(N.nat_mul(cspe_n0(e), cspe_k(e)), cspe_nu(e), tau), cspe_rest(e)), sp_env, tops),
            list_len(rest), hcnt_rest)))

# Unified Coset-Incidence Counting Theorem:
# For `N0 >= 1`, `K >= 1`, `N1 = N0 * K`, `tops = tops_list(N0, K)`, any deduplicated
# `thick` subset of units mod `N1` with `sigma ≡ -1 (mod N0)`, and any unit `nu` mod `N1`:
#   #{tau in tops | (-nu * tau) mod N1 in thick} == (if nu ≡ 1 mod N0 then #thick else 0)!
def coset_incidence_count.go(+n0: Nat, +k: Nat, +nu: Nat, +thick: List<&2, Nat>,
  +hn0: N.NatLe(1n, n0), +hk: N.NatLe(1n, k),
  +hnu: IsUnitMod(N.nat_mul(n0, k), nu),
  hnd: NoDup(thick), +hth: IsThickSubset(n0, N.nat_mul(n0, k), thick),
  b: Bool, hb: {mod_eq_bool(n0, nu, 1n) == b : Bool}) ->
  {coset_hit_count(N.nat_mul(n0, k), tops_list(n0, k), thick, nu) == nat_if(Nat, b, list_len(thick), 0n) : Nat}:
  match b hb:
    case True{} ht:
      coset_incidence_count_eq(n0, k, nu, thick, hn0, hk, hnu, mod_eq_bool_sound(n0, nu, 1n, ht), hnd, hth)
    case False{} hf:
      coset_incidence_count_ne(n0, k, nu, thick, hn0, hk, hth, h => mod_eq_bool_false_ne(n0, nu, 1n, hf, h))

def coset_incidence_count(+n0: Nat, +k: Nat, +nu: Nat, +thick: List<&2, Nat>,
  +hn0: N.NatLe(1n, n0), +hk: N.NatLe(1n, k),
  +hnu: IsUnitMod(N.nat_mul(n0, k), nu),
  hnd: NoDup(thick), +hth: IsThickSubset(n0, N.nat_mul(n0, k), thick)) ->
  {coset_hit_count(N.nat_mul(n0, k), tops_list(n0, k), thick, nu) == nat_if(Nat, mod_eq_bool(n0, nu, 1n), list_len(thick), 0n) : Nat}:
  coset_incidence_count.go(n0, k, nu, thick, hn0, hk, hnu, hnd, hth, mod_eq_bool(n0, nu, 1n), {==})

# ============================================================================
# 4. Concrete Computational Non-Vacuity Witnesses
# ============================================================================

# 1. Modular inverse: 3^{-1} ≡ 5 (mod 7)
def check_mod_inv_7_3() -> {mod_inv(7n, 3n) == 5n : Nat}:
  {==}

def check_mod_inv_7_3_law() -> ModEq(7n, N.nat_mul(3n, mod_inv(7n, 3n)), 1n):
  mod_inv_mul(7n, 3n, B.ExIntro{6n, {==}}, {==})

# 2. Constructive CRT: x ≡ 2 (mod 3), x ≡ 3 (mod 5) => x = 8 < 15
def check_crt_3_5_val() -> {crt_val(3n, 5n, 2n, 3n) == 8n : Nat}:
  {==}

def check_crt_3_5_witness() -> CRTWitness<3n, 5n, 2n, 3n>:
  crt_exists(3n, 5n, 2n, 3n, B.ExIntro{2n, {==}}, B.ExIntro{4n, {==}}, {==})

# 3. Prime field F_7 inverse law (7 is prime, 3 ≢ 0 mod 7)
def check_fp_7_inv_3() -> ModEq(7n, N.nat_mul(3n, mod_inv(7n, 3n)), 1n):
  fp_inv_law(7n, {==}, 3n, h => N.nat_succ_ne_zero(2n, h))

# 4. Gaussian Complex `ST.C2` 4th-root-of-unity orthogonality: 1 + i + i^2 + i^3 == 0
def check_c2_i_ne_one() -> B.Not(ST.C2.eq(ST.C2.i(), ST.C2.one())):
  h =>
    hre = B.PAnd.fst(&2, &2, B.Q.eq(B.Q.zero(), B.Q.one()), B.Q.eq(B.Q.one(), B.Q.zero()), h)
    B.Q.lt_not_le(B.Q.zero(), B.Q.one(), B.Q.pos_one(), B.Q.le_of_eq(B.Q.one(), B.Q.zero(), B.Q.eq_sym(B.Q.zero(), B.Q.one(), hre)))

def check_c2_i_ortho_zero() -> ST.C2.eq(geom_sum(~C2Ring(), ST.C2.i(), 4n), ST.C2.zero()):
  c2_cyclic_ortho_zero(ST.C2.i(), 4n, {B.AndIntro{{==}, {==}} : ST.C2.eq(rpow(~C2Ring(), ST.C2.i(), 4n), ST.C2.one())}, check_c2_i_ne_one())

# 5. Coset-Incidence Counting non-vacuity: N0 = 3, K = 4, N1 = 12, thick = [5, 11]
def check_thick_3_12() -> List<&2, Nat>:
  Con{5n, Con{11n, Nil{}}}

def check_coset_incidence_hit_7() ->
  {coset_hit_count(12n, tops_list(3n, 4n), check_thick_3_12(), 7n) == 2n : Nat}:
  coset_incidence_count(3n, 4n, 7n, check_thick_3_12(),
    B.ExIntro{2n, {==}}, B.ExIntro{3n, {==}}, {==},
    B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}},
    B.AndIntro{B.AndIntro{B.ExIntro{6n, {==}}, B.AndIntro{{==}, {==}}},
      B.AndIntro{B.AndIntro{B.ExIntro{0n, {==}}, B.AndIntro{{==}, {==}}}, Unit{}}})

def check_coset_incidence_miss_5() ->
  {coset_hit_count(12n, tops_list(3n, 4n), check_thick_3_12(), 5n) == 0n : Nat}:
  coset_incidence_count(3n, 4n, 5n, check_thick_3_12(),
    B.ExIntro{2n, {==}}, B.ExIntro{3n, {==}}, {==},
    B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}},
    B.AndIntro{B.AndIntro{B.ExIntro{6n, {==}}, B.AndIntro{{==}, {==}}},
      B.AndIntro{B.AndIntro{B.ExIntro{0n, {==}}, B.AndIntro{{==}, {==}}}, Unit{}}})
