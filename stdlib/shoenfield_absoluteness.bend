import Base
import ../kernel/rationals.bend as B
import ../kernel/naturals.bend as N
import ../kernel/full_topos.bend as FT
import ../kernel/russell_boundary.bend as RB
import ../kernel/syntactic_forcing.bend as SF
import ../kernel/omega_completeness.bend as OC
import ../kernel/hurwitz_omega.bend as HO
import ./product_forcing.bend as PF
import ./woodin_omega_logic.bend as WO

# ============================================================================
# Theory of N (`ToN`) — Shoenfield-Style Forcing Absoluteness (Peano &
# 4D Hurwitz Quaternions) & Master Woodin Ω-Logic Certificate
# (`stdlib/shoenfield_absoluteness.bend`)
#
# 100% pure constructive Bend 2: ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`,
# ZERO Classical, ZERO `propext`, mandatory structural termination.
# ============================================================================


# ============================================================================
# Part 3 — Shoenfield-Style Absoluteness Bridge
# (Discrete `ω`-Logic Sits Inside Woodin `Ω`-Logic as Its Rigid Core!)
# ============================================================================

# --- 3.1 Constant-Valuation Forcing Frames (`ConstantFrame`) ---
# Atomic predicates independent of the forcing condition `p`, modeling rigid
# arithmetic / Hurwitz facts that forcing NEVER alters.

def ConstantFrameRaw(
  C: Data, le: C -> C -> Data,
  refl: PF.PosetRefl(C, le), trans: PF.PosetTrans(C, le),
  Truth: Nat -> Data
) -> SF.ForcingFrame:
  SF.MkForcingFrame{
    SF.MkForcingPoset{C, le, refl, trans},
    _ => i => Truth(i),
    _ => _ => _ => _ => h => h
  }

def ConstantFrame(~P: SF.ForcingPoset, ~Truth: Nat -> Data) -> SF.ForcingFrame:
  ConstantFrameRaw(
    SF.ForcingPoset.Cond(P),
    q => p => SF.ForcingPoset.le(P, q, p),
    +p => SF.ForcingPoset.le_refl(P, p),
    +r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(P, r, q, p, h1, h2),
    Truth
  )

def Const1Truth(A: Data, i: Nat) -> Data:
  match i:
    case 0n: A
    case 1n+_: Empty

def SingleConstFrameRaw(
  C: Data, le: C -> C -> Data,
  refl: PF.PosetRefl(C, le), trans: PF.PosetTrans(C, le),
  A: Data
) -> SF.ForcingFrame:
  ConstantFrameRaw(C, le, refl, trans, i => Const1Truth(A, i))

def SingleConstFrame(~P: SF.ForcingPoset, ~A: Data) -> SF.ForcingFrame:
  SingleConstFrameRaw(
    SF.ForcingPoset.Cond(P),
    q => p => SF.ForcingPoset.le(P, q, p),
    +p => SF.ForcingPoset.le_refl(P, p),
    +r => +q => +p => h1 => h2 => SF.ForcingPoset.le_trans(P, r, q, p, h1, h2),
    A
  )

# Lifting any truth witness `h : A` directly into `SF.BForces` on `SingleConstFrameRaw`
def const_atom_to_bforces(
  -C: Data, -le: C -> C -> Data,
  -refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  -A: Data,
  rf: PF.PosetRefl(C, le),
  +p: C,
  h: A
) -> SF.BForces(SingleConstFrameRaw(C, le, refl0, trans0, A), p, SF.FAtom{0n}):
  +q => _ => rk =>
    RB.rep_use1(SF.ExistsExt<SingleConstFrameRaw(C, le, refl0, trans0, A), q, SF.FAtom{0n}> -> Empty, rk)(
      SF.MkExistsExt{q, rf(q), h}
    )

# Refuting `ExistsExt` when a Bool-decidable constant atom evaluates to `False{}` / `True{}`
def const_false_eq_true_elim(
  -C: Data, -le: C -> C -> Data,
  -refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  -q: C,
  ex: SF.ExistsExt<SingleConstFrameRaw(C, le, refl0, trans0, {False{} == True{} : Bool}), q, SF.FAtom{0n}>
) -> Empty:
  match ex:
    case SF.MkExistsExt{_, _, hf}: B.Bool.false_ne_true(hf)

def rep_const_false_eq_true(
  -C: Data, -le: C -> C -> Data,
  -refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  -q: C, n: Nat
) -> RB.Copies(SF.ExistsExt<SingleConstFrameRaw(C, le, refl0, trans0, {False{} == True{} : Bool}), q, SF.FAtom{0n}> -> Empty, n):
  match n:
    case 0n: Unit{}
    case 1n+k: (ex => const_false_eq_true_elim(C, le, refl0, trans0, q, ex),
                rep_const_false_eq_true(C, le, refl0, trans0, q, k))

def const_true_eq_false_elim(
  -C: Data, -le: C -> C -> Data,
  -refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  -q: C,
  ex: SF.ExistsExt<SingleConstFrameRaw(C, le, refl0, trans0, {True{} == False{} : Bool}), q, SF.FAtom{0n}>
) -> Empty:
  match ex:
    case SF.MkExistsExt{_, _, ht}: B.Bool.true_ne_false(ht)

def rep_const_true_eq_false(
  -C: Data, -le: C -> C -> Data,
  -refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  -q: C, n: Nat
) -> RB.Copies(SF.ExistsExt<SingleConstFrameRaw(C, le, refl0, trans0, {True{} == False{} : Bool}), q, SF.FAtom{0n}> -> Empty, n):
  match n:
    case 0n: Unit{}
    case 1n+k: (ex => const_true_eq_false_elim(C, le, refl0, trans0, q, ex),
                rep_const_true_eq_false(C, le, refl0, trans0, q, k))

def const_bool_true_of_bforces.go(
  -C: Data, -le: C -> C -> Data,
  -refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  +p0: C, +hp0: le(p0, p0),
  +b: Bool,
  hb: SF.BForces(SingleConstFrameRaw(C, le, refl0, trans0, {b == True{} : Bool}), p0, SF.FAtom{0n})
) -> {b == True{} : Bool}:
  match b hb:
    case True{} _: {==}
    case False{} hb:
      B.Empty.elim({False{} == True{} : Bool},
        hb(p0, hp0, n => rep_const_false_eq_true(C, le, refl0, trans0, p0, n)))

def const_bool_false_of_bforces.go(
  -C: Data, -le: C -> C -> Data,
  -refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  +p0: C, +hp0: le(p0, p0),
  +b: Bool,
  hb: SF.BForces(SingleConstFrameRaw(C, le, refl0, trans0, {b == False{} : Bool}), p0, SF.FAtom{0n})
) -> {b == False{} : Bool}:
  match b hb:
    case False{} _: {==}
    case True{} hb:
      B.Empty.elim({True{} == False{} : Bool},
        hb(p0, hp0, n => rep_const_true_eq_false(C, le, refl0, trans0, p0, n)))

# General ConstantFrame Absoluteness for ANY Bool-decided family `dec : Nat -> Bool`
def BoolTruth(dec: Nat -> Bool, i: Nat) -> Data:
  {dec(i) == True{} : Bool}

def constant_frame_bool_elim(
  ~P: SF.ForcingPoset,
  ~dec: Nat -> Bool,
  +i: Nat,
  hfalse: {dec(i) == False{} : Bool},
  -q: SF.ForcingPoset.Cond(P),
  ex: SF.ExistsExt<ConstantFrame(~P, ~BoolTruth(dec)), q, SF.FAtom{i}>
) -> Empty:
  match ex:
    case SF.MkExistsExt{_, _, ht}:
      B.Bool.true_ne_false(Equal.trans(Bool, True{}, dec(i), False{}, Equal.sym(Bool, dec(i), True{}, ht), hfalse))

def rep_constant_frame_bool_elim(
  ~P: SF.ForcingPoset,
  ~dec: Nat -> Bool,
  +i: Nat,
  +hfalse: {dec(i) == False{} : Bool},
  -q: SF.ForcingPoset.Cond(P),
  n: Nat
) -> RB.Copies(SF.ExistsExt<ConstantFrame(~P, ~BoolTruth(dec)), q, SF.FAtom{i}> -> Empty, n):
  match n:
    case 0n: Unit{}
    case 1n+k: (ex => constant_frame_bool_elim(~P, ~dec, i, hfalse, q, ex),
                rep_constant_frame_bool_elim(~P, ~dec, i, hfalse, q, k))

def constant_frame_bool_bforces_fro.go(
  ~P: SF.ForcingPoset,
  ~dec: Nat -> Bool,
  +p0: SF.ForcingPoset.Cond(P),
  +i: Nat,
  bv: Bool,
  hbv: {dec(i) == bv : Bool},
  hb: SF.BForces(ConstantFrame(~P, ~BoolTruth(dec)), p0, SF.FAtom{i})
) -> {dec(i) == True{} : Bool}:
  match bv hbv:
    case True{} ht: ht
    case False{} +hf:
      B.Empty.elim({dec(i) == True{} : Bool},
        hb(p0, SF.ForcingPoset.le_refl(P, p0), n => rep_constant_frame_bool_elim(~P, ~dec, i, hf, p0, n)))

def constant_frame_omega_valid_iff(
  ~P: SF.ForcingPoset,
  ~dec: Nat -> Bool,
  +p0: SF.ForcingPoset.Cond(P),
  +i: Nat
) -> FT.Iff<WO.OmegaValidOver(~ConstantFrame(~P, ~BoolTruth(dec)), SF.FAtom{i}), {dec(i) == True{} : Bool}>:
  FT.Iff{
    hv => constant_frame_bool_bforces_fro.go(~P, ~dec, p0, i, dec(i), {==},
            WO.omega_valid_to_base(~ConstantFrame(~P, ~BoolTruth(dec)), SF.FAtom{i}, hv, p0)),
    +ht => WO.base_to_omega_valid(~ConstantFrame(~P, ~BoolTruth(dec)), SF.FAtom{i},
             +p => SF.forces_to_bforces(~ConstantFrame(~P, ~BoolTruth(dec)), p, SF.FAtom{i}, ht))
  }


# --- 3.2 Shoenfield Absoluteness for First-Order Peano Arithmetic (`OC.SentenceProof`) ---
# Every ground atomic relation is evaluated via genuine `SF.BForces` on a
# condition-independent `SingleConstFrameRaw`, and `FAll` quantifies across
# ALL forcing extensions `q <= p` and ALL standard natural numbers `n : Nat`.

def nnf_atom_count(phi: OC.NNFForm) -> Nat:
  match phi:
    case OC.FEq{_, _}: 1n
    case OC.FNeq{_, _}: 1n
    case OC.FLe{_, _}: 1n
    case OC.FGt{_, _}: 1n
    case OC.FAnd{a, b}: Nat.add(nnf_atom_count(a), nnf_atom_count(b))
    case OC.FOr{a, b}: Nat.add(nnf_atom_count(a), nnf_atom_count(b))
    case OC.FAll{body}: nnf_atom_count(body)
    case OC.FEx{body}: nnf_atom_count(body)

def ArithBForces.go(
  C: Data, le: C -> C -> Data,
  refl0: PF.PosetRefl(C, le), trans0: PF.PosetTrans(C, le),
  phi: OC.NNFForm, p: C, env: List<&2, Nat>
) -> Type:
  match phi:
    case OC.FEq{t1, t2}:
      SF.BForces(SingleConstFrameRaw(C, le, refl0, trans0,
        {N.nat_eq_bool(OC.eval(env, t1), OC.eval(env, t2)) == True{} : Bool}), p, SF.FAtom{0n})
    case OC.FNeq{t1, t2}:
      SF.BForces(SingleConstFrameRaw(C, le, refl0, trans0,
        {N.nat_eq_bool(OC.eval(env, t1), OC.eval(env, t2)) == False{} : Bool}), p, SF.FAtom{0n})
    case OC.FLe{t1, t2}:
      SF.BForces(SingleConstFrameRaw(C, le, refl0, trans0,
        {N.nat_le_bool(OC.eval(env, t1), OC.eval(env, t2)) == True{} : Bool}), p, SF.FAtom{0n})
    case OC.FGt{t1, t2}:
      SF.BForces(SingleConstFrameRaw(C, le, refl0, trans0,
        {N.nat_le_bool(OC.eval(env, t1), OC.eval(env, t2)) == False{} : Bool}), p, SF.FAtom{0n})
    case OC.FAnd{a, b}:
      B.PAnd<&0, &0, ArithBForces.go(C, le, refl0, trans0, a, p, env),
                     ArithBForces.go(C, le, refl0, trans0, b, p, env)>
    case OC.FOr{a, b}:
      B.POr<&0, &0, ArithBForces.go(C, le, refl0, trans0, a, p, env),
                    ArithBForces.go(C, le, refl0, trans0, b, p, env)>
    case OC.FAll{body}:
      @+q: C -> le(q, p) -> @+n: Nat -> ArithBForces.go(C, le, refl0, trans0, body, q, Con{n, env})
    case OC.FEx{body}:
      B.PEx<&2, &0, Nat, n => ArithBForces.go(C, le, refl0, trans0, body, p, Con{n, env})>

def ArithBForcesPoset(~P: SF.ForcingPoset, p: SF.ForcingPoset.Cond(P), phi: OC.NNFForm) -> Type:
  ArithBForces.go(
    SF.ForcingPoset.Cond(P),
    q => r => SF.ForcingPoset.le(P, q, r),
    +x => SF.ForcingPoset.le_refl(P, x),
    +r => +q => +x => h1 => h2 => SF.ForcingPoset.le_trans(P, r, q, x, h1, h2),
    phi, p, Nil{}
  )

# Peano Ω-Validity across ALL forcing posets & ALL conditions:
def ArithOmegaValid(phi: OC.NNFForm) -> Type:
  @C: Data ->
  @le: (C -> C -> Data) ->
  @refl0: PF.PosetRefl(C, le) ->
  @trans0: PF.PosetTrans(C, le) ->
  @refl_rep: RB.Rep(PF.PosetRefl(C, le)) ->
  @+p: C ->
  ArithBForces.go(C, le, refl0, trans0, phi, p, Nil{})

def arith_omega_valid_at(~P: SF.ForcingPoset, +phi: OC.NNFForm, hv: ArithOmegaValid(phi),
  +p: SF.ForcingPoset.Cond(P)) -> ArithBForcesPoset(~P, p, phi):
  hv(
    SF.ForcingPoset.Cond(P),
    q => r => SF.ForcingPoset.le(P, q, r),
    +x => SF.ForcingPoset.le_refl(P, x),
    +r => +q => +x => h1 => h2 => SF.ForcingPoset.le_trans(P, r, q, x, h1, h2),
    PF.poset_refl_rep(~P),
    p
  )

def holds_in_n_to_arith_bforces(
  -C: Data, -le: C -> C -> Data,
  -refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  +phi: OC.NNFForm, +env: List<&2, Nat>, +p: C,
  cs: RB.Copies(PF.PosetRefl(C, le), nnf_atom_count(phi)),
  h: OC.HoldsInN(phi, env)
) -> ArithBForces.go(C, le, refl0, trans0, phi, p, env):
  match phi cs h:
    case OC.FEq{+t1, +t2} cs h:
      (rf, _) = cs
      const_atom_to_bforces(C, le, refl0, trans0,
        {N.nat_eq_bool(OC.eval(env, t1), OC.eval(env, t2)) == True{} : Bool},
        rf, p, N.nat_eq_bool_complete(OC.eval(env, t1), OC.eval(env, t2), h))
    case OC.FNeq{+t1, +t2} cs h:
      (rf, _) = cs
      const_atom_to_bforces(C, le, refl0, trans0,
        {N.nat_eq_bool(OC.eval(env, t1), OC.eval(env, t2)) == False{} : Bool},
        rf, p, N.nat_eq_bool_false_complete(OC.eval(env, t1), OC.eval(env, t2), h))
    case OC.FLe{+t1, +t2} cs h:
      (rf, _) = cs
      const_atom_to_bforces(C, le, refl0, trans0,
        {N.nat_le_bool(OC.eval(env, t1), OC.eval(env, t2)) == True{} : Bool},
        rf, p, N.nat_le_bool_complete(OC.eval(env, t1), OC.eval(env, t2), h))
    case OC.FGt{+t1, +t2} cs h:
      (rf, _) = cs
      const_atom_to_bforces(C, le, refl0, trans0,
        {N.nat_le_bool(OC.eval(env, t1), OC.eval(env, t2)) == False{} : Bool},
        rf, p, N.nat_le_bool_false_complete(OC.eval(env, t1), OC.eval(env, t2), h))
    case OC.FAnd{+a, +b} cs B.AndIntro{ha, hb}:
      PF.copies_split_cps(PF.PosetRefl(C, le), nnf_atom_count(a), nnf_atom_count(b),
        ArithBForces.go(C, le, refl0, trans0, OC.FAnd{a, b}, p, env),
        cs,
        ca => cb => B.AndIntro{
          holds_in_n_to_arith_bforces(C, le, refl0, trans0, a, env, p, ca, ha),
          holds_in_n_to_arith_bforces(C, le, refl0, trans0, b, env, p, cb, hb)
        })
    case OC.FOr{+a, +b} cs B.OrL{ha}:
      PF.copies_split_cps(PF.PosetRefl(C, le), nnf_atom_count(a), nnf_atom_count(b),
        ArithBForces.go(C, le, refl0, trans0, OC.FOr{a, b}, p, env),
        cs,
        ca => _ => B.OrL{holds_in_n_to_arith_bforces(C, le, refl0, trans0, a, env, p, ca, ha)})
    case OC.FOr{+a, +b} cs B.OrR{hb}:
      PF.copies_split_cps(PF.PosetRefl(C, le), nnf_atom_count(a), nnf_atom_count(b),
        ArithBForces.go(C, le, refl0, trans0, OC.FOr{a, b}, p, env),
        cs,
        _ => cb => B.OrR{holds_in_n_to_arith_bforces(C, le, refl0, trans0, b, env, p, cb, hb)})
    case OC.FAll{+body} cs hall:
      +q => _ => +n => holds_in_n_to_arith_bforces(C, le, refl0, trans0, body, Con{n, env}, q, cs, hall(n))
    case OC.FEx{+body} cs B.ExIntro{+n, hn}:
      B.ExIntro{n, holds_in_n_to_arith_bforces(C, le, refl0, trans0, body, Con{n, env}, p, cs, hn)}

def arith_bforces_to_holds_in_n(
  -C: Data, -le: C -> C -> Data,
  -refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  +p0: C, +hp0: le(p0, p0),
  +phi: OC.NNFForm, +env: List<&2, Nat>,
  hb: ArithBForces.go(C, le, refl0, trans0, phi, p0, env)
) -> OC.HoldsInN(phi, env):
  match phi hb:
    case OC.FEq{+t1, +t2} hb:
      N.nat_eq_bool_sound(OC.eval(env, t1), OC.eval(env, t2),
        const_bool_true_of_bforces.go(C, le, refl0, trans0, p0, hp0,
          N.nat_eq_bool(OC.eval(env, t1), OC.eval(env, t2)), hb))
    case OC.FNeq{+t1, +t2} hb:
      N.nat_eq_bool_false_sound(OC.eval(env, t1), OC.eval(env, t2),
        const_bool_false_of_bforces.go(C, le, refl0, trans0, p0, hp0,
          N.nat_eq_bool(OC.eval(env, t1), OC.eval(env, t2)), hb))
    case OC.FLe{+t1, +t2} hb:
      N.nat_le_bool_sound(OC.eval(env, t1), OC.eval(env, t2),
        const_bool_true_of_bforces.go(C, le, refl0, trans0, p0, hp0,
          N.nat_le_bool(OC.eval(env, t1), OC.eval(env, t2)), hb))
    case OC.FGt{+t1, +t2} hb:
      N.nat_le_bool_false_sound(OC.eval(env, t1), OC.eval(env, t2),
        const_bool_false_of_bforces.go(C, le, refl0, trans0, p0, hp0,
          N.nat_le_bool(OC.eval(env, t1), OC.eval(env, t2)), hb))
    case OC.FAnd{+a, +b} B.AndIntro{ha, hb}:
      B.AndIntro{
        arith_bforces_to_holds_in_n(C, le, refl0, trans0, p0, hp0, a, env, ha),
        arith_bforces_to_holds_in_n(C, le, refl0, trans0, p0, hp0, b, env, hb)
      }
    case OC.FOr{+a, +b} B.OrL{ha}:
      B.OrL{arith_bforces_to_holds_in_n(C, le, refl0, trans0, p0, hp0, a, env, ha)}
    case OC.FOr{+a, +b} B.OrR{hb}:
      B.OrR{arith_bforces_to_holds_in_n(C, le, refl0, trans0, p0, hp0, b, env, hb)}
    case OC.FAll{+body} hall:
      +n => arith_bforces_to_holds_in_n(C, le, refl0, trans0, p0, hp0, body, Con{n, env}, hall(p0, hp0, n))
    case OC.FEx{+body} B.ExIntro{+n, hn}:
      B.ExIntro{n, arith_bforces_to_holds_in_n(C, le, refl0, trans0, p0, hp0, body, Con{n, env}, hn)}

# THEOREM 3A (SHOENFIELD PEANO ABSOLUTENESS — DISCRETE ω-ARITHMETIC IS FORCING-INVARIANT):
def shoenfield_peano_to_omega(+f: OC.NNFForm, d: OC.SentenceProof(f)) -> ArithOmegaValid(f):
  C => le => refl0 => trans0 => refl_rep => +p =>
    holds_in_n_to_arith_bforces(C, le, refl0, trans0, f, Nil{}, p,
      refl_rep(nnf_atom_count(f)), OC.sentence_omega_sound(f, d))

def shoenfield_peano_from_inhabited_poset(
  -C: Data, -le: C -> C -> Data,
  refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  +p0: C,
  +f: OC.NNFForm,
  hb: ArithBForces.go(C, le, refl0, trans0, f, p0, Nil{})
) -> OC.SentenceProof(f):
  OC.sentence_omega_complete(f,
    arith_bforces_to_holds_in_n(C, le, refl0, trans0, p0, refl0(p0), f, Nil{}, hb))

def shoenfield_peano_from_poset(
  ~P: SF.ForcingPoset,
  +p0: SF.ForcingPoset.Cond(P),
  +f: OC.NNFForm,
  hb: ArithBForcesPoset(~P, p0, f)
) -> OC.SentenceProof(f):
  shoenfield_peano_from_inhabited_poset(
    SF.ForcingPoset.Cond(P),
    q => r => SF.ForcingPoset.le(P, q, r),
    +x => SF.ForcingPoset.le_refl(P, x),
    +r => +q => +x => h1 => h2 => SF.ForcingPoset.le_trans(P, r, q, x, h1, h2),
    p0, f, hb
  )

def shoenfield_peano_absoluteness(+f: OC.NNFForm) ->
  FT.Iff<OC.SentenceProof(f), ArithOmegaValid(f)>:
  FT.Iff{
    d => shoenfield_peano_to_omega(f, d),
    hv => shoenfield_peano_from_poset(~PF.TrivialPoset(), Unit{}, f, arith_omega_valid_at(~PF.TrivialPoset(), f, hv, Unit{}))
  }

def shoenfield_peano_absoluteness_poset(~P: SF.ForcingPoset, +p0: SF.ForcingPoset.Cond(P), +f: OC.NNFForm) ->
  FT.Iff<OC.SentenceProof(f), @+p: SF.ForcingPoset.Cond(P) -> ArithBForcesPoset(~P, p, f)>:
  FT.Iff{
    d => +p => arith_omega_valid_at(~P, f, shoenfield_peano_to_omega(f, d), p),
    hall => shoenfield_peano_from_poset(~P, p0, f, hall(p0))
  }

# Concrete Peano Shoenfield Absoluteness Witnesses (including 3-alternation `∀∃∀` prime divisor!)
def peano_add_comm_omega_absolute() -> ArithOmegaValid(OC.FormAddComm()):
  shoenfield_peano_to_omega(OC.FormAddComm(), OC.omega_thm_add_comm())

def peano_mul_comm_omega_absolute() -> ArithOmegaValid(OC.FormMulComm()):
  shoenfield_peano_to_omega(OC.FormMulComm(), OC.omega_thm_mul_comm())

def peano_prime_divisor_omega_absolute() -> ArithOmegaValid(OC.FormEveryGe2HasPrimeDivisor()):
  shoenfield_peano_to_omega(OC.FormEveryGe2HasPrimeDivisor(), OC.omega_thm_every_ge2_has_prime_divisor())


# --- 3.3 Universal Polymorphic Shoenfield Absoluteness (`HO.PolySig`) &
#         4D Hurwitz Quaternion Absoluteness (`shoenfield_hurwitz_absoluteness`) ---

def poly_atom_count(-Rel: Data, phi: HO.PolyForm<Rel>) -> Nat:
  match phi:
    case HO.PAtom{_}: 1n
    case HO.PNegAtom{_}: 1n
    case HO.PAnd{a, b}: Nat.add(poly_atom_count(Rel, a), poly_atom_count(Rel, b))
    case HO.POr{a, b}: Nat.add(poly_atom_count(Rel, a), poly_atom_count(Rel, b))
    case HO.PAll{body}: poly_atom_count(Rel, body)
    case HO.PEx{body}: poly_atom_count(Rel, body)

def PolyBForces.go(
  ~Sig: HO.PolySig,
  C: Data, le: C -> C -> Data,
  refl0: PF.PosetRefl(C, le), trans0: PF.PosetTrans(C, le),
  phi: HO.PolyForm<HO.PolySig.Rel(Sig)>,
  p: C,
  env: List<&2, HO.PolySig.D(Sig)>
) -> Type:
  match phi:
    case HO.PAtom{r}:
      SF.BForces(SingleConstFrameRaw(C, le, refl0, trans0,
        {HO.PolySig.eval_rel(Sig, env, r) == True{} : Bool}), p, SF.FAtom{0n})
    case HO.PNegAtom{r}:
      SF.BForces(SingleConstFrameRaw(C, le, refl0, trans0,
        {HO.PolySig.eval_rel(Sig, env, r) == False{} : Bool}), p, SF.FAtom{0n})
    case HO.PAnd{a, b}:
      B.PAnd<&0, &0, PolyBForces.go(~Sig, C, le, refl0, trans0, a, p, env),
                     PolyBForces.go(~Sig, C, le, refl0, trans0, b, p, env)>
    case HO.POr{a, b}:
      B.POr<&0, &0, PolyBForces.go(~Sig, C, le, refl0, trans0, a, p, env),
                    PolyBForces.go(~Sig, C, le, refl0, trans0, b, p, env)>
    case HO.PAll{body}:
      @+q: C -> le(q, p) -> @+x: HO.PolySig.D(Sig) -> PolyBForces.go(~Sig, C, le, refl0, trans0, body, q, Con{x, env})
    case HO.PEx{body}:
      B.PEx<&2, &0, HO.PolySig.D(Sig), x => PolyBForces.go(~Sig, C, le, refl0, trans0, body, p, Con{x, env})>

def PolyBForcesPoset(~Sig: HO.PolySig, ~P: SF.ForcingPoset, p: SF.ForcingPoset.Cond(P),
  phi: HO.PolyForm<HO.PolySig.Rel(Sig)>) -> Type:
  PolyBForces.go(
    ~Sig,
    SF.ForcingPoset.Cond(P),
    q => r => SF.ForcingPoset.le(P, q, r),
    +x => SF.ForcingPoset.le_refl(P, x),
    +r => +q => +x => h1 => h2 => SF.ForcingPoset.le_trans(P, r, q, x, h1, h2),
    phi, p, Nil{}
  )

def PolyOmegaValid(~Sig: HO.PolySig, phi: HO.PolyForm<HO.PolySig.Rel(Sig)>) -> Type:
  @C: Data ->
  @le: (C -> C -> Data) ->
  @refl0: PF.PosetRefl(C, le) ->
  @trans0: PF.PosetTrans(C, le) ->
  @refl_rep: RB.Rep(PF.PosetRefl(C, le)) ->
  @+p: C ->
  PolyBForces.go(~Sig, C, le, refl0, trans0, phi, p, Nil{})

def poly_omega_valid_at(~Sig: HO.PolySig, ~P: SF.ForcingPoset,
  +phi: HO.PolyForm<HO.PolySig.Rel(Sig)>, hv: PolyOmegaValid(~Sig, phi),
  +p: SF.ForcingPoset.Cond(P)) -> PolyBForcesPoset(~Sig, ~P, p, phi):
  hv(
    SF.ForcingPoset.Cond(P),
    q => r => SF.ForcingPoset.le(P, q, r),
    +x => SF.ForcingPoset.le_refl(P, x),
    +r => +q => +x => h1 => h2 => SF.ForcingPoset.le_trans(P, r, q, x, h1, h2),
    PF.poset_refl_rep(~P),
    p
  )

def poly_holds_to_bforces(
  ~Sig: HO.PolySig,
  -C: Data, -le: C -> C -> Data,
  -refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  +phi: HO.PolyForm<HO.PolySig.Rel(Sig)>,
  +env: List<&2, HO.PolySig.D(Sig)>,
  +p: C,
  cs: RB.Copies(PF.PosetRefl(C, le), poly_atom_count(HO.PolySig.Rel(Sig), phi)),
  h: HO.PolyHolds(~Sig, phi, env)
) -> PolyBForces.go(~Sig, C, le, refl0, trans0, phi, p, env):
  match phi cs h:
    case HO.PAtom{+r} cs h:
      (rf, _) = cs
      const_atom_to_bforces(C, le, refl0, trans0,
        {HO.PolySig.eval_rel(Sig, env, r) == True{} : Bool},
        rf, p, HO.PolySig.sem_complete(Sig, env, r, h))
    case HO.PNegAtom{+r} cs h:
      (rf, _) = cs
      const_atom_to_bforces(C, le, refl0, trans0,
        {HO.PolySig.eval_rel(Sig, env, r) == False{} : Bool},
        rf, p, HO.poly_neg_atom_complete(~Sig, env, r, h))
    case HO.PAnd{+a, +b} cs B.AndIntro{ha, hb}:
      PF.copies_split_cps(PF.PosetRefl(C, le), poly_atom_count(HO.PolySig.Rel(Sig), a), poly_atom_count(HO.PolySig.Rel(Sig), b),
        PolyBForces.go(~Sig, C, le, refl0, trans0, HO.PAnd{a, b}, p, env),
        cs,
        ca => cb => B.AndIntro{
          poly_holds_to_bforces(~Sig, C, le, refl0, trans0, a, env, p, ca, ha),
          poly_holds_to_bforces(~Sig, C, le, refl0, trans0, b, env, p, cb, hb)
        })
    case HO.POr{+a, +b} cs B.OrL{ha}:
      PF.copies_split_cps(PF.PosetRefl(C, le), poly_atom_count(HO.PolySig.Rel(Sig), a), poly_atom_count(HO.PolySig.Rel(Sig), b),
        PolyBForces.go(~Sig, C, le, refl0, trans0, HO.POr{a, b}, p, env),
        cs,
        ca => _ => B.OrL{poly_holds_to_bforces(~Sig, C, le, refl0, trans0, a, env, p, ca, ha)})
    case HO.POr{+a, +b} cs B.OrR{hb}:
      PF.copies_split_cps(PF.PosetRefl(C, le), poly_atom_count(HO.PolySig.Rel(Sig), a), poly_atom_count(HO.PolySig.Rel(Sig), b),
        PolyBForces.go(~Sig, C, le, refl0, trans0, HO.POr{a, b}, p, env),
        cs,
        _ => cb => B.OrR{poly_holds_to_bforces(~Sig, C, le, refl0, trans0, b, env, p, cb, hb)})
    case HO.PAll{+body} cs hall:
      +q => _ => +x => poly_holds_to_bforces(~Sig, C, le, refl0, trans0, body, Con{x, env}, q, cs, hall(x))
    case HO.PEx{+body} cs B.ExIntro{+x, hx}:
      B.ExIntro{x, poly_holds_to_bforces(~Sig, C, le, refl0, trans0, body, Con{x, env}, p, cs, hx)}

def poly_bforces_to_holds(
  ~Sig: HO.PolySig,
  -C: Data, -le: C -> C -> Data,
  -refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  +p0: C, +hp0: le(p0, p0),
  +phi: HO.PolyForm<HO.PolySig.Rel(Sig)>,
  +env: List<&2, HO.PolySig.D(Sig)>,
  hb: PolyBForces.go(~Sig, C, le, refl0, trans0, phi, p0, env)
) -> HO.PolyHolds(~Sig, phi, env):
  match phi hb:
    case HO.PAtom{+r} hb:
      HO.PolySig.sem_sound(Sig, env, r,
        const_bool_true_of_bforces.go(C, le, refl0, trans0, p0, hp0, HO.PolySig.eval_rel(Sig, env, r), hb))
    case HO.PNegAtom{+r} hb:
      HO.poly_neg_atom_sound(~Sig, env, r,
        const_bool_false_of_bforces.go(C, le, refl0, trans0, p0, hp0, HO.PolySig.eval_rel(Sig, env, r), hb))
    case HO.PAnd{+a, +b} B.AndIntro{ha, hb}:
      B.AndIntro{
        poly_bforces_to_holds(~Sig, C, le, refl0, trans0, p0, hp0, a, env, ha),
        poly_bforces_to_holds(~Sig, C, le, refl0, trans0, p0, hp0, b, env, hb)
      }
    case HO.POr{+a, +b} B.OrL{ha}:
      B.OrL{poly_bforces_to_holds(~Sig, C, le, refl0, trans0, p0, hp0, a, env, ha)}
    case HO.POr{+a, +b} B.OrR{hb}:
      B.OrR{poly_bforces_to_holds(~Sig, C, le, refl0, trans0, p0, hp0, b, env, hb)}
    case HO.PAll{+body} hall:
      +x => poly_bforces_to_holds(~Sig, C, le, refl0, trans0, p0, hp0, body, Con{x, env}, hall(p0, hp0, x))
    case HO.PEx{+body} B.ExIntro{+x, hx}:
      B.ExIntro{x, poly_bforces_to_holds(~Sig, C, le, refl0, trans0, p0, hp0, body, Con{x, env}, hx)}

# UNIVERSAL POLYMORPHIC SHOENFIELD ABSOLUTENESS (FOR EVERY `~Sig : HO.PolySig`!)
def shoenfield_poly_to_omega(~Sig: HO.PolySig, +f: HO.PolyForm<HO.PolySig.Rel(Sig)>,
  d: HO.PolySentenceProof(Sig, f)) -> PolyOmegaValid(~Sig, f):
  C => le => refl0 => trans0 => refl_rep => +p =>
    poly_holds_to_bforces(~Sig, C, le, refl0, trans0, f, Nil{}, p,
      refl_rep(poly_atom_count(HO.PolySig.Rel(Sig), f)),
      HO.poly_sentence_sound(~Sig, f, d))

def shoenfield_poly_from_inhabited_poset(~Sig: HO.PolySig,
  -C: Data, -le: C -> C -> Data,
  refl0: PF.PosetRefl(C, le), -trans0: PF.PosetTrans(C, le),
  +p0: C,
  +f: HO.PolyForm<HO.PolySig.Rel(Sig)>,
  hb: PolyBForces.go(~Sig, C, le, refl0, trans0, f, p0, Nil{})
) -> HO.PolySentenceProof(Sig, f):
  HO.poly_sentence_complete(~Sig, f,
    poly_bforces_to_holds(~Sig, C, le, refl0, trans0, p0, refl0(p0), f, Nil{}, hb))

def shoenfield_poly_from_poset(~Sig: HO.PolySig, ~P: SF.ForcingPoset, +p0: SF.ForcingPoset.Cond(P),
  +f: HO.PolyForm<HO.PolySig.Rel(Sig)>, hb: PolyBForcesPoset(~Sig, ~P, p0, f)) ->
  HO.PolySentenceProof(Sig, f):
  shoenfield_poly_from_inhabited_poset(~Sig,
    SF.ForcingPoset.Cond(P),
    q => r => SF.ForcingPoset.le(P, q, r),
    +x => SF.ForcingPoset.le_refl(P, x),
    +r => +q => +x => h1 => h2 => SF.ForcingPoset.le_trans(P, r, q, x, h1, h2),
    p0, f, hb)

def shoenfield_poly_absoluteness(~Sig: HO.PolySig, +f: HO.PolyForm<HO.PolySig.Rel(Sig)>) ->
  FT.Iff<HO.PolySentenceProof(Sig, f), PolyOmegaValid(~Sig, f)>:
  FT.Iff{
    d => shoenfield_poly_to_omega(~Sig, f, d),
    hv => shoenfield_poly_from_poset(~Sig, ~PF.TrivialPoset(), Unit{}, f,
            poly_omega_valid_at(~Sig, ~PF.TrivialPoset(), f, hv, Unit{}))
  }

# THEOREM 3B (SHOENFIELD 4D HURWITZ QUATERNION ABSOLUTENESS):
# Forcing NEVER alters 4D Hurwitz quaternion theorems!
def HurwitzBForcesPoset(~P: SF.ForcingPoset, p: SF.ForcingPoset.Cond(P),
  phi: HO.PolyForm<HO.HurwRel>) -> Type:
  PolyBForcesPoset(~HO.HurwitzSig(), ~P, p, phi)

def HurwitzOmegaValid(phi: HO.PolyForm<HO.HurwRel>) -> Type:
  PolyOmegaValid(~HO.HurwitzSig(), phi)

def shoenfield_hurwitz_to_omega(+f: HO.PolyForm<HO.HurwRel>, d: HO.HurwitzSentenceProof(f)) ->
  HurwitzOmegaValid(f):
  shoenfield_poly_to_omega(~HO.HurwitzSig(), f, d)

def shoenfield_hurwitz_from_poset(~P: SF.ForcingPoset, +p0: SF.ForcingPoset.Cond(P),
  +f: HO.PolyForm<HO.HurwRel>, hb: HurwitzBForcesPoset(~P, p0, f)) ->
  HO.HurwitzSentenceProof(f):
  shoenfield_poly_from_poset(~HO.HurwitzSig(), ~P, p0, f, hb)

def shoenfield_hurwitz_absoluteness(+f: HO.PolyForm<HO.HurwRel>) ->
  FT.Iff<HO.HurwitzSentenceProof(f), HurwitzOmegaValid(f)>:
  shoenfield_poly_absoluteness(~HO.HurwitzSig(), f)

def shoenfield_hurwitz_absoluteness_poset(~P: SF.ForcingPoset, +p0: SF.ForcingPoset.Cond(P),
  +f: HO.PolyForm<HO.HurwRel>) ->
  FT.Iff<HO.HurwitzSentenceProof(f), @+p: SF.ForcingPoset.Cond(P) -> HurwitzBForcesPoset(~P, p, f)>:
  FT.Iff{
    d => +p => poly_omega_valid_at(~HO.HurwitzSig(), ~P, f, shoenfield_hurwitz_to_omega(f, d), p),
    hall => shoenfield_hurwitz_from_poset(~P, p0, f, hall(p0))
  }

# Concrete 4D Hurwitz Quaternion Forcing-Absoluteness Witnesses across EVERY forcing poset!
# 1. Non-commutativity `i * j != j * i`
def hurwitz_non_comm_omega_absolute() -> HurwitzOmegaValid(HO.FormHurwNonComm()):
  shoenfield_hurwitz_to_omega(HO.FormHurwNonComm(), HO.hurwitz_omega_thm_non_comm())

# 2. Half-integer Hurwitz unit `(1 + i + j + k) / 2`
def hurwitz_half_unit_omega_absolute() -> HurwitzOmegaValid(HO.FormHurwHalfUnit()):
  shoenfield_hurwitz_to_omega(HO.FormHurwHalfUnit(), HO.hurwitz_omega_thm_half_unit())

# 3. Euler 4-square norm multiplicativity `N(p * q) = N(p) * N(q)`
def hurwitz_norm_mul_omega_absolute() -> HurwitzOmegaValid(HO.FormHurwNormMul()):
  shoenfield_hurwitz_to_omega(HO.FormHurwNormMul(), HO.hurwitz_omega_thm_norm_mul())

# 4. Right & Left 24-cell Euclidean division
def hurwitz_right_div_omega_absolute() -> HurwitzOmegaValid(HO.FormHurwRightDiv()):
  shoenfield_hurwitz_to_omega(HO.FormHurwRightDiv(), HO.hurwitz_omega_thm_right_div())

def hurwitz_left_div_omega_absolute() -> HurwitzOmegaValid(HO.FormHurwLeftDiv()):
  shoenfield_hurwitz_to_omega(HO.FormHurwLeftDiv(), HO.hurwitz_omega_thm_left_div())

# 5. Every Hurwitz quaternion of norm >= 2 has an irreducible Hurwitz prime factor
def hurwitz_every_ge2_irred_omega_absolute() -> HurwitzOmegaValid(HO.FormHurwEveryGe2HasIrredFactor()):
  shoenfield_hurwitz_to_omega(HO.FormHurwEveryGe2HasIrredFactor(), HO.hurwitz_omega_thm_every_ge2_has_irred_factor())

# 6. Full explicit Hurwitz prime factorization `a = p_1 * ... * p_k` is Ω-valid across ALL forcing posets!
type HurwitzOmegaAbsoluteFactorization<-a: HO.Hurw> is Type:
  MkHurwitzOmegaAbsoluteFactorization{
    fs: List<&2, HO.Hurw>,
    hne: HO.HurwListNonEmpty(fs),
    hirred: HO.AllHurwitzOmegaIrred(fs),
    hvalid: HurwitzOmegaValid(HO.PAtom{HO.HREq{HO.HTConst{a}, HO.hurw_term_prod(fs)}})
  }

def hurwitz_factorization_omega_absolute.go(+a: HO.Hurw,
  hf: HO.HurwitzOmegaFactorization<a>) -> HurwitzOmegaAbsoluteFactorization<a>:
  match hf:
    case HO.MkHurwitzOmegaFactorization{+fs, hne, hirred, hproof}:
      MkHurwitzOmegaAbsoluteFactorization{
        fs, hne, hirred,
        shoenfield_hurwitz_to_omega(HO.PAtom{HO.HREq{HO.HTConst{a}, HO.hurw_term_prod(fs)}}, hproof)
      }

def hurwitz_factorization_omega_absolute(+a: HO.Hurw, hge2: N.NatLe(2n, HO.hurw_norm(a))) ->
  HurwitzOmegaAbsoluteFactorization<a>:
  hurwitz_factorization_omega_absolute.go(a, HO.hurwitz_omega_thm_factorization(a, hge2))

# Concrete ConstantFrame witness on `SplitPoset()`: `is_zero(i)` is rigid across `Root`/`Left`/`Right`
def is_zero_dec(i: Nat) -> Bool:
  N.nat_eq_bool(i, 0n)

def constant_split_zero_omega_valid_iff(+i: Nat) ->
  FT.Iff<WO.OmegaValidOver(~ConstantFrame(~SF.SplitPoset(), ~BoolTruth(is_zero_dec)), SF.FAtom{i}),
         {is_zero_dec(i) == True{} : Bool}>:
  constant_frame_omega_valid_iff(~SF.SplitPoset(), ~is_zero_dec, SF.Root{}, i)


# ============================================================================
# Part 5 — Master Zero-Axiom Certificate (`WoodinOmegaLogicCert` &
#          `ton_woodin_omega_logic`)
# ============================================================================

type WoodinOmegaLogicCert is Type:
  MkWoodinOmegaLogicCert{
    # Part 1 — Product Forcing Posets, Forcing Projections & Extension Preservation
    prod_split_poset: SF.ForcingPoset,
    split_prod_proj1: PF.ForcingProjection<PF.ProdPoset(~SF.SplitPoset(), ~SF.SplitPoset()), SF.SplitPoset()>,
    split_prod_proj2: PF.ForcingProjection<PF.ProdPoset(~SF.SplitPoset(), ~SF.SplitPoset()), SF.SplitPoset()>,
    split_forces_lift_prod_iff:
      @+p1: SF.SplitCond -> @+p2: SF.SplitCond -> @+phi: SF.FProp ->
      FT.Iff<SF.Forces(SF.SplitFrame(), p1, phi),
             SF.Forces(PF.lift_frame_prod(~SF.SplitFrame(), ~SF.SplitPoset()), PF.MkProdCond{p1, p2}, phi)>,
    split_bforces_lift_prod_iff:
      @+p1: SF.SplitCond -> @+p2: SF.SplitCond -> @+phi: SF.FProp ->
      FT.Iff<SF.BForces(SF.SplitFrame(), p1, phi),
             SF.BForces(PF.lift_frame_prod(~SF.SplitFrame(), ~SF.SplitPoset()), PF.MkProdCond{p1, p2}, phi)>,

    # Part 2 — Constructive Categorical Woodin Ω-Logic Metatheorems
    split_omega_sound_and_complete:
      @+phi: SF.FProp -> FT.Iff<WO.OmegaProofOver(~SF.SplitFrame(), phi), WO.OmegaValidOver(~SF.SplitFrame(), phi)>,
    universal_omega_sound_and_complete:
      @+phi: SF.FProp -> FT.Iff<WO.UniversalOmegaProof(phi), WO.UniversalOmegaValid(phi)>,
    split_omega_consistent: B.Not(WO.OmegaProofOver(~SF.SplitFrame(), SF.FBot{})),
    universal_omega_consistent: B.Not(WO.UniversalOmegaProof(SF.FBot{})),
    split_generic_absoluteness:
      @+phi: SF.FProp ->
      FT.Iff<WO.OmegaValidOver(~SF.SplitFrame(), phi),
             WO.OmegaValidOver(~PF.lift_frame_prod(~SF.SplitFrame(), ~SF.SplitPoset()), phi)>,
    split_proof_generic_absoluteness:
      @+phi: SF.FProp ->
      FT.Iff<WO.OmegaProofOver(~SF.SplitFrame(), phi),
             WO.OmegaProofOver(~PF.lift_frame_prod(~SF.SplitFrame(), ~SF.SplitPoset()), phi)>,
    split_omega_maximality_unique:
      @-T1: (SF.FProp -> Type) -> @-T2: (SF.FProp -> Type) ->
      (@+phi: SF.FProp -> T1(phi) -> WO.OmegaValidOver(~SF.SplitFrame(), phi)) ->
      (@+phi: SF.FProp -> WO.OmegaValidOver(~SF.SplitFrame(), phi) -> T1(phi)) ->
      (@+phi: SF.FProp -> T2(phi) -> WO.OmegaValidOver(~SF.SplitFrame(), phi)) ->
      (@+phi: SF.FProp -> WO.OmegaValidOver(~SF.SplitFrame(), phi) -> T2(phi)) ->
      @+phi: SF.FProp -> FT.Iff<T1(phi), T2(phi)>,
    universal_omega_maximality_unique:
      @-T1: (SF.FProp -> Type) -> @-T2: (SF.FProp -> Type) ->
      (@+phi: SF.FProp -> T1(phi) -> WO.UniversalOmegaValid(phi)) ->
      (@+phi: SF.FProp -> WO.UniversalOmegaValid(phi) -> T1(phi)) ->
      (@+phi: SF.FProp -> T2(phi) -> WO.UniversalOmegaValid(phi)) ->
      (@+phi: SF.FProp -> WO.UniversalOmegaValid(phi) -> T2(phi)) ->
      @+phi: SF.FProp -> FT.Iff<T1(phi), T2(phi)>,

    # Part 3 — Shoenfield-Style Absoluteness Bridge (Peano & 4D Hurwitz Rigid Core)
    shoenfield_peano_abs:
      @+f: OC.NNFForm -> FT.Iff<OC.SentenceProof(f), ArithOmegaValid(f)>,
    shoenfield_peano_split_abs:
      @+f: OC.NNFForm ->
      FT.Iff<OC.SentenceProof(f), @+p: SF.SplitCond -> ArithBForcesPoset(~SF.SplitPoset(), p, f)>,
    peano_add_comm_abs: ArithOmegaValid(OC.FormAddComm()),
    peano_mul_comm_abs: ArithOmegaValid(OC.FormMulComm()),
    peano_prime_divisor_abs: ArithOmegaValid(OC.FormEveryGe2HasPrimeDivisor()),
    shoenfield_hurwitz_abs:
      @+f: HO.PolyForm<HO.HurwRel> -> FT.Iff<HO.HurwitzSentenceProof(f), HurwitzOmegaValid(f)>,
    shoenfield_hurwitz_split_abs:
      @+f: HO.PolyForm<HO.HurwRel> ->
      FT.Iff<HO.HurwitzSentenceProof(f), @+p: SF.SplitCond -> HurwitzBForcesPoset(~SF.SplitPoset(), p, f)>,
    hurwitz_non_comm_abs: HurwitzOmegaValid(HO.FormHurwNonComm()),
    hurwitz_half_unit_abs: HurwitzOmegaValid(HO.FormHurwHalfUnit()),
    hurwitz_norm_mul_abs: HurwitzOmegaValid(HO.FormHurwNormMul()),
    hurwitz_right_div_abs: HurwitzOmegaValid(HO.FormHurwRightDiv()),
    hurwitz_left_div_abs: HurwitzOmegaValid(HO.FormHurwLeftDiv()),
    hurwitz_every_ge2_irred_abs: HurwitzOmegaValid(HO.FormHurwEveryGe2HasIrredFactor()),
    hurwitz_factorization_abs:
      @+a: HO.Hurw -> N.NatLe(2n, HO.hurw_norm(a)) -> HurwitzOmegaAbsoluteFactorization<a>,
    constant_split_zero_abs:
      @+i: Nat ->
      FT.Iff<WO.OmegaValidOver(~ConstantFrame(~SF.SplitPoset(), ~BoolTruth(is_zero_dec)), SF.FAtom{i}),
             {is_zero_dec(i) == True{} : Bool}>,

    # Part 4 — Sharp Separation on `SF.SplitFrame()` (Ω-Invariant vs. Contingent)
    split_G_not_valid: B.Not(WO.OmegaValidOver(~SF.SplitFrame(), SF.G_prop())),
    split_notG_not_valid: B.Not(WO.OmegaValidOver(~SF.SplitFrame(), SF.FNeg(SF.G_prop()))),
    split_G_not_provable: B.Not(WO.OmegaProofOver(~SF.SplitFrame(), SF.G_prop())),
    split_notG_not_provable: B.Not(WO.OmegaProofOver(~SF.SplitFrame(), SF.FNeg(SF.G_prop()))),
    split_lem_G_valid: WO.OmegaValidOver(~SF.SplitFrame(), SF.FOr{SF.G_prop(), SF.FNeg(SF.G_prop())}),
    split_lem_G_provable: WO.OmegaProofOver(~SF.SplitFrame(), SF.FOr{SF.G_prop(), SF.FNeg(SF.G_prop())}),
    split_tautologies_universal:
      B.PAnd<&0, &0,
        WO.UniversalOmegaValid(SF.FImp{SF.G_prop(), SF.G_prop()}),
        WO.UniversalOmegaValid(SF.FOr{SF.G_prop(), SF.FNeg(SF.G_prop())})>,
    universal_imp_refl: @+phi: SF.FProp -> WO.UniversalOmegaValid(SF.FImp{phi, phi}),
    universal_lem: @+phi: SF.FProp -> WO.UniversalOmegaValid(SF.FOr{phi, SF.FNeg(phi)})
  }

# MASTER ZERO-AXIOM WITNESS
def ton_woodin_omega_logic() -> WoodinOmegaLogicCert:
  MkWoodinOmegaLogicCert{
    PF.ProdPoset(~SF.SplitPoset(), ~SF.SplitPoset()),
    PF.proj1_forcing_projection(~SF.SplitPoset(), ~SF.SplitPoset()),
    PF.proj2_forcing_projection(~SF.SplitPoset(), ~SF.SplitPoset()),
    +p1 => +p2 => +phi => PF.forces_lift_prod_iff(~SF.SplitFrame(), ~SF.SplitPoset(), p1, p2, phi),
    +p1 => +p2 => +phi => PF.bforces_lift_prod_iff(~SF.SplitFrame(), ~SF.SplitPoset(), p1, p2, phi),
    +phi => WO.woodin_omega_sound_and_complete(~SF.SplitFrame(), phi),
    +phi => WO.universal_woodin_omega_sound_and_complete(phi),
    d => WO.split_woodin_omega_consistent(d),
    d => WO.universal_woodin_omega_consistent(d),
    +phi => WO.woodin_omega_generic_absoluteness(~SF.SplitFrame(), ~SF.SplitPoset(), SF.Root{}, phi),
    +phi => WO.woodin_omega_proof_generic_absoluteness(~SF.SplitFrame(), ~SF.SplitPoset(), SF.Root{}, phi),
    T1 => T2 => hs1 => hc1 => hs2 => hc2 => +phi =>
      WO.woodin_omega_maximality_unique(~SF.SplitFrame(), T1, T2, hs1, hc1, hs2, hc2, phi),
    T1 => T2 => hs1 => hc1 => hs2 => hc2 => +phi =>
      WO.universal_omega_maximality_unique(T1, T2, hs1, hc1, hs2, hc2, phi),
    +f => shoenfield_peano_absoluteness(f),
    +f => shoenfield_peano_absoluteness_poset(~SF.SplitPoset(), SF.Root{}, f),
    peano_add_comm_omega_absolute(),
    peano_mul_comm_omega_absolute(),
    peano_prime_divisor_omega_absolute(),
    +f => shoenfield_hurwitz_absoluteness(f),
    +f => shoenfield_hurwitz_absoluteness_poset(~SF.SplitPoset(), SF.Root{}, f),
    hurwitz_non_comm_omega_absolute(),
    hurwitz_half_unit_omega_absolute(),
    hurwitz_norm_mul_omega_absolute(),
    hurwitz_right_div_omega_absolute(),
    hurwitz_left_div_omega_absolute(),
    hurwitz_every_ge2_irred_omega_absolute(),
    +a => hge2 => hurwitz_factorization_omega_absolute(a, hge2),
    +i => constant_split_zero_omega_valid_iff(i),
    hv => WO.split_G_not_omega_valid(hv),
    hv => WO.split_notG_not_omega_valid(hv),
    d => WO.split_G_not_omega_provable(d),
    d => WO.split_notG_not_omega_provable(d),
    WO.split_lem_G_is_omega_valid(),
    WO.split_lem_G_omega_proof(),
    WO.split_tautology_universal_omega_valid(),
    +phi => WO.universal_imp_refl_omega_valid(phi),
    +phi => WO.universal_lem_omega_valid(phi)
  }
