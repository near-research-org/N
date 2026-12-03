import Base

# ============================================================================
# Why HVM Superposition != Quantum Superposition (Standalone Bend 2 Proof)
#
# ZERO external imports (only `Base`). ZERO axioms. Verify with:
#   bend HvmVsQuantum.bend --check-only
#
# Repo: https://github.com/near-research-org/N
#
# Deutsch's exact 1-query vs 2-query separation:
#   1. `quantum_deutsch_one_query`: ONE call to U_f inside H(U_f(H(|0>)))
#      cancels the wrong basis state via signed interference (+1) + (-1) = 0.
#   2. `branch_local_one_query_impossible`: EVERY 1-query algorithm (q, dec)
#      constructively fails on an explicit witness f : Bool -> Bool.
#   3. `hvm_superposition_branch_homomorphism` & `hvm_combiner_requires_two_queries`:
#      HVM &L{a, b} distributes f branch-by-branch with zero cross-branch
#      cancellation; any combiner solving Deutsch must query a != b (2 calls).
# ============================================================================

# === 1. Exact Integers Z (Pos{n} = +n, Neg{n} = -(n+1)) ===

type Z is Data:
  Pos{n: Nat}
  Neg{n: Nat}

def Z.neg(x: Z) -> Z:
  match x:
    case Pos{0n}:   Pos{0n}
    case Pos{1n+p}: Neg{p}
    case Neg{p}:    Pos{1n+p}

def nat_sub_z(a: Nat, b: Nat) -> Z:
  match a b:
    case 0n   0n:   Pos{0n}
    case 1n+p 0n:   Pos{1n+p}
    case 0n   1n+q: Neg{q}
    case 1n+p 1n+q: nat_sub_z(p, q)

def Z.add(x: Z, y: Z) -> Z:
  match x y:
    case Pos{a} Pos{b}: Pos{Nat.add(a, b)}
    case Neg{a} Neg{b}: Neg{1n+Nat.add(a, b)}
    case Pos{a} Neg{b}: nat_sub_z(a, 1n+b)
    case Neg{a} Pos{b}: nat_sub_z(b, 1n+a)

def Z.sub(x: Z, y: Z) -> Z:
  Z.add(x, Z.neg(y))

def Z.mul(x: Z, y: Z) -> Z:
  match x y:
    case Pos{a} Pos{b}: Pos{Nat.mul(a, b)}
    case Neg{a} Neg{b}: Pos{Nat.mul(1n+a, 1n+b)}
    case Pos{a} Neg{b}: Z.neg(Pos{Nat.mul(a, 1n+b)})
    case Neg{a} Pos{b}: Z.neg(Pos{Nat.mul(1n+a, b)})

def sign(b: Bool) -> Z:
  match b:
    case False{}: Pos{1n}
    case True{}:  Neg{0n}

def z_nz(x: Z) -> Type:
  match x:
    case Pos{0n}:   Empty
    case Pos{1n+_}: Unit
    case Neg{_}:    Unit

def z_ne_zero(x: Z, w: z_nz(x), e: {x == Pos{0n} : Z}) -> Empty:
  %e : z_nz(_)
  w

def bool_ne_not(b: Bool, e: {b == Bool.not(b) : Bool}) -> Empty:
  match b:
    case False{}:
      %e : Bool.pick(Type, _, Empty, Unit)
      Unit{}
    case True{}:
      %e : Bool.pick(Type, _, Unit, Empty)
      Unit{}

def bool_ne_not_xor_r(b: Bool, e: {b == Bool.not(Bool.xor(b, False{})) : Bool}) -> Empty:
  match b:
    case False{}: bool_ne_not(False{}, e)
    case True{}:  bool_ne_not(True{}, e)

# === 2. Oracles, Hadamard H, and Phase Oracle U_f ===

type BoolFn is Data:
  Fn{at0: Bool, at1: Bool}

def eval_fn(f: BoolFn, x: Bool) -> Bool:
  match f:
    case Fn{at0, at1}: Bool.pick(Bool, x, at1, at0)

def is_constant(f: BoolFn) -> Bool:
  match f:
    case Fn{at0, at1}: Bool.not(Bool.xor(at0, at1))

# 2-state quantum amplitudes (a0, a1) scaled by sqrt(2)
type Qubit is Data:
  Ket{a0: Z, a1: Z}

def amp0(q: Qubit) -> Z:
  match q:
    case Ket{a0, _}: a0

def amp1(q: Qubit) -> Z:
  match q:
    case Ket{_, a1}: a1

def hadamard(q: Qubit) -> Qubit:
  match q:
    case Ket{+a0, +a1}: Ket{Z.add(a0, a1), Z.sub(a0, a1)}

def phase_oracle(+f: BoolFn, q: Qubit) -> Qubit:
  match q:
    case Ket{a0, a1}:
      Ket{Z.mul(sign(eval_fn(f, False{})), a0),
          Z.mul(sign(eval_fn(f, True{})),  a1)}

# Deutsch circuit: H -> U_f (ONE oracle call) -> H on |0> = (1, 0)
def deutsch_state(+f: BoolFn) -> Qubit:
  hadamard(phase_oracle(f, hadamard(Ket{Pos{1n}, Pos{0n}})))

def DeutschSpec(+f: BoolFn) -> Type:
  Bool.pick(Type, is_constant(f),
    {amp1(deutsch_state(f)) == Pos{0n} : Z} & {amp0(deutsch_state(f)) != Pos{0n} : Z},
    {amp0(deutsch_state(f)) == Pos{0n} : Z} & {amp1(deutsch_state(f)) != Pos{0n} : Z})

# === Theorem 1: Quantum Deutsch decides constant vs balanced in 1 query ===

law quantum_deutsch_one_query:
  for +f: BoolFn
  DeutschSpec(f)

def quantum_deutsch_one_query(f):
  match f:
    case Fn{False{}, False{}}: ({==}, e => z_ne_zero(Pos{2n}, Unit{}, e))
    case Fn{True{},  True{}}:  ({==}, e => z_ne_zero(Neg{1n}, Unit{}, e))
    case Fn{False{}, True{}}:  ({==}, e => z_ne_zero(Pos{2n}, Unit{}, e))
    case Fn{True{},  False{}}: ({==}, e => z_ne_zero(Neg{1n}, Unit{}, e))

# === Theorem 2: Every 1-query classical / branch-local algorithm fails ===

law branch_local_one_query_impossible:
  for +q: Bool
  for dec: Bool -> Bool
  exs f: BoolFn
  {dec(eval_fn(f, q)) != is_constant(f) : Bool}

def branch_local_one_query_impossible(q, dec):
  match q:
    case False{}:
      +d = dec(False{})
      (Fn{False{}, d}, e => bool_ne_not(d, e))
    case True{}:
      +d = dec(False{})
      (Fn{d, False{}}, e => bool_ne_not_xor_r(d, e))

# === Theorem 3: HVM Superposition &L{a, b} is Branch-Local (No Interference) ===

type Sup<-A: Data> is Data:
  Sup2{lo: A, hi: A}

def sup_lo(-A: Data, s: Sup<A>) -> A:
  match s:
    case Sup2{lo, _}: lo

def sup_hi(-A: Data, s: Sup<A>) -> A:
  match s:
    case Sup2{_, hi}: hi

# HVM COMM rule: f(&L{a, b}) -> &L{f(a), f(b)} (independent branches, no cancellation)
def eval_sup(+f: BoolFn, s: Sup<Bool>) -> Sup<Bool>:
  match s:
    case Sup2{a, b}: Sup2{eval_fn(f, a), eval_fn(f, b)}

# Oracle calls paid by HVM on &L{a, b}: 1 if shared (a == b), 2 if distinct (a != b)
def sup_query_cost(s: Sup<Bool>) -> Nat:
  match s:
    case Sup2{False{}, False{}}: 1n
    case Sup2{True{},  True{}}:  1n
    case Sup2{False{}, True{}}:  2n
    case Sup2{True{},  False{}}: 2n

# Branch homomorphism + zero cross-branch interference:
# For ANY output type A and ANY post-map post : Bool -> A, each branch of
# eval_sup(f, &L{False, True}) depends ONLY on its own input, so constant and
# balanced oracles produce identical values on branch lo and on branch hi.
law hvm_superposition_branch_homomorphism:
  for -A: Type
  for -post: Bool -> A
  for +f: BoolFn
  for +a: Bool
  for +b: Bool
  for +y: Bool
  ({eval_sup(f, Sup2{a, b}) == Sup2{eval_fn(f, a), eval_fn(f, b)} : Sup<Bool>} &
   {post(sup_lo(Bool, eval_sup(Fn{y, False{}}, Sup2{False{}, True{}}))) ==
    post(sup_lo(Bool, eval_sup(Fn{y, True{}},  Sup2{False{}, True{}}))) : A} &
   {post(sup_hi(Bool, eval_sup(Fn{False{}, y}, Sup2{False{}, True{}}))) ==
    post(sup_hi(Bool, eval_sup(Fn{True{},  y}, Sup2{False{}, True{}}))) : A})

def hvm_superposition_branch_homomorphism(A, post, f, a, b, y):
  ({==}, ({==}, {==}))

# Any combiner reading &L{f(a), f(b)} that solves Deutsch for all 4 Boolean
# functions MUST query distinct inputs (a != b), paying 2 distinct oracle calls.
def run_comb(comb: Bool -> Bool -> Bool, +f: BoolFn, +s: Sup<Bool>) -> Bool:
  comb(sup_lo(Bool, eval_sup(f, s)), sup_hi(Bool, eval_sup(f, s)))

type SolvesDeutsch<-s: Sup<Bool>, -comb: Bool -> Bool -> Bool> is Type:
  Solves{
    ok00: {run_comb(comb, Fn{False{}, False{}}, s) == is_constant(Fn{False{}, False{}}) : Bool},
    ok01: {run_comb(comb, Fn{False{}, True{}},  s) == is_constant(Fn{False{}, True{}})  : Bool},
    ok10: {run_comb(comb, Fn{True{},  False{}}, s) == is_constant(Fn{True{},  False{}}) : Bool},
    ok11: {run_comb(comb, Fn{True{},  True{}},  s) == is_constant(Fn{True{},  True{}})  : Bool}
  }

law hvm_combiner_requires_two_queries:
  for +a: Bool
  for +b: Bool
  for -comb: Bool -> Bool -> Bool
  for ok: SolvesDeutsch<Sup2{a, b}, comb>
  {a != b : Bool} & {sup_query_cost(Sup2{a, b}) == 2n : Nat}

def hvm_combiner_requires_two_queries(a, b, comb, ok):
  match a b ok:
    case False{} False{} Solves{ok00, ok01, _, _}:
      Empty.absurd({False{} != False{} : Bool} & {1n == 2n : Nat},
        bool_ne_not(True{}, Equal.trans(Bool, True{}, comb(False{}, False{}), False{},
          Equal.sym(Bool, comb(False{}, False{}), True{}, ok00), ok01)))
    case True{} True{} Solves{_, ok01, _, ok11}:
      Empty.absurd({True{} != True{} : Bool} & {1n == 2n : Nat},
        bool_ne_not(True{}, Equal.trans(Bool, True{}, comb(True{}, True{}), False{},
          Equal.sym(Bool, comb(True{}, True{}), True{}, ok11), ok01)))
    case False{} True{} Solves{_, _, _, _}:
      (e => bool_ne_not(False{}, e), {==})
    case True{} False{} Solves{_, _, _, _}:
      (e => bool_ne_not(True{}, e), {==})
