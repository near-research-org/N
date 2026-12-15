import Base
import ./chain_sample.bend as ChainSample
import ./datum_sample.bend as Datum
import ./unfold_sample.bend as Unfold
import ./stage_sample.bend as Stage
import ./multi_sample.bend as Multi
import ./action_sample.bend as Action
import ./vacuum_sample.bend as Vacuum
import ./weyl_sample.bend as Weyl
import ./fourier_sample.bend as Fourier
import ./ramified_sample.bend as Ramified
import ./energy_sample.bend as Energy
import ./inner_sample.bend as Inner
import ./budget_sample.bend as PhaseBudget
import ./phase_orbit.bend as PhaseOrbit
import ./weyl_block.bend as WeylBlock
import ./level_sample.bend as Level
import ./coset_sample.bend as Coset
import ./place_sample.bend as Places
import ./class_sample.bend as ClassSample
import ./orbit_norm.bend as OrbitNorm
import ./power_basis.bend as PowerBasis
import ./index_sum.bend as IndexSum
import ./elimination_check.bend as Elimination
import ./field_gram.bend as FieldGram
import ./power_lattice.bend as PowerLattice
import ../math/complex.bend as C
import ../math/rational.bend as Q
import ./exterior.bend as X
import ./basis.bend as B
import ./paths.bend as T
import ./fill.bend as F
import ./frame.bend as M
import ./average.bend as A
import ./axes.bend as Axes
import ./determinant.bend as Det
import ./integral.bend as Integral
import ./mixed.bend as Mixed
import ./rejection.bend as Rejection
import ./cost.bend as K
import ./cost_proof.bend as CostProof
import ../adder/binary.bend as Bits
import ../adder/order.bend as O
import ../adder/monotone.bend as N
import ./selection.bend as S
import ./decay.bend as Decay
import ./slots.bend as Slots
import ../math/log.bend as Log
import ../math/dyadic.bend as Y

def v() -> List<&2,C.C>: [C.one(),C.i()]
def w() -> List<&2,C.C>: [C.one(),C.one()]
def seed() -> X.Form: X.Scalar{C.one()}

# Test the full components of a return. A norm alone would miss a phase error.
def repeated() -> X.Form: X.act(v(),X.act(v(),X.act(w(),seed())))
def returns() -> Q.balanced(X.total(X.add(repeated(),
    X.scale(X.act(w(),seed()),C.real(Q.neg(Q.natural(2n))))))): {==}

def empty() -> Q.same(X.gram([]),Q.natural(1n)): {==}
def dependent() -> Q.balanced(X.gram([v(),v()])): {==}
def area() -> Q.same(X.gram([v(),w()]),Q.natural(2n)): {==}
def budget() -> Q.same(X.total(X.evolve([v(),w()],seed())),Q.natural(4n)): {==}
def too_many() -> Q.balanced(X.gram([v(),w(),v()])): {==}
def third_axis() -> List<&2,C.C>: [C.zero(),C.zero(),C.i()]
def volume() -> Q.same(X.gram([v(),w(),third_axis()]),Q.natural(2n)): {==}

def selected() -> B.Basis:
  B.scan([v(),v(),[],w(),third_axis()],0n,B.empty())

def chosen() -> {B.chosen(selected()) == [4n,3n,0n] : List<&2,Nat>}: {==}
def rank() -> {B.rank(selected()) == 3n : Nat}: {==}
def reject_returns() ->
  Q.balanced(X.total(X.add(B.form(B.scan([v(),v()],0n,B.empty())),
    X.scale(X.act(v(),seed()),C.neg(C.one()))))): {==}

# Exercise the sign, conjugation and endpoint on act itself. Axis 0
# is already occupied, axis 1 is not. The two orders must disagree in sign.
def a() -> List<&2,C.C>: [C.i()]
def b() -> List<&2,C.C>: [C.zero(),C.one()]
def unit0() -> X.Form: X.act([C.one()],seed())
def unit1() -> X.Form: X.act([C.zero(),C.one()],seed())
def path01() -> X.Form: X.act(b(),X.act(a(),unit0()))
def path10() -> X.Form: X.act(a(),X.act(b(),unit0()))
def negative_i() -> Q.balanced(X.total(X.add(path01(),X.scale(unit1(),C.i())))): {==}
def cancel() -> Q.balanced(X.total(X.add(path01(),path10()))): {==}

def translates(result: F.Selection) -> List<&2,Nat>:
  match result:
    case F.Filled{indices,_}: indices
    case _: []

def pivots(result: F.Selection) -> List<&2,Nat>:
  match result:
    case F.Filled{_,s}: B.chosen(s)
    case _: []

def stuck(result: F.Selection) -> Bool:
  match result:
    case F.Stalled{_,_}: True{}
    case _: False{}

# At x = 8 one dimension suffices. Just above 8 a second is required.
def pick(x: Q.Q) -> F.Selection: F.select(2n,1n,x,[[v()],[v()],[w()]])
def boundary() -> {translates(pick(Q.natural(8n))) == [0n] : List<&2,Nat>}: {==}
def beyond() -> {translates(pick(Q.frac(17n,0n,1n))) == [2n,0n] : List<&2,Nat>}: {==}
def no_gain() -> {stuck(F.select(2n,1n,Q.natural(9n),[[v()],[v()]])) == True{} : Bool}: {==}
def bad_dimension() -> {F.select(2n,1n,Q.natural(9n),[[third_axis()]]) == F.Invalid{} : F.Selection}: {==}
def bad_width() -> {F.select(2n,2n,Q.natural(9n),[[w()]]) == F.Invalid{} : F.Selection}: {==}
def bad_tolerance() -> {F.select(2n,1n,Q.natural(0n),[]) == F.Invalid{} : F.Selection}: {==}
def two_columns() -> F.Selection:
  F.select(3n,2n,Q.natural(13n),[[v(),v()],[v(),w()],[w(),third_axis()]])
def translate_list() -> {translates(two_columns()) == [2n,1n,0n] : List<&2,Nat>}: {==}
def original_indices() -> {pivots(two_columns()) == [5n,3n,0n] : List<&2,Nat>}: {==}
def cheap() -> {F.passes(two_columns(),3n,2n,Q.natural(13n)) == True{} : Bool}: {==}

# Seven columns at dimension one need three batches. Exact threshold x=7.
def exact_cost() -> {K.check(1n,7n,1n,Q.natural(7n)) == True{} : Bool}: {==}
def overspend() -> {K.check(1n,7n,1n,Q.frac(13n,0n,1n)) == False{} : Bool}: {==}
def empty_cost() -> {K.check(1n,1n,0n,Q.unit(5n)) == True{} : Bool}: {==}

# The two reads play different roles. A repeated direction hurts global
# coverage. Repeating each direction inside its own block hides in the energy.
def unit_frame() -> {M.check(2n,1n,Q.natural(100n),[[a()],[b()]]) == True{} : Bool}: {==}
def concentrated() -> {M.check(2n,1n,Q.natural(9n),[[a()],[a()]]) == False{} : Bool}: {==}
def trivial_family() -> {M.check(2n,1n,Q.natural(9n),[]) == False{} : Bool}: {==}
def uneven() -> F.Family: [[a()],[b()],[a()]]
def tight() -> {M.check(2n,1n,Q.natural(18n),uneven()) == True{} : Bool}: {==}
def stricter() -> {M.check(2n,1n,Q.natural(19n),uneven()) == False{} : Bool}: {==}
def fractional_defect() -> Q.same(M.defect([[C.real(Q.unit(1n))]]),Q.frac(3n,0n,3n)): {==}

def certified_selection(+d: Nat, +v: Nat, +x: Q.Q, +blocks: F.Family) -> Bool:
  M.check(d,v,x,blocks) && F.passes(F.select(d,v,x,blocks),d,v,x)

def full_path() -> {certified_selection(2n,1n,Q.natural(18n),uneven()) == True{} : Bool}: {==}
# Failing the sufficient test alone does not imply a stalled selection.
def still_fills() ->
  {F.passes(F.select(2n,1n,Q.natural(19n),uneven()),2n,1n,Q.natural(19n)) == True{} : Bool}: {==}

# Same nine columns, same total energy, different grouping. In dimension
# three at x=9 the initial step must gain at least 7/6 dimensions.
def separated() -> F.Family:
  +c = third_axis()
  [[a(),a(),a()],[b(),b(),b()],[c,c,c]]
def mixed_row() -> F.Block: [a(),b(),third_axis()]
def mixed() -> F.Family:
  +row = mixed_row()
  [row,row,row]
def same_energy() -> Q.same(M.energy(separated()),M.energy(mixed())): {==}
def energy_value() -> Q.same(M.energy(mixed()),Q.natural(27n)): {==}
def separated_fails() -> {M.check(3n,3n,Q.natural(9n),separated()) == False{} : Bool}: {==}
def separated_stalls() -> {stuck(F.select(3n,3n,Q.natural(9n),separated())) == True{} : Bool}: {==}
def mixed_fills() -> {certified_selection(3n,3n,Q.natural(9n),mixed()) == True{} : Bool}: {==}
def one_move() -> {translates(F.select(3n,3n,Q.natural(9n),mixed())) == [0n] : List<&2,Nat>}: {==}

# Feed the very same three blocks to the general existence proof.
# The offered gain must agree with the computed prefix rank.
def prefix(t: Nat) -> B.Basis:
  match t:
    case 0n: B.empty()
    case 1n: B.scan([v(),v()],0n,B.empty())
    case 2n: B.scan([v(),v(),v(),w()],0n,B.empty())
    case 3n+k: B.scan([v(),v(),v(),w(),w(),third_axis()],0n,B.empty())

# Prove each rank once. Combining the proofs through a generic table
# avoids normalizing the full exterior algebra again at each step.
def table(t: Nat,x: Nat,y: Nat,z: Nat) -> Nat:
  match t:
    case 0n: 0n
    case 1n: x
    case 2n: y
    case 3n+k: z

def remaining(t: Nat) -> Nat: Nat.mul(Nat.sub(3n,table(t,1n,2n,3n)),13n)
def first_rank() -> {B.rank(prefix(1n)) == 1n : Nat}: {==}
def second_rank() -> {B.rank(prefix(2n)) == 2n : Nat}: {==}
def third_rank() -> {B.rank(prefix(3n)) == 3n : Nat}: {==}
def measured_rank(t: Nat) -> Nat:
  table(t,B.rank(prefix(1n)),B.rank(prefix(2n)),B.rank(prefix(3n)))

def lookup(+t: Nat,+x: Nat,+y: Nat,+z: Nat,a: {x == 1n : Nat},b: {y == 2n : Nat},c: {z == 3n : Nat}) ->
  {table(t,x,y,z) == table(t,1n,2n,3n) : Nat}:
  match t:
    case 0n: {==}
    case 1n: a
    case 2n: b
    case 3n+k: c

def actual(+t: Nat) -> {measured_rank(t) == table(t,1n,2n,3n) : Nat}:
  lookup(t,B.rank(prefix(1n)),B.rank(prefix(2n)),B.rank(prefix(3n)),first_rank(),second_rank(),third_rank())

def reachable(t: Nat,r: Nat) -> Type: {r == remaining(t) : Nat}
def measured(t: Nat,r: Nat) -> Type: {r == Nat.mul(Nat.sub(3n,measured_rank(t)),13n) : Nat}

def offer(t: Nat,+x: Nat) -> Type:
  &g:Nat -> &r:Nat ->
    ({Nat.add(g,r) == Nat.add(6n,x) : Nat} &
    (N.Le(Nat.mul(2n,x),Nat.mul(6n,g)) & reachable(1n+t,r)))

def move(+t: Nat,+x: Nat,h: reachable(t,Nat.add(6n,x))) -> offer(t,x):
  match t:
    case 0n:
      %Equal.sym(Nat,x,33n,S.remove(6n,x,33n,h)) : offer(0n,_)
      (13n,26n,({==},({==},{==})))
    case 1n:
      %Equal.sym(Nat,x,20n,S.remove(6n,x,20n,h)) : offer(1n,_)
      (13n,13n,({==},({==},{==})))
    case 2n:
      %Equal.sym(Nat,x,7n,S.remove(6n,x,7n,h)) : offer(2n,_)
      (13n,0n,({==},({==},{==})))
    case 3n+k:
      N.impossible(offer(3n+k,x),Equal.cong(Nat,Bool,O.positive,0n,Nat.add(6n,x),
        Equal.sym(Nat,Nat.add(6n,x),0n,h)))

def supply(+n: Nat) -> S.Supply(n,reachable,6n,2n,6n):
  match n:
    case 0n: {==}
    case 1n+k: (t => x => open => state => move(t,x,state),supply(k))

def proof() -> S.Covered(reachable,3n,2n,Bits.encode(13n),Bits.End{}):
  S.few(reachable,3n,2n,Bits.encode(13n),Bits.End{},{==},{==},{==},supply(13n))

def identify(s: S.Covered(reachable,3n,2n,Bits.encode(13n),Bits.End{})) ->
  S.Covered(measured,3n,2n,Bits.encode(13n),Bits.End{}):
  (+t,part) = s
  (+r,h) = part
  (state,checks) = h
  (t,r,(%Equal.sym(Nat,measured_rank(t),table(t,1n,2n,3n),actual(t)) :
          {r == Nat.mul(Nat.sub(3n,_),13n) : Nat}
         state,checks))

def read(s: S.Covered(measured,3n,2n,Bits.encode(13n),Bits.End{})) -> List<Nat>:
  (t,p) = s
  (r,_) = p
  [t,r]

def selection() -> {read(identify(proof())) == [3n,0n] : List<Nat>}: {==}

# A single rescaling of both tolerance coordinates keeps the same slots.
def rescaled() ->
  {Slots.count(3n,2n,Y.shift(16n,Bits.encode(13n)),Log.prev(Y.scale(16n))) == 13n : Nat}: {==}

# Two blocks of width three pay for one full group of four plus two.
# Both step inequalities are tight. This crosses a group boundary.
def partial() -> N.Le(Decay.claim(4n,1n,2n,1n),64n):
  Decay.paid(2n,4n,3n,16n,1n,{==},
    (4n,((16n,({==},({==},{==}))),({==},{==}))),1n,2n,{==})

# At inverse tolerance four the seed already reaches the threshold.
# An attempted call to the local offer would have an impossible input.
def boundary_state(t: Nat,r: Nat) -> Type: {r == 4n : Nat}
def never_called(+t: Nat,+x: Nat,h: N.Le(3n,x),s: boundary_state(t,2n+x)) ->
  &g:Nat -> &r:Nat -> ({Nat.add(g,r) == 2n+x : Nat} &
    (N.Le(Nat.mul(1n,x),Nat.mul(2n,g)) & boundary_state(1n+t,r))):
  N.impossible((&g:Nat -> &r:Nat -> ({Nat.add(g,r) == 2n+x : Nat} &
    (N.Le(Nat.mul(1n,x),Nat.mul(2n,g)) & boundary_state(1n+t,r)))),
    %S.remove(2n,x,2n,s) : N.Le(3n,_)
    h)

def stopped(+n: Nat) -> S.Supply(n,boundary_state,2n,1n,2n):
  match n:
    case 0n: {==}
    case 1n+k: (t => x => h => s => never_called(t,x,h,s),stopped(k))

def already_done() -> S.Covered(boundary_state,1n,1n,Bits.encode(4n),Bits.End{}):
  S.few(boundary_state,1n,1n,Bits.encode(4n),Bits.End{},{==},{==},{==},stopped(7n))

# The determinant sign depends on restoring skipped columns in order.
def three_rows() -> Mixed.Matrix:
  [[Q.natural(1n),Q.natural(2n),Q.natural(3n)],
   [Q.natural(4n),Q.natural(5n),Q.natural(6n)],
   [Q.natural(7n),Q.natural(8n),Q.natural(10n)]]

def expansion() ->
  (Q.same(Det.run([],Det.det(0n)),Q.natural(1n)) &
   (Q.same(Det.run(three_rows(),Det.det(3n)),Q.neg(Q.natural(3n))) &
    Q.balanced(Det.run([[Q.natural(1n),Q.natural(1n)],[Q.natural(2n),Q.natural(2n)]],Det.det(2n))))):
  ({==},({==},{==}))

def not_square(-T: Type,h: Integral.Shape(three_rows(),3n,2n)) -> T:
  (first,_) = h
  N.impossible(T,%first : N.Le(3n,_) {==})
