import Base
import ../math/complex.bend as C
import ../math/rational.bend as Q
import ./exterior.bend as X
import ./basis.bend as B
import ./paths.bend as T
import ./fill.bend as F
import ./frame.bend as M
import ./average.bend as A
import ./cost.bend as K
import ./cost_proof.bend as CostProof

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
