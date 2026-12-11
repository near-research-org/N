import Base
import ./dag.bend as D
import ./hq.bend as H
import ./economy.bend as E

# A reduction trace comes from the typed frontier. Shapes and port IDs have
# no dependence on stream origin. Two successive traces suffice for lifting.
type Episode is Data:
  Episode{domain: D.Ty, range: D.Ty, argument: D.Value, result: D.Value, key: H.HQ}

def grade() -> D.Header:
  D.Sig{0n, 0n, D.TUnit{}, D.TUnit{}}

def sig(a: D.Ty, b: D.Ty) -> D.Header:
  D.retype(grade(), a, b)

def basis() -> D.Basis:
  D.Basis{0n, 1n, 2n, 3n, 4n}

def environment() -> D.Env:
  D.Env{[D.Schema{0n,D.BoolAlternatives{}},D.Schema{1n,D.RationalParts{2n}},D.Schema{2n,D.BuildFraction{5n}},
    D.Schema{3n,D.HQFields{}},D.Schema{4n,D.HQValue{}},D.Schema{5n,D.BuildFraction{2n}},D.Schema{7n,D.RationalParts{1n}}],[]}

def octet(n: Nat, +b: U32) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+k: WCon{U32.is_ne(U32.and(b, 1), 0), octet(k, U32.shr(b))}

def byte_value(b: U32) -> D.Value:
  D.VByte{octet(8n, b)}

type Roles is Data:
  BoundByte{cell: H.HQ,key: H.HQ}
  Fields{left: Roles,right: Roles}
  Datum{value: D.Value}

def stored_byte(u: H.CellUpdate,key: H.HQ) -> +Maybe<Roles>:
  match u:
    case H.Kept{s}: Some{BoundByte{s,key}}
    case H.Written{s}: Some{BoundByte{s,key}}
    case H.Refused{_,_}: None{}

def bind_roles(+key: H.HQ,v: D.Value) -> +Maybe<Roles>:
  match v:
    case D.VByte{w}:
      q = H.lane_from_words(U32.from_nat(Word.to_nat(8n,w)),0,0,0)
      stored_byte(H.delta(H.hq_zero(),key,q,H.rat_one(),True{}),key)
    case D.VPair{x,y}:
      do Maybe<&2,Roles>:
        l : Roles <- bind_roles(key,x)
        r : Roles <- bind_roles(key,y)
        return Fields{l,r}
    case x: Some{Datum{x}}

def decoded(r: Result<&2,&2,H.Cut,U32>) -> +Maybe<D.Value>:
  match r:
    case Fail{_}: None{}
    case Done{b}: Some{byte_value(b)}

def read_roles(r: Roles) -> +Maybe<D.Value>:
  match r:
    case BoundByte{s,k}: decoded(H.decode_byte(Done{H.read(s,k)},0))
    case Fields{l,r}:
      do Maybe<&2,D.Value>:
        x : D.Value <- read_roles(l)
        y : D.Value <- read_roles(r)
        return D.VPair{x,y}
    case Datum{x}: Some{x}

def ground(key: H.HQ,v: D.Value) -> +Maybe<D.Value>:
  Maybe.bind(&2,Roles,D.Value,bind_roles(key,v),read_roles)

def equal_read(r: +Maybe<D.Value>, target: D.Value) -> Bool:
  match r:
    case None{}: False{}
    case Some{x}: D.value_same(x, target)

def prefer(hit: +Maybe<D.DAG>, next: Unit -> +Maybe<D.DAG>) -> +Maybe<D.DAG>:
  match hit:
    case Some{g}: Some{g}
    case None{}: next(Unit{})

# Projection paths are over the *argument*, never keyed by an observed
# completion. Read both actual roles before accepting a substitution.
def find_role(depth: Nat, +t: D.Ty, +a: D.Value, +b: D.Value, +want: D.Ty, +x: D.Value, +y: D.Value,
    +ka: H.HQ, +kb: H.HQ, +wire: D.DAG) -> +Maybe<D.DAG>:
  match depth t a b:
    case 0n _ _ _: None{}
    case 1n++k D.Prod{+l,+r} D.VPair{al,ar} D.VPair{bl,br}:
      left = D.compose_maps(grade(), D.TUnit{}, l, D.field_projection(grade(), l, r, True{}), wire)
      right = D.compose_maps(grade(), D.TUnit{}, r, D.field_projection(grade(), l, r, False{}), wire)
      prefer(find_role(k,l,al,bl,want,x,y,ka,kb,left), u => find_role(k,r,ar,br,want,x,y,ka,kb,right))
    case 1n+k ty va vb:
      hit = D.ty_eq(ty,want) && (equal_read(ground(ka,va),x) && equal_read(ground(kb,vb),y))
      Bool.pick(+Maybe<D.DAG>,hit,Some{wire},None{})

def combine_parts(l: +Maybe<D.DAG>, r: +Maybe<D.DAG>, +a: D.Ty, +b: D.Ty) -> +Maybe<D.DAG>:
  match l r:
    case Some{x} Some{y}:
      +units = {D.Prod{D.TUnit{},D.TUnit{}} : D.Ty}
      +out = {D.Prod{a,b} : D.Ty}
      split = {D.Top0{sig(D.TUnit{},units),D.Literal{D.VPair{D.VUnit{},D.VUnit{}}}} : D.DAG}
      Some{D.linked_compose(sig(D.TUnit{},out),D.linked_tensor(sig(units,out),x,y),split)}
    case _ _: None{}

def argument_roles(+dom: D.Ty,a: D.Value,b: D.Value,+t: D.Ty,+x: D.Value,+y: D.Value,+ka: H.HQ,+kb: H.HQ) -> +Maybe<D.DAG>:
  match dom a b:
    case D.Prod{+l,+r} D.VPair{al,ar} D.VPair{bl,br}:
      left = D.parameter(grade(),D.TUnit{},l,1n)
      right = D.parameter(grade(),D.TUnit{},r,0n)
      prefer(find_role(8n,l,al,bl,t,x,y,ka,kb,left),u => find_role(8n,r,ar,br,t,x,y,ka,kb,right))
    case ty va vb: find_role(8n,ty,va,vb,t,x,y,ka,kb,D.parameter(grade(),D.TUnit{},ty,0n))

def parameters(dom: D.Ty) -> +List<D.Ty>:
  match dom:
    case D.Prod{a,b}: [a,b]
    case a: [a]

def leaf(fixed: Bool, +dom: D.Ty, a: D.Value, b: D.Value, +t: D.Ty, +x: D.Value, y: D.Value, ka: H.HQ, kb: H.HQ) -> +Maybe<D.DAG>:
  match fixed:
    case True{}: Some{D.Top0{sig(D.TUnit{},t),D.Literal{x}}}
    case False{}:
      argument_roles(dom,a,b,t,x,y,ka,kb)

def antiunify(depth: Nat, +dom: D.Ty, +a: D.Value, +b: D.Value, +t: D.Ty, +x: D.Value, +y: D.Value, +ka: H.HQ, +kb: H.HQ) -> +Maybe<D.DAG>:
  match depth t x y:
    case 0n _ _ _: None{}
    case 1n++k D.Prod{+l,+r} D.VPair{xl,xr} D.VPair{yl,yr}:
      combine_parts(antiunify(k,dom,a,b,l,xl,yl,ka,kb),antiunify(k,dom,a,b,r,xr,yr,ka,kb),l,r)
    case 1n+k ty vx vy: leaf(D.value_same(vx,vy),dom,a,b,ty,vx,vy,ka,kb)

def bind_template(body: +Maybe<D.DAG>, +a: D.Ty, +b: D.Ty) -> +Maybe<D.DAG>:
  match body:
    case None{}: None{}
    case Some{g}:
      discard = {D.Top0{sig(a,D.TUnit{}),D.One{}} : D.DAG}
      Some{D.Lift{D.Bind{sig(a,b),parameters(a),D.linked_compose(sig(a,b),g,discard)}}}

def template(+a: D.Ty, +b: D.Ty, x: D.Value, y: D.Value, f: D.Value, g: D.Value, k: H.HQ, j: H.HQ) -> +Maybe<D.DAG>:
  bind_template(antiunify(8n,a,x,y,b,f,g,k,j),a,b)

def bounded_type(depth: Nat, t: D.Ty) -> Bool:
  match depth t:
    case 0n _: False{}
    case 1n++k D.Prod{a,b}: bounded_type(k,a) && bounded_type(k,b)
    case 1n+k D.TUnit{}: True{}
    case 1n+k D.TByte{}: True{}
    case 1n+k D.TBool{}: True{}
    case 1n+k D.THQ{}: True{}
    case 1n+k _: False{}

def bounded_fraction(r: D.Rational) -> Bool:
  match r:
    case D.Fraction{D.Zed{},d}: D.fits_width(d,255n)
    case D.Fraction{D.Neg{n},d}: D.fits_width(n,255n) && D.fits_width(d,255n)
    case D.Fraction{D.Pos{n},d}: D.fits_width(n,255n) && D.fits_width(d,255n)

def value_fits(depth: Nat,v: D.Value) -> Bool:
  match depth v:
    case 0n _: False{}
    case 1n++k D.VPair{x,y}: value_fits(k,x) && value_fits(k,y)
    case 1n+k D.VHQ{w,x,y,z}: (bounded_fraction(w) && bounded_fraction(x)) && (bounded_fraction(y) && bounded_fraction(z))
    case 1n+k D.VUnit{}: True{}
    case 1n+k D.VBool{_}: True{}
    case 1n+k D.VByte{_}: True{}
    case _ _: False{}

def valid_value(+x: D.Value,t: D.Ty) -> Bool:
  D.branch(Bool,value_fits(8n,x),u => D.inhabits(x,t),u => False{})

def episode_ok(+e: Episode) -> Bool:
  match e:
    case Episode{a,b,x,y,k}:
      (bounded_type(8n,a) && bounded_type(8n,b)) && ((valid_value(x,a) && valid_value(y,b)) && H.rat_eq(H.norm_sq(k),H.rat_one()))

def compatible(+e: Episode, +f: Episode) -> Bool:
  match e f:
    case Episode{a,b,x,y,k} Episode{c,d,z,w,j}:
      ((episode_ok(e) && episode_ok(f)) && (D.ty_eq(a,c) && D.ty_eq(b,d))) &&
        (Bool.not(D.value_same(x,z)) && Bool.not(D.value_same(y,w)))

def output(r: D.EvalResult) -> +Maybe<D.Value>:
  match r:
    case D.Ok{x,_}: Some{x}
    case D.Cut{_,_}: None{}

# Probe fuel is fixed by its declared input sort. The expanded rational
# fold needs a larger reservation because tensors split fuel equally
# between affine arms. Both programs receive the identical reservation.
# Energy bills count actual reductions and exclude returned fuel.
def evaluation_fuel(x: D.Value) -> Nat:
  match x:
    case D.VHQ{_,_,_,_}: 134217728n
    case D.VPair{_,_}: 1048576n
    case _: 8192n

def apply_read(g: D.DAG,arg: +Maybe<D.Value>) -> D.EvalResult:
  match arg:
    case None{}: D.Cut{D.BadArgument{},0n}
    case Some{+x}: D.eval(evaluation_fuel(x),environment(),x,g)

def predict(g: D.DAG,key: H.HQ,arg: D.Value) -> D.EvalResult:
  apply_read(g,ground(key,arg))

def fit(g: D.DAG, e: Episode) -> Bool:
  match e:
    case Episode{_,_,x,y,k}: equal_read(output(predict(g,k,x)),y)

def word_width(depth: Nat, t: D.Ty, n: Nat) -> +Maybe<Nat>:
  match depth t:
    case _ D.TUnit{}: Some{n}
    case 1n+k D.Prod{D.TBool{},tail}: word_width(k,tail,1n+n)
    case _ _: None{}

def close_map(+dom: D.Ty, cod: D.Ty, g: D.DAG) -> D.DAG:
  D.Lift{D.Bind{sig(dom,cod),[dom],g}}

def finish_integer(+dom: D.Ty,+cod: D.Ty,+w: D.Ty,result: D.Ty,+g: D.DAG) -> D.DAG:
  h = D.branch(D.DAG,D.ty_eq(cod,result),u => g,u => D.compose_maps(grade(),dom,w,D.field_projection(grade(),w,D.TBool{},True{}),g))
  close_map(dom,cod,h)

def integer_candidate(+add: Bool, width: +Maybe<Nat>, +dom: D.Ty, +cod: D.Ty) -> +Maybe<D.DAG>:
  match width:
    case Some{1n++n}:
      +w = D.word_type(1n+n)
      +result = {D.Prod{w,D.TBool{}} : D.Ty}
      +arg = Bool.pick(D.Ty,add,D.Prod{w,w},w)
      D.branch(+Maybe<D.DAG>, D.ty_eq(arg,dom) && (D.ty_eq(cod,result) || D.ty_eq(cod,w)), u =>
        D.branch(+Maybe<D.DAG>, add, u => Some{finish_integer(dom,cod,w,result,D.add_words(1n+n,grade(),0n))},
          u => Some{finish_integer(dom,cod,w,result,D.successor(1n+n,grade(),0n))}), u => None{})
    case _: None{}

def add_candidate(+dom: D.Ty,cod: D.Ty) -> +Maybe<D.DAG>:
  match dom:
    case D.Prod{a,b}: integer_candidate(True{},word_width(6n,a,0n),dom,cod)
    case _: None{}

def as_rat(r: D.Rational) -> H.Rat:
  match r:
    case D.Fraction{+n,d}: H.rat_from_parts(D.signed_negative(n),D.signed_mag(n),D.positive_mag(d))

def as_hq(v: D.Value) -> H.HQ:
  match v:
    case D.VHQ{a,b,c,d}: H.HQ{as_rat(a),as_rat(b),as_rat(c),as_rat(d)}
    case _: H.failed_hq(H.BadPayload{})

def as_fraction(r: H.Rat) -> D.Rational:
  match r:
    case H.Frac{s,n,d}: D.Fraction{D.signed_bits(s,n),D.positive_bits(d)}
    case H.Invalid{_}: D.Fraction{D.Zed{},D.End{}}

def as_value(q: H.HQ) -> D.Value:
  match q:
    case H.HQ{a,b,c,d}: D.VHQ{as_fraction(a),as_fraction(b),as_fraction(c),as_fraction(d)}

def closed_result(r: Result<&2,&2,Unit,D.DAG>, a: D.Ty,b: D.Ty) -> +Maybe<D.DAG>:
  match r:
    case Done{g}: Some{close_map(a,b,g)}
    case Fail{_}: None{}

# Solve the coupled four-coordinate affine system with the inverse on
# the right. A zero displacement has no unique coefficient.
def direction(axis: D.Axis) -> H.HQ:
  match axis:
    case D.W{}: H.hq_one()
    case D.X{}: H.HQ{H.rat_zero(),H.rat_one(),H.rat_zero(),H.rat_zero()}
    case D.Y{}: H.HQ{H.rat_zero(),H.rat_zero(),H.rat_one(),H.rat_zero()}
    case D.Z{}: H.HQ{H.rat_zero(),H.rat_zero(),H.rat_zero(),H.rat_one()}

def axis_value(axis: D.Axis,q: H.HQ) -> H.Rat:
  match axis q:
    case D.W{} H.HQ{w,_,_,_}: w
    case D.X{} H.HQ{_,x,_,_}: x
    case D.Y{} H.HQ{_,_,y,_}: y
    case D.Z{} H.HQ{_,_,_,z}: z

def scalar_negation() -> D.DAG:
  +parts = D.rational_parts_type(2n)
  +x = D.variable(grade(),parts)
  sign = D.after_map(D.fst(x),D.TBool{},D.invert_bit(grade(),0n))
  flip = D.expression(D.paired(sign,D.snd(x)))
  source = {D.Top0{sig(D.TRat{},parts),D.Input{1n}} : D.DAG}
  build = {D.Top0{sig(parts,D.TRat{}),D.Input{5n}} : D.DAG}
  D.compose_maps(grade(),D.TRat{},D.TRat{},build,D.compose_maps(grade(),D.TRat{},parts,flip,source))

def signed_coordinate(+coefficient: H.Rat,input: D.Axis) -> +Maybe<D.DAG>:
  +scalar = D.coordinate_wire(grade(),D.TRat{},input)
  +four = D.four_type(D.TRat{})
  read = {D.Top0{sig(D.THQ{},four),D.Input{3n}} : D.DAG}
  +wire = D.compose_maps(grade(),D.THQ{},D.TRat{},scalar,read)
  D.branch(+Maybe<D.DAG>,H.rat_eq(coefficient,H.rat_one()),u => Some{wire},u =>
    D.branch(+Maybe<D.DAG>,H.rat_eq(coefficient,H.rat_neg(H.rat_one())),u =>
      Some{D.compose_maps(grade(),D.THQ{},D.TRat{},scalar_negation(),wire)},u => None{}))

def motion_row(axes: +List<D.Axis>,+k: H.HQ,+row: D.Axis) -> +Maybe<D.DAG>:
  match axes:
    case Nil{}: None{}
    case Con{+axis,rest}:
      entry = axis_value(row,H.mul(k,direction(axis)))
      prefer(signed_coordinate(entry,axis),u => motion_row(rest,k,row))

def assemble_jet(a: +Maybe<D.DAG>,b: +Maybe<D.DAG>,c: +Maybe<D.DAG>,d: +Maybe<D.DAG>) -> +Maybe<D.DAG>:
  match a b c d:
    case Some{w} Some{x} Some{y} Some{z}:
      +four = D.four_type(D.TRat{})
      value = {D.Top0{sig(four,D.THQ{}),D.Input{4n}} : D.DAG}
      packed = D.pack_four(grade(),D.THQ{},D.TRat{},w,x,y,z)
      Some{close_map(D.THQ{},D.THQ{},D.compose_maps(grade(),D.THQ{},D.THQ{},value,packed))}
    case _ _ _ _: None{}

def unit_motion(+k: H.HQ,+force: H.HQ) -> +Maybe<D.DAG>:
  +axes = {[D.W{},D.X{},D.Y{},D.Z{}] : +List<D.Axis>}
  D.branch(+Maybe<D.DAG>,H.hq_is_zero(force) && H.rat_eq(H.norm_sq(k),H.rat_one()),u =>
    assemble_jet(motion_row(axes,k,D.W{}),motion_row(axes,k,D.X{}),motion_row(axes,k,D.Y{}),motion_row(axes,k,D.Z{})),u => None{})

# Partially evaluate the Hamilton sum on a measured symmetric grid. Each
# checked scalar constructor supplies zero, one positive step or its
# negative. Off-grid inputs return a cut. The terms come from columns
# of the ordered Hamilton product, including its noncommuting signs.
type Grid is Data:
  UnitGrid{}
  ScaledGrid{numerator: U32,denominator: U32,step: H.Rat}

def first_magnitude(r: H.Rat,other: H.Rat) -> H.Rat:
  match r:
    case H.Frac{_,H.Bit{b,n},d}: H.Frac{False{},H.Bit{b,n},d}
    case _: other

def step_of(q: H.HQ,other: H.Rat) -> H.Rat:
  match q:
    case H.HQ{w,x,y,z}: first_magnitude(w,first_magnitude(x,first_magnitude(y,first_magnitude(z,other))))

def on_grid(q: H.HQ,+step: H.Rat) -> Bool:
  match q:
    case H.HQ{w,x,y,z}:
      (H.rat_eq(first_magnitude(w,step),step) && H.rat_eq(first_magnitude(x,step),step)) &&
        (H.rat_eq(first_magnitude(y,step),step) && H.rat_eq(first_magnitude(z,step),step))

def measured_grid(+step: H.Rat,p: H.HQ,q: H.HQ) -> +Maybe<Grid>:
  match step:
    case H.Frac{False{},+n,+d}:
      ok = (H.mag_valid(2n,n) && H.mag_valid(2n,d)) && (on_grid(p,step) && on_grid(q,step))
      grid = Bool.pick(Grid,H.rat_eq(step,H.rat_one()),UnitGrid{},ScaledGrid{H.mag_u32(n),H.mag_u32(d),step})
      Bool.pick(+Maybe<Grid>,ok,Some{grid},None{})
    case _: None{}

def grid_scale(grid: Grid) -> H.Rat:
  match grid:
    case UnitGrid{}: H.rat_one()
    case ScaledGrid{_,_,step}: step

def fraction_fields(axis: D.Axis,+width: Nat,+port: Nat) -> D.Expression:
  +four = D.four_type(D.TRat{})
  coords = D.after_map(D.variable(grade(),D.THQ{}),four,D.Top0{sig(D.THQ{},four),D.Input{3n}})
  q = D.after_map(coords,D.TRat{},D.coordinate_wire(grade(),D.TRat{},axis))
  +parts = D.rational_parts_type(width)
  D.after_map(q,parts,D.Top0{sig(D.TRat{},parts),D.Input{port}})

def check_bit(+expected: Bool,+bit: D.Expression,+rest: D.Expression) -> D.Expression:
  +miss = D.bit_constant(grade(),D.rational_parts_type(2n),False{})
  D.branch(D.Expression,expected,u => D.conditional(bit,miss,rest,0n),u => D.conditional(bit,rest,miss,0n))

def check_word(+i: U32,+x: D.Expression,rest: D.Expression) -> D.Expression:
  low = U32.is_ne(U32.and(i,1),0)
  high = U32.is_ne(U32.and(i,2),0)
  check_bit(low,D.fst(x),check_bit(high,D.fst(D.snd(x)),rest))

def grid_tag(n: U32,d: U32) -> D.DAG:
  +parts = D.rational_parts_type(2n)
  +pair = {D.Prod{D.TBool{},D.TBool{}} : D.Ty}
  +args = D.variable(grade(),parts)
  +mag = D.fst(D.snd(args))
  den = D.snd(D.snd(args))
  +one = D.bit_constant(grade(),parts,True{})
  valid = check_word(n,mag,check_word(d,den,one))
  +h = sig(parts,pair)
  cut = {D.MapExpr{h,D.Bot{h,D.Refusal{3n}}} : D.Expression}
  signed = D.paired(one,D.fst(args))
  zero = D.constant(grade(),parts,pair,D.VPair{D.VBool{False{}},D.VBool{False{}}})
  is_zero = D.after_map(mag,D.TBool{},D.zero_test(2n,grade(),0n))
  D.expression(D.conditional(is_zero,D.conditional(valid,cut,signed,0n),zero,0n))

def grid_flags(grid: Grid,axis: D.Axis) -> D.Expression:
  match grid:
    case UnitGrid{}:
      +parts = fraction_fields(axis,1n,7n)
      D.paired(D.fst(D.fst(D.snd(parts))),D.fst(parts))
    case ScaledGrid{n,d,_}: D.after_map(fraction_fields(axis,2n,1n),D.Prod{D.TBool{},D.TBool{}},grid_tag(n,d))

def grid_choice(+flags: D.Expression,zero: D.Expression,positive: D.Expression,negative: D.Expression) -> D.Expression:
  D.conditional(D.fst(flags),zero,D.conditional(D.snd(flags),positive,negative,0n),0n)

def grid_sum(axes: +List<D.Axis>,+grid: Grid,+coeff: H.HQ,+row: D.Axis,+sum: H.Rat) -> D.Expression:
  match axes:
    case Nil{}:
      +h = sig(D.THQ{},D.TRat{})
      D.branch(D.Expression,H.valid_rat(sum),u => D.constant(grade(),D.THQ{},D.TRat{},D.VRat{as_fraction(sum)}),
        u => D.MapExpr{h,D.Bot{h,D.Refusal{1n}}})
    case Con{+axis,+rest}:
      +weight = axis_value(row,H.mul(coeff,direction(axis)))
      D.branch(D.Expression,H.rat_eq(weight,H.rat_zero()),u => grid_sum(rest,grid,coeff,row,sum),u =>
        grid_choice(grid_flags(grid,axis),grid_sum(rest,grid,coeff,row,sum),
          grid_sum(rest,grid,coeff,row,H.rat_add(sum,weight)),grid_sum(rest,grid,coeff,row,H.rat_sub(sum,weight))))

def grid_jet(+grid: Grid,k: H.HQ,+force: H.HQ) -> +Maybe<D.DAG>:
  +axes = {[D.W{},D.X{},D.Y{},D.Z{}] : +List<D.Axis>}
  +coefficient = H.scale(grid_scale(grid),k)
  assemble_jet(Some{D.expression(grid_sum(axes,grid,coefficient,D.W{},axis_value(D.W{},force)))},
    Some{D.expression(grid_sum(axes,grid,coefficient,D.X{},axis_value(D.X{},force)))},
    Some{D.expression(grid_sum(axes,grid,coefficient,D.Y{},axis_value(D.Y{},force)))},
    Some{D.expression(grid_sum(axes,grid,coefficient,D.Z{},axis_value(D.Z{},force)))})

def specialize_grid(grid: +Maybe<Grid>,k: H.HQ,force: H.HQ,full: Unit -> +Maybe<D.DAG>) -> +Maybe<D.DAG>:
  match grid:
    case None{}: full(Unit{})
    case Some{g}: grid_jet(g,k,force)

def compile_motion(+k: H.HQ,+force: H.HQ,grid: +Maybe<Grid>) -> +Maybe<D.DAG>:
  match k:
    case H.HQ{w,x,y,z}:
      D.branch(+Maybe<D.DAG>, H.valid_vector(k) && (H.valid_vector(force) && H.rat_le(w,H.rat_zero())), u =>
        prefer(unit_motion(k,force),u => specialize_grid(grid,k,force,u => closed_result(D.exact_jet(2n,grade(),basis(),as_fraction(H.rat_neg(w)),as_value(H.HQ{H.rat_zero(),x,y,z}),as_value(force)),
          D.THQ{},D.THQ{}))),u => None{})

def motion(+p: H.HQ,+q: H.HQ,+v: H.HQ,w: H.HQ) -> +Maybe<D.DAG>:
  +difference = H.sub(q,p)
  inverse = H.scale(H.rat_div(H.rat_one(),H.norm_sq(difference)),H.conj(difference))
  +k = H.mul(H.sub(w,v),inverse)
  compile_motion(k,H.sub(v,H.mul(k,p)),measured_grid(step_of(p,step_of(q,H.rat_one())),p,q))

def step_generator(step: +Maybe<D.DAG>,+n: Nat,dom: D.Ty,+state: D.Ty) -> +Maybe<D.DAG>:
  match step:
    case None{}: None{}
    case Some{g}:
      limit = D.operand(Nat.sub(Nat.pow(2n,n),1n))
      closed_result(D.counted_transition(n,limit,grade(),state,g,0n),dom,state)

def motion_evidence(+p: H.HQ,+a: H.HQ,+key: H.HQ) -> +Maybe<Episode>:
  D.branch(+Maybe<Episode>,(H.valid_vector(p) && H.valid_vector(a)) && H.rat_eq(H.norm_sq(key),H.rat_one()),u =>
    Some{Episode{D.THQ{},D.THQ{},as_value(p),as_value(a),key}},u => None{})

# Three equally spaced position contacts recover the central velocity
# and second difference exactly on a quadratic segment.
def position_trace(+previous: H.HQ,+point: H.HQ,+following: H.HQ,+dt: H.Rat,key: H.HQ) -> +Maybe<Episode>:
  D.branch(+Maybe<Episode>,H.rat_lt(H.rat_zero(),dt),u =>
    motion_evidence(H.scale(H.rat_div(H.rat_one(),H.rat_add(dt,dt)),H.sub(following,previous)),
      H.scale(H.rat_div(H.rat_one(),H.rat_mul(dt,dt)),H.sub(H.sub(following,point),H.sub(point,previous))),key),u => None{})

def recurring(width: +Maybe<Nat>, +state: D.Ty, +cod: D.Ty, +s: D.Value,+t: D.Value, f: D.Value,g: D.Value,k: H.HQ,j: H.HQ) -> +Maybe<D.DAG>:
  match width:
    case Some{1n++w}:
      +n = {1n+w : Nat}
      +dom = {D.Prod{D.word_type(n),state} : D.Ty}
      D.branch(+Maybe<D.DAG>,D.ty_eq(state,cod) && Nat.is_le(n,4n), u =>
        step_generator(template(state,cod,s,t,f,g,k,j),n,dom,state),u => None{})
    case _: None{}

def periodic(+a: D.Ty,b: D.Ty,x: D.Value,y: D.Value,f: D.Value,g: D.Value,k: H.HQ,j: H.HQ) -> +Maybe<D.DAG>:
  match a x y:
    case D.Prod{word,s} D.VPair{c,v} D.VPair{d,w}:
      recurring(word_width(4n,word,0n),s,b,v,w,f,g,k,j)
    case _ _ _: None{}

type Rule is Data:
  Structural{}
  Increment{}
  Sum{}
  Cycle{}
  AffineMotion{}
  ContextCut{axis: D.Axis}
  Linear{coefficient: U32}

def word_number(depth: Nat, v: D.Value) -> U32:
  match depth v:
    case 1n+k D.VPair{D.VBool{b},rest}: U32.add(Bool.to_u32(b),U32.shl(word_number(k,rest)))
    case _ _: 0

def digits(n: Nat,+v: U32) -> D.Value:
  match n:
    case 0n: D.VUnit{}
    case 1n+k: D.VPair{D.VBool{U32.is_ne(U32.and(v,1),0)}, digits(k,U32.shr(v))}

# Modular maps are lowered to the same constructor-eliminating carry
# circuit. The inferred additive intercept transports shifted origins.
def modular_add(n: Nat,+w: D.Ty) -> D.DAG:
  D.compose_maps(grade(),D.Prod{w,w},w,D.field_projection(grade(),w,D.TBool{},True{}),D.add_words(n,grade(),0n))

def affine_sum(+n: Nat,+dom: D.Ty,+w: D.Ty,base: D.DAG,offset: U32) -> D.DAG:
  args = D.pair_maps(grade(),dom,w,w,base,D.Top0{sig(dom,w),D.Literal{digits(n,offset)}})
  close_map(dom,w,D.compose_maps(grade(),dom,w,modular_add(n,w),args))

def scaled_map(+n: Nat,+w: D.Ty,coefficient: U32) -> D.DAG:
  match coefficient:
    case 0: D.Top0{sig(w,w),D.Literal{D.word_zero(n)}}
    case 1: D.identity(grade(),w)
    case c:
      args = D.pair_maps(grade(),w,w,w,D.identity(grade(),w),D.Top0{sig(w,w),D.Literal{digits(n,c)}})
      prod = D.compose_maps(grade(),w,D.word_type(Nat.double(n)),D.mul_words(n,n,grade(),0n,0n),args)
      D.compose_maps(grade(),w,w,D.narrow_word(n,n,grade()),prod)

def shifted(width: +Maybe<Nat>,+dom: D.Ty,+cod: D.Ty,x: D.Value,out: D.Value,+coef: U32) -> +Maybe<D.DAG>:
  match width x:
    case Some{1n++k} D.VPair{+a,+b}:
      +n = {1n+k : Nat}
      +y = word_number(n,out)
      D.branch(+Maybe<D.DAG>, D.ty_eq(dom,D.Prod{cod,cod}), u =>
        Some{affine_sum(n,dom,cod,modular_add(n,cod),U32.sub(y,U32.add(word_number(n,a),word_number(n,b))))},
        u => D.branch(+Maybe<D.DAG>, D.ty_eq(dom,cod), u =>
          Some{affine_sum(n,dom,cod,scaled_map(n,cod,coef),U32.sub(y,U32.mul(coef,word_number(n,D.VPair{a,b}))))},u => None{}))
    case _ _: None{}

# Lower an exact rational half-space to constructor tests. FractionParts
# checks representability before any field is eliminated. The five bits
# are the sign and the two two-bit magnitudes of the fixed numeric basis.
type Decision is Data:
  Answer{value: Bool}
  Split{field: U32,no: Decision,yes: Decision}

def fork_test(i: U32,+l: Decision,+r: Decision) -> Decision:
  match l r:
    case Answer{+b} Answer{+c}: Bool.pick(Decision,Bool.xor(b,c),Split{i,l,r},Answer{b})
    case _ _: Split{i,l,r}

def threshold_tree(fuel: Nat,+idx: U32,+mask: U32,+v: U32,+threshold: H.Rat) -> Decision:
  match fuel:
    case 0n:
      s = U32.is_ne(U32.and(v,1),0)
      n = H.mag_word(2n,U32.shr(v))
      d = H.mag_word(2n,U32.shrn(v,3n))
      Answer{H.rat_lt(H.rat_from_parts(s,n,d),threshold)}
    case 1n++k:
      +j = U32.add(idx,1)
      +m = U32.shl(mask)
      fork_test(idx,threshold_tree(k,j,m,v,threshold),threshold_tree(k,j,m,U32.or(v,mask),threshold))

def field_bit(i: U32,+x: D.Expression) -> D.Expression:
  match i:
    case 0: D.fst(x)
    case 1: D.fst(D.fst(D.snd(x)))
    case 2: D.fst(D.snd(D.fst(D.snd(x))))
    case 3: D.fst(D.snd(D.snd(x)))
    case _: D.fst(D.snd(D.snd(D.snd(x))))

def lower_test(t: Decision,+parts: D.Ty) -> D.Expression:
  match t:
    case Answer{b}: D.bit_constant(grade(),parts,b)
    case Split{i,l,r}: D.conditional(field_bit(i,D.variable(grade(),parts)),lower_test(l,parts),lower_test(r,parts),0n)

def feature_test(+axis: D.Axis,threshold: H.Rat,+dom: D.Ty) -> D.DAG:
  +parts = D.rational_parts_type(2n)
  +four = D.four_type(D.TRat{})
  features = D.fst(D.variable(grade(),dom))
  coords = D.after_map(features,four,D.Top0{sig(D.THQ{},four),D.Input{3n}})
  scalar = D.after_map(coords,D.TRat{},D.coordinate_wire(grade(),D.TRat{},axis))
  bits = D.after_map(scalar,parts,D.Top0{sig(D.TRat{},parts),D.Input{1n}})
  test = D.expression(lower_test(threshold_tree(5n,0,1,0,threshold),parts))
  D.expression(D.after_map(bits,D.TBool{},test))

def role_arm(+t: D.Ty,+v: D.Value,+cod: D.Ty,+y: D.Value,+key: H.HQ) -> +Maybe<D.DAG>:
  bind_template(argument_roles(t,v,v,cod,y,y,key,key),t,cod)

def cut_arms(l: +Maybe<D.DAG>,r: +Maybe<D.DAG>,+roles: D.Ty,+cod: D.Ty,+axis: D.Axis,+a: H.Rat,+b: H.Rat) -> +Maybe<D.DAG>:
  match l r:
    case Some{x} Some{y}:
      +dom = {D.Prod{D.THQ{},roles} : D.Ty}
      +arg = D.field_projection(grade(),D.THQ{},roles,False{})
      +left = D.compose_maps(grade(),dom,cod,x,arg)
      +right = D.compose_maps(grade(),dom,cod,y,arg)
      # The larger witnessed score is the cut. Equality selects its own arm.
      D.branch(+Maybe<D.DAG>,H.rat_lt(a,b),u => Some{D.bool_case(sig(dom,cod),0n,feature_test(axis,b,dom),right,left)},u =>
        D.branch(+Maybe<D.DAG>,H.rat_lt(b,a),u => Some{D.bool_case(sig(dom,cod),0n,feature_test(axis,a,dom),left,right)},u => None{}))
    case _ _: None{}

def context_cut(+axis: D.Axis,dom: D.Ty,+cod: D.Ty,x: D.Value,z: D.Value,y: D.Value,w: D.Value,k: H.HQ,j: H.HQ) -> +Maybe<D.DAG>:
  match dom x z:
    case D.Prod{D.THQ{},+roles} D.VPair{p,v} D.VPair{q,u}:
      cut_arms(role_arm(roles,v,cod,y,k),role_arm(roles,u,cod,w,j),roles,cod,axis,axis_value(axis,as_hq(p)),axis_value(axis,as_hq(q)))
    case _ _ _: None{}

def grounded(features: Result<&2,&2,H.Cut,H.Features>,group: H.FeatureGroup,+roles: D.Ty,cod: D.Ty,values: D.Value,
    outcome: D.Value,key: H.HQ) -> +Maybe<Episode>:
  match features:
    case Fail{_}: None{}
    case Done{f}: Some{Episode{D.Prod{D.THQ{},roles},cod,D.VPair{as_value(H.feature_vector(group,f)),values},outcome,key}}

def role_transition(bank: H.HQBank,slot: U32,+key: H.HQ,target: H.HQ,owner: +Maybe<H.Capability>,lane: U32,group: H.FeatureGroup,
    roles: D.Ty,cod: D.Ty,values: D.Value,outcome: D.Value) -> +Maybe<Episode>:
  grounded(H.route_features(bank,slot,key,target,owner,lane),group,roles,cod,values,outcome,key)

def elaborate(rule: Rule,e: Episode,f: Episode) -> +Maybe<D.DAG>:
  match rule e f:
    case Structural{} Episode{a,b,x,y,k} Episode{_,_,z,w,j}: template(a,b,x,z,y,w,k,j)
    case Increment{} Episode{+a,b,_,_,_} _: integer_candidate(False{},word_width(6n,a,0n),a,b)
    case Sum{} Episode{a,b,_,_,_} _: add_candidate(a,b)
    case Cycle{} Episode{a,b,x,y,k} Episode{_,_,z,w,j}: periodic(a,b,x,z,y,w,k,j)
    case AffineMotion{} Episode{D.THQ{},D.THQ{},x,y,k} Episode{_,_,z,w,j}: motion(as_hq(x),as_hq(z),as_hq(y),as_hq(w))
    case ContextCut{axis} Episode{a,b,x,y,k} Episode{_,_,z,w,j}: context_cut(axis,a,b,x,z,y,w,k,j)
    case Linear{c} Episode{a,+b,x,y,k} _: shifted(word_width(6n,b,0n),a,b,x,y,c)
    case _ _ _: None{}

def checked_graph(r: Result<&2,&2,Unit,D.DAG>) -> +Maybe<D.DAG>:
  match r:
    case Done{g}: Some{g}
    case Fail{_}: None{}

def verified_trial(candidate: +Maybe<D.DAG>,a: Episode,b: Episode) -> +Maybe<D.DAG>:
  match candidate:
    case None{}: None{}
    case Some{+g}: D.branch(+Maybe<D.DAG>,fit(g,a) && fit(g,b),u => checked_graph(D.canonicalize(g)),u => None{})

def width_present(width: +Maybe<Nat>) -> Bool:
  match width:
    case Some{1n+_}: True{}
    case _: False{}

def coefficient_fits(width: +Maybe<Nat>,c: U32) -> Bool:
  match width:
    case Some{1n+k}: U32.is_lt(c,U32.shln(1,1n+k))
    case _: False{}

# Type-directed pruning precedes HQ arithmetic. Coefficients congruent
# modulo a word's width denote the same program; shifted binary addition
# has one inferred intercept and is elaborated once in the grammar batch.
def applicable(rule: Rule,e: Episode) -> Bool:
  match rule e:
    case Structural{} _: True{}
    case AffineMotion{} Episode{D.THQ{},D.THQ{},_,_,_}: True{}
    case ContextCut{_} Episode{D.Prod{D.THQ{},_},_,_,_,_}: True{}
    case Increment{} Episode{w,_,_,_,_}: width_present(word_width(6n,w,0n))
    case Sum{} Episode{D.Prod{+a,b},_,_,_,_}: D.ty_eq(a,b) && width_present(word_width(6n,a,0n))
    case Cycle{} Episode{D.Prod{w,s},b,_,_,_}: D.ty_eq(s,b) && width_present(word_width(4n,w,0n))
    case Linear{+coef} Episode{+a,+b,_,_,_}:
      (D.ty_eq(a,b) || (D.ty_eq(a,D.Prod{b,b}) && U32.is_eq(coef,0))) && coefficient_fits(word_width(6n,b,0n),coef)
    case _ _: False{}

def synthesize(+rule: Rule,+a: Episode,+b: Episode) -> +Maybe<D.DAG>:
  D.branch(+Maybe<D.DAG>,applicable(rule,a),u =>
    D.branch(+Maybe<D.DAG>,compatible(a,b),u => verified_trial(elaborate(rule,a,b),a,b),u => None{}),u => None{})

# The envelope denotes exactly these typed states, each with weight one.
# Its immutable port basis has no grants, supplies, or mutable effects.
# Outside this finite support a forecast is a fallible extrapolation.
type Demonstration is Data:
  Reduction{input: D.Value,output: D.Value}

type Contract is Data:
  Contract{domain: D.Ty, range: D.Ty, points: +List<D.Value>}
  Demonstrated{domain: D.Ty,range: D.Ty,reductions: +List<Demonstration>}
  Conditioned{group: H.FeatureGroup,inner: Contract}

def feature_group(g: H.FeatureGroup) -> Nat:
  match g:
    case H.PredictionEnergy{}: 0n
    case H.ResidualEnergy{}: 1n
    case H.SurpriseDot{}: 2n
    case H.PredictionBinding{}: 3n
    case H.ResidualBinding{}: 4n
    case H.BindingEnergy{}: 5n

def literal_domain(c: Contract) -> Contract:
  match c:
    case Conditioned{_,inner}: inner
    case other: other

def role_domain(c: Contract) -> Bool:
  match c:
    case Contract{D.Prod{D.THQ{},_},_,_}: True{}
    case Demonstrated{D.Prod{D.THQ{},_},_,_}: True{}
    case _: False{}

def inputs(rows: +List<Demonstration>) -> +List<D.Value>:
  match rows:
    case Nil{}: []
    case Con{Reduction{x,_},rest}: x <> inputs(rest)

def support(c: Contract) -> Contract:
  match c:
    case Demonstrated{a,b,rows}: Contract{a,b,inputs(rows)}
    case Conditioned{g,inner}: Conditioned{g,support(inner)}
    case other: other

def tape_rows(fuel: Nat,+a: D.Ty,+b: D.Ty,rows: +List<Demonstration>) -> Bool:
  match fuel rows:
    case _ Nil{}: True{}
    case 0n _: False{}
    case 1n+k Con{Reduction{x,y},rest}: (valid_value(x,a) && valid_value(y,b)) && tape_rows(k,a,b,rest)

# Port six exists only during exhaustive verification of the incumbent's
# ordered demonstration tape. It is absent from every prospective forecast.
def literal_interpreter(a: D.Ty,b: D.Ty) -> D.DAG:
  D.Top0{sig(a,b),D.Input{6n}}

def verification_env(base: D.Env,b: D.Ty,v: D.Value) -> D.Env:
  match base:
    case D.Env{ports,gs}: D.Env{D.Supplied{6n,b,v} <> ports,gs}

def replay_probes(+b: D.Ty,rows: +List<Demonstration>) -> +List<D.Probe>:
  match rows:
    case Nil{}: []
    case Con{Reduction{+x,y},rest}: D.Probe{D.End{},evaluation_fuel(x),verification_env(environment(),b,y),x} <> replay_probes(b,rest)

def demonstration_tape(rows: +List<Demonstration>) -> D.Value:
  match rows:
    case Nil{}: D.VNil{}
    case Con{Reduction{x,y},rest}: D.VCons{D.VPair{x,y},demonstration_tape(rest)}

def tape_description(a: D.Ty,b: D.Ty,+rows: +List<Demonstration>) -> Nat:
  +t = {D.Vec{List.length(&2,Demonstration,rows),D.Prod{a,b}} : D.Ty}
  D.desc_bits(D.Top0{sig(D.TUnit{},t),D.Literal{demonstration_tape(rows)}})

def valid_points(fuel: Nat, +a: D.Ty, xs: +List<D.Value>) -> Bool:
  match fuel xs:
    case _ Nil{}: True{}
    case 0n _: False{}
    case 1n+k Con{x,rest}: valid_value(x,a) && valid_points(k,a,rest)

def contract_ok(c: Contract) -> Bool:
  match c:
    case Demonstrated{+a,+b,Con{x,Con{y,rest}}}:
      (bounded_type(8n,a) && bounded_type(8n,b)) && tape_rows(64n,a,b,x <> y <> rest)
    case Contract{+a,b,Con{x,Con{y,rest}}}:
      (bounded_type(8n,a) && bounded_type(8n,b)) && valid_points(64n,a,x <> y <> rest)
    case Conditioned{_,+inner}: D.branch(Bool,role_domain(inner),u => contract_ok(inner),u => False{})
    case _: False{}

def probes(xs: +List<D.Value>) -> +List<D.Probe>:
  match xs:
    case Nil{}: []
    case Con{+x,rest}: D.Probe{D.End{},evaluation_fuel(x),environment(),x} <> probes(rest)

def fault_same(a: D.Fault,b: D.Fault) -> Bool:
  match a b:
    case D.OutOfFuel{} D.OutOfFuel{}: True{}
    case D.BudgetOverflow{} D.BudgetOverflow{}: True{}
    case D.InvalidGraph{} D.InvalidGraph{}: True{}
    case D.BadArgument{} D.BadArgument{}: True{}
    case D.MissingPort{i} D.MissingPort{j}: Nat.is_eq(i,j)
    case D.Refused{i} D.Refused{j}: Nat.is_eq(i,j)
    case D.Refuted{i} D.Refuted{j}: Nat.is_eq(i,j)
    case D.EqCut{i} D.EqCut{j}: Nat.is_eq(i,j)
    case D.BadParameter{i} D.BadParameter{j}: Nat.is_eq(i,j)
    case D.NoSuccessor{i,e} D.NoSuccessor{j,f}: Nat.is_eq(i,j) && Nat.is_eq(e,f)
    case _ _: False{}

def outcome_same(a: D.EvalResult,b: D.EvalResult, +kind: D.Ty) -> Bool:
  match a b:
    case D.Ok{+v,_} D.Ok{+w,_}: (D.inhabits(v,kind) && D.inhabits(w,kind)) && D.value_same(v,w)
    case D.Cut{e,_} D.Cut{f,_}: fault_same(e,f)
    case _ _: False{}

def run(g: D.DAG,+x: D.Value) -> D.EvalResult:
  D.eval(evaluation_fuel(x),environment(),x,g)

def compare_reductions(rows: +List<Demonstration>,+b: D.Ty,+g: D.DAG,+old: D.DAG) -> Bool:
  match rows:
    case Nil{}: True{}
    case Con{Reduction{+x,y},rest}:
      +e = verification_env(environment(),b,y)
      outcome_same(D.eval(evaluation_fuel(x),e,x,g),D.eval(evaluation_fuel(x),e,x,old),b) && compare_reductions(rest,b,g,old)

def agreement(xs: +List<D.Value>, +kind: D.Ty, +a: D.DAG,+b: D.DAG) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{+x,rest}: outcome_same(run(a,x),run(b,x),kind) && agreement(rest,kind,a,b)

# Velocity and position always cross a seam together. A refused evaluation
# or an unrepresentable endpoint cannot partially update the continuation.
type Boundary is Data:
  Boundary{position: H.HQ,velocity: H.HQ}

type Segment is Data:
  Segment{start: Boundary,acceleration: H.HQ}

def seam(q: H.HQ,p: H.HQ,a: H.HQ,ok: Bool) -> +Maybe<Segment>:
  match ok:
    case True{}: Some{Segment{Boundary{q,p},a}}
    case False{}: None{}

def begin_segment(+q: H.HQ,+p: H.HQ,r: D.EvalResult) -> +Maybe<Segment>:
  match r:
    case D.Ok{D.VHQ{w,x,y,z},_}:
      +a = as_hq(D.VHQ{w,x,y,z})
      seam(q,p,a,H.valid_vector(q) && (H.valid_vector(p) && H.valid_vector(a)))
    case _: None{}

def jet_at(g: D.DAG,b: Boundary) -> +Maybe<Segment>:
  match b:
    case Boundary{q,+p}: begin_segment(q,p,run(g,as_value(p)))

def endpoint(s: Segment,+h: H.Rat) -> Boundary:
  match s:
    case Segment{Boundary{q,+p},+a}:
      half = H.rat_div(H.rat_mul(h,h),H.rat_from_int(False{},2))
      Boundary{H.add(q,H.add(H.scale(h,p),H.scale(half,a))),H.add(p,H.scale(h,a))}

def continue_segment(s: Segment,h: H.Rat,g: D.DAG) -> +Maybe<Segment>:
  jet_at(g,endpoint(s,h))

type Witness is Data:
  Seeking{}
  Seen{argument: D.Value,result: D.Value}
  Unequal{}

def witness(previous: Witness,+arg: D.Value,r: D.EvalResult) -> Witness:
  match previous r:
    case Unequal{} _: Unequal{}
    case Seeking{} D.Ok{y,_}: Seen{arg,y}
    case Seen{+v,+w} D.Ok{y,_}:
      Bool.pick(Witness,Bool.not(D.value_same(v,arg)) && Bool.not(D.value_same(w,y)),Unequal{},Seen{v,w})
    case prev _: prev

def distinct(xs: +List<D.Value>,+g: D.DAG,prev: Witness) -> Bool:
  match xs prev:
    case _ Unequal{}: True{}
    case Nil{} _: False{}
    case Con{+x,rest} w: distinct(rest,g,witness(w,x,run(g,x)))

def uses_argument(g: D.DAG) -> Bool:
  match g:
    case D.Top0{_,D.Wire{}}: True{}
    case D.Top0{_,D.Input{_}}: True{}
    case D.Lift{D.ParamRef{_,_}}: True{}
    case D.Lift{D.ShareDef{body}}: uses_argument(body)
    case D.Lift{D.Bind{_,_,body}}: uses_argument(body)
    case D.Lift{D.Raise{_,_,body}}: uses_argument(body)
    case D.Tensor{_,l,r}: uses_argument(l) || uses_argument(r)
    case D.Compose{_,l,r}: uses_argument(l) || uses_argument(r)
    case D.Stage{_,_,_,body}: uses_argument(body)
    case _: False{}

def reusable(g: D.DAG) -> Bool:
  match g:
    case D.Lift{D.Bind{_,Con{_,_},body}}: uses_argument(body)
    case _: False{}

def signature_ok(r: Result<&2,&2,Unit,D.Built(D.Address)>,+c: Contract) -> Bool:
  match r c:
    case Done{Tuple{D.At{i,h},_}} Contract{a,b,_}:
      D.bits_eq(D.header_put(h,[]),D.header_put(sig(a,b),[]))
    case _ _: False{}

# Positive Elias gamma, including the otherwise overflowing U32 maximum+1.
def sequence_wire(id: U32,tail: D.Bits) -> D.Bits:
  D.gamma_put(D.positive_bits(H.mag_inc(H.mag_word(32n,id))),tail)

def gamma_next(id: U32) -> Nat:
  D.bit_len(sequence_wire(id,[]))

type Record is Data:
  Record{new_d: Nat,new_e: H.Mag,old_d: Nat,old_e: H.Mag,proof_bits: Nat}

type Loss is Data:
  Loss{bytes: Nat,challenger: Nat,incumbent: Nat}

def cost_fields(d: Nat,e: H.Mag,b: Nat,f: H.Mag,tail: D.Bits) -> D.Bits:
  D.nat_put(d,D.gamma_put(D.positive_bits(H.mag_inc(e)),D.nat_put(b,D.gamma_put(D.positive_bits(H.mag_inc(f)),tail))))

type CertReceipt is Data:
  CertReceipt{stage: U32,ticket: U32,support: Contract,costs: Record,loss: Loss,account: U32,debit: Nat}

def support_wire(xs: +List<D.Value>,tail: D.Bits) -> D.Bits:
  match xs:
    case Nil{}: tail
    case Con{x,rest}: D.value_put(x,False{},support_wire(rest,tail))

def remaining_bits(xs: D.Bits) -> D.Bits:
  match xs:
    case Nil{}: []
    case Con{_,rest}: rest

def proof_wire(c: Contract,tail: D.Bits) -> D.Bits:
  match c:
    case Contract{a,b,+xs}: False{} <> D.ty_put(a,D.ty_put(b,D.nat_put(List.length(&2,D.Value,xs),support_wire(xs,tail))))
    case Demonstrated{a,b,+rows}: False{} <> D.ty_put(a,D.ty_put(b,D.nat_put(List.length(&2,Demonstration,rows),support_wire(inputs(rows),tail))))
    case Conditioned{group,inner}: True{} <> D.nat_put(feature_group(group),remaining_bits(proof_wire(inner,tail)))

def field_bits(n: Nat,+word: U32,tail: D.Bits) -> D.Bits:
  match n:
    case 0n: tail
    case 1n+k: field_bits(k,U32.shr(word),U32.is_ne(U32.and(word,1),0) <> tail)

# The bid and proof length are reconstructed from these fields. Elias
# sequence fields use the mathematical successor even at U32 maximum.
def receipt_wire(r: CertReceipt) -> D.Bits:
  match r:
    case CertReceipt{s,t,c,Record{d,e,b,f,_},Loss{n,l,o},slot,_}:
      scores = field_bits(17n,U32.from_nat(n),field_bits(17n,U32.from_nat(l),field_bits(17n,U32.from_nat(o),field_bits(6n,slot,[]))))
      sequence_wire(s,sequence_wire(t,proof_wire(c,cost_fields(d,e,b,f,scores))))

# The three score fields and the slot have fixed widths. Size the same
# wire emitted for a paid receipt before its loss and slot are filled in.
def record(a: Result<&2,&2,D.Fault,H.Mag>,b: Result<&2,&2,D.Fault,H.Mag>,+da: Nat,+db: Nat,c: Contract,s: U32,id: U32) -> +Maybe<Record>:
  match a b:
    case Done{+x} Done{+y}:
      proof = receipt_wire(CertReceipt{s,id,c,Record{da,x,db,y,0n},Loss{0n,0n,0n},0,0n})
      Some{Record{da,x,db,y,D.bit_len(proof)}}
    case _ _: None{}

def billed(+ps: +List<D.Probe>,+g: D.DAG,+old: D.DAG,c: Contract,s: U32,id: U32,dependency: Nat) -> +Maybe<Record>:
  record(D.energy_bill(g,ps),D.energy_bill(old,ps),D.desc_bits(g),Nat.add(D.desc_bits(old),dependency),c,s,id)

def price_contract(inner: Contract,c: Contract,g: D.DAG,old: D.DAG,s: U32,id: U32) -> +Maybe<Record>:
  match inner:
    case Contract{_,_,xs}: billed(probes(xs),g,old,c,s,id,0n)
    case Demonstrated{a,+b,+rows}: billed(replay_probes(b,rows),g,old,c,s,id,tape_description(a,b,rows))
    case _: None{}

def bill(+c: Contract,g: D.DAG,old: D.DAG,stage: U32,ticket: U32) -> +Maybe<Record>:
  price_contract(literal_domain(c),c,g,old,stage,ticket)

def magnitude(n: Nat) -> H.Mag:
  H.mag_dec(D.positive_mag(D.operand(n)))

def less(+a: H.Mag,+b: H.Mag) -> Bool:
  (H.mag_valid(256n,a) && H.mag_valid(256n,b)) && Cmp.is_lt(H.mag_cmp(a,b))

def improves(r: +Maybe<Record>,nl: Nat,ol: Nat) -> Bool:
  match r:
    case None{}: False{}
    case Some{Record{d,e,b,f,p}}:
      new_bill = H.mag_plus(H.mag_plus(e,magnitude(d)),H.mag_plus(magnitude(p),magnitude(nl)))
      old_bill = H.mag_plus(H.mag_plus(f,magnitude(b)),magnitude(ol))
      less(new_bill,old_bill)

def future_improves(r: +Maybe<Record>,l: Loss) -> Bool:
  match l:
    case Loss{n,a,b}: improves(r,a,b)

def significant(stage: U32,ticket: U32,l: Loss) -> Bool:
  match l:
    case Loss{+n,+a,+b}:
      +limit = Nat.mul(16n,n)
      valid = (Nat.is_le(n,4096n) && Nat.is_le(a,limit)) && Nat.is_le(b,limit)
      threshold = Nat.add(80n,Nat.add(gamma_next(stage),gamma_next(ticket)))
      valid && Nat.is_gt(Nat.sub(Nat.mul(8n,n),a),threshold)

type Frozen is Data:
  Frozen{stage: U32,ticket: U32,contract: Contract,challenger: D.DAG,incumbent: D.DAG}

type RejectReason is Data:
  BadShape{}
  BadContract{}
  BadTyping{}
  Disagreement{}
  NoReuse{}
  Inflation{}
  PredictiveLoss{}
  UniformThreshold{}
  DebitDenied{}
  StaleOffer{}
  TraceMismatch{}

type Verdict is Data:
  Deny{reason: RejectReason}
  Pass{}

def guard(ok: Bool,reason: RejectReason,next: Unit -> Verdict) -> Verdict:
  match ok:
    case False{}: Deny{reason}
    case True{}: next(Unit{})

def canonical(r: Result<&2,&2,Unit,D.DAG>,g: D.DAG) -> Bool:
  match r:
    case Fail{_}: False{}
    case Done{c}: D.bits_eq(D.meaningful(c),D.meaningful(g))

def prediction_ports(g: D.DAG) -> Bool:
  match g:
    case D.Top0{_,D.Input{+id}}: (Nat.is_lt(id,6n) || Nat.is_eq(id,7n))
    case D.Bot{_,D.Refutation{+id,_}}: (Nat.is_lt(id,6n) || Nat.is_eq(id,7n))
    case D.Compose{_,l,r}: prediction_ports(l) && prediction_ports(r)
    case D.Tensor{_,l,r}: prediction_ports(l) && prediction_ports(r)
    case D.Lift{D.Raise{_,_,body}}: prediction_ports(body)
    case D.Lift{D.Bind{_,_,body}}: prediction_ports(body)
    case D.Lift{D.ShareDef{body}}: prediction_ports(body)
    case D.Stage{_,_,_,body}: prediction_ports(body)
    case _: True{}

def source_contract(c: Contract,old: D.DAG) -> Bool:
  match c:
    case Demonstrated{a,b,_}: D.bits_eq(D.meaningful(old),D.meaningful(literal_interpreter(a,b)))
    case _: True{}

def type_check(+c: Contract,+g: D.DAG,+old: D.DAG) -> Bool:
  +decl = literal_domain(support(c))
  ((prediction_ports(g) && source_contract(literal_domain(c),old)) && (canonical(D.canonicalize(g),g) && Nat.is_gt(D.desc_bits(old),0n))) &&
    (signature_ok(D.intern(g),decl) && signature_ok(D.intern(old),decl))

def compare_contract(c: Contract,g: D.DAG,old: D.DAG) -> Bool:
  match c:
    case Contract{_,b,xs}: agreement(xs,b,g,old)
    case Demonstrated{_,b,rows}: compare_reductions(rows,b,g,old)
    case Conditioned{_,inner}: compare_contract(inner,g,old)

def examples(c: Contract,g: D.DAG) -> Bool:
  match c:
    case Contract{_,_,xs}: distinct(xs,g,Seeking{})
    case Demonstrated{_,_,rows}: distinct(inputs(rows),g,Seeking{})
    case Conditioned{_,inner}: examples(inner,g)

def gates(shape: Bool,contract: Bool,typing: Bool,agrees: Bool,reuse: Bool,strict: Bool,prospective: Bool,noise: Bool) -> Verdict:
  guard(shape,BadShape{},u => guard(contract,BadContract{},u => guard(typing,BadTyping{},u =>
    guard(agrees,Disagreement{},u => guard(reuse,NoReuse{},u => guard(strict,Inflation{},u =>
      guard(prospective,PredictiveLoss{},u => guard(noise,UniformThreshold{},u => Pass{}))))))))

type Obligations is Data:
  Obligations{lift: Bool,domain: Bool,typed: Bool,equal: Bool,instantiated: Bool,cheaper: Bool,predictive: Bool,uniform: Bool}

def judge(o: Obligations) -> Verdict:
  match o:
    case Obligations{a,b,c,d,e,f,g,h}: gates(a,b,c,d,e,f,g,h)

def assess(s: U32,t: U32,+c: Contract,+g: D.DAG,+old: D.DAG,+l: Loss,+r: +Maybe<Record>) -> Obligations:
  Obligations{reusable(g),True{},type_check(c,g,old),compare_contract(c,g,old),examples(c,g),improves(r,0n,0n),future_improves(r,l),significant(s,t,l)}

def invalid_domain(shape: Bool) -> Obligations:
  Obligations{shape,False{},False{},False{},False{},False{},False{},False{}}

def bounded_checks(ok: Bool,+s: U32,+t: U32,+c: Contract,+g: D.DAG,+old: D.DAG,l: Loss) -> Obligations:
  match ok:
    case True{}: assess(s,t,c,g,old,l,bill(c,g,old,s,t))
    case False{}: invalid_domain(reusable(g))

def checks(f: Frozen,l: Loss) -> Obligations:
  match f:
    case Frozen{s,t,+c,g,old}: bounded_checks(contract_ok(c),s,t,c,g,old,l)

def screen(f: Frozen,l: Loss) -> Verdict:
  judge(checks(f,l))

# The two observed ordinal representatives are shared by both programs.
# Only equality is applied to raw symbols. A Word(8) stores opaque identity.
type Alphabet is Data:
  Fresh{}
  First{zero: U32}
  Ordered{zero: U32,one: U32}

def learn_symbol(a: Alphabet,+b: U32) -> Alphabet:
  match a:
    case Fresh{}: First{b}
    case First{+z}: Bool.pick(Alphabet,U32.is_eq(z,b),First{z},Ordered{z,b})
    case m: m

def symbol(a: Alphabet,b: Bool) -> +Maybe<U32>:
  match a b:
    case Ordered{z,o} True{}: Some{o}
    case Ordered{z,o} False{}: Some{z}
    case First{z} False{}: Some{z}
    case _ _: None{}

def bit_of(a: Alphabet,+x: U32) -> +Maybe<Bool>:
  match a:
    case Ordered{z,o}: Bool.pick(+Maybe<Bool>,U32.is_eq(z,x),Some{False{}},Bool.pick(+Maybe<Bool>,U32.is_eq(o,x),Some{True{}},None{}))
    case First{z}: Bool.pick(+Maybe<Bool>,U32.is_eq(z,x),Some{False{}},None{})
    case Fresh{}: None{}

def pack_symbols(xs: D.Bits,+a: Alphabet,tail: +List<U32>) -> +List<U32>:
  match xs:
    case Nil{}: tail
    case Con{b,rest}: Maybe.default(&2,U32,symbol(a,b),256) <> pack_symbols(rest,a,tail)

def emit(v: D.Value,+a: Alphabet,tail: +List<U32>) -> +List<U32>:
  match v:
    case D.VUnit{}: tail
    case D.VByte{b}: U32.from_nat(Word.to_nat(8n,b)) <> tail
    case D.VBool{b}: Maybe.default(&2,U32,symbol(a,b),256) <> tail
    case D.VPair{x,y}: emit(x,a,emit(y,a,tail))
    case D.VHQ{w,x,y,z}: pack_symbols(D.value_put(D.VHQ{w,x,y,z},False{},[]),a,tail)
    case _: []

type Decoding is Data:
  Await{}
  Broken{}
  Parsed{v: D.Value,rest: +List<U32>}

def boolean(b: +Maybe<Bool>,xs: +List<U32>) -> Decoding:
  match b:
    case None{}: Broken{}
    case Some{x}: Parsed{D.VBool{x},xs}

def ended_hq(r: D.Read<D.Value>,rest: +List<U32>,more: Unit -> Decoding) -> Decoding:
  match r:
    case D.Got{v,Nil{}}: Parsed{v,rest}
    case _: more(Unit{})

def with_bit(b: +Maybe<Bool>,next: Bool -> Decoding) -> Decoding:
  match b:
    case None{}: Broken{}
    case Some{x}: next(x)

def hq_prefix(+rev: D.Bits,rest: +List<U32>,more: D.Bits -> Decoding) -> Decoding:
  ended_hq(D.value_read(D.THQ{},D.Single{},List.reverse(&2,Bool,rev)),rest,u => more(rev))

def read_hq(xs: +List<U32>,+a: Alphabet,rev: D.Bits) -> Decoding:
  match xs:
    case Nil{}: Await{}
    case Con{b,+rest}:
      with_bit(bit_of(a,b),x =>
        hq_prefix(x <> rev,rest,bits => read_hq(rest,a,bits)))

def attach_value(x: D.Value,r: Decoding) -> Decoding:
  match r:
    case Parsed{y,tail}: Parsed{D.VPair{x,y},tail}
    case s: s

def second(l: Decoding,k: +List<U32> -> Decoding) -> Decoding:
  match l:
    case Parsed{x,tail}: attach_value(x,k(tail))
    case s: s

def parse_value(depth: Nat,t: D.Ty,+a: Alphabet,+xs: +List<U32>) -> Decoding:
  match depth t xs:
    case 0n _ _: Broken{}
    case 1n+k D.TUnit{} bytes: Parsed{D.VUnit{},bytes}
    case 1n+k D.TByte{} Con{b,tail}: Parsed{byte_value(b),tail}
    case 1n+k D.TBool{} Con{b,tail}: boolean(bit_of(a,b),tail)
    case 1n++k D.Prod{l,r} bytes: second(parse_value(k,l,a,bytes),tail => parse_value(k,r,a,tail))
    case 1n+k D.THQ{} bytes: read_hq(bytes,a,[])
    case _ _ _: Await{}

def predicted(r: D.EvalResult,a: Alphabet) -> +List<U32>:
  match r:
    case D.Ok{v,_}: emit(v,a,[])
    case _: []

def head(xs: +List<U32>) -> +Maybe<U32>:
  match xs:
    case Con{b,_}: Some{b}
    case Nil{}: None{}

def remaining(xs: +List<U32>) -> +List<U32>:
  match xs:
    case Con{_,tail}: tail
    case Nil{}: []

def forecast(next: +Maybe<U32>) -> E.Forecast:
  match next:
    case Some{b}: E.make_sparse_forecast(1,[E.Vote{b,255}])
    case None{}: E.uniform_forecast()

type Phase is Data:
  Capture{}
  Respond{input: Roles,new_bytes: +List<U32>,old_bytes: +List<U32>}

type Frame is Data:
  Frame{phase: Phase,buffer: +List<U32>,size: Nat}

def empty_frame() -> Frame:
  Frame{Capture{},[],0n}

type Contact is Data:
  Contact{next: Frame,episode: +Maybe<Episode>}

def payload_type(t: D.Ty) -> D.Ty:
  match t:
    case D.Prod{D.THQ{},roles}: roles
    case _: D.TUnit{}

def target_type(c: Contract,p: Phase) -> D.Ty:
  match c p:
    case Conditioned{_,inner} Capture{}: payload_type(target_type(inner,Capture{}))
    case Conditioned{_,inner} phase: target_type(inner,phase)
    case Contract{a,_,_} Capture{}: a
    case Contract{_,b,_} Respond{_,_,_}: b
    case Demonstrated{a,_,_} Capture{}: a
    case Demonstrated{_,b,_} Respond{_,_,_}: b

def consume_prediction(p: Phase) -> Phase:
  match p:
    case Capture{}: Capture{}
    case Respond{x,a,b}: Respond{x,remaining(a),remaining(b)}

def Index() -> Data:
  Result<&2,&2,Unit,D.Built(D.Address)>

type Executables is Data:
  Executables{new: Index,old: Index}

def prepare(f: Frozen) -> Executables:
  match f:
    case Frozen{_,_,_,g,old}: Executables{D.intern(g),D.intern(old)}

def indexed(i: Index,arg: +Maybe<D.Value>) -> D.EvalResult:
  match arg:
    case None{}: D.Cut{D.BadArgument{},0n}
    case Some{+x}: D.settle(D.eval_index(i,evaluation_fuel(x),environment(),x,D.LeftFirst{}))

def streams(pair: +Maybe<Executables>,+alpha: Alphabet,+roles: Roles) -> Phase:
  match pair:
    case None{}: Respond{roles,[],[]}
    case Some{Executables{g,old}}:
      +x = read_roles(roles)
      Respond{roles,predicted(indexed(g,x),alpha),predicted(indexed(old,x),alpha)}

def opened(held: +Maybe<Roles>,graphs: +Maybe<Executables>,alpha: Alphabet) -> Contact:
  match held:
    case None{}: Contact{empty_frame(),None{}}
    case Some{r}: Contact{Frame{streams(graphs,alpha,r),[],0n},None{}}

def observed(arg: +Maybe<D.Value>,a: D.Ty,b: D.Ty,y: D.Value) -> Contact:
  match arg:
    case None{}: Contact{empty_frame(),None{}}
    case Some{x}: Contact{empty_frame(),Some{Episode{a,b,x,y,H.hq_one()}}}

# The observation frame's anonymous excitation map stores ordinals only.
# Its seed is the existing alphabet commitment. The released protected
# role bytes stay in Roles, separate from these ambient coordinates.
type Excitation is Data:
  Excitation{ordinals: H.Pool<U32>,next: U32,rates: H.Ambient,active: H.HQ}

def seed(alpha: Alphabet) -> Excitation:
  match alpha:
    case Fresh{}: Excitation{H.Unused{},0,H.idle_rates(),H.hq_zero()}
    case First{z}: Excitation{H.put(~U32,H.path_bits(8n,z),H.Unused{},0),1,H.idle_rates(),H.hq_zero()}
    case Ordered{z,o}:
      ordinals = H.put(~U32,H.path_bits(8n,o),H.put(~U32,H.path_bits(8n,z),H.Unused{},0),1)
      Excitation{ordinals,2,H.idle_rates(),H.hq_zero()}

def excite(i: U32,map: H.Pool<U32>,n: U32,r: H.Ambient,active: H.HQ) -> Excitation:
  q = H.unit_key_from_z(H.rat_from_int(False{},U32.add(i,1)),H.rat_zero(),H.rat_zero())
  Excitation{map,n,H.rate_states(H.advance_rates(r,H.hq_one(),q,True{})),active}

def excitation(id: +Maybe<U32>,path: H.Path,+map: H.Pool<U32>,+n: U32,r: H.Ambient,active: H.HQ) -> Excitation:
  match id:
    case Some{i}: excite(i,map,n,r,active)
    case None{}: excite(n,H.put(~U32,path,map,n),U32.add(n,1),r,active)

def role_contact(+byte: U32,s: Excitation) -> Excitation:
  match s:
    case Excitation{+map,+n,r,q}:
      +path = H.path_bits(8n,byte)
      +found = H.lookup(~U32,path,map)
      i = Maybe.default(&2,U32,found,n)
      active = H.unit_key_from_z(H.rat_from_int(False{},U32.add(i,1)),H.rat_zero(),H.rat_zero())
      excitation(found,path,map,n,r,active)

def frame_excitation(xs: +List<U32>,s: Excitation) -> Excitation:
  match xs:
    case Nil{}: s
    case Con{x,rest}: frame_excitation(rest,role_contact(x,s))

def context_features(s: Excitation) -> Result<&2,&2,H.Cut,H.Features>:
  match s:
    case Excitation{_,_,+r,+active}: H.feature_result(Done{H.Readout{r,H.residual_rates(r,active),active}})

def context_roles(f: Result<&2,&2,H.Cut,H.Features>,group: H.FeatureGroup,x: D.Value) -> +Maybe<Roles>:
  match f:
    case Fail{_}: None{}
    case Done{features}: bind_roles(H.hq_one(),D.VPair{as_value(H.feature_vector(group,features)),x})

def position(c: Contract,x: D.Value,a: Alphabet,bytes: +List<U32>) -> +Maybe<Roles>:
  match c:
    case Conditioned{group,_}:
      context_roles(context_features(frame_excitation(List.reverse(&2,U32,bytes),seed(a))),group,x)
    case _: bind_roles(H.hq_one(),x)

def finish_episode(c: Contract,x: Roles,y: D.Value) -> Contact:
  match c:
    case Contract{a,b,_}: observed(read_roles(x),a,b,y)
    case Demonstrated{a,b,_}: observed(read_roles(x),a,b,y)
    case Conditioned{_,inner}: finish_episode(inner,x,y)

def contact(r: Decoding,p: Phase,c: Contract,+alpha: Alphabet,graphs: +Maybe<Executables>,bytes: +List<U32>,size: Nat) -> Contact:
  match r p:
    case Parsed{x,Nil{}} Capture{}: opened(position(c,x,alpha,bytes),graphs,alpha)
    case Parsed{y,Nil{}} Respond{x,_,_}: finish_episode(c,x,y)
    case Await{} phase: Contact{Frame{consume_prediction(phase),bytes,size},None{}}
    case _ _: Contact{empty_frame(),None{}}

def reveal(f: Frame,+c: Contract,+alpha: Alphabet,graphs: +Maybe<Executables>,+byte: U32) -> Contact:
  match f:
    case Frame{+p,tail,+n}:
      +bytes = {byte <> tail : +List<U32>}
      D.branch(Contact,Nat.is_lt(n,256n) && U32.is_lt(byte,256),u =>
        contact(parse_value(8n,target_type(c,p),alpha,List.reverse(&2,U32,bytes)),p,c,alpha,graphs,bytes,1n+n),
        u => Contact{empty_frame(),None{}})

def commitments(f: Frame) -> E.Forecast & E.Forecast:
  match f:
    case Frame{Capture{},_,_}: (E.uniform_forecast(),E.uniform_forecast())
    case Frame{Respond{_,a,b},_,_}: (forecast(head(a)),forecast(head(b)))

def charged_loss(l: Loss,offers: E.Forecast & E.Forecast,+byte: U32) -> Loss:
  match l offers:
    case Loss{n,a,b} Tuple{challenger,incumbent}:
      x = U32.to_nat(E.shannon_len(E.count_at(challenger,byte)))
      y = U32.to_nat(E.shannon_len(E.count_at(incumbent,byte)))
      Loss{1n+n,Nat.add(a,x),Nat.add(b,y)}

def charge(l: Loss,f: Frame,byte: U32) -> Loss:
  charged_loss(l,commitments(f),byte)

def declared(f: Frozen) -> Contract:
  match f:
    case Frozen{_,_,c,_,_}: c

# Replay derives every score from the frozen programs and earlier bytes.
# No externally supplied frequency, loss total, comparator, or future role
# assignment is an input to admission.
def next_frame(c: Contact) -> Frame:
  match c:
    case Contact{f,_}: f

def score(fuel: Nat,xs: +List<U32>,+c: Contract,+programs: Executables,+alphabet: Alphabet,+frame: Frame,l: Loss) -> +Maybe<Loss>:
  match fuel xs:
    case _ Nil{}: Some{l}
    case 0n _: None{}
    case 1n+k Con{+x,rest}:
      D.branch(+Maybe<Loss>,U32.is_lt(x,256),u =>
        score(k,rest,c,programs,alphabet,next_frame(reveal(frame,c,alphabet,Some{programs},x)),charge(l,frame,x)),u => None{})


type Market is Data:
  Market{stage: U32,slot: U32,domain: Contract,program: D.DAG,capital: E.EconomyState}

type Trial is Data:
  Trial{origin: Market,ticket: U32,alphabet: Alphabet,graph: D.DAG,reveals: +List<U32>}

def frozen(t: Trial) -> Frozen:
  match t:
    case Trial{Market{s,_,c,old,_},id,_,g,_}: Frozen{s,id,c,g,old}

def reversed_window(fuel: Nat,xs: +List<U32>,acc: +List<U32>) -> +Maybe<+List<U32>>:
  match fuel xs:
    case _ Nil{}: Some{acc}
    case 0n _: None{}
    case 1n+k Con{x,rest}: reversed_window(k,rest,x <> acc)

def replay(xs: +Maybe<+List<U32>>,+f: Frozen,a: Alphabet) -> +Maybe<Loss>:
  match xs:
    case None{}: None{}
    case Some{tape}: score(4096n,tape,declared(f),prepare(f),a,empty_frame(),Loss{0n,0n,0n})

def measured(t: Trial) -> +Maybe<Loss>:
  match t:
    case Trial{s,id,+a,g,xs}: replay(reversed_window(4096n,xs,[]),frozen(Trial{s,id,a,g,[]}),a)

type Admission is Data:
  Admitted{market: Market,receipt: CertReceipt}
  Rejected{market: Market,reason: RejectReason}

def original(t: Trial) -> Market:
  match t:
    case Trial{s,_,_,_,_}: s

def funds(m: Market) -> E.EconomyState:
  match m:
    case Market{_,_,_,_,e}: e

def exact_debit(before: E.EconomyState,after: E.EconomyState,+id: U32,+amount: Nat) -> Bool:
  match before after:
    case E.EconomyState{_,+t,_,a,_,_,_} E.EconomyState{_,u,_,b,_,_,E.Endowed{}}:
      ((U32.is_lt(id,64) && Nat.is_gt(amount,0n)) && (Nat.is_ge(t,amount) && Nat.is_eq(Nat.sub(t,amount),u))) &&
        (Nat.is_eq(E.lookup_balance(64n,a,id),0n) && Nat.is_eq(E.lookup_balance(64n,b,id),amount))
    case _ _: False{}

def install(paid: Bool,old: Market,replacement: Market,r: CertReceipt) -> Admission:
  match paid:
    case False{}: Rejected{old,DebitDenied{}}
    case True{}: Admitted{replacement,r}

def buy(+m: Market,id: U32,g: D.DAG,l: Loss,+r: Record,+fee: Nat) -> Admission:
  match m:
    case Market{+s,+slot,+c,_,+e}:
      +after = E.endow_specialist(e,slot,fee)
      ok = exact_debit(e,after,slot,fee)
      install(ok,m,Market{s,U32.add(slot,1),support(c),g,after},CertReceipt{s,id,support(c),r,l,slot,fee})

def purchase(r: +Maybe<Record>,s: Market,id: U32,g: D.DAG,l: Loss) -> Admission:
  match r:
    case None{}: Rejected{s,Inflation{}}
    case Some{Record{+d,e,b,f,+p}}: buy(s,id,g,l,Record{d,e,b,f,p},Nat.add(d,p))

def same_points(a: +List<D.Value>,b: +List<D.Value>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{x,t} Con{y,u}: D.value_same(x,y) && same_points(t,u)
    case _ _: False{}

def same_reductions(a: +List<Demonstration>,b: +List<Demonstration>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{Reduction{x,y},t} Con{Reduction{z,w},u}: (D.value_same(x,z) && D.value_same(y,w)) && same_reductions(t,u)
    case _ _: False{}

def same_domain(a: Contract,b: Contract) -> Bool:
  match a b:
    case Contract{x,y,p} Contract{z,w,q}: (D.ty_eq(x,z) && D.ty_eq(y,w)) && same_points(p,q)
    case Demonstrated{x,y,p} Demonstrated{z,w,q}: (D.ty_eq(x,z) && D.ty_eq(y,w)) && same_reductions(p,q)
    case Conditioned{g,p} Conditioned{h,q}: Nat.is_eq(feature_group(g),feature_group(h)) && same_domain(p,q)
    case _ _: False{}

def current(origin: Market,live: Market) -> Bool:
  match origin live:
    case Market{s,i,c,g,_} Market{t,j,d,h,_}:
      (U32.is_eq(s,t) && U32.is_eq(i,j)) && (same_domain(c,d) && D.bits_eq(D.meaningful(g),D.meaningful(h)))

def authorized(ok: Bool,v: Verdict) -> Verdict:
  match ok:
    case True{}: v
    case False{}: Deny{StaleOffer{}}

def publish(v: Verdict,t: Trial,l: Loss,live: Market) -> Admission:
  match v t:
    case Deny{reason} _: Rejected{live,reason}
    case Pass{} Trial{Market{+s,slot,+c,+old,e},+id,_,+g,_}:
      purchase(bill(c,g,old,s,id),live,id,g,l)

type Certification is Data:
  BadWindow{}
  Reviewed{loss: Loss,verdict: Verdict}

def review(l: +Maybe<Loss>,f: Frozen) -> Certification:
  match l:
    case None{}: BadWindow{}
    case Some{+loss}: Reviewed{loss,screen(f,loss)}

def certify(+t: Trial) -> Certification:
  review(measured(t),frozen(t))

def finish(v: Certification,+t: Trial,+live: Market) -> Admission:
  match v:
    case BadWindow{}: Rejected{live,UniformThreshold{}}
    case Reviewed{loss,decision}: publish(authorized(current(original(t),live),decision),t,loss,live)

def admit(live: Market,+t: Trial) -> Admission:
  finish(certify(t),t,live)

type Search is Data:
  Search{previous: +Maybe<Episode>,anchor: +Maybe<Episode>,phase: U32,best: +Maybe<D.DAG>}

type Validation is Data:
  Validation{trial: Trial,compiled: Executables,frame: Frame,score: Loss}

def begin_validation(+t: Trial) -> Validation:
  Validation{t,prepare(frozen(t)),empty_frame(),Loss{0n,0n,0n}}

type Scope is Data:
  InputContact{}
  OnDeclaredSupport{}
  FallibleExtrapolation{}

def member(xs: +List<D.Value>,+x: D.Value) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{y,rest}: D.branch(Bool,D.value_same(x,y),u => True{},u => member(rest,x))

def recorded(rows: +List<Demonstration>,+x: D.Value) -> Bool:
  match rows:
    case Nil{}: False{}
    case Con{Reduction{y,_},rest}: D.branch(Bool,D.value_same(x,y),u => True{},u => recorded(rest,x))

def in_contract(c: Contract,+x: D.Value) -> Bool:
  match c:
    case Contract{a,_,points}: valid_value(x,a) && member(points,x)
    case Demonstrated{a,_,rows}: valid_value(x,a) && recorded(rows,x)
    case Conditioned{_,inner}: in_contract(inner,x)

def scope(c: Contract,x: +Maybe<D.Value>) -> Scope:
  match x:
    case None{}: FallibleExtrapolation{}
    case Some{v}: Bool.pick(Scope,in_contract(c,v),OnDeclaredSupport{},FallibleExtrapolation{})

def frame_scope(c: Contract,f: Frame) -> Scope:
  match f:
    case Frame{Capture{},_,_}: InputContact{}
    case Frame{Respond{r,_,_},_,_}: scope(c,read_roles(r))

type ForecastCommitment is Data:
  ForecastCommitment{scope: Scope,challenger: E.Forecast,incumbent: E.Forecast}

def labeled_forecasts(s: Scope,offers: E.Forecast & E.Forecast) -> ForecastCommitment:
  (new,old) = offers
  ForecastCommitment{s,new,old}

def trial_forecasts(v: Validation) -> ForecastCommitment:
  match v:
    case Validation{t,_,+f,_}:
      labeled_forecasts(frame_scope(declared(frozen(t)),f),commitments(f))

type Prediction is Data:
  Prediction{scope: Scope,outcome: D.EvalResult}

def predict_specialist(m: Market,key: H.HQ,x: D.Value) -> Prediction:
  match m:
    case Market{_,_,c,g,_}:
      +arg = ground(key,x)
      Prediction{scope(c,arg),apply_read(g,arg)}

type Pending is Data:
  Vacant{}
  Aligning{remaining: Nat,trial: Trial}
  Validating{remaining: Nat,validation: Validation}

type Learner is Data:
  Learner{market: Market,next_ticket: U32,alphabet: Alphabet,reader: Frame,search: Search,pending: Pending,last: +Maybe<Admission>}

def initial(m: Market) -> Learner:
  Learner{m,0,Fresh{},empty_frame(),Search{None{},None{},0,None{}},Vacant{},None{}}

def cold(stage: U32,+dom: D.Ty,+cod: D.Ty,e: E.EconomyState) -> Learner:
  initial(Market{stage,0,Demonstrated{dom,cod,[]},literal_interpreter(dom,cod),e})

def extend_support(c: Contract,e: +Maybe<Episode>) -> Contract:
  match c e:
    case Demonstrated{+a,+b,+rows} Some{Episode{u,v,x,y,k}}:
      ok = (D.ty_eq(a,u) && D.ty_eq(b,v)) && Nat.is_lt(List.length(&2,Demonstration,rows),64n)
      Demonstrated{a,b,Bool.pick(+List<Demonstration>,ok,Reduction{x,y} <> rows,rows)}
    case Conditioned{group,inner} episode: Conditioned{group,extend_support(inner,episode)}
    case other _: other

def add_observation(m: Market,e: +Maybe<Episode>) -> Market:
  match m:
    case Market{s,id,c,old,capital}: Market{s,id,extend_support(c,e),old,capital}

def cheaper(a: +Maybe<D.DAG>,b: +Maybe<D.DAG>) -> +Maybe<D.DAG>:
  match a b:
    case None{} h: h
    case h None{}: h
    case Some{+x} Some{+y}: Bool.pick(+Maybe<D.DAG>,Nat.is_lt(D.desc_bits(y),D.desc_bits(x)),Some{y},Some{x})

def rule(phase: U32) -> Rule:
  match phase:
    case 0: Structural{}
    case 1: Increment{}
    case 2: Sum{}
    case 3: Cycle{}
    case 4: AffineMotion{}
    case 5: ContextCut{D.W{}}
    case 6: ContextCut{D.X{}}
    case 7: ContextCut{D.Y{}}
    case 8: ContextCut{D.Z{}}
    case p: Linear{U32.sub(p,9)}

def changed(fresh: +Maybe<Episode>,old: +Maybe<Episode>) -> +Maybe<Episode>:
  match fresh:
    case Some{e}: Some{e}
    case None{}: old

def market_domain(m: Market) -> Contract:
  match m:
    case Market{_,_,c,_,_}: c

def resulting(a: Admission) -> Market:
  match a:
    case Admitted{m,_}: m
    case Rejected{m,_}: m

def aligned(frame: Frame) -> Bool:
  match frame:
    case Frame{Capture{},Nil{},0n}: True{}
    case _: False{}

def await_frame(ready: Bool,count: Nat,t: Trial) -> Pending:
  match ready count:
    case True{} _: Validating{64n,begin_validation(t)}
    case False{} 0n: Vacant{}
    case False{} n: Aligning{n,t}

def start(g: +Maybe<D.DAG>,m: Market,id: U32,a: Alphabet,f: Frame) -> Pending:
  match g:
    case None{}: Vacant{}
    case Some{h}: await_frame(aligned(f),256n,Trial{m,id,a,h,[]})

def schedule(done: Bool,+m: Market,+next: U32,+a: Alphabet,+f: Frame,+prev: +Maybe<Episode>,+anchor: +Maybe<Episode>,
    phase: U32,+best: +Maybe<D.DAG>,fresh: +Maybe<Episode>) -> Learner:
  match done:
    case False{}: Learner{m,next,a,f,Search{prev,anchor,U32.add(phase,1),best},Vacant{},None{}}
    case True{}:
      # The entire grammar batch shares its two training episodes. Only
      # the shortest fitting graph is frozen, before any validation byte.
      Learner{m,next,a,f,Search{anchor,changed(fresh,anchor),0,None{}},start(best,m,U32.sub(next,1),a,f),None{}}

def enumerate(+m: Market,+id: U32,+a: Alphabet,+f: Frame,s: Search,+fresh: +Maybe<Episode>) -> Learner:
  match id s:
    case 4294967295 z: Learner{m,id,a,f,z,Vacant{},None{}}
    case i Search{None{},anchor,_,_}: Learner{m,i,a,f,Search{changed(fresh,anchor),None{},0,None{}},Vacant{},None{}}
    case i Search{Some{e},None{},_,_}: Learner{m,i,a,f,Search{Some{e},fresh,0,None{}},Vacant{},None{}}
    case i Search{Some{+e},Some{+b},+p,best}:
      candidate = synthesize(rule(p),e,b)
      schedule(U32.is_eq(p,72),m,U32.add(i,1),a,f,Some{e},Some{b},p,cheaper(best,candidate),fresh)

def append_byte(t: Trial,x: U32) -> Trial:
  match t:
    case Trial{s,id,a,g,xs}: Trial{s,id,a,g,x <> xs}

def trial_alphabet(t: Trial) -> Alphabet:
  match t:
    case Trial{_,_,a,_,_}: a

def validate_byte(v: Validation,+b: U32) -> Validation:
  match v:
    case Validation{+t,+programs,+f,l}:
      next = next_frame(reveal(f,declared(frozen(t)),trial_alphabet(t),Some{programs},b))
      Validation{append_byte(t,b),programs,next,charge(l,f,b)}

def same_loss(a: Loss,b: Loss) -> Bool:
  match a b:
    case Loss{n,x,y} Loss{m,u,v}: Nat.is_eq(n,m) && (Nat.is_eq(x,u) && Nat.is_eq(y,v))

def audited(+a: Admission,l: Loss,live: Market) -> Admission:
  match a:
    case Admitted{_,CertReceipt{_,_,_,_,observed,_,_}}: Bool.pick(Admission,same_loss(l,observed),a,Rejected{live,TraceMismatch{}})
    case r: r

def settle_validation(v: Validation,+live: Market) -> Admission:
  match v:
    case Validation{t,_,_,l}: audited(admit(live,t),l,live)

def completed(+result: Admission,id: U32,a: Alphabet,f: Frame,search: Search) -> Learner:
  Learner{resulting(result),id,a,f,search,Vacant{},Some{result}}

def checked_trace(trace: +Maybe<Episode>) -> +Maybe<Episode>:
  match trace:
    case None{}: None{}
    case Some{+e}: D.branch(+Maybe<Episode>,episode_ok(e),u => Some{e},u => None{})

def advance_contact(p: Pending,c: Contact,+m: Market,id: U32,a: Alphabet,s: Search,byte: U32,trace: +Maybe<Episode>) -> Learner:
  match p c:
    case Vacant{} Contact{f,e}:
      +seen = changed(checked_trace(trace),e)
      enumerate(add_observation(m,seen),id,a,f,s,seen)
    case Aligning{1n+k,t} Contact{+f,_}: Learner{m,id,a,f,s,await_frame(aligned(f),k,t),None{}}
    case Aligning{0n,_} Contact{f,_}: Learner{m,id,a,f,s,Vacant{},None{}}
    case Validating{1n+0n,t} Contact{f,_}: completed(settle_validation(validate_byte(t,byte),m),id,a,f,s)
    case Validating{1n+(1n+k),t} Contact{f,_}: Learner{m,id,a,f,s,Validating{1n+k,validate_byte(t,byte)},None{}}
    case Validating{0n,_} Contact{f,_}: Learner{m,id,a,f,s,Vacant{},None{}}

# One hypothesis expansion or one validation contact per input byte. The
# fixed final contact also settles a bounded 64-byte replay. Neither work
# term depends on age. The tape is private to the pending certification.
def advance(+state: Learner,+byte: U32,trace: +Maybe<Episode>) -> Learner:
  match state:
    case Learner{+m,id,a,f,s,p,_}:
      +alpha = learn_symbol(a,byte)
      D.branch(Learner,U32.is_lt(byte,256),u => advance_contact(p,reveal(f,market_domain(m),alpha,None{},byte),m,id,alpha,s,byte,trace),u => state)
