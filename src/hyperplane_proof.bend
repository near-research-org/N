import Base
import ./hyperplane.bend as M
import ./hq.bend as H
import ./dag.bend as D
import ./hq_proof.bend as P

def position_seam(s: M.Segment,h: H.Rat) -> {M.pos_start(M.next_seg(s,h)) == M.pos_end(s,h) : H.HQ}:
  match s:
    case M.Segment{q,p,g,w,f}: {==}

def velocity_seam(s: M.Segment,h: H.Rat) -> {M.vel_start(M.next_seg(s,h)) == M.vel_end(s,h) : H.HQ}:
  match s:
    case M.Segment{q,p,g,w,f}: {==}

def ordered_leibniz(a: H.HQ,da: H.HQ,b: H.HQ,db: H.HQ) ->
  {M.derivative(M.jet_mul(M.Jet{a,da},M.Jet{b,db})) == H.finish_hq(H.work_add(H.work_mul(da,b),H.work_mul(a,db))) : H.HQ}:
  {==}

def restore_extend(n: Nat,b: Bool,d: M.Delta<n>,p: Bool,t: Word(n),c: Bool) ->
  {M.restore_word(1n+n,M.extend_delta(n,b,d),WCon{p,t},c) ==
   M.prepend_word(n,Bool.xor(Bool.xor(p,b),c),M.restore_word(n,d,t,M.carry(p,b,c))) : Result<&2,&2,M.MediaCut,Word(1n+n)>}:
  match d:
    case M.Delta{s,w}: {==}

# Once the three input bits are known, both tail recursions have the same
# carry. Lift their induction hypothesis through the decoded low bit.
def restored_digit(+n: Nat,+low: Bool,+pred: Bool,+cin: Bool,+residual: M.Delta<n>,+tail: Word(n),+x: Word(n),
  h: {M.restore_word(n,residual,tail,M.carry(pred,low,cin)) == Done{x} : Result<&2,&2,M.MediaCut,Word(n)>}) ->
  {M.restore_word(1n+n,M.extend_delta(n,low,residual),WCon{pred,tail},cin) == Done{WCon{Bool.xor(Bool.xor(pred,low),cin),x}} : Result<&2,&2,M.MediaCut,Word(1n+n)>}:
  +bit = Bool.xor(Bool.xor(pred,low),cin)
  +rest = M.restore_word(n,residual,tail,M.carry(pred,low,cin))
  Equal.trans(Result<&2,&2,M.MediaCut,Word(1n+n)>,M.restore_word(1n+n,M.extend_delta(n,low,residual),WCon{pred,tail},cin),
    M.prepend_word(n,bit,rest),Done{WCon{bit,x}},restore_extend(n,low,residual,pred,tail,cin),
    Equal.cong(Result<&2,&2,M.MediaCut,Word(n)>,Result<&2,&2,M.MediaCut,Word(1n+n)>,t => M.prepend_word(n,bit,t),rest,Done{x},h))

def inverse_digit(+n: Nat,+a: Bool,+b: Bool,+c: Bool,+x: Word(n),+y: Word(n),
  h: {M.restore_word(n,M.subtract_word(n,x,y,M.carry(Bool.not(a),b,c)),y,M.carry(Bool.not(a),b,c)) == Done{x} : Result<&2,&2,M.MediaCut,Word(n)>}) ->
  {M.restore_word(1n+n,M.subtract_word(1n+n,WCon{a,x},WCon{b,y},c),WCon{b,y},c) == Done{WCon{a,x}} : Result<&2,&2,M.MediaCut,Word(1n+n)>}:
  match a b c:
    case False{} False{} False{}: restored_digit(n,False{},False{},False{},M.subtract_word(n,x,y,False{}),y,x,h)
    case False{} False{} True{}: restored_digit(n,True{},False{},True{},M.subtract_word(n,x,y,True{}),y,x,h)
    case False{} True{} False{}: restored_digit(n,True{},True{},False{},M.subtract_word(n,x,y,True{}),y,x,h)
    case False{} True{} True{}: restored_digit(n,False{},True{},True{},M.subtract_word(n,x,y,True{}),y,x,h)
    case True{} False{} False{}: restored_digit(n,True{},False{},False{},M.subtract_word(n,x,y,False{}),y,x,h)
    case True{} False{} True{}: restored_digit(n,False{},False{},True{},M.subtract_word(n,x,y,False{}),y,x,h)
    case True{} True{} False{}: restored_digit(n,False{},True{},False{},M.subtract_word(n,x,y,False{}),y,x,h)
    case True{} True{} True{}: restored_digit(n,True{},True{},True{},M.subtract_word(n,x,y,True{}),y,x,h)

def word_roundtrip(+n: Nat,+x: Word(n),+y: Word(n),+c: Bool) ->
  {M.restore_word(n,M.subtract_word(n,x,y,c),y,c) == Done{x} : Result<&2,&2,M.MediaCut,Word(n)>}:
  match n:
    case 0n:
      WNil{} = x
      match c:
        case False{}: {==}
        case True{}: {==}
    case 1n+k:
      WCon{+a,+t} = x
      WCon{+b,+u} = y
      inverse_digit(k,a,b,c,t,u,word_roundtrip(k,t,u,M.carry(Bool.not(a),b,c)))

def stream_roundtrip(+xs: List<&2,M.PCM16>,+p: M.PCM16) ->
  {M.decode_from(M.encode_from(xs,p),p) == Done{xs} : Result<&2,&2,M.MediaCut,List<&2,M.PCM16>>}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      %Equal.sym(Result<&2,&2,M.MediaCut,M.PCM16>,M.restore_word(16n,M.subtract_word(16n,x,p,False{}),p,False{}),Done{x},word_roundtrip(16n,x,p,False{})) :
        {M.continue_pcm(_,v => M.decode_from(M.encode_from(t,x),v)) == Done{x <> t} : Result<&2,&2,M.MediaCut,List<&2,M.PCM16>>}
      Equal.cong(Result<&2,&2,M.MediaCut,List<&2,M.PCM16>>,Result<&2,&2,M.MediaCut,List<&2,M.PCM16>>,r => M.prepend_pcm(x,r),M.decode_from(M.encode_from(t,x),x),Done{t},stream_roundtrip(t,x))

def pcm_roundtrip(xs: List<&2,M.PCM16>) ->
  {M.pcm_decode(M.pcm_encode(xs)) == Done{xs} : Result<&2,&2,M.MediaCut,List<&2,M.PCM16>>}:
  stream_roundtrip(xs,M.silence())

def accepted(-T: Data,P: T -> Type,r: Result<&2,&2,M.MediaCut,T>) -> Type:
  match r:
    case Fail{e}: Unit
    case Done{x}: P(x)

def certificate_sound(-T: Data,P: T -> Type,-a: H.Rat,-b: H.Rat,eq: Maybe<&2,{a == b : H.Rat}>,v: T,
    k: {a == b : H.Rat} -> P(v)) -> accepted(T,P,M.certify(T,a,b,eq,v)):
  match eq:
    case None{}: Unit{}
    case Some{e}: k(e)

def dot_publication(-T: Data,P: T -> Type,+a: H.Rat,+b: H.Rat,v: T,k: {a == b : H.Rat} -> P(v)) ->
  accepted(T,P,M.publish_dot(T,a,b,v)):
  match a b:
    case H.Invalid{e} H.Invalid{f}: Unit{}
    case H.Invalid{e} H.Frac{s,n,d}: Unit{}
    case H.Frac{s,n,d} H.Invalid{e}: Unit{}
    case H.Frac{s,n,d} H.Frac{t,m,f}: certificate_sound(T,P,H.Frac{s,n,d},H.Frac{t,m,f},M.same_fraction(H.Frac{s,n,d},H.Frac{t,m,f}),v,k)

def perpendicular(n: H.HQ,v: H.HQ) -> Type:
  {H.dot4(n,v) == H.rat_zero() : H.Rat}

def checked_tangent(+n: H.HQ,+v: H.HQ) -> accepted(H.HQ,perpendicular(n),M.check_tangent(n,v)):
  dot_publication(H.HQ,perpendicular(n),H.dot4(n,v),H.rat_zero(),v,e => e)

def tangent_branch(zero: Bool,+n: H.HQ,+v: H.HQ) ->
  accepted(H.HQ,perpendicular(n),D.branch(Result<&2,&2,M.MediaCut,H.HQ>,zero,u => Fail{M.Degenerate{}},u => M.check_tangent(n,M.project_velocity(H.hq_admit(n),H.hq_admit(v))))):
  match zero:
    case True{}: Unit{}
    case False{}: checked_tangent(n,M.project_velocity(H.hq_admit(n),H.hq_admit(v)))

def plane_orthogonality(+n: H.HQ,v: H.HQ) -> accepted(H.HQ,perpendicular(n),M.tangent(n,v)):
  tangent_branch(H.hq_is_zero(n),n,v)

def incidence(p: M.PlanePoint) -> Type:
  M.PlanePoint{M.Plane{n,c},q} = p
  {H.dot4(n,q) == c : H.Rat}

def cut_law(pl: M.Plane,+q: H.HQ) -> accepted(M.PlanePoint,incidence,M.check_point(pl,q)):
  match pl:
    case M.Plane{+n,+c}: dot_publication(M.PlanePoint,incidence,H.dot4(n,q),c,M.PlanePoint{M.Plane{n,c},q},e => e)

def transported_law(point: Result<&2,&2,M.MediaCut,M.PlanePoint>,+a: H.HQ) -> accepted(M.PlanePoint,incidence,M.transport_existing(point,a)):
  match point:
    case Fail{e}: Unit{}
    case Done{M.PlanePoint{pl,q}}: cut_law(M.translate_plane(pl,H.hq_admit(a)),M.translate_point(q,H.hq_admit(a)))

def coordinate_translation(pl: M.Plane,q: H.HQ,a: H.HQ) -> accepted(M.PlanePoint,incidence,M.translate_cut(pl,q,a)):
  transported_law(M.check_point(pl,q),a)

def missing_case(current: Bool,s: M.EditState,e: M.Request) -> {M.turn_checked(current,False{},s,e) == M.Bottom{s} : M.Turn}:
  match current:
    case False{}: {==}
    case True{}: {==}

def stale_case(offered: Bool,s: M.EditState,e: M.Request) -> {M.turn_checked(False{},offered,s,e) == M.Bottom{s} : M.Turn}:
  match offered:
    case False{}: {==}
    case True{}: {==}

def unoffered_rejected(+s: M.EditState,+e: M.Request,no: {M.is_offered(s,e) == False{} : Bool}) -> {M.turn(s,e) == M.Bottom{s} : M.Turn}:
  %Equal.sym(Bool,M.is_offered(s,e),False{},no) : {M.turn_checked(M.is_current(s,e),_,s,e) == M.Bottom{s} : M.Turn}
  missing_case(M.is_current(s,e),s,e)

def stale_rejected(+s: M.EditState,+e: M.Request,no: {M.is_current(s,e) == False{} : Bool}) -> {M.turn(s,e) == M.Bottom{s} : M.Turn}:
  %Equal.sym(Bool,M.is_current(s,e),False{},no) : {M.turn_checked(_,M.is_offered(s,e),s,e) == M.Bottom{s} : M.Turn}
  stale_case(M.is_offered(s,e),s,e)

def issued_patch(e: M.Request,r: M.Turn) -> Type:
  match r:
    case M.Bottom{s}: Unit
    case M.Applied{s,p}: {e == p : M.Request}

def finish_issued(r: Result<&2,&2,M.MediaCut,M.EditState>,s: M.EditState,e: M.Request) -> issued_patch(e,M.finish_turn(r,s,e)):
  match r:
    case Fail{why}: Unit{}
    case Done{next}: {==}

def turn_issued(a: Bool,b: Bool,+s: M.EditState,+e: M.Request) -> issued_patch(e,M.turn_checked(a,b,s,e)):
  match a b:
    case True{} True{}: finish_issued(M.edit_path(s,e),s,e)
    case False{} True{}: Unit{}
    case True{} False{}: Unit{}
    case False{} False{}: Unit{}

def extract_patch(+s: M.EditState,+e: M.Request,next: M.EditState,p: M.Request,live: {M.turn(s,e) == M.Applied{next,p} : M.Turn}) -> {e == p : M.Request}:
  %live : issued_patch(e,_)
  turn_issued(M.is_current(s,e),M.is_offered(s,e),s,e)

def deterministic_replay(+s: M.EditState,+e: M.Request,+next: M.EditState,+p: M.Request,+live: {M.turn(s,e) == M.Applied{next,p} : M.Turn}) ->
  {M.replay(s,p) == M.Applied{next,p} : M.Turn}:
  %extract_patch(s,e,next,p,live) : {M.replay(s,_) == M.Applied{next,p} : M.Turn}
  live

# Independent algebra for the numerator before any domain/representation
# tests. Reflection evaluates the production Q4 signs and ordering on arbitrary
# signed integer coordinates, with positive and negative parts independent.
def z_dot(n: H.Q4<H.Difference<Nat>>,v: H.Q4<H.Difference<Nat>>) -> H.Difference<Nat>:
  H.q4_dot(~H.Difference<Nat>,~P.z_plus,~P.z_times,n,v)

def e_dot(n: H.Q4<H.Difference<P.Exp>>,v: H.Q4<H.Difference<P.Exp>>) -> H.Difference<P.Exp>:
  H.q4_dot(~H.Difference<P.Exp>,~P.e_plus,~P.e_times,n,v)

def numerator_algebra(+n: H.Q4<H.Difference<Nat>>,+v: H.Q4<H.Difference<Nat>>) ->
  P.integer_equal(z_dot(n,P.z_sub(P.z_scale(z_dot(n,n),v),P.z_scale(z_dot(n,v),n))),P.z_zero()):
  H.Q4{H.Diff{a,b},H.Diff{c,d},H.Diff{e,f},H.Diff{g,h}} = n
  H.Q4{H.Diff{i,j},H.Diff{k,l},H.Diff{m,o},H.Diff{p,q}} = v
  +nn = P.unknown_q(0n)
  +vv = P.unknown_q(8n)
  P.reflect_integer(e_dot(nn,P.e_sub(P.e_scale(e_dot(nn,nn),vv),P.e_scale(e_dot(nn,vv),nn))),P.e_zero(),[a,b,c,d,e,f,g,h,i,j,k,l,m,o,p,q],{==})

def numerator_denotation(+n: H.Q4<H.Difference<H.Mag>>,+v: H.Q4<H.Difference<H.Mag>>) ->
  {P.quat_value(M.tangent_numerator(n,v)) ==
    P.z_sub(P.z_scale(z_dot(P.quat_value(n),P.quat_value(n)),P.quat_value(v)),P.z_scale(z_dot(P.quat_value(n),P.quat_value(v)),P.quat_value(n))) : H.Q4<H.Difference<Nat>>}:
  +nn = H.integer_dot(n,n)
  +nv = H.integer_dot(n,v)
  +left = H.integer_scale(nn,v)
  +right = H.integer_scale(nv,n)
  %P.dot_denotation(n,n) :
    {P.quat_value(M.tangent_numerator(n,v)) == P.z_sub(P.z_scale(_,P.quat_value(v)),P.z_scale(z_dot(P.quat_value(n),P.quat_value(v)),P.quat_value(n))) : H.Q4<H.Difference<Nat>>}
  %P.dot_denotation(n,v) :
    {P.quat_value(M.tangent_numerator(n,v)) == P.z_sub(P.z_scale(P.int_value(nn),P.quat_value(v)),P.z_scale(_,P.quat_value(n))) : H.Q4<H.Difference<Nat>>}
  %P.scale_denotation(nn,v) : {P.quat_value(M.tangent_numerator(n,v)) == P.z_sub(_,P.z_scale(P.int_value(nv),P.quat_value(n))) : H.Q4<H.Difference<Nat>>}
  %P.scale_denotation(nv,n) : {P.quat_value(M.tangent_numerator(n,v)) == P.z_sub(P.quat_value(left),_) : H.Q4<H.Difference<Nat>>}
  P.subtract_denotation(left,right)

def tangent_numerator_perpendicular(+n: H.Q4<H.Difference<H.Mag>>,+v: H.Q4<H.Difference<H.Mag>>) ->
  P.integer_equal(P.int_value(H.integer_dot(n,M.tangent_numerator(n,v))),P.z_zero()):
  +out = M.tangent_numerator(n,v)
  %Equal.sym(H.Difference<Nat>,P.int_value(H.integer_dot(n,out)),z_dot(P.quat_value(n),P.quat_value(out)),P.dot_denotation(n,out)) : P.integer_equal(_,P.z_zero())
  %Equal.sym(H.Q4<H.Difference<Nat>>,P.quat_value(out),P.z_sub(P.z_scale(z_dot(P.quat_value(n),P.quat_value(n)),P.quat_value(v)),P.z_scale(z_dot(P.quat_value(n),P.quat_value(v)),P.quat_value(n))),numerator_denotation(n,v)) :
    P.integer_equal(z_dot(P.quat_value(n),_),P.z_zero())
  numerator_algebra(P.quat_value(n),P.quat_value(v))

def translation_algebra(+n: H.Q4<H.Difference<Nat>>,+q: H.Q4<H.Difference<Nat>>,d: Nat,+a: H.Q4<H.Difference<Nat>>,e: Nat) ->
  P.integer_equal(z_dot(n,P.z_add(P.z_scale(H.Diff{e,0n},q),P.z_scale(H.Diff{d,0n},a))),
    P.z_plus(P.z_times(H.Diff{e,0n},z_dot(n,q)),P.z_times(H.Diff{d,0n},z_dot(n,a)))):
  H.Q4{H.Diff{n0,n1},H.Diff{n2,n3},H.Diff{n4,n5},H.Diff{n6,n7}} = n
  H.Q4{H.Diff{q0,q1},H.Diff{q2,q3},H.Diff{q4,q5},H.Diff{q6,q7}} = q
  H.Q4{H.Diff{a0,a1},H.Diff{a2,a3},H.Diff{a4,a5},H.Diff{a6,a7}} = a
  +nn = P.unknown_q(0n)
  +qq = P.unknown_q(8n)
  +aa = P.unknown_q(16n)
  +dd = P.positive_input(24n)
  +ee = P.positive_input(25n)
  P.reflect_integer(e_dot(nn,P.e_add(P.e_scale(ee,qq),P.e_scale(dd,aa))),P.e_plus(P.e_times(ee,e_dot(nn,qq)),P.e_times(dd,e_dot(nn,aa))),
    [n0,n1,n2,n3,n4,n5,n6,n7,q0,q1,q2,q3,q4,q5,q6,q7,a0,a1,a2,a3,a4,a5,a6,a7,d,e],{==})

def translated_denotation(+q: H.Q4<H.Difference<H.Mag>>,+d: H.Mag,+a: H.Q4<H.Difference<H.Mag>>,+e: H.Mag) ->
  {P.quat_value(M.translated_numerator(q,d,a,e)) ==
    P.z_add(P.z_scale(H.Diff{P.magnitude(e),0n},P.quat_value(q)),P.z_scale(H.Diff{P.magnitude(d),0n},P.quat_value(a))) : H.Q4<H.Difference<Nat>>}:
  +ee = {H.Diff{e,H.End{}} : H.Difference<H.Mag>}
  +dd = {H.Diff{d,H.End{}} : H.Difference<H.Mag>}
  %P.scale_denotation(ee,q) : {P.quat_value(M.translated_numerator(q,d,a,e)) == P.z_add(_,P.z_scale(P.int_value(dd),P.quat_value(a))) : H.Q4<H.Difference<Nat>>}
  %P.scale_denotation(dd,a) : {P.quat_value(M.translated_numerator(q,d,a,e)) == P.z_add(P.quat_value(H.integer_scale(ee,q)),_) : H.Q4<H.Difference<Nat>>}
  P.sum_denotation(H.integer_scale(ee,q),H.integer_scale(dd,a))

def translation_numerator_invariance(+n: H.Q4<H.Difference<H.Mag>>,+q: H.Q4<H.Difference<H.Mag>>,+d: H.Mag,+a: H.Q4<H.Difference<H.Mag>>,+e: H.Mag) ->
  P.integer_equal(P.int_value(H.integer_dot(n,M.translated_numerator(q,d,a,e))),
    P.z_plus(P.z_times(H.Diff{P.magnitude(e),0n},P.int_value(H.integer_dot(n,q))),P.z_times(H.Diff{P.magnitude(d),0n},P.int_value(H.integer_dot(n,a))))):
  +out = M.translated_numerator(q,d,a,e)
  +ee = {H.Diff{P.magnitude(e),0n} : H.Difference<Nat>}
  +dd = {H.Diff{P.magnitude(d),0n} : H.Difference<Nat>}
  +rhs = P.z_plus(P.z_times(ee,P.int_value(H.integer_dot(n,q))),P.z_times(dd,P.int_value(H.integer_dot(n,a))))
  %Equal.sym(H.Difference<Nat>,P.int_value(H.integer_dot(n,out)),z_dot(P.quat_value(n),P.quat_value(out)),P.dot_denotation(n,out)) : P.integer_equal(_,rhs)
  %Equal.sym(H.Q4<H.Difference<Nat>>,P.quat_value(out),P.z_add(P.z_scale(ee,P.quat_value(q)),P.z_scale(dd,P.quat_value(a))),translated_denotation(q,d,a,e)) : P.integer_equal(z_dot(P.quat_value(n),_),rhs)
  +lhs = z_dot(P.quat_value(n),P.z_add(P.z_scale(ee,P.quat_value(q)),P.z_scale(dd,P.quat_value(a))))
  %Equal.sym(H.Difference<Nat>,P.int_value(H.integer_dot(n,q)),z_dot(P.quat_value(n),P.quat_value(q)),P.dot_denotation(n,q)) :
    P.integer_equal(lhs,P.z_plus(P.z_times(ee,_),P.z_times(dd,P.int_value(H.integer_dot(n,a)))))
  %Equal.sym(H.Difference<Nat>,P.int_value(H.integer_dot(n,a)),z_dot(P.quat_value(n),P.quat_value(a)),P.dot_denotation(n,a)) :
    P.integer_equal(lhs,P.z_plus(P.z_times(ee,z_dot(P.quat_value(n),P.quat_value(q))),P.z_times(dd,_)))
  translation_algebra(P.quat_value(n),P.quat_value(q),P.magnitude(d),P.quat_value(a),P.magnitude(e))

def chart_x(c: Result<&2,&2,M.MediaCut,M.Chart>) -> H.HQ:
  match c:
    case Done{chart}: M.screen_point(chart,H.rat_zero(),H.rat_one(),H.rat_zero())
    case Fail{_}: H.failed_hq(H.Denied{})

def rotated_pullback(r: H.HQ,c: Result<&2,&2,M.MediaCut,M.Chart>) -> H.HQ:
  match c:
    case Done{chart}: chart_x(M.rotate_chart(r,chart))
    case Fail{_}: H.failed_hq(H.Denied{})

def j_transports_screen_x() ->
  {rotated_pullback(H.HQ{H.rat_zero(),H.rat_zero(),H.rat_one(),H.rat_zero()},
    M.make_chart(M.Plane{H.HQ{H.rat_zero(),H.rat_zero(),H.rat_zero(),H.rat_one()},H.rat_zero()},H.hq_zero(),H.rat_one())) ==
    H.HQ{H.rat_zero(),H.rat_neg(H.rat_one()),H.rat_zero(),H.rat_zero()} : H.HQ}:
  {==}

def raster_overflow_cut(img: Image) ->
    {M.rgba_raster(16n,img) == Fail{M.Range{}} : Result<&2,&2,M.MediaCut,List<&2,U32>>}:
  {==}

def j_transports_crossings() ->
  {M.admit_knot(M.rotate_knot(H.HQ{H.rat_zero(),H.rat_zero(),H.rat_one(),H.rat_zero()},
    M.Knot{H.HQ{H.rat_one(),H.rat_one(),H.rat_zero(),H.rat_zero()},440,0,0})) ==
    Done{M.Controls{1,440,128,0}} : Result<&2,&2,M.MediaCut,M.Controls>}:
  {==}
