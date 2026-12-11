import Base
import ./hq.bend as H
import ./dag.bend as D
import ./sha256.bend as S

# The scalar quaternion coordinate is time. Screen coordinates are the two
# free spatial coordinates in increasing axis order. Ties prefer X, then Y.
type MediaCut is Data:
  Arithmetic{reason: H.Cut}
  Degenerate{}
  OffPlane{}
  BadControl{}
  BadLength{}
  Range{}
  Hidden{}

def fraction(sign: Bool, n: U32, d: U32) -> H.Rat:
  H.reduce(sign,H.mag_word(32n,n),H.mag_word(32n,d))

def number(n: U32) -> H.Rat:
  fraction(False{},n,1)

def abs_rat(r: H.Rat) -> H.Rat:
  match r:
    case H.Frac{s,n,d}: H.Frac{False{},n,d}
    case H.Invalid{e}: H.Invalid{e}

type Axis is Data:
  X{}
  Y{}
  Z{}

type Plane is Data:
  Plane{normal: H.HQ, offset: H.Rat}

# The first three directions form the original orthonormal spatial frame.
# The last two are its lifted screen-coordinate tangents in the plane.
type Basis is Data:
  Basis{depth: H.HQ,horizontal: H.HQ,vertical: H.HQ,dx: H.HQ,dy: H.HQ}

type Chart is Data:
  Chart{plane: Plane, basis: Basis, origin: H.HQ, pixel: H.Rat}

def component(a: Axis,q: H.HQ) -> H.Rat:
  match a q:
    case X{} H.HQ{w,x,y,z}: x
    case Y{} H.HQ{w,x,y,z}: y
    case Z{} H.HQ{w,x,y,z}: z

type XY is Data:
  XY{x: H.Rat,y: H.Rat}

def free_pair(a: Axis,q: H.HQ) -> XY:
  match a q:
    case X{} H.HQ{w,x,y,z}: XY{y,z}
    case Y{} H.HQ{w,x,y,z}: XY{x,z}
    case Z{} H.HQ{w,x,y,z}: XY{x,y}

def fst_rat(p: XY) -> H.Rat:
  XY{a,b} = p
  a

def snd_rat(p: XY) -> H.Rat:
  XY{a,b} = p
  b

def scalar(q: H.HQ) -> H.Rat:
  H.HQ{w,x,y,z} = q
  w

def spatial_at(t: H.Rat,q: H.HQ) -> H.HQ:
  H.HQ{w,x,y,z} = q
  H.HQ{t,x,y,z}

def pack_axis(a: Axis,t: H.Rat,p: H.Rat,u: H.Rat,v: H.Rat) -> H.HQ:
  match a:
    case X{}: H.HQ{t,p,u,v}
    case Y{}: H.HQ{t,u,p,v}
    case Z{}: H.HQ{t,u,v,p}

def pivot(q: H.HQ) -> Axis:
  H.HQ{w,x,y,z} = q
  +xx = abs_rat(x)
  +yy = abs_rat(y)
  +zz = abs_rat(z)
  Bool.pick(Axis,H.wide_lt(xx,yy),Bool.pick(Axis,H.wide_lt(yy,zz),Z{},Y{}),Bool.pick(Axis,H.wide_lt(xx,zz),Z{},X{}))

def chart_basis(+a: Axis,+n: H.HQ) -> Basis:
  +z = H.rat_zero()
  +one = H.rat_one()
  +d = pack_axis(a,z,one,z,z)
  +u = pack_axis(a,z,z,one,z)
  +v = pack_axis(a,z,z,z,one)
  +den = component(a,n)
  +pair = free_pair(a,n)
  dx = pack_axis(a,z,H.rat_neg(H.wide_div(fst_rat(pair),den)),one,z)
  dy = pack_axis(a,z,H.rat_neg(H.wide_div(snd_rat(pair),den)),z,one)
  Basis{d,u,v,dx,dy}

def publish_chart(reason: Maybe<&2,H.Cut>,c: Chart) -> Result<&2,&2,MediaCut,Chart>:
  match reason:
    case None{}: Done{c}
    case Some{e}: Fail{Arithmetic{e}}

def checked_basis(pl: Plane,+b: Basis,+o: H.HQ,s: H.Rat) -> Result<&2,&2,MediaCut,Chart>:
  Plane{+n,+c} = pl
  Basis{d,u,v,dx,dy} = b
  fault = H.first_cut(H.failure(n),H.first_cut(H.scalar_cut(c),H.first_cut(H.failure(o),H.first_cut(H.failure(d),
    H.first_cut(H.failure(u),H.first_cut(H.failure(v),H.first_cut(H.failure(dx),H.failure(dy))))))))
  publish_chart(fault,Chart{Plane{n,c},b,o,s})

def chart_checked(fault: Maybe<&2,H.Cut>,+n: H.HQ,c: H.Rat,o: H.HQ,+pixel: H.Rat) -> Result<&2,&2,MediaCut,Chart>:
  match fault:
    case Some{e}: Fail{Arithmetic{e}}
    case None{}:
      +axis = pivot(n)
      Bool.pick(Result<&2,&2,MediaCut,Chart>,H.wide_eq(component(axis,n),H.rat_zero()),Fail{Degenerate{}},
          Bool.pick(Result<&2,&2,MediaCut,Chart>,H.wide_lt(H.rat_zero(),pixel),
            checked_basis(Plane{n,c},chart_basis(axis,n),o,pixel),Fail{BadControl{}}))

def make_chart(pl: Plane,origin: H.HQ,pitch: H.Rat) -> Result<&2,&2,MediaCut,Chart>:
  Plane{n,c} = pl
  +v = H.hq_admit(n)
  +b = H.rat_admit(c)
  +o = H.hq_admit(origin)
  +s = H.rat_admit(pitch)
  chart_checked(H.first_cut(H.failure(v),H.first_cut(H.scalar_cut(b),H.first_cut(H.failure(o),H.scalar_cut(s)))),v,b,o,s)

def screen_point(chart: Chart,time: H.Rat,x: H.Rat,y: H.Rat) -> H.HQ:
  Chart{Plane{+n,c},Basis{+depth,_,_,dx,dy},+origin,+s} = chart
  +at = spatial_at(H.wide_add(scalar(origin),time),origin)
  distance = H.wide_div(H.wide_sub(c,H.work_dot4(n,at)),H.work_dot4(n,depth))
  center = H.work_add(at,H.work_scale(distance,depth))
  H.finish_hq(H.work_add(center,H.work_add(H.work_scale(H.wide_mul(s,x),dx),H.work_scale(H.wide_mul(s,y),dy))))

def plane_value(pl: Plane,q: H.HQ) -> H.Rat:
  Plane{n,c} = pl
  H.dot4(n,q)

def translate_plane(pl: Plane,+a: H.HQ) -> Plane:
  Plane{+n,c} = pl
  Plane{n,H.limit(H.wide_add(c,H.work_dot4(n,a)))}

def translate_chart(chart: Chart,a: H.HQ) -> Result<&2,&2,MediaCut,Chart>:
  Chart{pl,axis,o,pixel} = chart
  +shift = H.hq_admit(a)
  checked_basis(translate_plane(pl,shift),axis,H.add(o,shift),pixel)

# In homogeneous coordinates N/d and V/e, the normal denominator d
# cancels. The projected numerator is ||N||² V - (N·V) N and the
# denominator is e ||N||². Reduce and admit only the final coordinates.
def tangent_numerator(+n: H.Q4<H.Difference<H.Mag>>,+v: H.Q4<H.Difference<H.Mag>>) -> H.Q4<H.Difference<H.Mag>>:
  H.integer_subtract(H.integer_scale(H.integer_dot(n,n),v),H.integer_scale(H.integer_dot(n,v),n))

def tangent_denominator(norm: H.Rat,e: H.Mag,q: H.Q4<H.Difference<H.Mag>>) -> H.HQ:
  match norm:
    case H.Frac{False{},n,H.Bit{True{},H.End{}}}: H.finish_hq(H.lower_coordinates(q,H.mag_mul(n,e)))
    case H.Invalid{c}: H.failed_hq(c)
    case _: H.failed_hq(H.InvalidDenominator{})

def homogeneous_tangent(n: H.Homogeneous,v: H.Homogeneous) -> H.HQ:
  match n v:
    case H.NoCoordinates{e} _: H.failed_hq(e)
    case _ H.NoCoordinates{e}: H.failed_hq(e)
    case H.Numerators{+a,d} H.Numerators{b,e}:
      tangent_denominator(H.fraction(H.integer_dot(a,a),H.one_mag()),e,tangent_numerator(a,b))

def project_velocity(n: H.HQ,v: H.HQ) -> H.HQ:
  homogeneous_tangent(H.lift_coordinates(n),H.lift_coordinates(v))

# Publish only an admitted witness. The exact dot is evaluated independently
# after storage normalization, including the eight-limb representability cut.
def frac_agreement(-s: Bool,-n: H.Mag,-d: H.Mag,-m: H.Mag,-e: H.Mag,
  nm: Maybe<&2,{n == m : H.Mag}>,de: Maybe<&2,{d == e : H.Mag}>) -> Maybe<&2,{H.Frac{s,n,d} == H.Frac{s,m,e} : H.Rat}>:
  match nm de:
    case Some{p} Some{q}:
      Some{Equal.trans(H.Rat,H.Frac{s,n,d},H.Frac{s,m,d},H.Frac{s,m,e},
        Equal.cong(H.Mag,H.Rat,v => H.Frac{s,v,d},n,m,p),Equal.cong(H.Mag,H.Rat,v => H.Frac{s,m,v},d,e,q))}
    case _ _: None{}

def same_fraction(+a: H.Rat,+b: H.Rat) -> Maybe<&2,{a == b : H.Rat}>:
  match a b:
    case H.Frac{False{},+n,+d} H.Frac{False{},+m,+e}: frac_agreement(False{},n,d,m,e,H.same_mag(n,m),H.same_mag(d,e))
    case H.Frac{True{},+n,+d} H.Frac{True{},+m,+e}: frac_agreement(True{},n,d,m,e,H.same_mag(n,m),H.same_mag(d,e))
    case _ _: None{}

def certify(-T: Data,-a: H.Rat,-b: H.Rat,eq: Maybe<&2,{a == b : H.Rat}>,v: T) -> Result<&2,&2,MediaCut,T>:
  match eq:
    case Some{_}: Done{v}
    case None{}: Fail{OffPlane{}}

def publish_dot(-T: Data,+a: H.Rat,+b: H.Rat,v: T) -> Result<&2,&2,MediaCut,T>:
  match a b:
    case H.Invalid{e} _: Fail{Arithmetic{e}}
    case _ H.Invalid{e}: Fail{Arithmetic{e}}
    case x y: certify(T,x,y,same_fraction(x,y),v)

def check_tangent(n: H.HQ,+v: H.HQ) -> Result<&2,&2,MediaCut,H.HQ>:
  publish_dot(H.HQ,H.dot4(n,v),H.rat_zero(),v)

def tangent(+n: H.HQ,v: H.HQ) -> Result<&2,&2,MediaCut,H.HQ>:
  D.branch(Result<&2,&2,MediaCut,H.HQ>,H.hq_is_zero(n),u => Fail{Degenerate{}},u => check_tangent(n,project_velocity(H.hq_admit(n),H.hq_admit(v))))

def fixed_time_tangent(chart: Chart,v: H.HQ) -> Result<&2,&2,MediaCut,H.HQ>:
  Chart{Plane{n,c},axis,o,s} = chart
  tangent(spatial_at(H.rat_zero(),n),spatial_at(H.rat_zero(),v))

type PlanePoint is Data:
  PlanePoint{plane: Plane,point: H.HQ}

def check_point(+pl: Plane,+q: H.HQ) -> Result<&2,&2,MediaCut,PlanePoint>:
  Plane{+n,+c} = pl
  publish_dot(PlanePoint,H.dot4(n,q),c,PlanePoint{Plane{n,c},q})

# Cross-scale to the common denominator before adding coordinates. This is
# also the numerator used by the coordinate-translation dot law.
def translated_numerator(q: H.Q4<H.Difference<H.Mag>>,d: H.Mag,a: H.Q4<H.Difference<H.Mag>>,e: H.Mag) -> H.Q4<H.Difference<H.Mag>>:
  H.integer_sum(H.integer_scale(H.Diff{e,H.End{}},q),H.integer_scale(H.Diff{d,H.End{}},a))

def translate_homogeneous(q: H.Homogeneous,a: H.Homogeneous) -> H.HQ:
  match q a:
    case H.NoCoordinates{c} _: H.failed_hq(c)
    case _ H.NoCoordinates{c}: H.failed_hq(c)
    case H.Numerators{x,+d} H.Numerators{y,+e}: H.finish_hq(H.lower_coordinates(translated_numerator(x,d,y,e),H.mag_mul(d,e)))

def translate_point(q: H.HQ,a: H.HQ) -> H.HQ:
  translate_homogeneous(H.lift_coordinates(H.hq_admit(q)),H.lift_coordinates(H.hq_admit(a)))

def transport_existing(point: Result<&2,&2,MediaCut,PlanePoint>,a: H.HQ) -> Result<&2,&2,MediaCut,PlanePoint>:
  match point:
    case Fail{e}: Fail{e}
    case Done{PlanePoint{pl,q}}:
      +shift = H.hq_admit(a)
      check_point(translate_plane(pl,shift),translate_point(q,shift))

def translate_cut(pl: Plane,q: H.HQ,a: H.HQ) -> Result<&2,&2,MediaCut,PlanePoint>:
  transport_existing(check_point(pl,q),a)

def rotate_basis(+r: H.HQ,b: Basis) -> Basis:
  Basis{d,u,v,dx,dy} = b
  Basis{H.rotate_frame(r,d),H.rotate_frame(r,u),H.rotate_frame(r,v),H.rotate_frame(r,dx),H.rotate_frame(r,dy)}

def rotate_chart(+rotor: H.HQ,chart: Chart) -> Result<&2,&2,MediaCut,Chart>:
  Chart{Plane{n,c},axis,o,pixel} = chart
  checked_basis(Plane{H.rotate_frame(rotor,n),c},rotate_basis(rotor,axis),H.rotate_frame(rotor,o),pixel)

def rotate_cut(rotor: H.HQ,point: PlanePoint) -> Result<&2,&2,MediaCut,PlanePoint>:
  PlanePoint{Plane{n,c},q} = point
  +r = H.hq_admit(rotor)
  check_point(Plane{H.rotate_frame(r,n),c},H.rotate_frame(r,q))

def project(chart: Chart,time: H.Rat,q: H.HQ) -> H.HQ:
  Chart{Plane{H.HQ{nw,+nx,+ny,+nz},c},a,H.HQ{ot,ox,oy,oz},pixel} = chart
  +v = spatial_at(H.wide_add(ot,time),H.hq_admit(q))
  +normal = {H.HQ{H.rat_zero(),nx,ny,nz} : H.HQ}
  residual = H.wide_sub(c,H.work_dot4(H.HQ{nw,nx,ny,nz},v))
  H.finish_hq(H.work_add(v,H.work_scale(H.wide_div(residual,H.work_dot4(normal,normal)),normal)))

type Segment is Data:
  Segment{q: H.HQ,p: H.HQ,gamma: H.Rat,omega: H.HQ,forcing: H.HQ}

def segment(q: H.HQ,p: H.HQ,gamma: H.Rat,omega: H.HQ,forcing: H.HQ) -> Result<&2,&2,MediaCut,Segment>:
  +x = H.hq_admit(q)
  +v = H.hq_admit(p)
  +g = H.rat_admit(gamma)
  +spin = H.hq_admit(omega)
  +f = H.hq_admit(forcing)
  ok = ((H.valid_vector(x) && H.valid_vector(v)) && (H.valid_vector(f) && H.valid_vector(spin))) && (H.rat_le(H.rat_zero(),g) && H.wide_eq(scalar(spin),H.rat_zero()))
  Bool.pick(Result<&2,&2,MediaCut,Segment>,ok,Done{Segment{x,v,g,spin,f}},Fail{BadControl{}})

def acceleration(s: Segment) -> H.HQ:
  Segment{q,p,g,H.HQ{w,i,j,k},f} = s
  H.work_add(H.work_mul(H.HQ{H.rat_neg(g),i,j,k},p),f)

def pos_start(s: Segment) -> H.HQ:
  Segment{q,p,g,w,f} = s
  q

def vel_start(s: Segment) -> H.HQ:
  Segment{q,p,g,w,f} = s
  p

def pos_end(+s: Segment,+h: H.Rat) -> H.HQ:
  H.finish_hq(H.work_add(H.work_add(pos_start(s),H.work_scale(h,vel_start(s))),
    H.work_scale(H.wide_mul(H.rate(2),H.wide_mul(h,h)),acceleration(s))))

def vel_end(+s: Segment,h: H.Rat) -> H.HQ:
  H.finish_hq(H.work_add(vel_start(s),H.work_scale(h,acceleration(s))))

def next_seg(+s: Segment,+h: H.Rat) -> Segment:
  Segment{q,p,g,w,f} = s
  Segment{pos_end(s,h),vel_end(s,h),g,w,f}

def rotate_seg(+r: H.HQ,s: Segment) -> Result<&2,&2,MediaCut,Segment>:
  Segment{q,p,g,w,f} = s
  segment(H.rotate_frame(r,q),H.rotate_frame(r,p),g,H.rotate_frame(r,w),H.rotate_frame(r,f))

type Jet is Data:
  Jet{value: H.HQ,derivative: H.HQ}

def jet_mul(a: Jet,b: Jet) -> Jet:
  Jet{+x,dx} = a
  Jet{+y,dy} = b
  Jet{H.mul(x,y),H.finish_hq(H.work_add(H.work_mul(dx,y),H.work_mul(x,dy)))}

def derivative(j: Jet) -> H.HQ:
  Jet{x,v} = j
  v

# The exact chart is evaluated before dispatch. Only the final pixel-distance
# comparisons use F32. Colors use Base's opaque RGB convention.
def mag_float(m: H.Mag) -> F32:
  match m:
    case H.End{}: 0.0
    case H.Bit{low,t}: (2.0 * mag_float(t) + U32.to_f32(Bool.to_u32(low)) : F32)

def scaled_float(m: H.Mag,+e: Nat) -> F32:
  match m e:
    case v 0n: mag_float(v)
    case H.End{} _: 0.0
    case H.Bit{b,t} 1n+k: (scaled_float(t,k) + F32.mul(U32.to_f32(Bool.to_u32(b)),F32.pow(0.5,F32.from_nat(1n+k))) : F32)

def rat_float(+r: H.Rat) -> F32:
  match r:
    case H.Invalid{e}: F32.div(0.0,0.0)
    case H.Frac{s,n,d}:
      # A wide denominator and numerator may individually exceed F32.
      # Scale them by the same binary exponent before division.
      +exp = Nat.sub(Nat.max(H.width(n),H.width(d)),120n)
      +v = F32.div(scaled_float(n,exp),scaled_float(d,exp))
      Bool.pick(F32,s,F32.neg(v),v)

type Stroke is Data:
  Stroke{x0: F32,y0: F32,x1: F32,y1: F32,radius: F32,color: U32}
  PlaneStroke{x0: F32,y0: F32,x1: F32,y1: F32,radius: F32,color: U32,slope_x: F32,slope_y: F32}

def screen_xy(chart: Chart,q: H.HQ) -> XY:
  Chart{pl,Basis{_,u,v,_,_},o,+s} = chart
  +delta = H.work_sub(q,o)
  XY{H.limit(H.wide_div(H.work_dot4(u,delta),s)),H.limit(H.wide_div(H.work_dot4(v,delta),s))}

def chart_pixel(chart: Chart) -> H.Rat:
  Chart{pl,a,o,s} = chart
  s

def chart_stroke(chart: Chart,x0: F32,y0: F32,x1: F32,y1: F32,r: F32,c: U32) -> Stroke:
  Chart{_,Basis{+d,_,_,dx,dy},_,_} = chart
  PlaneStroke{x0,y0,x1,y1,r,c,rat_float(H.work_dot4(dx,d)),rat_float(H.work_dot4(dy,d))}

# A displacement (u,v) on the plane lifts to (u,v,-gx*u-gy*v).
# Distances and the closest-point parameter use this induced metric.
def stroke_hit(x: F32,y: F32,+a: F32,+b: F32,c: F32,d: F32,r: F32,+gx: F32,+gy: F32) -> Bool:
  +u = F32.sub(c,a)
  +v = F32.sub(d,b)
  +i = F32.sub(x,a)
  +j = F32.sub(y,b)
  +w = (gx * u + gy * v : F32)
  +k = (gx * i + gy * j : F32)
  +length = (u * u + v * v + w * w : F32)
  +h = Bool.pick(F32,F32.is_gt(length,0.0),F32.clamp(F32.div((i * u + j * v + k * w : F32),length),0.0,1.0),0.0)
  F32.is_le((F32.square((i - h * u : F32)) + F32.square((j - h * v : F32)) + F32.square((k - h * w : F32)) : F32),F32.square(r))

def covers(x: F32,y: F32,s: Stroke) -> Bool:
  match s:
    case Stroke{a,b,c,d,r,col}: stroke_hit(x,y,a,b,c,d,r,0.0,0.0)
    case PlaneStroke{a,b,c,d,r,col,gx,gy}: stroke_hit(x,y,a,b,c,d,r,gx,gy)

def stroke_color(s: Stroke) -> U32:
  match s:
    case Stroke{a,b,c,d,r,col}: col
    case PlaneStroke{a,b,c,d,r,col,gx,gy}: col

def paint(+x: F32,+y: F32,strokes: List<&2,Stroke>,bg: U32) -> U32:
  match strokes:
    case Nil{}: bg
    case Con{+s,rest}:
      D.branch(U32,covers(x,y,s),u => stroke_color(s),u => paint(x,y,rest,bg))

def tile(+depth: Nat,+x: F32,+y: F32,span: F32,+strokes: List<&2,Stroke>,+bg: U32) -> Image:
  match depth:
    case 0n: Pix{paint((x + 0.5 : F32),(y + 0.5 : F32),strokes,bg)}
    case 1n+d:
      +s = F32.mul(span,0.5)
      +u = F32.add(x,s)
      +v = F32.add(y,s)
      tl tr bl br = tile(d,x,y,s,strokes,bg) tile(d,u,y,s,strokes,bg) tile(d,x,v,s,strokes,bg) tile(d,u,v,s,strokes,bg)
      Qua{tl,tr,bl,br}

def render_field(+depth: Nat,strokes: List<&2,Stroke>,bg: U32) -> Image:
  tile(depth,0.0,0.0,F32.pow(2.0,F32.from_nat(depth)),strokes,bg)

def sample_image(+depth: Nat,img: Image,+x: U32,+y: U32) -> U32:
  match depth img:
    case _ Pix{c}: c
    case 1n+d Qua{tl,tr,bl,br}:
      +s = U32.shln(1,d)
      +right = U32.is_ge(x,s)
      +down = U32.is_ge(y,s)
      child = Bool.pick(Image,down,Bool.pick(Image,right,br,bl),Bool.pick(Image,right,tr,tl))
      sample_image(d,child,U32.mod(x,s),U32.mod(y,s))
    case 0n Qua{tl,tr,bl,br}: 0

def byte(x: U32,shift: Nat) -> U32:
  U32.and(U32.shrn(x,shift),255)

def raster_rows(fuel: Nat,+depth: Nat,+img: Image,+size: U32,+x: U32,+y: U32,+alpha: Bool) -> List<&2,U32>:
  match fuel:
    case 0n: []
    case 1n+k:
      +c = sample_image(depth,img,x,y)
      +wrap = U32.is_eq(U32.inc(x),size)
      +tail = raster_rows(k,depth,img,size,Bool.pick(U32,wrap,0,U32.inc(x)),U32.add(y,Bool.to_u32(wrap)),alpha)
      byte(c,16n) <> byte(c,8n) <> byte(c,0n) <> Bool.pick(List<&2,U32>,alpha,255 <> tail,tail)

def rgba_raster(+depth: Nat,img: Image) -> Result<&2,&2,MediaCut,List<&2,U32>>:
  D.branch(Result<&2,&2,MediaCut,List<&2,U32>>,Nat.is_lt(depth,16n),u =>
    +side = U32.shln(1,depth)
    Done{raster_rows(U32.to_nat(U32.mul(side,side)),depth,img,side,0,0,True{})},u => Fail{Range{}})

def ascii_bytes(s: String,tail: List<&2,U32>) -> List<&2,U32>:
  match s:
    case SNil{}: tail
    case SCon{c,t}: Char.to_u32(c) <> ascii_bytes(t,tail)

def ppm_raster(+depth: Nat,img: Image) -> Result<&2,&2,MediaCut,List<&2,U32>>:
  D.branch(Result<&2,&2,MediaCut,List<&2,U32>>,Nat.is_lt(depth,16n),u =>
    +s = U32.shln(1,depth)
    +width = U32.show(s)
    Done{ascii_bytes("P6\n" ++ width ++ " " ++ width ++ "\n255\n",raster_rows(U32.to_nat(U32.mul(s,s)),depth,img,s,0,0,False{}))},u => Fail{Range{}})

# A sample is offset binary: 0 = -32768, 32768 = silence, 65535 = +32767.
# On wire the bias bit is toggled to produce the signed little-endian code.
# A difference has a 16-bit low word and a negative sign extension bit.
def PCM16() -> Data:
  Word(16n)

type Delta<-n: Nat> is Data:
  Delta{negative: Bool,low: Word(n)}

def low_word(n: Nat,+x: U32) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+k: WCon{U32.is_ne(U32.and(x,1),0),low_word(k,U32.shr(x))}

def unsigned_word(n: Nat,w: Word(n)) -> U32:
  match n:
    case 0n: 0
    case 1n+k:
      WCon{b,t} = w
      U32.or(Bool.to_u32(b),U32.shl(unsigned_word(k,t)))

def silence() -> PCM16:
  low_word(16n,32768)

def extend_delta(-n: Nat,b: Bool,d: Delta<n>) -> Delta<1n+n>:
  Delta{s,w} = d
  Delta{s,WCon{b,w}}

def carry(+x: Bool,+y: Bool,c: Bool) -> Bool:
  (x && y) || (Bool.xor(x,y) && c)

def subtract_word(n: Nat,x: Word(n),p: Word(n),+borrow: Bool) -> Delta<n>:
  match n:
    case 0n: Delta{borrow,WNil{}}
    case 1n+k:
      WCon{+a,t} = x
      WCon{+b,u} = p
      extend_delta(k,Bool.xor(Bool.xor(a,b),borrow),subtract_word(k,t,u,carry(Bool.not(a),b,borrow)))

def prepend_word(-n: Nat,b: Bool,r: Result<&2,&2,MediaCut,Word(n)>) -> Result<&2,&2,MediaCut,Word(1n+n)>:
  match r:
    case Fail{e}: Fail{e}
    case Done{w}: Done{WCon{b,w}}

def restore_word(n: Nat,d: Delta<n>,p: Word(n),+cin: Bool) -> Result<&2,&2,MediaCut,Word(n)>:
  match n:
    case 0n:
      Delta{s,w} = d
      Bool.pick(Result<&2,&2,MediaCut,Word(0n)>,Bool.xor(s,cin),Fail{Range{}},Done{WNil{}})
    case 1n+k:
      Delta{s,WCon{+b,t}} = d
      WCon{+a,u} = p
      prepend_word(k,Bool.xor(Bool.xor(a,b),cin),restore_word(k,Delta{s,t},u,carry(a,b,cin)))

def encode_from(xs: List<&2,PCM16>,p: PCM16) -> List<&2,Delta<16n>>:
  match xs:
    case Nil{}: []
    case Con{+x,t}: subtract_word(16n,x,p,False{}) <> encode_from(t,x)

def prepend_pcm(x: PCM16,r: Result<&2,&2,MediaCut,List<&2,PCM16>>) -> Result<&2,&2,MediaCut,List<&2,PCM16>>:
  match r:
    case Fail{e}: Fail{e}
    case Done{xs}: Done{x <> xs}

def continue_pcm(r: Result<&2,&2,MediaCut,PCM16>,k: PCM16 -> Result<&2,&2,MediaCut,List<&2,PCM16>>) -> Result<&2,&2,MediaCut,List<&2,PCM16>>:
  match r:
    case Fail{e}: Fail{e}
    case Done{+x}: prepend_pcm(x,k(x))

def decode_from(ds: List<&2,Delta<16n>>,p: PCM16) -> Result<&2,&2,MediaCut,List<&2,PCM16>>:
  match ds:
    case Nil{}: Done{[]}
    case Con{d,t}: continue_pcm(restore_word(16n,d,p,False{}),x => decode_from(t,x))

def pcm_encode(xs: List<&2,PCM16>) -> List<&2,Delta<16n>>:
  encode_from(xs,silence())

def pcm_decode(ds: List<&2,Delta<16n>>) -> Result<&2,&2,MediaCut,List<&2,PCM16>>:
  decode_from(ds,silence())

def le16(+n: U32,tail: List<&2,U32>) -> List<&2,U32>:
  byte(n,0n) <> byte(n,8n) <> tail

def le32(+n: U32,tail: List<&2,U32>) -> List<&2,U32>:
  le16(n,le16(U32.shrn(n,16n),tail))

def pcm_bytes(xs: List<&2,PCM16>) -> List<&2,U32>:
  match xs:
    case Nil{}: []
    case Con{x,t}: le16(U32.xor(unsigned_word(16n,x),32768),pcm_bytes(t))

def pcm_from_bytes(xs: List<&2,U32>,low: Maybe<&2,U32>) -> Result<&2,&2,MediaCut,List<&2,PCM16>>:
  match xs low:
    case Nil{} None{}: Done{[]}
    case Nil{} Some{_}: Fail{BadLength{}}
    case Con{+b,t} None{}:
      D.branch(Result<&2,&2,MediaCut,List<&2,PCM16>>,U32.is_le(b,255),u => pcm_from_bytes(t,Some{b}),u => Fail{Range{}})
    case Con{+b,t} Some{a}:
      D.branch(Result<&2,&2,MediaCut,List<&2,PCM16>>,U32.is_le(b,255),
        u => prepend_pcm(low_word(16n,U32.xor(U32.or(a,U32.shln(b,8n)),32768)),pcm_from_bytes(t,None{})),u => Fail{Range{}})

def wav_header(+bytes: U32,payload: List<&2,U32>) -> List<&2,U32>:
  data = ascii_bytes("data",le32(bytes,payload))
  format = le32(16,le16(1,le16(1,le32(16000,le32(32000,le16(2,le16(16,data)))))))
  ascii_bytes("RIFF",le32(U32.add(bytes,36),ascii_bytes("WAVEfmt ",format)))

def encode_wav_pcm16(+xs: List<&2,PCM16>) -> Result<&2,&2,MediaCut,List<&2,U32>>:
  +n = List.length(&2,PCM16,xs)
  D.branch(Result<&2,&2,MediaCut,List<&2,U32>>,Nat.is_le(n,2147483629n),
    u => Done{wav_header(U32.shl(U32.from_nat(n)),pcm_bytes(xs))},u => Fail{BadLength{}})

# Upper-inclusive binary search for floor(sqrt(x)) over the full U32 domain.
def sqrt_search(+fuel: Nat,+x: U32,+lo: U32,+hi: U32) -> U32:
  match fuel:
    case 0n: lo
    case 1n+k:
      +mid = U32.shr(U32.inc(U32.add(lo,hi)))
      D.branch(U32,U32.is_le(U32.mul(mid,mid),x),u => sqrt_search(k,x,mid,hi),u => sqrt_search(k,x,lo,U32.sub(mid,1)))

def isqrt(x: U32) -> U32:
  sqrt_search(16n,x,0,65535)

def nearest_even(+n: Nat,+d: Nat) -> Nat:
  +q = Nat.div(n,d)
  +r = Nat.double(Nat.mod(n,d))
  Nat.add(q,U32.to_nat(Bool.to_u32(Nat.is_gt(r,d) || (Nat.is_eq(r,d) && U32.is_ne(U32.and(U32.from_nat(q),1),0)))))

def difference_mag(+a: U32,+b: U32) -> U32:
  U32.sub(U32.max(a,b),U32.min(a,b))

def square_diff(x: U32,y: U32) -> Nat:
  +m = difference_mag(x,y)
  U32.to_nat(U32.mul(m,m))

type FilterState is Data:
  FilterState{low: PCM16,nonnegative: Maybe<&2,Bool>}

type BlockSum is Data:
  BlockSum{raw: Nat,low: Nat,high: Nat,crossings: U32}

type AudioFeature is Data:
  AudioFeature{hq: H.HQ,next: FilterState}

def crossed(prev: Maybe<&2,Bool>,sign: Bool) -> U32:
  match prev:
    case None{}: 0
    case Some{b}: Bool.to_u32(Bool.xor(b,sign))

# AUD_HQ/1 = (RMS code, crossings/320, low Q15 energy, high Q15 energy).
# Energy is normalized by full-scale squared. The one-pole coefficient is
# 1/2 and its persisted output is quantized to PCM codes, ties to even.
def energy(sum: Nat) -> H.Rat:
  fraction(False{},U32.from_nat(nearest_even(sum,10485760n)),32768)

def analyze_samples(left: Nat,xs: List<&2,PCM16>,s: FilterState,total: BlockSum) -> Result<&2,&2,MediaCut,AudioFeature>:
  match left xs s total:
    case 0n Nil{} state BlockSum{raw,l,h,z}:
      Done{AudioFeature{H.HQ{number(isqrt(U32.from_nat(Nat.div(raw,320n)))),fraction(False{},z,320),energy(l),energy(h)},state}}
    case 1n+k Con{x,t} FilterState{lp,prev} BlockSum{raw,l,h,z}:
      +v = unsigned_word(16n,x)
      +sign = U32.is_ge(v,32768)
      +low = U32.from_nat(nearest_even(U32.to_nat(U32.add(v,unsigned_word(16n,lp))),2n))
      analyze_samples(k,t,FilterState{low_word(16n,low),Some{sign}},BlockSum{Nat.add(raw,square_diff(v,32768)),Nat.add(l,square_diff(low,32768)),Nat.add(h,square_diff(v,low)),U32.add(z,crossed(prev,sign))})
    case _ _ _ _: Fail{BadLength{}}

def aud_hq(xs: List<&2,PCM16>,state: FilterState) -> Result<&2,&2,MediaCut,AudioFeature>:
  analyze_samples(320n,xs,state,BlockSum{0n,0n,0n,0})

type Knot is Data:
  Knot{envelope: H.HQ,pitch: U32,noise: U32,pole: U32}

  FramedKnot{envelope: H.HQ,frame: H.HQ,pitch: U32,noise: U32,pole: U32}

def rotate_knot(+r: H.HQ,k: Knot) -> Knot:
  match k:
    case Knot{q,p,n,f}: FramedKnot{H.rotate_frame(r,q),r,p,n,f}
    case FramedKnot{q,b,p,n,f}: FramedKnot{H.rotate_frame(r,q),H.mul(r,b),p,n,f}

type SynthState is Data:
  SynthState{phase: U32,seed: U32,low: PCM16}

type AudioChunk is Data:
  AudioChunk{mono: List<&2,PCM16>,stereo: List<&2,F32>,next: SynthState}

type Controls is Data:
  Controls{amp: U32,pitch: U32,noise: U32,pole: U32}

def bounded_ratio(+r: H.Rat,max: U32) -> Bool:
  H.rat_le(H.rat_zero(),r) && H.rat_le(r,number(max))

def round_div_mag(qr: H.Mag & H.Mag,d: H.Mag) -> U32:
  (q,r) = qr
  +a = H.mag_u32(q)
  +cmp = H.mag_cmp(H.bit(False{},r),d)
  U32.add(a,Bool.to_u32(Cmp.is_gt(cmp) || (Cmp.is_eq(cmp) && Bool.not(U32.is_even(a)))))

def round_unsigned(r: H.Rat) -> U32:
  match r:
    case H.Frac{s,n,+d}: round_div_mag(H.mag_divmod(n,d),d)
    case H.Invalid{e}: 0

def knot_controls(q: H.HQ,+p: U32,+n: U32,+f: U32) -> Result<&2,&2,MediaCut,Controls>:
  H.HQ{+r,+z,+l,+h} = q
  ok = (((bounded_ratio(r,32768) && bounded_ratio(z,1)) && (bounded_ratio(l,1) && bounded_ratio(h,1))) && ((U32.is_le(p,8000) && U32.is_le(n,256)) && U32.is_le(f,256)))
  # High-band energy and crossings drive excitation. Low-band energy drives
  # the pole independently of explicit excitation/filter controls.
  mix = U32.min(256,U32.add(n,round_unsigned(H.rat_mul(number(128),H.rat_add(h,z)))))
  pole = U32.min(256,U32.add(f,round_unsigned(H.rat_mul(number(128),l))))
  Bool.pick(Result<&2,&2,MediaCut,Controls>,ok,Done{Controls{round_unsigned(r),p,mix,pole}},Fail{BadControl{}})

def admit_knot(k: Knot) -> Result<&2,&2,MediaCut,Controls>:
  match k:
    case Knot{q,p,n,f}: knot_controls(q,p,n,f)
    case FramedKnot{q,b,p,n,f}: knot_controls(H.rotate_frame(H.conj(b),q),p,n,f)

def mix_code(a: U32,b: U32,+weight: U32,+den: U32) -> U32:
  U32.div(U32.add(U32.mul(a,U32.sub(den,weight)),U32.mul(b,weight)),den)

def interpolate(a: Controls,b: Controls,+step: U32) -> Controls:
  Controls{r,p,n,f} = a
  Controls{s,q,m,g} = b
  Controls{mix_code(r,s,step,320),mix_code(p,q,step,320),mix_code(n,m,step,320),mix_code(f,g,step,320)}

def audio_frame(s: SynthState,c: Controls) -> SynthState:
  SynthState{phase,seed,lp} = s
  Controls{amplitude,pitch,noise,pole} = c
  +p = U32.mod(U32.add(phase,pitch),16000)
  +seed1 = U32.add(U32.mul(seed,1664525),1013904223)
  tri = U32.div(U32.mul(difference_mag(p,8000),65535),8000)
  drive = mix_code(tri,U32.shrn(seed1,16n),noise,256)
  target = mix_code(32768,drive,amplitude,32768)
  out = mix_code(target,unsigned_word(16n,lp),pole,256)
  SynthState{p,seed1,low_word(16n,U32.min(65535,out))}

def emitted_sample(s: SynthState) -> PCM16:
  SynthState{p,seed,x} = s
  x

def float_sample(x: PCM16) -> F32:
  F32.div(F32.sub(U32.to_f32(unsigned_word(16n,x)),32768.0),32768.0)

def synth_loop(fuel: Nat,+i: U32,+a: Controls,+b: Controls,s: SynthState,mono: List<&2,PCM16>,stereo: List<&2,F32>) -> AudioChunk:
  match fuel:
    case 0n: AudioChunk{List.reverse(&2,PCM16,mono),List.reverse(&2,F32,stereo),s}
    case 1n+k:
      +next = audio_frame(s,interpolate(a,b,i))
      +x = emitted_sample(next)
      +v = float_sample(x)
      synth_loop(k,U32.inc(i),a,b,next,x <> mono,v <> v <> stereo)

def synth_admitted(a: Result<&2,&2,MediaCut,Controls>,b: Result<&2,&2,MediaCut,Controls>,s: SynthState) -> Result<&2,&2,MediaCut,AudioChunk>:
  match a b s:
    case Done{x} Done{y} SynthState{p,seed,lp}: Done{synth_loop(320n,0,x,y,SynthState{U32.mod(p,16000),seed,lp},[],[])}
    case Fail{e} _ _: Fail{e}
    case _ Fail{e} _: Fail{e}

def synth_block(a: Knot,b: Knot,s: SynthState) -> Result<&2,&2,MediaCut,AudioChunk>:
  synth_admitted(admit_knot(a),admit_knot(b),s)

# Zippers store the unchanged siblings and binder/stage headers. A path is
# root first (false = only/left child, true = right child). Share references
# are leaves. Drilling is read-only and editing a definition edits its body.
type Crumb is Data:
  TensorLeft{sig: D.Header,right: D.DAG}
  TensorRight{sig: D.Header,left: D.DAG}
  ComposeLeft{sig: D.Header,right: D.DAG}
  ComposeRight{sig: D.Header,left: D.DAG}
  Raised{sig: D.Header,level: Nat}
  Bound{sig: D.Header,params: List<&2,D.Ty>}
  Shared{}
  Staged{sig: D.Header,target: Nat,envelope: Nat}

type Zipper is Data:
  Zipper{focus: D.DAG,parents: List<&2,Crumb>}

def descend(path: D.Bits,node: D.DAG,parents: List<&2,Crumb>) -> Maybe<&2,Zipper>:
  match path node:
    case Nil{} g: Some{Zipper{g,parents}}
    case Con{False{},t} D.Tensor{h,l,r}: descend(t,l,TensorLeft{h,r} <> parents)
    case Con{True{},t} D.Tensor{h,l,r}: descend(t,r,TensorRight{h,l} <> parents)
    case Con{False{},t} D.Compose{h,l,r}: descend(t,l,ComposeLeft{h,r} <> parents)
    case Con{True{},t} D.Compose{h,l,r}: descend(t,r,ComposeRight{h,l} <> parents)
    case Con{False{},t} D.Lift{D.Raise{h,i,g}}: descend(t,g,Raised{h,i} <> parents)
    case Con{False{},t} D.Lift{D.Bind{h,p,g}}: descend(t,g,Bound{h,p} <> parents)
    case Con{False{},t} D.Lift{D.ShareDef{g}}: descend(t,g,Shared{} <> parents)
    case Con{False{},t} D.Stage{h,n,e,g}: descend(t,g,Staged{h,n,e} <> parents)
    case _ _: None{}

def plug(parents: List<&2,Crumb>,g: D.DAG) -> D.DAG:
  match parents:
    case Nil{}: g
    case Con{TensorLeft{h,r},t}: plug(t,D.Tensor{h,g,r})
    case Con{TensorRight{h,l},t}: plug(t,D.Tensor{h,l,g})
    case Con{ComposeLeft{h,r},t}: plug(t,D.Compose{h,g,r})
    case Con{ComposeRight{h,l},t}: plug(t,D.Compose{h,l,g})
    case Con{Raised{h,i},t}: plug(t,D.Lift{D.Raise{h,i,g}})
    case Con{Bound{h,p},t}: plug(t,D.Lift{D.Bind{h,p,g}})
    case Con{Shared{},t}: plug(t,D.Lift{D.ShareDef{g}})
    case Con{Staged{h,n,e},t}: plug(t,D.Stage{h,n,e,g})

type InputKind is Data:
  KeyInput{}
  TextInput{}
  ContactInput{}
  GestureInput{}
  LiteralInput{}

def kind_code(k: InputKind) -> U32:
  match k:
    case KeyInput{}: 0
    case TextInput{}: 1
    case ContactInput{}: 2
    case GestureInput{}: 3
    case LiteralInput{}: 4

def shape_ok(k: InputKind,t: D.Ty) -> Bool:
  match k t:
    case KeyInput{} D.TNat{}: True{}
    case TextInput{} D.Vec{n,D.TByte{}}: True{}
    case ContactInput{} D.Prod{D.THQ{},D.THQ{}}: True{}
    case GestureInput{} D.Prod{D.THQ{},D.THQ{}}: True{}
    case LiteralInput{} _: True{}
    case _ _: False{}

type Revision is Data:
  Revision{ledger: S.Bytes,content: S.Bytes,turn_number: Nat}

def revision_eq(a: Revision,b: Revision) -> Bool:
  Revision{r,g,n} = a
  Revision{s,h,m} = b
  (S.digest_eq(r,s) && S.digest_eq(g,h)) && Nat.is_eq(n,m)

type Root is Data:
  Root{revision: Revision,graph: D.DAG}

def digest_octets(xs: D.Bytes) -> S.Bytes:
  match xs:
    case Nil{}: []
    case Con{w,t}: unsigned_word(8n,w) <> digest_octets(t)

# Keep octets as native U32 on the serialization boundary. In Bend 2.0.40
# native lowering, rebuilding U32 from a partially boxed Word can include
# heap bits. The compression rounds and constants remain the shared SHA core.
def be_octets(+w: U32,t: S.Bytes) -> S.Bytes:
  byte(w,24n) <> byte(w,16n) <> byte(w,8n) <> byte(w,0n) <> t

def four_octets(a: U32,b: U32,c: U32,d: U32) -> U32:
  U32.or(U32.or(U32.shln(a,24n),U32.shln(b,16n)),U32.or(U32.shln(c,8n),d))

def hash_output(s: S.State) -> S.Bytes:
  S.State{a,b,c,d,e,f,g,h} = s
  be_octets(a,be_octets(b,be_octets(c,be_octets(d,be_octets(e,be_octets(f,be_octets(g,be_octets(h,[]))))))))

def empty_schedule() -> S.Schedule16:
  S.Schedule16{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}

def hash_blocks(octets: S.Bytes,remaining: Nat,w: S.Schedule16,+s: S.State) -> S.Bytes:
  match octets remaining:
    case Nil{} _: hash_output(s)
    case Con{a,Con{b,Con{c,Con{d,t}}}} 0n:
      full = S.push(w,four_octets(a,b,c,d))
      hash_blocks(t,15n,empty_schedule(),S.feed(s,S.rounds(S.constants(),full,s)))
    case Con{a,Con{b,Con{c,Con{d,t}}}} 1n+k:
      hash_blocks(t,k,S.push(w,four_octets(a,b,c,d)),s)
    case _ _: []

def content_digest(+octets: S.Bytes) -> S.Bytes:
  +n = List.length(&2,U32,octets)
  zeros = Nat.mod(Nat.sub(119n,Nat.mod(n,64n)),64n)
  length = be_octets(U32.from_nat(Nat.div(n,536870912n)),be_octets(U32.shln(U32.from_nat(n),3n),[]))
  hash_blocks(S.cat(octets,128 <> S.cat(List.replicate(U32,zeros,0),length)),15n,empty_schedule(),S.initial())

def root_digest(g: D.DAG) -> S.Bytes:
  content_digest(ascii_bytes("Near.Hyperplane/1",0 <> digest_octets(D.octets(D.encode_canonical(g)))))

def mounted(canonical: Result<&2,&2,Unit,D.DAG>,anchor: S.Bytes,rev: Nat) -> Result<&2,&2,MediaCut,Root>:
  match canonical:
    case Fail{e}: Fail{BadControl{}}
    case Done{+g}: Done{Root{Revision{anchor,root_digest(g),rev},g}}

def anchor_width(n: Nat,octets: S.Bytes) -> Bool:
  match n octets:
    case 0n Nil{}: True{}
    case 1n+k Con{b,t}: U32.is_le(b,255) && anchor_width(k,t)
    case _ _: False{}

# A pin comes from the owning ledger. It binds both the ledger identity
# and the canonical program exposed by that revision.
def check_mount(pin: Revision,candidate: Result<&2,&2,MediaCut,Root>) -> Result<&2,&2,MediaCut,Root>:
  match candidate:
    case Fail{e}: Fail{e}
    case Done{Root{+rev,g}}:
      D.branch(Result<&2,&2,MediaCut,Root>,revision_eq(pin,rev),u => Done{Root{rev,g}},u => Fail{BadControl{}})

def mount(g: D.DAG,+anchor: S.Bytes,rev: Nat,pin: Revision) -> Result<&2,&2,MediaCut,Root>:
  D.branch(Result<&2,&2,MediaCut,Root>,anchor_width(32n,anchor),
    u => check_mount(pin,mounted(D.canonicalize(g),anchor,rev)),u => Fail{BadControl{}})

type Validity is Data:
  Validity{from_revision: Nat,until_revision: Nat}

def revision_number(r: Revision) -> Nat:
  Revision{_,_,n} = r
  n

def valid_at(v: Validity,+revision: Nat) -> Bool:
  Validity{lo,hi} = v
  Nat.is_le(lo,revision) && Nat.is_lt(revision,hi)

def same_interval(x: Validity,y: Validity) -> Bool:
  Validity{lo,hi} = x
  Validity{a,b} = y
  Nat.is_eq(lo,a) && Nat.is_eq(hi,b)

def interval_text(v: Validity) -> String:
  Validity{lo,hi} = v
  " revisions=[" ++ Nat.show(lo) ++ "," ++ Nat.show(hi) ++ ")"

type HoleOffer is Data:
  HoleOffer{revision: Revision,address: D.Bits,law_version: Nat,cap_id: U32,input_kind: InputKind,shape: D.Ty,validity: Validity}

type Role is Data:
  Role{address: D.Bits,cap_id: U32,input_kind: InputKind}

type HQLabel is Data:
  HQLabel{address: D.Bits,value: H.HQ}

type DrillAddress is Data:
  DrillAddress{revision: Revision,address: D.Bits}

type ConeRow is Data:
  OpenNode{address: D.Bits,source: String,label: Maybe<&2,H.HQ>,holes: List<&2,HoleOffer>}
  Folded{target: DrillAddress}

type ViewPolicy is Data:
  ViewPolicy{budget: Nat,roles: List<&2,Role>,labels: List<&2,HQLabel>}

type EditState is Data:
  EditState{root: Root,offers: List<&2,HoleOffer>,policy: ViewPolicy}

type Cone is Data:
  Cone{rows: List<&2,ConeRow>,state: EditState}

type Visit is Data:
  Visit{reversed: D.Bits,graph: D.DAG}

def node_text(g: D.DAG) -> String:
  match g:
    case D.Tensor{h,l,r}: D.render([D.event(D.TensorTag{},0n,h,[])])
    case D.Compose{h,l,r}: D.render([D.event(D.ComposeTag{},0n,h,[])])
    case D.Lift{D.Raise{h,n,x}}: D.render([D.event(D.LiftTag{},0n,h,D.nat_put(n,[]))])
    case D.Lift{D.Bind{h,+ts,x}}: D.render([D.event(D.LiftTag{},1n,h,D.nat_put(List.length(&2,D.Ty,ts),D.types_put(ts,[])))])
    case D.Lift{D.ShareDef{x}}: D.render([D.Node{D.LiftTag{},D.nat_put(3n,[])}])
    case D.Stage{h,n,e,x}: D.render([D.event(D.StageTag{},0n,h,D.nat_put(n,D.nat_put(e,[])))])
    case other: D.spell_canonical(other)

def children(g: D.DAG,+path: D.Bits,tail: List<&2,Visit>) -> List<&2,Visit>:
  match g:
    case D.Tensor{h,l,r}: Visit{False{} <> path,l} <> Visit{True{} <> path,r} <> tail
    case D.Compose{h,l,r}: Visit{False{} <> path,l} <> Visit{True{} <> path,r} <> tail
    case D.Lift{D.Raise{h,n,g}}: Visit{False{} <> path,g} <> tail
    case D.Lift{D.Bind{h,p,g}}: Visit{False{} <> path,g} <> tail
    case D.Lift{D.ShareDef{g}}: Visit{False{} <> path,g} <> tail
    case D.Stage{h,n,e,g}: Visit{False{} <> path,g} <> tail
    case _: tail

def label_at(labels: List<&2,HQLabel>,+path: D.Bits) -> Maybe<&2,H.HQ>:
  match labels:
    case Nil{}: None{}
    case Con{HQLabel{at,v},t}: D.branch(Maybe<&2,H.HQ>,D.bits_eq(at,path),u => Some{v},u => label_at(t,path))

def roles_at(roles: List<&2,Role>,+p: D.Bits,+r: Revision,+ty: D.Ty) -> List<&2,HoleOffer>:
  match roles:
    case Nil{}: []
    case Con{Role{at,cap,+kind},tail}:
      +rest = roles_at(tail,p,r,ty)
      Bool.pick(List<&2,HoleOffer>,D.bits_eq(at,p) && shape_ok(kind,ty),HoleOffer{r,p,1n,cap,kind,ty,Validity{revision_number(r),1n+revision_number(r)}} <> rest,rest)

def offer(g: D.DAG,p: D.Bits,rev: Revision,roles: List<&2,Role>) -> List<&2,HoleOffer>:
  match g:
    case D.Top0{h,D.Literal{v}}: roles_at(roles,p,rev,D.header_cod(h))
    case _: []

def folded(pending: List<&2,Visit>,+rev: Revision,acc: List<&2,ConeRow>) -> List<&2,ConeRow>:
  match pending:
    case Nil{}: List.reverse(&2,ConeRow,acc)
    case Con{Visit{p,g},t}: folded(t,rev,Folded{DrillAddress{rev,List.reverse(&2,Bool,p)}} <> acc)

def root_revision(r: Root) -> Revision:
  Root{rev,g} = r
  rev

def walk_cone(budget: Nat,pending: List<&2,Visit>,+root: Root,+roles: List<&2,Role>,+labels: List<&2,HQLabel>,acc: List<&2,ConeRow>,published: List<&2,HoleOffer>,policy: ViewPolicy) -> Cone:
  match budget pending:
    case 0n tasks: Cone{folded(tasks,root_revision(root),acc),EditState{root,published,policy}}
    case _ Nil{}: Cone{List.reverse(&2,ConeRow,acc),EditState{root,published,policy}}
    case 1n+b Con{Visit{+revpath,+g},tail}:
      +path = List.reverse(&2,Bool,revpath)
      +hs = offer(g,path,root_revision(root),roles)
      row = {OpenNode{path,node_text(g),label_at(labels,path),hs} : ConeRow}
      walk_cone(b,children(g,revpath,tail),root,roles,labels,row <> acc,List.append(&2,HoleOffer,hs,published),policy)

def project_cone(+budget: Nat,+root_dag: Root,+active_roles: List<&2,Role>,+hq_labels: List<&2,HQLabel>) -> Cone:
  Root{r,g} = root_dag
  walk_cone(budget,[Visit{[],g}],root_dag,active_roles,hq_labels,[],[],ViewPolicy{budget,active_roles,hq_labels})

def has_fold(rows: List<&2,ConeRow>,+rev: Revision,+path: D.Bits) -> Bool:
  match rows:
    case Nil{}: False{}
    case Con{Folded{DrillAddress{r,p}},t}: (revision_eq(r,rev) && D.bits_eq(p,path)) || has_fold(t,rev,path)
    case Con{_,t}: has_fold(t,rev,path)

def read_focus(z: Maybe<&2,Zipper>) -> Result<&2,&2,MediaCut,D.DAG>:
  match z:
    case None{}: Fail{Hidden{}}
    case Some{Zipper{g,p}}: Done{g}

def drill(view: Cone,target: DrillAddress) -> Result<&2,&2,MediaCut,D.DAG>:
  Cone{rows,EditState{Root{r,g},hs,policy}} = view
  DrillAddress{+v,+p} = target
  D.branch(Result<&2,&2,MediaCut,D.DAG>,revision_eq(r,v) && has_fold(rows,v,p),u => read_focus(descend(p,g,[])),u => Fail{Hidden{}})

def hole_text(h: HoleOffer) -> String:
  HoleOffer{Revision{r,g,n},p,v,c,k,t,interval} = h
  "- " ++ Nat.show(n) ++ "/" ++ S.digest_to_hex(r) ++ "/" ++ S.digest_to_hex(g) ++ "/" ++ D.field_text(p,"") ++ " law=" ++ Nat.show(v) ++ " cap=" ++ U32.show(c) ++ " kind=" ++ U32.show(kind_code(k)) ++ " type=" ++ D.field_text(D.ty_put(t,[]),"") ++ interval_text(interval)

def hole_eq(a: HoleOffer,b: HoleOffer) -> Bool:
  HoleOffer{r,p,l,c,k,t,x} = a
  HoleOffer{s,q,m,d,j,u,y} = b
  ((revision_eq(r,s) && D.bits_eq(p,q)) && (Nat.is_eq(l,m) && U32.is_eq(c,d))) && (U32.is_eq(kind_code(k),kind_code(j)) && D.ty_eq(t,u)) && same_interval(x,y)

def has_offer(hs: List<&2,HoleOffer>,+h: HoleOffer) -> Bool:
  match hs:
    case Nil{}: False{}
    case Con{x,t}: hole_eq(x,h) || has_offer(t,h)

type Request is Data:
  Edit{hole: HoleOffer,kind: InputKind,value: D.Value}

type Turn is Data:
  Bottom{unchanged: EditState}
  Applied{next: EditState,patch: Request}

def is_current(s: EditState,e: Request) -> Bool:
  EditState{Root{+r,g},hs,policy} = s
  Edit{HoleOffer{q,p,l,c,k,t,interval},j,v} = e
  revision_eq(r,q) && valid_at(interval,revision_number(r))

def is_offered(s: EditState,e: Request) -> Bool:
  EditState{root,hs,policy} = s
  Edit{h,k,v} = e
  has_offer(hs,h)

def view_state(c: Cone) -> EditState:
  Cone{rows,s} = c
  s

def refresh(s: EditState,r: Root) -> EditState:
  EditState{old,hs,ViewPolicy{b,roles,labels}} = s
  view_state(project_cone(b,r,roles,labels))

def commit_edit(r: Result<&2,&2,MediaCut,Root>,old: EditState) -> Result<&2,&2,MediaCut,EditState>:
  match r:
    case Fail{reason}: Fail{reason}
    case Done{root}: Done{refresh(old,root)}

def replace_focus(z: Maybe<&2,Zipper>,+old: EditState,req: Request) -> Result<&2,&2,MediaCut,EditState>:
  match z old req:
    case Some{Zipper{D.Top0{+h,D.Literal{prior}},parents}} EditState{Root{Revision{r,g,n},node},hs,policy} Edit{HoleOffer{rev,p,version,cap,+k,+t,_},+j,+v}:
      ok = (((Nat.is_eq(version,1n) && U32.is_eq(kind_code(k),kind_code(j))) && shape_ok(k,t)) && D.ty_eq(t,D.header_cod(h))) && D.inhabits(v,t)
      D.branch(Result<&2,&2,MediaCut,EditState>,ok,u => commit_edit(mounted(D.canonicalize(plug(parents,D.Top0{h,D.Literal{v}})),r,1n+n),old),u => Fail{BadControl{}})
    case _ _ _: Fail{Hidden{}}

def edit_path(+s: EditState,+e: Request) -> Result<&2,&2,MediaCut,EditState>:
  EditState{Root{r,g},hs,policy} = s
  Edit{HoleOffer{rev,p,l,c,k,t,_},j,v} = e
  replace_focus(descend(p,g,[]),s,e)

def finish_turn(out: Result<&2,&2,MediaCut,EditState>,old: EditState,e: Request) -> Turn:
  match out:
    case Fail{why}: Bottom{old}
    case Done{next}: Applied{next,e}

def turn_checked(current: Bool,advertised: Bool,+s: EditState,+e: Request) -> Turn:
  match current advertised:
    case True{} True{}: finish_turn(edit_path(s,e),s,e)
    case _ _: Bottom{s}

def turn(+s: EditState,+e: Request) -> Turn:
  turn_checked(is_current(s,e),is_offered(s,e),s,e)

def replay_next(t: Turn,more: EditState -> Turn) -> Turn:
  match t:
    case Bottom{s}: Bottom{s}
    case Applied{s,e}: more(s)

def replay_many(patches: List<&2,Request>,initial: EditState) -> Turn:
  match patches:
    case Nil{}: Bottom{initial}
    case Con{e,Nil{}}: turn(initial,e)
    case Con{e,rest}: replay_next(turn(initial,e),s => replay_many(rest,s))


def replay(initial: EditState,patch: Request) -> Turn:
  replay_many([patch],initial)

# IEEE binary32 to a reduced exact rational, including subnormals. NaNs and
# infinities cannot name a chart position. Shift counts are bounded by 149.
def mag_shift(n: Nat,m: H.Mag) -> H.Mag:
  match n:
    case 0n: m
    case 1n+k: H.bit(False{},mag_shift(k,m))

def screen_rat(x: F32) -> H.Rat:
  F32{bits} = x
  +w = {U32{bits} : U32}
  +exp = U32.and(U32.shrn(w,23n),255)
  sign = U32.is_ge(w,2147483648)
  +mant = H.mag_word(24n,U32.or(U32.and(w,8388607),Bool.pick(U32,U32.is_zero(exp),0,8388608)))
  +ex = U32.max(exp,1)
  Bool.pick(H.Rat,U32.is_eq(exp,255),H.Invalid{H.BadPayload{}},
    H.reduce(sign,mag_shift(U32.to_nat(U32.sub(U32.max(ex,150),150)),mant),mag_shift(U32.to_nat(U32.sub(150,U32.min(ex,150))),H.one_mag())))

def dag_fraction(r: H.Rat) -> D.Rational:
  match r:
    case H.Frac{s,n,d}: D.Fraction{D.signed_bits(s,n),D.positive_bits(d)}
    case H.Invalid{e}: D.Fraction{D.Zed{},D.End{}}

def dag_hq(q: H.HQ) -> D.Value:
  H.HQ{w,x,y,z} = q
  D.VHQ{dag_fraction(w),dag_fraction(x),dag_fraction(y),dag_fraction(z)}

def checked_jet(j: Jet) -> Maybe<&2,D.Value>:
  Jet{+x,+v} = j
  D.branch(Maybe<&2,D.Value>,H.valid_vector(x) && H.valid_vector(v),u => Some{D.VPair{dag_hq(x),dag_hq(v)}},u => None{})

def octet_value(b: U32,t: D.Value) -> D.Value:
  D.VCons{D.VByte{low_word(8n,b)},t}

def continuation(b: U32,shift: Nat) -> U32:
  U32.or(128,U32.and(U32.shrn(b,shift),63))

def utf_char(+v: U32,+tail: D.Value) -> D.Value:
  D.branch(D.Value,U32.is_le(v,127),u => octet_value(v,tail),
    u => D.branch(D.Value,U32.is_le(v,2047),u => octet_value(U32.or(192,U32.shrn(v,6n)),octet_value(continuation(v,0n),tail)),
      u => D.branch(D.Value,U32.is_le(v,65535),u => octet_value(U32.or(224,U32.shrn(v,12n)),octet_value(continuation(v,6n),octet_value(continuation(v,0n),tail))),
        u => octet_value(U32.or(240,U32.shrn(v,18n)),octet_value(continuation(v,12n),octet_value(continuation(v,6n),octet_value(continuation(v,0n),tail)))))))

def unicode_tail(+v: U32,t: Maybe<&2,D.Value>) -> Maybe<&2,D.Value>:
  match t:
    case None{}: None{}
    case Some{x}:
      Bool.pick(Maybe<&2,D.Value>,U32.is_le(v,1114111) && (U32.is_lt(v,55296) || U32.is_gt(v,57343)),Some{utf_char(v,x)},None{})

def utf8(fuel: Nat,s: String) -> Maybe<&2,D.Value>:
  match fuel s:
    case _ SNil{}: Some{D.VNil{}}
    case 0n _: None{}
    case 1n+k SCon{c,t}: unicode_tail(Char.to_u32(c),utf8(k,t))

type Finger is Data:
  Finger{id: U32,time: U32,jet: Jet}

type Capture is Data:
  Idle{}
  Single{hole: HoleOffer,first: Finger}
  Double{hole: HoleOffer,first: Finger,second: Finger}

type Interaction is Data:
  Waiting{state: EditState,capture: Capture}
  Answer{result: Turn}

def submitted(s: EditState,h: HoleOffer,k: InputKind,v: Maybe<&2,D.Value>) -> Interaction:
  match v:
    case None{}: Answer{Bottom{s}}
    case Some{x}: Answer{turn(s,Edit{h,k,x})}

def eligible_capture(s: EditState,+h: HoleOffer) -> Bool:
  EditState{Root{+rev,g},hs,policy} = s
  HoleOffer{r,p,l,c,k,t,interval} = h
  (valid_at(interval,revision_number(rev)) && (revision_eq(rev,r) && has_offer(hs,h))) && (U32.is_eq(kind_code(k),2) || U32.is_eq(kind_code(k),3))

def gesture(h: HoleOffer) -> Bool:
  HoleOffer{r,p,l,c,k,t,_} = h
  U32.is_eq(kind_code(k),3)

def finger_id(f: Finger) -> U32:
  Finger{id,t,j} = f
  id

def new_contact(cap: Capture,+s: EditState,+h: HoleOffer,+f: Finger) -> Interaction:
  match cap:
    case Idle{}: Waiting{s,Single{h,f}}
    case Single{old,+first}:
      ok = (hole_eq(old,h) && gesture(h)) && U32.is_ne(finger_id(first),finger_id(f))
      Bool.pick(Interaction,ok,Waiting{s,Double{h,first,f}},Answer{Bottom{s}})
    case Double{old,a,b}: Answer{Bottom{s}}

def advance_contact(+f: Finger,+q: H.HQ,+time: U32) -> Maybe<&2,Finger>:
  Finger{id,old,Jet{+p,prior}} = f
  +dt = U32.sub(time,old)
  D.branch(Maybe<&2,Finger>,U32.is_zero(dt),u => Bool.pick(Maybe<&2,Finger>,H.hq_eq(p,q),Some{f},None{}),
    u => D.branch(Maybe<&2,Finger>,U32.is_le(dt,60000),
      u => Some{Finger{id,time,Jet{q,H.finish_hq(H.work_scale(fraction(False{},1000,dt),H.work_sub(q,p)))}}},u => None{}))

def contact_jet(f: Finger) -> Jet:
  Finger{id,t,j} = f
  j

def publish_single(release: Bool,s: EditState,+h: HoleOffer,updated: Maybe<&2,Finger>) -> Interaction:
  match release updated:
    case _ None{}: Answer{Bottom{s}}
    case False{} Some{f}: Waiting{s,Single{h,f}}
    case True{} Some{f}: submitted(s,h,ContactInput{},checked_jet(contact_jet(f)))

def publish_double(release: Bool,s: EditState,h: HoleOffer,a: Maybe<&2,Finger>,b: Maybe<&2,Finger>) -> Interaction:
  match release a b:
    case False{} Some{x} Some{y}: Waiting{s,Double{h,x,y}}
    case True{} Some{x} Some{y}: submitted(s,h,GestureInput{},checked_jet(jet_mul(contact_jet(x),contact_jet(y))))
    case _ _ _: Answer{Bottom{s}}

def update_contact(cap: Capture,+s: EditState,+h: HoleOffer,+id: U32,+time: U32,+q: H.HQ,+release: Bool) -> Interaction:
  match cap:
    case Idle{}: Answer{Bottom{s}}
    case Single{old,+f}:
      D.branch(Interaction,hole_eq(old,h) && U32.is_eq(id,finger_id(f)),u => publish_single(release,s,h,advance_contact(f,q,time)),u => Answer{Bottom{s}})
    case Double{old,+a,+b}:
      D.branch(Interaction,hole_eq(old,h),u => D.branch(Interaction,U32.is_eq(id,finger_id(a)),
        u => publish_double(release,s,h,advance_contact(a,q,time),Some{b}),
        u => D.branch(Interaction,U32.is_eq(id,finger_id(b)),u => publish_double(release,s,h,Some{a},advance_contact(b,q,time)),u => Answer{Bottom{s}})),u => Answer{Bottom{s}})

def pointer(+s: EditState,+cap: Capture,+h: HoleOffer,+chart: Chart,frame_time: H.Rat,x: F32,y: F32,+id: U32,+t: U32,start: Bool,release: Bool) -> Interaction:
  # Gesture multiplication uses coordinates relative to the transported chart origin.
  origin = screen_point(chart,H.rat_zero(),H.rat_zero(),H.rat_zero())
  +q = H.sub(screen_point(chart,frame_time,screen_rat(x),screen_rat(y)),origin)
  D.branch(Interaction,eligible_capture(s,h) && H.valid_vector(q),u => D.branch(Interaction,start,
    u => new_contact(cap,s,h,Finger{id,t,Jet{q,H.hq_zero()}}),u => update_contact(cap,s,h,id,t,q,release)),u => Answer{Bottom{s}})

def text_commit(+s: EditState,+h: HoleOffer,text: String) -> Interaction:
  match h:
    case HoleOffer{r,p,l,c,TextInput{},D.Vec{bound,D.TByte{}},_}: submitted(s,h,TextInput{},utf8(bound,text))
    case _: Answer{Bottom{s}}

def pull(event: Event,+s: EditState,cap: Capture,h: HoleOffer,chart: Chart,time: H.Rat) -> Interaction:
  match event:
    case Key{code,True{}}: submitted(s,h,KeyInput{},Some{D.VNat{D.positive_bits(H.mag_inc(H.mag_word(32n,code)))}})
    case Key{code,False{}}: Waiting{s,cap}
    case Text{v}: text_commit(s,h,v)
    case Press{id,tool,x,y,t,button,+down}:
      D.branch(Interaction,U32.is_zero(button),u => pointer(s,cap,h,chart,time,x,y,id,t,down,Bool.not(down)),u => Answer{Bottom{s}})
    case Move{id,tool,x,y,t}: pointer(s,cap,h,chart,time,x,y,id,t,False{},False{})
    case Lost{id}: Waiting{s,Idle{}}
    case Leave{id}: Waiting{s,Idle{}}
    case Focus{False{}}: Waiting{s,Idle{}}
    case Close{}: Waiting{s,Idle{}}
    case _: Answer{Bottom{s}}

# Liang–Barsky in rational screen coordinates. Radius padding preserves
# visible caps whose centerline lies just beyond the viewport boundary.
type Interval is Data:
  Outside{}
  Within{enter: H.Rat,exit: H.Rat}
  ClipError{reason: H.Cut}

def rat_min(+a: H.Rat,+b: H.Rat) -> H.Rat:
  Bool.pick(H.Rat,H.wide_lt(a,b),a,b)

def rat_max(+a: H.Rat,+b: H.Rat) -> H.Rat:
  Bool.pick(H.Rat,H.wide_lt(a,b),b,a)

def cut_interval(+a: H.Rat,+b: H.Rat) -> Interval:
  match a b:
    case H.Invalid{e} _: ClipError{e}
    case _ H.Invalid{e}: ClipError{e}
    case x y: Bool.pick(Interval,H.wide_lt(y,x),Outside{},Within{x,y})

def clip_axis(window: Interval,+origin: H.Rat,+delta: H.Rat,+lo: H.Rat,+hi: H.Rat) -> Interval:
  match window:
    case Outside{}: Outside{}
    case ClipError{e}: ClipError{e}
    case Within{+a,+b}:
      +left = H.wide_div(H.wide_sub(lo,origin),delta)
      +right = H.wide_div(H.wide_sub(hi,origin),delta)
      D.branch(Interval,H.wide_eq(delta,H.rat_zero()),u => Bool.pick(Interval,H.wide_lt(origin,lo) || H.wide_lt(hi,origin),Outside{},Within{a,b}),
        u => cut_interval(rat_max(a,rat_min(left,right)),rat_min(b,rat_max(left,right))))

def valid_float(x: F32) -> Bool:
  F32{b} = x
  U32.is_ne(U32.and(U32.shrn(U32{b},23n),255),255)

def clipped_field(interval: Interval,chart: Chart,+x: H.Rat,+y: H.Rat,+dx: H.Rat,+dy: H.Rat,r: H.Rat,c: U32) ->
  Result<&2,&2,MediaCut,Maybe<&2,Stroke>>:
  match interval:
    case Outside{}: Done{None{}}
    case ClipError{e}: Fail{Arithmetic{e}}
    case Within{+a,+b}:
      +x0 = rat_float(H.wide_add(x,H.wide_mul(a,dx)))
      +y0 = rat_float(H.wide_add(y,H.wide_mul(a,dy)))
      +x1 = rat_float(H.wide_add(x,H.wide_mul(b,dx)))
      +y1 = rat_float(H.wide_add(y,H.wide_mul(b,dy)))
      +radius = rat_float(r)
      Bool.pick(Result<&2,&2,MediaCut,Maybe<&2,Stroke>>,((valid_float(x0) && valid_float(y0)) && (valid_float(x1) && valid_float(y1))) && valid_float(radius),
        Done{Some{chart_stroke(chart,x0,y0,x1,y1,radius,c)}},Fail{Range{}})

# Unclipped offscreen export shares the interval evaluator with viewport
# rendering. Both reject coordinates outside the pixel backend's range.
def sweep_xy(chart: Chart,a: XY,b: XY,+r: H.Rat,color: U32) -> Result<&2,&2,MediaCut,Maybe<&2,Stroke>>:
  XY{+x,+y} = a
  XY{u,v} = b
  D.branch(Result<&2,&2,MediaCut,Maybe<&2,Stroke>>,H.rat_le(H.rat_zero(),r),
    k => clipped_field(Within{H.rat_zero(),H.rat_one()},chart,x,y,H.wide_sub(u,x),H.wide_sub(v,y),r,color),k => Fail{Range{}})

def swept_stroke(+chart: Chart,+time: H.Rat,q: H.HQ,p: H.HQ,r: H.Rat,color: U32) -> Result<&2,&2,MediaCut,Maybe<&2,Stroke>>:
  sweep_xy(chart,screen_xy(chart,project(chart,time,q)),screen_xy(chart,project(chart,time,p)),H.rat_div(r,chart_pixel(chart)),color)

def clip_xy(chart: Chart,a: XY,b: XY,+r: H.Rat,size: U32,color: U32) -> Result<&2,&2,MediaCut,Maybe<&2,Stroke>>:
  XY{+x,+y} = a
  XY{+u,+v} = b
  +lo = H.wide_neg(r)
  +hi = H.wide_add(number(size),r)
  +dx = H.wide_sub(u,x)
  +dy = H.wide_sub(v,y)
  +fault = H.first_cut(H.failure(H.HQ{x,y,u,v}),H.scalar_cut(r))
  D.branch(Result<&2,&2,MediaCut,Maybe<&2,Stroke>>,Maybe.is_some(&2,H.Cut,fault) || H.wide_lt(r,H.rat_zero()),
    k => Fail{Range{}},k => clipped_field(clip_axis(clip_axis(Within{H.rat_zero(),H.rat_one()},x,dx,lo,hi),y,dy,lo,hi),chart,x,y,dx,dy,r,color))

def clipped_stroke(+chart: Chart,+time: H.Rat,q: H.HQ,p: H.HQ,r: H.Rat,side: U32,color: U32) -> Result<&2,&2,MediaCut,Maybe<&2,Stroke>>:
  clip_xy(chart,screen_xy(chart,project(chart,time,q)),screen_xy(chart,project(chart,time,p)),H.rat_div(r,chart_pixel(chart)),side,color)

def sweep_tail(piece: Result<&2,&2,MediaCut,Maybe<&2,Stroke>>,tail: Result<&2,&2,MediaCut,List<&2,Stroke>>) -> Result<&2,&2,MediaCut,List<&2,Stroke>>:
  match piece tail:
    case Fail{e} _: Fail{e}
    case _ Fail{e}: Fail{e}
    case Done{None{}} Done{xs}: Done{xs}
    case Done{Some{s}} Done{xs}: Done{s <> xs}

def sweep_steps(left: Nat,+i: U32,+dt: H.Rat,+seg: Segment,start: H.HQ,+chart: Chart,+time: H.Rat,+radius: H.Rat,+side: U32,+color: U32) -> Result<&2,&2,MediaCut,List<&2,Stroke>>:
  match left:
    case 0n: Done{[]}
    case 1n+k:
      +end = pos_end(seg,H.wide_mul(number(i),dt))
      sweep_tail(clipped_stroke(chart,time,start,end,radius,side,color),sweep_steps(k,U32.inc(i),dt,seg,end,chart,time,radius,side,color))

# Emit chords of the same quadratic jet, with both ends sampled at exact
# parameter values. A coincident pair produces a dot.
def prepare_sweep(+pieces: Nat,+depth: Nat,+seg: Segment,+h: H.Rat,chart: Chart,time: H.Rat,radius: H.Rat,color: U32) -> Result<&2,&2,MediaCut,List<&2,Stroke>>:
  ok = ((Nat.is_le(1n,pieces) && Nat.is_le(pieces,4096n)) && Nat.is_le(depth,12n)) && H.rat_le(H.rat_zero(),h)
  D.branch(Result<&2,&2,MediaCut,List<&2,Stroke>>,ok,u => sweep_steps(pieces,1,H.wide_div(h,number(U32.from_nat(pieces))),seg,pos_start(seg),chart,time,radius,U32.shln(1,depth),color),u => Fail{BadControl{}})

# Canonical patch envelope. Resolve the exact published descriptor before
# decoding its typed literal. Presentation bytes cannot install a capability.
def patch_prefix(h: HoleOffer) -> S.Bytes:
  ascii_bytes("NHP1 " ++ hole_text(h) ++ "\n",[])

def patch_bytes(req: Request) -> Result<&2,&2,MediaCut,S.Bytes>:
  Edit{+h,j,+v} = req
  HoleOffer{r,p,l,c,+k,+t,_} = h
  ok = (U32.is_eq(kind_code(j),kind_code(k)) && shape_ok(k,t)) && D.inhabits(v,t)
  D.branch(Result<&2,&2,MediaCut,S.Bytes>,ok,u => Done{List.append(&2,U32,patch_prefix(h),
    digest_octets(D.octets(D.encode_canonical(D.Top0{D.Sig{0n,0n,D.TUnit{},t},D.Literal{v}}))))},u => Fail{BadControl{}})

def strip_prefix(prefix: S.Bytes,bytes: S.Bytes) -> Maybe<&2,S.Bytes>:
  match prefix bytes:
    case Nil{} tail: Some{tail}
    case Con{x,p} Con{y,t}: D.branch(Maybe<&2,S.Bytes>,U32.is_eq(x,y),u => strip_prefix(p,t),u => None{})
    case _ _: None{}

def wire_octets(xs: S.Bytes) -> D.Bytes:
  match xs:
    case Nil{}: []
    case Con{x,t}: low_word(8n,x) <> wire_octets(t)

def parse_patch(g: Result<&2,&2,Unit,D.DAG>,+h: HoleOffer,+s: EditState) -> Turn:
  match g h:
    case Done{D.Top0{D.Sig{0n,0n,D.TUnit{},t},D.Literal{v}}} HoleOffer{r,p,l,c,k,ty,_}:
      D.branch(Turn,D.ty_eq(t,ty),u => turn(s,Edit{h,k,v}),u => Bottom{s})
    case _ _: Bottom{s}

def read_patch(rest: Maybe<&2,S.Bytes>,h: HoleOffer,+s: EditState,next: Unit -> Turn) -> Turn:
  match rest:
    case None{}: next(Unit{})
    case Some{+xs}:
      D.branch(Turn,List.all(~&2,~U32,~(b => U32.is_le(b,255)),xs),u => parse_patch(D.parse_bytes(wire_octets(xs)),h,s),u => Bottom{s})

def match_patch(hs: List<&2,HoleOffer>,+s: EditState,+bytes: S.Bytes) -> Turn:
  match hs:
    case Nil{}: Bottom{s}
    case Con{+h,t}: read_patch(strip_prefix(patch_prefix(h),bytes),h,s,u => match_patch(t,s,bytes))

def replay_bytes(+s: EditState,bytes: S.Bytes) -> Turn:
  EditState{r,hs,policy} = s
  match_patch(hs,s,bytes)

def show_holes(xs: List<&2,HoleOffer>,tail: String) -> String:
  match xs:
    case Nil{}: tail
    case Con{h,t}: hole_text(h) ++ "\n" ++ show_holes(t,tail)

def show_label(tag: Maybe<&2,H.HQ>) -> String:
  match tag:
    case None{}: ""
    case Some{q}: " HQ=" ++ D.field_text(D.value_put(dag_hq(q),False{},[]),"")

def show_rows(rows: List<&2,ConeRow>) -> String:
  match rows:
    case Nil{}: ""
    case Con{OpenNode{p,source,label,hs},t}: D.field_text(p,"") ++ " " ++ source ++ show_label(label) ++ "\n" ++ show_holes(hs,show_rows(t))
    case Con{Folded{DrillAddress{Revision{r,g,n},p}},t}: "↑ " ++ Nat.show(n) ++ "/" ++ S.digest_to_hex(r) ++ "/" ++ S.digest_to_hex(g) ++ "/" ++ D.field_text(p,"") ++ "\n" ++ show_rows(t)

def cone_text(view: Cone) -> String:
  Cone{rows,state} = view
  show_rows(rows)

# Base reports queue depth after each write. An empty write samples the
# device without consuming the block. A single owner submits 320 frames
# only below the 640-frame low-water mark, leaving room in the 4096 queue.
type QueueReceipt is Data:
  Deferred{queued: U32}
  Submitted{frames: U32,before: U32,after: U32,max_dropped: U32}
  Malformed{}

def audio_open() -> IO(Result<&1,&1,U32 & String,Audio>):
  Audio.open(16000)

def queue_receipt(before: U32,port: Audio & U32) -> Audio & QueueReceipt:
  (next,after) = port
  (next,Submitted{320,before,after,0})

def queue_at(low: Bool,audio: Audio,before: U32,batch: List<&2,F32>) -> IO(Audio & QueueReceipt):
  match low:
    case False{}: IO.pure(Audio & QueueReceipt,(audio,Deferred{before}))
    case True{}:
      do IO<Audio & QueueReceipt>:
        port : Audio & U32 <- Audio.write(audio,batch)
        return queue_receipt(before,port)

def queue_observed(port: Audio & U32,batch: List<&2,F32>) -> IO(Audio & QueueReceipt):
  (audio,+before) = port
  queue_at(U32.is_le(before,640),audio,before,batch)

def queue_valid(valid: Bool,audio: Audio,samples: List<&2,F32>) -> IO(Audio & QueueReceipt):
  match valid:
    case False{}: IO.pure(Audio & QueueReceipt,(audio,Malformed{}))
    case True{}:
      do IO<Audio & QueueReceipt>:
        probe : Audio & U32 <- Audio.write(audio,[])
        queue_observed(probe,samples)

def queue_block(audio: Audio,block: AudioChunk) -> IO(Audio & QueueReceipt):
  AudioChunk{pcm,+samples,state} = block
  queue_valid(Nat.is_eq(List.length(&2,PCM16,pcm),320n) && Nat.is_eq(List.length(&2,F32,samples),640n),audio,samples)
