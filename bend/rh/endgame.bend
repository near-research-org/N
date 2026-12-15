import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../volume/selection.bend as S
import ./selection_cost.bend as C
import ./batch_ceiling.bend as J
import ./return.bend as H
import ./places.bend as Z
import ./index_cost.bend as I
import ./recombine.bend as R
import ../math/profile.bend as F
import ./height.bend as V
import ./embeddings.bend as Emb
import ./prime_window.bend as W
import ./normalize.bend as N
import ./short_cost.bend as K
import ../math/products.bend as A
import ../math/sums.bend as Sum

# Scale and family are independent until the selector stops. At that
# instant t and r come from its actual history and the history supplies
# the chosen rows. Their span can be larger than the selected images.
def Family(+d: Nat,p: B.Bits,l: Nat,b: Nat,x: Nat,rp: Nat,rm: Nat,z: Nat,r: Nat) -> Type:
  &n:Nat -> &s:Nat -> &delta:Nat -> &g:Nat -> &yp:Nat -> &ym:Nat ->
    ({Nat.add(n,s) == d : Nat} &
     (M.Le(Nat.mul(s,B.value(p)),r) &
      (M.Le(delta,Nat.mul(z,b)) & H.Heights(d,n,s,l,x,delta,g,yp,ym,rp,rm))))

def Finish(ok: S.States,+d: Nat,v: Nat,p: B.Bits,e: B.Bits,l: Nat,b: Nat,x: Nat,
           rp: Nat,rm: Nat) -> Type:
  @+t:Nat -> @+r:Nat -> M.Le(r,C.stop(d,e)) -> ok(t,r) ->
    Family(d,p,l,b,x,rp,rm,Nat.mul(t,v),r)

def limit(l: Nat,q: Nat,c: Nat) -> Nat: Nat.mul(H.ceiling(q,c),l)

def settle(+d: Nat,+p: B.Bits,+e: B.Bits,+l: Nat,+b: Nat,+x: Nat,+q: Nat,+c: Nat,
           +k: Nat,+rp: Nat,+rm: Nat,+z: Nat,+r: Nat,
           pos: M.Le(1n,d),scale: C.Scale(p,e,l,b,x,q,c,k),
           count: M.Le(z,Nat.mul(d,k)),low: M.Le(r,C.stop(d,e)),
           family: Family(d,p,l,b,x,rp,rm,z,r)) ->
  M.Le(rp,Nat.add(rm,limit(l,q,c))):
  (+n,one) = family
  (+s,two) = one
  (+delta,three) = two
  (+g,four) = three
  (+yp,five) = four
  (+ym,six) = five
  (dim,ranks) = six
  (rank,rest) = ranks
  (local,heights) = rest
  H.bound(d,n,s,l,x,delta,g,yp,ym,rp,rm,q,c,pos,dim,heights,
    C.bound(d,p,e,l,b,x,q,c,k,s,delta,z,r,scale,count,low,rank,local))

# Any accepted selection can pay by its rounded batch count.
def rounded(-ok: S.States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
            +l: Nat,+b: Nat,+x: Nat,+q: Nat,+c: Nat,+rp: Nat,+rm: Nat,
            pos: M.Le(1n,d),scale: C.Scale(p,e,l,b,x,q,c,C.rounded(p,e)),
            selected: S.Covered(ok,d,v,p,e),finish: Finish(ok,d,v,p,e,l,b,x,rp,rm)) ->
  M.Le(rp,Nat.add(rm,limit(l,q,c))):
  (+t,h) = selected
  (+r,both) = h
  (state,checks) = both
  (low,count) = checks
  M.twice(Nat.is_le(r,C.stop(d,e)),low,M.Le(rp,Nat.add(rm,limit(l,q,c))),a => z =>
    settle(d,p,e,l,b,x,q,c,C.rounded(p,e),rp,rm,Nat.mul(t,v),r,
      pos,scale,J.bound(d,v,t,p,e,count),a,finish(t,r,z,state)))

# Keep any extra observations made on the very selection used by
# settle. The continuation can spend its family certificate once.
def with_tight(-T: Type,-ok: S.States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
               +l: Nat,+b: Nat,+x: Nat,+q: Nat,+c: Nat,+rp: Nat,+rm: Nat,
               pos: M.Le(1n,d),scale: C.Scale(p,e,l,b,x,q,c,C.tight(p,e)),
               selected: S.Tight(ok,d,v,p,e),
               finish: @+t:Nat -> @+r:Nat -> M.Le(r,C.stop(d,e)) -> ok(t,r) ->
                 (Family(d,p,l,b,x,rp,rm,Nat.mul(t,v),r) -> M.Le(rp,Nat.add(rm,limit(l,q,c)))) -> T) -> T:
  (+t,h) = selected
  (+r,both) = h
  (path,checks) = both
  (state,count) = path
  (low,_) = checks
  M.twice(Nat.is_le(r,C.stop(d,e)),low,T,a => z =>
    finish(t,r,z,state,family => settle(d,p,e,l,b,x,q,c,C.tight(p,e),rp,rm,Nat.mul(t,v),r,
      pos,scale,C.before_rounding(d,v,t,p,e,count),a,family)))

def tight(-ok: S.States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
          +l: Nat,+b: Nat,+x: Nat,+q: Nat,+c: Nat,+rp: Nat,+rm: Nat,
          pos: M.Le(1n,d),scale: C.Scale(p,e,l,b,x,q,c,C.tight(p,e)),
          selected: S.Tight(ok,d,v,p,e),finish: Finish(ok,d,v,p,e,l,b,x,rp,rm)) ->
  M.Le(rp,Nat.add(rm,limit(l,q,c))):
  with_tight(M.Le(rp,Nat.add(rm,limit(l,q,c))),ok,d,v,p,e,l,b,x,q,c,rp,rm,pos,scale,selected,
    t => r => low => state => done => done(finish(t,r,low,state)))

def prime(-ok: S.States,+d: Nat,+v: Nat,+p: B.Bits,+e: B.Bits,
          +l: Nat,+b: Nat,+x: Nat,+q: Nat,+c: Nat,+rp: Nat,+rm: Nat,
          +w: Nat,+ep: Nat,+em: Nat,+sp: Nat,+sm: Nat,+win: Nat,+target: Nat,
          pos: M.Le(1n,d),scale: C.Scale(p,e,l,b,x,q,c,C.tight(p,e)),
          selected: S.Tight(ok,d,v,p,e),finish: Finish(ok,d,v,p,e,l,b,x,rp,rm),
          window: W.PrimeWindow(limit(l,q,c),rp,rm,w,ep,em,sp,sm,win,target)) ->
  M.Le(ep,Nat.add(em,target)):
  W.bound(limit(l,q,c),rp,rm,w,ep,em,sp,sm,win,target,
    tight(ok,d,v,p,e,l,b,x,q,c,rp,rm,pos,scale,selected,finish),window)

# Construct the family from one table. Both signs of the volume and the
# entire index charge are computed from xs.
def from_places(+xs: List<&2,Z.Place>,+d: Nat,+p: B.Bits,+l: Nat,+b: Nat,+x: Nat,
                +rp: Nat,+rm: Nat,+z: Nat,+r: Nat,+n: Nat,+s: Nat,+g: Nat,
                dim: {Nat.add(n,s) == d : Nat},rank: M.Le(Nat.mul(s,B.value(p)),r),
                cost: M.Le(Z.delta(xs),Nat.mul(z,b)),local: Z.Local(xs),
                aux: Z.Arch(xs,n,s,g,x),lifts: Z.Lift(xs,d,g,l,rp,rm),
                normal: Z.Normal(xs,d,l)) ->
  Family(d,p,l,b,x,rp,rm,z,r):
  (n,s,Z.delta(xs),g,Z.plus(xs),Z.minus(xs),
    (dim,(rank,(cost,Z.heights(xs,d,n,s,l,x,g,rp,rm,local,aux,lifts,normal)))))

# The selected column count pays for the separate local allowances.
# Every mixed determinant has the same dimension as the completed basis.
def from_mixed(+xs: List<&2,Z.Place>,+losses: List<&2,Nat>,+d: Nat,+p: B.Bits,+l: Nat,+b: Nat,+x: Nat,
               +rp: Nat,+rm: Nat,+z: Nat,+r: Nat,+n: Nat,+s: Nat,+g: Nat,
               dim: {Nat.add(n,s) == d : Nat},rank: M.Le(Nat.mul(s,B.value(p)),r),
               fees: I.Fits(xs,losses,z),budget: M.Le(I.total(losses),b),mixed: R.Family(d,xs),
               aux: Z.Arch(xs,n,s,g,x),lifts: Z.Lift(xs,d,g,l,rp,rm),
               normal: Z.Normal(xs,d,l)) ->
  Family(d,p,l,b,x,rp,rm,z,r):
  from_places(xs,d,p,l,b,x,rp,rm,z,r,n,s,g,dim,rank,
    I.bound(xs,losses,z,b,fees,budget),R.collect(d,xs,mixed),aux,lifts,normal)

# Check the three auxiliary norms against the same weighted list of
# places that supplied the mixed determinants. No aggregate heights
# or aggregate index bound are inputs to this entry point.
def from_norms(+sites: F.Sites,+xs: V.Rows,+losses: List<&2,Nat>,+d: Nat,+p: B.Bits,
               +l: Nat,+b: Nat,+x: Nat,+rp: Nat,+rm: Nat,+z: Nat,+r: Nat,+n: Nat,+s: Nat,+g: Nat,
               dim: {Nat.add(n,s) == d : Nat},rank: M.Le(Nat.mul(s,B.value(p)),r),
               fees: I.Fits(xs,losses,z),budget: M.Le(I.total(losses),b),
               mixed: R.Indexed(d,sites,xs),aux: V.Arch(sites,xs,n,s,g,x),
               lifts: V.Lift(sites,xs,d,g,l,rp,rm),normal: V.Normal(sites,xs,d,l)) ->
  Family(d,p,l,b,x,rp,rm,z,r):
  from_mixed(xs,losses,d,p,l,b,x,rp,rm,z,r,n,s,g,dim,rank,fees,budget,
    R.family(d,sites,xs,mixed),V.arch(sites,xs,n,s,g,x,aux),
    V.lift(sites,xs,d,g,l,rp,rm,lifts),V.normal(sites,xs,d,l,normal))

# The auxiliary determinant has a price using the actual short-row
# exponent y. The reverse inequality uses the uniform ceiling g.
def enlarge(+xs: V.Rows,+n: Nat,+s: Nat,+x: Nat,+y: Nat,+g: Nat,small: M.Le(y,g),
            h: Z.Arch(xs,n,s,y,x)) -> Z.Arch(xs,n,s,g,x):
  +a = Sum.total(~Z.Place,~Z.jm,xs)
  +b = Sum.total(~Z.Place,~Z.jp,xs)
  +v = Nat.mul(s,x)
  M.trans(a,Nat.add(b,Z.arch(n,s,y,x)),Nat.add(b,Z.arch(n,s,g,x)),h,
    M.sum(b,b,Z.arch(n,s,y,x),Z.arch(n,s,g,x),M.same(b),
      M.sum(Nat.mul(n,y),Nat.mul(n,g),v,v,A.left(n,y,g,small),M.same(v))))

def from_local_rows(+sites: F.Sites,+xs: V.Rows,+d: Nat,+p: B.Bits,
              +l: Nat,+b: Nat,+x: Nat,+rp: Nat,+rm: Nat,+z: Nat,+r: Nat,+n: Nat,+s: Nat,+g: Nat,+y: Nat,
              dim: {Nat.add(n,s) == d : Nat},rank: M.Le(Nat.mul(s,B.value(p)),r),
              short: (M.Le(y,g) & M.Le(Z.delta(xs),Nat.mul(z,b))),
              local: Z.Local(xs),aux: V.Arch(sites,xs,n,s,y,x),
              lifts: V.Lift(sites,xs,d,g,l,rp,rm),normal: V.Normal(sites,xs,d,l)) ->
  Family(d,p,l,b,x,rp,rm,z,r):
  (row,cost) = short
  from_places(xs,d,p,l,b,x,rp,rm,z,r,n,s,g,dim,rank,cost,local,
    enlarge(xs,n,s,x,y,g,row,V.arch(sites,xs,n,s,y,x,aux)),
    V.lift(sites,xs,d,g,l,rp,rm,lifts),V.normal(sites,xs,d,l,normal))

def from_rows(+sites: F.Sites,+xs: V.Rows,+d: Nat,+p: B.Bits,
              +l: Nat,+b: Nat,+x: Nat,+rp: Nat,+rm: Nat,+z: Nat,+r: Nat,+n: Nat,+s: Nat,+g: Nat,+y: Nat,
              dim: {Nat.add(n,s) == d : Nat},rank: M.Le(Nat.mul(s,B.value(p)),r),
              short: (M.Le(y,g) & M.Le(Z.delta(xs),Nat.mul(z,b))),
              mixed: R.Indexed(d,sites,xs),aux: V.Arch(sites,xs,n,s,y,x),
              lifts: V.Lift(sites,xs,d,g,l,rp,rm),normal: V.Normal(sites,xs,d,l)) ->
  Family(d,p,l,b,x,rp,rm,z,r):
  from_local_rows(sites,xs,d,p,l,b,x,rp,rm,z,r,n,s,g,y,dim,rank,short,
    R.collect(d,xs,R.family(d,sites,xs,mixed)),aux,lifts,normal)

def from_short(+i: Nat,+t: Nat,+plan: N.Plan,+xs: V.Rows,+d: Nat,+p: B.Bits,
               +l: Nat,+b: Nat,+x: Nat,+rp: Nat,+rm: Nat,+z: Nat,+r: Nat,+n: Nat,+s: Nat,+g: Nat,+y: Nat,
               dim: {Nat.add(n,s) == d : Nat},rank: M.Le(Nat.mul(s,B.value(p)),r),
               short: K.Short(i,t,plan,xs,z,b,l,g,y),
               mixed: R.Indexed(d,N.sites(i,plan),xs),aux: V.Arch(N.sites(i,plan),xs,n,s,y,x),
               lifts: V.Lift(N.sites(i,plan),xs,d,g,l,rp,rm),normal: V.Normal(N.sites(i,plan),xs,d,l)) ->
  Family(d,p,l,b,x,rp,rm,z,r):
  from_rows(N.sites(i,plan),xs,d,p,l,b,x,rp,rm,z,r,n,s,g,y,dim,rank,
    K.both(i,t,plan,xs,z,b,l,g,y,short),mixed,aux,lifts,normal)

# The per-embedding determinant checks and the three bounds
# descend through a common table before paying the index.
def from_images(+sites: F.Sites,+xs: V.Rows,+losses: List<&2,Nat>,+d: Nat,+p: B.Bits,
                +l: Nat,+b: Nat,+x: Nat,+rp: Nat,+rm: Nat,+z: Nat,+r: Nat,+n: Nat,+s: Nat,+g: Nat,
                dim: {Nat.add(n,s) == d : Nat},rank: M.Le(Nat.mul(s,B.value(p)),r),
                fees: I.Fits(xs,losses,z),budget: M.Le(I.total(losses),b),
                evidence: Emb.Bounds(sites,xs,d,n,s,l,x,g,rp,rm)) ->
  Family(d,p,l,b,x,rp,rm,z,r):
  (local,bounds) = evidence
  (aux,rest) = bounds
  (lifts,normal) = rest
  from_places(xs,d,p,l,b,x,rp,rm,z,r,n,s,g,dim,rank,
    I.bound(xs,losses,z,b,fees,budget),local,V.arch(sites,xs,n,s,g,x,aux),
    V.lift(sites,xs,d,g,l,rp,rm,lifts),V.normal(sites,xs,d,l,normal))
