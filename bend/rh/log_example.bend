import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../math/units.bend as U
import ../math/profile.bend as F
import ../math/log_formula.bend as D
import ../volume/axes.bend as A
import ../volume/fill.bend as X
import ./height.bend as V
import ./log_price.bend as W
import ./pairings.bend as J
import ./reference_gram.bend as H
import ./recombine.bend as R
import ./places.bend as Z
import ./endgame.bend as E
import ./selected.bend as S

# Use the same mixed matrices as the quadratic example. Replace
# both illustrative weights by measured logs at index 3 (scale 32).
def sites() -> F.Sites: W.sites(3n,J.sites())
def weights() -> {sites() == [F.At{0n,20n},F.At{1n,30n}] : F.Sites}: {==}
def first() -> Z.Place: Z.At{Z.Diff{0n,40n},Z.Diff{120n,0n},Z.Diff{80n,0n},0n}
def second() -> Z.Place: Z.At{Z.Diff{0n,180n},Z.Diff{0n,30n},Z.Diff{0n,150n},30n}
def rows() -> V.Rows: [first(),second()]

def at_two() -> R.AtSite(2n,first(),0n,20n):
  R.basis_at(2n,0n,20n,first(),J.base(),J.shear(1n,1n),J.shear(1n,2n),
    ({==},({==},{==})),({==},({==},{==})),({==},({==},{==})),{==},{==},
    ((({==},({==},{==})),{==}),
     ((((1n,4n,{==}),(U.one(2n),{==})),((U.one(2n),(U.one(2n),{==})),{==})),
     ({==},({==},({==},{==}))))))

def at_three() -> R.AtSite(2n,second(),1n,30n):
  R.basis_at(2n,1n,30n,second(),J.base(),J.shear(3n,1n),J.shear(3n,2n),
    ({==},({==},{==})),({==},({==},{==})),({==},({==},{==})),{==},{==},
    ((({==},({==},{==})),{==}),
     (((U.one(3n),(U.one(3n),{==})),((U.one(3n),(U.one(3n),{==})),{==})),
     ({==},({==},({==},{==}))))))

def mixed() -> R.Indexed(2n,sites(),rows()): (at_two(),(at_three(),{==}))

def auxiliary() -> V.Arch(sites(),rows(),2n,0n,54n,4n):
  W.height(~Z.jm,~Z.jp,3n,J.sites(),rows(),0n,108n,H.norm(),1n,[0n,5n],[4n,0n],J.free(),
    ({==},({==},((1n,121n,{==}),(U.one(3n),{==})))),
    ({==},({==},(U.one(2n),((1n,5n,{==}),{==})))),
    ({==},({==},{==})),{==},{==},{==})

def stages() -> V.Lift(sites(),rows(),2n,54n,50n,129n,0n):
  W.height(~Z.vp,~Z.vm,3n,J.sites(),rows(),366n,200n,J.lift(),2n,[0n,0n],[1n,3n],J.free(),
    ({==},({==},(U.one(2n),(U.one(3n),{==})))),
    ({==},({==},((1n,13n,{==}),((2n,1n,{==}),{==})))),
    ({==},({==},{==})),{==},{==},{==})

def normalization() -> V.Normal(sites(),rows(),2n,50n):
  W.height(~Z.wp,~Z.wm,3n,J.sites(),rows(),0n,100n,J.scale(),1n,[6n,0n],[0n,1n],J.free(),
    ({==},({==},(U.one(2n),((1n,21n,{==}),{==})))),
    ({==},({==},((1n,1n,{==}),(U.one(3n),{==})))),
    ({==},({==},{==})),{==},{==},{==})

# At this precision 2 * 3³ has direct log 115 and sum of local
# readings 110. A reciprocal reverses the inequality.
def drift() -> ({D.direct(3n,B.encode(54n)) == 115n : Nat} &
                {D.local(3n,J.sites(),B.encode(54n)) == 110n : Nat}): ({==},{==})

def conflict(-T: Type,+x: Nat,+y: Nat,h: M.Le(x,y),
             proof: ({x == 115n : Nat} & {y == 110n : Nat})) -> T:
  (a,b) = proof
  M.impossible(T,%a : M.Le(_,110n) %b : M.Le(x,_) h)

def uncorrected(-T: Type,
                h: M.Le(D.direct(3n,B.encode(54n)),D.local(3n,J.sites(),B.encode(54n)))) -> T:
  conflict(T,D.direct(3n,B.encode(54n)),D.local(3n,J.sites(),B.encode(54n)),h,drift())

def tight_price() ->
  {W.affordable(3n,J.lift(),2n,[1n,3n],J.free(),367n,200n) == False{} : Bool}: {==}

def Measured(+t: Nat,r: Nat) -> Type:
  E.Family(2n,B.encode(9n),50n,15n,4n,129n,0n,Nat.mul(t,1n),r)

def full(+m: Nat,+k: Nat,+r: Nat,h: M.Le(A.deficit(m),8n)) -> Measured(2n+k,r):
  match m:
    case 0n: M.impossible(Measured(2n+k,r),h)
    case 1n: M.impossible(Measured(2n+k,r),h)
    case 2n: M.impossible(Measured(2n+k,r),h)
    case 3n+j:
      E.from_norms(sites(),rows(),[0n,15n],2n,B.encode(9n),50n,15n,4n,129n,0n,Nat.mul(2n+k,1n),r,
        List.length(&2,X.Column,A.basis(3n+j)),0n,54n,{==},M.zero(r),
        (M.zero(Nat.mul(Nat.mul(2n+k,1n),0n)),(M.zero(Nat.mul(Nat.mul(k,1n),15n)),{==})),
        {==},mixed(),auxiliary(),stages(),normalization())

def read(+xs: List<&2,Bool>,+r: Nat,h: M.Le(A.deficit(A.span(xs)),8n)) ->
  Measured(A.len(xs),r):
  match xs:
    case Nil{}: M.impossible(Measured(0n,r),h)
    case False{} <> Nil{}: M.impossible(Measured(1n,r),h)
    case True{} <> Nil{}: M.impossible(Measured(1n,r),h)
    case +a <> +b <> +tail: full(A.span(a <> b <> tail),A.len(tail),r,h)

def finish(+t: Nat,+r: Nat,low: M.Le(r,8n),state: A.State(t,r)) -> Measured(t,r):
  (+xs,data) = state
  (length,rank) = data
  %length : Measured(_,r)
  read(xs,r,%Equal.sym(Nat,A.deficit(A.span(xs)),r,rank) : M.Le(_,8n) low)

def selected() -> M.Le(129n,Nat.add(0n,E.limit(50n,1n,3n))):
  E.tight(A.State,2n,1n,B.encode(9n),B.End{},50n,15n,4n,1n,3n,129n,0n,
    {==},({==},({==},{==})),S.path(),t => r => low => state => finish(t,r,low,state))
