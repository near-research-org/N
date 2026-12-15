import Base
import ./stage_cut.bend as D
import ./reindex.bend as R
import ./unique.bend as U
import ./cut.bend as K

# Only a fresh label can extend the accumulator.
def insert(+x: Nat,+xs: R.Labels,+dup: Bool,e: {R.has(x,xs) == dup : Bool},
           ok: {U.unique(xs) == True{} : Bool}) ->
  {U.unique(D.insert(dup,x,xs)) == True{} : Bool}:
  match dup:
    case True{}: ok
    case False{}:
      %Equal.sym(Bool,R.has(x,xs),False{},e) : {(Bool.not(_) && U.unique(xs)) == True{} : Bool}
      ok

def close(~side: Nat -> Nat -> Nat,+t: Nat,+h: Nat,+xs: R.Labels,
          ok: {U.unique(xs) == True{} : Bool}) ->
  {U.unique(D.close(~side,t,h,xs)) == True{} : Bool}:
  match h:
    case 0n: ok
    case 1n++j:
      +x = side(j,t)
      +dup = R.has(x,xs)
      close(~side,t,j,D.insert(dup,x,xs),insert(x,xs,dup,{==},ok))

def choose(~side: Nat -> Nat -> Nat,+n: Nat,+h: Nat,+t: Nat,+xs: R.Labels,
           ok: {U.unique(xs) == True{} : Bool}) ->
  {U.unique(D.choose(~side,n,h,t,xs)) == True{} : Bool}:
  match n:
    case 0n: close(~side,t,h,xs,ok)
    case 1n+j: ok

def scan(~back: Nat -> Nat -> Nat,~side: Nat -> Nat -> Nat,+r: Nat,+h: Nat,
         +ts: R.Labels,+xs: R.Labels,ok: {U.unique(xs) == True{} : Bool}) ->
  {U.unique(D.scan(~back,~side,r,h,ts,xs)) == True{} : Bool}:
  match ts:
    case Nil{}: ok
    case +t <> +tail:
      +m = K.count(~back,K.At{r,xs},t)
      scan(~back,~side,r,h,tail,D.choose(~side,m,h,t,xs),choose(~side,m,h,t,xs,ok))

def selected(~back: Nat -> Nat -> Nat,~side: Nat -> Nat -> Nat,+r: Nat,+h: Nat,+ts: R.Labels) ->
  {U.unique(D.scan(~back,~side,r,h,ts,[])) == True{} : Bool}:
  scan(~back,~side,r,h,ts,[],{==})
