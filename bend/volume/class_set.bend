import Base
import ./reindex.bend as R
import ./lattice.bend as V
import ./scan_unique.bend as A
import ./stage_cut.bend as D
import ./unique.bend as U

# Collapse a list of observed classes. Keep one copy of each label.
def classes(xs: R.Labels) -> R.Labels:
  match xs:
    case Nil{}: []
    case +x <> tail:
      +ys = classes(tail)
      D.insert(R.has(x,ys),x,ys)

def unique(+xs: R.Labels) -> {U.unique(classes(xs)) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +ys = classes(tail)
      A.insert(x,ys,R.has(x,ys),{==},unique(tail))

def duplicate(+x: Nat,+y: Nat,+ys: R.Labels,+same: Bool,
              eq: {Nat.is_eq(x,y) == same : Bool},h: {R.has(y,ys) == True{} : Bool}) ->
  {R.has(x,ys) == (same || R.has(x,ys)) : Bool}:
  match same:
    case False{}: {==}
    case True{}:
      %h : {R.has(x,ys) == _ : Bool}
      %V.equal(x,y,eq) : {R.has(x,ys) == R.has(_,ys) : Bool}
      {==}

def keep(+x: Nat,+y: Nat,+ys: R.Labels,+hit: Bool,h: {R.has(y,ys) == hit : Bool}) ->
  {R.has(x,D.insert(hit,y,ys)) == R.has(x,y <> ys) : Bool}:
  match hit:
    case True{}: duplicate(x,y,ys,Nat.is_eq(x,y),{==},h)
    case False{}: {==}

def present(+x: Nat,+xs: R.Labels) -> {R.has(x,classes(xs)) == R.has(x,xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case +y <> +tail:
      +ys = classes(tail)
      %present(x,tail) : {R.has(x,classes(y <> tail)) == (Nat.is_eq(x,y) || _) : Bool}
      keep(x,y,ys,R.has(y,ys),{==})
