import Base
import ./binary.bend as B

# Adapted from 2dc149f:kernel/naturals.bend.
def zero(+a: Nat) -> {Nat.add(a,0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      %zero(p) : {1n+Nat.add(p,0n) == 1n+_ : Nat}
      {==}

def succ(+a: Nat, +b: Nat) -> {Nat.add(a,1n+b) == 1n+Nat.add(a,b) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      %succ(p,b) : {1n+Nat.add(p,1n+b) == 1n+_ : Nat}
      {==}

def double_add(+a: Nat, +b: Nat) -> {Nat.double(Nat.add(a,b)) == Nat.add(Nat.double(a),Nat.double(b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      %double_add(p,b) : {2n+Nat.double(Nat.add(p,b)) == 2n+_ : Nat}
      {==}

def half_step(a: Bool, c: Bool, x: Nat) ->
  {B.put(B.low(B.half(a,c)),Nat.double(B.put(B.high(B.half(a,c)),x))) == B.put(c,B.put(a,Nat.double(x))) : Nat}:
  match a c:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bump(+w: B.Bits, +c: Bool) -> {B.value(B.bump(w,c)) == B.put(c,B.value(w)) : Nat}:
  match w:
    case B.End{}:
      match c:
        case False{}: {==}
        case True{}: {==}
    case B.Digit{a,x}:
      %half_step(a,c,B.value(x)) : {B.value(B.bump(B.Digit{a,x},c)) == _ : Nat}
      %bump(x,B.high(B.half(a,c))) : {B.value(B.bump(B.Digit{a,x},c)) == B.put(B.low(B.half(a,c)),Nat.double(_)) : Nat}
      {==}

def encode(+n: Nat) -> {B.value(B.encode(n)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      %encode(p) : {B.value(B.encode(1n+p)) == 1n+_ : Nat}
      bump(B.encode(p),True{})

# Local weight conservation. All eight cases reduce through the observed table.
def full_step(a: Bool, b: Bool, c: Bool, n: Nat) ->
  {B.put(B.sum_bit(a,b,c),Nat.double(B.put(B.carry(a,b,c),n))) == B.put(c,B.put(a,B.put(b,Nat.double(n)))) : Nat}:
  match a b c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def regroup(a: Bool, b: Bool, +x: Nat, +y: Nat) ->
  {Nat.add(B.put(a,x),B.put(b,y)) == B.put(a,B.put(b,Nat.add(x,y))) : Nat}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: succ(x,y)
    case True{} False{}: {==}
    case True{} True{}:
      %succ(x,y) : {1n+Nat.add(x,1n+y) == 1n+_ : Nat}
      {==}

def column(+a: Bool, +b: Bool, +c: Bool, +x: Nat, +y: Nat) ->
  {B.put(B.sum_bit(a,b,c),Nat.double(B.put(B.carry(a,b,c),Nat.add(x,y)))) ==
   B.put(c,Nat.add(B.put(a,Nat.double(x)),B.put(b,Nat.double(y)))) : Nat}:
  %Equal.sym(Nat, Nat.add(B.put(a,Nat.double(x)),B.put(b,Nat.double(y))), B.put(a,B.put(b,Nat.add(Nat.double(x),Nat.double(y)))), regroup(a,b,Nat.double(x),Nat.double(y))) :
    {B.put(B.sum_bit(a,b,c),Nat.double(B.put(B.carry(a,b,c),Nat.add(x,y)))) == B.put(c,_) : Nat}
  %double_add(x,y) :
    {B.put(B.sum_bit(a,b,c),Nat.double(B.put(B.carry(a,b,c),Nat.add(x,y)))) == B.put(c,B.put(a,B.put(b,_))) : Nat}
  full_step(a,b,c,Nat.add(x,y))

def ripple(+w: B.Bits, +v: B.Bits, +c: Bool) ->
  {B.value(B.ripple(w,v,c)) == B.put(c,Nat.add(B.value(w),B.value(v))) : Nat}:
  match w:
    case B.End{}: bump(v,c)
    case B.Digit{a,x}:
      match v:
        case B.End{}:
          %Equal.sym(Nat,Nat.add(B.value(B.Digit{a,x}),0n),B.value(B.Digit{a,x}),zero(B.value(B.Digit{a,x}))) :
            {B.value(B.bump(B.Digit{a,x},c)) == B.put(c,_) : Nat}
          bump(B.Digit{a,x},c)
        case B.Digit{b,y}:
          %column(a,b,c,B.value(x),B.value(y)) :
            {B.value(B.ripple(B.Digit{a,x},B.Digit{b,y},c)) == _ : Nat}
          %ripple(x,y,B.carry(a,b,c)) :
            {B.value(B.ripple(B.Digit{a,x},B.Digit{b,y},c)) == B.put(B.sum_bit(a,b,c),Nat.double(_)) : Nat}
          {==}

def add(+w: B.Bits, +v: B.Bits) ->
  {B.value(B.add(w,v)) == Nat.add(B.value(w),B.value(v)) : Nat}:
  ripple(w,v,False{})

def twice(+a: Nat) -> {Nat.add(a,a) == Nat.double(a) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      %twice(p) : {1n+Nat.add(p,1n+p) == 2n+_ : Nat}
      %succ(p,p) : {1n+Nat.add(p,1n+p) == 1n+_ : Nat}
      {==}

def assoc(+x: Nat, +y: Nat, +z: Nat) -> {Nat.add(Nat.add(x,y),z) == Nat.add(x,Nat.add(y,z)) : Nat}:
  match x:
    case 0n: {==}
    case 1n+p:
      %assoc(p,y,z) : {1n+Nat.add(Nat.add(p,y),z) == 1n+_ : Nat}
      {==}

def shift(+x: Nat, +y: Nat) -> {Nat.double(Nat.mul(x,y)) == Nat.mul(Nat.double(x),y) : Nat}:
  match x:
    case 0n: {==}
    case 1n+p:
      %assoc(y,y,Nat.mul(Nat.double(p),y)) :
        {Nat.double(Nat.add(y,Nat.mul(p,y))) == _ : Nat}
      %shift(p,y) :
        {Nat.double(Nat.add(y,Nat.mul(p,y))) == Nat.add(Nat.add(y,y),_) : Nat}
      %Equal.sym(Nat,Nat.add(y,y),Nat.double(y),twice(y)) :
        {Nat.double(Nat.add(y,Nat.mul(p,y))) == Nat.add(_,Nat.double(Nat.mul(p,y))) : Nat}
      double_add(y,Nat.mul(p,y))

def mul(+w: B.Bits, +v: B.Bits) ->
  {B.value(B.mul(w,v)) == Nat.mul(B.value(w),B.value(v)) : Nat}:
  match w:
    case B.End{}: {==}
    case B.Digit{a,x}:
      match a:
        case False{}:
          %shift(B.value(x),B.value(v)) : {Nat.double(B.value(B.mul(x,v))) == _ : Nat}
          %mul(x,v) : {Nat.double(B.value(B.mul(x,v))) == Nat.double(_) : Nat}
          {==}
        case True{}:
          %shift(B.value(x),B.value(v)) :
            {B.value(B.add(v,B.Digit{False{},B.mul(x,v)})) == Nat.add(B.value(v),_) : Nat}
          %mul(x,v) :
            {B.value(B.add(v,B.Digit{False{},B.mul(x,v)})) == Nat.add(B.value(v),Nat.double(_)) : Nat}
          add(v,B.Digit{False{},B.mul(x,v)})

def comm(+x: Nat, +y: Nat) -> {Nat.add(x,y) == Nat.add(y,x) : Nat}:
  match x:
    case 0n: Equal.sym(Nat,Nat.add(y,0n),y,zero(y))
    case 1n+p:
      %Equal.sym(Nat,Nat.add(y,1n+p),1n+Nat.add(y,p),succ(y,p)) :
        {1n+Nat.add(p,y) == _ : Nat}
      %comm(p,y) : {1n+Nat.add(p,y) == 1n+_ : Nat}
      {==}

def swap(+x: Nat,+y: Nat,+z: Nat) ->
  {Nat.add(x,Nat.add(y,z)) == Nat.add(y,Nat.add(x,z)) : Nat}:
  %assoc(y,x,z) : {Nat.add(x,Nat.add(y,z)) == _ : Nat}
  %comm(x,y) : {Nat.add(x,Nat.add(y,z)) == Nat.add(_,z) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(x,y),z),Nat.add(x,Nat.add(y,z)),assoc(x,y,z))

def mul_succ(+x: Nat,+y: Nat) ->
  {Nat.mul(x,1n+y) == Nat.add(x,Nat.mul(x,y)) : Nat}:
  match x:
    case 0n: {==}
    case 1n+k:
      %swap(y,k,Nat.mul(k,y)) : {Nat.mul(1n+k,1n+y) == 1n+_ : Nat}
      %mul_succ(k,y) : {Nat.mul(1n+k,1n+y) == 1n+Nat.add(y,_) : Nat}
      {==}

def interchange(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  +y = Nat.add(Nat.add(a,c),Nat.add(b,d))
  %Equal.sym(Nat,Nat.add(Nat.add(a,b),Nat.add(c,d)),Nat.add(a,Nat.add(b,Nat.add(c,d))),
    assoc(a,b,Nat.add(c,d))) : {_ == y : Nat}
  %swap(c,b,d) : {Nat.add(a,_) == y : Nat}
  Equal.sym(Nat,y,Nat.add(a,Nat.add(c,Nat.add(b,d))),assoc(a,c,Nat.add(b,d)))

def add_right(+w: Nat,+a: Nat,+b: Nat) ->
  {Nat.mul(w,Nat.add(a,b)) == Nat.add(Nat.mul(w,a),Nat.mul(w,b)) : Nat}:
  match w:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(Nat,Nat.mul(k,Nat.add(a,b)),Nat.add(Nat.mul(k,a),Nat.mul(k,b)),add_right(k,a,b)) :
        {Nat.add(Nat.add(a,b),_) == Nat.add(Nat.mul(1n+k,a),Nat.mul(1n+k,b)) : Nat}
      interchange(a,b,Nat.mul(k,a),Nat.mul(k,b))

# Two uses of a natural equality in an affine proof.
def Both(+a: Nat,+b: Nat) -> Type: ({a == b : Nat} & {a == b : Nat})
def copy(+a: Nat,+b: Nat,h: {a == b : Nat}) -> Both(a,b):
  %h : Both(a,_)
  ({==},{==})

def use(-T: Type,+a: Nat,+b: Nat,pair: Both(a,b),k: {a == b : Nat} -> {a == b : Nat} -> T) -> T:
  (i,j) = pair
  k(i,j)

def duplicate(+a: Nat,+b: Nat,h: {a == b : Nat},-T: Type,k: {a == b : Nat} -> {a == b : Nat} -> T) -> T:
  use(T,a,b,copy(a,b,h),k)
