import Base
import ./binary.bend as B

type Difference is Data:
  Short{}
  Paid{bits: B.Bits}

def head(w: B.Bits) -> Bool:
  match w:
    case B.End{}: False{}
    case B.Digit{a,x}: a

def tail(w: B.Bits) -> B.Bits:
  match w:
    case B.End{}: B.End{}
    case B.Digit{a,x}: x

def prepend(a: Bool, d: Difference) -> Difference:
  match d:
    case Short{}: Short{}
    case Paid{x}: Paid{B.Digit{a,x}}

def finish(y: B.Bits, c: Bool) -> Difference:
  match y c:
    case B.End{} False{}: Paid{B.End{}}
    case B.Digit{False{},t} False{}: finish(t,False{})
    case _ _: Short{}

# A borrow is the carry from adding !a, b, and the incoming borrow.
def diff(+w: B.Bits, +v: B.Bits, +c: Bool) -> Difference:
  match w:
    case B.End{}: finish(v,c)
    case B.Digit{a,x}:
      +b = head(v)
      prepend(B.sum_bit(a,b,c),diff(x,tail(v),B.carry(Bool.not(a),b,c)))

def bits(d: Difference) -> B.Bits:
  match d:
    case Short{}: B.End{}
    case Paid{x}: x

def paid(d: Difference) -> Bool:
  match d:
    case Short{}: False{}
    case Paid{x}: True{}

def le(x: B.Bits, y: B.Bits) -> Bool:
  paid(diff(y,x,False{}))

def sub(x: B.Bits, y: B.Bits) -> B.Bits:
  bits(diff(x,y,False{}))

# Encode underflow as zero and each successful difference n as n+1.
def code(d: Difference) -> Nat:
  match d:
    case Short{}: 0n
    case Paid{x}: 1n+B.value(x)

def lift(a: Bool, n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: 1n+B.put(a,Nat.double(p))

def prep(a: Bool, d: Difference) -> {code(prepend(a,d)) == lift(a,code(d)) : Nat}:
  match d:
    case Short{}: {==}
    case Paid{x}: {==}

def odd(x: Nat, y: Nat) ->
  {lift(False{},Nat.sub(1n+x,y)) == Nat.sub(1n+Nat.double(x),Nat.double(y)) : Nat}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: odd(p,q)

def even(x: Nat, y: Nat) ->
  {lift(True{},Nat.sub(x,y)) == Nat.sub(Nat.double(x),Nat.double(y)) : Nat}:
  match x y:
    case 0n _: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: even(p,q)

def below(x: Nat, y: Nat) ->
  {lift(False{},Nat.sub(x,y)) == Nat.sub(Nat.double(x),1n+Nat.double(y)) : Nat}:
  match x:
    case 0n: {==}
    case 1n+p: odd(p,y)

def column(a: Bool,b: Bool,c: Bool,x: Nat,y: Nat) ->
  {lift(B.sum_bit(a,b,c),Nat.sub(1n+x,B.put(B.carry(Bool.not(a),b,c),y))) ==
   Nat.sub(1n+B.put(a,Nat.double(x)),B.put(c,B.put(b,Nat.double(y)))) : Nat}:
  match a b c:
    case False{} False{} False{}: odd(x,y)
    case False{} False{} True{}: even(x,y)
    case False{} True{} False{}: even(x,y)
    case False{} True{} True{}: below(x,y)
    case True{} False{} False{}: even(1n+x,y)
    case True{} False{} True{}: odd(x,y)
    case True{} True{} False{}: odd(x,y)
    case True{} True{} True{}: even(x,y)

def no_digit(+n: Nat) -> {Nat.sub(1n,n) == Nat.sub(1n,Nat.double(n)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: {==}

def finish_ok(+y: B.Bits, +c: Bool) ->
  {code(finish(y,c)) == Nat.sub(1n,B.put(c,B.value(y))) : Nat}:
  match y c:
    case B.End{} False{}: {==}
    case B.End{} True{}: {==}
    case B.Digit{False{},t} False{}:
      %no_digit(B.value(t)) : {code(finish(t,False{})) == _ : Nat}
      finish_ok(t,False{})
    case B.Digit{True{},t} False{}: {==}
    case B.Digit{a,t} True{}: {==}

def expand(w: B.Bits) ->
  {B.put(head(w),Nat.double(B.value(tail(w)))) == B.value(w) : Nat}:
  match w:
    case B.End{}: {==}
    case B.Digit{a,x}: {==}

def diff_ok(+w: B.Bits, +v: B.Bits, +c: Bool) ->
  {code(diff(w,v,c)) == Nat.sub(1n+B.value(w),B.put(c,B.value(v))) : Nat}:
  match w:
    case B.End{}: finish_ok(v,c)
    case B.Digit{a,x}:
      %expand(v) : {code(diff(B.Digit{a,x},v,c)) == Nat.sub(1n+B.value(B.Digit{a,x}),B.put(c,_)) : Nat}
      %column(a,head(v),c,B.value(x),B.value(tail(v))) : {code(diff(B.Digit{a,x},v,c)) == _ : Nat}
      %diff_ok(x,tail(v),B.carry(Bool.not(a),head(v),c)) :
        {code(diff(B.Digit{a,x},v,c)) == lift(B.sum_bit(a,head(v),c),_) : Nat}
      prep(B.sum_bit(a,head(v),c),diff(x,tail(v),B.carry(Bool.not(a),head(v),c)))

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def positive(n: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+p: True{}

def recover(d: Difference) -> {B.value(bits(d)) == pred(code(d)) : Nat}:
  match d:
    case Short{}: {==}
    case Paid{x}: {==}

def sign(d: Difference) -> {paid(d) == positive(code(d)) : Bool}:
  match d:
    case Short{}: {==}
    case Paid{x}: {==}

def subtract(x: Nat,y: Nat) -> {pred(Nat.sub(1n+x,y)) == Nat.sub(x,y) : Nat}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: subtract(p,q)

def compare(x: Nat,y: Nat) -> {positive(Nat.sub(1n+y,x)) == Nat.is_le(x,y) : Bool}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: compare(p,q)

def sub_ok(+x: B.Bits,+y: B.Bits) ->
  {B.value(sub(x,y)) == Nat.sub(B.value(x),B.value(y)) : Nat}:
  %subtract(B.value(x),B.value(y)) : {B.value(sub(x,y)) == _ : Nat}
  %diff_ok(x,y,False{}) : {B.value(sub(x,y)) == pred(_) : Nat}
  recover(diff(x,y,False{}))

def le_ok(+x: B.Bits,+y: B.Bits) ->
  {le(x,y) == Nat.is_le(B.value(x),B.value(y)) : Bool}:
  %compare(B.value(x),B.value(y)) : {le(x,y) == _ : Bool}
  %diff_ok(y,x,False{}) : {le(x,y) == positive(_) : Bool}
  sign(diff(y,x,False{}))
