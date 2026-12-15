import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O

# A coefficient of a form is indexed by the subset of occupied axes.
# Absent high bits are zero. Walk one axis in the block recursion of act.
def xor(a: Bool, b: Bool) -> Bool: B.low(B.half(a,b))

def occupied(i: Nat, x: B.Bits) -> Bool:
  match i:
    case 0n: O.head(x)
    case 1n+j: occupied(j,O.tail(x))

def flip(i: Nat, +x: B.Bits) -> B.Bits:
  match i:
    case 0n: B.Digit{Bool.not(O.head(x)),O.tail(x)}
    case 1n+j: B.Digit{O.head(x),flip(j,O.tail(x))}

# Each occupied axis below the selected one takes a negative diagonal block.
def sign(i: Nat, +x: B.Bits) -> Bool:
  match i:
    case 0n: False{}
    case 1n+j: xor(O.head(x),sign(j,O.tail(x)))

def keep(a: Bool) -> {a == xor(a,False{}) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def toggle(a: Bool) -> {Bool.not(a) == xor(a,True{}) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def offset(a: Bool, b: Bool) ->
  {xor(Bool.not(a),b) == xor(xor(a,b),True{}) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def assoc(a: Bool, b: Bool, c: Bool) ->
  {xor(a,xor(b,c)) == xor(xor(a,b),c) : Bool}:
  match a b c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def bit_after(+i: Nat, +j: Nat, +x: B.Bits) ->
  {occupied(j,flip(i,x)) == xor(occupied(j,x),Nat.is_eq(i,j)) : Bool}:
  match i j:
    case 0n 0n: toggle(O.head(x))
    case 0n 1n+b: keep(occupied(b,O.tail(x)))
    case 1n+a 0n: keep(O.head(x))
    case 1n+a 1n+b: bit_after(a,b,O.tail(x))

def sign_after(+i: Nat, +j: Nat, +x: B.Bits) ->
  {sign(j,flip(i,x)) == xor(sign(j,x),Nat.is_lt(i,j)) : Bool}:
  match i j:
    case 0n 0n: {==}
    case 0n 1n+b: offset(O.head(x),sign(b,O.tail(x)))
    case 1n+a 0n: {==}
    case 1n+a 1n+b:
      %assoc(O.head(x),sign(b,O.tail(x)),Nat.is_lt(a,b)) :
        {xor(O.head(x),sign(b,flip(a,O.tail(x)))) == _ : Bool}
      %sign_after(a,b,O.tail(x)) :
        {xor(O.head(x),sign(b,flip(a,O.tail(x)))) == xor(O.head(x),_) : Bool}
      {==}

def swap(a: Bool, b: Bool, c: Bool) ->
  {xor(xor(a,b),c) == xor(xor(a,c),b) : Bool}:
  match a b c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def twice(a: Bool, b: Bool) -> {xor(xor(a,b),b) == a : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def endpoint(i: Nat, j: Nat, k: Nat, x: B.Bits) -> Bool:
  occupied(k,flip(j,flip(i,x)))

def after(+i: Nat, +j: Nat, +k: Nat, +x: B.Bits) ->
  {endpoint(i,j,k,x) == xor(xor(occupied(k,x),Nat.is_eq(i,k)),Nat.is_eq(j,k)) : Bool}:
  %bit_after(i,k,x) : {endpoint(i,j,k,x) == xor(_,Nat.is_eq(j,k)) : Bool}
  bit_after(j,k,flip(i,x))

def same_endpoint(+i: Nat, +j: Nat, +k: Nat, +x: B.Bits) ->
  {endpoint(i,j,k,x) == endpoint(j,i,k,x) : Bool}:
  %Equal.sym(Bool,endpoint(j,i,k,x),xor(xor(occupied(k,x),Nat.is_eq(j,k)),Nat.is_eq(i,k)),after(j,i,k,x)) :
    {endpoint(i,j,k,x) == _ : Bool}
  %swap(occupied(k,x),Nat.is_eq(i,k),Nat.is_eq(j,k)) : {endpoint(i,j,k,x) == _ : Bool}
  after(i,j,k,x)

def restored(+i: Nat, +k: Nat, +x: B.Bits) ->
  {endpoint(i,i,k,x) == occupied(k,x) : Bool}:
  %twice(occupied(k,x),Nat.is_eq(i,k)) : {endpoint(i,i,k,x) == _ : Bool}
  after(i,i,k,x)

def phase(+i: Nat, j: Nat, +x: B.Bits) -> Bool:
  xor(sign(i,x),sign(j,flip(i,x)))

def phases(+i: Nat, +j: Nat, +x: B.Bits) ->
  {phase(i,j,x) == xor(xor(sign(i,x),sign(j,x)),Nat.is_lt(i,j)) : Bool}:
  %assoc(sign(i,x),sign(j,x),Nat.is_lt(i,j)) : {phase(i,j,x) == _ : Bool}
  %sign_after(i,j,x) : {phase(i,j,x) == xor(sign(i,x),_) : Bool}
  {==}

def symmetric(a: Bool, b: Bool) -> {xor(a,b) == xor(b,a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def order(+i: Nat, +j: Nat) ->
  {xor(Nat.is_lt(i,j),Nat.is_lt(j,i)) == Bool.not(Nat.is_eq(i,j)) : Bool}:
  match i j:
    case 0n 0n: {==}
    case 0n 1n+b: {==}
    case 1n+a 0n: {==}
    case 1n+a 1n+b: order(a,b)

def common(+a: Bool, +b: Bool, +c: Bool) ->
  {xor(xor(a,b),xor(a,c)) == xor(b,c) : Bool}:
  match a b c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

# Two different axes contribute with opposite signs on the same output.
def opposite(+i: Nat, +j: Nat, +x: B.Bits) ->
  {xor(phase(i,j,x),phase(j,i,x)) == Bool.not(Nat.is_eq(i,j)) : Bool}:
  %order(i,j) : {xor(phase(i,j,x),phase(j,i,x)) == _ : Bool}
  %common(xor(sign(i,x),sign(j,x)),Nat.is_lt(i,j),Nat.is_lt(j,i)) :
    {xor(phase(i,j,x),phase(j,i,x)) == _ : Bool}
  %phases(i,j,x) :
    {xor(phase(i,j,x),phase(j,i,x)) == xor(_,xor(xor(sign(i,x),sign(j,x)),Nat.is_lt(j,i))) : Bool}
  %symmetric(sign(j,x),sign(i,x)) :
    {xor(phase(i,j,x),phase(j,i,x)) == xor(phase(i,j,x),xor(_,Nat.is_lt(j,i))) : Bool}
  %phases(j,i,x) :
    {xor(phase(i,j,x),phase(j,i,x)) == xor(phase(i,j,x),_) : Bool}
  {==}

def self_lt(i: Nat) -> {Nat.is_lt(i,i) == False{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+j: self_lt(j)

def self_eq(i: Nat) -> {Nat.is_eq(i,i) == True{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+j: self_eq(j)

def self(a: Bool) -> {xor(a,a) == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def positive(+i: Nat, +x: B.Bits) -> {phase(i,i,x) == False{} : Bool}:
  %self(sign(i,x)) : {phase(i,i,x) == _ : Bool}
  %Equal.sym(Bool,xor(sign(i,x),sign(i,x)),xor(xor(sign(i,x),sign(i,x)),False{}),keep(xor(sign(i,x),sign(i,x)))) :
    {phase(i,i,x) == _ : Bool}
  %self_lt(i) : {phase(i,i,x) == xor(xor(sign(i,x),sign(i,x)),_) : Bool}
  phases(i,i,x)

# Occupation chooses the conjugated branch. It changes only for a return.
def conjugation(+i: Nat, +j: Nat, +x: B.Bits) ->
  {xor(occupied(j,flip(i,x)),occupied(j,x)) == Nat.is_eq(i,j) : Bool}:
  %twice(Nat.is_eq(i,j),occupied(j,x)) :
    {xor(occupied(j,flip(i,x)),occupied(j,x)) == _ : Bool}
  %symmetric(occupied(j,x),Nat.is_eq(i,j)) :
    {xor(occupied(j,flip(i,x)),occupied(j,x)) == xor(_,occupied(j,x)) : Bool}
  %bit_after(i,j,x) :
    {xor(occupied(j,flip(i,x)),occupied(j,x)) == xor(_,occupied(j,x)) : Bool}
  {==}

def conjugate_pair(+i: Nat, +x: B.Bits) ->
  {xor(occupied(i,flip(i,x)),occupied(i,x)) == True{} : Bool}:
  %self_eq(i) : {xor(occupied(i,flip(i,x)),occupied(i,x)) == _ : Bool}
  conjugation(i,i,x)
