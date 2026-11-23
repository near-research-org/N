# Simultaneous multiplication modulo 256. Every input supplies an independent
# contribution to the output particle's initial torque. For N input particles
# and receiver heading +z, use unit separation and source components
# x=(twos+negative/(N+1))/128, y=(five+1)/128, z=sqrt(1-x*x-y*y).
# In units of 1/128 the turn is (-sum(five+1), sum(twos+negative/(N+1)), 0).
# This backend sums the exact rational coefficients, reducing only channels
# whose quotient is invisible to the final byte. It avoids floating-point loss.
import Base

type Factor is Data:
  Channels{twos: U32, negative: U32, five: U32}

type Split is Data:
  Parts{twos: U32, odd: U32}

def split_twos(steps: Nat, +byte: U32, +count: U32) -> Split:
  match steps:
    case 0n: Parts{count,byte}
    case 1n+n:
      +even = U32.is_eq(U32.mod(byte,2),0)
      split_twos(n, Bool.pick(U32,even,U32.div(byte,2),byte), U32.add(count,Bool.pick(U32,even,1,0)))

# All positive odd units congruent to 1 mod 4 are powers of 5 mod 256.
# Lift one exponent bit per iteration by comparing residues mod 8,16,...,256.
def log_five(steps: Nat, +target: U32, +value: U32, +power: U32, +bit: U32, exponent: U32) -> U32:
  match steps:
    case 0n: exponent
    case 1n+n:
      +modulus = U32.mul(bit,8)
      +same = U32.is_eq(U32.mod(value,modulus),U32.mod(target,modulus))
      next = Bool.pick(U32,same,value,U32.mod(U32.mul(value,power),256))
      log_five(n, target, next, U32.mod(U32.mul(power,power),256), U32.mul(bit,2), U32.add(exponent,Bool.pick(U32,same,0,bit)))

def encode_split(s: Split) -> Factor:
  match s:
    case Parts{8,_}: Channels{8,0,0}
    case Parts{twos,+odd}:
      +negative = U32.is_eq(U32.mod(odd,4),3)
      unit = Bool.pick(U32,negative,U32.sub(256,odd),odd)
      Channels{twos,Bool.pick(U32,negative,1,0),log_five(6n, unit, 1, 5, 1, 0)}

def encode(byte: U32) -> Factor:
  encode_split(split_twos(8n, byte, 0))

def collect(left: Factor, right: Factor) -> Factor:
  match left right:
    case Channels{k,s,e} Channels{j,t,f}:
      Channels{U32.min(8,U32.add(k,j)),U32.mod(U32.add(s,t),2),U32.mod(U32.add(e,f),64)}

def power_mod(steps: Nat, +base: U32, +exponent: U32, +value: U32) -> U32:
  match steps:
    case 0n: value
    case 1n+n:
      next = Bool.pick(U32,U32.is_eq(U32.mod(exponent,2),0),value,U32.mod(U32.mul(value,base),256))
      power_mod(n, U32.mod(U32.mul(base,base),256), U32.div(exponent,2), next)

def read_byte(total: Factor) -> U32:
  match total:
    case Channels{8,_,_}: 0
    case Channels{k,s,e}:
      +odd = power_mod(6n, 5, e, 1)
      unit = Bool.pick(U32,U32.is_eq(s,0),odd,U32.sub(256,odd))
      U32.mod(U32.mul(power_mod(3n, 2, k, 1),unit),256)

type Acc is Data:
  Good{factor: Factor}
  Bad{}

def checked_arg(valid: Bool, value: U32, total: Factor) -> Acc:
  match valid:
    case True{}: Good{collect(total,encode(value))}
    case False{}: Bad{}

def accept(total: Acc, arg: Maybe<&2,U32>) -> Acc:
  match total arg:
    case Good{t} Some{+v}: checked_arg(U32.is_lt(v,256),v,t)
    case _ _: Bad{}

def report(total: Acc) -> IO(Unit):
  match total:
    case Good{t}: IO.print("output byte " ++ U32.show(read_byte(t)))
    case Bad{}: IO.die(Unit,2,"expected decimal bytes in 0..255")

def args_product(args: List<String>, total: Acc) -> IO(Unit):
  match args:
    case Nil{}: report(total)
    case Con{word,rest}: args_product(rest,accept(total,U32.read(word)))

# Native byte multiplication is used only in this exhaustive test oracle.
def check_b(+a: U32, +factor: Factor, remaining: Nat, errors: U32) -> U32:
  match remaining:
    case 0n: errors
    case 1n++n:
      +b = U32.from_nat(n)
      measured = read_byte(collect(factor,encode(b)))
      expected = U32.mod(U32.mul(a,b),256)
      check_b(a,factor,n,U32.add(errors,Bool.pick(U32,U32.is_eq(measured,expected),0,1)))

def check_a(remaining: Nat, errors: U32) -> U32:
  match remaining:
    case 0n: errors
    case 1n++n:
      +a = U32.from_nat(n)
      check_a(n,check_b(a,encode(a),256n,errors))

def checked(errors: U32) -> IO(Unit):
  match errors:
    case 0: IO.print("65536 byte pairs passed")
    case _: IO.die(Unit,1,U32.show(errors) ++ " failures")

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"check",Nil{}}: checked(check_a(256n,0))
    case other: args_product(other,Good{Channels{0,0,0}})

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
