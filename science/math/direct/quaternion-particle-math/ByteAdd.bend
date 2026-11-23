# A byte selects a cell on the unit sphere: high nibble selects an equal-height
# band; low nibble selects a longitude sector. Both particles use the same map.
import Base

type Heading is Data:
  Imag{x: F32, y: F32, z: F32}

def sector_angle() -> F32:
  F32.div(F32.mul(2.0, F32.pi()), 16.0)

def encode(+byte: U32) -> Heading:
  +band = U32.to_f32(U32.div(byte, 16))
  +z = F32.sub(1.0, F32.div(F32.add(band, 0.5), 8.0))
  +r = F32.sqrt(F32.sub(1.0, F32.mul(z,z)))
  +angle = F32.mul(U32.to_f32(U32.mod(byte, 16)), sector_angle())
  Imag{F32.mul(r,F32.cos(angle)), F32.mul(r,F32.sin(angle)), z}

def sector(x: F32, y: F32) -> U32:
  +phase = F32.div(F32.atan2(y,x), sector_angle())
  U32.mod(F32.to_u32(F32.round(F32.add(16.0,phase))), 16)

def band(z: F32) -> U32:
  U32.min(15, F32.to_u32(F32.mul(8.0, F32.sub(1.0,z))))

# Read each occupied cell, compose its quantized longitude with the other's,
# then carry a longitude wrap into the latitude band.
def sum_heading(a: Heading, b: Heading) -> Heading:
  match a b:
    case Imag{x, y, z} Imag{u, v, w}:
      +left = sector(x,y)
      +alpha = F32.mul(U32.to_f32(left), sector_angle())
      +beta = F32.mul(U32.to_f32(sector(u,v)), sector_angle())
      +real = F32.sub(F32.mul(F32.cos(alpha),F32.cos(beta)), F32.mul(F32.sin(alpha),F32.sin(beta)))
      +imag = F32.add(F32.mul(F32.sin(alpha),F32.cos(beta)), F32.mul(F32.cos(alpha),F32.sin(beta)))
      +column = sector(real,imag)
      +carry = Bool.pick(U32, U32.is_lt(column,left), 1, 0)
      +row = U32.mod(U32.add(U32.add(band(z),band(w)),carry),16)
      +height = F32.sub(1.0, F32.div(F32.add(U32.to_f32(row),0.5),8.0))
      +radius = F32.sqrt(F32.sub(1.0,F32.mul(height,height)))
      Imag{F32.mul(radius,real), F32.mul(radius,imag), height}

type Registers is Data:
  ABC{a: Heading, b: Heading, c: Heading}

def write_c(registers: Registers) -> Registers:
  match registers:
    case ABC{+a,+b,_}: ABC{a,b,sum_heading(a,b)}

def byte_at(s: Heading) -> U32:
  match s:
    case Imag{x,y,z}: U32.add(U32.mul(16,band(z)),sector(x,y))

def verify(registers: Registers, a: U32, b: U32, expected: U32) -> U32:
  match registers:
    case ABC{x,y,z}:
      Bool.pick(U32, {U32.is_eq(byte_at(x),a) && U32.is_eq(byte_at(y),b) && U32.is_eq(byte_at(z),expected) : Bool}, 0, 1)

def report(registers: Registers) -> IO(Unit):
  match registers:
    case ABC{a,b,c}: IO.print("A " ++ U32.show(byte_at(a)) ++ ", B " ++ U32.show(byte_at(b)) ++ ", C " ++ U32.show(byte_at(c)))

def check_b(+a: U32, +heading: Heading, remaining: Nat, errors: U32) -> U32:
  match remaining:
    case 0n: errors
    case 1n++n:
      +b = U32.from_nat(n)
      registers = write_c(ABC{heading, encode(b), encode(0)})
      +expected = U32.mod(U32.add(a, b), 256)
      check_b(a, heading, n, U32.add(errors, verify(registers,a,b,expected)))

def check_a(remaining: Nat, errors: U32) -> U32:
  match remaining:
    case 0n: errors
    case 1n++n:
      +a = U32.from_nat(n)
      check_a(n, check_b(a, encode(a), 256n, errors))

def checked(errors: U32) -> IO(Unit):
  match errors:
    case 0: IO.print("65536 byte pairs passed")
    case _: IO.die(Unit, 1, U32.show(errors) ++ " byte pairs failed")

def run_bytes(valid: Bool, a: U32, b: U32) -> IO(Unit):
  match valid:
    case True{}: report(write_c(ABC{encode(a),encode(b),encode(0)}))
    case False{}: IO.die(Unit, 2, "expected two bytes in 0..255")

def parse(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> IO(Unit):
  match a b:
    case Some{+x} Some{+y}: run_bytes({U32.is_lt(x, 256) && U32.is_lt(y, 256) : Bool}, x, y)
    case _ _: IO.die(Unit, 2, "expected two decimal bytes")

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"check", Nil{}}: checked(check_a(256n, 0))
    case Con{a, Con{b, Nil{}}}: parse(U32.read(a), U32.read(b))
    case _: IO.die(Unit, 2, "usage: ByteAdd.bend BYTE BYTE | check")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
