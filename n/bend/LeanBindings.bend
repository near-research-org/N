import Base

type Signed is Data:
  Signed{negative: Bool, body: String}

def sign(+text: String) -> Signed:
  match text:
    case SCon{'+', digits}: Signed{False{}, digits}
    case SCon{'-', digits}: Signed{True{}, digits}
    case _: Signed{False{}, text}

def digits(text: String) -> Bool:
  match text:
    case SNil{}: True{}
    case SCon{Chr{+c}, tail}: {U32.is_le(48, c) && U32.is_le(c, 57) && digits(tail) : Bool}

def strip_zeros(+text: String) -> String:
  match text:
    case SCon{'0', SCon{c, tail}}: strip_zeros(SCon{c, tail})
    case _: text

def repeats(n: Nat) -> String:
  match n:
    case 0n: ""
    case 1n+k: SCon{'0', repeats(k)}

def signed_text(negative: Bool, +text: String) -> String:
  Bool.pick(String, {negative && Bool.not(String.eq(text, "0")) : Bool},
    "-" ++ text, text)

def gcd(fuel: Nat, +a: Nat, +b: Nat) -> Nat:
  match fuel b:
    case _ 0n: a
    case 0n 1n+_: 1n
    case 1n+k 1n+p: gcd(k, 1n+p, Nat.mod(a, 1n+p))

def reduced(+factor: Nat, a: Nat, +b: Nat) -> String:
  +denominator = Nat.div(b, factor)
  +numerator = Nat.show(Nat.div(a, factor))
  Bool.pick(String, Nat.is_eq(denominator, 1n), numerator, numerator ++ "/" ++ Nat.show(denominator))

def ratio_small(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, left: String, right: String) -> String:
  match a b:
    case Some{+m} Some{+n}: reduced(gcd(112n, m, n), m, n)
    case _ _: left ++ "/" ++ right

def ratio(negative: Bool, +a: String, +b: String) -> Maybe<&2, String>:
  +left = strip_zeros(a)
  +right = strip_zeros(b)
  Bool.pick(Maybe<&2, String>, {String.is_empty(right) || String.eq(right, "0") : Bool}, None{},
    Some{signed_text(negative, Bool.pick(String, String.eq(right, "1"), left,
      ratio_small(Nat.read(left), Nat.read(right), left, right)))})

def scaled(negative: Bool, +coeff: String, exp_negative: Bool, shift: Nat, +denominator: String) -> Maybe<&2, String>:
  match exp_negative:
    case True{}: ratio(negative, coeff, denominator ++ repeats(shift))
    case False{}: ratio(negative, coeff ++ repeats(shift), denominator)

def scale_difference(oversized: Bool, negative: Bool, coeff: String, +left: Nat, +right: Nat,
                     denominator: String) -> Maybe<&2, String>:
  match oversized:
    case True{}: None{}
    case False{}: scaled(negative, coeff, Nat.is_lt(left, right),
      Nat.add(Nat.sub(left, right), Nat.sub(right, left)), denominator)

def with_exponent(negative: Bool, coeff: String, places: Nat, +direction: Bool, magnitude: Maybe<&2, Nat>,
                  denominator: String) -> Maybe<&2, String>:
  match magnitude:
    case None{}: None{}
    case Some{+e}: scale_difference(Nat.is_gt(e, 100000n), negative, coeff,
      Bool.pick(Nat, direction, 0n, e), Nat.add(places, Bool.pick(Nat, direction, e, 0n)), denominator)

def decimal_parts(negative: Bool, +whole: String, +decimal: String, denominator: String,
                  direction: Bool, magnitude: Maybe<&2, Nat>) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>,
    {digits(whole) && digits(decimal) && Bool.not(String.is_empty(whole ++ decimal)) : Bool},
    with_exponent(negative, whole ++ decimal, String.length(decimal), direction, magnitude, denominator), None{})

def mantissa(negative: Bool, pieces: List<&2, String>, +exponent: Signed, denominator: String) -> Maybe<&2, String>:
  match pieces exponent:
    case Con{whole, Nil{}} Signed{direction, shift}:
      decimal_parts(negative, whole, "", denominator, direction, Nat.read(shift))
    case Con{whole, Con{decimal, Nil{}}} Signed{direction, shift}:
      decimal_parts(negative, whole, decimal, denominator, direction, Nat.read(shift))
    case _ _: None{}

def exponent_parts(negative: Bool, pieces: List<&2, String>, denominator: String) -> Maybe<&2, String>:
  match pieces:
    case Con{number, Nil{}}: mantissa(negative, String.split(number, '.'), sign("0"), denominator)
    case Con{number, Con{exp, Nil{}}}: mantissa(negative, String.split(number, '.'), sign(exp), denominator)
    case _: None{}

def scientific(numerator: Signed, denominator: Signed) -> Maybe<&2, String>:
  match numerator denominator:
    case Signed{n, top} Signed{d, +bottom}:
      Bool.pick(Maybe<&2, String>, {digits(bottom) && Bool.not(String.is_empty(bottom)) && Bool.not(String.eq(strip_zeros(bottom), "0")) : Bool},
        exponent_parts(Bool.xor(n, d), String.split(String.to_lower(top), 'e'), bottom), None{})

def fractions(parts: List<&2, String>) -> Maybe<&2, String>:
  match parts:
    case Con{top, Nil{}}: scientific(sign(top), sign("1"))
    case Con{top, Con{bottom, Nil{}}}: scientific(sign(top), sign(bottom))
    case _: None{}

def normalize(+value: String) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, {String.eq(value, "e") || String.eq(value, "pi") : Bool},
    Some{value}, fractions(String.split(value, '/')))
