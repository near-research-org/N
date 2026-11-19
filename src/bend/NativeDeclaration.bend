# Materialize native N sources from elaborated declarations.
import Base
import ./NativeEquality.bend as Equality
import ./CanonicalWords.bend as Words
import ./CanonicalAmounts.bend as Amounts

def line(parts: List<&2, String>) -> Maybe<&2, String>:
  match parts:
    case Con{+x, Con{+y, Nil{}}}: Bool.pick(Maybe<&2, String>, {Equality.variable(x) && Equality.variable(y) : Bool},
      Some{"ε↑" ++ x ++ " ≅ ε↑" ++ y ++ "\n"}, None{})
    case _: None{}

def join(a: Maybe<&2, String>, b: Maybe<&2, String>, separator: String) -> Maybe<&2, String>:
  match a b:
    case Some{x} Some{y}: Some{x ++ separator ++ y}
    case _ _: None{}

def scope(parts: List<&2, String>) -> Maybe<&2, String>:
  match parts:
    case Nil{}: Some{""}
    case Con{x, rest}: join(line(String.split(x, '=')), scope(rest), "")

def scopes(parts: List<&2, String>) -> Maybe<&2, String>:
  match parts:
    case Con{x, Nil{}}: scope(String.split(x, ';'))
    case Con{x, rest}: join(scope(String.split(x, ';')), scopes(rest), "\n")
    case _: None{}

def copies(n: Nat, +term: String) -> String:
  match n:
    case 0n: ""
    case 1n: term
    case 1n+k: term ++ " " ++ copies(k, term)

def subdivision(+name: String, numerator: Maybe<&2, Nat>, denominator: Maybe<&2, Nat>) -> Maybe<&2, String>:
  match numerator denominator:
    case Some{1n+(+n)} Some{1n+(+d)}:
      Bool.pick(Maybe<&2, String>, {Words.word_name(name) && Words.long_name(name) && Nat.is_lt(n, 65536n) && Nat.is_lt(d, 65536n) : Bool},
        Some{copies(1n+n, "ε↑τ") ++ " ≅ " ++ copies(1n+d, "ε ↑ " ++ name) ++ "\n"}, None{})
    case _ _: None{}

def scalar_turn(+sign: String, +name: String, number: Maybe<&2, Nat>) -> Maybe<&2, String>:
  match number:
    case Some{0n}: None{}
    case Some{1n+(+n)}:
      Bool.pick(Maybe<&2, String>, Nat.is_lt(n, 65536n), Some{copies(1n+n, "ε" ++ sign ++ "τ")}, None{})
    case None{}:
      Bool.pick(Maybe<&2, String>, Equality.variable(name), Some{"ε" ++ sign ++ name}, None{})

def turn(token: String) -> Maybe<&2, String>:
  match token:
    case SCon{Chr{43}, +name}: scalar_turn("↑", name, Amounts.decimal(name, Some{0n}))
    case SCon{Chr{45}, +name}: scalar_turn("↓", name, Amounts.decimal(name, Some{0n}))
    case _: None{}

def observation(parts: List<&2, String>) -> Maybe<&2, String>:
  match parts:
    case Con{x, Nil{}}: join(turn(x), Some{"\n"}, "")
    case Con{x, rest}: join(turn(x), observation(rest), " ")
    case _: None{}

def recurrence(seed: Maybe<&2, String>, step: Maybe<&2, String>) -> Maybe<&2, String>:
  match seed step:
    case Some{initial} Some{+body}:
      Some{initial ++ "ε↑a ε↑τ ≅ ε↑b\n" ++ String.take(body, Nat.sub(String.length(body), 1n)) ++ " ≅ ε↑s\n"}
    case _ _: None{}

# A count stores x+1. Multiplying stored counts L and R needs the correction
# L*R - L - R + 2 to encode the product of their decoded indices.
def product_source(seed: Maybe<&2, String>, +left: String, +right: String) -> Maybe<&2, String>:
  match seed:
    case Some{initial}:
      +roles = {["a", "b", "r"] : List<&2, String>}
      Bool.pick(Maybe<&2, String>, {List.contains(~String, ~String.eq, roles, left) &&
        List.contains(~String, ~String.eq, roles, right) : Bool},
        Some{initial ++ "ε↑a ε↑τ ≅ ε↑b\nε↑" ++ left ++ " ≅ B↑τ\nB↑" ++ right ++
          " ε↓" ++ left ++ " ε↓" ++ right ++ " ε↑τ ε↑τ ≅ ε↑s\n"}, None{})
    case None{}: None{}

def source(row: List<&2, String>) -> Maybe<&2, String>:
  match row:
    case Con{_, Con{"countRecursor", Nil{}}}: Some{"ε↑a ε↑τ ≅ ε↑b\n"}
    case Con{_, Con{"countProduct", Con{seed, Con{left, Con{right, Nil{}}}}}}:
      product_source(observation(String.split(seed, ' ')), left, right)
    case Con{_, Con{"recurrence", Con{seed, Con{step, Nil{}}}}}:
      recurrence(observation(String.split(seed, ' ')), observation(String.split(step, ' ')))
    case Con{_, Con{"equality", Con{body, Nil{}}}}: scopes(String.split(body, '|'))
    case Con{_, Con{"observation", Con{body, Nil{}}}}: observation(String.split(body, ' '))
    case Con{_, Con{"subdivision", Con{name, Con{n, Con{d, Nil{}}}}}}:
      subdivision(name, Amounts.decimal(n, Some{0n}), Amounts.decimal(d, Some{0n}))
    case _: None{}
