import Base
import ./CanonicalWords.bend as Words
import ./UnicodeLetters.bend as Letters

type Option is Data:
  Option{key: String, value: String}

type Args is Data:
  Args{source: String, opts: List<&2, Option>}

def values(options: List<&2, Option>, +key: String, +result: List<&2, String>) -> List<&2, String>:
  match options:
    case Nil{}: result
    case Con{Option{name, +value}, rest}:
      values(rest, key, Bool.pick(List<&2, String>, String.eq(key, name), Con{value, result}, result))

def newest(options: List<&2, Option>, +key: String, +fallback: String) -> String:
  match options:
    case Nil{}: fallback
    case Con{Option{name, +value}, rest}:
      newest(rest, key, Bool.pick(String, String.eq(key, name), value, fallback))

def setting(options: List<&2, Option>, key: String, fallback: String) -> String:
  newest(List.reverse(&2, Option, options), key, fallback)

def flags(shortest: Bool) -> List<&2, String>:
  match shortest:
    case False{}: ["--seconds", "-o", "--output", "--bend"]
    case True{}:
      ["--seconds", "-o", "--output", "--bend", "--project", "--module", "--rule",
        "--exclude", "--occurrences", "--max-steps", "--incumbent"]

def fragments(parts: List<&2, String>) -> List<&2, String>:
  match parts:
    case Nil{}: Nil{}
    case Con{key, Con{value, rest}}: [key, String.join(Con{value, rest}, "=")]
    case _: parts

def canonical_key(+key: String) -> String:
  Bool.pick(String, String.eq(key, "-o"), "--output", key)

type Parsing is Data:
  Parsing{opts: List<&2, Option>, position: Maybe<&2, String>, pending: String, positional: Bool}

def position(path: String, state: Parsing) -> Result<&2, &2, String, Parsing>:
  match state:
    case Parsing{opts, None{}, pending, after_dash}: Done{Parsing{opts, Some{path}, pending, after_dash}}
    case _: Fail{"Expected one N source file."}

def process_option(known: Bool, key: String, value: Maybe<&2, String>, state: Parsing)
                   -> Result<&2, &2, String, Parsing>:
  match known value state:
    case True{} Some{arg} Parsing{opts, pos, _, positional}:
      Done{Parsing{Con{Option{canonical_key(key), arg}, opts}, pos, "", positional}}
    case True{} None{} Parsing{opts, pos, _, positional}:
      Done{Parsing{opts, pos, canonical_key(key), positional}}
    case False{} _ _: Fail{"Unexpected option " ++ key}

def parse_key(allowed: List<&2, String>, parts: List<&2, String>, state: Parsing)
              -> Result<&2, &2, String, Parsing>:
  match parts:
    case Con{+key, Con{value, Nil{}}}:
      process_option(List.contains(~String, ~String.eq, allowed, key), key, Some{value}, state)
    case Con{+key, Nil{}}:
      process_option(List.contains(~String, ~String.eq, allowed, key), key, None{}, state)
    case _: Fail{"Invalid option."}

type Token is Data:
  Separator{}
  Shortest{}
  Forbidden{}
  Named{}
  Positional{}

def classify(+raw: String, +shortest: Bool) -> Token:
  Bool.pick(Token, String.eq(raw, "--"), Separator{},
    Bool.pick(Token, {shortest && String.eq(raw, "--shortest") : Bool}, Shortest{},
      Bool.pick(Token, {shortest && (String.eq(raw, "--save-imports") || String.eq(raw, "--checkpoint") ||
        String.starts_with(raw, "--checkpoint=")) : Bool}, Forbidden{},
        Bool.pick(Token, String.starts_with(raw, "-"), Named{}, Positional{}))))

def apply_token(kind: Token, allowed: List<&2, String>, token: String,
                opts: List<&2, Option>, source: Maybe<&2, String>) -> Result<&2, &2, String, Parsing>:
  match kind:
    case Separator{}: Done{Parsing{opts, source, "", True{}}}
    case Shortest{}: Done{Parsing{opts, source, "", False{}}}
    case Forbidden{}: Fail{"Shortest search uses fixed imports and starts without a checkpoint."}
    case Named{}: parse_key(allowed, fragments(String.split(token, '=')), Parsing{opts, source, "", False{}})
    case Positional{}: position(token, Parsing{opts, source, "", False{}})

def option(allowed: List<&2, String>, +token: String, state: Parsing, shortest: Bool)
           -> Result<&2, &2, String, Parsing>:
  match state:
    case Parsing{opts, pos, "", True{}}: position(token, Parsing{opts, pos, "", True{}})
    case Parsing{opts, pos, "", False{}}: apply_token(classify(token, shortest), allowed, token, opts, pos)
    case Parsing{opts, pos, pending, positional}:
      Done{Parsing{Con{Option{pending, token}, opts}, pos, "", positional}}

def finish(state: Parsing) -> Result<&2, &2, String, Args>:
  match state:
    case Parsing{opts, Some{path}, "", _}: Done{Args{path, opts}}
    case Parsing{_, None{}, "", _}: Fail{"Expected one N source file."}
    case Parsing{_, _, pending, _}: Fail{"Missing value for " ++ pending}

def parse_tokens(tokens: List<String>, +allowed: List<&2, String>, +shortest: Bool, state: Parsing)
                  -> Result<&2, &2, String, Args>:
  match tokens:
    case Nil{}: finish(state)
    case Con{token, rest}:
      Result.bind(&2, &2, String, Parsing, Args, option(allowed, token, state, shortest),
        next => parse_tokens(rest, allowed, shortest, next))

def parse(tokens: List<String>, +shortest: Bool) -> Result<&2, &2, String, Args>:
  parse_tokens(tokens, flags(shortest), shortest, Parsing{Nil{}, None{}, "", False{}})

def digits(value: String) -> Bool:
  match value:
    case SNil{}: True{}
    case SCon{Chr{+code}, rest}:
      {(48 <= code : U32) && (code <= 57 : U32) && digits(rest) : Bool}

def significant(value: String) -> String:
  match value:
    case SCon{'0', rest}: significant(rest)
    case _: value

def trim_digits(+value: String, drop: Nat) -> String:
  String.take(value, Nat.sub(String.length(value), drop))

def limit_millis(+value: String, fits: Bool) -> U32:
  match fits:
    case False{}: 4294967295
    case True{}:
      U32.max(1, Maybe.default(&2, U32, U32.read(value), 4294967295))

def scaled_digits(value: String, +up: Nat, +down: Nat) -> String:
  trim_digits(value ++ String.take("0000000000", Nat.min(10n, Nat.sub(up, down))), Nat.sub(down, up))

def checked_millis(finite: Bool, +value: String, +up: Nat, +down: Nat) -> Maybe<&2, U32>:
  match finite value:
    case False{} _: None{}
    case True{} SNil{}: None{}
    case True{} _:
      +scaled = scaled_digits(value, up, down)
      Some{Bool.pick(U32, String.is_empty(scaled), 1, limit_millis(scaled, Nat.is_le(String.length(scaled), 10n)))}

def milliseconds(+value: String, +up: Nat, +down: Nat) -> Maybe<&2, U32>:
  checked_millis({digits(value) && Nat.is_le(Nat.add(String.length(significant(value)), up),
    Nat.add(309n, down)) && Nat.is_gt(Nat.add(String.length(significant(value)), up), Nat.sub(down, 324n)) : Bool},
    significant(value), Nat.add(3n, up), down)

def coefficient(parts: List<&2, String>, up: Nat, down: Nat) -> Maybe<&2, U32>:
  match parts:
    case [whole]: milliseconds(whole, up, down)
    case [whole, +fraction]: milliseconds(whole ++ fraction, up, Nat.add(down, String.length(fraction)))
    case _: None{}

def power_read(found: Maybe<&2, Nat>, mantissa: String, down: Bool) -> Maybe<&2, U32>:
  match found:
    case None{}: None{}
    case Some{+power}:
      +parts = String.split(mantissa, '.')
      Bool.pick(Maybe<&2, U32>, down, coefficient(parts, 0n, power), coefficient(parts, power, 0n))

def exponent(mantissa: String, exp: String) -> Maybe<&2, U32>:
  match exp:
    case SCon{'-', rest}: power_read(Nat.read(rest), mantissa, True{})
    case SCon{'+', rest}: power_read(Nat.read(rest), mantissa, False{})
    case _: power_read(Nat.read(exp), mantissa, False{})

def seconds_parts(parts: List<&2, String>) -> Maybe<&2, U32>:
  match parts:
    case [mantissa]: coefficient(String.split(mantissa, '.'), 0n, 0n)
    case [mantissa, exp]: exponent(mantissa, exp)
    case _: None{}

def unsigned(value: String) -> String:
  match value:
    case SCon{'+', rest}: rest
    case _: value

def duration(value: String) -> Maybe<&2, U32>:
  seconds_parts(String.split(String.to_lower(unsigned(String.trim(value))), 'e'))

def number(value: String) -> Maybe<&2, Nat>:
  Nat.read(unsigned(String.trim(value)))

def timeout_ms(value: Nat) -> U32:
  U32.max(1, Maybe.default(&2, U32, U32.read(Nat.show(value)), 4294967295))

def module_part(part: String) -> Bool:
  match part:
    case SCon{'_', rest}: Words.word_tail(rest)
    case _: Words.word_name(part)

def valid_module(module: String) -> Bool:
  List.all(~&2, ~String, ~module_part, String.split(module, '.'))

def declaration_chars(part: String) -> Bool:
  match part:
    case SNil{}: True{}
    case SCon{Chr{+cp}, rest}:
      {((48 <= cp : U32) && (cp <= 57 : U32) || U32.is_eq(cp, 95) || U32.is_eq(cp, 39) ||
        Letters.is_letter(cp)) && declaration_chars(rest) : Bool}

def declaration_part(+part: String) -> Bool:
  {Bool.not(String.is_empty(part)) && declaration_chars(part) : Bool}

def valid_declaration(name: String) -> Bool:
  List.all(~&2, ~String, ~(part => declaration_part(part)), String.split(name, '.'))
