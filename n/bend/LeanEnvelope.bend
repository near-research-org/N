# The common header and name generation for emitted Lean documents.
import Base
import ./CanonicalWords.bend as Names

def first_codepoint(text: String) -> U32:
  match text:
    case SNil{}: 0
    case SCon{Chr{cp}, _}: cp

def capitalize(+first: Bool, +cp: U32) -> U32:
  Bool.pick(U32, Bool.and(first, {((97 <= cp : U32) && (cp <= 122 : U32)) : Bool}), (cp - 32 : U32),
    Bool.pick(U32, Bool.and(Bool.not(first), {((65 <= cp : U32) && (cp <= 90 : U32)) : Bool}), (cp + 32 : U32), cp))

def namespace_prepend(keep: Bool, cp: U32, tail: String) -> String:
  match keep:
    case True{}: SCon{Chr{cp}, tail}
    case False{}: tail

def namespace_stem(stem: String, +first: Bool) -> String:
  match stem:
    case SNil{}: ""
    case SCon{Chr{+cp}, rest}:
      +keep = Bool.or(Names.ascii_letter(cp), {((48 <= cp : U32) && (cp <= 57 : U32)) : Bool})
      namespace_prepend(keep, capitalize(first, cp), namespace_stem(rest, Bool.not(keep)))

def filename(parts: List<&2, String>) -> String:
  match parts:
    case Nil{}: ""
    case Con{part, Nil{}}: part
    case Con{_, rest}: filename(rest)

def stem_parts(parts: List<&2, String>) -> String:
  match parts:
    case Nil{}: ""
    case Con{part, Nil{}}: part
    case Con{part, Con{_, Nil{}}}: part
    case Con{part, rest}: part ++ "." ++ stem_parts(rest)

def stem_namespace(+stem: String) -> String:
  Bool.pick(String, Names.ascii_letter(first_codepoint(stem)), stem, "Source" ++ stem)

def path_namespace(path: String) -> String:
  stem_namespace(namespace_stem(stem_parts(String.split(filename(String.split(path, '/')), '.')), True{}))

def full_namespace(+name: String) -> String:
  Bool.pick(String, Bool.or(String.eq(name, "NCanonical"), String.starts_with(name, "NCanonical.")),
    name, "NCanonical." ++ name)

def render(+namespace: String, body: String) -> String:
  "import Mathlib\n\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n\n" ++
    "noncomputable section\n\nnamespace " ++ namespace ++ "\n\n" ++ body ++ "end " ++ namespace ++ "\n\nend\n"
