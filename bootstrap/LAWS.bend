# Formal specification laws for N's six-primitive Stage-0 seed in Bend 2.
import Base
import ./src/parser/ast.bend as Ast

# 1. Exact classification of the six universal generators (⊤, ⊥, ↑, ▸, ⊗, ∘).
law six_generators_classified:
  {Ast.is_primitive("⊤") && Ast.is_primitive("⊥") && Ast.is_primitive("↑") &&
   Ast.is_primitive("▸") && Ast.is_primitive("⊗") && Ast.is_primitive("∘") &&
   Bool.not(Ast.is_primitive("ℕ")) && Bool.not(Ast.is_primitive("𝒩⊤"))
   == True{} : Bool}

# 2. Universal stack-machine step invariant for N's prefix grammar:
#    For every AST `e`, continuation token stream `rest`, and pending frame stack `stack`,
#    parsing `encode_toks_acc(e, rest)` reduces `e` onto `stack` and leaves `rest`.
law parse_encode_stack:
  for +e: Ast.Expr
  for +rest: List<&2, Ast.Tok>
  for +stack: List<&2, Ast.Frame>
  {Ast.parse_toks(Ast.encode_toks_acc(e, rest), Inr{stack})
   == Ast.parse_toks(rest, Ast.reduce_frames(stack, e))
   : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}

# 3. Universal prefix parse/print round-trip theorem:
#    Every N expression `e` encodes to a prefix token stream that `parse_one`
#    uniquely decodes back to `(e, Nil{})` with zero trailing tokens.
law parse_encode_roundtrip:
  for +e: Ast.Expr
  {Ast.parse_one(Ast.encode_toks(e))
   == Some{(e, Nil{})}
   : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}
