# Machine-checked proofs of N's Stage-0 prefix grammar and stack parser laws.
import Base
import ./src/parser/ast.bend as Ast
import ./LAWS.bend as Laws

def Laws.six_generators_classified():
  {==}

def Laws.parse_encode_stack(e, rest, stack):
  match e:
    case Ast.Top{}:
      {==}
    case Ast.Atom{name}:
      {==}
    case Ast.Bot{a}:
      Laws.parse_encode_stack(a, rest, Con{Ast.FBot{}, stack})
    case Ast.Lift{a}:
      Laws.parse_encode_stack(a, rest, Con{Ast.FLift{}, stack})
    case Ast.Seal{a}:
      Laws.parse_encode_stack(a, rest, Con{Ast.FSeal{}, stack})
    case Ast.Par{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, Ast.encode_toks_acc(b, rest), Con{Ast.FPar1{}, stack})
      ih_b = Laws.parse_encode_stack(b, rest, Con{Ast.FPar2{a}, stack})
      %ih_b : {Ast.parse_toks(Ast.encode_toks_acc(a, Ast.encode_toks_acc(b, rest)), Inr{Con{Ast.FPar1{}, stack}}) == _ : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}
      ih_a
    case Ast.Seq{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, Ast.encode_toks_acc(b, rest), Con{Ast.FSeq1{}, stack})
      ih_b = Laws.parse_encode_stack(b, rest, Con{Ast.FSeq2{a}, stack})
      %ih_b : {Ast.parse_toks(Ast.encode_toks_acc(a, Ast.encode_toks_acc(b, rest)), Inr{Con{Ast.FSeq1{}, stack}}) == _ : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}
      ih_a

def Laws.parse_encode_roundtrip(e):
  match e:
    case Ast.Top{}:
      {==}
    case Ast.Atom{name}:
      {==}
    case Ast.Bot{a}:
      Laws.parse_encode_stack(a, Nil{}, [Ast.FBot{}])
    case Ast.Lift{a}:
      Laws.parse_encode_stack(a, Nil{}, [Ast.FLift{}])
    case Ast.Seal{a}:
      Laws.parse_encode_stack(a, Nil{}, [Ast.FSeal{}])
    case Ast.Par{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, Ast.encode_toks_acc(b, Nil{}), [Ast.FPar1{}])
      ih_b = Laws.parse_encode_stack(b, Nil{}, [Ast.FPar2{a}])
      %ih_b : {Ast.parse_toks(Ast.encode_toks_acc(a, Ast.encode_toks_acc(b, Nil{})), Inr{[Ast.FPar1{}]}) == _ : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}
      ih_a
    case Ast.Seq{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, Ast.encode_toks_acc(b, Nil{}), [Ast.FSeq1{}])
      ih_b = Laws.parse_encode_stack(b, Nil{}, [Ast.FSeq2{a}])
      %ih_b : {Ast.parse_toks(Ast.encode_toks_acc(a, Ast.encode_toks_acc(b, Nil{})), Inr{[Ast.FSeq1{}]}) == _ : Maybe<(Ast.Expr & List<&2, Ast.Tok>)>}
      ih_a
