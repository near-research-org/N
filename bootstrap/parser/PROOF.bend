import Base
import ./LAWS.bend as Laws
import ./parser.bend as P

def Laws.prim_tok_not_atom(s):
  {==}

def Laws.parse_encode_stack(e, rest, stack):
  match e:
    case P.Top{}:
      {==}
    case P.Atom{name}:
      {==}
    case P.Bot{a}:
      Laws.parse_encode_stack(a, rest, Con{P.FBot{}, stack})
    case P.Lift{a}:
      Laws.parse_encode_stack(a, rest, Con{P.FLift{}, stack})
    case P.Seal{a}:
      Laws.parse_encode_stack(a, rest, Con{P.FSeal{}, stack})
    case P.Par{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, P.encode_toks_acc(b, rest), Con{P.FPar1{}, stack})
      ih_b = Laws.parse_encode_stack(b, rest, Con{P.FPar2{a}, stack})
      %ih_b : {P.parse_toks(P.encode_toks_acc(a, P.encode_toks_acc(b, rest)), Inr{Con{P.FPar1{}, stack}}) == _ : Maybe<(P.Expr & List<&2, P.Tok>)>}
      ih_a
    case P.Seq{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, P.encode_toks_acc(b, rest), Con{P.FSeq1{}, stack})
      ih_b = Laws.parse_encode_stack(b, rest, Con{P.FSeq2{a}, stack})
      %ih_b : {P.parse_toks(P.encode_toks_acc(a, P.encode_toks_acc(b, rest)), Inr{Con{P.FSeq1{}, stack}}) == _ : Maybe<(P.Expr & List<&2, P.Tok>)>}
      ih_a

def parse_in_done(extra: List<&2, P.Tok>, e: P.Expr) -> {P.parse_toks(extra, Inl{e}) == Some{(e, extra)} : Maybe<(P.Expr & List<&2, P.Tok>)>}:
  match extra:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def Laws.parse_encode_prefix(e, extra):
  s1 = Laws.parse_encode_stack(e, extra, Nil{})
  s2 = parse_in_done(extra, e)
  Equal.trans(
    Maybe<(P.Expr & List<&2, P.Tok>)>,
    P.parse_toks(P.encode_toks_acc(e, extra), Inr{Nil{}}),
    P.parse_toks(extra, Inl{e}),
    Some{(e, extra)},
    s1, s2)

def Laws.parse_encode_roundtrip(e):
  match e:
    case P.Top{}:
      {==}
    case P.Atom{name}:
      {==}
    case P.Bot{a}:
      Laws.parse_encode_stack(a, Nil{}, [P.FBot{}])
    case P.Lift{a}:
      Laws.parse_encode_stack(a, Nil{}, [P.FLift{}])
    case P.Seal{a}:
      Laws.parse_encode_stack(a, Nil{}, [P.FSeal{}])
    case P.Par{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, P.encode_toks_acc(b, Nil{}), [P.FPar1{}])
      ih_b = Laws.parse_encode_stack(b, Nil{}, [P.FPar2{a}])
      %ih_b : {P.parse_toks(P.encode_toks_acc(a, P.encode_toks_acc(b, Nil{})), Inr{[P.FPar1{}]}) == _ : Maybe<(P.Expr & List<&2, P.Tok>)>}
      ih_a
    case P.Seq{+a, +b}:
      ih_a = Laws.parse_encode_stack(a, P.encode_toks_acc(b, Nil{}), [P.FSeq1{}])
      ih_b = Laws.parse_encode_stack(b, Nil{}, [P.FSeq2{a}])
      %ih_b : {P.parse_toks(P.encode_toks_acc(a, P.encode_toks_acc(b, Nil{})), Inr{[P.FSeq1{}]}) == _ : Maybe<(P.Expr & List<&2, P.Tok>)>}
      ih_a

def Laws.parse_full_encode(e):
  sym = Equal.sym(Maybe<(P.Expr & List<&2, P.Tok>)>, P.parse_one(P.encode_toks(e)), Some{(e, Nil{})}, Laws.parse_encode_roundtrip(e))
  %sym : {P.parse_full.fin(_) == Done{e} : Result<&2, &2, String, P.Expr>}
  {==}

def Laws.parse_decl_rejects_empty(rel, ln):
  {==}
