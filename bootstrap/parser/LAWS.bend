import Base
import ./parser.bend as P

law prim_tok_not_atom:
  for +s: String
  {P.is_primitive_tok(P.TAtom{s}) == False{} : Bool}

law parse_encode_stack:
  for +e: P.Expr
  for +rest: List<&2, P.Tok>
  for +stack: List<&2, P.Frame>
  {P.parse_toks(P.encode_toks_acc(e, rest), Inr{stack})
   == P.parse_toks(rest, P.reduce_frames(stack, e))
   : Maybe<(P.Expr & List<&2, P.Tok>)>}

law parse_encode_prefix:
  for +e: P.Expr
  for +extra: List<&2, P.Tok>
  {P.parse_toks(P.encode_toks_acc(e, extra), Inr{Nil{}})
   == Some{(e, extra)}
   : Maybe<(P.Expr & List<&2, P.Tok>)>}

law parse_encode_roundtrip:
  for +e: P.Expr
  {P.parse_one(P.encode_toks(e))
   == Some{(e, Nil{})}
   : Maybe<(P.Expr & List<&2, P.Tok>)>}

law parse_full_encode:
  for +e: P.Expr
  {P.parse_full.fin(P.parse_one(P.encode_toks(e)))
   == Done{e}
   : Result<&2, &2, String, P.Expr>}

law parse_decl_rejects_empty:
  for +rel: String
  for +ln: U32
  {P.parse_decl_toks(rel, ln, Nil{})
   == Fail{rel ++ ":" ++ U32.show(ln) ++ ": empty declaration"}
   : Result<&2, &2, String, P.Decl>}
