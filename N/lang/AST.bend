# N/lang/AST.bend — Core AST for the N language (v0.1)
import Base

type Param is Data:
  Param{name: String, ty: String}

type Expr is Data:
  ENum{val: String}
  EVar{name: String}
  EUn{op: String, arg: Expr}
  EBin{op: String, lhs: Expr, rhs: Expr}
  ECall{fn: String, args: List<&2, Expr>}

type BodyStmt is Data:
  SLet{name: String, ty: String, val: Expr}
  SReq{cond: Expr}
  SHint{claim: Expr}
  SClaim{claim: Expr}

type TopStmt is Data:
  TClaim{line: U32, claim: Expr}
  TEval{line: U32, expr: Expr}
  TLet{line: U32, name: String, ty: String, val: Expr}
  TDef{line: U32, name: String, params: List<&2, Param>, ret: String, body: Expr}
  TLaw{line: U32, name: String, params: List<&2, Param>, body: List<&2, BodyStmt>}

type ParseRes<a, -A: Kind(a)> is Kind(a):
  PErr{line: U32, msg: String}
  POk{val: A, rest: List<&2, Tok>}

type Tok is Data:
  TId{line: U32, name: String}
  TNum{line: U32, val: String}
  TSym{line: U32, sym: String}
  TNL{line: U32, indent: U32}
