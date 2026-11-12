import Base
import bend-parse-lib@0.1.0.0/parse.bend as P
import ./FTN.bend as ftn

# ==============================================================================
# 1. Tokens & Unicode Lexer (using Base String/Char/Map & bend-parse-lib)
# ==============================================================================

type Tok is Data:
  EpsT{}
  TauT{}
  DotT{}
  UpT{}
  DownT{}
  OpenT{}
  CloseT{}
  SlashT{}
  EqT{}
  SpaceT{}
  NumT{n: Nat}
  PVarT{v: ftn.PVar}
  SVarT{v: ftn.SVar}
  BadT{}

type Raw is Data:
  RSpace{}
  RDigit{c: Char}
  RLower{c: Char}
  RTok{t: Tok}

def Lex.words() -> Map<&2, Tok>:
  Map.from_list(&2, Tok, [
    ("p", PVarT{ftn.PV_P{}}), ("q", PVarT{ftn.PV_Q{}}), ("r", PVarT{ftn.PV_R{}}),
    ("t", SVarT{ftn.SV_T{}}), ("u", SVarT{ftn.SV_U{}}), ("v", SVarT{ftn.SV_V{}}),
    ("x", SVarT{ftn.SV_X{}}), ("y", SVarT{ftn.SV_Y{}}),
    ("a", SVarT{ftn.SV_A{}}), ("b", SVarT{ftn.SV_B{}}), ("c", SVarT{ftn.SV_C{}})
  ])

def Lex.punct() -> Map<&2, Raw>:
  Map.from_list(&2, Raw, [
    ("(", RTok{OpenT{}}), (")", RTok{CloseT{}}),
    ("/", RTok{SlashT{}}), ("=", RTok{EqT{}}),
    ("ε", RTok{EpsT{}}), ("τ", RTok{TauT{}}), ("·", RTok{DotT{}}),
    ("↑", RTok{UpT{}}), ("↓", RTok{DownT{}})
  ])

def Lex.word_tok(w: String) -> Tok:
  Pair.snd(Map<&2, Tok>, Tok, Map.get(Tok, BadT{}, Lex.words(), w))

def Lex.punct_raw(c: Char) -> Raw:
  Pair.snd(Map<&2, Raw>, Raw, Map.get(Raw, RTok{BadT{}}, Lex.punct(), Char.show(c)))

def Lex.has_leading_zero(s: String) -> Bool:
  match s:
    case SCon{+c, SCon{_, _}}:
      Char.is_eq(c, '0')
    case _:
      False{}

def Lex.num_tok(+s: String) -> Tok:
  Bool.pick(Tok,
    Lex.has_leading_zero(s),
    BadT{},
    Maybe.default(&2, Tok, Maybe.map(&2, Nat, Tok, n => NumT{n}, Nat.read(s)), BadT{}))

def Lex.classify(+c: Char) -> Raw:
  Bool.pick(Raw, Char.is_space(c), RSpace{},
    Bool.pick(Raw, Char.is_digit(c), RDigit{c},
      Bool.pick(Raw, Char.is_lower(c), RLower{c},
        Lex.punct_raw(c))))

def Lex.raw(s: String) -> List<&2, Raw>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{c, rest}:
      Lex.classify(c) <> Lex.raw(rest)

def Lex.emit_state(mode: Nat, rev_buf: String, tail: List<&2, Tok>) -> List<&2, Tok>:
  match mode:
    case 0n:
      tail
    case 1n+m:
      match m:
        case 0n:
          Lex.num_tok(String.reverse(rev_buf)) <> tail
        case 1n+k:
          match k:
            case 0n:
              Lex.word_tok(String.reverse(rev_buf)) <> tail
            case _:
              BadT{} <> tail

def Lex.coalesce(rs: List<&2, Raw>, mode: Nat, rev_buf: String) -> List<&2, Tok>:
  match rs:
    case Nil{}:
      Lex.emit_state(mode, rev_buf, Nil{})
    case Con{r, rest}:
      match r:
        case RSpace{}:
          Lex.emit_state(mode, rev_buf, SpaceT{} <> Lex.coalesce(rest, 0n, SNil{}))
        case RTok{t}:
          Lex.emit_state(mode, rev_buf, t <> Lex.coalesce(rest, 0n, SNil{}))
        case RDigit{d}:
          match mode:
            case 0n:
              Lex.coalesce(rest, 1n, SCon{d, SNil{}})
            case 1n+m:
              match m:
                case 0n:
                  Lex.coalesce(rest, 1n, SCon{d, rev_buf})
                case _:
                  Lex.coalesce(rest, 3n, SNil{})
        case RLower{c}:
          match mode:
            case 0n:
              Lex.coalesce(rest, 2n, SCon{c, SNil{}})
            case 1n+m:
              match m:
                case 0n:
                  Lex.coalesce(rest, 3n, SNil{})
                case 1n+k:
                  match k:
                    case 0n:
                      Lex.coalesce(rest, 2n, SCon{c, rev_buf})
                    case _:
                      Lex.coalesce(rest, 3n, SNil{})

def Tok.is_space(t: Tok) -> Bool:
  match t:
    case SpaceT{}:
      True{}
    case _:
      False{}

def Tok.drop_lead_space(ts: List<&2, Tok>) -> List<&2, Tok>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{+h, +rest}:
      Bool.pick(List<&2, Tok>, Tok.is_space(h), Tok.drop_lead_space(rest), h <> rest)

def Tok.collapse_go(ts: List<&2, Tok>, prev_space: Bool) -> List<&2, Tok>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{+h, rest}:
      +sp = {Tok.is_space(h) : Bool}
      +rec = {Tok.collapse_go(rest, sp) : List<&2, Tok>}
      Bool.pick(List<&2, Tok>, sp && prev_space, rec, h <> rec)

def Lex.tokens(line: String) -> List<&2, Tok>:
  +raw_ts = {Lex.coalesce(Lex.raw(line), 0n, SNil{}) : List<&2, Tok>}
  +trimmed = {List.reverse(&2, Tok, Tok.drop_lead_space(List.reverse(&2, Tok, Tok.drop_lead_space(raw_ts)))) : List<&2, Tok>}
  Tok.collapse_go(trimmed, False{})

# ==============================================================================
# 2. Balanced Parenthesis Tree (`PTree`)
# ==============================================================================

type PTree is Data:
  Atom{t: Tok}
  Grp{xs: List<&2, PTree>}

def PTree.build(ts: List<&2, Tok>, cur_rev: List<&2, PTree>, stack: List<&2, List<&2, PTree>>) -> Maybe<&2, List<&2, PTree>>:
  match ts:
    case Nil{}:
      match stack:
        case Nil{}:
          Some{List.reverse(&2, PTree, cur_rev)}
        case Con{_, _}:
          None{}
    case Con{tok, rest}:
      match tok:
        case BadT{}:
          None{}
        case SpaceT{}:
          match stack:
            case Nil{}:
              PTree.build(rest, Atom{SpaceT{}} <> cur_rev, Nil{})
            case Con{sh, st}:
              PTree.build(rest, cur_rev, Con{sh, st})
        case OpenT{}:
          PTree.build(rest, Nil{}, cur_rev <> stack)
        case CloseT{}:
          match stack:
            case Nil{}:
              None{}
            case Con{parent_rev, st_rest}:
              PTree.build(rest, Grp{List.reverse(&2, PTree, cur_rev)} <> parent_rev, st_rest)
        case other:
          PTree.build(rest, Atom{other} <> cur_rev, stack)

# ==============================================================================
# 3. Top-Level Splitters (`=` and Space Juxtaposition)
# ==============================================================================

type SplitPair is Data:
  SP{lhs: List<&2, PTree>, rhs: List<&2, PTree>}

def Split.prepend(h: PTree, sp: SplitPair) -> SplitPair:
  match sp:
    case SP{lhs, rhs}:
      SP{h <> lhs, rhs}

def Split.pick(hit: Bool, +h: PTree, +t: List<&2, PTree>, rec: Maybe<&2, SplitPair>) -> Maybe<&2, SplitPair>:
  Bool.pick(Maybe<&2, SplitPair>, hit,
    Some{SP{Nil{}, t}},
    Maybe.map(&2, SplitPair, SplitPair, sp => Split.prepend(h, sp), rec))

def PTree.is_eq_tok(pt: PTree) -> Bool:
  match pt:
    case Atom{EqT{}}:
      True{}
    case _:
      False{}

def PTree.is_space(pt: PTree) -> Bool:
  match pt:
    case Atom{SpaceT{}}:
      True{}
    case _:
      False{}

def Split.first_eq(xs: List<&2, PTree>) -> Maybe<&2, SplitPair>:
  match xs:
    case Nil{}:
      None{}
    case Con{+h, +t}:
      Split.pick(PTree.is_eq_tok(h), h, t, Split.first_eq(t))

def PTree.drop_lead_space(xs: List<&2, PTree>) -> List<&2, PTree>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, +rest}:
      Bool.pick(List<&2, PTree>, PTree.is_space(h), PTree.drop_lead_space(rest), h <> rest)

def PTree.trim_space(xs: List<&2, PTree>) -> List<&2, PTree>:
  List.reverse(&2, PTree, PTree.drop_lead_space(List.reverse(&2, PTree, PTree.drop_lead_space(xs))))

def Split.spaces(xs: List<&2, PTree>, cur_rev: List<&2, PTree>) -> List<&2, List<&2, PTree>>:
  match xs:
    case Nil{}:
      [List.reverse(&2, PTree, cur_rev)]
    case Con{pt, rest}:
      match pt:
        case Atom{SpaceT{}}:
          List.reverse(&2, PTree, cur_rev) <> Split.spaces(rest, Nil{})
        case other:
          Split.spaces(rest, other <> cur_rev)

# ==============================================================================
# 4. Strict FTN Grammar Parser (`Base`, `Arrow`, `TurnArg`, `Power`, `EqStmt`)
# ==============================================================================

def Parse.base(t: Tok) -> Maybe<&2, ftn.Base>:
  match t:
    case EpsT{}:
      Some{ftn.EpsB{}}
    case PVarT{v}:
      Some{ftn.PrimeVarB{v}}
    case NumT{+p}:
      Bool.pick(Maybe<&2, ftn.Base>, ftn.Prime.check(p), Some{ftn.PrimeLitB{p}}, None{})
    case _:
      None{}

def Parse.arrow(t: Tok) -> Maybe<&2, ftn.Arrow>:
  match t:
    case UpT{}:
      Some{ftn.UpA{}}
    case DownT{}:
      Some{ftn.DownA{}}
    case _:
      None{}

def Parse.amt_atom(t: Tok) -> Maybe<&2, ftn.AmtAtom>:
  match t:
    case NumT{n}:
      Some{ftn.NumAmt{n}}
    case PVarT{v}:
      Some{ftn.PrimeAmt{v}}
    case SVarT{v}:
      Some{ftn.VarAmt{v}}
    case _:
      None{}

def Parse.denom(t: Tok) -> Maybe<&2, ftn.Denom>:
  match t:
    case NumT{+d}:
      Bool.pick(Maybe<&2, ftn.Denom>, Nat.is_gt(d, 0n), Some{ftn.NatDen{d}}, None{})
    case PVarT{v}:
      Some{ftn.PrimeDen{v}}
    case _:
      None{}

def Parse.wrap_frac(mx: Maybe<&2, ftn.AmtAtom>, md: Maybe<&2, ftn.Denom>) -> Maybe<&2, ftn.TurnArg>:
  match mx md:
    case Some{x} Some{d}:
      Some{ftn.FracTau{x, d}}
    case _ _:
      None{}

def Parse.inner_arg(pts: List<&2, PTree>) -> Maybe<&2, ftn.TurnArg>:
  match pts:
    case Con{Atom{x_tok}, Con{Atom{DotT{}}, Con{Atom{TauT{}}, Nil{}}}}:
      Maybe.map(&2, ftn.AmtAtom, ftn.TurnArg, x => ftn.AtomTau{x}, Parse.amt_atom(x_tok))
    case Con{Atom{x_tok}, Con{Atom{SlashT{}}, Con{Atom{d_tok}, Con{Atom{DotT{}}, Con{Atom{TauT{}}, Nil{}}}}}}:
      Parse.wrap_frac(Parse.amt_atom(x_tok), Parse.denom(d_tok))
    case _:
      None{}

def Parse.turn_arg(pt: PTree) -> Maybe<&2, ftn.TurnArg>:
  match pt:
    case Atom{TauT{}}:
      Some{ftn.BareTau{}}
    case Grp{inner}:
      Parse.inner_arg(inner)
    case _:
      None{}

def Parse.wrap_power(mb: Maybe<&2, ftn.Base>, ma: Maybe<&2, ftn.Arrow>, mg: Maybe<&2, ftn.TurnArg>) -> Maybe<&2, ftn.Power>:
  match mb ma mg:
    case Some{b} Some{a} Some{g}:
      Some{ftn.Pow{b, a, g}}
    case _ _ _:
      None{}

def Parse.power(pts: List<&2, PTree>) -> Maybe<&2, ftn.Power>:
  match pts:
    case Con{Atom{b_tok}, Con{Atom{arr_tok}, Con{exp_pt, Nil{}}}}:
      Parse.wrap_power(Parse.base(b_tok), Parse.arrow(arr_tok), Parse.turn_arg(exp_pt))
    case _:
      None{}

def Parse.powers_step(mp: Maybe<&2, ftn.Power>, mrest: Maybe<&2, List<&2, ftn.Power>>) -> Maybe<&2, List<&2, ftn.Power>>:
  match mp mrest:
    case Some{p} Some{rest}:
      Some{p <> rest}
    case _ _:
      None{}

def Parse.powers_chunks(chunks: List<&2, List<&2, PTree>>) -> Maybe<&2, List<&2, ftn.Power>>:
  match chunks:
    case Nil{}:
      Some{Nil{}}
    case Con{ch, rest}:
      Parse.powers_step(Parse.power(ch), Parse.powers_chunks(rest))

def Parse.chain_trimmed(trimmed: List<&2, PTree>) -> Maybe<&2, List<&2, ftn.Power>>:
  match trimmed:
    case Nil{}:
      None{}
    case Con{h, t}:
      Parse.powers_chunks(Split.spaces(Con{h, t}, Nil{}))

def Parse.chain(pts: List<&2, PTree>) -> Maybe<&2, List<&2, ftn.Power>>:
  Parse.chain_trimmed(PTree.trim_space(pts))

def Parse.wrap_eq(ml: Maybe<&2, List<&2, ftn.Power>>, mr: Maybe<&2, List<&2, ftn.Power>>) -> Maybe<&2, ftn.EqStmt>:
  match ml mr:
    case Some{l} Some{r}:
      Some{ftn.EqS{l, r}}
    case _ _:
      None{}

def Parse.eq_split(sp: Maybe<&2, SplitPair>) -> Maybe<&2, ftn.EqStmt>:
  match sp:
    case None{}:
      None{}
    case Some{SP{lhs_pts, rhs_pts}}:
      Parse.wrap_eq(Parse.chain(lhs_pts), Parse.chain(rhs_pts))

def Parse.eq_stmt(pts: List<&2, PTree>) -> Maybe<&2, ftn.EqStmt>:
  Parse.eq_split(Split.first_eq(pts))

# ==============================================================================
# 5. Pretty-Printer on Confirmed FTN AST
# ==============================================================================

def Show.pvar(v: ftn.PVar) -> String:
  match v:
    case ftn.PV_P{}:
      "p"
    case ftn.PV_Q{}:
      "q"
    case ftn.PV_R{}:
      "r"

def Show.svar(v: ftn.SVar) -> String:
  match v:
    case ftn.SV_T{}:
      "t"
    case ftn.SV_U{}:
      "u"
    case ftn.SV_V{}:
      "v"
    case ftn.SV_X{}:
      "x"
    case ftn.SV_Y{}:
      "y"
    case ftn.SV_A{}:
      "a"
    case ftn.SV_B{}:
      "b"
    case ftn.SV_C{}:
      "c"

def Show.base(b: ftn.Base) -> String:
  match b:
    case ftn.EpsB{}:
      "ε"
    case ftn.PrimeLitB{p}:
      Nat.show(p)
    case ftn.PrimeVarB{v}:
      Show.pvar(v)

def Show.arrow(a: ftn.Arrow) -> String:
  match a:
    case ftn.UpA{}:
      "↑"
    case ftn.DownA{}:
      "↓"

def Show.amt_atom(x: ftn.AmtAtom) -> String:
  match x:
    case ftn.NumAmt{n}:
      Nat.show(n)
    case ftn.PrimeAmt{v}:
      Show.pvar(v)
    case ftn.VarAmt{v}:
      Show.svar(v)

def Show.denom(d: ftn.Denom) -> String:
  match d:
    case ftn.NatDen{n}:
      Nat.show(n)
    case ftn.PrimeDen{v}:
      Show.pvar(v)

def Show.turn_arg(arg: ftn.TurnArg) -> String:
  match arg:
    case ftn.BareTau{}:
      "τ"
    case ftn.AtomTau{x}:
      "(" ++ Show.amt_atom(x) ++ "·τ)"
    case ftn.FracTau{x, d}:
      "(" ++ Show.amt_atom(x) ++ "/" ++ Show.denom(d) ++ "·τ)"

def Show.power(p: ftn.Power) -> String:
  match p:
    case ftn.Pow{b, a, g}:
      Show.base(b) ++ Show.arrow(a) ++ Show.turn_arg(g)

def Show.chain(ps: List<&2, ftn.Power>) -> String:
  String.join(List.foldr(~&2, ~ftn.Power, ~List<&2, String>, ~(p => acc => Show.power(p) <> acc), ps, Nil{}), " ")

def Show.eq(s: ftn.EqStmt) -> String:
  match s:
    case ftn.EqS{lhs, rhs}:
      Show.chain(lhs) ++ " = " ++ Show.chain(rhs)

def Show.eq_list(es: List<&2, ftn.EqStmt>) -> String:
  String.join(List.foldr(~&2, ~ftn.EqStmt, ~List<&2, String>, ~(e => acc => Show.eq(e) <> acc), es, Nil{}), "; ")

# ==============================================================================
# 6. Scoped Block Grouping & Parallel Fork-Join Block Evaluation
# ==============================================================================

type ScanLine is Data:
  BlankSL{}
  UnreadSL{line_no: Nat}
  ParsedSL{line_no: Nat, eq: ftn.EqStmt}

type BlockItem is Data:
  BadItem{line_no: Nat}
  OkItem{line_no: Nat, eq: ftn.EqStmt}

type RawBlock is Data:
  RB{items: List<&2, BlockItem>}

type BlockResult is Data:
  UnreadBR{line_nos: List<&2, Nat>}
  SingleFalseBR{line_no: Nat, eq: ftn.EqStmt}
  SingleHoldsBR{line_no: Nat, eq: ftn.EqStmt}
  MultiFalseBR{start_line: Nat, end_line: Nat, premises: List<&2, ftn.EqStmt>, concl: ftn.EqStmt}
  MultiHoldsBR{start_line: Nat, end_line: Nat, premises: List<&2, ftn.EqStmt>, concl: ftn.EqStmt, cb: ftn.CheckedBlock}

def Line.strip_comment(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+c, +rest}:
      Bool.pick(String,
        Result.is_done(&2, &2, P.Parse.Error, P.Parse.Cur, P.Parse.expect_literal(P.Parse.start(SCon{c, rest}), "--")),
        SNil{},
        SCon{c, Line.strip_comment(rest)})

def Scan.from_parsed(line_no: Nat, meq: Maybe<&2, ftn.EqStmt>) -> ScanLine:
  match meq:
    case None{}:
      UnreadSL{line_no}
    case Some{eq}:
      ParsedSL{line_no, eq}

def Scan.tokens(line_no: Nat, ts: List<&2, Tok>) -> ScanLine:
  match ts:
    case Nil{}:
      BlankSL{}
    case Con{h, t}:
      Scan.from_parsed(line_no, Maybe.bind(&2, List<&2, PTree>, ftn.EqStmt, PTree.build(Con{h, t}, Nil{}, Nil{}), Parse.eq_stmt))

def Scan.lines(ls: List<&2, String>, +line_no: Nat) -> List<&2, ScanLine>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{line, rest}:
      Scan.tokens(line_no, Lex.tokens(Line.strip_comment(line))) <> Scan.lines(rest, 1n+line_no)

def Group.flush_rev(cur_rev: List<&2, BlockItem>, tail: List<&2, RawBlock>) -> List<&2, RawBlock>:
  match cur_rev:
    case Nil{}:
      tail
    case Con{h, t}:
      RB{List.reverse(&2, BlockItem, Con{h, t})} <> tail

def Group.blocks(sls: List<&2, ScanLine>, cur_rev: List<&2, BlockItem>) -> List<&2, RawBlock>:
  match sls:
    case Nil{}:
      Group.flush_rev(cur_rev, Nil{})
    case Con{BlankSL{}, rest}:
      Group.flush_rev(cur_rev, Group.blocks(rest, Nil{}))
    case Con{UnreadSL{ln}, rest}:
      Group.blocks(rest, BadItem{ln} <> cur_rev)
    case Con{ParsedSL{ln, eq}, rest}:
      Group.blocks(rest, OkItem{ln, eq} <> cur_rev)

def BlockItems.unread_lines(items: List<&2, BlockItem>) -> List<&2, Nat>:
  match items:
    case Nil{}:
      Nil{}
    case Con{BadItem{ln}, rest}:
      ln <> BlockItems.unread_lines(rest)
    case Con{OkItem{_, _}, rest}:
      BlockItems.unread_lines(rest)

type SplitLastEq is Data:
  SLE{end_line: Nat, premises: List<&2, ftn.EqStmt>, concl: ftn.EqStmt}

def SplitLastEq.prepend(eq: ftn.EqStmt, sle: SplitLastEq) -> SplitLastEq:
  match sle:
    case SLE{eln, ps, concl}:
      SLE{eln, eq <> ps, concl}

def BlockItems.split_last(rest: List<&2, BlockItem>, ln: Nat, +eq: ftn.EqStmt) -> SplitLastEq:
  match rest:
    case Nil{}:
      SLE{ln, Nil{}, eq}
    case Con{OkItem{ln2, eq2}, r2}:
      SplitLastEq.prepend(eq, BlockItems.split_last(r2, ln2, eq2))
    case Con{BadItem{ln2}, r2}:
      SplitLastEq.prepend(eq, BlockItems.split_last(r2, ln2, eq))

def Eval.multi_from_check(+start_ln: Nat, +end_ln: Nat, +premises: List<&2, ftn.EqStmt>, +concl: ftn.EqStmt, mcb: Maybe<&2, ftn.CheckedBlock>) -> BlockResult:
  match mcb:
    case None{}:
      MultiFalseBR{start_ln, end_ln, premises, concl}
    case Some{cb}:
      MultiHoldsBR{start_ln, end_ln, premises, concl, cb}

def Eval.multi_sle(+start_ln: Nat, sle: SplitLastEq) -> BlockResult:
  match sle:
    case SLE{+end_ln, +premises, +concl}:
      Eval.multi_from_check(start_ln, end_ln, premises, concl, ftn.Block.check_multi(start_ln, end_ln, premises, concl))

def Eval.clean_items(items: List<&2, BlockItem>) -> BlockResult:
  match items:
    case Nil{}:
      UnreadBR{Nil{}}
    case Con{OkItem{+ln, +eq}, Nil{}}:
      Bool.pick(BlockResult, ftn.EqStmt.check_single(eq), SingleHoldsBR{ln, eq}, SingleFalseBR{ln, eq})
    case Con{OkItem{+ln1, eq1}, Con{it2, rest}}:
      Eval.multi_sle(ln1, BlockItems.split_last(Con{it2, rest}, ln1, eq1))
    case Con{BadItem{ln}, _}:
      UnreadBR{[ln]}

def Eval.block_unread_or_clean(unreads: List<&2, Nat>, items: List<&2, BlockItem>) -> BlockResult:
  match unreads:
    case Nil{}:
      Eval.clean_items(items)
    case Con{u, us}:
      UnreadBR{Con{u, us}}

def Eval.block(rb: RawBlock) -> BlockResult:
  match rb:
    case RB{+items}:
      Eval.block_unread_or_clean(BlockItems.unread_lines(items), items)

# Native Bend 2 parallel fork-join tree over blocks
type BTree is Data:
  BTLeaf{val: RawBlock}
  BTNode{lo: BTree, hi: BTree}

def BTree.from_blocks(bs: List<&2, RawBlock>) -> List<&2, BTree>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      BTLeaf{b} <> BTree.from_blocks(rest)

def BTree.pair_pass(ts: List<&2, BTree>) -> List<&2, BTree>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t1, Nil{}}:
      [t1]
    case Con{t1, Con{t2, rest}}:
      BTNode{t1, t2} <> BTree.pair_pass(rest)

def BTree.merge_all(fuel: Nat, ts: List<&2, BTree>) -> List<&2, BTree>:
  match fuel:
    case 0n:
      ts
    case 1n+f:
      BTree.merge_all(f, BTree.pair_pass(ts))

def Eval.tree_par(t: BTree) -> List<&2, BlockResult>:
  match t:
    case BTLeaf{b}:
      [Eval.block(b)]
    case BTNode{lo, hi}:
      r1 r2 = Eval.tree_par(lo) Eval.tree_par(hi)
      List.append(&2, BlockResult, r1, r2)

def Eval.trees_par(ts: List<&2, BTree>) -> List<&2, BlockResult>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      r1 r2 = Eval.tree_par(t) Eval.trees_par(rest)
      List.append(&2, BlockResult, r1, r2)

def Eval.blocks_par(+bs: List<&2, RawBlock>) -> List<&2, BlockResult>:
  +n = {List.length(&2, RawBlock, bs) : Nat}
  Eval.trees_par(BTree.merge_all(n, BTree.from_blocks(bs)))

type Summary is Data:
  Sum{text: String, holds_count: Nat, bad_count: Nat, valid_blocks: List<&2, ftn.CheckedBlock>}

def Summary.unread_line_one(ln: Nat, s: Summary) -> Summary:
  match s:
    case Sum{txt, hc, bc, vbs}:
      Sum{"? line " ++ Nat.show(ln) ++ ": syntax rejected\n" ++ txt, hc, 1n+bc, vbs}

def Summary.unread_lines(lns: List<&2, Nat>, tail: Summary) -> Summary:
  match lns:
    case Nil{}:
      tail
    case Con{ln, rest}:
      Summary.unread_line_one(ln, Summary.unread_lines(rest, tail))

def Summary.step(br: BlockResult, tail: Summary) -> Summary:
  match br tail:
    case UnreadBR{lns} s:
      Summary.unread_lines(lns, s)
    case SingleFalseBR{ln, eq} Sum{txt, hc, bc, vbs}:
      Sum{"✗ line " ++ Nat.show(ln) ++ ": " ++ Show.eq(eq) ++ "\n" ++ txt, hc, 1n+bc, vbs}
    case SingleHoldsBR{+ln, +eq} Sum{txt, hc, bc, vbs}:
      Sum{"✓ line " ++ Nat.show(ln) ++ ": " ++ Show.eq(eq) ++ "\n" ++ txt, 1n+hc, bc, ftn.SingleOK{ln, eq} <> vbs}
    case MultiFalseBR{sln, eln, ps, concl} Sum{txt, hc, bc, vbs}:
      Sum{"✗ lines " ++ Nat.show(sln) ++ "-" ++ Nat.show(eln) ++ ": " ++ Show.eq_list(ps) ++ " ⊢ " ++ Show.eq(concl) ++ "\n" ++ txt, hc, 1n+bc, vbs}
    case MultiHoldsBR{sln, eln, ps, concl, cb} Sum{txt, hc, bc, vbs}:
      Sum{"✓ lines " ++ Nat.show(sln) ++ "-" ++ Nat.show(eln) ++ ": " ++ Show.eq_list(ps) ++ " ⊢ " ++ Show.eq(concl) ++ "\n" ++ txt, 1n+hc, bc, cb <> vbs}

def Read.file(src: String) -> Summary:
  +blocks = {Group.blocks(Scan.lines(String.lines(src), 1n), Nil{}) : List<&2, RawBlock>}
  List.foldr(~&2, ~BlockResult, ~Summary, ~Summary.step, Eval.blocks_par(blocks), Sum{"", 0n, 0n, Nil{}})
