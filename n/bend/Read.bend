import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./FTN.bend as ftn

# ==============================================================================
# 1. Pure Binary N3D v1 Cursor & Canonical LEB128 Decoder
# ==============================================================================
#
# Binary layout (N3D v1):
#   - Magic + Version (5 bytes): [0x89, 0x4E, 0x33, 0x44, 0x01]
#   - num_runs: canonical minimal unsigned LEB128 (>= 1)
#   - Run3D x num_runs:
#       - num_ticks: canonical LEB128 (>= 1)
#       - TickIso x num_ticks:
#           - lhs_len: canonical LEB128 (>= 1), followed by Step3D x lhs_len
#           - rhs_len: canonical LEB128 (>= 1), followed by Step3D x rhs_len
#       - Step3D:
#           - ax1 (1 byte): 0 -> Ax0{}, 1 -> Ax1{}, 2 -> Ax2{}, >= 3 -> rejected
#           - ax2 (1 byte): 0 -> Ax0{}, 1 -> Ax1{}, 2 -> Ax2{}, >= 3 -> rejected
#           - lhs_id: canonical LEB128 (0 -> Eps{}, >= 1 -> Mint{id})
#           - rhs_id: canonical LEB128 (0 -> Eps{}, >= 1 -> Mint{id})
#   - Exact EOF: pos == len after reading num_runs runs.

type BCur is Type:
  BCur{bytes: Bytes.Bytes, pos: U32, len: U32}

def BCur.from_len(r: Bytes.Bytes & U32) -> BCur:
  (b, len) = r
  BCur{b, 0, len}

def BCur.new(b: Bytes.Bytes) -> BCur:
  BCur.from_len(Bytes.length(b))

def BCur.next_byte_fin(+next_pos: U32, +len: U32, r: Bytes.Bytes & Maybe<&2, U32>) -> BCur & Maybe<&2, U32>:
  (b, mv) = r
  (BCur{b, next_pos, len}, mv)

def BCur.next_byte_if(ok: Bool, b: Bytes.Bytes, +pos: U32, +len: U32) -> BCur & Maybe<&2, U32>:
  match ok:
    case False{}:
      (BCur{b, pos, len}, None{})
    case True{}:
      BCur.next_byte_fin((pos + 1 : U32), len, Bytes.get(b, pos))

def BCur.next_byte(c: BCur) -> BCur & Maybe<&2, U32>:
  BCur{b, +pos, +len} = c
  BCur.next_byte_if(U32.is_lt(pos, len), b, pos, len)

def BCur.expect_eq(eq: Bool, c: BCur) -> BCur & Bool:
  match eq:
    case False{}:
      (c, False{})
    case True{}:
      (c, True{})

def BCur.expect_one(+exp: U32, r: BCur & Maybe<&2, U32>) -> BCur & Bool:
  match r:
    case Tuple{c2, None{}}:
      (c2, False{})
    case Tuple{c2, Some{+got}}:
      BCur.expect_eq(U32.is_eq(got, exp), c2)

def BCur.expect_bytes_go(expected: List<&2, U32>, state: BCur & Bool) -> BCur & Bool:
  match expected state:
    case _ Tuple{c, False{}}:
      (c, False{})
    case Nil{} Tuple{c, True{}}:
      (c, True{})
    case Con{+exp, rest} Tuple{c, True{}}:
      BCur.expect_bytes_go(rest, BCur.expect_one(exp, BCur.next_byte(c)))

def BCur.read_magic(c: BCur) -> BCur & Bool:
  BCur.expect_bytes_go([137, 78, 51, 68, 1], (c, True{}))

def Varint.fin_if(ok: Bool, c: BCur, +val: U32) -> BCur & Maybe<&2, U32>:
  match ok:
    case False{}:
      (c, None{})
    case True{}:
      (c, Some{val})

def BCur.varint_b3(r: BCur & Maybe<&2, U32>, +acc: U32) -> BCur & Maybe<&2, U32>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{+b3}}:
      +ok = {U32.is_ge(b3, 1) && U32.is_lt(b3, 128) : Bool}
      Varint.fin_if(ok, c, (acc .|. U32.shln(b3, 21n) : U32))

def BCur.varint_b2_more(more: Bool, c: BCur, +b2: U32, +acc: U32) -> BCur & Maybe<&2, U32>:
  match more:
    case False{}:
      Varint.fin_if(U32.is_ge(b2, 1), c, (acc .|. U32.shln(b2, 14n) : U32))
    case True{}:
      +acc2 = {(acc .|. U32.shln((b2 .&. 127 : U32), 14n) : U32) : U32}
      BCur.varint_b3(BCur.next_byte(c), acc2)

def BCur.varint_b2(r: BCur & Maybe<&2, U32>, +acc: U32) -> BCur & Maybe<&2, U32>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{+b2}}:
      BCur.varint_b2_more(U32.is_ge(b2, 128), c, b2, acc)

def BCur.varint_b1_more(more: Bool, c: BCur, +b1: U32, +acc: U32) -> BCur & Maybe<&2, U32>:
  match more:
    case False{}:
      Varint.fin_if(U32.is_ge(b1, 1), c, (acc .|. U32.shln(b1, 7n) : U32))
    case True{}:
      +acc2 = {(acc .|. U32.shln((b1 .&. 127 : U32), 7n) : U32) : U32}
      BCur.varint_b2(BCur.next_byte(c), acc2)

def BCur.varint_b1(r: BCur & Maybe<&2, U32>, +acc: U32) -> BCur & Maybe<&2, U32>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{+b1}}:
      BCur.varint_b1_more(U32.is_ge(b1, 128), c, b1, acc)

def BCur.varint_b0_more(more: Bool, c: BCur, +b0: U32) -> BCur & Maybe<&2, U32>:
  match more:
    case False{}:
      (c, Some{b0})
    case True{}:
      BCur.varint_b1(BCur.next_byte(c), (b0 .&. 127 : U32))

def BCur.read_varint_fin(r: BCur & Maybe<&2, U32>) -> BCur & Maybe<&2, U32>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{+b0}}:
      BCur.varint_b0_more(U32.is_ge(b0, 128), c, b0)

def BCur.read_varint(c: BCur) -> BCur & Maybe<&2, U32>:
  BCur.read_varint_fin(BCur.next_byte(c))

def BCur.count_ge1_if(ok: Bool, c: BCur, +v: U32) -> BCur & Maybe<&2, Nat>:
  match ok:
    case False{}:
      (c, None{})
    case True{}:
      (c, Some{U32.to_nat(v)})

def BCur.count_ge1_fin(r: BCur & Maybe<&2, U32>) -> BCur & Maybe<&2, Nat>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{BCur{b, +pos, +len}, Some{+v}}:
      +ok = {U32.is_ge(v, 1) && U32.is_le(v, (len - pos : U32)) : Bool}
      BCur.count_ge1_if(ok, BCur{b, pos, len}, v)

def BCur.read_count_ge1(c: BCur) -> BCur & Maybe<&2, Nat>:
  BCur.count_ge1_fin(BCur.read_varint(c))

# ==============================================================================
# 2. Coordinate-Free 3D + Time AST Decoding (Step3D, TickIso, Run3D)
# ==============================================================================

def Parse.axis_byte(+tag: U32) -> Maybe<&2, ftn.Axis>:
  Bool.pick(Maybe<&2, ftn.Axis>, U32.is_eq(tag, 0), Some{ftn.Ax0{}},
    Bool.pick(Maybe<&2, ftn.Axis>, U32.is_eq(tag, 1), Some{ftn.Ax1{}},
      Bool.pick(Maybe<&2, ftn.Axis>, U32.is_eq(tag, 2), Some{ftn.Ax2{}},
        None{})))

def Parse.atom_u32_if(is_zero: Bool, +v: U32) -> ftn.Atom:
  match is_zero:
    case True{}:
      ftn.Eps{}
    case False{}:
      ftn.Mint{U32.to_nat(v)}

def Parse.atom_u32(+v: U32) -> ftn.Atom:
  Parse.atom_u32_if(U32.is_eq(v, 0), v)

def BCur.read_step_rhs(ax1: ftn.Axis, ax2: ftn.Axis, lhs: ftn.Atom, r: BCur & Maybe<&2, U32>) -> BCur & Maybe<&2, ftn.Step3D>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{rhs_u32}}:
      (c, Some{ftn.Step3D{ax1, ax2, lhs, Parse.atom_u32(rhs_u32)}})

def BCur.read_step_lhs(ax1: ftn.Axis, ax2: ftn.Axis, r: BCur & Maybe<&2, U32>) -> BCur & Maybe<&2, ftn.Step3D>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{lhs_u32}}:
      BCur.read_step_rhs(ax1, ax2, Parse.atom_u32(lhs_u32), BCur.read_varint(c))

def BCur.read_step_ax2_opt(ax1: ftn.Axis, c: BCur, max2: Maybe<&2, ftn.Axis>) -> BCur & Maybe<&2, ftn.Step3D>:
  match max2:
    case None{}:
      (c, None{})
    case Some{ax2}:
      BCur.read_step_lhs(ax1, ax2, BCur.read_varint(c))

def BCur.read_step_ax2(ax1: ftn.Axis, r: BCur & Maybe<&2, U32>) -> BCur & Maybe<&2, ftn.Step3D>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{tag2}}:
      BCur.read_step_ax2_opt(ax1, c, Parse.axis_byte(tag2))

def BCur.read_step_ax1_opt(c: BCur, max1: Maybe<&2, ftn.Axis>) -> BCur & Maybe<&2, ftn.Step3D>:
  match max1:
    case None{}:
      (c, None{})
    case Some{ax1}:
      BCur.read_step_ax2(ax1, BCur.next_byte(c))

def BCur.read_step_ax1(r: BCur & Maybe<&2, U32>) -> BCur & Maybe<&2, ftn.Step3D>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{tag1}}:
      BCur.read_step_ax1_opt(c, Parse.axis_byte(tag1))

def BCur.read_step(c: BCur) -> BCur & Maybe<&2, ftn.Step3D>:
  BCur.read_step_ax1(BCur.next_byte(c))

def BCur.step_acc(r: BCur & Maybe<&2, ftn.Step3D>, acc: List<&2, ftn.Step3D>) -> BCur & Maybe<&2, List<&2, ftn.Step3D>>:
  match r:
    case Tuple{c2, None{}}:
      (c2, None{})
    case Tuple{c2, Some{st}}:
      (c2, Some{st <> acc})

def BCur.read_steps_go(rem: Nat, state: BCur & Maybe<&2, List<&2, ftn.Step3D>>) -> BCur & Maybe<&2, List<&2, ftn.Step3D>>:
  match rem state:
    case _ Tuple{c, None{}}:
      (c, None{})
    case 0n Tuple{c, Some{rev_acc}}:
      (c, Some{List.reverse(&2, ftn.Step3D, rev_acc)})
    case 1n+rp Tuple{c, Some{rev_acc}}:
      BCur.read_steps_go(rp, BCur.step_acc(BCur.read_step(c), rev_acc))

def BCur.read_chain_fin(r: BCur & Maybe<&2, Nat>) -> BCur & Maybe<&2, List<&2, ftn.Step3D>>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{n}}:
      BCur.read_steps_go(n, (c, Some{Nil{}}))

def BCur.read_chain(c: BCur) -> BCur & Maybe<&2, List<&2, ftn.Step3D>>:
  BCur.read_chain_fin(BCur.read_count_ge1(c))

def BCur.read_tick_rhs(lhs: List<&2, ftn.Step3D>, r: BCur & Maybe<&2, List<&2, ftn.Step3D>>) -> BCur & Maybe<&2, ftn.TickIso>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{rhs}}:
      (c, Some{ftn.TickIso{lhs, rhs}})

def BCur.read_tick_lhs(r: BCur & Maybe<&2, List<&2, ftn.Step3D>>) -> BCur & Maybe<&2, ftn.TickIso>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{lhs}}:
      BCur.read_tick_rhs(lhs, BCur.read_chain(c))

def BCur.read_tick(c: BCur) -> BCur & Maybe<&2, ftn.TickIso>:
  BCur.read_tick_lhs(BCur.read_chain(c))

def BCur.tick_acc(r: BCur & Maybe<&2, ftn.TickIso>, acc: List<&2, ftn.TickIso>) -> BCur & Maybe<&2, List<&2, ftn.TickIso>>:
  match r:
    case Tuple{c2, None{}}:
      (c2, None{})
    case Tuple{c2, Some{tk}}:
      (c2, Some{tk <> acc})

def BCur.read_ticks_go(rem: Nat, state: BCur & Maybe<&2, List<&2, ftn.TickIso>>) -> BCur & Maybe<&2, List<&2, ftn.TickIso>>:
  match rem state:
    case _ Tuple{c, None{}}:
      (c, None{})
    case 0n Tuple{c, Some{rev_acc}}:
      (c, Some{List.reverse(&2, ftn.TickIso, rev_acc)})
    case 1n+rp Tuple{c, Some{rev_acc}}:
      BCur.read_ticks_go(rp, BCur.tick_acc(BCur.read_tick(c), rev_acc))

def BCur.read_run_ticks(r: BCur & Maybe<&2, List<&2, ftn.TickIso>>) -> BCur & Maybe<&2, ftn.Run3D>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{ticks}}:
      (c, Some{ftn.Run3D{ticks}})

def BCur.read_run_cnt(r: BCur & Maybe<&2, Nat>) -> BCur & Maybe<&2, ftn.Run3D>:
  match r:
    case Tuple{c, None{}}:
      (c, None{})
    case Tuple{c, Some{n}}:
      BCur.read_run_ticks(BCur.read_ticks_go(n, (c, Some{Nil{}})))

def BCur.read_run(c: BCur) -> BCur & Maybe<&2, ftn.Run3D>:
  BCur.read_run_cnt(BCur.read_count_ge1(c))

def BCur.run_acc(r: BCur & Maybe<&2, ftn.Run3D>, acc: List<&2, ftn.Run3D>) -> BCur & Maybe<&2, List<&2, ftn.Run3D>>:
  match r:
    case Tuple{c2, None{}}:
      (c2, None{})
    case Tuple{c2, Some{rn}}:
      (c2, Some{rn <> acc})

def BCur.read_runs_go(rem: Nat, state: BCur & Maybe<&2, List<&2, ftn.Run3D>>) -> BCur & Maybe<&2, List<&2, ftn.Run3D>>:
  match rem state:
    case _ Tuple{c, None{}}:
      (c, None{})
    case 0n Tuple{c, Some{rev_acc}}:
      (c, Some{List.reverse(&2, ftn.Run3D, rev_acc)})
    case 1n+rp Tuple{c, Some{rev_acc}}:
      BCur.read_runs_go(rp, BCur.run_acc(BCur.read_run(c), rev_acc))

def Parse.eof_if(at_eof: Bool, runs: List<&2, ftn.Run3D>) -> Maybe<&2, List<&2, ftn.Run3D>>:
  match at_eof:
    case False{}:
      None{}
    case True{}:
      Some{runs}

def Parse.runs_eof(r: BCur & Maybe<&2, List<&2, ftn.Run3D>>) -> Maybe<&2, List<&2, ftn.Run3D>>:
  match r:
    case Tuple{BCur{_, _, _}, None{}}:
      None{}
    case Tuple{BCur{_, pos, len}, Some{runs}}:
      Parse.eof_if(U32.is_eq(pos, len), runs)

def Parse.runs_cnt(r: BCur & Maybe<&2, Nat>) -> Maybe<&2, List<&2, ftn.Run3D>>:
  match r:
    case Tuple{BCur{_, _, _}, None{}}:
      None{}
    case Tuple{c, Some{num_runs}}:
      Parse.runs_eof(BCur.read_runs_go(num_runs, (c, Some{Nil{}})))

def Parse.after_magic(r: BCur & Bool) -> Maybe<&2, List<&2, ftn.Run3D>>:
  match r:
    case Tuple{BCur{_, _, _}, False{}}:
      None{}
    case Tuple{c, True{}}:
      Parse.runs_cnt(BCur.read_count_ge1(c))

def Parse.bytes(b: Bytes.Bytes) -> Maybe<&2, List<&2, ftn.Run3D>>:
  Parse.after_magic(BCur.read_magic(BCur.new(b)))

def Parse.hex_opt(mb: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, List<&2, ftn.Run3D>>:
  match mb:
    case None{}:
      None{}
    case Some{b}:
      Parse.bytes(b)

def Parse.hex(+s: String) -> Maybe<&2, List<&2, ftn.Run3D>>:
  Parse.hex_opt(Bytes.from_hex(s))

# ==============================================================================
# 3. Diagnostic Formatter on Decoded 3D + Time Runs (For CLI & Lean Docstrings)
# ==============================================================================

def Show.atom(a: ftn.Atom) -> String:
  match a:
    case ftn.Eps{}:
      "ε"
    case ftn.Mint{id}:
      "#" ++ Nat.show(id)

def Show.axis(ax: ftn.Axis) -> String:
  match ax:
    case ftn.Ax0{}:
      "0"
    case ftn.Ax1{}:
      "1"
    case ftn.Ax2{}:
      "2"

def Show.step(s: ftn.Step3D) -> String:
  match s:
    case ftn.Step3D{ax1, ax2, lhs, rhs}:
      "(" ++ Show.axis(ax1) ++ "," ++ Show.axis(ax2) ++ " " ++ Show.atom(lhs) ++ " " ++ Show.atom(rhs) ++ ")"

def Show.chain(ss: List<&2, ftn.Step3D>) -> String:
  String.join(List.foldr(~&2, ~ftn.Step3D, ~List<&2, String>, ~(s => acc => Show.step(s) <> acc), ss, Nil{}), " ")

def Show.tick(t: ftn.TickIso) -> String:
  match t:
    case ftn.TickIso{lhs, rhs}:
      Show.chain(lhs) ++ " 𝒩 " ++ Show.chain(rhs)

def Show.ticks(ts: List<&2, ftn.TickIso>) -> String:
  String.join(List.foldr(~&2, ~ftn.TickIso, ~List<&2, String>, ~(t => acc => Show.tick(t) <> acc), ts, Nil{}), "; ")

def Show.run_split(sp: List<&2, ftn.TickIso> & ftn.TickIso) -> String:
  (premises, concl) = sp
  Show.ticks(premises) ++ " ⊢ " ++ Show.tick(concl)

def Show.run(r: ftn.Run3D) -> String:
  match r:
    case ftn.Run3D{Nil{}}:
      ""
    case ftn.Run3D{Con{t, Nil{}}}:
      Show.tick(t)
    case ftn.Run3D{Con{t1, Con{t2, rest}}}:
      Show.run_split(ftn.Ticks.split_last(Con{t2, rest}, t1))

# ==============================================================================
# 4. Parallel Fork-Join Run Verification & Summary
# ==============================================================================

type IndexedRun is Data:
  IR{run_no: Nat, run: ftn.Run3D}

type RunResult is Data:
  RunFalse{run_no: Nat, run: ftn.Run3D}
  RunHolds{run_no: Nat, run: ftn.Run3D, cr: ftn.CheckedRun}

def IndexedRun.number(rs: List<&2, ftn.Run3D>, +idx: Nat) -> List<&2, IndexedRun>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{r, rest}:
      IR{idx, r} <> IndexedRun.number(rest, 1n+idx)

def Eval.run_from_check(run_no: Nat, run: ftn.Run3D, mcr: Maybe<&2, ftn.CheckedRun>) -> RunResult:
  match mcr:
    case None{}:
      RunFalse{run_no, run}
    case Some{cr}:
      RunHolds{run_no, run, cr}

def Eval.one_run(ir: IndexedRun) -> RunResult:
  match ir:
    case IR{+run_no, +run}:
      Eval.run_from_check(run_no, run, ftn.Run3D.check(run_no, run))

type RTree is Data:
  RTLeaf{val: IndexedRun}
  RTNode{lo: RTree, hi: RTree}

def RTree.from_runs(irs: List<&2, IndexedRun>) -> List<&2, RTree>:
  match irs:
    case Nil{}:
      Nil{}
    case Con{ir, rest}:
      RTLeaf{ir} <> RTree.from_runs(rest)

def RTree.pair_pass(ts: List<&2, RTree>) -> List<&2, RTree>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t1, Nil{}}:
      [t1]
    case Con{t1, Con{t2, rest}}:
      RTNode{t1, t2} <> RTree.pair_pass(rest)

def RTree.merge_all(fuel: Nat, ts: List<&2, RTree>) -> List<&2, RTree>:
  match fuel:
    case 0n:
      ts
    case 1n+f:
      RTree.merge_all(f, RTree.pair_pass(ts))

def Eval.tree_par(t: RTree) -> List<&2, RunResult>:
  match t:
    case RTLeaf{ir}:
      [Eval.one_run(ir)]
    case RTNode{lo, hi}:
      r1 r2 = Eval.tree_par(lo) Eval.tree_par(hi)
      List.append(&2, RunResult, r1, r2)

def Eval.trees_par(ts: List<&2, RTree>) -> List<&2, RunResult>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      r1 r2 = Eval.tree_par(t) Eval.trees_par(rest)
      List.append(&2, RunResult, r1, r2)

def Eval.runs_par(rs: List<&2, ftn.Run3D>) -> List<&2, RunResult>:
  +irs = {IndexedRun.number(rs, 1n) : List<&2, IndexedRun>}
  +n = {List.length(&2, IndexedRun, irs) : Nat}
  Eval.trees_par(RTree.merge_all(n, RTree.from_runs(irs)))

type Summary is Data:
  Sum{text: String, holds_count: Nat, bad_count: Nat, valid_runs: List<&2, ftn.CheckedRun>}

def Summary.step(rr: RunResult, tail: Summary) -> Summary:
  match rr tail:
    case RunFalse{rno, run} Sum{txt, hc, bc, vrs}:
      Sum{"✗ run " ++ Nat.show(rno) ++ ": " ++ Show.run(run) ++ "\n" ++ txt, hc, 1n+bc, vrs}
    case RunHolds{rno, run, cr} Sum{txt, hc, bc, vrs}:
      Sum{"✓ run " ++ Nat.show(rno) ++ ": " ++ Show.run(run) ++ "\n" ++ txt, 1n+hc, bc, cr <> vrs}

def Read.from_parsed(mruns: Maybe<&2, List<&2, ftn.Run3D>>) -> Summary:
  match mruns:
    case None{}:
      Sum{"? binary N3D v1 format rejected\n", 0n, 1n, Nil{}}
    case Some{runs}:
      List.foldr(~&2, ~RunResult, ~Summary, ~Summary.step, Eval.runs_par(runs), Sum{"", 0n, 0n, Nil{}})

def Read.bytes(b: Bytes.Bytes) -> Summary:
  Read.from_parsed(Parse.bytes(b))
