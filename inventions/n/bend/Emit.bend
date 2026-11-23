import Base
import ./FTN.bend as ftn
import ./Read.bend as read

# ==============================================================================
# 1. Lean 4 Minted Rotor Identifiers & Scoped `ForwardAmount` Binder Emission
# ==============================================================================

def Lean.mint_ident(id: Nat) -> String:
  "s_" ++ Nat.show(id)

def Lean.mint_at(env: List<&2, Nat>, idx: Nat) -> Nat:
  match env idx:
    case Nil{} _:
      1n
    case Con{id, _} 0n:
      id
    case Con{_, rest} 1n+ip:
      Lean.mint_at(rest, ip)

def Emit.binders_env(env: List<&2, Nat>) -> String:
  match env:
    case Nil{}:
      ""
    case Con{id, rest}:
      " (" ++ Lean.mint_ident(id) ++ " : ForwardAmount)" ++ Emit.binders_env(rest)

# ==============================================================================
# 2. Lean 4 3D + Time Spin-Force Printer, Polynomials & Compositional Proofs
# ==============================================================================

def Lean.show_axis(ax: ftn.Axis) -> String:
  match ax:
    case ftn.Ax0{}:
      "Axis3D.ax0"
    case ftn.Ax1{}:
      "Axis3D.ax1"
    case ftn.Ax2{}:
      "Axis3D.ax2"

def Lean.show_atom_real(a: ftn.Atom) -> String:
  match a:
    case ftn.Eps{}:
      "(1 : ℝ)"
    case ftn.Mint{id}:
      Lean.mint_ident(id) ++ ".val"

def Lean.show_step(s: ftn.Step3D) -> String:
  match s:
    case ftn.Step3D{ax1, ax2, lhs, rhs}:
      "Step3D.mk " ++ Lean.show_axis(ax1) ++ " " ++ Lean.show_axis(ax2) ++ " " ++ Lean.show_atom_real(lhs) ++ " " ++ Lean.show_atom_real(rhs)

def Lean.show_chain_list(ss: List<&2, ftn.Step3D>) -> String:
  match ss:
    case Nil{}:
      "([] : List Step3D)"
    case Con{s, rest}:
      "[" ++ String.join(List.foldr(~&2, ~ftn.Step3D, ~List<&2, String>, ~(x => acc => Lean.show_step(x) <> acc), Con{s, rest}, Nil{}), ", ") ++ "]"

def Lean.show_tick_eq(t: ftn.TickIso) -> String:
  match t:
    case ftn.TickIso{lhs, rhs}:
      "evalChain3D " ++ Lean.show_chain_list(lhs) ++ " = evalChain3D " ++ Lean.show_chain_list(rhs)

def Lean.sint_real(x: ftn.SInt) -> String:
  match x:
    case ftn.Pos{n}:
      "(" ++ Nat.show(n) ++ " : ℝ)"
    case ftn.NegS{n}:
      "(-(" ++ Nat.show(1n+n) ++ " : ℝ))"

def Lean.var_real(env: List<&2, Nat>, idx: Nat) -> String:
  Lean.mint_ident(Lean.mint_at(env, idx)) ++ ".val"

def Lean.var_pos(env: List<&2, Nat>, idx: Nat) -> String:
  Lean.mint_ident(Lean.mint_at(env, idx)) ++ ".property"

def Lean.vars_real(+env: List<&2, Nat>, vs: List<&2, Nat>) -> String:
  match vs:
    case Nil{}:
      "(1 : ℝ)"
    case Con{v, Nil{}}:
      Lean.var_real(env, v)
    case Con{v, Con{v2, rest}}:
      "(" ++ Lean.var_real(env, v) ++ " * " ++ Lean.vars_real(env, Con{v2, rest}) ++ ")"

def Lean.vars_pos(+env: List<&2, Nat>, vs: List<&2, Nat>) -> String:
  match vs:
    case Nil{}:
      "(by norm_num : (0 : ℝ) < (1 : ℝ))"
    case Con{v, Nil{}}:
      Lean.var_pos(env, v)
    case Con{v, Con{v2, rest}}:
      "(mul_pos " ++ Lean.var_pos(env, v) ++ " " ++ Lean.vars_pos(env, Con{v2, rest}) ++ ")"

def Lean.mono_real(+env: List<&2, Nat>, m: ftn.Mono) -> String:
  match m:
    case ftn.M{c, Nil{}}:
      Lean.sint_real(c)
    case ftn.M{c, Con{v, rest}}:
      "(" ++ Lean.sint_real(c) ++ " * " ++ Lean.vars_real(env, Con{v, rest}) ++ ")"

def Lean.mono_pos(+env: List<&2, Nat>, m: ftn.Mono) -> String:
  match m:
    case ftn.M{ftn.Pos{k}, Nil{}}:
      "(by norm_num : (0 : ℝ) < (" ++ Nat.show(k) ++ " : ℝ))"
    case ftn.M{ftn.Pos{k}, Con{v, rest}}:
      "(mul_pos (by norm_num : (0 : ℝ) < (" ++ Nat.show(k) ++ " : ℝ)) " ++ Lean.vars_pos(env, Con{v, rest}) ++ ")"
    case ftn.M{ftn.NegS{_}, _}:
      "(by norm_num : (0 : ℝ) < (1 : ℝ))"

def Lean.poly_real(+env: List<&2, Nat>, p: List<&2, ftn.Mono>) -> String:
  match p:
    case Nil{}:
      "(0 : ℝ)"
    case Con{m, Nil{}}:
      Lean.mono_real(env, m)
    case Con{m, Con{m2, rest}}:
      "(" ++ Lean.mono_real(env, m) ++ " + " ++ Lean.poly_real(env, Con{m2, rest}) ++ ")"

def Lean.poly_pos(+env: List<&2, Nat>, p: List<&2, ftn.Mono>) -> String:
  match p:
    case Nil{}:
      "(by norm_num : (0 : ℝ) < (1 : ℝ))"
    case Con{m, Nil{}}:
      Lean.mono_pos(env, m)
    case Con{m, Con{m2, rest}}:
      "(add_pos " ++ Lean.mono_pos(env, m) ++ " " ++ Lean.poly_pos(env, Con{m2, rest}) ++ ")"

def Lean.show_seg(+env: List<&2, Nat>, seg: ftn.Seg3D) -> String:
  match seg:
    case ftn.Seg3D{ax, poly}:
      "(" ++ Lean.show_axis(ax) ++ ", " ++ Lean.poly_real(env, poly) ++ ")"

def Lean.show_segs_go(+env: List<&2, Nat>, segs: List<&2, ftn.Seg3D>) -> List<&2, String>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{seg, rest}:
      Lean.show_seg(env, seg) <> Lean.show_segs_go(env, rest)

def Lean.show_segs_list(+env: List<&2, Nat>, segs: List<&2, ftn.Seg3D>) -> String:
  match segs:
    case Nil{}:
      "([] : List (Axis3D × ℝ))"
    case Con{seg, rest}:
      "[" ++ String.join(Lean.show_segs_go(env, Con{seg, rest}), ", ") ++ "]"

def Lean.implication_type(premises: List<&2, ftn.TickIso>, concl: ftn.TickIso) -> String:
  match premises:
    case Nil{}:
      Lean.show_tick_eq(concl)
    case Con{p, rest}:
      "(" ++ Lean.show_tick_eq(p) ++ ") →\n    " ++ Lean.implication_type(rest, concl)

def Lean.intro_names(m: Nat, +idx: Nat) -> String:
  match m:
    case 0n:
      ""
    case 1n+mp:
      " h_" ++ Nat.show(idx) ++ Lean.intro_names(mp, 1n+idx)

def Lean.comb_expr_go(ns: List<&2, List<&2, ftn.Mono>>, ps: List<&2, List<&2, ftn.Mono>>, +env: List<&2, Nat>, acc: String) -> String:
  match ns ps:
    case Con{n, nt} Con{p, pt}:
      Lean.comb_expr_go(nt, pt, env, "(" ++ acc ++ " + " ++ Lean.poly_real(env, n) ++ " * " ++ Lean.poly_real(env, p) ++ ")")
    case _ _:
      acc

def Lean.comb_zero_go(ns: List<&2, List<&2, ftn.Mono>>, +env: List<&2, Nat>, +idx: Nat, acc: String) -> String:
  match ns:
    case Nil{}:
      acc
    case Con{n, nt}:
      Lean.comb_zero_go(nt, env, 1n+idx, "(comb_zero_step " ++ acc ++ " " ++ Lean.poly_real(env, n) ++ " hp_" ++ Nat.show(idx) ++ ")")

def Lean.cert_zero_if(is_z: Bool, +env: List<&2, Nat>, +ps_polys: List<&2, List<&2, ftn.Mono>>, +q_poly: List<&2, ftn.Mono>, cert: ftn.Cert) -> String:
  match is_z cert:
    case True{} _:
      "(rfl : (0 : ℝ) = (0 : ℝ))"
    case False{} ftn.Cert{+w, +ns}:
      +w_str = {Lean.poly_real(env, w) : String}
      +q_str = {Lean.poly_real(env, q_poly) : String}
      +comb_rhs = {Lean.comb_expr_go(ns, ps_polys, env, "(0 : ℝ)") : String}
      +comb_z = {Lean.comb_zero_go(ns, env, 1n, "(rfl : (0 : ℝ) = 0)") : String}
      "(zero_of_pos_mul_eq_zero " ++ Lean.poly_pos(env, w) ++ " ((by ring : " ++ w_str ++ " * " ++ q_str ++ " = " ++ comb_rhs ++ ").trans " ++ comb_z ++ "))"

def Lean.cert_zero_proof(+env: List<&2, Nat>, +ps_polys: List<&2, List<&2, ftn.Mono>>, +q_poly: List<&2, ftn.Mono>, cert: ftn.Cert) -> String:
  Lean.cert_zero_if(ftn.Poly.is_zero(q_poly), env, ps_polys, q_poly, cert)

def Lean.trace_proof(trace: List<&2, ftn.SegTraceStep>, +env: List<&2, Nat>, +ps_polys: List<&2, List<&2, ftn.Mono>>) -> String:
  match trace:
    case Nil{}:
      "evalChain3D_nil"
    case Con{ftn.STStill{s}, rest}:
      +s_str = {"(" ++ Lean.show_step(s) ++ ")" : String}
      "(evalChain3D_cons_still " ++ s_str ++ " rfl " ++ Lean.trace_proof(rest, env, ps_polys) ++ ")"
    case Con{ftn.STPush{s, ax, w_poly}, rest}:
      +s_str = {"(" ++ Lean.show_step(s) ++ ")" : String}
      +ax_str = {Lean.show_axis(ax) : String}
      +w_str = {Lean.poly_real(env, w_poly) : String}
      "(evalChain3D_cons_push " ++ s_str ++ " " ++ ax_str ++ " rfl (by ftn_step_ring : " ++ s_str ++ ".weight = " ++ w_str ++ ") " ++ Lean.trace_proof(rest, env, ps_polys) ++ ")"
    case Con{ftn.STMerge{s, ax, u_poly, sum_poly}, rest}:
      +s_str = {"(" ++ Lean.show_step(s) ++ ")" : String}
      +ax_str = {Lean.show_axis(ax) : String}
      +u_str = {Lean.poly_real(env, u_poly) : String}
      +sum_str = {Lean.poly_real(env, sum_poly) : String}
      "(evalChain3D_cons_merge_eq " ++ s_str ++ " " ++ ax_str ++ " rfl (by ftn_step_ring : " ++ s_str ++ ".weight + " ++ u_str ++ " = " ++ sum_str ++ ") " ++ Lean.trace_proof(rest, env, ps_polys) ++ ")"
    case Con{ftn.STCancelRing{s, ax, u_poly}, rest}:
      +s_str = {"(" ++ Lean.show_step(s) ++ ")" : String}
      +ax_str = {Lean.show_axis(ax) : String}
      +u_str = {Lean.poly_real(env, u_poly) : String}
      "(evalChain3D_cons_merge_zero " ++ s_str ++ " " ++ ax_str ++ " rfl (by ftn_step_ring : " ++ s_str ++ ".weight + " ++ u_str ++ " = (0 : ℝ)) " ++ Lean.trace_proof(rest, env, ps_polys) ++ ")"
    case Con{ftn.STCancelCert{s, ax, u_poly, +sum_poly, cert}, rest}:
      +s_str = {"(" ++ Lean.show_step(s) ++ ")" : String}
      +ax_str = {Lean.show_axis(ax) : String}
      +u_str = {Lean.poly_real(env, u_poly) : String}
      +sum_str = {Lean.poly_real(env, sum_poly) : String}
      "(evalChain3D_cons_merge_zero_cert " ++ s_str ++ " " ++ ax_str ++ " rfl (by ftn_step_ring : " ++ s_str ++ ".weight + " ++ u_str ++ " = " ++ sum_str ++ ") " ++
      Lean.cert_zero_proof(env, ps_polys, sum_poly, cert) ++ " " ++ Lean.trace_proof(rest, env, ps_polys) ++ ")"

def Lean.pt4_str(pt_id: Nat) -> String:
  match pt_id:
    case 0n:
      "((0 : ℝ), (0 : ℝ), (0 : ℝ))"
    case 1n:
      "((1 : ℝ), (0 : ℝ), (0 : ℝ))"
    case 2n:
      "((0 : ℝ), (1 : ℝ), (0 : ℝ))"
    case _:
      "((0 : ℝ), (0 : ℝ), (1 : ℝ))"

def Lean.prem_reds_clears(prems: List<&2, ftn.TickIso>, preds: List<&2, ftn.PremRed>, +env: List<&2, Nat>, +idx: Nat) -> String:
  match prems preds:
    case Con{ftn.TickIso{lhs, rhs}, prest} Con{ftn.PremRed{ftn.ChainRed{+lsegs, ltrace}, ftn.ChainRed{+rsegs, rtrace}}, rest}:
      +lsegs_str = {Lean.show_segs_list(env, lsegs) : String}
      +rsegs_str = {Lean.show_segs_list(env, rsegs) : String}
      "  have hl_" ++ Nat.show(idx) ++ " : evalChain3D " ++ Lean.show_chain_list(lhs) ++ " = evalSegs3D " ++ lsegs_str ++ " :=\n" ++
      "    " ++ Lean.trace_proof(ltrace, env, Nil{}) ++ "\n" ++
      "  have hr_" ++ Nat.show(idx) ++ " : evalChain3D " ++ Lean.show_chain_list(rhs) ++ " = evalSegs3D " ++ rsegs_str ++ " :=\n" ++
      "    " ++ Lean.trace_proof(rtrace, env, Nil{}) ++ "\n" ++
      "  have hseg_" ++ Nat.show(idx) ++ " : evalSegs3D " ++ lsegs_str ++ " = evalSegs3D " ++ rsegs_str ++ " :=\n" ++
      "    hl_" ++ Nat.show(idx) ++ ".symm.trans (h_" ++ Nat.show(idx) ++ ".trans hr_" ++ Nat.show(idx) ++ ")\n" ++
      Lean.prem_reds_clears(prest, rest, env, 1n+idx)
    case _ _:
      ""

def Lean.prem_eq_one(pe: ftn.PremEq, +env: List<&2, Nat>, +k: Nat) -> String:
  match pe:
    case ftn.PEqSingleSame{pidx, ax, lp, rp, p}:
      +p_str = {Lean.poly_real(env, p) : String}
      "  have hp_" ++ Nat.show(k) ++ " : " ++ p_str ++ " = 0 :=\n" ++
      "    evalSegs3D_single_sub_zero " ++ Lean.show_axis(ax) ++ " " ++ Lean.poly_real(env, lp) ++ " " ++ Lean.poly_real(env, rp) ++ " " ++ p_str ++ " (by ring) hseg_" ++ Nat.show(pidx) ++ "\n"
    case ftn.PEqSingleLeft{pidx, ax, lp, p}:
      +p_str = {Lean.poly_real(env, p) : String}
      "  have hp_" ++ Nat.show(k) ++ " : " ++ p_str ++ " = 0 :=\n" ++
      "    evalSegs3D_single_left_zero " ++ Lean.show_axis(ax) ++ " " ++ Lean.poly_real(env, lp) ++ " " ++ p_str ++ " (by ring) hseg_" ++ Nat.show(pidx) ++ "\n"
    case ftn.PEqSingleRight{pidx, ax, rp, p}:
      +p_str = {Lean.poly_real(env, p) : String}
      "  have hp_" ++ Nat.show(k) ++ " : " ++ p_str ++ " = 0 :=\n" ++
      "    evalSegs3D_single_right_zero " ++ Lean.show_axis(ax) ++ " " ++ Lean.poly_real(env, rp) ++ " " ++ p_str ++ " (by ring) hseg_" ++ Nat.show(pidx) ++ "\n"
    case ftn.PEqPoint{pidx, pt_id, ax, lsegs, rsegs, p}:
      +p_str = {Lean.poly_real(env, p) : String}
      "  have hp_" ++ Nat.show(k) ++ " : " ++ p_str ++ " = 0 :=\n" ++
      "    evalSegs3D_point_sub_zero " ++ Lean.show_segs_list(env, lsegs) ++ " " ++ Lean.show_segs_list(env, rsegs) ++ " " ++
      Lean.show_axis(ax) ++ " " ++ Lean.pt4_str(pt_id) ++ " " ++ p_str ++ "\n" ++
      "      (by ftn_step_ring) hseg_" ++ Nat.show(pidx) ++ "\n"

def Lean.prem_eqs_clears(pes: List<&2, ftn.PremEq>, +env: List<&2, Nat>, +k: Nat) -> String:
  match pes:
    case Nil{}:
      ""
    case Con{pe, rest}:
      Lean.prem_eq_one(pe, env, k) ++ Lean.prem_eqs_clears(rest, env, 1n+k)

def Lean.seg_matches_proof(scs: List<&2, ftn.SegMatchCert>, +env: List<&2, Nat>, +ps_polys: List<&2, List<&2, ftn.Mono>>) -> String:
  match scs:
    case Nil{}:
      "(rfl : evalSegs3D ([] : List (Axis3D × ℝ)) = evalSegs3D ([] : List (Axis3D × ℝ)))"
    case Con{ftn.SegMatchCert{ax, lp, rp, +diff, cert}, rest}:
      "(evalSegs3D_congr_cons " ++ Lean.show_axis(ax) ++ " " ++ Lean.poly_real(env, lp) ++ " " ++ Lean.poly_real(env, rp) ++ " " ++
      Lean.poly_real(env, diff) ++ " (by ring) " ++ Lean.cert_zero_proof(env, ps_polys, diff, cert) ++ " " ++
      Lean.seg_matches_proof(rest, env, ps_polys) ++ ")"

def Lean.single_run_proof(+env: List<&2, Nat>, tick: ftn.TickIso, lred: ftn.ChainRed, rred: ftn.ChainRed) -> String:
  match tick lred rred:
    case ftn.TickIso{lhs, rhs} ftn.ChainRed{lsegs, ltrace} ftn.ChainRed{rsegs, rtrace}:
      "by\n" ++
      "  have hcl : evalChain3D " ++ Lean.show_chain_list(lhs) ++ " = evalSegs3D " ++ Lean.show_segs_list(env, lsegs) ++ " :=\n" ++
      "    " ++ Lean.trace_proof(ltrace, env, Nil{}) ++ "\n" ++
      "  have hcr : evalChain3D " ++ Lean.show_chain_list(rhs) ++ " = evalSegs3D " ++ Lean.show_segs_list(env, rsegs) ++ " :=\n" ++
      "    " ++ Lean.trace_proof(rtrace, env, Nil{}) ++ "\n" ++
      "  exact hcl.trans hcr.symm"

def Lean.multi_run_proof(+env: List<&2, Nat>, +m: Nat, premises: List<&2, ftn.TickIso>, prem_reds: List<&2, ftn.PremRed>, +prem_eqs: List<&2, ftn.PremEq>, concl: ftn.TickIso, clhs_red: ftn.ChainRed, crhs_red: ftn.ChainRed, seg_certs: List<&2, ftn.SegMatchCert>) -> String:
  match concl clhs_red crhs_red:
    case ftn.TickIso{clhs, crhs} ftn.ChainRed{+clsegs, cltrace} ftn.ChainRed{+crsegs, crtrace}:
      +ps_polys = {ftn.PremEqs.polys(prem_eqs) : List<&2, List<&2, ftn.Mono>>}
      "by\n" ++
      "  intro" ++ Lean.intro_names(m, 1n) ++ "\n" ++
      Lean.prem_reds_clears(premises, prem_reds, env, 1n) ++
      Lean.prem_eqs_clears(prem_eqs, env, 1n) ++
      "  have hcl : evalChain3D " ++ Lean.show_chain_list(clhs) ++ " = evalSegs3D " ++ Lean.show_segs_list(env, clsegs) ++ " :=\n" ++
      "    " ++ Lean.trace_proof(cltrace, env, ps_polys) ++ "\n" ++
      "  have hcr : evalChain3D " ++ Lean.show_chain_list(crhs) ++ " = evalSegs3D " ++ Lean.show_segs_list(env, crsegs) ++ " :=\n" ++
      "    " ++ Lean.trace_proof(crtrace, env, ps_polys) ++ "\n" ++
      "  have hcm : evalSegs3D " ++ Lean.show_segs_list(env, clsegs) ++ " = evalSegs3D " ++ Lean.show_segs_list(env, crsegs) ++ " :=\n" ++
      "    " ++ Lean.seg_matches_proof(seg_certs, env, ps_polys) ++ "\n" ++
      "  exact hcl.trans (hcm.trans hcr.symm)"

def Emit.one_run(cr: ftn.CheckedRun) -> String:
  match cr:
    case ftn.SingleRunOK{+rno, +env, +tick, lred, rred}:
      +tname = {"ftn_run_" ++ Nat.show(rno) : String}
      "/-- Transpiled 3D + Time run " ++ Nat.show(rno) ++ " from binary `FTN.n`: `" ++ read.Show.tick(tick) ++ "` -/\n" ++
      "theorem " ++ tname ++ Emit.binders_env(env) ++ " :\n    " ++ Lean.show_tick_eq(tick) ++ " :=\n  " ++
      Lean.single_run_proof(env, tick, lred, rred) ++ "\n" ++
      "#print axioms " ++ tname ++ "\n"
    case ftn.MultiRunOK{+rno, +env, +premises, prem_reds, prem_eqs, +concl, clhs_red, crhs_red, seg_certs}:
      +tname = {"ftn_run_" ++ Nat.show(rno) : String}
      +m = {List.length(&2, ftn.TickIso, premises) : Nat}
      "/-- Transpiled 3D + Time causal run " ++ Nat.show(rno) ++ " from binary `FTN.n`: `" ++
      read.Show.ticks(premises) ++ " ⊢ " ++ read.Show.tick(concl) ++ "` -/\n" ++
      "theorem " ++ tname ++ Emit.binders_env(env) ++ " :\n    " ++
      Lean.implication_type(premises, concl) ++ " :=\n  " ++
      Lean.multi_run_proof(env, m, premises, prem_reds, prem_eqs, concl, clhs_red, crhs_red, seg_certs) ++ "\n" ++
      "#print axioms " ++ tname ++ "\n"

# Native Bend 2 parallel fork-join emitter over checked 3D runs
type EmitTree is Data:
  ETLeaf{val: ftn.CheckedRun}
  ETNode{lo: EmitTree, hi: EmitTree}

def EmitTree.from_runs(rs: List<&2, ftn.CheckedRun>) -> List<&2, EmitTree>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{r, rest}:
      ETLeaf{r} <> EmitTree.from_runs(rest)

def EmitTree.pair_pass(ts: List<&2, EmitTree>) -> List<&2, EmitTree>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t1, Nil{}}:
      [t1]
    case Con{t1, Con{t2, rest}}:
      ETNode{t1, t2} <> EmitTree.pair_pass(rest)

def EmitTree.merge_all(fuel: Nat, ts: List<&2, EmitTree>) -> List<&2, EmitTree>:
  match fuel:
    case 0n:
      ts
    case 1n+f:
      EmitTree.merge_all(f, EmitTree.pair_pass(ts))

def Emit.tree_par(t: EmitTree) -> String:
  match t:
    case ETLeaf{r}:
      Emit.one_run(r) ++ "\n"
    case ETNode{lo, hi}:
      s1 s2 = Emit.tree_par(lo) Emit.tree_par(hi)
      s1 ++ s2

def Emit.trees_par(ts: List<&2, EmitTree>) -> String:
  match ts:
    case Nil{}:
      ""
    case Con{t, rest}:
      s1 s2 = Emit.tree_par(t) Emit.trees_par(rest)
      s1 ++ s2

def Emit.runs_par(+rs: List<&2, ftn.CheckedRun>) -> String:
  +n = {List.length(&2, ftn.CheckedRun, rs) : Nat}
  Emit.trees_par(EmitTree.merge_all(n, EmitTree.from_runs(rs)))

# ==============================================================================
# 3. Deterministic Foundation Prelude (`namespace N` + Pure `namespace FTN`)
# ==============================================================================

def Prelude.header() -> List<&2, String>:
  [
    "-- AUTO-GENERATED BY BEND 2 FROM FTN.n — DO NOT EDIT MANUALLY.",
    "-- Regenerate via: ~/.bend/bin/bend inventions/n/bend/main.bend transpile FTN.n FTN.lean",
    "import Mathlib",
    "",
    "/-!",
    "# FTN: the shared definition of N and binary `N3D` v1 3D + Time spin syntax",
    "",
    "This file is deterministically generated by the total Bend 2 FTN kernel",
    "(`inventions/n/bend/`) from the binary `N3D` v1 file `FTN.n`. Every causal 3D + Time run",
    "in `FTN.n` encodes only the 3 unsigned spatial axes `{0, 1, 2}` interacting in",
    "pairs `(ax1, ax2)` with `ε` (`0`) and minted symbols (`>= 1`) — sense (`+1`,",
    "`-1`, and `0` stillness) emerges purely from cyclic cross-interaction with zero",
    "direction arrow bit, zero stored coordinates, zero `τ`, and zero numerals —",
    "verified mechanically in Bend 2 and proved unconditionally in Lean below.",
    "",
    "Smooth 1D exponential growth is native to FTN spin powers via `Expression.grown`",
    "(`ε↑t` and `ε↑ε` evaluate to `e^t` and `e^1`, directly solving `y' = y`);",
    "no classical multivariable partial differential equations, order inequalities",
    "on spin expressions, or improper scale integrals exist in `FTN.n` or here.",
    "-/",
    ""
  ]

def Prelude.ns_N_1() -> List<&2, String>:
  [
    "namespace N",
    "",
    "open Finset ArithmeticFunction Real",
    "",
    "/-- The local arrow of center `p` at tick `n`. -/",
    "def localArrow (p n : ℕ) : ℤ :=",
    "  if p ^ 2 ∣ n then 0 else if p ∣ n then -1 else 1",
    "",
    "/-- The class arrow of a tick, over the centers born so far. -/",
    "def classArrow (S : Finset ℕ) (n : ℕ) : ℤ := ∏ p ∈ S, localArrow p n",
    "",
    "/-- The tally (the walk) of class arrows up to reach `N`. -/",
    "def tally (S : Finset ℕ) (N : ℕ) : ℤ := ∑ n ∈ Icc 1 N, classArrow S n",
    "",
    "theorem localArrow_eq (p n : ℕ) :",
    "    localArrow p n = 1 - 2 * (if p ∣ n then 1 else 0) + (if p ^ 2 ∣ n then 1 else 0) := by",
    "  unfold localArrow",
    "  by_cases h2 : p ^ 2 ∣ n",
    "  · have h1 : p ∣ n := (dvd_pow_self p two_ne_zero).trans h2",
    "    simp [h2, h1]",
    "  · by_cases h1 : p ∣ n <;> simp [h2, h1]",
    "",
    "theorem classArrow_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) (n : ℕ) :",
    "    classArrow (insert p S) n = localArrow p n * classArrow S n := by",
    "  unfold classArrow",
    "  rw [Finset.prod_insert hp]",
    "",
    "theorem sum_multiples (f : ℕ → ℤ) {p : ℕ} (hp : 0 < p) (N : ℕ) :",
    "    ∑ n ∈ Icc 1 N, (if p ∣ n then f n else 0) = ∑ m ∈ Icc 1 (N / p), f (p * m) := by",
    "  rw [← Finset.sum_filter]",
    "  apply Finset.sum_nbij' (fun n => n / p) (fun m => p * m)",
    "  · intro n hn",
    "    simp only [mem_filter, mem_Icc] at hn ⊢",
    "    obtain ⟨⟨h1, h2⟩, hd⟩ := hn",
    "    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp, Nat.div_le_div_right h2⟩",
    "  · intro m hm",
    "    simp only [mem_filter, mem_Icc] at hm ⊢",
    "    obtain ⟨h1, h2⟩ := hm",
    "    refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right p m⟩",
    "    calc p * m ≤ p * (N / p) := Nat.mul_le_mul_left p h2",
    "      _ ≤ N := Nat.mul_div_le N p",
    "  · intro n hn",
    "    simp only [mem_filter, mem_Icc] at hn",
    "    exact Nat.mul_div_cancel' hn.2",
    "  · intro m _",
    "    exact Nat.mul_div_cancel_left m hp",
    "  · intro n hn",
    "    simp only [mem_filter, mem_Icc] at hn",
    "    rw [Nat.mul_div_cancel' hn.2]",
    "",
    "theorem classArrow_mul_new {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime)",
    "    (hpS : p ∉ S) (m : ℕ) : classArrow S (p * m) = classArrow S m := by",
    "  unfold classArrow",
    "  refine Finset.prod_congr rfl fun q hq => ?_",
    "  have hqp : q.Prime := hS q hq",
    "  have hne : q ≠ p := fun h => hpS (h ▸ hq)",
    "  have hcop : Nat.Coprime q p := (Nat.coprime_primes hqp hp).mpr hne",
    "  unfold localArrow",
    "  have h1 : q ∣ p * m ↔ q ∣ m := ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => h.mul_left p⟩",
    "  have h2 : q ^ 2 ∣ p * m ↔ q ^ 2 ∣ m :=",
    "    ⟨fun h => (Nat.Coprime.pow_left 2 hcop).dvd_of_dvd_mul_left h, fun h => h.mul_left p⟩",
    "  simp only [h1, h2]",
    "",
    "theorem birth_update {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S)",
    "    (N : ℕ) :",
    "    tally (insert p S) N = tally S N - 2 * tally S (N / p) + tally S (N / p ^ 2) := by",
    "  unfold tally",
    "  have hp0 : 0 < p := hp.pos",
    "  have hp20 : 0 < p ^ 2 := by positivity",
    "  simp_rw [classArrow_insert hpS, localArrow_eq]",
    "  have expand : ∀ n, (1 - 2 * (if p ∣ n then (1:ℤ) else 0) + (if p ^ 2 ∣ n then 1 else 0)) * classArrow S n",
    "      = classArrow S n - 2 * (if p ∣ n then classArrow S n else 0) + (if p ^ 2 ∣ n then classArrow S n else 0) := by",
    "    intro n",
    "    by_cases h1 : p ∣ n <;> by_cases h2 : p ^ 2 ∣ n <;> simp [h1, h2] <;> ring",
    "  simp_rw [expand]",
    "  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]",
    "  rw [sum_multiples (classArrow S) hp0, sum_multiples (classArrow S) hp20]",
    "  have e1 : ∑ m ∈ Icc 1 (N / p), classArrow S (p * m) = ∑ m ∈ Icc 1 (N / p), classArrow S m :=",
    "    Finset.sum_congr rfl fun m _ => classArrow_mul_new hS hp hpS m",
    "  have e2 : ∑ m ∈ Icc 1 (N / p ^ 2), classArrow S (p ^ 2 * m)",
    "      = ∑ m ∈ Icc 1 (N / p ^ 2), classArrow S m := by",
    "    refine Finset.sum_congr rfl fun m _ => ?_",
    "    rw [pow_two, mul_assoc, classArrow_mul_new hS hp hpS, classArrow_mul_new hS hp hpS]",
    "  rw [e1, e2]",
    ""
  ]

def Prelude.ns_N_2() -> List<&2, String>:
  [
    "def bornBy (t : ℕ) : Finset ℕ := (Finset.range (t + 1)).filter Nat.Prime",
    "",
    "theorem mem_bornBy {t p : ℕ} : p ∈ bornBy t ↔ p ≤ t ∧ p.Prime := by",
    "  simp [bornBy]",
    "",
    "theorem classArrow_eq_prod_primeFactors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : n ≠ 0)",
    "    (hsub : n.primeFactors ⊆ S) :",
    "    classArrow S n = ∏ p ∈ n.primeFactors, localArrow p n := by",
    "  unfold classArrow",
    "  rw [← Finset.prod_subset hsub]",
    "  intro p hpS hpn",
    "  have hp := hS p hpS",
    "  have hnd : ¬ p ∣ n := fun h => hpn (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)",
    "  have hnd2 : ¬ p ^ 2 ∣ n := fun h => hnd ((dvd_pow_self p two_ne_zero).trans h)",
    "  simp [localArrow, hnd, hnd2]",
    "",
    "theorem localArrow_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :",
    "    localArrow p n = if p ^ 2 ∣ n then 0 else -1 := by",
    "  have hd := (Nat.mem_primeFactors.mp hp).2.1",
    "  unfold localArrow",
    "  split_ifs <;> simp_all",
    "",
    "theorem classArrow_bornBy (t : ℕ) (ht : 1 ≤ t) : classArrow (bornBy t) t = moebius t := by",
    "  have hS : ∀ p ∈ bornBy t, p.Prime := fun p hp => (mem_bornBy.mp hp).2",
    "  have hsub : t.primeFactors ⊆ bornBy t := by",
    "    intro p hp",
    "    obtain ⟨hpp, hdvd, -⟩ := Nat.mem_primeFactors.mp hp",
    "    exact mem_bornBy.mpr ⟨Nat.le_of_dvd (by omega) hdvd, hpp⟩",
    "  rw [classArrow_eq_prod_primeFactors hS (by omega) hsub]",
    "  by_cases hsq : Squarefree t",
    "  · rw [moebius_apply_of_squarefree hsq]",
    "    have hall : ∀ p ∈ t.primeFactors, localArrow p t = -1 := by",
    "      intro p hp",
    "      rw [localArrow_of_mem_primeFactors hp]",
    "      have hpp := (Nat.mem_primeFactors.mp hp).1",
    "      have : ¬ p ^ 2 ∣ t := fun h => by",
    "        have hu := hsq p (by rw [pow_two] at h; exact h)",
    "        exact hpp.ne_one (Nat.isUnit_iff.mp hu)",
    "      simp [this]",
    "    rw [Finset.prod_congr rfl hall, Finset.prod_const]",
    "    congr 1",
    "    have h0 : t ≠ 0 := by omega",
    "    have hω : ArithmeticFunction.cardDistinctFactors t = t.primeFactors.card := by",
    "      rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]",
    "    rw [← hω]",
    "    exact (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree h0).mpr hsq",
    "  · rw [moebius_eq_zero_of_not_squarefree hsq]",
    "    obtain ⟨p, hpp, hp2⟩ : ∃ p, p.Prime ∧ p ^ 2 ∣ t := by",
    "      rw [Nat.squarefree_iff_prime_squarefree] at hsq",
    "      push_neg at hsq",
    "      obtain ⟨p, hpp, hp2⟩ := hsq",
    "      exact ⟨p, hpp, by rw [pow_two]; exact hp2⟩",
    "    have hmem : p ∈ t.primeFactors :=",
    "      Nat.mem_primeFactors.mpr ⟨hpp, (dvd_pow_self p two_ne_zero).trans hp2, by omega⟩",
    "    apply Finset.prod_eq_zero hmem",
    "    rw [localArrow_of_mem_primeFactors hmem]",
    "    simp [hp2]",
    "",
    "theorem classArrow_at_birth {p : ℕ} (hp : p.Prime) : classArrow (bornBy p) p = -1 := by",
    "  have hS : ∀ q ∈ bornBy p, q.Prime := fun q hq => (mem_bornBy.mp hq).2",
    "  have hsub : p.primeFactors ⊆ bornBy p := by",
    "    intro q hq",
    "    obtain ⟨hqp, hdvd, -⟩ := Nat.mem_primeFactors.mp hq",
    "    exact mem_bornBy.mpr ⟨Nat.le_of_dvd hp.pos hdvd, hqp⟩",
    "  rw [classArrow_eq_prod_primeFactors hS hp.ne_zero hsub, Nat.Prime.primeFactors hp,",
    "    Finset.prod_singleton]",
    "  have h2 : ¬ p ^ 2 ∣ p := by",
    "    intro h",
    "    have := Nat.le_of_dvd hp.pos h",
    "    nlinarith [hp.two_le]",
    "  simp [localArrow, h2]",
    "",
    "theorem walk_split (N : ℕ) :",
    "    ∑ n ∈ Icc 1 N, classArrow (bornBy n) n",
    "      = ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), classArrow (bornBy n) n",
    "        - ((Icc 1 N).filter Nat.Prime).card := by",
    "  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime]",
    "  have hb : ∑ n ∈ (Icc 1 N).filter Nat.Prime, classArrow (bornBy n) n",
    "      = -(((Icc 1 N).filter Nat.Prime).card : ℤ) := by",
    "    rw [Finset.sum_congr rfl (fun n hn => classArrow_at_birth (Finset.mem_filter.mp hn).2)]",
    "    simp",
    "  rw [hb]; ring",
    ""
  ]

def Prelude.ns_N_3() -> List<&2, String>:
  [
    "noncomputable def τ : ℝ := 2 * π",
    "",
    "noncomputable def ball (p : ℕ) (t : ℝ) : ℂ := Complex.exp (Complex.I * τ * t / p)",
    "",
    "theorem norm_ball (p : ℕ) (t : ℝ) : ‖ball p t‖ = 1 := by",
    "  unfold ball",
    "  have h : Complex.I * τ * t / p = ((τ * t / p : ℝ) : ℂ) * Complex.I := by push_cast; ring",
    "  rw [h, Complex.norm_exp_ofReal_mul_I]",
    "",
    "theorem ball_add (p : ℕ) (s t : ℝ) : ball p (s + t) = ball p s * ball p t := by",
    "  unfold ball",
    "  rw [← Complex.exp_add]",
    "  congr 1; push_cast; ring",
    "",
    "theorem half_turn : ball 1 (1 / 2) = -1 := by",
    "  unfold ball τ",
    "  rw [← Complex.exp_pi_mul_I]",
    "  congr 1; push_cast; ring",
    "",
    "theorem ball_eq_one_iff {p : ℕ} (hp : 0 < p) (t : ℝ) : ball p t = 1 ↔ ∃ k : ℤ, t = p * k := by",
    "  unfold ball τ",
    "  rw [Complex.exp_eq_one_iff]",
    "  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'",
    "  have hc : Complex.I * ((2 * π : ℝ) : ℂ) ≠ 0 :=",
    "    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne')",
    "  constructor",
    "  · rintro ⟨k, hk⟩",
    "    refine ⟨k, ?_⟩",
    "    rw [div_eq_iff hp'] at hk",
    "    have h : (t : ℂ) = p * k := by",
    "      apply mul_left_cancel₀ hc",
    "      rw [hk]; push_cast; ring",
    "    exact_mod_cast h",
    "  · rintro ⟨k, rfl⟩",
    "    refine ⟨k, ?_⟩",
    "    rw [div_eq_iff hp']; push_cast; ring",
    "",
    "def Home (p : ℕ) (t : ℝ) : Prop := ball p t = 1",
    "",
    "theorem tick_iff (t : ℝ) : Home 1 t ↔ ∃ k : ℤ, t = k := by",
    "  unfold Home",
    "  rw [ball_eq_one_iff one_pos]; simp",
    "",
    "theorem home_iff {p : ℕ} (hp : 0 < p) (t : ℕ) : Home p t ↔ p ∣ t := by",
    "  unfold Home",
    "  rw [ball_eq_one_iff hp]",
    "  constructor",
    "  · rintro ⟨k, hk⟩",
    "    have h : (t : ℤ) = p * k := by exact_mod_cast hk",
    "    exact Int.natCast_dvd_natCast.mp ⟨k, h⟩",
    "  · rintro ⟨m, rfl⟩",
    "    exact ⟨m, by push_cast; ring⟩",
    "",
    "theorem home_lap_iff {p : ℕ} (hp : 0 < p) (t : ℕ) : Home p ((t : ℝ) / p) ↔ p ^ 2 ∣ t := by",
    "  unfold Home",
    "  rw [ball_eq_one_iff hp]",
    "  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'",
    "  constructor",
    "  · rintro ⟨k, hk⟩",
    "    rw [div_eq_iff hp'] at hk",
    "    have h : (t : ℤ) = (p ^ 2 : ℕ) * k := by",
    "      have h' : (t : ℝ) = ((p ^ 2 : ℕ) : ℝ) * k := by rw [hk]; push_cast; ring",
    "      exact_mod_cast h'",
    "    exact Int.natCast_dvd_natCast.mp ⟨k, h⟩",
    "  · rintro ⟨m, rfl⟩",
    "    refine ⟨m, ?_⟩",
    "    rw [div_eq_iff hp']; push_cast; ring",
    "",
    "open Classical in",
    "noncomputable def arrow (p : ℕ) (t : ℝ) : ℤ :=",
    "  if Home p t then (if Home p (t / p) then 0 else -1) else 1",
    "",
    "theorem arrow_eq_localArrow {p : ℕ} (hp : 0 < p) (t : ℕ) : arrow p t = localArrow p t := by",
    "  unfold arrow localArrow",
    "  simp only [home_iff hp, home_lap_iff hp]",
    "  by_cases h2 : p ^ 2 ∣ t",
    "  · have h1 : p ∣ t := (dvd_pow_self p two_ne_zero).trans h2",
    "    simp [h1, h2]",
    "  · by_cases h1 : p ∣ t <;> simp [h1, h2]",
    ""
  ]

def Prelude.ns_N_4() -> List<&2, String>:
  [
    "open Classical in",
    "noncomputable def births : ℕ → Finset ℕ",
    "  | 0 => ∅",
    "  | 1 => ∅",
    "  | (t + 2) =>",
    "    if ∃ b ∈ births (t + 1), Home b ((t + 2 : ℕ) : ℝ) then births (t + 1)",
    "    else insert (t + 2) (births (t + 1))",
    "",
    "theorem births_eq_bornBy : ∀ t : ℕ, births t = bornBy t",
    "  | 0 => by",
    "    ext p",
    "    simp only [births, mem_bornBy, Finset.notMem_empty, false_iff, not_and]",
    "    intro h hp",
    "    exact hp.ne_zero (by omega)",
    "  | 1 => by",
    "    ext p",
    "    simp only [births, mem_bornBy, Finset.notMem_empty, false_iff, not_and]",
    "    intro h hp",
    "    have := hp.two_le; omega",
    "  | (t + 2) => by",
    "    have ih := births_eq_bornBy (t + 1)",
    "    have hstep : bornBy (t + 2)",
    "        = if (t + 2).Prime then insert (t + 2) (bornBy (t + 1)) else bornBy (t + 1) := by",
    "      unfold bornBy",
    "      rw [Finset.range_add_one (n := t + 2), Finset.filter_insert]",
    "    have hhome : (∃ b ∈ births (t + 1), Home b ((t + 2 : ℕ) : ℝ)) ↔ ¬ (t + 2).Prime := by",
    "      rw [ih]",
    "      constructor",
    "      · rintro ⟨b, hb, hh⟩ hprime",
    "        obtain ⟨_, hbp⟩ := mem_bornBy.mp hb",
    "        rcases (Nat.dvd_prime hprime).mp ((home_iff hbp.pos _).mp hh) with h | h",
    "        · exact hbp.ne_one h",
    "        · omega",
    "      · intro hnp",
    "        have hlt := (Nat.not_prime_iff_minFac_lt (show 2 ≤ t + 2 by omega)).mp hnp",
    "        have hmp := Nat.minFac_prime (show t + 2 ≠ 1 by omega)",
    "        exact ⟨(t + 2).minFac, mem_bornBy.mpr ⟨by omega, hmp⟩,",
    "          (home_iff hmp.pos _).mpr (Nat.minFac_dvd _)⟩",
    "    rw [births, hstep]",
    "    by_cases hp : (t + 2).Prime",
    "    · simp only [hhome, hp, not_true_eq_false, ↓reduceIte]; rw [ih]",
    "    · simp only [hhome, hp, not_false_eq_true, ↓reduceIte]; rw [ih]",
    "",
    "theorem mem_births {t p : ℕ} : p ∈ births t ↔ p ≤ t ∧ p.Prime := by",
    "  rw [births_eq_bornBy, mem_bornBy]",
    "",
    "noncomputable def spin (t : ℕ) : ℤ := ∏ b ∈ births t, arrow b t",
    "",
    "theorem spin_eq_classArrow (t : ℕ) : spin t = classArrow (bornBy t) t := by",
    "  unfold spin classArrow",
    "  rw [births_eq_bornBy]",
    "  exact Finset.prod_congr rfl fun b hb => arrow_eq_localArrow (mem_bornBy.mp hb).2.pos t",
    "",
    "theorem spin_eq_moebius (t : ℕ) (ht : 1 ≤ t) : spin t = moebius t := by",
    "  rw [spin_eq_classArrow, classArrow_bornBy t ht]",
    "",
    "open Classical in",
    "noncomputable def homeBalls (t : ℕ) : Finset ℕ := (births t).filter (fun b => Home b (t : ℝ))",
    "",
    "open Classical in",
    "theorem homeBalls_eq (t : ℕ) : homeBalls t = t.primeFactors := by",
    "  ext p",
    "  unfold homeBalls",
    "  rw [Finset.mem_filter, mem_births, Nat.mem_primeFactors]",
    "  constructor",
    "  · rintro ⟨⟨_, hp⟩, hh⟩",
    "    exact ⟨hp, (home_iff hp.pos t).mp hh, by have := hp.two_le; omega⟩",
    "  · rintro ⟨hp, hd, h0⟩",
    "    exact ⟨⟨Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd, hp⟩, (home_iff hp.pos t).mpr hd⟩",
    "",
    "noncomputable def lift (t : ℕ) : ℕ := if (homeBalls t).card = 1 then ∏ b ∈ homeBalls t, b else 1",
    "",
    "theorem lift_pos (t : ℕ) : 0 < lift t := by",
    "  unfold lift",
    "  split_ifs",
    "  · exact Finset.prod_pos fun b hb => by",
    "      rw [homeBalls_eq] at hb; exact (Nat.prime_of_mem_primeFactors hb).pos",
    "  · exact one_pos",
    "",
    "theorem log_lift (t : ℕ) : Real.log (lift t) = Λ t := by",
    "  unfold lift",
    "  rw [homeBalls_eq, vonMangoldt_apply]",
    "  by_cases h : IsPrimePow t",
    "  · have hc := isPrimePow_iff_card_primeFactors_eq_one.mp h",
    "    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc",
    "    have hmem : t.minFac ∈ t.primeFactors :=",
    "      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h.ne_one, Nat.minFac_dvd t, h.ne_zero⟩",
    "    rw [hp, Finset.mem_singleton] at hmem",
    "    rw [if_pos hc, if_pos h, hp, Finset.prod_singleton, hmem]",
    "  · have hc : ¬ t.primeFactors.card = 1 := fun hc => h (isPrimePow_iff_card_primeFactors_eq_one.mpr hc)",
    "    rw [if_neg hc, if_neg h]; simp",
    "",
    "noncomputable def product (t : ℕ) : ℕ := ∏ n ∈ Icc 1 t, lift n",
    "",
    "theorem product_pos (t : ℕ) : 0 < product t := Finset.prod_pos fun n _ => lift_pos n",
    "",
    "theorem log_product (t : ℕ) : Real.log (product t) = Chebyshev.psi t := by",
    "  unfold product Chebyshev.psi",
    "  rw [Nat.floor_natCast, Nat.cast_prod, Real.log_prod (fun n _ => by exact_mod_cast (lift_pos n).ne')]",
    "  exact Finset.sum_congr (by ext n; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega) fun n _ => log_lift n",
    "",
    "noncomputable def walk (t : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 t, spin n",
    "",
    "theorem walk_eq_moebius (t : ℕ) : walk t = ∑ n ∈ Finset.Icc 1 t, ArithmeticFunction.moebius n :=",
    "  Finset.sum_congr rfl fun n hn => spin_eq_moebius n (Finset.mem_Icc.mp hn).1",
    "",
    "inductive Isomorphism {q : ℕ} (χ : DirichletCharacter ℂ q) :",
    "    (isomorphs : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ)) → Prop",
    "  | bigbang : Isomorphism χ []",
    "  | next (before : Isomorphism χ isomorphs) :",
    "      Isomorphism χ (isomorphs ++ [(isomorphs.length + 1,",
    "        ((spin (isomorphs.length + 1) : ℤ) : Quaternion ℝ),",
    "        (isomorphs.getD (isomorphs.length - 1) (0, 0, 0, 0)).2.2.1 +",
    "          ((spin (isomorphs.length + 1) : ℤ) : Quaternion ℝ),",
    "        χ ((isomorphs.length + 1 : ℕ) : ZMod q))])",
    "",
    "theorem NoBankruptcy : ∀ N : ℕ, ∃ time, N < time ∧ 2 ≤ time ∧",
    "    ∀ d < time, 2 ≤ d → ¬ d ∣ time := by",
    "  intro N",
    "  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (N + 1)",
    "  refine ⟨p, by omega, hp.two_le, fun d hlt h2 hd => ?_⟩",
    "  have := (Nat.prime_def_lt.mp hp).2 d hlt hd",
    "  omega",
    "",
    "def tickBirths : ℕ → Finset ℕ",
    "  | 0 => ∅",
    "  | 1 => ∅",
    "  | n + 2 =>",
    "      if ∃ b ∈ tickBirths (n + 1), b ∣ n + 2 then tickBirths (n + 1)",
    "      else insert (n + 2) (tickBirths (n + 1))",
    "",
    "theorem tickBirths_eq_births : ∀ t, tickBirths t = births t",
    "  | 0 => rfl",
    "  | 1 => rfl",
    "  | n + 2 => by",
    "      classical",
    "      rw [tickBirths, births, tickBirths_eq_births (n + 1)]",
    "      have hhome : (∃ b ∈ births (n + 1), b ∣ n + 2) ↔",
    "          (∃ b ∈ births (n + 1), Home b ((n + 2 : ℕ) : ℝ)) := by",
    "        constructor",
    "        · rintro ⟨b, hb, hd⟩",
    "          exact ⟨b, hb, (home_iff (mem_births.mp hb).2.pos _).mpr hd⟩",
    "        · rintro ⟨b, hb, hd⟩",
    "          exact ⟨b, hb, (home_iff (mem_births.mp hb).2.pos _).mp hd⟩",
    "      exact if_congr hhome rfl rfl",
    "",
    "def tickSpin (t : ℕ) : ℤ := classArrow (tickBirths t) t",
    "",
    "theorem tickSpin_eq_spin (t : ℕ) : tickSpin t = spin t := by",
    "  rw [tickSpin, tickBirths_eq_births, births_eq_bornBy, spin_eq_classArrow]",
    "",
    "def tickForce (t : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 t, tickSpin n",
    "",
    "theorem tickForce_eq_walk (t : ℕ) : tickForce t = walk t := by",
    "  simp only [tickForce, tickSpin_eq_spin, walk]",
    "",
    "end N",
    ""
  ]

def Prelude.ns_FTN_1() -> List<&2, String>:
  [
    "namespace FTN",
    "",
    "/-- Quarantined Lean-side prime subtype retained for downstream `N` / `RH.lean` bridges. -/",
    "abbrev PrimeBase := {p : ℕ // p.Prime}",
    "",
    "instance : CoeOut PrimeBase ℝ := ⟨fun p => (p.val : ℝ)⟩",
    "",
    "theorem PrimeBase.cast_pos (p : PrimeBase) : (0 : ℝ) < (p.val : ℝ) := by",
    "  exact_mod_cast p.property.pos",
    "",
    "theorem PrimeBase.cast_ne_zero (p : PrimeBase) : (p.val : ℝ) ≠ 0 :=",
    "  ne_of_gt (PrimeBase.cast_pos p)",
    "",
    "/-- Strictly positive forward quantity (`{t : ℝ // 0 < t}`) representing any `.n` glyph. -/",
    "abbrev ForwardAmount := {t : ℝ // 0 < t}",
    "",
    "instance : CoeOut ForwardAmount ℝ := ⟨Subtype.val⟩",
    "",
    "/-- FTN spin bases: `ε` (unit base `1`), emergent positive base glyphs `.var b`,",
    "and Lean-side `PrimeBase` bridges `.prime p`. -/",
    "inductive Base where",
    "  | epsilon",
    "  | prime (p : PrimeBase)",
    "  | var (b : ForwardAmount)",
    "",
    "noncomputable def Base.period : Base → ℝ",
    "  | .epsilon => 1",
    "  | .prime p => (p.val : ℝ)",
    "  | .var b => b.val",
    "",
    "theorem Base.period_pos (b : Base) : 0 < b.period := by",
    "  cases b with",
    "  | epsilon => exact one_pos",
    "  | prime p => exact PrimeBase.cast_pos p",
    "  | var x => exact x.property",
    "",
    "/-- Spin direction: `↑` (`.up`, forward) and `↓` (`.down`, reverse). -/",
    "inductive Direction where",
    "  | up",
    "  | down",
    "",
    "noncomputable def Direction.sign : Direction → ℝ",
    "  | .up => 1",
    "  | .down => -1",
    "",
    "inductive SpinUnit where",
    "  | spin",
    "",
    "structure SpinAmount where",
    "  turns : ℝ",
    "",
    "/-- A single directed spin power `b↑t` or `b↓t`. -/",
    "structure SpinPower where",
    "  base : Base",
    "  dir : Direction",
    "  turns : ℝ",
    "",
    "noncomputable def SpinPower.epsilonAmount (s : SpinPower) : ℝ :=",
    "  s.base.period * (s.dir.sign * s.turns)",
    "",
    "/-- An FTN expression is a left-to-right sequential chain of directed spin powers. -/",
    "structure Expression where",
    "  steps : List SpinPower",
    "",
    "def Expression.seq (a b : Expression) : Expression :=",
    "  ⟨a.steps ++ b.steps⟩",
    "",
    "instance : CoeFun Expression (fun _ => Expression → Expression) :=",
    "  ⟨Expression.seq⟩",
    "",
    "def ε : Base := .epsilon",
    "def τ : SpinUnit := .spin",
    "",
    "instance : HMul ℝ SpinUnit SpinAmount := ⟨fun t _ => ⟨t⟩⟩",
    "",
    "@[simp] theorem mul_tau_turns (t : ℝ) : (t * τ).turns = t := rfl",
    "",
    "class SpinArrow (α : Type*) (β : Type*) where",
    "  up : α → β → Expression",
    "  down : α → β → Expression",
    "",
    "noncomputable instance : SpinArrow Base Base where",
    "  up a b := ⟨[⟨a, .up, b.period⟩]⟩",
    "  down a b := ⟨[⟨a, .down, b.period⟩]⟩",
    "",
    "instance : SpinArrow Base SpinAmount where",
    "  up b a := ⟨[⟨b, .up, a.turns⟩]⟩",
    "  down b a := ⟨[⟨b, .down, a.turns⟩]⟩",
    "",
    "instance : SpinArrow PrimeBase SpinAmount where",
    "  up p a := ⟨[⟨.prime p, .up, a.turns⟩]⟩",
    "  down p a := ⟨[⟨.prime p, .down, a.turns⟩]⟩",
    "",
    "instance : SpinArrow Base SpinUnit where",
    "  up b _ := ⟨[⟨b, .up, 1⟩]⟩",
    "  down b _ := ⟨[⟨b, .down, 1⟩]⟩",
    "",
    "instance : SpinArrow PrimeBase SpinUnit where",
    "  up p _ := ⟨[⟨.prime p, .up, 1⟩]⟩",
    "  down p _ := ⟨[⟨.prime p, .down, 1⟩]⟩",
    "",
    "instance : SpinArrow Base ForwardAmount where",
    "  up b t := ⟨[⟨b, .up, t.val⟩]⟩",
    "  down b t := ⟨[⟨b, .down, t.val⟩]⟩",
    "",
    "noncomputable instance : SpinArrow ForwardAmount Base where",
    "  up g b := ⟨[⟨.var g, .up, b.period⟩]⟩",
    "  down g b := ⟨[⟨.var g, .down, b.period⟩]⟩",
    "",
    "noncomputable instance : SpinArrow PrimeBase Base where",
    "  up p b := ⟨[⟨.prime p, .up, b.period⟩]⟩",
    "  down p b := ⟨[⟨.prime p, .down, b.period⟩]⟩",
    "",
    "instance : SpinArrow Base PrimeBase where",
    "  up b p := ⟨[⟨b, .up, (p.val : ℝ)⟩]⟩",
    "  down b p := ⟨[⟨b, .down, (p.val : ℝ)⟩]⟩",
    "",
    "instance : SpinArrow ForwardAmount SpinUnit where",
    "  up b _ := ⟨[⟨.var b, .up, 1⟩]⟩",
    "  down b _ := ⟨[⟨.var b, .down, 1⟩]⟩",
    "",
    "instance : SpinArrow ForwardAmount ForwardAmount where",
    "  up b t := ⟨[⟨.var b, .up, t.val⟩]⟩",
    "  down b t := ⟨[⟨.var b, .down, t.val⟩]⟩",
    "",
    "instance : SpinArrow ForwardAmount SpinAmount where",
    "  up b a := ⟨[⟨.var b, .up, a.turns⟩]⟩",
    "  down b a := ⟨[⟨.var b, .down, a.turns⟩]⟩",
    "",
    "instance : SpinArrow PrimeBase ForwardAmount where",
    "  up p t := ⟨[⟨.prime p, .up, t.val⟩]⟩",
    "  down p t := ⟨[⟨.prime p, .down, t.val⟩]⟩",
    "",
    "noncomputable def Expression.epsilonAmount (e : Expression) : ℝ :=",
    "  (e.steps.map SpinPower.epsilonAmount).sum",
    "",
    "noncomputable def Expression.normalize (e : Expression) : Expression :=",
    "  SpinArrow.up ε (e.epsilonAmount * τ)",
    "",
    "def DistanceEq (a b : Expression) : Prop := a.epsilonAmount = b.epsilonAmount",
    "",
    "theorem seq_epsilonAmount (a b : Expression) :",
    "    (a.seq b).epsilonAmount = a.epsilonAmount + b.epsilonAmount := by",
    "  simp [Expression.seq, Expression.epsilonAmount, List.map_append, List.sum_append]",
    "",
    "theorem seq_amount_of {a b : Expression} {x y : ℝ}",
    "    (ha : a.epsilonAmount = x) (hb : b.epsilonAmount = y) :",
    "    (a b).epsilonAmount = x + y := by",
    "  change (a.seq b).epsilonAmount = x + y",
    "  rw [seq_epsilonAmount, ha, hb]",
    "",
    "@[simp] theorem epsilon_amount (t : ℝ) : (SpinArrow.up ε (t * τ)).epsilonAmount = t := by",
    "  simp [SpinArrow.up, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
    "",
    "@[simp] theorem epsilon_down_amount (t : ℝ) : (SpinArrow.down ε (t * τ)).epsilonAmount = -t := by",
    "  simp [SpinArrow.down, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
    "",
    "theorem eps_pow_amount (t : ℝ) : (SpinArrow.up ε (t * τ)).epsilonAmount = t := epsilon_amount t",
    "theorem eps_down_pow_amount (t : ℝ) : (SpinArrow.down ε (t * τ)).epsilonAmount = -t := epsilon_down_amount t",
    "",
    "@[simp] theorem eps_eps_up_amount : (SpinArrow.up ε ε).epsilonAmount = (1 : ℝ) := by",
    "  simp [SpinArrow.up, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
    "",
    "@[simp] theorem eps_eps_down_amount : (SpinArrow.down ε ε).epsilonAmount = -(1 : ℝ) := by",
    "  simp [SpinArrow.down, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
    "",
    "theorem eps_tau_amount : (SpinArrow.up ε τ).epsilonAmount = (1 : ℝ) := by",
    "  simp [SpinArrow.up, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
    "",
    "theorem eps_down_tau_amount : (SpinArrow.down ε τ).epsilonAmount = -(1 : ℝ) := by",
    "  simp [SpinArrow.down, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
    "",
    "@[simp] theorem eps_glyph_up_amount (h : ForwardAmount) :",
    "    (SpinArrow.up ε h).epsilonAmount = h.val := by",
    "  simp [SpinArrow.up, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
    "",
    "@[simp] theorem eps_glyph_down_amount (h : ForwardAmount) :",
    "    (SpinArrow.down ε h).epsilonAmount = -h.val := by",
    "  simp [SpinArrow.down, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
    "",
    "@[simp] theorem var_eps_up_amount (g : ForwardAmount) :",
    "    (SpinArrow.up g ε).epsilonAmount = g.val * (1 : ℝ) := by",
    "  simp [SpinArrow.up, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
    "",
    "@[simp] theorem var_eps_down_amount (g : ForwardAmount) :",
    "    (SpinArrow.down g ε).epsilonAmount = g.val * -(1 : ℝ) := by",
    "  simp [SpinArrow.down, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
    "",
    "@[simp] theorem var_tau_up_amount (g : ForwardAmount) :",
    "    (SpinArrow.up g τ).epsilonAmount = g.val * (1 : ℝ) := by",
    "  simp [SpinArrow.up, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, Base.period]",
    "",
    "@[simp] theorem var_tau_down_amount (g : ForwardAmount) :",
    "    (SpinArrow.down g τ).epsilonAmount = g.val * -(1 : ℝ) := by",
    "  simp [SpinArrow.down, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, Base.period]",
    "",
    "@[simp] theorem var_glyph_up_amount (g h : ForwardAmount) :",
    "    (SpinArrow.up g h).epsilonAmount = g.val * h.val := by",
    "  simp [SpinArrow.up, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, Base.period]",
    "",
    "@[simp] theorem var_glyph_down_amount (g h : ForwardAmount) :",
    "    (SpinArrow.down g h).epsilonAmount = g.val * (-h.val) := by",
    "  simp [SpinArrow.down, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, Base.period]",
    "",
    "@[simp] theorem var_spin_amount (g : ForwardAmount) (t : ℝ) :",
    "    (SpinArrow.up g (t * τ)).epsilonAmount = g.val * t := by",
    "  simp [SpinArrow.up, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, Base.period]",
    "",
    "@[simp] theorem var_down_spin_amount (g : ForwardAmount) (t : ℝ) :",
    "    (SpinArrow.down g (t * τ)).epsilonAmount = g.val * (-t) := by",
    "  simp [SpinArrow.down, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, Base.period]",
    "",
    "theorem eps_zero_amount : (⟨[]⟩ : Expression).epsilonAmount = (0 : ℝ) := rfl",
    "",
    "@[simp] theorem prime_amount (p : PrimeBase) (t : ℝ) :",
    "    (SpinArrow.up p (t * τ)).epsilonAmount = (p.val : ℝ) * t := by",
    "  simp [SpinArrow.up, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, Base.period]",
    "",
    "@[simp] theorem prime_down_amount (p : PrimeBase) (t : ℝ) :",
    "    (SpinArrow.down p (t * τ)).epsilonAmount = (p.val : ℝ) * (-t) := by",
    "  simp [SpinArrow.down, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, Base.period]",
    "",
    "theorem prime_pow_amount (p : PrimeBase) (t : ℝ) :",
    "    (SpinArrow.up p (t * τ)).epsilonAmount = (p.val : ℝ) * t := prime_amount p t",
    "",
    "theorem prime_down_pow_amount (p : PrimeBase) (t : ℝ) :",
    "    (SpinArrow.down p (t * τ)).epsilonAmount = (p.val : ℝ) * (-t) := prime_down_amount p t",
    "",
    "theorem prime_tau_amount (p : PrimeBase) :",
    "    (SpinArrow.up p τ).epsilonAmount = (p.val : ℝ) * (1 : ℝ) := by",
    "  simp [SpinArrow.up, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, Base.period]",
    "",
    "theorem prime_down_tau_amount (p : PrimeBase) :",
    "    (SpinArrow.down p τ).epsilonAmount = (p.val : ℝ) * -(1 : ℝ) := by",
    "  simp [SpinArrow.down, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, Base.period]",
    "",
    "theorem normalization_preserves_amount (e : Expression) :",
    "    DistanceEq e e.normalize :=",
    "  (epsilon_amount e.epsilonAmount).symm",
    "",
    "theorem distanceEq_of_amounts {a b : Expression} {x y : ℝ}",
    "    (ha : a.epsilonAmount = x) (hb : b.epsilonAmount = y) (hxy : x = y) :",
    "    DistanceEq a b :=",
    "  ha.trans (hxy.trans hb.symm)",
    "",
    "theorem poly_eq_zero_of_distanceEq {a b : Expression} {x y p : ℝ}",
    "    (ha : a.epsilonAmount = x) (hb : b.epsilonAmount = y)",
    "    (hid : x - y = p) (h : DistanceEq a b) : p = 0 := by",
    "  rw [← hid]",
    "  exact sub_eq_zero.mpr (ha.symm.trans (h.trans hb))",
    "",
    "theorem distanceEq_of_poly_eq_zero {a b : Expression} {x y q : ℝ}",
    "    (ha : a.epsilonAmount = x) (hb : b.epsilonAmount = y)",
    "    (hid : x - y = q) (hq : q = 0) :",
    "    DistanceEq a b :=",
    "  ha.trans ((sub_eq_zero.mp (hid.trans hq)).trans hb.symm)",
    "",
    "theorem cleared_eq_zero_of_distanceEq {a b : Expression} {x y d p : ℝ}",
    "    (ha : a.epsilonAmount = x) (hb : b.epsilonAmount = y)",
    "    (hid : d * (x - y) = p) (h : DistanceEq a b) : p = 0 := by",
    "  have hxy : x - y = 0 := sub_eq_zero.mpr (ha.symm.trans (h.trans hb))",
    "  rw [← hid, hxy, mul_zero]",
    "",
    "theorem distanceEq_of_cleared {a b : Expression} {x y d q : ℝ}",
    "    (ha : a.epsilonAmount = x) (hb : b.epsilonAmount = y)",
    "    (hd : 0 < d) (hid : d * (x - y) = q) (hq : q = 0) :",
    "    DistanceEq a b := by",
    "  have hmul : d * (x - y) = 0 := hid.trans hq",
    "  have hsub : x - y = 0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hd)",
    "  exact ha.trans ((sub_eq_zero.mp hsub).trans hb.symm)",
    "",
    "theorem zero_of_pos_mul_eq_zero {w q : ℝ} (hw : 0 < w) (hwq : w * q = 0) : q = 0 :=",
    "  (mul_eq_zero.mp hwq).resolve_left (ne_of_gt hw)",
    "",
    "theorem comb_zero_step {s p : ℝ} (hs : s = 0) (n : ℝ) (hp : p = 0) : s + n * p = 0 := by",
    "  rw [hs, hp, mul_zero, add_zero]",
    "",
    "elab \"ftn_rat_eq\" : tactic => do",
    "  try Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [])) catch _ => pure ()",
    "  try Lean.Elab.Tactic.evalTactic (← `(tactic| push_cast)) catch _ => pure ()",
    "  try Lean.Elab.Tactic.evalTactic (← `(tactic| field_simp)) catch _ => pure ()",
    "  unless (← Lean.Elab.Tactic.getGoals).isEmpty do",
    "    Lean.Elab.Tactic.evalTactic (← `(tactic| ring))",
    ""
  ]

def Prelude.ns_FTN_2() -> List<&2, String>:
  [
    "namespace Syntax",
    "",
    "scoped notation \"τ\" => FTN.τ",
    "",
    "syntax (name := coefficientApplication) \"ftnCoefficientApply%\" \"(\" term \")\" \"(\" term \")\" : term",
    "",
    "@[term_elab coefficientApplication]",
    "private def elabCoefficientApplication : Lean.Elab.Term.TermElab := fun stx expectedType => do",
    "  let `(ftnCoefficientApply% ($f) ($x)) := stx | Lean.Elab.throwUnsupportedSyntax",
    "  unless f.raw.isNatLit?.isSome do",
    "    let savedTerm ← Lean.Elab.Term.saveState",
    "    let savedMsgs ← Lean.Core.getMessageLog",
    "    let msgCount := savedMsgs.toList.length",
    "    try",
    "      let e ← Lean.Elab.Term.withoutErrToSorry do",
    "        let app ← Lean.Elab.Term.elabTermAndSynthesize (← `($f $x)) expectedType",
    "        Lean.Elab.Term.synthesizeSyntheticMVarsUsingDefault",
    "        Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing",
    "        return app",
    "      if (← Lean.Core.getMessageLog).toList.length == msgCount then",
    "        return e",
    "      savedTerm.restore",
    "      Lean.Core.setMessageLog savedMsgs",
    "    catch _ =>",
    "      savedTerm.restore",
    "      Lean.Core.setMessageLog savedMsgs",
    "  if f.raw.isNatLit?.isSome && x.raw.isNatLit?.isSome then",
    "    Lean.throwErrorAt stx",
    "      \"Adjacent integer literals are not an FTN coefficient product.\"",
    "  Lean.throwErrorAt stx",
    "    \"Juxtaposing coefficients is banned in FTN; only x·τ or x/d·τ is allowed.\"",
    "",
    "private partial def coefficientSyntax (stx : Lean.Syntax) : Lean.MacroM Lean.Syntax := do",
    "  if stx.isOfKind ``Lean.Parser.Term.app then",
    "    let mut head : Lean.TSyntax `term := ⟨← coefficientSyntax stx[0]⟩",
    "    for arg in stx[1].getArgs do",
    "      let arg : Lean.TSyntax `term := ⟨← coefficientSyntax arg⟩",
    "      head ← `(ftnCoefficientApply% ($head) ($arg))",
    "    return head.raw",
    "  else",
    "    match (⟨stx⟩ : Lean.TSyntax `term) with",
    "    | `($a / $b) =>",
    "        let a' : Lean.TSyntax `term := ⟨← coefficientSyntax a.raw⟩",
    "        let b' : Lean.TSyntax `term := ⟨← coefficientSyntax b.raw⟩",
    "        return (← `((($a' : ℝ) / ($b' : ℝ)))).raw",
    "    | _ =>",
    "        match stx with",
    "        | .node info kind args => return .node info kind (← args.mapM coefficientSyntax)",
    "        | other => return other",
    "",
    "scoped syntax:60 (name := spinAmount) term:61 notFollowedBy(linebreak) \"·\" \"τ\" : term",
    "",
    "scoped macro_rules (kind := spinAmount)",
    "  | `($t:term · τ) => do",
    "      let t : Lean.TSyntax `term := ⟨← coefficientSyntax t.raw⟩",
    "      `((($t : ℝ) * FTN.τ))",
    "",
    "private partial def withoutParens (stx : Lean.Syntax) : Lean.Syntax :=",
    "  if stx.isOfKind ``Lean.Parser.Term.paren then withoutParens stx[1] else stx",
    "",
    "scoped syntax:max (name := literalSpinUp) (priority := high)",
    "  num noWs \"↑\" noWs term:max : term",
    "",
    "scoped syntax:max (name := literalSpinDown) (priority := high)",
    "  num noWs \"↓\" noWs term:max : term",
    "",
    "scoped syntax:max (name := termSpinUp)",
    "  term:max noWs \"↑\" noWs term:max : term",
    "",
    "scoped syntax:max (name := termSpinDown)",
    "  term:max noWs \"↓\" noWs term:max : term",
    "",
    "scoped macro_rules (kind := literalSpinUp)",
    "  | `($p:num↑$rhs:term) => do",
    "      let value := withoutParens rhs.raw",
    "      if value.isOfKind ``FTN.Syntax.spinAmount then",
    "        let t : Lean.TSyntax `term := ⟨← coefficientSyntax value[0]⟩",
    "        return ← `(FTN.SpinArrow.up (⟨$p, by decide⟩ : FTN.PrimeBase) (($t : ℝ) * FTN.τ))",
    "      match (⟨value⟩ : Lean.TSyntax `term) with",
    "      | `(τ) =>",
    "          `(FTN.SpinArrow.up (⟨$p, by decide⟩ : FTN.PrimeBase) FTN.τ)",
    "      | _ => `(FTN.SpinArrow.up (⟨$p, by decide⟩ : FTN.PrimeBase) $rhs)",
    "",
    "scoped macro_rules (kind := literalSpinDown)",
    "  | `($p:num↓$rhs:term) => do",
    "      let value := withoutParens rhs.raw",
    "      if value.isOfKind ``FTN.Syntax.spinAmount then",
    "        let t : Lean.TSyntax `term := ⟨← coefficientSyntax value[0]⟩",
    "        return ← `(FTN.SpinArrow.down (⟨$p, by decide⟩ : FTN.PrimeBase) (($t : ℝ) * FTN.τ))",
    "      match (⟨value⟩ : Lean.TSyntax `term) with",
    "      | `(τ) =>",
    "          `(FTN.SpinArrow.down (⟨$p, by decide⟩ : FTN.PrimeBase) FTN.τ)",
    "      | _ => `(FTN.SpinArrow.down (⟨$p, by decide⟩ : FTN.PrimeBase) $rhs)",
    "",
    "scoped macro_rules (kind := termSpinUp)",
    "  | `($b:term↑$rhs:term) => `(FTN.SpinArrow.up $b $rhs)",
    "",
    "scoped macro_rules (kind := termSpinDown)",
    "  | `($b:term↓$rhs:term) => `(FTN.SpinArrow.down $b $rhs)",
    "",
    "end Syntax",
    "",
    "namespace DistanceEquality",
    "",
    "scoped syntax:50 (name := nativeEquality) (priority := high)",
    "  term:51 \" = \" term:51 : term",
    "",
    "@[term_elab nativeEquality]",
    "private def elabNativeEquality : Lean.Elab.Term.TermElab := fun stx expectedType => do",
    "  let lhs : Lean.TSyntax `term := ⟨stx[0]⟩",
    "  let rhs : Lean.TSyntax `term := ⟨stx[2]⟩",
    "  let equality ← Lean.Elab.Term.elabTermAndSynthesize (← `(Eq $lhs $rhs)) expectedType",
    "  let equality ← Lean.instantiateMVars equality",
    "  let args := equality.getAppArgs",
    "  if equality.isAppOfArity ``Eq 3 then",
    "    let ty ← Lean.Meta.whnf args[0]!",
    "    if ty.isConstOf ``FTN.Expression then",
    "      return ← Lean.Meta.mkAppM ``FTN.DistanceEq #[args[1]!, args[2]!]",
    "  return equality",
    "",
    "end DistanceEquality",
    "",
    "noncomputable def Base.epsilonCoordinates (b : Base) : ℝ ≃+ ℝ where",
    "  toFun t := b.period * t",
    "  invFun t := t / b.period",
    "  left_inv t := by",
    "    have hb : b.period ≠ 0 := ne_of_gt b.period_pos",
    "    field_simp",
    "  right_inv t := by",
    "    have hb : b.period ≠ 0 := ne_of_gt b.period_pos",
    "    field_simp",
    "  map_add' t u := mul_add _ _ _",
    "",
    "noncomputable def Base.changeTo (a b : Base) : ℝ ≃+ ℝ :=",
    "  a.epsilonCoordinates.trans b.epsilonCoordinates.symm",
    "",
    "theorem Base.changeTo_apply (a b : Base) (t : ℝ) :",
    "    a.changeTo b t = a.period * t / b.period := rfl",
    "",
    "theorem Base.changeTo_roundtrip (a b : Base) (t : ℝ) :",
    "    b.changeTo a (a.changeTo b t) = t := by",
    "  change (b.period * (a.period * t / b.period)) / a.period = t",
    "  have ha : a.period ≠ 0 := ne_of_gt a.period_pos",
    "  have hb : b.period ≠ 0 := ne_of_gt b.period_pos",
    "  field_simp",
    "",
    "noncomputable def Expression.inBase (e : Expression) (b : Base) : Expression :=",
    "  ⟨[⟨b, .up, e.epsilonAmount / b.period⟩]⟩",
    "",
    "theorem Expression.inBase_preserves_distance (e : Expression) (b : Base) :",
    "    DistanceEq e (e.inBase b) := by",
    "  simp only [DistanceEq, Expression.inBase, Expression.epsilonAmount, List.map_cons, List.map_nil,",
    "    List.sum_cons, List.sum_nil, add_zero, SpinPower.epsilonAmount, Direction.sign, one_mul]",
    "  have hb : b.period ≠ 0 := ne_of_gt b.period_pos",
    "  field_simp",
    "",
    "theorem Base.changeTo_next (a b c : Base) (t : ℝ) :",
    "    b.changeTo c (a.changeTo b t) = a.changeTo c t := by",
    "  simp only [Base.changeTo_apply]",
    "  have hb : b.period ≠ 0 := ne_of_gt b.period_pos",
    "  field_simp",
    "",
    "noncomputable def ruleStep (e : Expression) (n : ℕ) : Expression :=",
    "  SpinArrow.up ε ((e.epsilonAmount + (N.spin n : ℝ)) * τ)",
    "",
    "noncomputable def ruleDistance : ℕ → Expression",
    "  | 0 => SpinArrow.up ε ((0 : ℝ) * τ)",
    "  | n + 1 => ruleStep (ruleDistance n) (n + 1)",
    "",
    "theorem ruleStep_amount (e : Expression) (n : ℕ) :",
    "    (ruleStep e n).epsilonAmount = e.epsilonAmount + (N.spin n : ℝ) :=",
    "  epsilon_amount _",
    "",
    "private theorem walk_step (n : ℕ) : N.walk (n + 1) = N.walk n + N.spin (n + 1) := by",
    "  unfold N.walk",
    "  rw [Finset.sum_Icc_succ_top (by omega)]",
    "",
    "theorem ruleDistance_eq_walk (n : ℕ) :",
    "    (ruleDistance n).epsilonAmount = (N.walk n : ℝ) := by",
    "  induction n with",
    "  | zero => simp [ruleDistance, epsilon_amount, N.walk]",
    "  | succ n ih =>",
    "    rw [ruleDistance, ruleStep_amount, ih, walk_step, Int.cast_add]",
    "",
    "abbrev RuleEntry := ℕ × Quaternion ℝ × Quaternion ℝ × ℂ",
    "",
    "theorem isomorphism_last_force {q : ℕ} {χ : DirichletCharacter ℂ q}",
    "    {history : List RuleEntry} (h : N.Isomorphism χ history) :",
    "    (history.getD (history.length - 1) (0, 0, 0, 0)).2.2.1 =",
    "      ((N.walk history.length : ℤ) : Quaternion ℝ) := by",
    "  induction h with",
    "  | bigbang => simp [N.walk]",
    "  | @next history _ ih =>",
    "    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]",
    "    rw [List.getD_append_right _ _ _ _ (le_refl _)]",
    "    simpa [walk_step] using congrArg",
    "      (fun x : Quaternion ℝ => x + ((N.spin (history.length + 1) : ℤ) : Quaternion ℝ)) ih",
    "",
    "theorem ruleDistance_eq_isomorphism {q : ℕ} {χ : DirichletCharacter ℂ q}",
    "    {history : List RuleEntry} (h : N.Isomorphism χ history) :",
    "    (ruleDistance history.length).epsilonAmount =",
    "      (history.getD (history.length - 1) (0, 0, 0, 0)).2.2.1.re := by",
    "  rw [isomorphism_last_force h, ruleDistance_eq_walk]",
    "  simp",
    ""
  ]

def Prelude.ns_FTN_grown() -> List<&2, String>:
  [
    "/-- Atomic single-step spin power `b↑t` or `b↓t`. -/",
    "def Expression.atom (b : Base) (d : Direction) (t : ℝ) : Expression :=",
    "  ⟨[⟨b, d, t⟩]⟩",
    "",
    "/-- Grown reading of an FTN expression: `x.epsilonAmount` is the continuous",
    "log-side turn quantity, and the spin power itself is the grown quantity",
    "`Real.exp x.epsilonAmount` (`ε` is the priorless unit base `e`). -/",
    "noncomputable def Expression.grown (x : Expression) : ℝ :=",
    "  Real.exp x.epsilonAmount",
    "",
    "theorem Expression.grown_pos (x : Expression) : 0 < x.grown :=",
    "  Real.exp_pos x.epsilonAmount",
    "",
    "theorem Expression.grown_ne_zero (x : Expression) : x.grown ≠ 0 :=",
    "  Real.exp_ne_zero x.epsilonAmount",
    "",
    "section GrownReading",
    "open scoped FTN.Syntax",
    "",
    "@[simp] theorem atom_epsilon_up_amount (t : ℝ) :",
    "    (Expression.atom .epsilon .up t).epsilonAmount = t :=",
    "  epsilon_amount t",
    "",
    "@[simp] theorem atom_epsilon_down_amount (t : ℝ) :",
    "    (Expression.atom .epsilon .down t).epsilonAmount = -t :=",
    "  epsilon_down_amount t",
    "",
    "@[simp] theorem atom_epsilon_up_grown (t : ℝ) :",
    "    (Expression.atom .epsilon .up t).grown = Real.exp t := by",
    "  simp [Expression.grown]",
    "",
    "@[simp] theorem atom_epsilon_down_grown (t : ℝ) :",
    "    (Expression.atom .epsilon .down t).grown = (Real.exp t)⁻¹ := by",
    "  simp [Expression.grown, Real.exp_neg]",
    "",
    "@[simp] theorem epsilon_zero_grown : (ε↑(0·τ)).grown = 1 := by",
    "  simp [Expression.grown, epsilon_amount]",
    "",
    "@[simp] theorem epsilon_grown (t : ℝ) : (ε↑(t·τ)).grown = Real.exp t := by",
    "  simp [Expression.grown, epsilon_amount]",
    "",
    "@[simp] theorem epsilon_glyph_grown (t : ForwardAmount) : (ε↑t).grown = Real.exp t.val := by",
    "  simp [Expression.grown, eps_glyph_up_amount]",
    "",
    "@[simp] theorem epsilon_eps_grown : (ε↑ε).grown = Real.exp 1 := by",
    "  simp [Expression.grown, eps_eps_up_amount]",
    "",
    "@[simp] theorem epsilon_down_eps_grown : (ε↓ε).grown = (Real.exp 1)⁻¹ := by",
    "  simp [Expression.grown, eps_eps_down_amount, Real.exp_neg]",
    "",
    "@[simp] theorem var_eps_grown (b : ForwardAmount) : (b↑ε).grown = Real.exp b.val := by",
    "  simp [Expression.grown, var_eps_up_amount, mul_one]",
    "",
    "@[simp] theorem var_down_eps_grown (b : ForwardAmount) : (b↓ε).grown = (Real.exp b.val)⁻¹ := by",
    "  simp [Expression.grown, var_eps_down_amount, mul_neg, mul_one, Real.exp_neg]",
    "",
    "@[simp] theorem epsilon_tau_grown : (ε↑τ).grown = Real.exp 1 := by",
    "  simp [Expression.grown, eps_tau_amount]",
    "",
    "@[simp] theorem epsilon_down_grown (t : ℝ) : (ε↓(t·τ)).grown = (Real.exp t)⁻¹ := by",
    "  simp [Expression.grown, epsilon_down_amount, Real.exp_neg]",
    "",
    "@[simp] theorem epsilon_glyph_down_grown (t : ForwardAmount) : (ε↓t).grown = (Real.exp t.val)⁻¹ := by",
    "  simp [Expression.grown, eps_glyph_down_amount, Real.exp_neg]",
    "",
    "@[simp] theorem epsilon_down_tau_grown : (ε↓τ).grown = (Real.exp 1)⁻¹ := by",
    "  simp [Expression.grown, eps_down_tau_amount, Real.exp_neg]",
    "",
    "@[simp] theorem var_grown (b t : ForwardAmount) :",
    "    (b↑t).grown = Real.exp (b.val * t.val) := by",
    "  simp [Expression.grown, var_glyph_up_amount]",
    "",
    "@[simp] theorem var_down_grown (b t : ForwardAmount) :",
    "    (b↓t).grown = (Real.exp (b.val * t.val))⁻¹ := by",
    "  simp [Expression.grown, var_glyph_down_amount, mul_neg, Real.exp_neg]",
    "",
    "@[simp] theorem var_spin_grown (b : ForwardAmount) (t : ℝ) :",
    "    (b↑(t·τ)).grown = Real.exp (b.val * t) := by",
    "  simp [Expression.grown, var_spin_amount]",
    "",
    "@[simp] theorem prime_grown (p : PrimeBase) (t : ℝ) :",
    "    (p↑(t·τ)).grown = Real.exp ((p.val : ℝ) * t) := by",
    "  simp [Expression.grown, prime_amount]",
    "",
    "@[simp] theorem prime_down_grown (p : PrimeBase) (t : ℝ) :",
    "    (p↓(t·τ)).grown = (Real.exp ((p.val : ℝ) * t))⁻¹ := by",
    "  simp [Expression.grown, prime_down_amount, mul_neg, Real.exp_neg]",
    "",
    "theorem seq_grown (x y : Expression) :",
    "    (x.seq y).grown = x.grown * y.grown := by",
    "  simp [Expression.grown, seq_epsilonAmount, Real.exp_add]",
    "",
    "theorem distanceEq_iff_grown_eq (x y : Expression) :",
    "    DistanceEq x y ↔ x.grown = y.grown :=",
    "  (Real.exp_injective.eq_iff).symm",
    "",
    "theorem normalize_grown (x : Expression) :",
    "    x.normalize.grown = x.grown :=",
    "  (distanceEq_iff_grown_eq _ _).mp (normalization_preserves_amount x).symm",
    "",
    "theorem inBase_grown (x : Expression) (b : Base) :",
    "    (x.inBase b).grown = x.grown :=",
    "  (distanceEq_iff_grown_eq _ _).mp (x.inBase_preserves_distance b).symm",
    "",
    "/-- `ε↑(t·τ)` natively solves the smooth-growth self-rate ODE `y' = y`. -/",
    "theorem hasDerivAt_atom_epsilon_up_grown (t : ℝ) :",
    "    HasDerivAt (fun s : ℝ => (Expression.atom .epsilon .up s).grown)",
    "      (Expression.atom .epsilon .up t).grown t := by",
    "  simpa only [atom_epsilon_up_grown] using Real.hasDerivAt_exp t",
    "",
    "/-- Surface-syntax form of the self-rate ODE `y' = y` solved directly by `ε↑(t·τ)`. -/",
    "theorem hasDerivAt_epsilon_grown (t : ℝ) :",
    "    HasDerivAt (fun s : ℝ => (ε↑(s·τ)).grown) (ε↑(t·τ)).grown t := by",
    "  simpa only [epsilon_grown] using Real.hasDerivAt_exp t",
    "",
    "/-- Reverse spin `ε↓(t·τ)` solves the decay ODE `y' = -y`. -/",
    "theorem hasDerivAt_epsilon_down_grown (t : ℝ) :",
    "    HasDerivAt (fun s : ℝ => (ε↓(s·τ)).grown) (-(ε↓(t·τ)).grown) t := by",
    "  have h : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-(Real.exp t)⁻¹) t := by",
    "    convert ((hasDerivAt_id t).neg).exp using 1 <;> first | rfl | simp [Real.exp_neg]",
    "  simpa only [Expression.grown, epsilon_down_amount, Real.exp_neg] using h",
    "",
    "/-- Emergent base spin `b↑(t·τ)` has grown rate `b` times its grown value (`y' = b · y`). -/",
    "theorem hasDerivAt_var_grown (b : ForwardAmount) (t : ℝ) :",
    "    HasDerivAt (fun s : ℝ => (b↑(s·τ)).grown) (b.val * (b↑(t·τ)).grown) t := by",
    "  simpa only [var_spin_grown, id_eq, mul_one, mul_comm] using",
    "    ((hasDerivAt_id t).const_mul b.val).exp",
    "",
    "/-- Prime spin `p↑(t·τ)` has grown rate equal to its base `p` times its grown value (`y' = p · y`). -/",
    "theorem hasDerivAt_prime_grown (p : PrimeBase) (t : ℝ) :",
    "    HasDerivAt (fun s : ℝ => (p↑(s·τ)).grown) ((p.val : ℝ) * (p↑(t·τ)).grown) t := by",
    "  simpa only [prime_grown, id_eq, mul_one, mul_comm] using",
    "    ((hasDerivAt_id t).const_mul (p.val : ℝ)).exp",
    "",
    "end GrownReading",
    ""
  ]

def Prelude.ns_FTN_3d() -> List<&2, String>:
  [
    "/-! ## Coordinate-Free 3D + Time Spin-Force Semantics (`N3D` v1, Unsigned Axes `{0, 1, 2}`) -/",
    "",
    "inductive Axis3D where",
    "  | ax0 | ax1 | ax2",
    "  deriving DecidableEq, Repr",
    "",
    "abbrev Axis := Axis3D",
    "abbrev Axis3D.i : Axis3D := .ax0",
    "abbrev Axis3D.j : Axis3D := .ax1",
    "abbrev Axis3D.k : Axis3D := .ax2",
    "",
    "abbrev Space3D := ℝ × ℝ × ℝ",
    "",
    "def Axis3D.crossAxis : Axis3D → Axis3D → Option Axis3D",
    "  | .ax0, .ax0 => none",
    "  | .ax1, .ax1 => none",
    "  | .ax2, .ax2 => none",
    "  | .ax1, .ax2 => some .ax0",
    "  | .ax2, .ax1 => some .ax0",
    "  | .ax2, .ax0 => some .ax1",
    "  | .ax0, .ax2 => some .ax1",
    "  | .ax0, .ax1 => some .ax2",
    "  | .ax1, .ax0 => some .ax2",
    "",
    "noncomputable def Axis3D.crossSign : Axis3D → Axis3D → ℝ",
    "  | .ax0, .ax0 => 0",
    "  | .ax1, .ax1 => 0",
    "  | .ax2, .ax2 => 0",
    "  | .ax1, .ax2 => 1",
    "  | .ax2, .ax1 => -1",
    "  | .ax2, .ax0 => 1",
    "  | .ax0, .ax2 => -1",
    "  | .ax0, .ax1 => 1",
    "  | .ax1, .ax0 => -1",
    "",
    "theorem Axis3D.crossAxis_self (a : Axis3D) : Axis3D.crossAxis a a = none := by",
    "  cases a <;> rfl",
    "",
    "theorem Axis3D.crossAxis_comm (a b : Axis3D) :",
    "    Axis3D.crossAxis b a = Axis3D.crossAxis a b := by",
    "  cases a <;> cases b <;> rfl",
    "",
    "theorem Axis3D.crossSign_self (a : Axis3D) : Axis3D.crossSign a a = 0 := by",
    "  cases a <;> rfl",
    "",
    "theorem Axis3D.crossSign_anticomm (a b : Axis3D) :",
    "    Axis3D.crossSign b a = -Axis3D.crossSign a b := by",
    "  cases a <;> cases b <;> dsimp [Axis3D.crossSign] <;> ring",
    "",
    "noncomputable def Axis3D.step (ax : Axis3D) (w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=",
    "  match ax with",
    "  | .ax0 => (p.1 + w * (1 + p.2.1 + p.2.2), p.2.1, p.2.2)",
    "  | .ax1 => (p.1, p.2.1 + w * (1 + p.1 + p.2.2), p.2.2)",
    "  | .ax2 => (p.1, p.2.1, p.2.2 + w * (1 + p.1 + p.2.1))",
    "",
    "theorem Axis3D.step_zero (ax : Axis3D) (p : ℝ × ℝ × ℝ) :",
    "    Axis3D.step ax 0 p = p := by",
    "  cases ax <;> ext <;> dsimp [Axis3D.step] <;> ring",
    "",
    "theorem Axis3D.step_add (ax : Axis3D) (w₁ w₂ : ℝ) (p : ℝ × ℝ × ℝ) :",
    "    Axis3D.step ax w₂ (Axis3D.step ax w₁ p) = Axis3D.step ax (w₁ + w₂) p := by",
    "  cases ax <;> ext <;> dsimp [Axis3D.step] <;> ring",
    "",
    "theorem Axis3D.step_ax0_ax1_noncomm {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :",
    "    Axis3D.step .ax1 u (Axis3D.step .ax0 t (0, 0, 0)) ≠",
    "      Axis3D.step .ax0 t (Axis3D.step .ax1 u (0, 0, 0)) := by",
    "  intro h",
    "  have h1 : (Axis3D.step .ax1 u (Axis3D.step .ax0 t (0, 0, 0))).1 =",
    "      (Axis3D.step .ax0 t (Axis3D.step .ax1 u (0, 0, 0))).1 := congrArg Prod.fst h",
    "  dsimp [Axis3D.step] at h1",
    "  have htu : 0 < t * u := mul_pos ht hu",
    "  linarith",
    "",
    "theorem Axis3D.step_i_j_noncomm {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :",
    "    Axis3D.step .j u (Axis3D.step .i t (0, 0, 0)) ≠",
    "      Axis3D.step .i t (Axis3D.step .j u (0, 0, 0)) :=",
    "  Axis3D.step_ax0_ax1_noncomm ht hu",
    "",
    "noncomputable def Axis3D.proj : Axis3D → Space3D → ℝ",
    "  | .ax0, p => p.1",
    "  | .ax1, p => p.2.1",
    "  | .ax2, p => p.2.2",
    "",
    "theorem Axis3D.proj_origin (ax : Axis3D) :",
    "    Axis3D.proj ax (0, 0, 0) = 0 := by",
    "  cases ax <;> rfl",
    "",
    "theorem Axis3D.proj_step_origin (ax : Axis3D) (w : ℝ) :",
    "    Axis3D.proj ax (Axis3D.step ax w (0, 0, 0)) = w := by",
    "  cases ax <;> simp [Axis3D.proj, Axis3D.step]",
    "",
    "structure Step3D where",
    "  ax1 : Axis3D",
    "  ax2 : Axis3D",
    "  lhs : ℝ",
    "  rhs : ℝ",
    "",
    "noncomputable def Step3D.weight (s : Step3D) : ℝ :=",
    "  Axis3D.crossSign s.ax1 s.ax2 * (s.lhs * s.rhs)",
    "",
    "noncomputable def Step3D.apply (s : Step3D) (p : Space3D) : Space3D :=",
    "  match Axis3D.crossAxis s.ax1 s.ax2 with",
    "  | none => p",
    "  | some ax => Axis3D.step ax s.weight p",
    "",
    "theorem Step3D.apply_still (s : Step3D) (hax : Axis3D.crossAxis s.ax1 s.ax2 = none) (p : Space3D) :",
    "    Step3D.apply s p = p := by",
    "  unfold Step3D.apply",
    "  rw [hax]",
    "",
    "theorem Step3D.apply_some (s : Step3D) {ax : Axis3D}",
    "    (hax : Axis3D.crossAxis s.ax1 s.ax2 = some ax) (p : Space3D) :",
    "    Step3D.apply s p = Axis3D.step ax s.weight p := by",
    "  unfold Step3D.apply",
    "  rw [hax]",
    "",
    "noncomputable def evalChain3D : List Step3D → Space3D → Space3D",
    "  | [], p => p",
    "  | s :: rest, p => evalChain3D rest (Step3D.apply s p)",
    "",
    "noncomputable def evalSegs3D : List (Axis3D × ℝ) → Space3D → Space3D",
    "  | [], p => p",
    "  | seg :: rest, p => evalSegs3D rest (Axis3D.step seg.1 seg.2 p)",
    "",
    "elab \"ftn_step_ring\" : tactic => do",
    "  try Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp [Step3D.weight, Axis3D.crossSign, evalSegs3D, Axis3D.step, Axis3D.proj])) catch _ => pure ()",
    "  unless (← Lean.Elab.Tactic.getGoals).isEmpty do",
    "    Lean.Elab.Tactic.evalTactic (← `(tactic| ring))",
    "",
    "theorem evalChain3D_nil : evalChain3D [] = evalSegs3D [] := rfl",
    "",
    "theorem evalChain3D_cons_still (s : Step3D) {rest : List Step3D}",
    "    {segs : List (Axis3D × ℝ)}",
    "    (hax : Axis3D.crossAxis s.ax1 s.ax2 = none)",
    "    (hrest : evalChain3D rest = evalSegs3D segs) :",
    "    evalChain3D (s :: rest) = evalSegs3D segs := by",
    "  funext p",
    "  calc evalChain3D (s :: rest) p",
    "      = evalChain3D rest (Step3D.apply s p) := rfl",
    "    _ = evalChain3D rest p := by rw [Step3D.apply_still s hax]",
    "    _ = evalSegs3D segs p := congrFun hrest p",
    "",
    "theorem evalChain3D_cons_push (s : Step3D) (ax : Axis3D) {rest : List Step3D}",
    "    {w : ℝ} {segs : List (Axis3D × ℝ)}",
    "    (hax : Axis3D.crossAxis s.ax1 s.ax2 = some ax)",
    "    (hw : s.weight = w)",
    "    (hrest : evalChain3D rest = evalSegs3D segs) :",
    "    evalChain3D (s :: rest) = evalSegs3D ((ax, w) :: segs) := by",
    "  funext p",
    "  calc evalChain3D (s :: rest) p",
    "      = evalChain3D rest (Step3D.apply s p) := rfl",
    "    _ = evalChain3D rest (Axis3D.step ax w p) := by rw [Step3D.apply_some s hax, hw]",
    "    _ = evalSegs3D ((ax, w) :: segs) p := congrFun hrest (Axis3D.step ax w p)",
    "",
    "theorem evalChain3D_cons_merge_eq (s : Step3D) (ax : Axis3D) {rest : List Step3D}",
    "    {u w : ℝ} {tail : List (Axis3D × ℝ)}",
    "    (hax : Axis3D.crossAxis s.ax1 s.ax2 = some ax)",
    "    (hw : s.weight + u = w)",
    "    (hrest : evalChain3D rest = evalSegs3D ((ax, u) :: tail)) :",
    "    evalChain3D (s :: rest) = evalSegs3D ((ax, w) :: tail) := by",
    "  funext p",
    "  calc evalChain3D (s :: rest) p",
    "      = evalChain3D rest (Step3D.apply s p) := rfl",
    "    _ = evalChain3D rest (Axis3D.step ax s.weight p) := by rw [Step3D.apply_some s hax]",
    "    _ = evalSegs3D ((ax, u) :: tail) (Axis3D.step ax s.weight p) :=",
    "          congrFun hrest _",
    "    _ = evalSegs3D tail (Axis3D.step ax u (Axis3D.step ax s.weight p)) := rfl",
    "    _ = evalSegs3D tail (Axis3D.step ax (s.weight + u) p) := by",
    "          rw [Axis3D.step_add]",
    "    _ = evalSegs3D ((ax, w) :: tail) p := by",
    "          simp only [evalSegs3D, hw]",
    "",
    "theorem evalChain3D_cons_merge_zero (s : Step3D) (ax : Axis3D) {rest : List Step3D}",
    "    {u : ℝ} {tail : List (Axis3D × ℝ)}",
    "    (hax : Axis3D.crossAxis s.ax1 s.ax2 = some ax)",
    "    (hz : s.weight + u = 0)",
    "    (hrest : evalChain3D rest = evalSegs3D ((ax, u) :: tail)) :",
    "    evalChain3D (s :: rest) = evalSegs3D tail := by",
    "  funext p",
    "  calc evalChain3D (s :: rest) p",
    "      = evalChain3D rest (Step3D.apply s p) := rfl",
    "    _ = evalChain3D rest (Axis3D.step ax s.weight p) := by rw [Step3D.apply_some s hax]",
    "    _ = evalSegs3D ((ax, u) :: tail) (Axis3D.step ax s.weight p) :=",
    "          congrFun hrest _",
    "    _ = evalSegs3D tail (Axis3D.step ax u (Axis3D.step ax s.weight p)) := rfl",
    "    _ = evalSegs3D tail (Axis3D.step ax (s.weight + u) p) := by",
    "          rw [Axis3D.step_add]",
    "    _ = evalSegs3D tail p := by",
    "          rw [hz, Axis3D.step_zero]",
    "",
    "theorem evalChain3D_cons_merge_zero_cert (s : Step3D) (ax : Axis3D) {rest : List Step3D}",
    "    {u q : ℝ} {tail : List (Axis3D × ℝ)}",
    "    (hax : Axis3D.crossAxis s.ax1 s.ax2 = some ax)",
    "    (hq_eq : s.weight + u = q)",
    "    (hq_zero : q = 0)",
    "    (hrest : evalChain3D rest = evalSegs3D ((ax, u) :: tail)) :",
    "    evalChain3D (s :: rest) = evalSegs3D tail :=",
    "  evalChain3D_cons_merge_zero s ax hax (hq_eq.trans hq_zero) hrest",
    "",
    "theorem evalSegs3D_single_sub_zero (ax : Axis3D) (lw rw p : ℝ)",
    "    (hp : lw - rw = p)",
    "    (h : evalSegs3D [(ax, lw)] = evalSegs3D [(ax, rw)]) :",
    "    p = 0 := by",
    "  have h0 : Axis3D.proj ax (evalSegs3D [(ax, lw)] (0, 0, 0)) =",
    "      Axis3D.proj ax (evalSegs3D [(ax, rw)] (0, 0, 0)) :=",
    "    congrArg (Axis3D.proj ax) (congrFun h (0, 0, 0))",
    "  simp only [evalSegs3D, Axis3D.proj_step_origin] at h0",
    "  linarith",
    "",
    "theorem evalSegs3D_single_left_zero (ax : Axis3D) (lw p : ℝ)",
    "    (hp : lw = p)",
    "    (h : evalSegs3D [(ax, lw)] = evalSegs3D []) :",
    "    p = 0 := by",
    "  have h0 : Axis3D.proj ax (evalSegs3D [(ax, lw)] (0, 0, 0)) =",
    "      Axis3D.proj ax (evalSegs3D [] (0, 0, 0)) :=",
    "    congrArg (Axis3D.proj ax) (congrFun h (0, 0, 0))",
    "  simp only [evalSegs3D, Axis3D.proj_step_origin, Axis3D.proj_origin] at h0",
    "  linarith",
    "",
    "theorem evalSegs3D_single_right_zero (ax : Axis3D) (rw p : ℝ)",
    "    (hp : -rw = p)",
    "    (h : evalSegs3D [] = evalSegs3D [(ax, rw)]) :",
    "    p = 0 := by",
    "  have h0 : Axis3D.proj ax (evalSegs3D [] (0, 0, 0)) =",
    "      Axis3D.proj ax (evalSegs3D [(ax, rw)] (0, 0, 0)) :=",
    "    congrArg (Axis3D.proj ax) (congrFun h (0, 0, 0))",
    "  simp only [evalSegs3D, Axis3D.proj_step_origin, Axis3D.proj_origin] at h0",
    "  linarith",
    "",
    "theorem evalSegs3D_point_sub_zero (lsegs rsegs : List (Axis3D × ℝ))",
    "    (ax : Axis3D) (pt : Space3D) (p : ℝ)",
    "    (hp : Axis3D.proj ax (evalSegs3D lsegs pt) - Axis3D.proj ax (evalSegs3D rsegs pt) = p)",
    "    (h : evalSegs3D lsegs = evalSegs3D rsegs) :",
    "    p = 0 := by",
    "  have h0 : Axis3D.proj ax (evalSegs3D lsegs pt) = Axis3D.proj ax (evalSegs3D rsegs pt) :=",
    "    congrArg (Axis3D.proj ax) (congrFun h pt)",
    "  linarith",
    "",
    "theorem evalSegs3D_congr_cons (ax : Axis3D) (lw rw q : ℝ)",
    "    {ltail rtail : List (Axis3D × ℝ)}",
    "    (hq_eq : lw - rw = q)",
    "    (hq_zero : q = 0)",
    "    (htail : evalSegs3D ltail = evalSegs3D rtail) :",
    "    evalSegs3D ((ax, lw) :: ltail) = evalSegs3D ((ax, rw) :: rtail) := by",
    "  have hw : lw = rw := by linarith",
    "  funext p",
    "  simp only [evalSegs3D, hw]",
    "  exact congrFun htail (Axis3D.step ax rw p)",
    "",
    "/-! ## Statements & Scoped Systems Transpiled & Proved from `FTN.n` -/",
    ""
  ]

def Emit.prelude() -> String:
  String.join(Prelude.header(), "\n") ++ "\n" ++
  String.join(Prelude.ns_N_1(), "\n") ++ "\n" ++
  String.join(Prelude.ns_N_2(), "\n") ++ "\n" ++
  String.join(Prelude.ns_N_3(), "\n") ++ "\n" ++
  String.join(Prelude.ns_N_4(), "\n") ++ "\n" ++
  String.join(Prelude.ns_FTN_1(), "\n") ++ "\n" ++
  String.join(Prelude.ns_FTN_2(), "\n") ++ "\n" ++
  String.join(Prelude.ns_FTN_grown(), "\n") ++ "\n" ++
  String.join(Prelude.ns_FTN_3d(), "\n") ++ "\n"

def Emit.lean_file(runs: List<&2, ftn.CheckedRun>) -> String:
  Emit.prelude() ++ Emit.runs_par(runs) ++ "end FTN\n"

# ==============================================================================
# 4. Domain Binary `.n` Importable Lean 4 Module Emission
# ==============================================================================

def Path.last_str(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "Domain"
    case Con{h, Nil{}}:
      h
    case Con{_, Con{h2, rest}}:
      Path.last_str(Con{h2, rest})

def Path.first_dot(dots: List<&2, String>) -> String:
  match dots:
    case Nil{}:
      "Domain"
    case Con{name, _}:
      name

def Path.stem(path: String) -> String:
  Path.first_dot(String.split(Path.last_str(String.split(path, '/')), '.'))

def Path.capitalize(s: String) -> String:
  match s:
    case SNil{}:
      "Domain"
    case SCon{h, t}:
      SCon{Char.to_upper(h), t}

def Path.is_ftn(path: String) -> Bool:
  String.eq(Path.stem(path), "FTN")

def Emit.domain_header(+path: String, mod_name: String) -> String:
  "-- AUTO-GENERATED BY BEND 2 FROM " ++ path ++ " — DO NOT EDIT MANUALLY.\n" ++
  "import FTN\n\n" ++
  "namespace " ++ mod_name ++ "\n" ++
  "open FTN\n\n" ++
  "/-! ## Domain Statements Transpiled & Proved from `" ++ path ++ "` -/\n\n"

def Emit.domain_lean_file(+path: String, runs: List<&2, ftn.CheckedRun>) -> String:
  +mod_name = {Path.capitalize(Path.stem(path)) : String}
  Emit.domain_header(path, mod_name) ++ Emit.runs_par(runs) ++ "end " ++ mod_name ++ "\n"

def Emit.lean_output_if(is_ftn: Bool, path: String, runs: List<&2, ftn.CheckedRun>) -> String:
  match is_ftn:
    case True{}:
      Emit.lean_file(runs)
    case False{}:
      Emit.domain_lean_file(path, runs)

def Emit.lean_output(+path: String, runs: List<&2, ftn.CheckedRun>) -> String:
  Emit.lean_output_if(Path.is_ftn(path), path, runs)


