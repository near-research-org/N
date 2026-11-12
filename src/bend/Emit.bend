import Base
import ./FTN.bend as ftn
import ./Read.bend as read

# ==============================================================================
# 1. Scoped Variable & Prime-Denominator Collectors on Checked FTN Blocks
# ==============================================================================

def Has.pvar_base(b: ftn.Base, id: Nat) -> Bool:
  match b:
    case ftn.PrimeVarB{v}:
      Nat.is_eq(ftn.PVar.id(v), id)
    case _:
      False{}

def Has.pvar_atom(x: ftn.AmtAtom, id: Nat) -> Bool:
  match x:
    case ftn.PrimeAmt{v}:
      Nat.is_eq(ftn.PVar.id(v), id)
    case _:
      False{}

def Has.pvar_denom(d: ftn.Denom, id: Nat) -> Bool:
  match d:
    case ftn.PrimeDen{v}:
      Nat.is_eq(ftn.PVar.id(v), id)
    case _:
      False{}

def Has.pvar_arg(arg: ftn.TurnArg, +id: Nat) -> Bool:
  match arg:
    case ftn.BareTau{}:
      False{}
    case ftn.AtomTau{x}:
      Has.pvar_atom(x, id)
    case ftn.FracTau{x, d}:
      Has.pvar_atom(x, id) || Has.pvar_denom(d, id)

def Has.pvar_power(p: ftn.Power, +id: Nat) -> Bool:
  match p:
    case ftn.Pow{b, _, g}:
      Has.pvar_base(b, id) || Has.pvar_arg(g, id)

def Has.pvar_chain(ps: List<&2, ftn.Power>, +id: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{p, rest}:
      Has.pvar_power(p, id) || Has.pvar_chain(rest, id)

def Has.pvar_eq(s: ftn.EqStmt, +id: Nat) -> Bool:
  match s:
    case ftn.EqS{l, r}:
      Has.pvar_chain(l, id) || Has.pvar_chain(r, id)

def Has.pvar_eqs(es: List<&2, ftn.EqStmt>, +id: Nat) -> Bool:
  match es:
    case Nil{}:
      False{}
    case Con{e, rest}:
      Has.pvar_eq(e, id) || Has.pvar_eqs(rest, id)

def Has.svar_atom(x: ftn.AmtAtom, id: Nat) -> Bool:
  match x:
    case ftn.VarAmt{v}:
      Nat.is_eq(ftn.SVar.id(v), id)
    case _:
      False{}

def Has.svar_arg(arg: ftn.TurnArg, id: Nat) -> Bool:
  match arg:
    case ftn.BareTau{}:
      False{}
    case ftn.AtomTau{x}:
      Has.svar_atom(x, id)
    case ftn.FracTau{x, _}:
      Has.svar_atom(x, id)

def Has.svar_power(p: ftn.Power, id: Nat) -> Bool:
  match p:
    case ftn.Pow{_, _, g}:
      Has.svar_arg(g, id)

def Has.svar_chain(ps: List<&2, ftn.Power>, +id: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{p, rest}:
      Has.svar_power(p, id) || Has.svar_chain(rest, id)

def Has.svar_eq(s: ftn.EqStmt, +id: Nat) -> Bool:
  match s:
    case ftn.EqS{l, r}:
      Has.svar_chain(l, id) || Has.svar_chain(r, id)

def Has.svar_eqs(es: List<&2, ftn.EqStmt>, +id: Nat) -> Bool:
  match es:
    case Nil{}:
      False{}
    case Con{e, rest}:
      Has.svar_eq(e, id) || Has.svar_eqs(rest, id)

def Has.div_pvar_arg(arg: ftn.TurnArg, id: Nat) -> Bool:
  match arg:
    case ftn.FracTau{_, d}:
      Has.pvar_denom(d, id)
    case _:
      False{}

def Has.div_pvar_power(p: ftn.Power, id: Nat) -> Bool:
  match p:
    case ftn.Pow{_, _, g}:
      Has.div_pvar_arg(g, id)

def Has.div_pvar_chain(ps: List<&2, ftn.Power>, +id: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{p, rest}:
      Has.div_pvar_power(p, id) || Has.div_pvar_chain(rest, id)

def Has.div_pvar_eq(s: ftn.EqStmt, +id: Nat) -> Bool:
  match s:
    case ftn.EqS{l, r}:
      Has.div_pvar_chain(l, id) || Has.div_pvar_chain(r, id)

def Has.div_pvar_eqs(es: List<&2, ftn.EqStmt>, +id: Nat) -> Bool:
  match es:
    case Nil{}:
      False{}
    case Con{e, rest}:
      Has.div_pvar_eq(e, id) || Has.div_pvar_eqs(rest, id)

def Emit.binder_if(present: Bool, bstr: String) -> String:
  Bool.pick(String, present, " " ++ bstr, "")

def Emit.binders_eqs(+es: List<&2, ftn.EqStmt>) -> String:
  Emit.binder_if(Has.pvar_eqs(es, 0n), "(p : PrimeBase)") ++
  Emit.binder_if(Has.pvar_eqs(es, 1n), "(q : PrimeBase)") ++
  Emit.binder_if(Has.pvar_eqs(es, 2n), "(r : PrimeBase)") ++
  Emit.binder_if(Has.svar_eqs(es, 3n), "(t : ForwardAmount)") ++
  Emit.binder_if(Has.svar_eqs(es, 4n), "(u : ForwardAmount)") ++
  Emit.binder_if(Has.svar_eqs(es, 5n), "(v : ForwardAmount)") ++
  Emit.binder_if(Has.svar_eqs(es, 6n), "(x : ForwardAmount)") ++
  Emit.binder_if(Has.svar_eqs(es, 7n), "(y : ForwardAmount)") ++
  Emit.binder_if(Has.svar_eqs(es, 8n), "(a : ForwardAmount)") ++
  Emit.binder_if(Has.svar_eqs(es, 9n), "(b : ForwardAmount)") ++
  Emit.binder_if(Has.svar_eqs(es, 10n), "(c : ForwardAmount)")

def Emit.nz_if(+indent: String, present: Bool, +name: String) -> String:
  Bool.pick(String, present,
    indent ++ "have hnz_" ++ name ++ " : (" ++ name ++ ".val : ℝ) ≠ 0 := PrimeBase.cast_ne_zero " ++ name ++ "\n",
    "")

def Emit.pvar_nz_eqs(+indent: String, +es: List<&2, ftn.EqStmt>) -> String:
  Emit.nz_if(indent, Has.div_pvar_eqs(es, 0n), "p") ++
  Emit.nz_if(indent, Has.div_pvar_eqs(es, 1n), "q") ++
  Emit.nz_if(indent, Has.div_pvar_eqs(es, 2n), "r")

# ==============================================================================
# 2. Lean 4 Term, Polynomial, Positivity, and Certificate Proof Generators
# ==============================================================================

def Lean.sint_real(x: ftn.SInt) -> String:
  match x:
    case ftn.Pos{n}:
      "(" ++ Nat.show(n) ++ " : ℝ)"
    case ftn.NegS{n}:
      "(-(" ++ Nat.show(1n+n) ++ " : ℝ))"

def Lean.var_real(id: Nat) -> String:
  match id:
    case 0n:
      "(p.val : ℝ)"
    case 1n+k1:
      match k1:
        case 0n:
          "(q.val : ℝ)"
        case 1n+k2:
          match k2:
            case 0n:
              "(r.val : ℝ)"
            case 1n+k3:
              match k3:
                case 0n:
                  "t.val"
                case 1n+k4:
                  match k4:
                    case 0n:
                      "u.val"
                    case 1n+k5:
                      match k5:
                        case 0n:
                          "v.val"
                        case 1n+k6:
                          match k6:
                            case 0n:
                              "x.val"
                            case 1n+k7:
                              match k7:
                                case 0n:
                                  "y.val"
                                case 1n+k8:
                                  match k8:
                                    case 0n:
                                      "a.val"
                                    case 1n+k9:
                                      match k9:
                                        case 0n:
                                          "b.val"
                                        case _:
                                          "c.val"

def Lean.var_pos(id: Nat) -> String:
  match id:
    case 0n:
      "(PrimeBase.cast_pos p)"
    case 1n+k1:
      match k1:
        case 0n:
          "(PrimeBase.cast_pos q)"
        case 1n+k2:
          match k2:
            case 0n:
              "(PrimeBase.cast_pos r)"
            case 1n+k3:
              match k3:
                case 0n:
                  "t.property"
                case 1n+k4:
                  match k4:
                    case 0n:
                      "u.property"
                    case 1n+k5:
                      match k5:
                        case 0n:
                          "v.property"
                        case 1n+k6:
                          match k6:
                            case 0n:
                              "x.property"
                            case 1n+k7:
                              match k7:
                                case 0n:
                                  "y.property"
                                case 1n+k8:
                                  match k8:
                                    case 0n:
                                      "a.property"
                                    case 1n+k9:
                                      match k9:
                                        case 0n:
                                          "b.property"
                                        case _:
                                          "c.property"

def Lean.vars_real(vs: List<&2, Nat>) -> String:
  match vs:
    case Nil{}:
      "(1 : ℝ)"
    case Con{v, Nil{}}:
      Lean.var_real(v)
    case Con{v, Con{v2, rest}}:
      "(" ++ Lean.var_real(v) ++ " * " ++ Lean.vars_real(Con{v2, rest}) ++ ")"

def Lean.vars_pos(vs: List<&2, Nat>) -> String:
  match vs:
    case Nil{}:
      "(by norm_num : (0 : ℝ) < (1 : ℝ))"
    case Con{v, Nil{}}:
      Lean.var_pos(v)
    case Con{v, Con{v2, rest}}:
      "(mul_pos " ++ Lean.var_pos(v) ++ " " ++ Lean.vars_pos(Con{v2, rest}) ++ ")"

def Lean.mono_real(m: ftn.Mono) -> String:
  match m:
    case ftn.M{c, Nil{}}:
      Lean.sint_real(c)
    case ftn.M{c, Con{v, rest}}:
      "(" ++ Lean.sint_real(c) ++ " * " ++ Lean.vars_real(Con{v, rest}) ++ ")"

def Lean.mono_pos(m: ftn.Mono) -> String:
  match m:
    case ftn.M{ftn.Pos{k}, Nil{}}:
      "(by norm_num : (0 : ℝ) < (" ++ Nat.show(k) ++ " : ℝ))"
    case ftn.M{ftn.Pos{k}, Con{v, rest}}:
      "(mul_pos (by norm_num : (0 : ℝ) < (" ++ Nat.show(k) ++ " : ℝ)) " ++ Lean.vars_pos(Con{v, rest}) ++ ")"
    case ftn.M{ftn.NegS{_}, _}:
      "(by norm_num : (0 : ℝ) < (1 : ℝ))"

def Lean.poly_real(p: List<&2, ftn.Mono>) -> String:
  match p:
    case Nil{}:
      "(0 : ℝ)"
    case Con{m, Nil{}}:
      Lean.mono_real(m)
    case Con{m, Con{m2, rest}}:
      "(" ++ Lean.mono_real(m) ++ " + " ++ Lean.poly_real(Con{m2, rest}) ++ ")"

def Lean.poly_pos(p: List<&2, ftn.Mono>) -> String:
  match p:
    case Nil{}:
      "(by norm_num : (0 : ℝ) < (1 : ℝ))"
    case Con{m, Nil{}}:
      Lean.mono_pos(m)
    case Con{m, Con{m2, rest}}:
      "(add_pos " ++ Lean.mono_pos(m) ++ " " ++ Lean.poly_pos(Con{m2, rest}) ++ ")"

def Lean.denom_real_rp(rp: ftn.RatPoly) -> String:
  match rp:
    case ftn.RP{_, dn, Nil{}}:
      "(" ++ Nat.show(dn) ++ " : ℝ)"
    case ftn.RP{_, dn, Con{v, rest}}:
      "((" ++ Nat.show(dn) ++ " : ℝ) * " ++ Lean.vars_real(Con{v, rest}) ++ ")"

def Lean.denom_pos_rp(rp: ftn.RatPoly) -> String:
  match rp:
    case ftn.RP{_, dn, Nil{}}:
      "(by norm_num : (0 : ℝ) < (" ++ Nat.show(dn) ++ " : ℝ))"
    case ftn.RP{_, dn, Con{v, rest}}:
      "(mul_pos (by norm_num : (0 : ℝ) < (" ++ Nat.show(dn) ++ " : ℝ)) " ++ Lean.vars_pos(Con{v, rest}) ++ ")"

def Lean.amt_atom_real(x: ftn.AmtAtom) -> String:
  match x:
    case ftn.NumAmt{n}:
      "(" ++ Nat.show(n) ++ " : ℝ)"
    case ftn.PrimeAmt{v}:
      "(" ++ read.Show.pvar(v) ++ ".val : ℝ)"
    case ftn.VarAmt{v}:
      read.Show.svar(v) ++ ".val"

def Lean.denom_atom_real(d: ftn.Denom) -> String:
  match d:
    case ftn.NatDen{n}:
      "(" ++ Nat.show(n) ++ " : ℝ)"
    case ftn.PrimeDen{v}:
      "(" ++ read.Show.pvar(v) ++ ".val : ℝ)"

def Lean.arg_real(g: ftn.TurnArg) -> String:
  match g:
    case ftn.BareTau{}:
      "(1 : ℝ)"
    case ftn.AtomTau{x}:
      Lean.amt_atom_real(x)
    case ftn.FracTau{x, d}:
      "(" ++ Lean.amt_atom_real(x) ++ " / " ++ Lean.denom_atom_real(d) ++ ")"

def Lean.prime_term(b: ftn.Base) -> String:
  match b:
    case ftn.PrimeLitB{p}:
      "(⟨" ++ Nat.show(p) ++ ", by decide⟩ : PrimeBase)"
    case ftn.PrimeVarB{v}:
      read.Show.pvar(v)
    case ftn.EpsB{}:
      "(⟨2, by decide⟩ : PrimeBase)"

def Lean.power_amount_proof(p: ftn.Power) -> String:
  match p:
    case ftn.Pow{ftn.EpsB{}, ftn.UpA{}, ftn.BareTau{}}:
      "eps_tau_amount"
    case ftn.Pow{ftn.EpsB{}, ftn.DownA{}, ftn.BareTau{}}:
      "eps_down_tau_amount"
    case ftn.Pow{ftn.EpsB{}, ftn.UpA{}, g}:
      "(eps_pow_amount " ++ Lean.arg_real(g) ++ ")"
    case ftn.Pow{ftn.EpsB{}, ftn.DownA{}, g}:
      "(eps_down_pow_amount " ++ Lean.arg_real(g) ++ ")"
    case ftn.Pow{b, ftn.UpA{}, ftn.BareTau{}}:
      "(prime_tau_amount " ++ Lean.prime_term(b) ++ ")"
    case ftn.Pow{b, ftn.DownA{}, ftn.BareTau{}}:
      "(prime_down_tau_amount " ++ Lean.prime_term(b) ++ ")"
    case ftn.Pow{b, ftn.UpA{}, g}:
      "(prime_pow_amount " ++ Lean.prime_term(b) ++ " " ++ Lean.arg_real(g) ++ ")"
    case ftn.Pow{b, ftn.DownA{}, g}:
      "(prime_down_pow_amount " ++ Lean.prime_term(b) ++ " " ++ Lean.arg_real(g) ++ ")"

def Lean.chain_amount_left(rest: List<&2, ftn.Power>, acc: String) -> String:
  match rest:
    case Nil{}:
      acc
    case Con{p, ps}:
      Lean.chain_amount_left(ps, "(seq_amount_of " ++ acc ++ " " ++ Lean.power_amount_proof(p) ++ ")")

def Lean.chain_amount_proof(ps: List<&2, ftn.Power>) -> String:
  match ps:
    case Nil{}:
      "eps_zero_amount"
    case Con{p, rest}:
      Lean.chain_amount_left(rest, Lean.power_amount_proof(p))

def Lean.single_eq_proof(+eq: ftn.EqStmt) -> String:
  match eq:
    case ftn.EqS{+lhs, +rhs}:
      "distanceEq_of_amounts " ++ Lean.chain_amount_proof(lhs) ++ " " ++ Lean.chain_amount_proof(rhs) ++
      " (by\n" ++ Emit.pvar_nz_eqs("    ", [ftn.EqS{lhs, rhs}]) ++ "    ftn_rat_eq)"

def Lean.implication_type(premises: List<&2, ftn.EqStmt>, concl: ftn.EqStmt) -> String:
  match premises:
    case Nil{}:
      read.Show.eq(concl)
    case Con{p, rest}:
      "(" ++ read.Show.eq(p) ++ ") → " ++ Lean.implication_type(rest, concl)

def Lean.intro_names(m: Nat, +idx: Nat) -> String:
  match m:
    case 0n:
      ""
    case 1n+mp:
      " h_" ++ Nat.show(idx) ++ Lean.intro_names(mp, 1n+idx)

def Lean.premise_clears(premises: List<&2, ftn.EqStmt>, +idx: Nat) -> String:
  match premises:
    case Nil{}:
      ""
    case Con{ftn.EqS{+lhs, +rhs}, rest}:
      +rp = {ftn.EqStmt.diff_rat(ftn.EqS{lhs, rhs}) : ftn.RatPoly}
      +p_poly = {ftn.RatPoly.num_of(rp) : List<&2, ftn.Mono>}
      +d_str = {Lean.denom_real_rp(rp) : String}
      "  have hp_" ++ Nat.show(idx) ++ " : " ++ Lean.poly_real(p_poly) ++ " = 0 :=\n" ++
      "    cleared_eq_zero_of_distanceEq " ++ Lean.chain_amount_proof(lhs) ++ " " ++ Lean.chain_amount_proof(rhs) ++ "\n" ++
      "      (d := " ++ d_str ++ ") (by ftn_rat_eq) h_" ++ Nat.show(idx) ++ "\n" ++
      Lean.premise_clears(rest, 1n+idx)

def Lean.comb_expr_go(ns: List<&2, List<&2, ftn.Mono>>, ps: List<&2, List<&2, ftn.Mono>>, acc: String) -> String:
  match ns ps:
    case Con{n, nt} Con{p, pt}:
      Lean.comb_expr_go(nt, pt, "(" ++ acc ++ " + " ++ Lean.poly_real(n) ++ " * " ++ Lean.poly_real(p) ++ ")")
    case _ _:
      acc

def Lean.comb_zero_go(ns: List<&2, List<&2, ftn.Mono>>, +idx: Nat, acc: String) -> String:
  match ns:
    case Nil{}:
      acc
    case Con{n, nt}:
      Lean.comb_zero_go(nt, 1n+idx, "(comb_zero_step " ++ acc ++ " " ++ Lean.poly_real(n) ++ " hp_" ++ Nat.show(idx) ++ ")")

def Lean.multi_eq_proof(+premises: List<&2, ftn.EqStmt>, +concl: ftn.EqStmt, cert: ftn.Cert) -> String:
  match concl cert:
    case ftn.EqS{+clhs, +crhs} ftn.Cert{+w, +ns}:
      +m = {List.length(&2, ftn.EqStmt, premises) : Nat}
      +all_eqs = {List.append(&2, ftn.EqStmt, premises, [ftn.EqS{clhs, crhs}]) : List<&2, ftn.EqStmt>}
      +ps_polys = {ftn.EqStmts.num_polys(premises) : List<&2, List<&2, ftn.Mono>>}
      +crp = {ftn.EqStmt.diff_rat(ftn.EqS{clhs, crhs}) : ftn.RatPoly}
      +q_poly = {ftn.RatPoly.num_of(crp) : List<&2, ftn.Mono>}
      +w_str = {Lean.poly_real(w) : String}
      +q_str = {Lean.poly_real(q_poly) : String}
      +comb_rhs = {Lean.comb_expr_go(ns, ps_polys, "(0 : ℝ)") : String}
      +comb_z = {Lean.comb_zero_go(ns, 1n, "(rfl : (0 : ℝ) = 0)") : String}
      "by\n" ++
      "  intro" ++ Lean.intro_names(m, 1n) ++ "\n" ++
      Emit.pvar_nz_eqs("  ", all_eqs) ++
      Lean.premise_clears(premises, 1n) ++
      "  have hw : 0 < " ++ w_str ++ " := " ++ Lean.poly_pos(w) ++ "\n" ++
      "  have hcomb : " ++ w_str ++ " * " ++ q_str ++ " = " ++ comb_rhs ++ " := by ring\n" ++
      "  have hq : " ++ q_str ++ " = 0 := zero_of_pos_mul_eq_zero hw (hcomb.trans " ++ comb_z ++ ")\n" ++
      "  exact distanceEq_of_cleared " ++ Lean.chain_amount_proof(clhs) ++ " " ++ Lean.chain_amount_proof(crhs) ++ "\n" ++
      "    " ++ Lean.denom_pos_rp(crp) ++ " (by ftn_rat_eq) hq"

def Emit.one_block(cb: ftn.CheckedBlock) -> String:
  match cb:
    case ftn.SingleOK{+ln, +eq}:
      +tname = {"ftn_line_" ++ Nat.show(ln) : String}
      "/-- Transpiled from `FTN.n` line " ++ Nat.show(ln) ++ ": `" ++ read.Show.eq(eq) ++ "` -/\n" ++
      "theorem " ++ tname ++ Emit.binders_eqs([eq]) ++ " :\n    " ++ read.Show.eq(eq) ++ " :=\n  " ++
      Lean.single_eq_proof(eq) ++ "\n" ++
      "#print axioms " ++ tname ++ "\n"
    case ftn.MultiOK{+sln, +eln, +premises, +concl, cert}:
      +tname = {"ftn_lines_" ++ Nat.show(sln) ++ "_" ++ Nat.show(eln) : String}
      +all_eqs = {List.append(&2, ftn.EqStmt, premises, [concl]) : List<&2, ftn.EqStmt>}
      "/-- Transpiled scoped block from `FTN.n` lines " ++ Nat.show(sln) ++ "-" ++ Nat.show(eln) ++
      ": `" ++ read.Show.eq_list(premises) ++ " ⊢ " ++ read.Show.eq(concl) ++ "` -/\n" ++
      "theorem " ++ tname ++ Emit.binders_eqs(all_eqs) ++ " :\n    " ++
      Lean.implication_type(premises, concl) ++ " :=\n  " ++
      Lean.multi_eq_proof(premises, concl, cert) ++ "\n" ++
      "#print axioms " ++ tname ++ "\n"

# Native Bend 2 parallel fork-join emitter over checked blocks
type EmitTree is Data:
  ETLeaf{val: ftn.CheckedBlock}
  ETNode{lo: EmitTree, hi: EmitTree}

def EmitTree.from_blocks(bs: List<&2, ftn.CheckedBlock>) -> List<&2, EmitTree>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      ETLeaf{b} <> EmitTree.from_blocks(rest)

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
    case ETLeaf{b}:
      Emit.one_block(b) ++ "\n"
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

def Emit.blocks_par(+bs: List<&2, ftn.CheckedBlock>) -> String:
  +n = {List.length(&2, ftn.CheckedBlock, bs) : Nat}
  Emit.trees_par(EmitTree.merge_all(n, EmitTree.from_blocks(bs)))

# ==============================================================================
# 3. Deterministic Foundation Prelude (`namespace N` + Pure `namespace FTN`)
# ==============================================================================

def Prelude.header() -> List<&2, String>:
  [
    "-- AUTO-GENERATED BY BEND 2 FROM FTN.n — DO NOT EDIT MANUALLY.",
    "-- Regenerate via: ~/.bend/bin/bend src/bend/main.bend transpile FTN.n FTN.lean",
    "import Mathlib",
    "",
    "/-!",
    "# FTN: the shared definition of N and confirmed FTN syntax",
    "",
    "This file is deterministically generated by the total Bend 2 FTN kernel",
    "(`src/bend/`) from `FTN.n`. Every 1-line law and multi-line scoped block in",
    "`FTN.n` is parsed onto the FTN syntax tree, verified mechanically in Bend 2",
    "(including exact premise satisfiability over primes and positive forward",
    "amounts), and transpiled into an unconditionally proved Lean theorem below.",
    "",
    "Smooth 1D exponential growth is native to FTN spin powers via `Expression.grown`",
    "(`ε↑(t·τ)` already is `e^t` and directly solves `y' = y`); no classical",
    "multivariable partial differential equations, order inequalities on spin",
    "expressions, or improper scale integrals exist in `FTN.n` or in this file.",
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
    "/-- Prime bases of FTN spin powers (`p, q, r` or prime numerals `2, 3, 5, ...`). -/",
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
    "/-- Strictly positive forward turn amounts (`t, u, v, x, y, a, b, c`). -/",
    "abbrev ForwardAmount := {t : ℝ // 0 < t}",
    "",
    "instance : CoeOut ForwardAmount ℝ := ⟨Subtype.val⟩",
    "",
    "/-- Confirmed FTN bases: `ε` (base 1, priorless `e`) and prime bases `p`. -/",
    "inductive Base where",
    "  | epsilon",
    "  | prime (p : PrimeBase)",
    "",
    "def Base.period : Base → ℕ",
    "  | .epsilon => 1",
    "  | .prime p => p.val",
    "",
    "theorem Base.period_pos (b : Base) : 0 < b.period := by",
    "  cases b with",
    "  | epsilon => exact Nat.zero_lt_one",
    "  | prime p => exact p.property.pos",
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
    "/-- A single directed spin power `b↑(...)` or `b↓(...)`. -/",
    "structure SpinPower where",
    "  base : Base",
    "  dir : Direction",
    "  turns : ℝ",
    "",
    "noncomputable def SpinPower.epsilonAmount (s : SpinPower) : ℝ :=",
    "  (s.base.period : ℝ) * (s.dir.sign * s.turns)",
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
    "theorem eps_tau_amount : (SpinArrow.up ε τ).epsilonAmount = (1 : ℝ) := by",
    "  simp [SpinArrow.up, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
    "",
    "theorem eps_down_tau_amount : (SpinArrow.down ε τ).epsilonAmount = -(1 : ℝ) := by",
    "  simp [SpinArrow.down, Expression.epsilonAmount, SpinPower.epsilonAmount, Direction.sign, ε, Base.period]",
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
    "  toFun t := (b.period : ℝ) * t",
    "  invFun t := t / (b.period : ℝ)",
    "  left_inv t := by",
    "    have hb : (b.period : ℝ) ≠ 0 := by exact_mod_cast (b.period_pos.ne')",
    "    field_simp",
    "  right_inv t := by",
    "    have hb : (b.period : ℝ) ≠ 0 := by exact_mod_cast (b.period_pos.ne')",
    "    field_simp",
    "  map_add' t u := mul_add _ _ _",
    "",
    "noncomputable def Base.changeTo (a b : Base) : ℝ ≃+ ℝ :=",
    "  a.epsilonCoordinates.trans b.epsilonCoordinates.symm",
    "",
    "theorem Base.changeTo_apply (a b : Base) (t : ℝ) :",
    "    a.changeTo b t = (a.period : ℝ) * t / (b.period : ℝ) := rfl",
    "",
    "theorem Base.changeTo_roundtrip (a b : Base) (t : ℝ) :",
    "    b.changeTo a (a.changeTo b t) = t := by",
    "  change ((b.period : ℝ) * ((a.period : ℝ) * t / (b.period : ℝ))) /",
    "    (a.period : ℝ) = t",
    "  have ha : (a.period : ℝ) ≠ 0 := by exact_mod_cast (a.period_pos.ne')",
    "  have hb : (b.period : ℝ) ≠ 0 := by exact_mod_cast (b.period_pos.ne')",
    "  field_simp",
    "",
    "noncomputable def Expression.inBase (e : Expression) (b : Base) : Expression :=",
    "  ⟨[⟨b, .up, e.epsilonAmount / (b.period : ℝ)⟩]⟩",
    "",
    "theorem Expression.inBase_preserves_distance (e : Expression) (b : Base) :",
    "    DistanceEq e (e.inBase b) := by",
    "  simp only [DistanceEq, Expression.inBase, Expression.epsilonAmount, List.map_cons, List.map_nil,",
    "    List.sum_cons, List.sum_nil, add_zero, SpinPower.epsilonAmount, Direction.sign, one_mul]",
    "  have hb : (b.period : ℝ) ≠ 0 := by exact_mod_cast (b.period_pos.ne')",
    "  field_simp",
    "",
    "theorem Base.changeTo_next (a b c : Base) (t : ℝ) :",
    "    b.changeTo c (a.changeTo b t) = a.changeTo c t := by",
    "  simp only [Base.changeTo_apply]",
    "  have hb : (b.period : ℝ) ≠ 0 := by exact_mod_cast (b.period_pos.ne')",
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
    "/-- Atomic single-step spin power `b↑(t·τ)` or `b↓(t·τ)`. -/",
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
    "@[simp] theorem epsilon_tau_grown : (ε↑τ).grown = Real.exp 1 := by",
    "  simp [Expression.grown, eps_tau_amount]",
    "",
    "@[simp] theorem epsilon_down_grown (t : ℝ) : (ε↓(t·τ)).grown = (Real.exp t)⁻¹ := by",
    "  simp [Expression.grown, epsilon_down_amount, Real.exp_neg]",
    "",
    "@[simp] theorem epsilon_down_tau_grown : (ε↓τ).grown = (Real.exp 1)⁻¹ := by",
    "  simp [Expression.grown, eps_down_tau_amount, Real.exp_neg]",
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
    "/-- Prime spin `p↑(t·τ)` has grown rate equal to its base `p` times its grown value (`y' = p · y`). -/",
    "theorem hasDerivAt_prime_grown (p : PrimeBase) (t : ℝ) :",
    "    HasDerivAt (fun s : ℝ => (p↑(s·τ)).grown) ((p.val : ℝ) * (p↑(t·τ)).grown) t := by",
    "  simpa only [prime_grown, id_eq, mul_one, mul_comm] using",
    "    ((hasDerivAt_id t).const_mul (p.val : ℝ)).exp",
    "",
    "end GrownReading",
    "",
    "/-! ## Statements & Scoped Systems Transpiled & Proved from `FTN.n` -/",
    "",
    "open scoped FTN.Syntax FTN.DistanceEquality",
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
  String.join(Prelude.ns_FTN_grown(), "\n") ++ "\n"

def Emit.lean_file(blocks: List<&2, ftn.CheckedBlock>) -> String:
  Emit.prelude() ++ Emit.blocks_par(blocks) ++ "end FTN\n"
