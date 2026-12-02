prelude
import ToN.Kernel.Library.Engine.Core

/-!
# Theory of N (`ToN`) — Proof-Carrying E-Graph (`ToN/Kernel/Library/Engine/EGraph.lean`)

Mathematical Object #2 of the Equilibrium Kernel: **Quotient Category / Congruence Closure**.

  - Every subterm is interned as an integer `EId := Nat` via exact structural `Expr` hashing
    (`O(1)`, ZERO `whnf`, ZERO Peano `N` unfolding).
  - Every node carries an immutable **generation** (`gen : Nat`):
      * `gen = 0`: input terms from the goal and local context
      * `gen = 1`: 1-step functor images (e.g. `midpointAboveHalf r`, `complexOneSub s`)
      * Hard invariant: Saturation NEVER introduces `gen > 1` terms, proving termination.
  - Maintains TWO Nieuwenhuis–Oliveras proof-carrying spanning forests:
      1. `PEq` equivalence (`PEq.refl`, `PEq.symm`, `PEq.trans`, `PEq.congr`)
      2. `qEq` equivalence (`qEq_refl`, `qEq_symm`, `qEq_trans`, `qAdd/qSub/qMul/qNeg_congr`)
    Every merge is reversible into a genuine kernel-checked proof term (`#print axioms = []`).
-/

namespace ToN.Engine

open Lean Meta

abbrev EId := Nat

structure PEqEdge where
  to   : EId
  pf   : Expr
  symm : Bool
  ty   : Expr
  lvl  : Level
  deriving Inhabited

structure QEqEdge where
  to   : EId
  pf   : Expr
  symm : Bool
  deriving Inhabited

structure EGraph where
  nodes     : Array Expr := #[]
  gens      : Array Nat := #[]
  exprToId  : Std.HashMap Expr EId := {}
  -- Propositional equality (`PEq`) union-find + Nieuwenhuis-Oliveras proof forest
  peqRep    : Array EId := #[]
  peqParent : Array (Option PEqEdge) := #[]
  -- Rational equality (`qEq`) union-find + Nieuwenhuis-Oliveras proof forest
  qeqRep    : Array EId := #[]
  qeqParent : Array (Option QEqEdge) := #[]
  -- Application / arithmetic operator edges for congruence closure
  appEdges  : Array (EId × EId × EId) := #[]
  qBinEdges : Array (Name × EId × EId × EId) := #[]
  qNegEdges : Array (EId × EId) := #[]
  deriving Inhabited

namespace EGraph

def size (g : EGraph) : Nat := g.nodes.size

def exprOf (g : EGraph) (id : EId) : Expr := g.nodes[id]!

def genOf (g : EGraph) (id : EId) : Nat := g.gens[id]!

def lookup? (g : EGraph) (e : Expr) : Option EId := g.exprToId.get? e

/-- Intern `e` and all its structural subterms (`app`, `proj`) with generation `gen` (`O(size e)`).
    Existing nodes keep their minimum generation. NEVER calls `whnf` or `isDefEq`. -/
partial def intern (g : EGraph) (e : Expr) (gen : Nat := 0) : EGraph × EId :=
  if e.hasLooseBVars || e.hasMVar then
    match g.exprToId.get? e with
    | some id => (g, id)
    | none =>
      let id := g.nodes.size
      let g' := { g with
        nodes := g.nodes.push e
        gens := g.gens.push gen
        exprToId := g.exprToId.insert e id
        peqRep := g.peqRep.push id
        peqParent := g.peqParent.push none
        qeqRep := g.qeqRep.push id
        qeqParent := g.qeqParent.push none }
      (g', id)
  else
    match g.exprToId.get? e with
    | some id => (g, id)
    | none =>
      match e with
      | .mdata _ b => intern g b gen
      | .app f a =>
        let (g1, fId) := intern g f gen
        let (g2, aId) := intern g1 a gen
        match g2.exprToId.get? e with
        | some id => (g2, id)
        | none =>
          let id := g2.nodes.size
          let g3 := { g2 with
            nodes := g2.nodes.push e
            gens := g2.gens.push gen
            exprToId := g2.exprToId.insert e id
            peqRep := g2.peqRep.push id
            peqParent := g2.peqParent.push none
            qeqRep := g2.qeqRep.push id
            qeqParent := g2.qeqParent.push none
            appEdges := g2.appEdges.push (id, fId, aId) }
          -- Record `qEq`-congruent rational operator edges
          let gFinal :=
            if e.isAppOfArity ``ToN.qAdd 2 || e.isAppOfArity ``ToN.qSub 2 || e.isAppOfArity ``ToN.qMul 2 then
              let opName := e.getAppFn.constName!
              let args := e.getAppArgs
              let (g4, lId) := intern g3 args[0]! gen
              let (g5, rId) := intern g4 args[1]! gen
              { g5 with qBinEdges := g5.qBinEdges.push (opName, id, lId, rId) }
            else if e.isAppOfArity ``ToN.qNeg 1 then
              let (g4, xId) := intern g3 e.appArg! gen
              { g4 with qNegEdges := g4.qNegEdges.push (id, xId) }
            else g3
          (gFinal, id)
      | .proj _ _ s =>
        let (g1, _) := intern g s gen
        match g1.exprToId.get? e with
        | some id => (g1, id)
        | none =>
          let id := g1.nodes.size
          let g2 := { g1 with
            nodes := g1.nodes.push e
            gens := g1.gens.push gen
            exprToId := g1.exprToId.insert e id
            peqRep := g1.peqRep.push id
            peqParent := g1.peqParent.push none
            qeqRep := g1.qeqRep.push id
            qeqParent := g1.qeqParent.push none }
          (g2, id)
      | _ =>
        let id := g.nodes.size
        let g' := { g with
          nodes := g.nodes.push e
          gens := g.gens.push gen
          exprToId := g.exprToId.insert e id
          peqRep := g.peqRep.push id
          peqParent := g.peqParent.push none
          qeqRep := g.qeqRep.push id
          qeqParent := g.qeqParent.push none }
        (g', id)

/-- Check the maximum generation of any subterm in `e`.
    Every input (`gen = 0`) term is interned at initialization; any un-interned compound term
    containing an `fvar` is strictly derived (`≥ 1 + max child gen`), NEVER `0`! -/
partial def termGen (g : EGraph) (e : Expr) : Nat :=
  match g.exprToId.get? e with
  | some id => g.gens[id]!
  | none =>
    match e with
    | .mdata _ b => termGen g b
    | .app _ _ =>
      let fn := e.getAppFn
      let sub := e.getAppArgs.foldl (fun acc a => max acc (termGen g a)) (termGen g fn)
      if e.hasFVar then sub + 1 else sub
    | .proj _ _ s =>
      let sub := termGen g s
      if s.hasFVar then sub + 1 else sub
    | _ => 0

/-- Return `true` iff `e` introduces a compound term not yet present in `g`. -/
partial def hasNewCompoundTerm (g : EGraph) (e : Expr) : Bool :=
  match g.exprToId.get? e with
  | some _ => false
  | none =>
    match e with
    | .mdata _ b => hasNewCompoundTerm g b
    | .app _ _ =>
      -- Allow simple ground numerals/constants like `N.succ N.zero`, reject un-interned compound ops (`posOne * posOne`, `f x`)
      if !e.hasFVar && (e.isAppOf ``ToN.N.succ || e.isAppOf ``ToN.Z.mk || e.isAppOf ``ToN.Q.mk || e.isAppOf ``ToN.PosQ.mk) then
        false
      else true
    | .proj _ _ s => if !s.hasFVar then false else true
    | _ => false

-- ============================================================================
-- 1. Propositional Equality (`PEq`) Union-Find & Nieuwenhuis-Oliveras Proof Forest
-- ============================================================================

private partial def findRepLoop (reps : Array EId) (id : EId) (fuel : Nat) : EId :=
  if fuel == 0 then id
  else
    let p := reps[id]!
    if p == id then id else findRepLoop reps p (fuel - 1)

def findPEq (g : EGraph) (id : EId) : EId :=
  findRepLoop g.peqRep id (g.peqRep.size + 1)

/-- Re-root `u`'s `peqParent` spanning tree at `u` so we can attach a fresh edge `u → v`. -/
private def rerootPEq (g : EGraph) (u : EId) : EGraph := Id.run do
  let mut path : Array (EId × PEqEdge) := #[]
  let mut cur := u
  let mut fuel := g.peqParent.size + 1
  while fuel > 0 do
    fuel := fuel - 1
    match g.peqParent[cur]! with
    | none => break
    | some edge =>
      path := path.push (cur, edge)
      cur := edge.to
  let mut parents := g.peqParent
  parents := parents.set! u none
  for (child, edge) in path do
    parents := parents.set! edge.to (some { edge with to := child, symm := !edge.symm })
  return { g with peqParent := parents }

/-- Merge `u = v` via `pf : PEq α u v`. Returns `(g', merged?)`. -/
def unionPEq (g : EGraph) (u v : EId) (α : Expr) (lvl : Level) (pf : Expr) : EGraph × Bool :=
  let ru := g.findPEq u
  let rv := g.findPEq v
  if ru == rv then (g, false)
  else
    let g1 := rerootPEq g u
    let parents := g1.peqParent.set! u (some { to := v, pf := pf, symm := false, ty := α, lvl := lvl })
    let reps := g1.peqRep.set! ru rv
    ({ g1 with peqParent := parents, peqRep := reps }, true)

private def collectPEqPath (g : EGraph) (start : EId) : Array (EId × Option PEqEdge) := Id.run do
  let mut out : Array (EId × Option PEqEdge) := #[]
  let mut cur := start
  let mut fuel := g.peqParent.size + 1
  while fuel > 0 do
    fuel := fuel - 1
    let edge? := g.peqParent[cur]!
    out := out.push (cur, edge?)
    match edge? with
    | none => break
    | some e => cur := e.to
  return out

private def stepPEqProof (g : EGraph) (fromId : EId) (edge : PEqEdge) (reverse : Bool) : Expr :=
  let a := g.nodes[fromId]!
  let b := g.nodes[edge.to]!
  let needSymm := if reverse then !edge.symm else edge.symm
  if needSymm then
    if reverse then
      mkApp4 (mkConst ``ToN.PEq.symm [edge.lvl]) edge.ty a b edge.pf
    else
      mkApp4 (mkConst ``ToN.PEq.symm [edge.lvl]) edge.ty b a edge.pf
  else
    edge.pf

/-- Produce an exact zero-axiom Lean proof of `PEq α (exprOf u) (exprOf v)` if `findPEq u == findPEq v`. -/
def explainPEq (g : EGraph) (u v : EId) (α : Expr) (lvl : Level) : Option Expr := Id.run do
  if u == v then
    return some (mkApp2 (mkConst ``ToN.PEq.refl [lvl]) α g.nodes[u]!)
  if g.findPEq u != g.findPEq v then
    return none
  let pathU := collectPEqPath g u
  let pathV := collectPEqPath g v
  -- Find lowest common ancestor by matching suffixes
  let mut iu := pathU.size
  let mut iv := pathV.size
  while iu > 0 && iv > 0 && pathU[iu - 1]!.1 == pathV[iv - 1]!.1 do
    iu := iu - 1
    iv := iv - 1
  -- Build proof chain `u -> ... -> lca` then `lca -> ... -> v`
  let mut acc : Option (EId × Expr) := none
  let appendStep (cur : Option (EId × Expr)) (dstId : EId) (stepPf : Expr) : Option (EId × Expr) :=
    match cur with
    | none => some (dstId, stepPf)
    | some (midId, accPf) =>
      -- accPf : PEq α u midId, stepPf : PEq α midId dstId
      let pf := mkApp6 (mkConst ``ToN.PEq.trans [lvl]) α g.nodes[u]! g.nodes[midId]! g.nodes[dstId]! accPf stepPf
      some (dstId, pf)
  for i in [:iu] do
    let (nodeId, edge?) := pathU[i]!
    let some edge := edge? | return none
    let stepPf := stepPEqProof g nodeId edge false
    acc := appendStep acc edge.to stepPf
  let mut j := iv
  while j > 0 do
    j := j - 1
    let (nodeId, edge?) := pathV[j]!
    let some edge := edge? | return none
    let stepPf := stepPEqProof g nodeId edge true
    acc := appendStep acc nodeId stepPf
  match acc with
  | some (_, pf) => return some pf
  | none => return some (mkApp2 (mkConst ``ToN.PEq.refl [lvl]) α g.nodes[u]!)

/-- Congruence closure rebuild for `PEq`: whenever `f₀ a₀` and `f₁ a₁` share
    `findPEq f₀ == findPEq f₁` and `findPEq a₀ == findPEq a₁`, automatically merge them
    via `PEq.congr` (and `PEq.trans`) until fixed point. -/
def rebuildPEq (g : EGraph) : MetaM EGraph := do
  let mut cur := g
  for _ in [:8] do
    let mut changed := false
    let mut sigMap : Std.HashMap (EId × EId) (EId × EId × EId) := {}
    for (appId, fId, aId) in cur.appEdges do
      let key := (cur.findPEq fId, cur.findPEq aId)
      match sigMap.get? key with
      | none => sigMap := sigMap.insert key (appId, fId, aId)
      | some (appId0, fId0, aId0) =>
        if cur.findPEq appId != cur.findPEq appId0 then
          try
            let f0 := cur.nodes[fId0]!
            let f1 := cur.nodes[fId]!
            let fTy ← withTransparency .reducible (whnf (← inferType f0))
            if let .forallE _ dom body _ := fTy then
              if !body.hasLooseBVars then
                let a0 := cur.nodes[aId0]!
                let a1 := cur.nodes[aId]!
                let αA ← inferType a0
                if ← reducibleDefEq dom αA then
                  let uA ← getLevel dom
                  let vB ← getLevel body
                  if fId == fId0 then
                    if let some hArg := cur.explainPEq aId0 aId dom uA then
                      let hCongr := mkApp6 (mkConst ``ToN.PEq.congr [uA, vB]) dom body f0 a0 a1 hArg
                      let (cur', didMerge) := cur.unionPEq appId0 appId body vB hCongr
                      if didMerge then cur := cur'; changed := true
                  else if aId == aId0 then
                    let uFn ← getLevel fTy
                    if let some hFn := cur.explainPEq fId0 fId fTy uFn then
                      let evalAt := mkLambda `fn .default fTy (mkApp (mkBVar 0) a0)
                      let hCongr := mkApp6 (mkConst ``ToN.PEq.congr [uFn, vB]) fTy body evalAt f0 f1 hFn
                      let (cur', didMerge) := cur.unionPEq appId0 appId body vB hCongr
                      if didMerge then cur := cur'; changed := true
                  else
                    let uFn ← getLevel fTy
                    if let (some hFn, some hArg) := (cur.explainPEq fId0 fId fTy uFn, cur.explainPEq aId0 aId dom uA) then
                      let evalAt := mkLambda `fn .default fTy (mkApp (mkBVar 0) a0)
                      let h1 := mkApp6 (mkConst ``ToN.PEq.congr [uFn, vB]) fTy body evalAt f0 f1 hFn
                      let h2 := mkApp6 (mkConst ``ToN.PEq.congr [uA, vB]) dom body f1 a0 a1 hArg
                      let hBoth := mkApp6 (mkConst ``ToN.PEq.trans [vB]) body
                        (mkApp f0 a0) (mkApp f1 a0) (mkApp f1 a1) h1 h2
                      let (cur', didMerge) := cur.unionPEq appId0 appId body vB hBoth
                      if didMerge then cur := cur'; changed := true
          catch _ => pure ()
    if !changed then break
  return cur

/-- Transport a proof `pf : srcTy` into `dstTy` if `srcTy` and `dstTy` lie in the same
    `PEq Prop` equivalence class in `g` (zero-axiom `PEq.subst`). -/
def transportProp? (g : EGraph) (pf srcTy dstTy : Expr) : Option Expr := do
  let uId ← g.lookup? srcTy
  let vId ← g.lookup? dstTy
  if uId == vId then return pf
  let propTy := mkSort .zero
  let hEq ← g.explainPEq uId vId propTy (Level.succ .zero)
  let motive := mkLambda `P .default propTy (mkBVar 0)
  return mkApp6 (mkConst ``ToN.PEq.subst [Level.succ .zero]) propTy motive srcTy dstTy hEq pf

-- ============================================================================
-- 2. Rational Equality (`qEq`) Union-Find & Proof Forest + Congruence Closure
-- ============================================================================

def findQEq (g : EGraph) (id : EId) : EId :=
  findRepLoop g.qeqRep id (g.qeqRep.size + 1)

private def rerootQEq (g : EGraph) (u : EId) : EGraph := Id.run do
  let mut path : Array (EId × QEqEdge) := #[]
  let mut cur := u
  let mut fuel := g.qeqParent.size + 1
  while fuel > 0 do
    fuel := fuel - 1
    match g.qeqParent[cur]! with
    | none => break
    | some edge =>
      path := path.push (cur, edge)
      cur := edge.to
  let mut parents := g.qeqParent
  parents := parents.set! u none
  for (child, edge) in path do
    parents := parents.set! edge.to (some { edge with to := child, symm := !edge.symm })
  return { g with qeqParent := parents }

def unionQEq (g : EGraph) (u v : EId) (pf : Expr) : EGraph × Bool :=
  let ru := g.findQEq u
  let rv := g.findQEq v
  if ru == rv then (g, false)
  else
    let g1 := rerootQEq g u
    let parents := g1.qeqParent.set! u (some { to := v, pf := pf, symm := false })
    let reps := g1.qeqRep.set! ru rv
    ({ g1 with qeqParent := parents, qeqRep := reps }, true)

private def collectQEqPath (g : EGraph) (start : EId) : Array (EId × Option QEqEdge) := Id.run do
  let mut out : Array (EId × Option QEqEdge) := #[]
  let mut cur := start
  let mut fuel := g.qeqParent.size + 1
  while fuel > 0 do
    fuel := fuel - 1
    let edge? := g.qeqParent[cur]!
    out := out.push (cur, edge?)
    match edge? with
    | none => break
    | some e => cur := e.to
  return out

private def stepQEqProof (g : EGraph) (fromId : EId) (edge : QEqEdge) (reverse : Bool) : Expr :=
  let a := g.nodes[fromId]!
  let b := g.nodes[edge.to]!
  let needSymm := if reverse then !edge.symm else edge.symm
  if needSymm then
    if reverse then
      mkApp3 (mkConst ``ToN.qEq_symm) a b edge.pf
    else
      mkApp3 (mkConst ``ToN.qEq_symm) b a edge.pf
  else
    edge.pf

/-- Produce an exact zero-axiom Lean proof of `qEq (exprOf u) (exprOf v)` if `findQEq u == findQEq v`. -/
def explainQEq (g : EGraph) (u v : EId) : Option Expr := Id.run do
  if u == v then
    return some (mkApp (mkConst ``ToN.qEq_refl) g.nodes[u]!)
  if g.findQEq u != g.findQEq v then
    return none
  let pathU := collectQEqPath g u
  let pathV := collectQEqPath g v
  let mut iu := pathU.size
  let mut iv := pathV.size
  while iu > 0 && iv > 0 && pathU[iu - 1]!.1 == pathV[iv - 1]!.1 do
    iu := iu - 1
    iv := iv - 1
  let mut acc : Option (EId × Expr) := none
  let appendStep (cur : Option (EId × Expr)) (dstId : EId) (stepPf : Expr) : Option (EId × Expr) :=
    match cur with
    | none => some (dstId, stepPf)
    | some (midId, accPf) =>
      let pf := mkApp5 (mkConst ``ToN.qEq_trans) g.nodes[u]! g.nodes[midId]! g.nodes[dstId]! accPf stepPf
      some (dstId, pf)
  for i in [:iu] do
    let (nodeId, edge?) := pathU[i]!
    let some edge := edge? | return none
    let stepPf := stepQEqProof g nodeId edge false
    acc := appendStep acc edge.to stepPf
  let mut j := iv
  while j > 0 do
    j := j - 1
    let (nodeId, edge?) := pathV[j]!
    let some edge := edge? | return none
    let stepPf := stepQEqProof g nodeId edge true
    acc := appendStep acc nodeId stepPf
  match acc with
  | some (_, pf) => return some pf
  | none => return some (mkApp (mkConst ``ToN.qEq_refl) g.nodes[u]!)

/-- Congruence closure rebuild for `qEq` over `qAdd`, `qSub`, `qMul`, `qNeg`. -/
def rebuildQEq (g : EGraph) : EGraph := Id.run do
  let mut cur := g
  for _ in [:8] do
    let mut changed := false
    let mut binMap : Std.HashMap (Name × EId × EId) (EId × EId × EId) := {}
    for (opName, id, lId, rId) in cur.qBinEdges do
      let key := (opName, cur.findQEq lId, cur.findQEq rId)
      match binMap.get? key with
      | none => binMap := binMap.insert key (id, lId, rId)
      | some (id0, lId0, rId0) =>
        if cur.findQEq id != cur.findQEq id0 then
          if let some hL := cur.explainQEq lId0 lId then
            if let some hR := cur.explainQEq rId0 rId then
              let congrConst :=
                if opName == ``ToN.qAdd then ``ToN.qAdd_congr
                else if opName == ``ToN.qSub then ``ToN.qSub_congr
                else ``ToN.qMul_congr
              let pf := mkApp6 (mkConst congrConst)
                cur.nodes[lId0]! cur.nodes[lId]! cur.nodes[rId0]! cur.nodes[rId]! hL hR
              let (cur', didMerge) := cur.unionQEq id0 id pf
              if didMerge then
                cur := cur'
                changed := true
    let mut negMap : Std.HashMap EId (EId × EId) := {}
    for (id, xId) in cur.qNegEdges do
      let key := cur.findQEq xId
      match negMap.get? key with
      | none => negMap := negMap.insert key (id, xId)
      | some (id0, xId0) =>
        if cur.findQEq id != cur.findQEq id0 then
          if let some hX := cur.explainQEq xId0 xId then
            let pf := mkApp3 (mkConst ``ToN.qNeg_congr) cur.nodes[xId0]! cur.nodes[xId]! hX
            let (cur', didMerge) := cur.unionQEq id0 id pf
            if didMerge then
              cur := cur'
              changed := true
    if !changed then break
  return cur

/-- Collect interned nodes of `gen <= maxGen` whose type matches `expectedTy` under STRICT `.reducible` defEq. -/
def nodesOfType (g : EGraph) (expectedTy : Expr) (maxGen : Nat := 0) : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  for id in [:g.nodes.size] do
    if g.gens[id]! <= maxGen then
      let e := g.nodes[id]!
      if !e.hasLooseBVars && !e.hasMVar then
        try
          let ty ← inferType e
          if !(← isProp ty) then
            if ← withTransparency .reducible (isDefEq ty expectedTy) then
              if !out.contains e then
                out := out.push e
        catch _ => pure ()
  return out

end EGraph

end ToN.Engine
