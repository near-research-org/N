prelude
import ToN.Kernel.Library.Opacity
import Lean.Meta

/-!
# Theory of N (`ToN`) — Kernel Library: Single-Balance-Sheet Solver (`ToN/Kernel/Library/Poly.lean`)

Folders 1, 2 & 3 of the Equilibrium Engine — ALL routed through the single `Q` balance sheet
(`qOfPos : PosQ → Q`, `qOfN : N → Q`, `qPosPart`), producing 100% kernel-checked 0-axiom proof terms!
-/

namespace ToN.Engine

open Lean Meta

/-- Pure O(1) check against Lean's environment reducibility table (`Opacity.lean`). -/
def isOpaqueDecl (env : Environment) (name : Name) : Bool :=
  getReducibilityStatusCore env name == .irreducible

-- ============================================================================
-- 1. Exact Rational Evaluation, Formatting & Law Wrapper Peeling
-- ============================================================================

partial def evalN (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar then return none
  let e ← withTransparency .all (whnf e)
  if e.isConstOf ``ToN.N.zero then return some 0
  if e.isAppOfArity ``ToN.N.succ 1 then
    match ← evalN e.appArg! with
    | some k => return some (k + 1)
    | none => return none
  return none

def evalZ (e : Expr) : MetaM (Option Int) := do
  if e.hasFVar then return none
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``ToN.Z.mk 2 then
    let args := e.getAppArgs
    match ← evalN args[0]!, ← evalN args[1]! with
    | some p, some n => return some ((p : Int) - (n : Int))
    | _, _ => return none
  return none

def evalQ (e : Expr) : MetaM (Option (Int × Nat)) := do
  if e.hasFVar then return none
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``ToN.Q.mk 2 then
    let args := e.getAppArgs
    match ← evalZ args[0]!, ← evalN args[1]! with
    | some num, some denM1 =>
      let den := denM1 + 1
      let g := Nat.gcd num.natAbs den
      return some (num / (g : Int), den / g)
    | _, _ => return none
  return none

def normRat (n : Int) (d : Nat) : Int × Nat :=
  let g := Nat.gcd n.natAbs d
  if g == 0 then (0, 1) else (n / (g : Int), d / g)

def addRat (a b : Int × Nat) : Int × Nat :=
  normRat (a.1 * (b.2 : Int) + b.1 * (a.2 : Int)) (a.2 * b.2)

def subRat (b a : Int × Nat) : Int × Nat :=
  normRat (b.1 * (a.2 : Int) - a.1 * (b.2 : Int)) (b.2 * a.2)

def mulRat (a b : Int × Nat) : Int × Nat :=
  normRat (a.1 * b.1) (a.2 * b.2)

def negRat (a : Int × Nat) : Int × Nat := (-a.1, a.2)

def divRat (a b : Int × Nat) : Option (Int × Nat) :=
  if b.1 == 0 then none
  else if b.1 > 0 then some (normRat (a.1 * (b.2 : Int)) (a.2 * b.1.natAbs))
  else some (normRat (-a.1 * (b.2 : Int)) (a.2 * b.1.natAbs))

def sqRat (r : Int × Nat) : Int × Nat := (r.1 * r.1, r.2 * r.2)

def fmtRat (r : Int × Nat) : String :=
  if r.2 == 1 then s!"{r.1}" else s!"{r.1}/{r.2}"

def natToNExpr : Nat → Expr
  | 0 => mkConst ``ToN.N.zero
  | k + 1 => mkApp (mkConst ``ToN.N.succ) (natToNExpr k)

def ratToQExpr (r : Int × Nat) : Expr :=
  if r == (0, 1) then mkConst ``ToN.qZero
  else if r == (1, 1) then mkConst ``ToN.qOne
  else
    let (n, d) := r
    let zExpr :=
      if n >= 0 then mkApp2 (mkConst ``ToN.Z.mk) (natToNExpr n.natAbs) (mkConst ``ToN.N.zero)
      else mkApp2 (mkConst ``ToN.Z.mk) (mkConst ``ToN.N.zero) (natToNExpr n.natAbs)
    mkApp2 (mkConst ``ToN.Q.mk) zExpr (natToNExpr (d - 1))

def isUnfoldableWrapper (e : Expr) : Bool :=
  e.isAppOf ``ToN.PNot || e.isAppOf ``ToN.Equilibrium || e.isAppOf ``ToN.Flow ||
  e.isAppOf ``ToN.OppFlow || e.isAppOf ``ToN.StrictFlow || e.isAppOf ``ToN.StrictOppFlow ||
  e.isAppOf ``ToN.NoFlow || e.isAppOf ``ToN.NoOppFlow || e.isAppOf ``ToN.Apart

def peelLawWrapper (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if isUnfoldableWrapper e then
    if let some eU ← unfoldDefinition? e then
      return ← withTransparency .instances (whnf eU)
  withTransparency .instances (whnf e)

-- ============================================================================
-- 2. Certified `Q` Polynomial Algebra (Folder 1)
-- ============================================================================

abbrev QMono := List Nat
abbrev QPoly := List ((Int × Nat) × QMono)

private def cmpMono : QMono → QMono → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | i :: r1, j :: r2 =>
    if i < j then .lt else if j < i then .gt else cmpMono r1 r2

private def monoToExpr (atoms : Array Expr) : QMono → Expr
  | [] => mkConst ``ToN.qOne
  | [i] => atoms[i]!
  | i :: rest => mkApp2 (mkConst ``ToN.qMul) atoms[i]! (monoToExpr atoms rest)

private def termToExpr (atoms : Array Expr) (c : Int × Nat) (m : QMono) : Expr :=
  mkApp2 (mkConst ``ToN.qMul) (ratToQExpr c) (monoToExpr atoms m)

private def polyToExpr (atoms : Array Expr) : QPoly → Expr
  | [] => mkConst ``ToN.qZero
  | [(c, m)] => termToExpr atoms c m
  | (c, m) :: rest => mkApp2 (mkConst ``ToN.qAdd) (termToExpr atoms c m) (polyToExpr atoms rest)

def mkQEqRefl (e : Expr) : Expr := mkApp (mkConst ``ToN.qEq_refl) e
def mkQEqSymm (a b pf : Expr) : Expr := mkApp3 (mkConst ``ToN.qEq_symm) a b pf
def mkQEqTrans (a b c p1 p2 : Expr) : Expr := mkApp5 (mkConst ``ToN.qEq_trans) a b c p1 p2
def mkQAddCongr (a a' b b' pa pb : Expr) : Expr := mkApp6 (mkConst ``ToN.qAdd_congr) a a' b b' pa pb
def mkQMulCongr (a a' b b' pa pb : Expr) : Expr := mkApp6 (mkConst ``ToN.qMul_congr) a a' b b' pa pb
def mkQNegCongr (a b pf : Expr) : Expr := mkApp3 (mkConst ``ToN.qNeg_congr) a b pf
def mkQEqSymmM (pf : Expr) : MetaM Expr := mkAppM ``ToN.qEq_symm #[pf]
def mkQEqTransM (p1 p2 : Expr) : MetaM Expr := mkAppM ``ToN.qEq_trans #[p1, p2]
def mkQAddCongrM (pa pb : Expr) : MetaM Expr := mkAppM ``ToN.qAdd_congr #[pa, pb]
def mkQMulCongrM (pa pb : Expr) : MetaM Expr := mkAppM ``ToN.qMul_congr #[pa, pb]
def mkQNegCongrM (pf : Expr) : MetaM Expr := mkAppM ``ToN.qNeg_congr #[pf]
def mkQAdd (a b : Expr) : Expr := mkApp2 (mkConst ``ToN.qAdd) a b
def mkQMul (a b : Expr) : Expr := mkApp2 (mkConst ``ToN.qMul) a b
def mkQNeg (a : Expr) : Expr := mkApp (mkConst ``ToN.qNeg) a
def mkQSub (a b : Expr) : Expr := mkApp2 (mkConst ``ToN.qSub) a b

/-- Syntactic AST scan (no `whnf`) checking whether `e` or up to `depth` non-recursive
    definitions inside `e` reference `target`. -/
partial def exprMayContainConst (env : Environment) (target : Name)
    (depth : Nat) (e : Expr) : Bool :=
  if (e.find? (·.isConstOf target)).isSome then true
  else if depth == 0 then false
  else
    let rec hasConst : Expr → Bool
      | .const n _ =>
        if n == target then true
        else match env.find? n with
          | some (.defnInfo info) => exprMayContainConst env target (depth - 1) info.value
          | _ => false
      | .app f a => hasConst f || hasConst a
      | .proj _ _ s => hasConst s
      | .letE _ t v b _ => hasConst t || hasConst v || hasConst b
      | _ => false
    hasConst e

-- Pure `QPoly` algebra (zero `MetaM` / zero `Expr` allocation!)
private def pureNegPoly (P : QPoly) : QPoly :=
  P.map fun (c, m) => (negRat c, m)

private def pureInsertTerm (c : Int × Nat) (m : QMono) (P : QPoly) : QPoly :=
  if c.1 == 0 then P
  else match P with
  | [] => [(c, m)]
  | (c2, m2) :: rest =>
    match cmpMono m m2 with
    | .lt => (c, m) :: (c2, m2) :: rest
    | .gt => (c2, m2) :: pureInsertTerm c m rest
    | .eq =>
      let c3 := addRat c c2
      if c3.1 == 0 then rest else (c3, m) :: rest

private def pureAddPoly (P1 P2 : QPoly) : QPoly :=
  match P1, P2 with
  | [], _ => P2
  | _, [] => P1
  | (c1, m1) :: r1, (c2, m2) :: r2 =>
    match cmpMono m1 m2 with
    | .lt => (c1, m1) :: pureAddPoly r1 ((c2, m2) :: r2)
    | .gt => (c2, m2) :: pureAddPoly ((c1, m1) :: r1) r2
    | .eq =>
      let c3 := addRat c1 c2
      if c3.1 == 0 then pureAddPoly r1 r2 else (c3, m1) :: pureAddPoly r1 r2
termination_by P1.length + P2.length

private def pureSubPoly (P1 P2 : QPoly) : QPoly :=
  pureAddPoly P1 (pureNegPoly P2)

private def pureScalePoly (r : Int × Nat) (P : QPoly) : QPoly :=
  if r.1 == 0 then []
  else P.filterMap fun (c, m) =>
    let c' := mulRat r c
    if c'.1 == 0 then none else some (c', m)

private def removeOne : Nat → QMono → QMono
  | _, [] => []
  | k, x :: xs => if x == k then xs else x :: removeOne k xs

private def mergeMono : QMono → QMono → QMono
  | [], m2 => m2
  | m1, [] => m1
  | i :: r1, j :: r2 => if i <= j then i :: mergeMono r1 (j :: r2) else j :: mergeMono (i :: r1) r2

private def cancelMonoPairs (cancelPairs : Array (Nat × Nat)) (m : QMono) : QMono :=
  Id.run do
    let mut cur := m
    let mut changed := true
    while changed do
      changed := false
      for (i, j) in cancelPairs do
        if cur.contains i && cur.contains j then
          cur := removeOne j (removeOne i cur)
          changed := true
          break
    return cur

private def pureMulMono (cancelPairs : Array (Nat × Nat)) (m1 m2 : QMono) : QMono :=
  cancelMonoPairs cancelPairs (mergeMono m1 m2)

private def pureMulPoly (cancelPairs : Array (Nat × Nat)) (P1 P2 : QPoly) : QPoly :=
  P1.foldl (fun acc (c1, m1) =>
    P2.foldl (fun acc2 (c2, m2) =>
      pureInsertTerm (mulRat c1 c2) (pureMulMono cancelPairs m1 m2) acc2) acc) []

private def computeCancelPairs (atoms : Array Expr) : MetaM (Array (Nat × Nat)) := do
  let mut pairs : Array (Nat × Nat) := #[]
  for i in [:atoms.size] do
    let ai := atoms[i]!
    if ai.isAppOfArity ``ToN.qOfPos 1 then
      let x := ai.appArg!
      for j in [:atoms.size] do
        if i == j then continue
        let aj := atoms[j]!
        if aj.isAppOfArity ``ToN.qInvPos 1 then
          if ← withTransparency .instances (isDefEq x aj.appArg!) then
            pairs := pairs.push (i, j)
  return pairs

private def mkClosedQEq (lhs rhs : Expr) : MetaM Expr := do
  if lhs.hasFVar || rhs.hasFVar then
    throwError "mkClosedQEq requires closed expressions: {lhs} vs {rhs}"
  let ty := mkApp2 (mkConst ``ToN.qEq) lhs rhs
  let tyW ← withTransparency .all (whnf ty)
  if tyW.isAppOfArity ``ToN.PEq 3 then
    let args := tyW.getAppArgs
    if ← withTransparency .all (isDefEq args[1]! args[2]!) then
      let u ← getLevel args[0]!
      return mkApp2 (mkConst ``ToN.PEq.refl [u]) args[0]! args[1]!
  throwError "closed Q literal mismatch: {lhs} vs {rhs}"

private def mkClosedPEq (lhs rhs : Expr) : MetaM Expr := do
  if lhs.hasFVar || rhs.hasFVar then
    throwError "mkClosedPEq requires closed expressions: {lhs} vs {rhs}"
  if ← withTransparency .all (isDefEq lhs rhs) then
    let α ← inferType lhs
    let u ← getLevel α
    return mkApp2 (mkConst ``ToN.PEq.refl [u]) α lhs
  throwError "closed PEq mismatch: {lhs} vs {rhs}"

private partial def certMulMonoRaw (atoms : Array Expr) (m1 m2 : QMono) : MetaM (QMono × Expr) := do
  match m1, m2 with
  | [], m2 => return (m2, mkApp (mkConst ``ToN.qMul_one_left) (monoToExpr atoms m2))
  | m1, [] => return (m1, mkApp (mkConst ``ToN.qMul_one_right) (monoToExpr atoms m1))
  | [i], j :: r2 =>
    let ai := atoms[i]!; let e2 := monoToExpr atoms (j :: r2)
    if i <= j then
      return (i :: j :: r2, mkQEqRefl (mkQMul ai e2))
    else
      let aj := atoms[j]!; let er2 := monoToExpr atoms r2
      match r2 with
      | [] => return ([j, i], mkApp2 (mkConst ``ToN.qMul_comm) ai aj)
      | _ :: _ =>
        let (mSub, pfSub) ← certMulMonoRaw atoms [i] r2
        let mSubE := monoToExpr atoms mSub
        let lhs0 := mkQMul ai e2
        let e12_r2 := mkQMul (mkQMul ai aj) er2
        let e21_r2 := mkQMul (mkQMul aj ai) er2
        let e2_1r2 := mkQMul aj (mkQMul ai er2)
        let rhs := mkQMul aj mSubE
        let s1 := mkQEqSymm e12_r2 lhs0 (mkApp3 (mkConst ``ToN.qMul_assoc) ai aj er2)
        let s2 := mkQMulCongr (mkQMul ai aj) (mkQMul aj ai) er2 er2
                    (mkApp2 (mkConst ``ToN.qMul_comm) ai aj) (mkQEqRefl er2)
        let s3 := mkApp3 (mkConst ``ToN.qMul_assoc) aj ai er2
        let s4 := mkQMulCongr aj aj (mkQMul ai er2) mSubE (mkQEqRefl aj) pfSub
        return (j :: mSub, mkQEqTrans lhs0 e12_r2 rhs s1
          (mkQEqTrans e12_r2 e21_r2 rhs s2 (mkQEqTrans e21_r2 e2_1r2 rhs s3 s4)))
  | i :: r1, m2 =>
    let ai := atoms[i]!; let er1 := monoToExpr atoms r1; let e2 := monoToExpr atoms m2
    let (mRest, pfRest) ← certMulMonoRaw atoms r1 m2
    let (mFinal, pfFinal) ← certMulMonoRaw atoms [i] mRest
    let mRestE := monoToExpr atoms mRest
    let mFinalE := monoToExpr atoms mFinal
    let lhs0 := mkQMul (mkQMul ai er1) e2
    let mid1 := mkQMul ai (mkQMul er1 e2)
    let mid2 := mkQMul ai mRestE
    let s1 := mkApp3 (mkConst ``ToN.qMul_assoc) ai er1 e2
    let s2 := mkQMulCongr ai ai (mkQMul er1 e2) mRestE (mkQEqRefl ai) pfRest
    return (mFinal, mkQEqTrans lhs0 mid1 mFinalE s1 (mkQEqTrans mid1 mid2 mFinalE s2 pfFinal))

private partial def certCancelPosInvs (atoms : Array Expr) (m : QMono) : MetaM (QMono × Expr) := do
  for i in m do
    let ai := atoms[i]!
    if ai.isAppOfArity ``ToN.qOfPos 1 then
      let x := ai.appArg!
      for j in m do
        if i == j then continue
        let aj := atoms[j]!
        if aj.isAppOfArity ``ToN.qInvPos 1 then
          if ← withTransparency .instances (isDefEq x aj.appArg!) then
            let rest := removeOne j (removeOne i m)
            let hCanc := mkApp (mkConst ``ToN.qOfPos_inv_cancel) x
            let (mIJ, pfIJ) ← certMulMonoRaw atoms [i] [j]
            let mIJE := monoToExpr atoms mIJ
            let aiAj := mkQMul ai aj
            if rest.isEmpty then
              let q1 := mkConst ``ToN.qOne
              return ([], mkQEqTrans mIJE aiAj q1 (mkQEqSymm aiAj mIJE pfIJ) hCanc)
            else
              let restE := monoToExpr atoms rest
              let (mBack, pfBack) ← certMulMonoRaw atoms mIJ rest
              if mBack == m then
                let mE := monoToExpr atoms m
                let mIJRest := mkQMul mIJE restE
                let aiAjRest := mkQMul aiAj restE
                let oneRest := mkQMul (mkConst ``ToN.qOne) restE
                let s1 := mkQEqSymm mIJRest mE pfBack
                let s2 := mkQMulCongr mIJE aiAj restE restE (mkQEqSymm aiAj mIJE pfIJ) (mkQEqRefl restE)
                let s3 := mkQMulCongr aiAj (mkConst ``ToN.qOne) restE restE hCanc (mkQEqRefl restE)
                let s4 := mkApp (mkConst ``ToN.qMul_one_left) restE
                let pfStep := mkQEqTrans mE mIJRest restE s1
                  (mkQEqTrans mIJRest aiAjRest restE s2
                    (mkQEqTrans aiAjRest oneRest restE s3 s4))
                let (mRec, pfRec) ← certCancelPosInvs atoms rest
                return (mRec, mkQEqTrans mE restE (monoToExpr atoms mRec) pfStep pfRec)
  return (m, mkQEqRefl (monoToExpr atoms m))

private def certMulMono (atoms : Array Expr) (m1 m2 : QMono) : MetaM (QMono × Expr) := do
  let (mRaw, pfRaw) ← certMulMonoRaw atoms m1 m2
  let (mCanc, pfCanc) ← certCancelPosInvs atoms mRaw
  if mCanc == mRaw then return (mRaw, pfRaw)
  let lhs := mkQMul (monoToExpr atoms m1) (monoToExpr atoms m2)
  return (mCanc, mkQEqTrans lhs (monoToExpr atoms mRaw) (monoToExpr atoms mCanc) pfRaw pfCanc)

private partial def certNegPoly (atoms : Array Expr) (P : QPoly) : MetaM (QPoly × Expr) := do
  match P with
  | [] => return ([], mkQEqRefl (mkConst ``ToN.qZero))
  | [(c, m)] =>
    let cn := negRat c
    let cE := ratToQExpr c; let cnE := ratToQExpr cn; let mE := monoToExpr atoms m
    let hc ← mkClosedQEq (mkQNeg cE) cnE
    return ([(cn, m)], mkApp4 (mkConst ``ToN.qNeg_term) cE cnE mE hc)
  | (c, m) :: rest =>
    let cn := negRat c
    let cE := ratToQExpr c; let cnE := ratToQExpr cn; let mE := monoToExpr atoms m
    let hc ← mkClosedQEq (mkQNeg cE) cnE
    let pfHead := mkApp4 (mkConst ``ToN.qNeg_term) cE cnE mE hc
    let (restN, pfRest) ← certNegPoly atoms rest
    let tE := termToExpr atoms c m; let rE := polyToExpr atoms rest
    let tEn := termToExpr atoms cn m; let rEn := polyToExpr atoms restN
    let s1 := mkApp2 (mkConst ``ToN.qNeg_add) tE rE
    let s2 := mkQAddCongr (mkQNeg tE) tEn (mkQNeg rE) rEn pfHead pfRest
    return ((cn, m) :: restN, mkQEqTrans (mkQNeg (mkQAdd tE rE)) (mkQAdd (mkQNeg tE) (mkQNeg rE)) (mkQAdd tEn rEn) s1 s2)

private partial def certInsertTerm (atoms : Array Expr) (c : Int × Nat) (m : QMono) (P : QPoly) :
    MetaM (QPoly × Expr) := do
  let tE := termToExpr atoms c m
  match P with
  | [] => return ([(c, m)], mkApp (mkConst ``ToN.qAdd_zero_right) tE)
  | [(c2, m2)] =>
    let t2E := termToExpr atoms c2 m2
    match cmpMono m m2 with
    | .lt => return ([(c, m), (c2, m2)], mkQEqRefl (mkQAdd tE t2E))
    | .gt => return ([(c2, m2), (c, m)], mkApp2 (mkConst ``ToN.qAdd_comm) tE t2E)
    | .eq =>
      let c3 := addRat c c2
      let cE := ratToQExpr c; let c2E := ratToQExpr c2; let mE := monoToExpr atoms m
      if c3.1 == 0 then
        let h0 ← mkClosedQEq (mkQAdd cE c2E) (mkConst ``ToN.qZero)
        return ([], mkApp4 (mkConst ``ToN.qAdd_term_cancel) cE c2E mE h0)
      else
        let c3E := ratToQExpr c3
        let hc ← mkClosedQEq (mkQAdd cE c2E) c3E
        return ([(c3, m)], mkApp5 (mkConst ``ToN.qAdd_term_merge) cE c2E c3E mE hc)
  | (c2, m2) :: rest =>
    let t2E := termToExpr atoms c2 m2; let rE := polyToExpr atoms rest
    match cmpMono m m2 with
    | .lt => return ((c, m) :: (c2, m2) :: rest, mkQEqRefl (mkQAdd tE (mkQAdd t2E rE)))
    | .gt =>
      let (rest', pfRest) ← certInsertTerm atoms c m rest
      let rE' := polyToExpr atoms rest'
      let lhs0 := mkQAdd tE (mkQAdd t2E rE)
      let mid1 := mkQAdd (mkQAdd tE t2E) rE
      let mid2 := mkQAdd (mkQAdd t2E tE) rE
      let mid3 := mkQAdd t2E (mkQAdd tE rE)
      let res0 := mkQAdd t2E rE'
      let s1 := mkQEqSymm mid1 lhs0 (mkApp3 (mkConst ``ToN.qAdd_assoc) tE t2E rE)
      let s2 := mkQAddCongr (mkQAdd tE t2E) (mkQAdd t2E tE) rE rE (mkApp2 (mkConst ``ToN.qAdd_comm) tE t2E) (mkQEqRefl rE)
      let s3 := mkApp3 (mkConst ``ToN.qAdd_assoc) t2E tE rE
      let s4 := mkQAddCongr t2E t2E (mkQAdd tE rE) rE' (mkQEqRefl t2E) pfRest
      let pf0 := mkQEqTrans lhs0 mid1 res0 s1
        (mkQEqTrans mid1 mid2 res0 s2 (mkQEqTrans mid2 mid3 res0 s3 s4))
      if rest'.isEmpty then
        return ([(c2, m2)], mkQEqTrans lhs0 res0 t2E pf0 (mkApp (mkConst ``ToN.qAdd_zero_right) t2E))
      else
        return ((c2, m2) :: rest', pf0)
    | .eq =>
      let c3 := addRat c c2
      let cE := ratToQExpr c; let c2E := ratToQExpr c2; let mE := monoToExpr atoms m
      let lhs0 := mkQAdd tE (mkQAdd t2E rE)
      let mid1 := mkQAdd (mkQAdd tE t2E) rE
      let s1 := mkQEqSymm mid1 lhs0 (mkApp3 (mkConst ``ToN.qAdd_assoc) tE t2E rE)
      if c3.1 == 0 then
        let h0 ← mkClosedQEq (mkQAdd cE c2E) (mkConst ``ToN.qZero)
        let pfCancel := mkApp4 (mkConst ``ToN.qAdd_term_cancel) cE c2E mE h0
        let mid2 := mkQAdd (mkConst ``ToN.qZero) rE
        let s2 := mkQAddCongr (mkQAdd tE t2E) (mkConst ``ToN.qZero) rE rE pfCancel (mkQEqRefl rE)
        let s3 := mkApp (mkConst ``ToN.qAdd_zero_left) rE
        return (rest, mkQEqTrans lhs0 mid1 rE s1 (mkQEqTrans mid1 mid2 rE s2 s3))
      else
        let c3E := ratToQExpr c3
        let hc ← mkClosedQEq (mkQAdd cE c2E) c3E
        let t3E := termToExpr atoms c3 m
        let pfMerge := mkApp5 (mkConst ``ToN.qAdd_term_merge) cE c2E c3E mE hc
        let res0 := mkQAdd t3E rE
        let s2 := mkQAddCongr (mkQAdd tE t2E) t3E rE rE pfMerge (mkQEqRefl rE)
        return ((c3, m) :: rest, mkQEqTrans lhs0 mid1 res0 s1 s2)

private partial def certAddPoly (atoms : Array Expr) (P1 P2 : QPoly) : MetaM (QPoly × Expr) := do
  match P1 with
  | [] => return (P2, mkApp (mkConst ``ToN.qAdd_zero_left) (polyToExpr atoms P2))
  | [(c, m)] => certInsertTerm atoms c m P2
  | (c, m) :: rest =>
    let tE := termToExpr atoms c m; let rE := polyToExpr atoms rest; let p2E := polyToExpr atoms P2
    let (mid, pfMid) ← certAddPoly atoms rest P2
    let (res, pfRes) ← certInsertTerm atoms c m mid
    let midE := polyToExpr atoms mid; let resE := polyToExpr atoms res
    let lhs0 := mkQAdd (mkQAdd tE rE) p2E
    let m1 := mkQAdd tE (mkQAdd rE p2E)
    let m2 := mkQAdd tE midE
    let s1 := mkApp3 (mkConst ``ToN.qAdd_assoc) tE rE p2E
    let s2 := mkQAddCongr tE tE (mkQAdd rE p2E) midE (mkQEqRefl tE) pfMid
    return (res, mkQEqTrans lhs0 m1 resE s1 (mkQEqTrans m1 m2 resE s2 pfRes))

private partial def certMulTermPoly (atoms : Array Expr) (c : Int × Nat) (m : QMono) (P : QPoly) :
    MetaM (QPoly × Expr) := do
  let tE := termToExpr atoms c m
  let cE := ratToQExpr c; let mE := monoToExpr atoms m
  match P with
  | [] => return ([], mkApp (mkConst ``ToN.qMul_zero_right) tE)
  | [(c2, m2)] =>
    let c3 := mulRat c c2
    let c2E := ratToQExpr c2; let m2E := monoToExpr atoms m2
    let (m3, pfM) ← certMulMono atoms m m2
    let m3E := monoToExpr atoms m3
    let lhs0 := mkQMul tE (termToExpr atoms c2 m2)
    let mid1 := mkQMul (mkQMul cE c2E) (mkQMul mE m2E)
    let c3E := ratToQExpr c3
    let res0 := termToExpr atoms c3 m3
    let s1 := mkApp4 (mkConst ``ToN.qTerm_mul_comb) cE mE c2E m2E
    let hc ← mkClosedQEq (mkQMul cE c2E) c3E
    let s2 := mkQMulCongr (mkQMul cE c2E) c3E (mkQMul mE m2E) m3E hc pfM
    return ([(c3, m3)], mkQEqTrans lhs0 mid1 res0 s1 s2)
  | (c2, m2) :: rest =>
    let t2E := termToExpr atoms c2 m2; let rE := polyToExpr atoms rest
    let (pHead, pfHead) ← certMulTermPoly atoms c m [(c2, m2)]
    let (pRest, pfRest) ← certMulTermPoly atoms c m rest
    let (pSum, pfSum) ← certAddPoly atoms pHead pRest
    let pHeadE := polyToExpr atoms pHead; let pRestE := polyToExpr atoms pRest; let pSumE := polyToExpr atoms pSum
    let lhs0 := mkQMul tE (mkQAdd t2E rE)
    let mid1 := mkQAdd (mkQMul tE t2E) (mkQMul tE rE)
    let mid2 := mkQAdd pHeadE pRestE
    let s1 := mkApp3 (mkConst ``ToN.qMul_add) tE t2E rE
    let s2 := mkQAddCongr (mkQMul tE t2E) pHeadE (mkQMul tE rE) pRestE pfHead pfRest
    return (pSum, mkQEqTrans lhs0 mid1 pSumE s1 (mkQEqTrans mid1 mid2 pSumE s2 pfSum))

private partial def certMulPoly (atoms : Array Expr) (P1 P2 : QPoly) : MetaM (QPoly × Expr) := do
  match P1 with
  | [] => return ([], mkApp (mkConst ``ToN.qMul_zero_left) (polyToExpr atoms P2))
  | [(c, m)] => certMulTermPoly atoms c m P2
  | (c, m) :: rest =>
    let tE := termToExpr atoms c m; let rE := polyToExpr atoms rest; let p2E := polyToExpr atoms P2
    let (pHead, pfHead) ← certMulTermPoly atoms c m P2
    let (pRest, pfRest) ← certMulPoly atoms rest P2
    let (pSum, pfSum) ← certAddPoly atoms pHead pRest
    let pHeadE := polyToExpr atoms pHead; let pRestE := polyToExpr atoms pRest; let pSumE := polyToExpr atoms pSum
    let lhs0 := mkQMul (mkQAdd tE rE) p2E
    let mid1 := mkQAdd (mkQMul tE p2E) (mkQMul rE p2E)
    let mid2 := mkQAdd pHeadE pRestE
    let s1 := mkApp3 (mkConst ``ToN.qAdd_mul_r) tE rE p2E
    let s2 := mkQAddCongr (mkQMul tE p2E) pHeadE (mkQMul rE p2E) pRestE pfHead pfRest
    return (pSum, mkQEqTrans lhs0 mid1 pSumE s1 (mkQEqTrans mid1 mid2 pSumE s2 pfSum))

private def internAtom (atomsRef : IO.Ref (Array Expr)) (e : Expr) : MetaM Nat := do
  let atoms ← atomsRef.get
  for i in [:atoms.size] do
    if atoms[i]! == e then
      return i
  for i in [:atoms.size] do
    if ← withTransparency .instances (isDefEq atoms[i]! e) then
      return i
  let idx := atoms.size
  atomsRef.set (atoms.push e)
  return idx

private def isStuckMatch (e : Expr) : Bool :=
  if !e.hasFVar then false
  else
    match e.getAppFn.constName? with
    | some n =>
      n == ``Bool.casesOn || n == ``Nat.casesOn ||
      n.toString.endsWith ".match_1" || n.toString.endsWith ".match_2" ||
      n.toString.endsWith ".rec" || n.toString.endsWith ".casesOn"
    | none => false

/-- Normalize ANY `Q` expression (including `PosQ → Q` via `qOfPos`, `N → Q` via `qOfN`,
    `qInvPos (posMul ...)`, stdlib projections/defs, and certified atom substitutions!). -/
partial def normQExpr (atomsRef : IO.Ref (Array Expr)) (e : Expr)
    (subst : Array (Expr × Expr × Expr) := #[]) (fuel : Nat := 8)
    (visited : Array Expr := #[]) :
    MetaM (QPoly × Expr) := do
  let e ← instantiateMVars e
  let e ← whnfCore (← withTransparency .instances (whnf e))
  if e.isConstOf ``ToN.qZero then
    return ([], mkQEqRefl e)
  if e.isConstOf ``ToN.qOne then
    let c := (1, 1)
    let lhs0 := mkQMul (ratToQExpr c) (mkConst ``ToN.qOne)
    let hc ← mkClosedQEq lhs0 (mkConst ``ToN.qOne)
    return ([(c, [])], mkQEqSymm lhs0 (mkConst ``ToN.qOne) hc)
  if e.isAppOfArity ``ToN.qSq 1 then
    let x := e.appArg!
    return ← normQExpr atomsRef (mkQMul x x) subst fuel visited
  if e.isAppOfArity ``ToN.qDivPos 2 then
    let args := e.getAppArgs
    return ← normQExpr atomsRef (mkQMul args[0]! (mkApp (mkConst ``ToN.qInvPos) args[1]!)) subst fuel visited
  if fuel > 0 && !subst.isEmpty &&
     !e.isAppOf ``ToN.qAdd && !e.isAppOf ``ToN.qSub && !e.isAppOf ``ToN.qMul && !e.isAppOf ``ToN.qNeg then
    for (aE, bE, pfAB) in subst do
      if !visited.contains bE then
        if ← withTransparency .instances (isDefEq aE e) then
          let (pSub, pfSub) ← normQExpr atomsRef bE subst (fuel - 1) (visited.push e)
          let atoms ← atomsRef.get
          return (pSub, mkQEqTrans e bE (polyToExpr atoms pSub) pfAB pfSub)
  if e.isAppOfArity ``ToN.qPosPart 1 && fuel > 0 && !subst.isEmpty then
    let (pArg, pfArg) ← normQExpr atomsRef e.appArg! subst (fuel - 1) visited
    if pArg.isEmpty then
      let pfLe ← mkAppM ``ToN.qLe_of_eq #[pfArg]
      return ([], ← mkAppM ``ToN.qPosPart_eq_zero #[pfLe])
  if e.isAppOfArity ``ToN.qInvPos 1 then
    let inner ← withTransparency .instances (whnf e.appArg!)
    if fuel > 0 && !subst.isEmpty then
      for (aE, bE, pfAB) in subst do
        if aE.isAppOfArity ``ToN.qOfPos 1 && bE.isAppOfArity ``ToN.qOfPos 1 then
          let aPos := aE.appArg!; let bPos := bE.appArg!
          let next := mkApp (mkConst ``ToN.qInvPos) bPos
          if !visited.contains next then
            if ← withTransparency .instances (isDefEq aPos inner) then
              let pfPos := mkApp3 (mkConst ``ToN.posEq_of_qEq) aPos bPos pfAB
              let pfStep := mkApp3 (mkConst ``ToN.qInvPos_congr) aPos bPos pfPos
              let (pSub, pfSub) ← normQExpr atomsRef next subst (fuel - 1) (visited.push e)
              let atoms ← atomsRef.get
              return (pSub, mkQEqTrans e next (polyToExpr atoms pSub) pfStep pfSub)
    if inner.isAppOfArity ``ToN.posMul 2 then
      let a := inner.getAppArgs[0]!; let b := inner.getAppArgs[1]!
      let pfStep := mkApp2 (mkConst ``ToN.qInvPos_mul) a b
      let next := mkQMul (mkApp (mkConst ``ToN.qInvPos) a) (mkApp (mkConst ``ToN.qInvPos) b)
      let (pSub, pfSub) ← normQExpr atomsRef next subst fuel visited
      let atoms ← atomsRef.get
      return (pSub, mkQEqTrans e next (polyToExpr atoms pSub) pfStep pfSub)
    if inner.isAppOfArity ``ToN.posPow 2 then
      let base := inner.getAppArgs[0]!
      let rawExp := inner.getAppArgs[1]!
      let exp ← do
        if !rawExp.hasFVar then
          match ← evalN rawExp with
          | some n => pure (natToNExpr n)
          | none => withTransparency .reducible (whnf rawExp)
        else
          let eW ← withTransparency .reducible (whnf rawExp)
          match eW with
          | .proj s i v =>
            match ← reduceProj? eW with
            | some p' => pure p'
            | none =>
              if !v.isFVar then
                match ← unfoldDefinition? v with
                | some vU => pure ((← reduceProj? (Expr.proj s i (← whnfCore vU))).getD eW)
                | none => pure eW
              else pure eW
          | _ => pure eW
      if exp.isConstOf ``ToN.N.zero then
        let pfStep := mkApp (mkConst ``ToN.qInvPos_posPow_zero) base
        let (pSub, pfSub) ← normQExpr atomsRef (mkConst ``ToN.qOne) subst fuel visited
        let atoms ← atomsRef.get
        return (pSub, mkQEqTrans e (mkConst ``ToN.qOne) (polyToExpr atoms pSub) pfStep pfSub)
      if exp.isAppOfArity ``ToN.N.succ 1 then
        let k := exp.appArg!
        let next := mkApp (mkConst ``ToN.qInvPos) (mkApp2 (mkConst ``ToN.posMul) (mkApp2 (mkConst ``ToN.posPow) base k) base)
        let pfStep := mkApp2 (mkConst ``ToN.qInvPos_posPow_succ) base k
        let (pSub, pfSub) ← normQExpr atomsRef next subst fuel visited
        let atoms ← atomsRef.get
        return (pSub, mkQEqTrans e next (polyToExpr atoms pSub) pfStep pfSub)
      if fuel > 0 && !subst.isEmpty && exp != rawExp then
        let reducedInner := mkApp2 (mkConst ``ToN.posPow) base exp
        for (aE, bE, pfAB) in subst do
          if aE.isAppOfArity ``ToN.qOfPos 1 && bE.isAppOfArity ``ToN.qOfPos 1 then
            let aPos := aE.appArg!; let bPos := bE.appArg!
            let next := mkApp (mkConst ``ToN.qInvPos) bPos
            if !visited.contains next then
              if ← withTransparency .instances (isDefEq aPos reducedInner) then
                let pfPos := mkApp3 (mkConst ``ToN.posEq_of_qEq) aPos bPos pfAB
                let pfStep := mkApp3 (mkConst ``ToN.qInvPos_congr) aPos bPos pfPos
                let (pSub, pfSub) ← normQExpr atomsRef next subst (fuel - 1) (visited.push e)
                let atoms ← atomsRef.get
                return (pSub, mkQEqTrans e next (polyToExpr atoms pSub) pfStep pfSub)
    let env ← getEnv
    let innerIrred := match inner.getAppFn.constName? with | some cn => isOpaqueDecl env cn | none => false
    if fuel > 0 && !inner.isFVar && !innerIrred && !inner.isAppOf ``ToN.PosQ.mk then
      if let some innerU ← unfoldDefinition? inner then
        let innerU ← whnfCore innerU
        if innerU != inner &&
           (innerU.isAppOf ``ToN.posMul || innerU.isAppOf ``ToN.posAdd ||
            innerU.isAppOf ``ToN.posDiv || innerU.isAppOf ``ToN.posInv ||
            innerU.isAppOf ``ToN.posPow || innerU.isConstOf ``ToN.posOne) then
          return ← normQExpr atomsRef (mkApp (mkConst ``ToN.qInvPos) innerU) subst (fuel - 1) visited
  if e.isAppOfArity ``ToN.qOfPos 1 then
    let inner ← withTransparency .instances (whnf e.appArg!)
    if inner.isConstOf ``ToN.posOne then
      let c := (1, 1)
      let pf ← mkClosedQEq e (mkQMul (ratToQExpr c) (mkConst ``ToN.qOne))
      return ([(c, [])], pf)
    if inner.isAppOfArity ``ToN.posMul 2 then
      let a := inner.getAppArgs[0]!; let b := inner.getAppArgs[1]!
      let pfStep := mkApp2 (mkConst ``ToN.qOfPos_mul) a b
      let next := mkQMul (mkApp (mkConst ``ToN.qOfPos) a) (mkApp (mkConst ``ToN.qOfPos) b)
      let (pSub, pfSub) ← normQExpr atomsRef next subst fuel visited
      let atoms ← atomsRef.get
      return (pSub, mkQEqTrans e next (polyToExpr atoms pSub) pfStep pfSub)
    if inner.isAppOfArity ``ToN.posAdd 2 then
      let a := inner.getAppArgs[0]!; let b := inner.getAppArgs[1]!
      let pfStep := mkApp2 (mkConst ``ToN.qOfPos_add) a b
      let next := mkQAdd (mkApp (mkConst ``ToN.qOfPos) a) (mkApp (mkConst ``ToN.qOfPos) b)
      let (pSub, pfSub) ← normQExpr atomsRef next subst fuel visited
      let atoms ← atomsRef.get
      return (pSub, mkQEqTrans e next (polyToExpr atoms pSub) pfStep pfSub)
    if inner.isAppOfArity ``ToN.posInv 1 then
      return ← normQExpr atomsRef (mkApp (mkConst ``ToN.qInvPos) inner.appArg!) subst fuel visited
    if inner.isAppOfArity ``ToN.posDiv 2 then
      let a := inner.getAppArgs[0]!; let b := inner.getAppArgs[1]!
      let bInv := mkApp (mkConst ``ToN.posInv) b
      let pfStep := mkApp2 (mkConst ``ToN.qOfPos_mul) a bInv
      let next := mkQMul (mkApp (mkConst ``ToN.qOfPos) a) (mkApp (mkConst ``ToN.qInvPos) b)
      let (pSub, pfSub) ← normQExpr atomsRef next subst fuel visited
      let atoms ← atomsRef.get
      return (pSub, mkQEqTrans e next (polyToExpr atoms pSub) pfStep pfSub)
    if inner.isAppOfArity ``ToN.posPow 2 then
      let base := inner.getAppArgs[0]!
      let rawExp := inner.getAppArgs[1]!
      let exp ← do
        if !rawExp.hasFVar then
          match ← evalN rawExp with
          | some n => pure (natToNExpr n)
          | none => withTransparency .reducible (whnf rawExp)
        else
          let eW ← withTransparency .reducible (whnf rawExp)
          match eW with
          | .proj s i v =>
            match ← reduceProj? eW with
            | some p' => pure p'
            | none =>
              if !v.isFVar then
                match ← unfoldDefinition? v with
                | some vU => pure ((← reduceProj? (Expr.proj s i (← whnfCore vU))).getD eW)
                | none => pure eW
              else pure eW
          | _ => pure eW
      if exp.isConstOf ``ToN.N.zero then
        let pfStep := mkApp (mkConst ``ToN.qOfPos_posPow_zero) base
        let (pSub, pfSub) ← normQExpr atomsRef (mkConst ``ToN.qOne) subst fuel visited
        let atoms ← atomsRef.get
        return (pSub, mkQEqTrans e (mkConst ``ToN.qOne) (polyToExpr atoms pSub) pfStep pfSub)
      if exp.isAppOfArity ``ToN.N.succ 1 then
        let k := exp.appArg!
        let next := mkApp (mkConst ``ToN.qOfPos) (mkApp2 (mkConst ``ToN.posMul) (mkApp2 (mkConst ``ToN.posPow) base k) base)
        let pfStep := mkApp2 (mkConst ``ToN.qOfPos_posPow_succ) base k
        let (pSub, pfSub) ← normQExpr atomsRef next subst fuel visited
        let atoms ← atomsRef.get
        return (pSub, mkQEqTrans e next (polyToExpr atoms pSub) pfStep pfSub)
      if fuel > 0 && !subst.isEmpty && exp != rawExp then
        let cand := mkApp (mkConst ``ToN.qOfPos) (mkApp2 (mkConst ``ToN.posPow) base exp)
        for (aE, bE, pfAB) in subst do
          if !visited.contains bE then
            if ← withTransparency .instances (isDefEq aE cand) then
              let (pSub, pfSub) ← normQExpr atomsRef bE subst (fuel - 1) (visited.push e)
              let atoms ← atomsRef.get
              return (pSub, mkQEqTrans e bE (polyToExpr atoms pSub) pfAB pfSub)
    let env ← getEnv
    let innerIrred := match inner.getAppFn.constName? with | some cn => isOpaqueDecl env cn | none => false
    if fuel > 0 && !inner.isFVar && !innerIrred && !inner.isAppOf ``ToN.PosQ.mk then
      if let some innerU ← unfoldDefinition? inner then
        let innerU ← whnfCore innerU
        if innerU != inner &&
           (innerU.isAppOf ``ToN.posMul || innerU.isAppOf ``ToN.posAdd ||
            innerU.isAppOf ``ToN.posDiv || innerU.isAppOf ``ToN.posInv ||
            innerU.isAppOf ``ToN.posPow || innerU.isConstOf ``ToN.posOne) then
          return ← normQExpr atomsRef (mkApp (mkConst ``ToN.qOfPos) innerU) subst (fuel - 1) visited
  -- Single balance sheet: project `N` arithmetic (`nAdd`, `nMul`, `N.succ`, `N.zero`) directly into `Q`!
  if e.isAppOfArity ``ToN.qOfN 1 then
    let inner ← whnfCore (← withTransparency .instances (whnf e.appArg!))
    if inner.isConstOf ``ToN.N.zero then
      return ([], mkConst ``ToN.qOfN_zero)
    if inner.isAppOfArity ``ToN.N.succ 1 then
      let k := inner.appArg!
      let pfStep := mkApp (mkConst ``ToN.qOfN_succ) k
      let next := mkQAdd (mkApp (mkConst ``ToN.qOfN) k) (mkConst ``ToN.qOne)
      let (pSub, pfSub) ← normQExpr atomsRef next subst fuel
      let atoms ← atomsRef.get
      return (pSub, mkQEqTrans e next (polyToExpr atoms pSub) pfStep pfSub)
    if inner.isAppOfArity ``ToN.nAdd 2 then
      let a := inner.getAppArgs[0]!; let b := inner.getAppArgs[1]!
      let pfStep := mkApp2 (mkConst ``ToN.qOfN_add) a b
      let next := mkQAdd (mkApp (mkConst ``ToN.qOfN) a) (mkApp (mkConst ``ToN.qOfN) b)
      let (pSub, pfSub) ← normQExpr atomsRef next subst fuel
      let atoms ← atomsRef.get
      return (pSub, mkQEqTrans e next (polyToExpr atoms pSub) pfStep pfSub)
    if inner.isAppOfArity ``ToN.nMul 2 then
      let a := inner.getAppArgs[0]!; let b := inner.getAppArgs[1]!
      let pfStep := mkApp2 (mkConst ``ToN.qOfN_mul) a b
      let next := mkQMul (mkApp (mkConst ``ToN.qOfN) a) (mkApp (mkConst ``ToN.qOfN) b)
      let (pSub, pfSub) ← normQExpr atomsRef next subst fuel
      let atoms ← atomsRef.get
      return (pSub, mkQEqTrans e next (polyToExpr atoms pSub) pfStep pfSub)
  if e.isAppOfArity ``ToN.qAdd 2 then
    let args := e.getAppArgs
    let (p1, pf1) ← normQExpr atomsRef args[0]! subst fuel
    let (p2, pf2) ← normQExpr atomsRef args[1]! subst fuel
    let atoms ← atomsRef.get
    let (p3, pf3) ← certAddPoly atoms p1 p2
    let p1E := polyToExpr atoms p1; let p2E := polyToExpr atoms p2; let p3E := polyToExpr atoms p3
    let pfCongr := mkQAddCongr args[0]! p1E args[1]! p2E pf1 pf2
    return (p3, mkQEqTrans e (mkQAdd p1E p2E) p3E pfCongr pf3)
  if e.isAppOfArity ``ToN.qSub 2 then
    let args := e.getAppArgs
    let (p1, pf1) ← normQExpr atomsRef args[0]! subst fuel
    let (p2, pf2) ← normQExpr atomsRef args[1]! subst fuel
    let atoms ← atomsRef.get
    let (p2n, pfNeg) ← certNegPoly atoms p2
    let (p3, pf3) ← certAddPoly atoms p1 p2n
    let p1E := polyToExpr atoms p1; let p2E := polyToExpr atoms p2
    let p2nE := polyToExpr atoms p2n; let p3E := polyToExpr atoms p3
    let pf2Full := mkQEqTrans (mkQNeg args[1]!) (mkQNeg p2E) p2nE (mkQNegCongr args[1]! p2E pf2) pfNeg
    let pfCongr := mkQAddCongr args[0]! p1E (mkQNeg args[1]!) p2nE pf1 pf2Full
    return (p3, mkQEqTrans e (mkQAdd p1E p2nE) p3E pfCongr pf3)
  if e.isAppOfArity ``ToN.qNeg 1 then
    let arg := e.appArg!
    let (p1, pf1) ← normQExpr atomsRef arg subst fuel
    let atoms ← atomsRef.get
    let (p1n, pfNeg) ← certNegPoly atoms p1
    let p1E := polyToExpr atoms p1; let p1nE := polyToExpr atoms p1n
    let pfCongr := mkQNegCongr arg p1E pf1
    return (p1n, mkQEqTrans e (mkQNeg p1E) p1nE pfCongr pfNeg)
  if e.isAppOfArity ``ToN.qMul 2 then
    let args := e.getAppArgs
    let (p1, pf1) ← normQExpr atomsRef args[0]! subst fuel
    let (p2, pf2) ← normQExpr atomsRef args[1]! subst fuel
    let atoms ← atomsRef.get
    let (p3, pf3) ← certMulPoly atoms p1 p2
    let p1E := polyToExpr atoms p1; let p2E := polyToExpr atoms p2; let p3E := polyToExpr atoms p3
    let pfCongr := mkQMulCongr args[0]! p1E args[1]! p2E pf1 pf2
    return (p3, mkQEqTrans e (mkQMul p1E p2E) p3E pfCongr pf3)
  if !e.hasFVar then
    if let some r ← evalQ e then
      if r.1 == 0 then
        return ([], ← mkClosedQEq e (mkConst ``ToN.qZero))
      else
        let pf ← mkClosedQEq e (mkQMul (ratToQExpr r) (mkConst ``ToN.qOne))
        return ([(r, [])], pf)
  let env ← getEnv
  let headIrred := match e.getAppFn.constName? with | some cn => isOpaqueDecl env cn | none => false
  if fuel > 0 && !e.isFVar && !headIrred && !e.isAppOf ``ToN.Q.mk then
    if e.isProj then
      if let some eP ← reduceProj? e then
        if eP != e then return ← normQExpr atomsRef eP subst (fuel - 1) visited
    else if e.getAppFn.isProj then
      if let .proj s i v := e.getAppFn then
        if !v.isFVar then
          let vW ← withTransparency .reducible (whnf v)
          let vW ← if vW == v && !v.isAppOf ``ToN.Q.mk && !v.isAppOf ``ToN.Z.mk && !v.isAppOf ``ToN.PosQ.mk then
              match ← unfoldDefinition? v with
              | some u => withTransparency .reducible (whnf u)
              | none => pure v
            else pure vW
          if let some p' ← reduceProj? (Expr.proj s i vW) then
            let eP ← whnfCore (mkAppN p' e.getAppArgs)
            if eP != e then return ← normQExpr atomsRef eP subst (fuel - 1) visited
    else if let some eU ← unfoldDefinition? e then
      if eU != e && !eU.isAppOf ``ToN.Q.mk && !isStuckMatch eU then
        return ← normQExpr atomsRef eU subst (fuel - 1) visited
  let idx ← internAtom atomsRef e
  let atoms ← atomsRef.get
  let atomE := atoms[idx]!
  let lhs0 := mkQMul (mkConst ``ToN.qOne) atomE
  let pf := mkQEqSymm lhs0 atomE (mkApp (mkConst ``ToN.qMul_one_left) atomE)
  return ([((1, 1), [idx])], pf)

private def findRatRatio (pGoal pS : QPoly) (requirePos : Bool) : Option (Int × Nat) :=
  match pGoal, pS with
  | (cG, mG) :: _, (cS, mS) :: _ =>
    if mG == mS then
      match divRat cG cS with
      | some r => if !requirePos || r.1 > 0 then some r else none
      | none => none
    else none
  | _, _ => none

private def isQAtomExpr (e : Expr) : Bool :=
  !e.isAppOf ``ToN.qAdd && !e.isAppOf ``ToN.qSub && !e.isAppOf ``ToN.qMul &&
  !e.isAppOf ``ToN.qNeg && !e.isAppOf ``ToN.qSq && !e.isAppOf ``ToN.qDivPos &&
  !e.isConstOf ``ToN.qZero && !e.isConstOf ``ToN.qOne

private def extractQSubsts (extraFacts : Array (Expr × Expr)) : MetaM (Array (Expr × Expr × Expr)) := do
  let mut allFacts : Array (Expr × Expr) := #[]
  let lctx ← getLCtx
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      allFacts := allFacts.push (ldecl.toExpr, ldecl.type)
  for ef in extraFacts do
    allFacts := allFacts.push ef
  let mut constSubst : Array (Expr × Expr × Expr) := #[]
  let mut otherSubst : Array (Expr × Expr × Expr) := #[]
  let isSimpleRHS (e : Expr) : Bool :=
    e.isConstOf ``ToN.qZero || e.isConstOf ``ToN.qOne ||
    (e.isAppOfArity ``ToN.qOfPos 1 && e.appArg!.isConstOf ``ToN.posOne)
  let isReachable (arr : Array (Expr × Expr × Expr)) (start target : Expr) : Bool := Id.run do
    let mut cur := start
    for _ in [:arr.size] do
      if cur == target then return true
      match arr.find? (fun (lhs, _, _) => lhs == cur) with
      | some (_, rhs, _) => cur := rhs
      | none => return false
    return cur == target
  let pushAcyclic (arr : Array (Expr × Expr × Expr)) (a b pf : Expr) : Array (Expr × Expr × Expr) :=
    if a == b || arr.any (fun (a', b', _) => a' == a && b' == b) || isReachable arr b a then arr
    else arr.push (a, b, pf)
  for (pf, ty) in allFacts do
    let lt ← peelLawWrapper ty
    if lt.isAppOfArity ``ToN.qEq 2 then
      let args := lt.getAppArgs
      let a ← withTransparency .instances (whnf args[0]!)
      let b ← withTransparency .instances (whnf args[1]!)
      if isQAtomExpr a && !(← withTransparency .instances (isDefEq a b)) then
        if isSimpleRHS b then constSubst := pushAcyclic constSubst a b pf
        else if !isReachable (constSubst ++ otherSubst) b a then otherSubst := pushAcyclic otherSubst a b pf
      else if isQAtomExpr b && !(← withTransparency .instances (isDefEq a b)) then
        let pfS ← mkQEqSymmM pf
        if isSimpleRHS a then constSubst := pushAcyclic constSubst b a pfS
        else if !isReachable (constSubst ++ otherSubst) a b then otherSubst := pushAcyclic otherSubst b a pfS
    else if lt.isAppOfArity ``ToN.posEq 2 then
      let args := lt.getAppArgs
      let isAtomPos (e : Expr) : Bool :=
        !e.isAppOf ``ToN.posMul && !e.isAppOf ``ToN.posAdd && !e.isAppOf ``ToN.posDiv &&
        !e.isAppOf ``ToN.posInv && !e.isConstOf ``ToN.posOne
      let aW ← withTransparency .instances (whnf args[0]!)
      let bW ← withTransparency .instances (whnf args[1]!)
      let a := mkApp (mkConst ``ToN.qOfPos) aW
      let b := mkApp (mkConst ``ToN.qOfPos) bW
      if isAtomPos aW && !(← withTransparency .instances (isDefEq a b)) then
        let qh ← mkAppM ``ToN.qEq_of_posEq #[pf]
        if isSimpleRHS b then constSubst := pushAcyclic constSubst a b qh
        else if !isReachable (constSubst ++ otherSubst) b a then otherSubst := pushAcyclic otherSubst a b qh
    else if lt.isAppOfArity ``ToN.PEq 3 then
      let args := lt.getAppArgs
      if args[0]!.isConstOf ``ToN.N then
        let lhsN ← withTransparency .instances (whnf args[1]!)
        let rhsN ← withTransparency .instances (whnf args[2]!)
        let isAtomN (e : Expr) : Bool :=
          !e.isAppOf ``ToN.nAdd && !e.isAppOf ``ToN.nMul && !e.isAppOf ``ToN.N.succ &&
          !e.isConstOf ``ToN.N.zero
        let qa := mkApp (mkConst ``ToN.qOfN) lhsN
        let qb := mkApp (mkConst ``ToN.qOfN) rhsN
        if isAtomN lhsN && isAtomN rhsN && !(← withTransparency .instances (isDefEq qa qb)) then
          if !isReachable (constSubst ++ otherSubst) qb qa then
            let qh ← mkAppM ``ToN.qEq_of_peqN #[pf]
            otherSubst := pushAcyclic otherSubst qa qb qh
  return constSubst ++ otherSubst

-- ============================================================================
-- 3. Folder 2: Certified Positive-Cone Inequality Solver (`qLe` / `qLt`)
-- ============================================================================

private structure NonnegSlack where
  expr : Expr
  proof : Expr
  poly : QPoly
  normPf : Expr
  isStrict : Bool
  deriving Inhabited

private structure ScalarSlack where
  expr : Expr
  proof : Expr
  poly : QPoly
  normPf : Expr
  isStrict : Bool
  deriving Inhabited

private structure Tier2Recipe where
  cIdxs : List Nat
  bIdx : Nat
  poly : QPoly
  isStrict : Bool
  deriving Inhabited

private inductive SlackWitness where
  | single (idx : Nat) (coeff : Int × Nat)
  | sum2 (i j : Nat)
  | sum3 (i j k : Nat)
  | linComb (terms : List (Nat × (Int × Nat)))

private def ratLt (a b : Int × Nat) : Bool :=
  a.1 * (b.2 : Int) < b.1 * (a.2 : Int)

private def polyGetCoeff (p : QPoly) (m : QMono) : Int × Nat :=
  match p.find? (fun (_, m') => m' == m) with
  | some (c, _) => c
  | none => (0, 1)

private def sumWeightedPolys (polys : Array QPoly) (terms : List (Nat × (Int × Nat))) : QPoly :=
  terms.foldl (fun acc (idx, coeff) => pureAddPoly acc (pureScalePoly coeff polys[idx]!)) []

/-- Exact-rational Phase-I (+ Phase-II if `requireStrict`) Simplex via Bland's rule. -/
private def solveSimplexNonneg (slacks : Array QPoly) (strict : Array Bool)
    (pGoal : QPoly) (requireStrict : Bool) : Option (List (Nat × (Int × Nat))) := Id.run do
  let mut monos : Array QMono := #[]
  for (_, m) in pGoal do
    if !monos.contains m then monos := monos.push m
  for s in slacks do
    for (_, m) in s do
      if !monos.contains m then monos := monos.push m
  let m := monos.size
  let n := slacks.size
  if m == 0 || n == 0 || m > 128 || n > 160 then return none
  let cols := n + m
  let mut tab : Array (Array (Int × Nat)) := Array.replicate (m + 1) (Array.replicate (cols + 1) (0, 1))
  for r in [:m] do
    let mono := monos[r]!
    let bR := polyGetCoeff pGoal mono
    let flip := bR.1 < 0
    let mut row := Array.replicate (cols + 1) (0, 1)
    for j in [:n] do
      let a := polyGetCoeff slacks[j]! mono
      row := row.set! j (if flip then negRat a else a)
    row := row.set! (n + r) (1, 1)
    row := row.set! cols (if flip then negRat bR else bR)
    tab := tab.set! r row
  -- Objective row `m`: minimize sum of artificials `∑ a_r` (`-w = tab[m][cols]`)
  let mut obj := Array.replicate (cols + 1) (0, 1)
  for j in [:n] do
    let mut s : Int × Nat := (0, 1)
    for r in [:m] do
      s := addRat s tab[r]![j]!
    obj := obj.set! j (negRat s)
  let mut w0 : Int × Nat := (0, 1)
  for r in [:m] do
    w0 := addRat w0 tab[r]![cols]!
  obj := obj.set! cols (negRat w0)
  tab := tab.set! m obj
  let mut basis : Array Nat := Array.ofFn (fun (r : Fin m) => n + r.1)

  let doPivot (t : Array (Array (Int × Nat))) (b : Array Nat) (p q : Nat) :
      Array (Array (Int × Nat)) × Array Nat := Id.run do
    let pivVal := t[p]![q]!
    let mut t' := t
    let mut rowP := t'[p]!
    for k in [:cols + 1] do
      rowP := rowP.set! k ((divRat rowP[k]! pivVal).getD (0, 1))
    t' := t'.set! p rowP
    for r in [:m + 1] do
      if r != p then
        let factor := t'[r]![q]!
        if factor.1 != 0 then
          let mut rowR := t'[r]!
          for k in [:cols + 1] do
            rowR := rowR.set! k (subRat rowR[k]! (mulRat factor rowP[k]!))
          t' := t'.set! r rowR
    return (t', b.set! p q)

  -- Phase I pivots (Bland's rule, restricted to non-artificial columns `j < n`)
  for _ in [:256] do
    let mut enter? : Option Nat := none
    for j in [:n] do
      if tab[m]![j]!.1 < 0 then
        enter? := some j
        break
    let some q := enter? | break
    let mut leave? : Option (Nat × (Int × Nat) × Nat) := none
    for r in [:m] do
      let aRq := tab[r]![q]!
      if aRq.1 > 0 then
        if let some ratio := divRat tab[r]![cols]! aRq then
          let bVar := basis[r]!
          match leave? with
          | none => leave? := some (r, ratio, bVar)
          | some (_, bestRatio, bestBVar) =>
            if ratLt ratio bestRatio || (ratio == bestRatio && bVar < bestBVar) then
              leave? := some (r, ratio, bVar)
    let some (p, _, _) := leave? | return none
    let (tNext, bNext) := doPivot tab basis p q
    tab := tNext
    basis := bNext

  if tab[m]![cols]!.1 != 0 then return none

  let extractValid (t : Array (Array (Int × Nat))) (b : Array Nat) : Option (List (Nat × (Int × Nat))) := Id.run do
    let mut xs : Array (Int × Nat) := Array.replicate n (0, 1)
    for r in [:m] do
      let bv := b[r]!
      if bv < n then
        xs := xs.set! bv (addRat xs[bv]! t[r]![cols]!)
    let mut terms : List (Nat × (Int × Nat)) := []
    let mut hasStr := false
    for j in [:n] do
      let xj := xs[j]!
      if xj.1 < 0 then return none
      if xj.1 > 0 then
        terms := terms ++ [(j, xj)]
        if strict[j]! then hasStr := true
    if requireStrict && !hasStr then return none
    if sumWeightedPolys slacks terms == pGoal then return some terms
    return none

  if let some res := extractValid tab basis then
    return some res
  if !requireStrict then return none

  -- Phase II: drive out basic artificials (all at value 0) and maximize ∑_{strict[j]} x_j
  let mut activeRow := Array.replicate m true
  for r in [:m] do
    if basis[r]! >= n then
      let mut pivCol? : Option Nat := none
      for j in [:n] do
        if tab[r]![j]!.1 != 0 then
          pivCol? := some j
          break
      if let some j := pivCol? then
        let (tNext, bNext) := doPivot tab basis r j
        tab := tNext
        basis := bNext
      else
        activeRow := activeRow.set! r false

  let mut obj2 := Array.replicate (cols + 1) (0, 1)
  for j in [:n] do
    if strict[j]! then obj2 := obj2.set! j (-1, 1)
  for r in [:m] do
    if activeRow[r]! then
      let bv := basis[r]!
      if bv < n then
        let cB := obj2[bv]!
        if cB.1 != 0 then
          for k in [:cols + 1] do
            obj2 := obj2.set! k (subRat obj2[k]! (mulRat cB tab[r]![k]!))
  tab := tab.set! m obj2

  for _ in [:128] do
    if let some res := extractValid tab basis then
      return some res
    let mut enter? : Option Nat := none
    for j in [:n] do
      if tab[m]![j]!.1 < 0 then
        enter? := some j
        break
    let some q := enter? | break
    let mut leave? : Option (Nat × (Int × Nat) × Nat) := none
    for r in [:m] do
      if !activeRow[r]! then continue
      let aRq := tab[r]![q]!
      if aRq.1 > 0 then
        if let some ratio := divRat tab[r]![cols]! aRq then
          let bVar := basis[r]!
          match leave? with
          | none => leave? := some (r, ratio, bVar)
          | some (_, bestRatio, bestBVar) =>
            if ratLt ratio bestRatio || (ratio == bestRatio && bVar < bestBVar) then
              leave? := some (r, ratio, bVar)
    match leave? with
    | some (p, _, _) =>
      let (tNext, bNext) := doPivot tab basis p q
      tab := tNext
      basis := bNext
    | none =>
      let mut xs : Array (Int × Nat) := Array.replicate n (0, 1)
      xs := xs.set! q (1, 1)
      for r in [:m] do
        if activeRow[r]! then
          let bv := basis[r]!
          if bv < n then
            xs := xs.set! bv (subRat tab[r]![cols]! tab[r]![q]!)
      let mut terms : List (Nat × (Int × Nat)) := []
      let mut hasStr := false
      for j in [:n] do
        let xj := xs[j]!
        if xj.1 < 0 then return none
        if xj.1 > 0 then
          terms := terms ++ [(j, xj)]
          if strict[j]! then hasStr := true
      if (!requireStrict || hasStr) && sumWeightedPolys slacks terms == pGoal then
        return some terms
      return none

  extractValid tab basis

private def findConeWitness (slacks : Array QPoly) (strict : Array Bool)
    (pGoal : QPoly) (requireStrict : Bool) : Option SlackWitness := Id.run do
  for i in [:slacks.size] do
    if requireStrict && !strict[i]! then continue
    let s := slacks[i]!
    if s == pGoal then return some (.single i (1, 1))
    if let some r := findRatRatio pGoal s true then
      if pureScalePoly r s == pGoal then
        return some (.single i r)
  for i in [:slacks.size] do
    let s1 := slacks[i]!
    for j in [i:slacks.size] do
      if requireStrict && !strict[i]! && !strict[j]! then continue
      if pureAddPoly s1 slacks[j]! == pGoal then
        return some (.sum2 i j)
  let cap3 := min slacks.size 32
  for i in [:cap3] do
    let s1 := slacks[i]!
    for j in [i:cap3] do
      let s12 := pureAddPoly s1 slacks[j]!
      for k in [j:cap3] do
        if requireStrict && !strict[i]! && !strict[j]! && !strict[k]! then continue
        if pureAddPoly s12 slacks[k]! == pGoal then
          return some (.sum3 i j k)
  if let some terms := solveSimplexNonneg slacks strict pGoal requireStrict then
    return some (.linComb terms)
  return none

private def toNonnegPf (pf : Expr) (isStrict : Bool) : MetaM Expr :=
  if isStrict then mkAppM ``ToN.qNonneg_of_qPos #[pf] else return pf

private def collectTier1Slacks (atomsRef : IO.Ref (Array Expr)) (pGoal : QPoly)
    (subst : Array (Expr × Expr × Expr)) (extraFacts : Array (Expr × Expr) := #[]) :
    MetaM (Array NonnegSlack × Array (Expr × Expr × Bool) × Bool × Option Expr) := do
  let lctx ← getLCtx
  let mut nonnegScalars : Array (Expr × Expr × Bool) := #[]
  let mut posScalars : Array (Expr × Expr) := #[]
  let mut baseSlacks : Array (Expr × Expr × Bool) := #[]

  let atoms0 ← atomsRef.get
  let hasMulOrInv := pGoal.any (fun (_, m) => m.length >= 2) ||
                     atoms0.any (fun a => a.isAppOf ``ToN.qInvPos || a.isAppOf ``ToN.qOfPos || a.isAppOf ``ToN.qOfN)

  for (c, m) in pGoal do
    if c.1 > 0 then
      match m with
      | [i, j] =>
        if i == j then
          let aE := atoms0[i]!
          baseSlacks := baseSlacks.push (mkApp (mkConst ``ToN.qSq) aE, mkApp (mkConst ``ToN.qSq_nonneg) aE, false)
      | _ => pure ()

  let mut allFacts : Array (Expr × Expr) := #[]
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      allFacts := allFacts.push (ldecl.toExpr, ldecl.type)
  for ef in extraFacts do
    allFacts := allFacts.push ef

  for (fv, rawTy) in allFacts do
    let ltype ← peelLawWrapper rawTy
    if ltype.isAppOfArity ``ToN.qNonneg 1 then
      let c := ltype.appArg!
      nonnegScalars := nonnegScalars.push (c, fv, false)
      baseSlacks := baseSlacks.push (c, fv, false)
    else if ltype.isAppOfArity ``ToN.qPos 1 then
      let d := ltype.appArg!
      posScalars := posScalars.push (d, fv)
      nonnegScalars := nonnegScalars.push (d, fv, true)
      baseSlacks := baseSlacks.push (d, fv, true)
    else if ltype.isAppOfArity ``ToN.qLe 2 then
      let args := ltype.getAppArgs
      let a := args[0]!; let b := args[1]!
      if a.isConstOf ``ToN.qZero then
        nonnegScalars := nonnegScalars.push (b, fv, false)
        baseSlacks := baseSlacks.push (b, fv, false)
      else
        baseSlacks := baseSlacks.push (mkQSub b a, ← mkAppM ``ToN.qNonneg_sub_of_qLe #[fv], false)
    else if ltype.isAppOfArity ``ToN.qLt 2 then
      let args := ltype.getAppArgs
      let a := args[0]!; let b := args[1]!
      if a.isConstOf ``ToN.qZero then
        posScalars := posScalars.push (b, fv)
        nonnegScalars := nonnegScalars.push (b, fv, true)
        baseSlacks := baseSlacks.push (b, fv, true)
      else
        baseSlacks := baseSlacks.push (mkQSub b a, ← mkAppM ``ToN.qPos_sub_of_qLt #[fv], true)
    else if ltype.isAppOfArity ``ToN.qEq 2 then
      let args := ltype.getAppArgs
      let a := args[0]!; let b := args[1]!
      let h1 ← mkAppM ``ToN.qNonneg_sub_of_qLe #[← mkAppM ``ToN.qLe_of_eq #[fv]]
      let h2 ← mkAppM ``ToN.qNonneg_sub_of_qLe #[← mkAppM ``ToN.qLe_of_eq #[← mkQEqSymmM fv]]
      baseSlacks := baseSlacks.push (mkQSub b a, h1, false)
      baseSlacks := baseSlacks.push (mkQSub a b, h2, false)
    else if ltype.isAppOfArity ``ToN.posLe 2 then
      let args := ltype.getAppArgs
      let qa := mkApp (mkConst ``ToN.qOfPos) args[0]!
      let qb := mkApp (mkConst ``ToN.qOfPos) args[1]!
      let hLe ← mkAppM ``ToN.qLe_of_posLe #[fv]
      baseSlacks := baseSlacks.push (mkQSub qb qa, ← mkAppM ``ToN.qNonneg_sub_of_qLe #[hLe], false)
    else if ltype.isAppOfArity ``ToN.posEq 2 then
      let args := ltype.getAppArgs
      let qa := mkApp (mkConst ``ToN.qOfPos) args[0]!
      let qb := mkApp (mkConst ``ToN.qOfPos) args[1]!
      let qh ← mkAppM ``ToN.qEq_of_posEq #[fv]
      baseSlacks := baseSlacks.push (mkQSub qb qa, ← mkAppM ``ToN.qNonneg_sub_of_qLe #[← mkAppM ``ToN.qLe_of_eq #[qh]], false)
      baseSlacks := baseSlacks.push (mkQSub qa qb, ← mkAppM ``ToN.qNonneg_sub_of_qLe #[← mkAppM ``ToN.qLe_of_eq #[← mkQEqSymmM qh]], false)
    else if ltype.isAppOfArity ``ToN.nLe 2 then
      let args := ltype.getAppArgs
      let qa := mkApp (mkConst ``ToN.qOfN) args[0]!
      let qb := mkApp (mkConst ``ToN.qOfN) args[1]!
      let hLe ← mkAppM ``ToN.qLe_of_nLe #[fv]
      baseSlacks := baseSlacks.push (mkQSub qb qa, ← mkAppM ``ToN.qNonneg_sub_of_qLe #[hLe], false)
    else if ltype.isAppOfArity ``ToN.nLt 2 then
      let args := ltype.getAppArgs
      let qa := mkApp (mkConst ``ToN.qOfN) args[0]!
      let qb := mkApp (mkConst ``ToN.qOfN) args[1]!
      let hLt ← mkAppM ``ToN.qLt_of_nLt #[fv]
      baseSlacks := baseSlacks.push (mkQSub qb qa, ← mkAppM ``ToN.qPos_sub_of_qLt #[hLt], true)
    if ltype.isConstOf ``ToN.PosQ then
      let qPosE := mkApp (mkConst ``ToN.qOfPos) fv
      let qPosPf := mkApp (mkConst ``ToN.qPos_ofPos) fv
      let qInvE := mkApp (mkConst ``ToN.qInvPos) fv
      let qInvPf := mkApp (mkConst ``ToN.qPos_ofPos) (mkApp (mkConst ``ToN.posInv) fv)
      nonnegScalars := nonnegScalars.push (qPosE, qPosPf, true)
      nonnegScalars := nonnegScalars.push (qInvE, qInvPf, true)
      baseSlacks := baseSlacks.push (qPosE, qPosPf, true)
      baseSlacks := baseSlacks.push (qInvE, qInvPf, true)
    else if ltype.isConstOf ``ToN.N then
      let qNE := mkApp (mkConst ``ToN.qOfN) fv
      let qNPf := mkApp (mkConst ``ToN.qNonneg_ofN) fv
      baseSlacks := baseSlacks.push (qNE, qNPf, false)

  for aE in atoms0 do
    if aE.isAppOfArity ``ToN.qOfN 1 then
      baseSlacks := baseSlacks.push (aE, mkApp (mkConst ``ToN.qNonneg_ofN) aE.appArg!, false)
    else if aE.isAppOfArity ``ToN.qOfPos 1 then
      let qPosPf := mkApp (mkConst ``ToN.qPos_ofPos) aE.appArg!
      baseSlacks := baseSlacks.push (aE, qPosPf, true)
      if hasMulOrInv then
        nonnegScalars := nonnegScalars.push (aE, qPosPf, true)

  for (fv, rawTy) in allFacts do
    let ltype ← peelLawWrapper rawTy
    if ltype.isAppOfArity ``ToN.qLe 2 then
      let args := ltype.getAppArgs
      let aW ← withTransparency .instances (whnf args[0]!)
      let bW ← withTransparency .instances (whnf args[1]!)
      if aW.isAppOfArity ``ToN.qMul 2 && bW.isAppOfArity ``ToN.qMul 2 then
        let aArgs := aW.getAppArgs; let bArgs := bW.getAppArgs
        for (d, hd) in posScalars do
          if (← withTransparency .instances (isDefEq aArgs[0]! d)) &&
             (← withTransparency .instances (isDefEq bArgs[0]! d)) then
            let hCanc ← mkAppM ``ToN.qLe_mul_pos_cancel_left #[hd, fv]
            baseSlacks := baseSlacks.push (mkQSub bArgs[1]! aArgs[1]!, ← mkAppM ``ToN.qNonneg_sub_of_qLe #[hCanc], false)

  let mut pool : Array NonnegSlack := #[]
  let mut contra? : Option Expr := none
  for (sE, sPf, isSt) in baseSlacks do
    let sE ← zetaReduce sE
    let (p, pf) ← normQExpr atomsRef sE subst
    if p.isEmpty then
      if isSt && contra?.isNone then
        let hPosZ ← mkAppM ``ToN.qPos_of_eq #[pf, sPf]
        contra? := some (mkApp2 (mkConst ``ToN.qLt_irrefl) (mkConst ``ToN.qZero) hPosZ)
    else
      let mut dup := false
      for idx in [:pool.size] do
        if pool[idx]!.poly == p then
          if isSt && !pool[idx]!.isStrict then
            pool := pool.set! idx ⟨sE, sPf, p, pf, true⟩
          dup := true
          break
      if !dup then
        pool := pool.push ⟨sE, sPf, p, pf, isSt⟩

  return (pool, nonnegScalars, hasMulOrInv, contra?)

private def normalizeScalars (atomsRef : IO.Ref (Array Expr))
    (rawScalars : Array (Expr × Expr × Bool)) (subst : Array (Expr × Expr × Expr)) :
    MetaM (Array ScalarSlack) := do
  let mut out : Array ScalarSlack := #[]
  for (cE, hc, cPos) in rawScalars do
    let cE ← zetaReduce cE
    let (p, pf) ← normQExpr atomsRef cE subst
    if !p.isEmpty then
      let mut dup := false
      for idx in [:out.size] do
        if out[idx]!.poly == p then
          if cPos && !out[idx]!.isStrict then
            out := out.set! idx ⟨cE, hc, p, pf, true⟩
          dup := true
          break
      if !dup then
        out := out.push ⟨cE, hc, p, pf, cPos⟩
  return out

private def materializeTier2 (atoms : Array Expr) (basePool : Array NonnegSlack)
    (scalarPool : Array ScalarSlack) (recipe : Tier2Recipe) : MetaM NonnegSlack := do
  let base := basePool[recipe.bIdx]!
  let mut curExpr := base.expr
  let mut curPf := base.proof
  let mut curStrict := base.isStrict
  let mut curPoly := base.poly
  let mut curNormPf := base.normPf
  for cIdx in recipe.cIdxs do
    let c := scalarPool[cIdx]!
    let nextExpr := mkQMul c.expr curExpr
    let (nextPf, nextStrict) ←
      if c.isStrict && curStrict then
        pure (← mkAppM ``ToN.qPos_mul_pos #[c.proof, curPf], true)
      else
        pure (← mkAppM ``ToN.qMul_nonneg_both #[← toNonnegPf c.proof c.isStrict, ← toNonnegPf curPf curStrict], false)
    let (pProd, pfProd) ← certMulPoly atoms c.poly curPoly
    let cPE := polyToExpr atoms c.poly
    let curPE := polyToExpr atoms curPoly
    let nextPE := polyToExpr atoms pProd
    let pfCongr := mkQMulCongr c.expr cPE curExpr curPE c.normPf curNormPf
    let nextNormPf := mkQEqTrans nextExpr (mkQMul cPE curPE) nextPE pfCongr pfProd
    curExpr := nextExpr
    curPf := nextPf
    curStrict := nextStrict
    curPoly := pProd
    curNormPf := nextNormPf
  return ⟨curExpr, curPf, curPoly, curNormPf, curStrict⟩

private def reconstructConeProof (atoms : Array Expr) (basePool : Array NonnegSlack)
    (scalarPool : Array ScalarSlack) (recipes : Array Tier2Recipe)
    (witness : SlackWitness) (requireStrict : Bool) : MetaM (Expr × Expr × QPoly × Expr) := do
  let getSlack (idx : Nat) : MetaM NonnegSlack := do
    if idx < basePool.size then return basePool[idx]!
    return ← materializeTier2 atoms basePool scalarPool recipes[idx - basePool.size]!
  let buildTerm (idx : Nat) (r : Int × Nat) : MetaM (Expr × Expr × Bool × QPoly × Expr) := do
    let s ← getSlack idx
    if r == (1, 1) then
      return (s.expr, s.proof, s.isStrict, s.poly, s.normPf)
    let rE := mkQMul (ratToQExpr r) (mkConst ``ToN.qOne)
    let (pScaled, pfScaled) ← certMulTermPoly atoms r [] s.poly
    let sPE := polyToExpr atoms s.poly
    let pSE := polyToExpr atoms pScaled
    let tExpr := mkQMul rE s.expr
    let pfCongr := mkQMulCongr rE rE s.expr sPE (mkQEqRefl rE) s.normPf
    let normS := mkQEqTrans tExpr (mkQMul rE sPE) pSE pfCongr pfScaled
    if s.isStrict then
      let hDec ← mkClosedPEq (mkApp2 (mkConst ``ToN.qLeDec) rE (mkConst ``ToN.qZero)) (mkConst ``Bool.false)
      let hrPos := mkApp2 (mkConst ``ToN.qPos_of_dec) rE hDec
      let sPf ← mkAppM ``ToN.qPos_mul_pos #[hrPos, s.proof]
      return (tExpr, sPf, true, pScaled, normS)
    else
      let hDec ← mkClosedPEq (mkApp2 (mkConst ``ToN.qLeDec) (mkConst ``ToN.qZero) rE) (mkConst ``Bool.true)
      let hrNn := mkApp3 (mkConst ``ToN.qLe_of_dec) (mkConst ``ToN.qZero) rE hDec
      let sPf ← mkAppM ``ToN.qMul_nonneg_both #[hrNn, s.proof]
      return (tExpr, sPf, false, pScaled, normS)
  let rawTerms : List (Nat × (Int × Nat)) := match witness with
    | .single idx coeff => [(idx, coeff)]
    | .sum2 i j => [(i, (1, 1)), (j, (1, 1))]
    | .sum3 i j k => [(i, (1, 1)), (j, (1, 1)), (k, (1, 1))]
    | .linComb ts => ts
  let mut matTerms : Array (Expr × Expr × Bool × QPoly × Expr) := #[]
  for (idx, r) in rawTerms do
    matTerms := matTerms.push (← buildTerm idx r)
  if requireStrict then
    if let some sIdx := matTerms.findIdx? (fun (_, _, isSt, _, _) => isSt) then
      if sIdx > 0 then
        let first := matTerms[sIdx]!
        matTerms := matTerms.eraseIdx! sIdx
        matTerms := #[first] ++ matTerms
  let (expr0, pf0, isSt0, p0, norm0) := matTerms[0]!
  let mut curExpr := expr0
  let mut curPf ← if requireStrict then pure pf0 else toNonnegPf pf0 isSt0
  let curIsStrict := isSt0
  let mut curPoly := p0
  let mut curNorm := norm0
  for idx in [1:matTerms.size] do
    let (exprI, pfI, stI, pI, normI) := matTerms[idx]!
    let nnI ← toNonnegPf pfI stI
    let nextPf ←
      if requireStrict && curIsStrict then
        mkAppM ``ToN.qPos_add_nonneg #[curPf, nnI]
      else
        mkAppM ``ToN.qAdd_nonneg #[curPf, nnI]
    let (pSum, pfAdd) ← certAddPoly atoms curPoly pI
    let cPE := polyToExpr atoms curPoly; let iPE := polyToExpr atoms pI; let sPE := polyToExpr atoms pSum
    let nextExpr := mkQAdd curExpr exprI
    let pfCongr := mkQAddCongr curExpr cPE exprI iPE curNorm normI
    curNorm := mkQEqTrans nextExpr (mkQAdd cPE iPE) sPE pfCongr pfAdd
    curExpr := nextExpr
    curPf := nextPf
    curPoly := pSum
  return (curExpr, curPf, curPoly, curNorm)

private def tryConeWithRecipes (atoms : Array Expr) (basePool : Array NonnegSlack)
    (scalarPool : Array ScalarSlack) (recipes : Array Tier2Recipe)
    (pGoal : QPoly) (requireStrict : Bool) : MetaM (Option (Expr × Expr)) := do
  let polys := basePool.map (·.poly) ++ recipes.map (·.poly)
  let strict := basePool.map (·.isStrict) ++ recipes.map (·.isStrict)
  let some witness := findConeWitness polys strict pGoal requireStrict | return none
  let (_, sPf, pSum, normS) ← reconstructConeProof atoms basePool scalarPool recipes witness requireStrict
  if pSum != pGoal then return none
  return some (sPf, normS)

mutual

private partial def solveQPolyCone (mvarId : MVarId) (lhs rhs : Expr) (requireStrict : Bool)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  if lhs.hasMVar || rhs.hasMVar then return false
  try
    let lhs ← zetaReduce lhs
    let rhs ← zetaReduce rhs
    let env ← getEnv
    let mut subst ← extractQSubsts extraFacts
    if exprMayContainConst env ``ToN.qPosPart 2 lhs then
      subst ← collectPosPartSubsts lhs extraFacts subst
    if exprMayContainConst env ``ToN.qPosPart 2 rhs then
      subst ← collectPosPartSubsts rhs extraFacts subst
    let atomsRef ← IO.mkRef (#[] : Array Expr)
    let goalSlack := mkQSub rhs lhs
    let (pGoal, pfGoal) ← normQExpr atomsRef goalSlack subst
    let pGoalE := polyToExpr (← atomsRef.get) pGoal

    if !requireStrict && pGoal.isEmpty then
      let pfNonneg ← mkAppM ``ToN.qNonneg_of_eq #[mkQEqSymm goalSlack pGoalE pfGoal, mkApp (mkConst ``ToN.qLe_refl) (mkConst ``ToN.qZero)]
      mvarId.assign (← mkAppM ``ToN.qLe_of_qNonneg_sub #[pfNonneg])
      return true
    match pGoal with
    | [(c, [])] =>
      if requireStrict && c.1 > 0 then
        let cE := mkQMul (ratToQExpr c) (mkConst ``ToN.qOne)
        let hDec ← mkClosedPEq (mkApp2 (mkConst ``ToN.qLeDec) cE (mkConst ``ToN.qZero)) (mkConst ``Bool.false)
        let hPos := mkApp2 (mkConst ``ToN.qPos_of_dec) cE hDec
        let pfGoalPos ← mkAppM ``ToN.qPos_of_eq #[mkQEqSymm goalSlack pGoalE pfGoal, hPos]
        mvarId.assign (← mkAppM ``ToN.qLt_of_qPos_sub #[pfGoalPos])
        return true
      else if !requireStrict && c.1 >= 0 then
        let cE := mkQMul (ratToQExpr c) (mkConst ``ToN.qOne)
        let hDec ← mkClosedPEq (mkApp2 (mkConst ``ToN.qLeDec) (mkConst ``ToN.qZero) cE) (mkConst ``Bool.true)
        let hC := mkApp3 (mkConst ``ToN.qLe_of_dec) (mkConst ``ToN.qZero) cE hDec
        let pfNonneg ← mkAppM ``ToN.qNonneg_of_eq #[mkQEqSymm goalSlack pGoalE pfGoal, hC]
        mvarId.assign (← mkAppM ``ToN.qLe_of_qNonneg_sub #[pfNonneg])
        return true
    | _ => pure ()

    let (basePool, rawScalars, hasMulOrInv, contra?) ← collectTier1Slacks atomsRef pGoal subst extraFacts
    if let some hFalse := contra? then
      let target ← instantiateMVars (← mvarId.getType)
      mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target hFalse)
      return true

    let closeWith (sPf normS : Expr) (atoms : Array Expr) : MetaM Bool := do
      let pGoalE' := polyToExpr atoms pGoal
      let pfEq := mkQEqTrans (polyToExpr atoms pGoal) goalSlack (polyToExpr atoms pGoal)
                    (mkQEqRefl pGoalE') (mkQEqSymm goalSlack pGoalE' pfGoal)
      -- Wait: normS : qEq sumExpr pGoalE', pfGoal : qEq goalSlack pGoalE'
      -- Wait: use `pfGoal` endpoints directly!
      let _ := pfEq
      let pfEqGoal ← mkQEqTransM normS (mkQEqSymm goalSlack pGoalE' pfGoal)
      if requireStrict then
        let pfGoalPos ← mkAppM ``ToN.qPos_of_eq #[pfEqGoal, sPf]
        mvarId.assign (← mkAppM ``ToN.qLt_of_qPos_sub #[pfGoalPos])
      else
        let pfGoalNn ← mkAppM ``ToN.qNonneg_of_eq #[pfEqGoal, sPf]
        mvarId.assign (← mkAppM ``ToN.qLe_of_qNonneg_sub #[pfGoalNn])
      return true

    let atoms1 ← atomsRef.get
    if let some (sPf, normS) ← tryConeWithRecipes atoms1 basePool #[] #[] pGoal requireStrict then
      return ← closeWith sPf normS atoms1

    if !hasMulOrInv || basePool.isEmpty then return false
    let scalarPool ← normalizeScalars atomsRef rawScalars subst
    if scalarPool.isEmpty then return false
    let atoms2 ← atomsRef.get
    let cancelPairs ← computeCancelPairs atoms2

    let pushUniqueRecipe (seen : Std.HashSet QPoly) (arr : Array Tier2Recipe) (rec : Tier2Recipe) :
        Std.HashSet QPoly × Array Tier2Recipe :=
      if rec.poly.isEmpty || seen.contains rec.poly then (seen, arr)
      else (seen.insert rec.poly, arr.push rec)

    let mut seen : Std.HashSet QPoly := {}
    for b in basePool do
      seen := seen.insert b.poly

    -- Tier 2a: 1 scalar × base (pure QPoly)
    let mut tier2a : Array Tier2Recipe := #[]
    for cIdx in [:scalarPool.size] do
      let c := scalarPool[cIdx]!
      for bIdx in [:basePool.size] do
        let b := basePool[bIdx]!
        let prod := pureMulPoly cancelPairs c.poly b.poly
        let (s', a') := pushUniqueRecipe seen tier2a ⟨[cIdx], bIdx, prod, c.isStrict && b.isStrict⟩
        seen := s'; tier2a := a'

    if let some (sPf, normS) ← tryConeWithRecipes atoms2 basePool scalarPool tier2a pGoal requireStrict then
      return ← closeWith sPf normS atoms2

    -- Tier 2b: 2 scalars × base (pure QPoly)
    if scalarPool.size <= 8 then
      let mut tier2b : Array Tier2Recipe := tier2a
      let mut prod2List : Array (List Nat × QPoly × Bool) := #[]
      for i in [:scalarPool.size] do
        let c1 := scalarPool[i]!
        for j in [i:scalarPool.size] do
          let c2 := scalarPool[j]!
          let c12 := pureMulPoly cancelPairs c1.poly c2.poly
          match c12 with
          | [(_, [])] => pure ()
          | [] => pure ()
          | _ =>
            prod2List := prod2List.push ([i, j], c12, c1.isStrict && c2.isStrict)
            for bIdx in [:basePool.size] do
              let b := basePool[bIdx]!
              let prod := pureMulPoly cancelPairs c12 b.poly
              let (s', a') := pushUniqueRecipe seen tier2b ⟨[i, j], bIdx, prod, c1.isStrict && c2.isStrict && b.isStrict⟩
              seen := s'; tier2b := a'
      if let some (sPf, normS) ← tryConeWithRecipes atoms2 basePool scalarPool tier2b pGoal requireStrict then
        return ← closeWith sPf normS atoms2

      -- Tier 2c: 3 scalars × base (e.g. `A * nu⁻¹ * z⁻¹ * (z - nu)` for `PrimeSums`)
      let mut tier2c : Array Tier2Recipe := tier2b
      for (ijIdxs, c12, st12) in prod2List do
        let jLast := ijIdxs.getLast!
        for k in [jLast:scalarPool.size] do
          let c3 := scalarPool[k]!
          let c123 := pureMulPoly cancelPairs c12 c3.poly
          match c123 with
          | [(_, [])] => pure ()
          | [] => pure ()
          | _ =>
            for bIdx in [:basePool.size] do
              let b := basePool[bIdx]!
              let prod := pureMulPoly cancelPairs c123 b.poly
              let (s', a') := pushUniqueRecipe seen tier2c ⟨ijIdxs ++ [k], bIdx, prod, st12 && c3.isStrict && b.isStrict⟩
              seen := s'; tier2c := a'
      if let some (sPf, normS) ← tryConeWithRecipes atoms2 basePool scalarPool tier2c pGoal requireStrict then
        return ← closeWith sPf normS atoms2

    return false
  catch _ => return false

partial def solveQPolyLe (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool :=
  solveQPolyCone mvarId lhs rhs false extraFacts

/-- Augment `subst` with any `qPosPart x` subterms inside `lhs`/`rhs` whose sign (`x ≥ 0` or `x ≤ 0`)
    is immediately certified by `solveQPolyLe`! Strictly gated on syntactic/1-step `qPosPart` presence. -/
private partial def collectPosPartSubsts (e : Expr) (extraFacts : Array (Expr × Expr))
    (acc : Array (Expr × Expr × Expr)) : MetaM (Array (Expr × Expr × Expr)) := do
  let e ← instantiateMVars e
  let env ← getEnv
  if !exprMayContainConst env ``ToN.qPosPart 2 e then return acc
  let mut out := acc
  match e with
  | .app f a =>
    out ← collectPosPartSubsts f extraFacts out
    out ← collectPosPartSubsts a extraFacts out
  | .proj _ _ s =>
    out ← collectPosPartSubsts s extraFacts out
  | _ => pure ()
  if e.isAppOfArity ``ToN.qPosPart 1 then
    let x := e.appArg!
    let mut ex := extraFacts
    for (aE, bE, pfAB) in out do
      ex := ex.push (pfAB, mkApp2 (mkConst ``ToN.qEq) aE bE)
    let mPos ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qLe) (mkConst ``ToN.qZero) x)
    if ← solveQPolyLe mPos.mvarId! (mkConst ``ToN.qZero) x ex then
      let pfPos ← instantiateMVars mPos
      out := out.push (e, x, ← mkAppM ``ToN.qPosPart_eq_self #[pfPos])
      return out
    let mNeg ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qLe) x (mkConst ``ToN.qZero))
    if ← solveQPolyLe mNeg.mvarId! x (mkConst ``ToN.qZero) ex then
      let pfNeg ← instantiateMVars mNeg
      out := out.push (e, mkConst ``ToN.qZero, ← mkAppM ``ToN.qPosPart_eq_zero #[pfNeg])
      return out
  if !e.isFVar && !e.isAppOf ``ToN.qAdd && !e.isAppOf ``ToN.qSub && !e.isAppOf ``ToN.qMul &&
     !e.isAppOf ``ToN.qNeg && !e.isAppOf ``ToN.qOfPos && !e.isAppOf ``ToN.qInvPos && !e.isAppOf ``ToN.Q.mk then
    if let some fnName := e.getAppFn.constName? then
      let shouldUnfold := match env.find? fnName with
        | some (.defnInfo info) => exprMayContainConst env ``ToN.qPosPart 1 info.value
        | _ => false
      if shouldUnfold then
        if let some eU ← unfoldDefinition? e then
          if eU != e && !eU.isAppOf ``ToN.Q.mk then
            return ← collectPosPartSubsts eU extraFacts out
  return out

end

def solveQPolyLt (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool :=
  solveQPolyCone mvarId lhs rhs true extraFacts

/-- Exact-rational Gauss-Jordan solver for `Z x = pGoal` (`x ∈ ℚⁿ` unconstrained in sign). -/
private def solveGaussEq (zeros : Array QPoly) (pGoal : QPoly) : Option (List (Nat × (Int × Nat))) := Id.run do
  let mut monos : Array QMono := #[]
  for (_, m) in pGoal do
    if !monos.contains m then monos := monos.push m
  for z in zeros do
    for (_, m) in z do
      if !monos.contains m then monos := monos.push m
  let m := monos.size
  let n := zeros.size
  if m == 0 || n == 0 || m > 48 || n > 64 then return none
  let mut mat : Array (Array (Int × Nat)) := Array.replicate m (Array.replicate (n + 1) (0, 1))
  for r in [:m] do
    let mono := monos[r]!
    let mut row := Array.replicate (n + 1) (0, 1)
    for j in [:n] do
      row := row.set! j (polyGetCoeff zeros[j]! mono)
    row := row.set! n (polyGetCoeff pGoal mono)
    mat := mat.set! r row

  let mut pivRow := 0
  let mut pivCols : Array (Nat × Nat) := #[]
  for col in [:n] do
    if pivRow >= m then break
    let mut found? : Option Nat := none
    for r in [pivRow:m] do
      if mat[r]![col]!.1 != 0 then
        found? := some r
        break
    let some rFound := found? | continue
    if rFound != pivRow then
      let tmp := mat[pivRow]!
      mat := mat.set! pivRow mat[rFound]!
      mat := mat.set! rFound tmp
    let pivVal := mat[pivRow]![col]!
    let mut rowP := mat[pivRow]!
    for k in [:n + 1] do
      rowP := rowP.set! k ((divRat rowP[k]! pivVal).getD (0, 1))
    mat := mat.set! pivRow rowP
    for r in [:m] do
      if r != pivRow then
        let factor := mat[r]![col]!
        if factor.1 != 0 then
          let mut rowR := mat[r]!
          for k in [:n + 1] do
            rowR := rowR.set! k (subRat rowR[k]! (mulRat factor rowP[k]!))
          mat := mat.set! r rowR
    pivCols := pivCols.push (pivRow, col)
    pivRow := pivRow + 1

  for r in [pivRow:m] do
    if mat[r]![n]!.1 != 0 then return none
  let mut terms : List (Nat × (Int × Nat)) := []
  for (r, col) in pivCols do
    let c := mat[r]![n]!
    if c.1 != 0 then
      terms := terms ++ [(col, c)]
  if terms.isEmpty then return none
  if sumWeightedPolys zeros terms == pGoal then return some terms
  return none

private def findEqWitness (zeros : Array QPoly) (pGoal : QPoly) :
    Option (List (Nat × (Int × Nat))) := Id.run do
  for i in [:zeros.size] do
    let z := zeros[i]!
    if z == pGoal then return some [(i, (1, 1))]
    if let some r := findRatRatio pGoal z false then
      if pureScalePoly r z == pGoal then return some [(i, r)]
  for i in [:zeros.size] do
    let z1 := zeros[i]!
    for j in [i:zeros.size] do
      let z2 := zeros[j]!
      if pureAddPoly z1 z2 == pGoal then
        return some (if i == j then [(i, (2, 1))] else [(i, (1, 1)), (j, (1, 1))])
      if i != j && pureSubPoly z1 z2 == pGoal then
        return some [(i, (1, 1)), (j, (-1, 1))]
      if i != j && pureSubPoly z2 z1 == pGoal then
        return some [(j, (1, 1)), (i, (-1, 1))]
  solveGaussEq zeros pGoal

def solveQPolyEq (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  if lhs.hasMVar || rhs.hasMVar then return false
  try
    let lhs ← zetaReduce lhs
    let rhs ← zetaReduce rhs
    let atomsRef1 ← IO.mkRef (#[] : Array Expr)
    let (p1, pf1) ← normQExpr atomsRef1 lhs
    let (p2, pf2) ← normQExpr atomsRef1 rhs
    if p1 == p2 then
      let atoms1 ← atomsRef1.get
      let pE := polyToExpr atoms1 p1
      mvarId.assign (mkQEqTrans lhs pE rhs pf1 (mkQEqSymm rhs pE pf2))
      return true
    let env ← getEnv
    let mut subst ← extractQSubsts extraFacts
    if exprMayContainConst env ``ToN.qPosPart 2 lhs then
      subst ← collectPosPartSubsts lhs extraFacts subst
    if exprMayContainConst env ``ToN.qPosPart 2 rhs then
      subst ← collectPosPartSubsts rhs extraFacts subst
    let (activeAtomsRef, pL, pfL, pR, pfR) ←
      if !subst.isEmpty then
        let atomsRef2 ← IO.mkRef (#[] : Array Expr)
        let (p1s, pf1s) ← normQExpr atomsRef2 lhs subst
        let (p2s, pf2s) ← normQExpr atomsRef2 rhs subst
        if p1s == p2s then
          let atoms2 ← atomsRef2.get
          let pE := polyToExpr atoms2 p1s
          mvarId.assign (mkQEqTrans lhs pE rhs pf1s (mkQEqSymm rhs pE pf2s))
          return true
        pure (atomsRef2, p1s, pf1s, p2s, pf2s)
      else
        pure (atomsRef1, p1, pf1, p2, pf2)

    -- Compute `qSub rhs lhs = pGoal` directly from `(pR, pfR)` and `(pL, pfL)` (no 3rd `normQExpr`!)
    let atomsG ← activeAtomsRef.get
    let (pLn, pfLn) ← certNegPoly atomsG pL
    let (pGoal, pfAdd) ← certAddPoly atomsG pR pLn
    let pLE := polyToExpr atomsG pL; let pRE := polyToExpr atomsG pR
    let pLnE := polyToExpr atomsG pLn; let pGoalE := polyToExpr atomsG pGoal
    let goalDiff := mkQSub rhs lhs
    let pfNegL := mkQEqTrans (mkQNeg lhs) (mkQNeg pLE) pLnE (mkQNegCongr lhs pLE pfL) pfLn
    let pfGoal := mkQEqTrans goalDiff (mkQAdd pRE pLnE) pGoalE
                    (mkQAddCongr rhs pRE (mkQNeg lhs) pLnE pfR pfNegL) pfAdd
    if pGoal.isEmpty then
      mvarId.assign (← mkAppM ``ToN.qEq_of_sub_eq_zero #[pfGoal])
      return true

    let mut allFacts : Array (Expr × Expr) := #[]
    let lctx ← getLCtx
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then allFacts := allFacts.push (ldecl.toExpr, ldecl.type)
    for ef in extraFacts do allFacts := allFacts.push ef
    let mut zeroPool : Array (Expr × Expr × QPoly × Expr) := #[]
    let addZero (zE zPf : Expr) (pool : Array (Expr × Expr × QPoly × Expr)) :
        MetaM (Array (Expr × Expr × QPoly × Expr)) := do
      let (pZ, pfZ) ← normQExpr activeAtomsRef zE subst
      if pZ.isEmpty then return pool
      return pool.push (zE, zPf, pZ, pfZ)
    for (fv, rawTy) in allFacts do
      let lt ← peelLawWrapper rawTy
      if lt.isAppOfArity ``ToN.qEq 2 then
        let args := lt.getAppArgs
        zeroPool ← addZero (mkQSub args[1]! args[0]!) (← mkAppM ``ToN.qSub_eq_zero_of_qEq #[fv]) zeroPool
      else if lt.isAppOfArity ``ToN.posEq 2 then
        let args := lt.getAppArgs
        let qh ← mkAppM ``ToN.qEq_of_posEq #[fv]
        let qa := mkApp (mkConst ``ToN.qOfPos) args[0]!; let qb := mkApp (mkConst ``ToN.qOfPos) args[1]!
        zeroPool ← addZero (mkQSub qb qa) (← mkAppM ``ToN.qSub_eq_zero_of_qEq #[qh]) zeroPool
      else if lt.isAppOfArity ``ToN.PEq 3 && lt.getAppArgs[0]!.isConstOf ``ToN.N then
        let args := lt.getAppArgs
        let qh ← mkAppM ``ToN.qEq_of_peqN #[fv]
        let qa := mkApp (mkConst ``ToN.qOfN) args[1]!; let qb := mkApp (mkConst ``ToN.qOfN) args[2]!
        zeroPool ← addZero (mkQSub qb qa) (← mkAppM ``ToN.qSub_eq_zero_of_qEq #[qh]) zeroPool
    if zeroPool.isEmpty then return false

    let atoms ← activeAtomsRef.get
    let zeros := zeroPool.map (fun (_, _, pZ, _) => pZ)
    let some terms := findEqWitness zeros pGoal | return false

    let buildZeroTerm (idx : Nat) (r : Int × Nat) : MetaM (Expr × Expr × QPoly × Expr) := do
      let (zE, zPf, pZ, normZ) := zeroPool[idx]!
      if r == (1, 1) then return (zE, zPf, pZ, normZ)
      let rE := mkQMul (ratToQExpr r) (mkConst ``ToN.qOne)
      let zScaledE := mkQMul rE zE
      let zScaledPf := mkApp3 (mkConst ``ToN.qEq_mul_zero_right) rE zE zPf
      let (pScaled, pfScaled) ← certMulTermPoly atoms r [] pZ
      let zPE := polyToExpr atoms pZ; let pSE := polyToExpr atoms pScaled
      let normScaled := mkQEqTrans zScaledE (mkQMul rE zPE) pSE
                          (mkQMulCongr rE rE zE zPE (mkQEqRefl rE) normZ) pfScaled
      return (zScaledE, zScaledPf, pScaled, normScaled)

    let (e0, pf0, p0, norm0) ← buildZeroTerm terms[0]!.1 terms[0]!.2
    let mut curE := e0
    let mut curPf := pf0
    let mut curPoly := p0
    let mut curNorm := norm0
    for (idx, r) in terms.drop 1 do
      let (eI, pfI, pI, normI) ← buildZeroTerm idx r
      let nextPf ← mkAppM ``ToN.qEq_add_zero_zero #[curPf, pfI]
      let (pSum, pfAdd) ← certAddPoly atoms curPoly pI
      let cPE := polyToExpr atoms curPoly; let iPE := polyToExpr atoms pI; let sPE := polyToExpr atoms pSum
      let nextE := mkQAdd curE eI
      let pfCongr := mkQAddCongr curE cPE eI iPE curNorm normI
      curNorm := mkQEqTrans nextE (mkQAdd cPE iPE) sPE pfCongr pfAdd
      curE := nextE
      curPf := nextPf
      curPoly := pSum
    if curPoly != pGoal then return false
    let pGoalE' := polyToExpr atoms pGoal
    let pfGoalZero := mkQEqTrans goalDiff pGoalE' (mkConst ``ToN.qZero)
                        pfGoal (mkQEqTrans pGoalE' curE (mkConst ``ToN.qZero)
                          (mkQEqSymm curE pGoalE' curNorm) curPf)
    mvarId.assign (← mkAppM ``ToN.qEq_of_sub_eq_zero #[pfGoalZero])
    return true
  catch _ => return false

-- ============================================================================
-- 4. Folder 3: `PosQ` & `N` Routing Directly Through the Single `Q` Balance Sheet
-- ============================================================================

def solvePosQEq (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  if lhs.hasMVar || rhs.hasMVar then return false
  let qa := mkApp (mkConst ``ToN.qOfPos) lhs
  let qb := mkApp (mkConst ``ToN.qOfPos) rhs
  let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qEq) qa qb)
  if ← solveQPolyEq mSub.mvarId! qa qb extraFacts then
    mvarId.assign (← mkAppM ``ToN.posEq_of_qEq #[← instantiateMVars mSub])
    return true
  return false

def solvePosQLe (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  if lhs.hasMVar || rhs.hasMVar then return false
  let qa := mkApp (mkConst ``ToN.qOfPos) lhs
  let qb := mkApp (mkConst ``ToN.qOfPos) rhs
  let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qLe) qa qb)
  if ← solveQPolyLe mSub.mvarId! qa qb extraFacts then
    mvarId.assign (← mkAppM ``ToN.posLe_of_qLe #[← instantiateMVars mSub])
    return true
  return false

def solveNEq (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  if lhs.hasMVar || rhs.hasMVar then return false
  let qa := mkApp (mkConst ``ToN.qOfN) lhs
  let qb := mkApp (mkConst ``ToN.qOfN) rhs
  let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qEq) qa qb)
  if ← solveQPolyEq mSub.mvarId! qa qb extraFacts then
    mvarId.assign (← mkAppM ``ToN.qOfN_inj #[← instantiateMVars mSub])
    return true
  return false

def solveNLe (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  if lhs.hasMVar || rhs.hasMVar then return false
  let qa := mkApp (mkConst ``ToN.qOfN) lhs
  let qb := mkApp (mkConst ``ToN.qOfN) rhs
  let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qLe) qa qb)
  if ← solveQPolyLe mSub.mvarId! qa qb extraFacts then
    mvarId.assign (← mkAppM ``ToN.nLe_of_qLe #[← instantiateMVars mSub])
    return true
  return false

end ToN.Engine
