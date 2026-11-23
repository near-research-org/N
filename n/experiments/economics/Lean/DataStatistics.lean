import FTN

/-!
Executable translation of the eight preserved FTE data checks. CSV observations
are inputs, never axioms. Float statistics reproduce the old numerical analysis;
these computations are not proofs of predictions from FTN. Exact rational
identities below state only the arithmetic used by the checks.
-/
namespace Economics.DataStatistics
open Lean

abbrev Row := Array String
abbrev Rows := Array Row

def trim (s : String) : String := s.trimAscii.toString

def csvLine (s : String) : Row := Id.run do
  let mut quoted := false
  let mut cell := ""
  let mut cells := #[]
  for c in s.toList do
    if c == '"' then quoted := !quoted
    else if c == ',' && !quoted then
      cells := cells.push (trim cell)
      cell := ""
    else cell := cell.push c
  return cells.push (trim cell)

def readCsv (p : System.FilePath) : IO Rows := do
  let bytes ← IO.FS.readBinFile p
  -- DiSP's non-UTF8 industry labels are unused; its selected columns are ASCII.
  -- Preserve valid UTF8 files, replacing non-ASCII bytes only in invalid files.
  let text := (String.fromUTF8? bytes).getD
    (String.ofList (bytes.toList.map fun b => if b.toNat < 128 then Char.ofNat b.toNat else '�'))
  return (text.splitOn "\n").toArray.map csvLine

def col (header : Row) (name : String) : Nat := header.toList.idxOf name

def number? (s : String) : Option Float := do
  let s := trim s
  let s := if s.startsWith "+" then s.drop 1 |>.toString else s
  let s := if s.startsWith "." then "0" ++ s else s
  let s := if s.startsWith "-." then "-0" ++ (s.drop 1).toString else s
  let j ← (Json.parse s).toOption
  let x ← (Float.fromJson? j).toOption
  if x == -99.99 || x == -999.0 then none else some x

def nat (s : String) : Nat := (trim s).toNat?.getD 0

def sum (xs : Array Float) : Float := xs.foldl (· + ·) 0

def mean (xs : Array Float) : Float := sum xs / xs.size.toFloat

def variance (xs : Array Float) : Float :=
  let m := mean xs
  sum (xs.map fun x => (x-m)*(x-m)) / (xs.size-1).toFloat

def sd (xs : Array Float) : Float := (variance xs).sqrt

def median (xs : Array Float) : Float :=
  let ys := (xs.toList.mergeSort (· ≤ ·)).toArray
  if ys.size % 2 == 1 then ys[ys.size/2]! else (ys[ys.size/2-1]!+ys[ys.size/2]!)/2

def minimum (xs : Array Float) : Float := xs.foldl min xs[0]!
def maximum (xs : Array Float) : Float := xs.foldl max xs[0]!
def tmean (xs : Array Float) : Float := mean xs / (sd xs / xs.size.toFloat.sqrt)
def uniques (xs : Array String) : Array String := xs.toList.eraseDups.toArray

def ranks (xs : Array Float) : Array Float := Id.run do
  let order := ((Array.range xs.size).toList.mergeSort (fun i j => xs[i]! ≤ xs[j]!)).toArray
  let mut r := Array.replicate xs.size (0 : Float)
  for rank in [:order.size] do r := r.set! order[rank]! rank.toFloat
  return r

def spearman (xs ys : Array Float) : Float :=
  let rx := ranks xs; let ry := ranks ys
  let mx := mean rx; let my := mean ry
  let dx := rx.map (·-mx); let dy := ry.map (·-my)
  let numer := sum ((dx.zip dy).map fun (a,b) => a*b)
  numer / ((sum (dx.map fun a => a*a)) * (sum (dy.map fun a => a*a))).sqrt

structure Regression where
  beta : Array Float
  se : Array Float
  r2 : Float

def inverse (A : Array (Array Float)) : Except String (Array (Array Float)) := do
  let n := A.size
  let mut M := (Array.range n).map fun i => A[i]! ++ (Array.range n).map (fun j => if i==j then 1 else 0)
  for c in [:n] do
    let mut p := c
    for r in [c:n] do
      if ((M[r]!)[c]!).abs > ((M[p]!)[c]!).abs then p := r
    let tmp := M[c]!
    M := (M.set! c M[p]!).set! p tmp
    let pivot := (M[c]!)[c]!
    if pivot == 0 then throw "singular normal equations"
    M := M.set! c (M[c]!.map (·/pivot))
    for r in [:n] do
      if r != c then
        let f := (M[r]!)[c]!
        M := M.set! r ((M[r]!.zip M[c]!).map fun (a,b) => a-f*b)
  return M.map fun row => row.extract n (2*n)

def ols (X : Array (Array Float)) (y : Array Float) : Except String Regression := do
  if X.isEmpty || X.size != y.size then throw "invalid regression data"
  let rows := X.map (#[1] ++ ·)
  let k := rows[0]!.size
  let n := rows.size
  if n ≤ k then throw "insufficient regression observations"
  let XtX := (Array.range k).map fun i => (Array.range k).map fun j => sum (rows.map fun r => r[i]!*r[j]!)
  let Xty := (Array.range k).map fun i => sum ((rows.zip y).map fun (r,yy) => r[i]!*yy)
  let inv ← inverse XtX
  let beta := (Array.range k).map fun i => sum ((Array.range k).map fun j => (inv[i]!)[j]!*Xty[j]!)
  let residual := (rows.zip y).map fun (r,yy) => yy - sum ((beta.zip r).map fun (b,x) => b*x)
  let sse := sum (residual.map fun e => e*e)
  let s2 := sse / (n-k).toFloat
  let se := (Array.range k).map fun i => (s2*(inv[i]!)[i]!).sqrt
  let ym := mean y
  let sst := sum (y.map fun yy => (yy-ym)*(yy-ym))
  return ⟨beta,se,1-sse/sst⟩

def regress (X : Array (Array Float)) (y : Array Float) : IO Regression :=
  match ols X y with
  | .ok r => pure r
  | .error e => throw (IO.userError e)

def emit (id verdict : String) (statistics : List (String × Float)) : IO Unit := do
  IO.println ((Json.mkObj [
    ("id",toJson id), ("prior_model_verdict",toJson verdict),
    ("status",toJson "observed_data_calculation"),
    ("statistics",Json.mkObj (statistics.map fun (k,v) => (k,toJson v)))]).compress)

def partialIf (b : Bool) : String := if b then "PARTIAL" else "MISMATCH"

def checkedRead (p : System.FilePath) : IO Rows := do
  let rows ← readCsv p
  if rows.size < 3 then throw (IO.userError s!"No data in {p}")
  return rows

/-- Arithmetic behind idle-capacity percentages, independent of any model. -/
theorem idle_plus_used (used : ℚ) : (100-used)+used=100 := by ring

/-- The actual pooled growth statistic, not a hypothesis about firm growth. -/
def pooledRate (net denominator : ℚ) : ℚ := 100*net/denominator

theorem pooledRate_scale (net denominator scale : ℚ) (h : scale ≠ 0) :
    pooledRate (scale*net) (scale*denominator) = pooledRate net denominator := by
  simp only [pooledRate]
  field_simp

/-- Summing disjoint published wealth shares forms nested top shares. -/
theorem nested_share_difference (top01 remainingTop1 next9 : ℚ) :
    ((top01 + remainingTop1) + next9) - (top01 + remainingTop1) = next9 := by ring

/-- Rate comparisons require a positive denominator; this implication is exact. -/
theorem pooledRate_nonneg {net denominator : ℚ} (hn : 0 ≤ net) (hd : 0 < denominator) :
    0 ≤ pooledRate net denominator := by
  exact div_nonneg (mul_nonneg (by norm_num) hn) hd.le

-- Suite 01: firm-size survival curve and log-log OLS, every historical year.
def lower (code : String) : Float :=
  match code.toList.head? with
  | some 'a' => 1 | some 'b' => 5 | some 'c' => 10 | some 'd' => 20
  | some 'e' => 100 | some 'f' => 500 | some 'g' => 1000 | some 'h' => 2500
  | some 'i' => 5000 | some 'j' => 10000 | _ => 0

def check01 (root : System.FilePath) : IO Unit := do
  let rows ← checkedRead (root / "01-firm-size-zipf/data/bds2023_fz.csv")
  let h := rows[0]!
  let iy := col h "year"; let iz := col h "fsize"; let ifm := col h "firms"
  let data := rows.extract 1 rows.size |>.filterMap fun r => do
    let v ← number? (r[ifm]?.getD "")
    return (nat r[iy]!,lower r[iz]!,v)
  let years := (data.map fun (y,_,_) => y).toList.eraseDups.toArray
  let latest := years.foldl max 0
  let mut alphas := #[]
  let mut finalAlpha : Float := 0; let mut finalR2 : Float := 0
  for y in years do
    let d := ((data.filter fun (yy,_,_) => yy==y).toList.mergeSort (fun (_,a,_) (_,b,_) => a ≤ b)).toArray
    let total := sum (d.map fun (_,_,v) => v)
    let mut xs := #[]; let mut ys := #[]
    for i in [:d.size] do
      let (_,edge,_) := d[i]!
      if edge ≥ 20 then
        let tail := sum ((d.extract i d.size).map fun (_,_,v) => v) / total
        xs := xs.push #[edge.log / (10 : Float).log]
        ys := ys.push (tail.log / (10 : Float).log)
    let fit ← regress xs ys
    alphas := alphas.push (-fit.beta[1]!)
    if y==latest then
      finalAlpha := -fit.beta[1]!; finalR2 := fit.r2
  emit "01" (partialIf (finalR2>0.98 && finalAlpha≥0.7 && finalAlpha≤1.5))
    [("alpha",finalAlpha),("r2",finalR2),("alpha_min",minimum alphas),("alpha_max",maximum alphas),("year",latest.toFloat)]

-- Suite 02: grouped sufficient statistics preserve the original age definitions.
def pooled (p : System.FilePath) (ageFilter : Option (List Char)) : IO (Array (Float × Float)) := do
  let rows ← checkedRead p
  let h := rows[0]!
  let iz := col h "ifsize"; let ia := col h "fage"
  let inet := col h "net_job_creation"; let iden := col h "denom"
  let mut sums := Array.replicate 10 ((0 : Float),(0 : Float))
  for r in rows.extract 1 rows.size do
    if nat (r[0]?.getD "") < 1979 then continue
    if let some ages := ageFilter then
      if !(ages.contains ((r[ia]?.getD "").toList.headD ' ')) then continue
    let some n := number? (r[inet]?.getD "") | continue
    let some d := number? (r[iden]?.getD "") | continue
    if d ≤ 0 then continue
    let code := (r[iz]?.getD "").toList.headD 'a'
    let i := code.toNat - 'a'.toNat
    if i ≥ 10 then throw (IO.userError "unknown firm-size category")
    let (a,b) := sums[i]!
    sums := sums.set! i (a+n,b+d)
  return sums.mapIdx fun i (n,d) => (lower (String.singleton (Char.ofNat ('a'.toNat+i))),100*n/d)

def check02 (root : System.FilePath) : IO Unit := do
  let d := root / "02-gibrat-small-firms/data"
  let all ← pooled (d/"bds2023_ifz.csv") none
  let mature ← pooled (d/"bds2023_fa_ifz.csv") (some ['h','i','j','k','l'])
  let rhoAll := spearman (all.map Prod.fst) (all.map Prod.snd)
  let rhoMat := spearman (mature.map Prod.fst) (mature.map Prod.snd)
  let mat5 := mature.extract 1 mature.size
  emit "02a" (partialIf (rhoAll < -0.5)) [("rho",rhoAll),("small_rate",all[0]!.2),("large_rate",all[9]!.2)]
  emit "02b" (partialIf (rhoMat < -0.5)) [("rho",rhoMat),("rho_excluding_smallest",spearman (mat5.map Prod.fst) (mat5.map Prod.snd))]

-- Suite 03: dispersion data and the exact old-model comparison band.
def gaps (p : System.FilePath) : IO (Array (Nat × Float)) := do
  let rows ← checkedRead p
  let ix := col rows[0]! "d9010"
  return (rows.extract 1 rows.size).filterMap fun r => do
    let x ← number? (r[ix]?.getD "")
    return (nat r[1]!,x)

def check03 (root : System.FilePath) : IO Unit := do
  let d := root / "03-productivity-dispersion/data"
  let tfp ← gaps (d/"total_factor_productivity.csv")
  let lp ← gaps (d/"output_per_hour.csv")
  let years := (((tfp.map Prod.fst).toList.eraseDups).mergeSort (·≤·)).toArray
  let ym := years.map fun y => mean ((tfp.filter fun (yy,_) => yy==y).map Prod.snd)
  let m := mean (tfp.map Prod.snd)
  emit "03" "PARTIAL" [("tfp_log_gap",m),("tfp_ratio",m.exp),("tfp_median",median (tfp.map Prod.snd)),
    ("labor_log_gap",mean (lp.map Prod.snd)),("early",mean (ym.extract 0 5)),("late",mean (ym.extract (ym.size-5) ym.size)),
    ("old_model_low",((75 : Float)/57).log),("old_model_high",((83 : Float)/35).log)]

-- Suite 04: the same publication windows, means, decay and t statistics.
def monthly (p : System.FilePath) (name : String) : IO (Array (Nat × Float)) := do
  let rows ← readCsv p
  let mut columns : Row := #[]
  let mut data := #[]
  for r in rows do
    let first := r[0]?.getD ""
    if first.isEmpty then
      if columns.isEmpty && !(r[1]?.getD "").isEmpty then columns := r
      continue
    if first.startsWith "Annual" then break
    if !columns.isEmpty && first.length == 6 && first.toNat?.isSome then
      if let some v := number? (r[col columns name]?.getD "") then
        data := data.push (nat first,v)
  if data.isEmpty then throw (IO.userError s!"No monthly data for {name}")
  return data

def window (s : Array (Nat × Float)) (a b : Nat) : Array Float :=
  (((s.filter fun (k,_) => a≤k && k≤b).toList.mergeSort (fun (i,_) (j,_) => i≤j)).toArray).map Prod.snd

def check04 (root : System.FilePath) : IO Unit := do
  let d := root / "04-anomaly-decay/data"
  let mom ← monthly (d/"F-F_Momentum_Factor.csv") "Mom"
  let hml ← monthly (d/"F-F_Research_Data_Factors.csv") "HML"
  let smb ← monthly (d/"F-F_Research_Data_Factors.csv") "SMB"
  let last := (mom.map Prod.fst).foldl max 0
  for (name,s,a,b,p) in [("Mom",mom,196501,198912,199304),("HML",hml,196307,199012,199207),("SMB",smb,193601,197512,198103)] do
    let ins := window s a b; let post := window s p last
    let mi := mean ins; let mp := mean post
    let decay := 1-mp/mi; let ti := tmean ins; let tp := tmean post
    let td := (mi-mp)/(variance ins/ins.size.toFloat+variance post/post.size.toFloat).sqrt
    let verdict := if mp≥mi then "MISMATCH" else if ti≥2 && decay≥0.5 && tp.abs<2 && td≥2 then "MATCH" else "PARTIAL"
    emit ("04-"++name) verdict [("pre_mean",mi),("post_mean",mp),("pre_t",ti),("post_t",tp),("decay",decay),("drop_t",td)]

-- Suite 05: fixed historical country groups, no new FTN subsystem simulation.
def planned : Array String := #["USSR","Czechoslovakia","Poland","Hungary","Bulgaria","Romania","Albania"]
def market : Array String := #["Austria","Belgium","Denmark","Finland","France","Germany","Greece","Ireland","Italy","Netherlands","Norway","Portugal","Spain","Sweden","Switzerland","United Kingdom"]
structure Country where
  name : String
  isPlanned : Bool
  income : Float
  growthMean : Float
  growthSD : Float
  peak : Float
  cumulative : Float

def check05 (root : System.FilePath) : IO Unit := do
  let rows ← checkedRead (root/"05-planned-vs-market-variance/data/maddison_extract.csv")
  let mut cs : Array Country := #[]
  for c in planned ++ market do
    let s := (rows.extract 1 rows.size).filterMap fun r => do
      if r[0]?.getD "" != c then none else do
        let v ← number? (r[3]?.getD "")
        return (nat r[2]!,v)
    let get := fun y => (s.find? fun (yy,_) => yy==y).map Prod.snd
    let some initial := get 1950 | continue
    let some final := get 1989 | continue
    let mut g := #[]
    for y in [1951:1990] do
      if let some now := get y then
        if let some before := get (y-1) then g := g.push (100*(now/before).log)
    cs := cs.push ⟨c,planned.contains c,initial,mean g,sd g,maximum g,100*(final/initial).log⟩
  let fit ← regress (cs.map fun c => #[c.income.log,if c.isPlanned then 1 else 0]) (cs.map Country.cumulative)
  let residual := cs.map fun c => (c.isPlanned,c.cumulative-(fit.beta[0]!+fit.beta[1]!*c.income.log+fit.beta[2]!*(if c.isPlanned then 1 else 0)))
  let P := cs.filter Country.isPlanned; let M := cs.filter fun c => !c.isPlanned
  let sdP := median (P.map Country.growthSD); let sdM := median (M.map Country.growthSD)
  let pkP := median (P.map Country.peak); let pkM := median (M.map Country.peak)
  let mnP := median (P.map Country.growthMean); let mnM := median (M.map Country.growthMean)
  let rP := sd ((residual.filter Prod.fst).map Prod.snd)
  let rM := sd ((residual.filter fun (p,_) => !p).map Prod.snd)
  emit "05a" (partialIf (sdP>sdM)) [("planned_sd",sdP),("market_sd",sdM),("ratio",sdP/sdM)]
  emit "05b" (partialIf (rP>rM)) [("planned_residual_sd",rP),("market_residual_sd",rM),("ratio",rP/rM)]
  emit "05c" (partialIf ((pkP-pkM).abs≤0.25*pkM && mnM>mnP)) [("planned_peak",pkP),("market_peak",pkM),("planned_mean",mnP),("market_mean",mnM)]

-- Suite 06: every observed month and every recession episode is read afresh.
def fred (p : System.FilePath) : IO (Array (String × Float)) := do
  let rows ← checkedRead p
  return (rows.extract 1 rows.size).filterMap fun r => do
    let x ← number? (r[1]?.getD "")
    return (r[0]!,x)

def check06 (root : System.FilePath) : IO Unit := do
  let d := root/"06-capacity-utilization/data"
  let tcu ← fred (d/"tcu.csv"); let rec ← fred (d/"usrec.csv")
  let tcu := (tcu.toList.mergeSort fun (a,_) (b,_) => a≤b).toArray
  let idle := tcu.map fun (date,v) => (date,100-v)
  let isRec := fun date => ((rec.find? fun (d,_) => d==date).map Prod.snd).getD (-1)
  let mut episodes := #[]
  let mut i := 0
  repeat
    if i ≥ idle.size then break
    if i>0 && isRec idle[i]!.1==1 && isRec idle[i-1]!.1==0 then
      let mut j := i
      repeat
        if j ≥ idle.size || isRec idle[j]!.1 != 1 then break
        j := j+1
      let values := (idle.extract i (min (j+12) idle.size)).map Prod.snd
      episodes := episodes.push (maximum values-idle[i-1]!.2)
      i := j
    else i := i+1
  let values := idle.map Prod.snd
  let m := mean values; let lo := minimum values; let hi := maximum values
  emit "06a" "PARTIAL" [("mean_idle",m),("min_idle",lo),("max_idle",hi),("old_model_low",100*10.87/90),("old_model_high",100*19.87/90)]
  emit "06b" (if lo>5 then "MISMATCH" else "PARTIAL") [("min_idle",lo)]
  emit "06c" "MISMATCH" [("mean_recession_rise",mean episodes),("episodes",episodes.size.toFloat)]

-- Suite 07: WDI country filtering was performed when the preserved CSVs were acquired.
def wdi (p : System.FilePath) : IO (Array (String × Nat × Float)) := do
  let rows ← checkedRead p
  return (rows.extract 1 rows.size).filterMap fun r => do
    let v ← number? (r[2]?.getD "")
    return (r[0]!,nat r[1]!,v)

def check07 (root : System.FilePath) : IO Unit := do
  let d := root/"07-rnd-vs-growth/data"
  let rd ← wdi (d/"GB.XPD.RSDV.GD.ZS.csv")
  let gdp ← wdi (d/"NY.GDP.PCAP.KD.csv")
  let mut xs := #[]; let mut ys := #[]
  for c in uniques (rd.map fun (c,_,_) => c) do
    let values := (rd.filter fun (cc,y,_) => cc==c && 2000≤y && y≤2019).map fun (_,_,v) => v
    if values.size < 10 then continue
    let some (_,_,initial) := gdp.find? (fun (cc,y,_) => cc==c && y==2000) | continue
    let some (_,_,final) := gdp.find? (fun (cc,y,_) => cc==c && y==2019) | continue
    xs := xs.push #[mean values,initial.log]
    ys := ys.push (100*(final/initial).log/19)
  let fit ← regress xs ys
  let unconditional ← regress (xs.map fun x => #[x[0]!]) ys
  let t := fit.beta[1]!/fit.se[1]!
  emit "07" (partialIf (fit.beta[1]!>0 && t≥2)) [("conditional_slope",fit.beta[1]!),("conditional_t",t),("unconditional_t",unconditional.beta[1]!/unconditional.se[1]!),("countries",xs.size.toFloat)]

-- Suite 08: nested published shares, implied tail exponents and relative growth.
def quarterKey (s : String) : Nat :=
  let parts := s.splitOn ":Q"
  4*nat parts[0]!+nat parts[1]!

def check08 (root : System.FilePath) : IO Unit := do
  let rows ← checkedRead (root/"08-wealth-pareto/data/dfa-networth-shares.csv")
  let h := rows[0]!
  let iD := col h "Date"; let iC := col h "Category"; let iN := col h "Net worth"
  let data := (rows.extract 1 rows.size).filterMap fun r => do
    let v ← number? (r[iN]?.getD "")
    return (r[iD]!,r[iC]!,v)
  let dates := ((uniques (data.map fun (d,_,_) => d)).toList.mergeSort (fun a b => quarterKey a≤quarterKey b)).toArray
  let d0 := dates[0]!; let d1 := dates[dates.size-1]!
  let share := fun date category => ((data.find? fun (d,c,_) => d==date && c==category).map fun (_,_,v) => v).getD 0
  let a := share d0 "TopPt1"; let b := share d1 "TopPt1"
  let s1 := b+share d1 "RemainingTop1"; let s10 := s1+share d1 "Next9"
  let alpha := 1/(1-(b/s1).log/(0.1 : Float).log)
  let alpha2 := 1/(1-(s1/s10).log/(0.1 : Float).log)
  let years := (quarterKey d1-quarterKey d0).toFloat/4
  let premium := 100*(b/a).log/years
  emit "08a" (partialIf (alpha>1 && alpha<3)) [("alpha_top01_top1",alpha),("alpha_top1_top10",alpha2)]
  emit "08b" (if premium>0.5 then "MISMATCH" else "PARTIAL") [("growth_premium",premium),("initial_top01",a),("final_top01",b),("years",years)]

def run (root : System.FilePath) : IO Unit := do
  check01 root
  check02 root
  check03 root
  check04 root
  check05 root
  check06 root
  check07 root
  check08 root

end Economics.DataStatistics

#print axioms Economics.DataStatistics.idle_plus_used
#print axioms Economics.DataStatistics.pooledRate_scale
#print axioms Economics.DataStatistics.nested_share_difference
#print axioms Economics.DataStatistics.pooledRate_nonneg

def main (args : List String) : IO Unit := do
  let root := args.headD "economics/FTE/src/fundamental-theorem-of-economics/suite"
  Economics.DataStatistics.run root
