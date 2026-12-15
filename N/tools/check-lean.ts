// Differential test against the unmodified Lean definitions. Send the file
// and a short observation program to Lean in memory, without writing oleans.
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { deepStrictEqual, equal, ok } from 'node:assert'
import { photonScene, photonStep } from './photon.ts'
import { graph } from './graph.ts'
import { trace } from './studies.ts'

const source = readFileSync(new URL('../../foundation/ToN.lean',import.meta.url),'utf8')
const steps = 12
const program = `
namespace ViewerTest
open N N.Source FTN.Hamilton FTN.Chains SpinProbe.Photon SpinProbe.Photon.Field ToN.Motion
def vec (q : Q Int) := [q.x,q.y,q.z]
def arm (x : Category) :=
  let q := SpinProbe.Pulse.wave i j x
  q.w :: vec q
def readFrame (reverse : Bool) (t : Nat) : List Int :=
  let x := if reverse then m_Motion else studio m_lift
  let a := axes i j (Chain.up .yes) t
  let b := if reverse then axes i j (Chain.up .yes) (t+1) else cross j a
  let d := if reverse then neg j else j
  let y := advance t x
  let elapsed := Int.ofNat (ToN.Time.ticks x y)
  let p := translate (fun _ => 0) elapsed (scale elapsed d)
  match y with
  | .parallel (.parallel l r) (.parallel s u) =>
    arm l ++ arm r ++ arm s ++ arm u ++ vec a ++ vec b ++
      [density2 a b] ++ vec (flux 1 a b) ++ [p .t,p .x,p .y,p .z]
  | _ => []
open ToN.Time.Glider.BirthCube.PrimeWave
def structuralFrame (t : Nat) : List Int :=
  let m := track i j t
  let signed := fourReadings i j (full (times t))
  signed.flatMap (fun q => q.w :: vec q) ++ vec m.first ++ vec m.second ++
    [density2 m.first m.second] ++ vec (flux 1 m.first m.second) ++
    [Int.ofNat t] ++ vec m.site
-- Timed inputs expand to numerals (construct or tick). Only visit the
-- structural operations, retaining repeated occurrences in preorder.
def readings (x : Category) : List (List Int) :=
  match x with
  | .construct | .tick _ => []
  | .refute => [arm x]
  | .pile y => arm x :: readings y
  | .parallel y z | .sequence y z => arm x :: (readings y ++ readings z)
open ToN.Time.Glider
def edgeAt : Nat → Q Int × Q Int
  | 0 => BirthCube.decode (cross initial.first initial.second, initial.first)
  | t+1 => BirthCube.forward (edgeAt t)
-- The exact edge, next prime, geometric sign and position for a
-- general direction, starting transverse axis and time reading.
def jsonRow (v : List Int) := "[" ++ String.intercalate "," (v.map toString) ++ "]"
def coeffs (x : Q Int) := x.w :: vec x
def handRow (d A b : Q Int) (t : Nat) :=
  let (x,y) := ToN.EdgeFlight.edge d A b t
  let (u,v) := ToN.EdgeFlight.edge d A b (t+1)
  let a := ToN.FreeRay.axis b A t
  let f := ToN.FreeRay.axis b A (t+1)
  coeffs x ++ coeffs y ++ vec (ToN.FreeRay.position (scalar 0) d t) ++
    vec d ++ vec a ++ vec (cross d a) ++ coeffs u ++ coeffs v ++
    coeffs (ToN.EdgeFlight.prime d A b (t+1)) ++ [ToN.PhotonParity.handed d a f]
#eval do
  for (d,A) in frameList do
    for b in [d,neg d] do
      for t in List.range 4 do
        IO.println ("TURN " ++ jsonRow (handRow d A b t))
  for other in [false,true] do
    for t in List.range ${steps+1} do
      let tree := advance t (if other then m_Motion else studio m_lift)
      let a := if other then neg i else i
      let b := if other then neg j else j
      match tree with
      | .parallel (.parallel l r) (.parallel s u) =>
        let arms := [l,r,s,u].flatMap fun z => coeffs (SpinProbe.Pulse.wave a b z)
        IO.println ("SOURCE " ++ jsonRow (arms ++ handRow j (neg k) b t))
      | _ => pure ()
  for reverse in [false,true] do
    for t in List.range ${steps+1} do
      IO.println ("VIEW " ++ reprStr (readFrame reverse t))
  for t in List.range ${steps+1} do
    IO.println ("VIEW " ++ reprStr (structuralFrame t))
    let body := readings (full (times t))
    let (x,y) := edgeAt t
    IO.println ("BODY [" ++ String.intercalate "," (body.map reprStr) ++ "]")
    IO.println ("EDGE " ++ reprStr [x.w :: vec x, y.w :: vec y])
end ViewerTest
`
const out = spawnSync('lean',['-DwarningAsError=true','--stdin'],{
  input:source+'\n'+program, encoding:'utf8', maxBuffer:8*1024*1024,
})
if (out.error) throw out.error
if (out.status !== 0) {
  console.error(out.stdout.slice(-3000),out.stderr)
  process.exit(1)
}
const lines = out.stdout.split('\n')
const readRows = (tag: string) => lines.filter(s=>s.startsWith(tag)).map((s): unknown[] => {
  const row: unknown = JSON.parse(s.slice(tag.length))
  ok(Array.isArray(row))
  return row
})
function numericRows(tag: string): number[][] {
  return readRows(tag).map(row => {
    ok(row.every(value => typeof value === 'number'))
    return row
  })
}
const rows = readRows('VIEW ')
const bodies = readRows('BODY ')
const edges = readRows('EDGE ')
equal(rows.length, 3*(steps+1))
equal(bodies.length, steps+1)
equal(edges.length, steps+1)
const g = graph()
let n = 0
for (const [root, frames] of [
  ['photon', trace(g,{root:'photon', steps})],
  ['motion', trace(g,{root:'motion', steps})],
  ['PrimeWave', photonScene({root:'photon', steps}).frames],
] as const) {
  for (const sample of frames) {
    const { time, orders, frame, ray } = sample
    ok(orders && frame && ray)
    if (root === 'PrimeWave') {
      ok('edge' in sample)
      const { values, edge } = sample
      equal(bodies[time].length, 21)
      deepStrictEqual(values, bodies[time], 'structural readings at tick '+time)
      deepStrictEqual(edge, edges[time], 'doubled Hurwitz pair at tick '+time)
    }
    deepStrictEqual([...orders.flat(2), ...frame.first, ...frame.second, 2*ray.density,
      ...ray.fluxOverC, time, ...ray.displacement],rows[n++],root+' at tick '+time)
  }
}
console.log('Lean and Studio agree on all four arms, both turns, density, flux, elapsed Planck times and displacement in Planck lengths for '+n+' samples.')
console.log('All 21 structural readings and both doubled Hurwitz endpoints agree for '+bodies.length+' ticks.')

function readStep(edge: number[][],site: number[],order: 'xy' | 'yx') {
  const { orders, direction, nextEdge, nextPrime, handedness } = photonStep(edge,site,order)
  return [...edge.flat(),...site,...direction,...orders[0][0].slice(1),...orders[1][0].slice(1),
    ...nextEdge.flat(),...nextPrime,handedness]
}
const turns = numericRows('TURN ')
equal(turns.length,24*2*4)
for (const [idx,row] of turns.entries()) {
  const edge = [row.slice(0,4),row.slice(4,8)]
  const order = idx%8<4 ? 'xy' : 'yx'
  deepStrictEqual(readStep(edge,row.slice(8,11),order),row,'directed frame row '+idx)
}
const actual = numericRows('SOURCE ')
const photon = photonScene({root:'photon',steps})
equal(actual.length,2*(steps+1))
for (const [idx,f] of [...photon.frames,...photon.oppositeFrames].entries()) {
  const row = readStep(f.edge,f.ray.displacement,idx<=steps?'xy':'yx')
  deepStrictEqual([...f.orders.flat(2),...row],actual[idx],'source sample '+idx)
  deepStrictEqual([...f.nextPrime,f.handedness],actual[idx].slice(-5))
}
console.log('Both product orders agree with Lean at 192 transitions and '+actual.length+' source samples.')
