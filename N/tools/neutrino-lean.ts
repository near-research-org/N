// Build FTN.olean and set LEAN_PATH to its directory before running.
// Extract the exact integral input to the viewer, leaving the foundation alone.
// node tools/neutrino-lean.ts --write  refreshes after a deliberate model change.
// node tools/neutrino-lean.ts          compares the checked-in values to Lean.
import {spawnSync} from 'node:child_process'
import {readFileSync,writeFileSync} from 'node:fs'
import {deepStrictEqual} from 'node:assert/strict'

const source = readFileSync(new URL('../../foundation/ToE.lean',import.meta.url),'utf8')
const file = new URL('../renderer/src/neutrino-data.json',import.meta.url)
const program = `
namespace NeutrinoViewer
open FTN.Hamilton ToE.Neutrino ToE.Leptons
def coords (q : Q Int) := [q.w,q.x,q.y,q.z]
def rows (m : Matrix) := flavours.map (fun a => flavours.map (fun b => coords (m a b)))
def lightRows := flavours.map (row2 false)
def barred := flavours.map (row2 true)
#eval do
  IO.println ("NU rows2 " ++ reprStr (lightRows.map coords))
  IO.println ("NU antiRows2 " ++ reprStr (barred.map coords))
  IO.println ("NU H " ++ reprStr (rows (H false)))
  IO.println ("NU P " ++ reprStr (rows P))
  IO.println ("NU K " ++ reprStr (rows (K false)))
  IO.println ("NU trace " ++ reprStr tr)
  IO.println ("NU discriminant " ++ reprStr disc)
  IO.println ("NU sumMicroEV " ++ reprStr sumMicro)
  IO.println ("NU squaredSum " ++ reprStr betaScale)
  IO.println ("NU planckMilliEV " ++ reprStr (toString planckMilliEV))
end NeutrinoViewer
`
const out = spawnSync('lean',['-DwarningAsError=true','--stdin'],{
  input:source+'\n'+program, encoding:'utf8', maxBuffer:8*1024*1024,
})
if (out.error) throw out.error
const lines = out.stdout.split('\n')
if (out.status || lines.some(l => l.includes('depends on axioms:'))) {
  console.error(lines.filter(l => l.includes('depends on axioms:')).slice(-10),out.stdout.slice(-2000),out.stderr)
  process.exit(1)
}
const records = out.stdout.replace(/\n +\[/g, '[').split('\n')
const data = Object.fromEntries<unknown>(records.filter(l=>l.startsWith('NU ')).map(line => {
  const k=line.indexOf(' ',3)
  return [line.slice(3,k),JSON.parse(line.slice(k+1))]
}))
if (Object.keys(data).length !== 10) throw Error('Incomplete neutrino output')
if (process.argv.includes('--write')) {
  writeFileSync(file,'{\n'+Object.entries(data).map(([k,v])=>'  "'+k+'": '+JSON.stringify(v)).join(',\n')+'\n}\n')
}
deepStrictEqual(JSON.parse(readFileSync(file,'utf8')),data)
console.log('Lean agrees on the six doubled Hurwitz rows, three flavour matrices, spectrum and units.')
