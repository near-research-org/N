import assert from 'node:assert/strict'
import {test} from 'node:test'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {run_io} from './hardware.ts'
import {INPUTS, Turn, export_html, prepare, turns} from '../experiments/orbits.ts'
import {PERIOD, residual} from '../experiments/periodic.ts'

test('reusable observations',()=>{
  const observations = [...turns(2)]
  assert.equal(observations.length,2)
  for (const turn of observations) {
    assert.ok(turn.error<1e-8)
    assert.deepEqual(turn.outputs,[0,1,1,2])
  }
})

test('outputs arrive during flight',()=>{
  const [trial,memory] = prepare()
  assert.deepEqual(memory.map(row=>row[2]),Array(4).fill(3n))
  const frames = [...run_io(trial,{steps:64,interval:PERIOD/128,refinement:.25})]
  assert.equal(frames[0].length,8)
  assert.ok(residual(frames[0],frames.at(-1)!)>.1)
  for (const row of memory) {
    assert.equal(row.writes,1)
    assert.equal(row[3],1n)
    assert.equal(row[2],row[0]+row[1])
  }
})

test('malformed and missing readings are rejected',()=>{
  for (const error of [NaN,.01]) assert.throws(()=>new Turn([0,1,1,2],error),/Loss of closure/)
  assert.throws(()=>new Turn([0,1,1],0),/Invalid half-adder observation/)
  assert.throws(()=>[...turns(1,function*(){})],/Incomplete flight/)
})

test('viewer uses same launch data for each pair',t=>{
  const folder = mkdtempSync(join(tmpdir(),'orbits-'))
  t.after(()=>rmSync(folder,{recursive:true,force:true}))
  const html = readFileSync(export_html(join(folder,'orbits.html')),'utf8')
  const data = JSON.parse(html.split('id="photon-run">')[1].split('</script>')[0])
  const [field,...pairs] = data.experiments
  assert.equal(field.driver,'overlap')
  assert.equal(field.range,'rims')
  assert.ok(Math.abs(field.unit*field.duration-3*PERIOD)<5e-8)
  assert.equal(field.incoming.length,8)
  assert.deepEqual(pairs.map((pair:{label:string})=>pair.label),INPUTS.map(([a,b])=>`${a} + ${b}`))
  for (const [i,pair] of pairs.entries()) {
    assert.deepEqual(pair.incoming,field.incoming.slice(2*i,2*i+2))
    assert.ok(!('outputs' in pair))
  }
  assert.ok(!('outputs' in field))
})
