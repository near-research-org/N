import assert from 'node:assert/strict'
import {test,type TestContext} from 'node:test'
import {existsSync,mkdtempSync,readFileSync,rmSync,unlinkSync,writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {Photon} from './sdk.ts'
import {a,b,encounter,overlap,right_angle,export_event,type Event} from './collision.ts'
import {head_on, export_encounters} from './encounters.ts'
import {read_experiments} from '../experiments/euler_heisenberg.ts'
import * as qed from './qed.ts'

const left = Photon.from_degrees({position:[2,-3,1],E:4e-19})
const right = Photon.from_degrees({position:[2,5,1],E:1e-19,t:180,hand:1})
const near = (x:number,y:number)=>assert.ok(Math.abs(x-y)<1e-8,`${x} ≠ ${y}`)
const sum = (v:number[])=>v.reduce((a,b)=>a+b,0)

function temp(t:TestContext) {
  const dir = mkdtempSync(join(tmpdir(),'n-collision-'))
  t.after(()=>rmSync(dir,{recursive:true,force:true}))
  return dir
}

function readViewer(html:string) {
  return JSON.parse(readFileSync(html,'utf8').split('id="photon-run">')[1].split('</script>')[0])
}

test('translation and meeting',()=>{
  const [dt,site] = encounter(left,right)
  assert.equal(dt,4)
  assert.deepEqual(site,[2,1,1])
  for (const p of [left,right]) {
    const [start,end] = p.sample({until:dt,every:dt})
    assert.deepEqual(start.site,p.position)
    assert.deepEqual(end.site,site)
  }
  for (const position of [[1,2],[1,2,Infinity]]) assert.throws(()=>new Photon({position}))
  for (const bad of [left,new Photon({t:-1,position:[2,-4,1]}),new Photon({t:-1}),new Photon({t:0})])
    assert.throws(()=>encounter(left,bad),RangeError)
})

test('fields are sensitive to prepared phase',()=>{
  const combined = overlap(left,right)
  const expected = [-1,0,-1,-1,0,-1]
  combined.first.concat(combined.second).forEach((x,i)=>near(x,expected[i]))
  const other = Photon.from_degrees({position:right.position,x:45,z:135,t:180})
  assert.notDeepEqual(combined,overlap(left,other))
})

test('hand comparison at five',()=>{
  for (const h of [-1,1]) for (const k of [-1,1]) {
    const fields = overlap(new Photon({...a,hand:h}),new Photon({...b,hand:k}))
    near(fields.first[0],k-h)
    near(fields.second[2],h+k)
    for (const x of [...fields.first.slice(1),...fields.second.slice(0,2)]) near(x,0)
  }
})

function check_conservation(event:Event) {
  const scale = sum(event.incoming.map(r=>r.energy))
  near(sum(event.outgoing.map(r=>r.energy))/scale,1)
  for (const r of event.outgoing) {
    near(Math.hypot(...r.direction),1)
    assert.equal(Math.abs(r.hand),1)
  }
  for (let k=0;k<3;k++) {
    const [before,after] = [event.incoming,event.outgoing].map(rays=>sum(rays.map(r=>r.momentum[k])))
    near((before-after)/scale,0)
  }
}

test('head-on preparation',t=>{
  const html = join(temp(t),'head_on.html')
  head_on(left,right,{html})
  const data = readViewer(html)
  assert.equal(data.readouts,false)
  assert.equal(data.experiments.length,1)
  const [trial] = data.experiments
  assert.equal(trial.driver,'overlap')
  assert.equal(trial.range,'rims')
  assert.ok(!('outgoing' in trial))
  assert.equal(trial.incoming.length,2)
  for (const bad of [left,new Photon({t:-1}),new Photon({position:[2,-5,1],t:-1})])
    assert.throws(()=>head_on(left,bad,{html}))
})

test('field comparison export',t=>{
  const folder = temp(t), source = join(folder,'pair.json'), html = join(folder,'fields.html')
  const config = {label:'Test',driver:'euler-heisenberg',field_fraction:.05,reach:'rims',
    first:{position:[0,-3,0]},second:{position:[0,3,0],t:-1,energy:1.5}}
  writeFileSync(source,JSON.stringify(config))
  const trials = read_experiments(folder)
  export_encounters(trials,{html,duration:6,live:true})
  const data = readViewer(html)
  assert.equal(data.readouts,false)
  assert.deepEqual(data.experiments.map((x:{file:string})=>x.file),Object.keys(trials))
  for (const item of data.experiments) {
    assert.equal(item.driver,'euler-heisenberg')
    assert.equal(item.fieldFraction,.05)
    assert.ok(!('coupling' in item))
    assert.ok(!('outgoing' in item))
  }
  assert.ok(existsSync(html+'.live.js'))
  const first = trials['pair.json']
  writeFileSync(source,JSON.stringify({...config,label:'Updated'}))
  assert.equal(read_experiments(folder)['pair.json'].label,'Updated')
  unlinkSync(source)
  assert.deepEqual(read_experiments(folder),{})
  for (const changes of [{field_fraction:1},{field_fraction:null},{reach:'centre'}])
    assert.throws(()=>export_encounters([{...first,...changes}],{html,duration:6}))
})

test('existing channel',()=>{
  const event = right_angle(left,right)
  check_conservation(event)
  event.outgoing.forEach((ray,i)=>{
    near(ray.direction[0],i ? -.8 : .8)
    near(ray.direction[1],.6)
  })
  assert.deepEqual(event.at(0).map(([x])=>x),[left.position,right.position])
  assert.deepEqual(event.at(4).map(([x])=>x),[[2,1,1],[2,1,1]])
})

test('QED reference',()=>{
  near(qed.weights(0,true)[0],(1+Math.PI**2/4)**2)
  for (const same of [true,false]) near(sum(qed.weights(.8,same)),sum(qed.weights(-.8,same)))
  const perpendicular = Photon.from_degrees({position:[-2,1,1],x:90,y:135,E:3e-19})
  for (const p of [right,perpendicular])
    for (let seed=0;seed<100;seed++) check_conservation(qed.scatter(left,p,{seed}))
  const event = qed.scatter(left,right,{seed:0})
  near(event.angle,56.61434368363847)
  assert.deepEqual(event,qed.scatter(left,right,{seed:0}))
  assert.notEqual(event.angle,qed.scatter(left,right,{seed:1}).angle)
})

test('collision replay export',t=>{
  const html = join(temp(t),'collision.html')
  for (const event of [right_angle(left,right),qed.scatter(left,right,{seed:0})]) {
    export_event(event,html)
    assert.deepEqual(readViewer(html).collision,JSON.parse(JSON.stringify(event.snapshot())))
  }
})
