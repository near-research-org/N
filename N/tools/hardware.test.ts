import { test } from 'node:test'
import assert from 'node:assert/strict'
import { EncounterTrial } from './encounters.ts'
import { Photon } from './sdk.ts'
import { bind, run_io, type Reading } from './hardware.ts'
import { γ, σ, ω } from './symbols.ts'

function close(a: readonly number[], b: readonly number[], tolerance=1e-12) {
  assert.equal(a.length, b.length)
  const distance = Math.hypot(...a.map((v,i) => v-b[i]))
  assert.ok(distance < tolerance, `distance ${distance} exceeds ${tolerance}`)
}

test('tilted direction follows the site tangent in both senses', () => {
  const interval = 1e-5
  for (const rate of [1,-1]) {
    const body = γ([rate,1,1,1], undefined, 2)
    const port = bind(body).read([Math.PI/4-rate*interval],0,{start:Number})
    const [[a],[b],[c]] = run_io(port,{steps:2,interval})
    const tangent = c.site.map((x,i) => (x-a.site[i])/(2*interval))
    close(b.direction,tangent,1e-9)
  }
})

test('binding existing particles preserves their samples', () => {
  for (const body of [γ(), σ(), ω(), new Photon(), new Photon({hand:1})]) {
    const memory: (number | number[] | null)[] = [1,null]
    const seen: Reading[] = []
    const port = bind(body).read(memory)
      .write(memory,1,s => s.arrow)
      .execute(s => seen.push(s),{when:s => s.index===2})
    const rows = [...run_io(port,{steps:2,interval:.125})]
    assert.deepEqual(memory[1],rows[2][0].arrow)
    assert.deepEqual(seen,[rows[2][0]])
    const reference = body.sample({until:.25,every:.125})
    rows.forEach(([s],i) => {
      close(s.site,reference[i].site)
      close(s.arrow,reference[i].arrow.map(x => x/body.E))
    })
  }
})

test('phase reads preserve the launch site', () => {
  for (const body of [γ(undefined,[2,4,6]), new Photon({position:[2,4,6]})]) {
    const port = bind(body).read([.7],0,{start:Number})
    const [[s]] = run_io(port,{steps:0,interval:1})
    assert.deepEqual(s.site,[2,4,6])
    close(s.arrow,body.sample({start:.7,until:0})[0].arrow)
  }
})

test('a write followed by a live read changes only the next rate', () => {
  const memory = new Uint8Array([1])
  const when = (s: Reading) => s.index===1 && s.arrow[2]<0
  const body = bind(γ()).write(memory,0,() => 0,{when})
    .read(memory,0,{rate:bit => bit ? 1 : -1,when})
  const [[a],[b],[c]] = run_io(body,{steps:2,interval:.25})
  assert.equal(memory[0],0)
  assert.deepEqual([a.t,b.t,c.t],[1,1,-1])
  assert.deepEqual(b.site,[0,.25,0])
  assert.deepEqual(a.site,c.site)
  assert.deepEqual(a.arrow,c.arrow)
})

test('live contact reads preserve sites', () => {
  const seen: Reading[] = []
  const body = bind(γ()).read([-1],0,{when:s => s.index===1}).execute(s => seen.push(s))
  const trial = new EncounterTrial('Live',body,new Photon({position:[0,10,0]}),{driver:'overlap',reach:'rims'})
  const states = [...run_io(trial,{steps:2,interval:.25})]
  assert.deepEqual(seen,states.map(s => s[0]))
  close(seen[2].site,seen[0].site)
  close(seen[2].arrow,seen[0].arrow,1e-10)
  close(seen[2].direction,[0,-1,0])
  assert.ok(Math.abs(states[2][1].site[1]-10.5)<1e-7)
})

test('errors propagate without later effects', () => {
  const visited: number[] = []
  const port = bind(γ()).execute(s => {
    visited.push(s.index)
    if (s.index === 1) throw Error('test stop')
  })
  assert.throws(() => [...run_io(port,{steps:100,interval:.25})], /test stop/)
  assert.deepEqual(visited,[0,1])
})

test('closing the iterator cancels the next live read', () => {
  const port = bind(γ()).read([0],0,{when:() => true, rate:() => assert.fail('unexpected read')})
  const events = run_io(port,{steps:1,interval:.25})
  assert.equal(events.next().done,false)
  events.return(undefined)
  assert.equal(events.next().done,true)
})

test('all registered actions run before live rates are read in particle order', () => {
  const log: string[] = []
  function port(i: number) {
    return bind(new Photon({position:[0,10*i,0]}))
      .read([1],0,{when:() => true, rate:word => { log.push('read'+i); return word }})
      .execute(() => log.push('first'+i))
      .execute(() => log.push('second'+i))
  }
  const trial = new EncounterTrial('Order',port(0),port(1),{driver:'free'})
  const events = run_io(trial,{steps:1,interval:.25})
  const actions = ['first0','second0','first1','second1']
  events.next()
  assert.deepEqual(log,actions)
  events.next()
  assert.deepEqual(log,[...actions,'read0','read1',...actions])
  assert.equal(events.next().done,true)
  assert.equal(log.length,10)
})

test('invalid clock combinations and nonfinite rates fail before advancing', () => {
  const port = bind(γ())
  assert.throws(() => port.read([1],0,{start:Number,rate:Number}),/only be read at launch/)
  assert.throws(() => port.read([1]).read([1]),/Only one input/)
  const live = port.read([NaN],0,{when:() => true})
  const events = run_io(live,{steps:1,interval:.25})
  assert.equal(events.next().done,false)
  assert.throws(() => events.next(),/Non-finite clock rate/)
})
