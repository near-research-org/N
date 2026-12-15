import assert from "node:assert/strict"
import test from "node:test"
import { a, b, contact } from "./collision.ts"
import { Photon } from "./sdk.ts"
import { Contact, Edge, Fields } from "./photon_fields.ts"
import { advance, mul } from "./product_probe.ts"

const signs = [-1,1] as const
const distance = (x: number[], y: number[]) => Math.hypot(...x.map((v,i) => v-y[i]))
function near(x: number[], y: number[], tol = 1e-12) {
  assert.equal(x.length,y.length)
  assert.ok(distance(x,y) < tol)
}

test("signed field momentum and phase", () => {
  for (const direction of signs) for (const hand of signs) {
    const p = new Photon({t:direction,energy:2.5,x:3,y:4,z:0,hand,position:[1,2,3]})
    const [start,later] = p.sample({until:.37,every:.37})
    for (const s of [start,later]) {
      const mode = s.mode
      assert.deepEqual(mode.fields.first,s.Q.slice(1))
      assert.ok(Math.abs(mode.energy-p.E) < 5e-8)
      assert.ok(Math.abs(mode.fields.density-p.E**2) < 5e-8)
      near(mode.momentum,[0,0,direction*p.E])
      const quaternion = mul([0,...mode.fields.first],[0,...mode.fields.second])
      near(quaternion,[0,0,0,direction*p.E**2])
    }
    // The travelling phase stays fixed on the ray.
    near(p.wave_at(.37,later.site).fields.first,start.arrow)
    near(p.wave_at(.37,start.site).fields.first,later.arrow)
    assert.ok(distance(later.arrow,start.arrow) > 1)
  }
  assert.throws(() => new Photon({t:.5}).wave_at(0,[0,0,0]),RangeError)
  assert.throws(() => new Photon({t:0}).sample({until:0})[0].mode,RangeError)
})

test("continuous derivatives from independent samples", () => {
  const p = new Photon({y:2.2,z:-1,x:0,energy:.78,t:-1,hand:-1})
  const site = [.7,.9,.1], t = 1.25, step = 1e-5
  const mode = p.wave_at(t,site)
  for (let axis = 0; axis < 4; axis++) {
    const d = site.map((_,j) => Number(j === axis))
    const expected = axis === 3 ? mode.time_derivative : mode.spatial_derivative(d)
    const offset = (delta: number) => {
      const shifted = site.map((x,i) => x+d[i]*delta)
      return p.wave_at(t+(axis === 3 ? delta : 0),shifted).fields
    }
    const plus = offset(step), minus = offset(-step)
    for (const arm of ["first","second"] as const)
      near(plus[arm].map((x,i) => (x-minus[arm][i])/(2*step)),expected[arm],1e-9)
  }
})

test("all opposite SDK frames", () => {
  // Independent directed edges from vertices of the sign cube.
  const corners: number[][] = []
  for (const x of signs) for (const y of signs) for (const z of signs) corners.push([-.5,x/2,y/2,z/2])
  const edges = new Set<string>()
  for (const x of corners) for (const y of corners)
    if (distance(x,y) === 1) edges.add(JSON.stringify(new Edge(x,y)))
  assert.equal(edges.size,24)
  const samples: Edge[] = []
  for (const axis of [0,1,2]) for (const sign of signs) {
    const vec = [-1,-1,-1]
    vec[axis] = 0
    const p = new Photon({t:sign,x:vec[0],y:vec[1],z:vec[2]})
    samples.push(...p.sample({until:3,every:1}).map(Edge.from_sample))
  }
  assert.deepEqual(new Set(samples.map(e => JSON.stringify(e))),edges)
  const counts: Record<number,number> = {}
  const opposite = (x: Edge,y: Edge) => x.direction.every((v,i) => v+y.direction[i] === 0)
  const key = (pair: Edge[]) => pair.map(e => JSON.stringify(e)).sort().join("|")
  const endpoints = (x: Edge,y: Edge) => [...x,...y].map(q => JSON.stringify(q)).sort()
  for (const u of samples) for (const v of samples) {
    if (!opposite(u,v)) continue
    const hit = new Contact(0,[0,0,0],[u,v],[1,1])
    const offered = hit.pairings()
    assert.ok(offered.some(([x,y]) => x.x === u.x && x.y === u.y && y.x === v.x && y.y === v.y))
    counts[offered.length] = (counts[offered.length] ?? 0)+1
    // Independently intersect the field-sum constraint with the full table.
    const known = new Set<string>()
    for (const x of samples) for (const y of samples)
      if (opposite(x,y) && JSON.stringify(x.fields.combined(y.fields)) === JSON.stringify(hit.fields))
        known.add(key([x,y]))
    assert.deepEqual(known,new Set(offered.map(key)))
    for (const [x,y] of offered) {
      assert.deepEqual(endpoints(x,y),endpoints(u,v))
      if (JSON.stringify([u,v]) !== JSON.stringify([x,y]))
        assert.equal(x.direction.reduce((s,w,i) => s+w*u.direction[i],0),0)
    }
    assert.equal(new Contact(0,hit.site,hit.edges,[1,1.0000000000000002]).pairings().length,1)
  }
  assert.deepEqual(counts,{1:48,2:48})
})

test("time alone cannot choose the axis", () => {
  const hit = contact(a,b)
  assert.deepEqual(hit.fields,new Fields([0,0,0],[0,0,-2]))
  const pairs = hit.pairings()
  assert.equal(pairs.length,2)
  for (const t of [".137",".5","1","3.75"]) {
    const joint = (pair: Edge[], orders: string[]) => {
      const [p,q] = pair.map((edge,i) => {
        const [x,y] = advance([edge.x,edge.y],t,orders[i])
        return new Edge(x.map(Number),y.map(Number))
      })
      return p.fields.combined(q.fields)
    }
    for (const order of ["xy","yx"]) {
      const [first,second] = pairs.map(pair => joint(pair,[order,order]))
      near(first.first,second.first)
      near(first.second,second.second)
    }
    if (t === "1") assert.notDeepEqual(joint(pairs[0],["xy","yx"]),joint(pairs[1],["xy","yx"]))
  }
  const sameTime = [...hit.compare(a.wave_at(hit.meeting,hit.site),b.wave_at(hit.meeting,hit.site))]
    .filter(c => c.time_error < 1e-12)
  assert.equal(sameTime.length,2)
  assert.deepEqual(new Set(sameTime.map(c => c.modes[0].direction.map(Math.abs).join())),new Set(["1,0,0","0,1,0"]))
  for (const c of sameTime) {
    const error = c.modes[0].direction[1] ? 0 : Math.sqrt(8)
    assert.ok(Math.abs(c.space_error-error) < 5e-8)
  }
})

test("contact off lattice and unequal energy", () => {
  const left = new Photon({...a,position:[0,-.713,0],x:.3,z:-.4})
  const right = new Photon({...b,position:[0,.713,0],x:.4,z:.3})
  const hit = contact(left,right)
  assert.equal(hit.meeting,.713)
  for (const edge of hit.edges) assert.ok(edge.x.some(t => Math.abs(t) !== .5))
  assert.ok(hit.pairings().some(pair => JSON.stringify(pair) === JSON.stringify(hit.edges)))
  assert.equal(contact(a,new Photon({...b,energy:.75})).pairings().length,1)
  assert.equal(contact(a,new Photon({...b,x:.2})).pairings().length,1)
  // Opposite hands may fail the optical comparison despite a structural match.
  const changed = new Photon({...b,hand:1}), next = contact(a,changed)
  assert.equal(next.pairings().length,2)
  const comparisons = [...next.compare(a.wave_at(next.meeting,next.site),changed.wave_at(next.meeting,next.site))]
  assert.equal(comparisons.length,4)
  assert.equal(comparisons.filter(c => c.space_error < 1e-12).length,1)
})

test("continuous inverse leaves a circle", () => {
  const f = new Fields([0,0,0],[0,0,-2])
  for (const d of [[1,0,0],[.6,.8,0],[-.8,.6,0],[0,-1,0]]) {
    const [left,right] = f.split(d)
    assert.ok(Math.abs(left.density-1) < 5e-8)
    assert.ok(Math.abs(right.density-1) < 5e-8)
    near(left.flux,d)
    near(right.flux,d.map(x => -x))
    const combined = left.combined(right)
    near(combined.first,f.first)
    near(combined.second,f.second)
  }
  for (const d of [[0,0,1],[1,1,0],[0,0,0]]) assert.throws(() => f.split(d),RangeError)
})
