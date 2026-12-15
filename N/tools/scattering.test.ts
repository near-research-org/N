import test from 'node:test'
import assert from 'node:assert/strict'
import { photonScene } from './photon.ts'
import { initialCamera } from '../renderer/src/flight.ts'
import { primeOf } from '../renderer/src/hurwitz.ts'
import { pairView, photonView, arrowTarget } from '../renderer/src/photon.ts'
import { basis, endTime, energyPower, eventAt, meeting, scatter } from '../renderer/src/scattering.ts'

const scene = photonScene({root:'photon'})
const seed = scene.frames[0]
const camera = initialCamera(scene,true)
const close = (p: number,q: number) => assert.ok(Math.abs(p-q) < 1e-10*Math.max(1,Math.abs(q)),p+' vs '+q)
const dot = (p: number[],q: number[]) => p.reduce((s,x,i) => s+x*q[i],0)
const momentum = (leg: ReturnType<typeof scatter>[number]) => leg.direction.map(n => n*leg.energy)
const add = (p: number[],q: number[]) => p.map((x,i) => x+q[i])

test('one selected elastic channel conserves the total four-momentum and mass', () => {
  for (const [a,b] of [[1,1],[4,1],[1,4],[1.63,9.05],[1e-3,10],[823,1e3]]) {
    const [p,q] = scatter(a,b)
    close(p.energy+q.energy,a+b)
    for (const ray of [p,q]) {
      close(Math.hypot(...ray.direction),1)
      close(momentum(ray)[1],(a-b)/2)
    }
    close(momentum(p)[0],Math.sqrt(a*b))
    close(momentum(q)[0],-Math.sqrt(a*b))
    const total = add(momentum(p),momentum(q))
    total.forEach((x,i) => close(x,[0,a-b,0][i]))
    close((p.energy+q.energy)**2-dot(total,total),4*a*b)
  }
  for (const bad of [0,-1,NaN,Infinity]) assert.throws(() => scatter(1,bad),RangeError)
  for (const n of [Number.MAX_VALUE,Number.MIN_VALUE]) {
    for (const p of scatter(n,n)) {
      assert.equal(p.energy,n)
      close(Math.hypot(...p.direction),1)
    }
  }
})

test('the rest-frame turn carries both primes of both hands by (1−k) q (1+k) / 2', () => {
  const {incoming,outgoing} = eventAt([1,1],0)
  for (const frame of [seed,scene.oppositeFrames[0]]) {
    assert.deepEqual(basis(frame,[0,1,0]).flat().map(x=>x+0),
      [primeOf(frame),frame.nextPrime].flat().map(x=>x+0))
    for (const [i,leg] of incoming.entries()) {
      const start = basis(frame,leg.direction)
      const end = basis(frame,outgoing[i].direction)
      for (const [index,[w,x,y,z]] of start.entries()) {
        end[index].forEach((v,k) => close(v,[w,y,-x,z][k]))
      }
      for (const ray of scatter(1,4)) {
        const [p,q] = basis(frame,ray.direction)
        close(dot(p,p),2)
        close(dot(q,q),2)
        close(dot(p,q),0)
        close(dot(p.slice(1),ray.direction),0)
        close(dot(q.slice(1),ray.direction),0)
      }
    }
  }
})

test('both centres meet once, never jump and move at c independently of the energy edit', () => {
  for (const time of [0,1.5,meeting-.001,meeting,meeting+.001,endTime]) {
    const {rays} = eventAt([4,1],time)
    assert.equal(rays.length,2)
    for (const [i,ray] of rays.entries()) {
      close(Math.hypot(...ray.site),Math.abs(time-meeting))
      close(ray.energy,time<=meeting ? [4,1][i] : 2.5)
      close(ray.direction[1],time<=meeting ? [1,-1][i] : .6)
      close(ray.direction[0],time<=meeting ? 0 : [.8,-.8][i])
    }
  }
})

test('the editable target follows the actual arrow when orbiting and focusing either photon', () => {
  for (const target of [null,'ray0','ray1']) {
    const cam = {...camera,target,x:.37,y:-.25,zoom:1.25}
    const {shots} = pairView(seed,[1,4],0,cam,1100,720)
    if (target) assert.deepEqual(shots[Number(target.at(-1))].view.current,{x:550,y:360})
    assert.deepEqual(shots.map(s => s.trail.length),[1,1])
    for (const [i,s] of [...shots,photonView(scene,seed,cam,1100,720)].entries()) {
      const t = arrowTarget(s,i)
      assert.equal(t.id,i)
      close(t.x+t.length*Math.cos(t.angle),s.trail[0].x)
      close(t.y+t.length*Math.sin(t.angle),s.trail[0].y)
    }
  }
})

test('at the encounter both arrows are visible and incoming trails fade at their endpoints', () => {
  const sample = (time: number) => pairView(seed,[1,1],time,camera,1100,720)
  const [p,q] = sample(meeting).shots.map(arrowTarget)
  close(p.x,q.x)
  close(p.y,q.y)
  assert.ok(Math.cos(p.angle-q.angle)<0 && Math.min(p.length,q.length)>20)
  const post = sample(meeting+.5)
  assert.equal(post.remnants.length,2)
  assert.ok(post.opacity > sample(meeting+2).opacity)
  for (const s of post.remnants) assert.deepEqual(s.trail[0].center,{x:p.x,y:p.y})
  for (const s of post.shots) assert.deepEqual(s.trail[s.trail.length-1].center,{x:p.x,y:p.y})
  assert.equal(sample(endTime).remnants.length,0)
})

// ATLAS PRL 123 (2019) 052001, pp. 3–4. Beam along j. Apply only the
// kinematic cuts, without making claims about detector response or rates.
// https://arxiv.org/pdf/1904.03536#page=3
test('the default pair fits the measured light-by-light kinematic region', () => {
  function observables(a: number,b: number) {
    const GeV = 1.220890e19 * 10**energyPower // 2022 CODATA Planck energy
    const [u,v] = scatter(a,b)
    const [p,q] = [u,v].map(r => momentum(r).map(x => x*GeV))
    const transverse = ([x,,z]: number[]) => Math.hypot(x,z)
    const inAcceptance = (r: number[]) => {
      const et = transverse(r), eta = Math.abs(Math.asinh(r[1]/et))
      return et>3 && eta<2.37 && (eta<=1.37 || eta>=1.52)
    }
    const P = add(p,q)
    const mass = Math.sqrt(((u.energy+v.energy)*GeV)**2-dot(P,P))
    const cos = (p[0]*q[0]+p[2]*q[2])/(transverse(p)*transverse(q))
    const acoplanarity = 1-Math.acos(Math.max(-1,Math.min(1,cos)))/Math.PI
    return {mass,accepted:[p,q].every(inAcceptance) && mass>6 &&
      transverse(P)<(mass<12 ? 1 : 2) && acoplanarity<.01}
  }
  close(observables(1,1).mass,24.4178)
  assert.ok(observables(1,1).accepted)
  assert.ok(!observables(.05,.05).accepted)
  assert.ok(!observables(1,200).accepted)
})

test('the SDK replay projects the supplied directions and positions without selecting a channel', async () => {
  const {collisionView,contactTime} = await import('../renderer/src/photon.ts')
  const pair = {
    meeting:2*contactTime,position:[2,4,6],
    incoming:[{direction:[0,1,0],energy:3},{direction:[0,-1,0],energy:1}],
    outgoing:[{direction:[.6,.8,0],energy:2.5},{direction:[-1,0,0],energy:1.5}],
  }
  for (const t of [0,contactTime,contactTime+1,2*contactTime]) {
    const {shots} = collisionView(pair,t,camera,1000,750)
    const rays = t<contactTime ? pair.incoming : pair.outgoing
    shots.forEach(({view},i) => {
      assert.equal(view.direction,rays[i].direction)
      const site = [1,2,3].map((x,j)=>x+(t-contactTime)*rays[i].direction[j])
      assert.deepEqual(view.current,view.project(site))
    })
    close(shots[0].radius/shots[1].radius,rays[0].energy/rays[1].energy)
  }
})

test('selected photons retain their own preparation in the free optical equation', async () => {
  const {selectedOptics,contactTime} = await import('../renderer/src/photon.ts')
  const event = {
    meeting:Math.PI, incoming:[
      {energy:1,hand:-1,direction:[0,1,0],rate:1,vector:[-1,0,-1]},
      {energy:1,hand:-1,direction:[0,-1,0],rate:-1,vector:[1,0,-1]},
    ],outgoing:[{energy:1,hand:-1,direction:[1,0,0]},{energy:1,hand:-1,direction:[-1,0,0]}],
  }
  for (const [i,ray] of event.incoming.entries()) {
    const start = selectedOptics(event,0,i)
    assert.ok(start.direction)
    assert.equal(start.E,1)
    assert.equal(start.rate,ray.rate)
    start.direction.forEach((v,k)=>close(v,ray.vector[k]/Math.SQRT2))
    const mid = selectedOptics(event,contactTime/2,i)
    assert.ok(mid.direction)
    close(mid.direction[0],ray.rate/Math.SQRT2)
    close(mid.direction[2],-Math.SQRT1_2)
    const end = selectedOptics(event,contactTime,i)
    assert.ok(end.direction)
    close(end.direction[0],0)
    close(end.direction[1],ray.vector[0]/Math.SQRT2)
    close(end.direction[2],Math.SQRT1_2)
  }
})
