import { test } from 'node:test'
import assert from 'node:assert/strict'
import { productForce, prepareEncounter } from '../renderer/src/encounter.ts'
import { intersectionRing } from '../renderer/src/photon.ts'
import { displacementPair } from '../renderer/src/euler-heisenberg.ts'

const a = {site:[0,0,0], arrow:[1,0,0], direction:[0,1,0], rate:1, energy:1, hand:1}
const b = {site:[0,1,0], arrow:[1,0,0], direction:[0,-1,0], rate:-1, energy:1, hand:-1}
const close = (u: number,v: number,tol=1e-10) => assert.ok(Math.abs(u-v)<tol)
const same = (x: readonly number[],y: readonly number[],tol?: number) => x.forEach((v,i) => close(v,y[i],tol))

test('a pair can enter and leave contact inside one integration step',()=>{
  const incoming = [1,-1].map(rate=>({
    position:[0,-rate*.005,0],vector:[1,0,1],direction:[0,rate,0],
    energy:.001,rate,hand:-1,
  }))
  const trial = {driver:'overlap',range:'rims',duration:.01,unit:1,incoming}
  const at = prepareEncounter(trial), fine = prepareEncounter(trial,512)
  const pair = at(.01), reference = fine(.01)
  assert.ok(pair[0].direction[0] < -1e-9)
  for (const i of [0,1]) same(pair[i].direction,reference[i].direction,1e-15)
  // A near miss has the same closest-approach time.
  const miss = [{...incoming[0],position:[.0021,-.005,0]},incoming[1]]
  same(prepareEncounter({...trial,incoming:miss})(.01)[0].direction,[0,1,0])
})

test('the local field response uses both invariants and preserves the signed arrows',()=>{
  const h=.05
  const g=h*h/(137.036*90*Math.PI)
  // Equal head-on waves. Parallel gives B=0, opposite gives E=0.
  same(displacementPair(a,b,h)[0].arrow,[1+16*g,0,0])
  same(displacementPair(a,{...b,arrow:[-1,0,0]},h)[0].arrow,[1-16*g,0,0])
  // Crossed fields E=x+z and B=-x-z. The 7 G² derivative is 14 G B.
  const crossed={...b,arrow:[0,0,1]}
  const [p,q]=displacementPair(a,crossed,h)
  same(p.arrow,[1,0,28*g])
  same(q.arrow,[28*g,0,1])
  const [r,s]=displacementPair(crossed,a,h)
  same(r.arrow,q.arrow)
  same(s.arrow,p.arrow)
})

test('3D field contact changes momentum and moves sites off the launch axis',()=>{
  const incoming=[a,{...b,site:[0,4,0]}].map(r=>({
    ...r,position:r.site,vector:r.arrow,
  }))
  const trial={driver:'euler-heisenberg',range:'rims',duration:5,unit:1,incoming,fieldFraction:.05}
  const base=prepareEncounter(trial), fine=prepareEncounter(trial,2)
  const plain=prepareEncounter({...trial,driver:'overlap'})
  const zero=prepareEncounter({...trial,fieldFraction:0})
  same(base(1)[0].site,[0,1,0])
  const [left,right]=base(1.5)
  assert.ok(Math.abs(left.site[0])>1e-3 && Math.abs(left.site[2])>1e-3)
  same(left.site.map((x,i)=>x+right.site[i]),[0,4,0])
  same(left.direction,right.direction.map(x=>-x))
  same(zero(1.5)[0].site,plain(1.5)[0].site)
  assert.ok(Math.abs(left.direction[2]-plain(1.5)[0].direction[2])>1e-9)
  for (const t of [1,1.5,2,3,4]) {
    const ref=fine(t)
    for (const [i,ray] of base(t).entries()) {
      same(ray.arrow,ref[i].arrow,1e-7)
      same(ray.site,ref[i].site,1e-7)
      close(ray.energy,ref[i].energy,1e-7)
    }
  }
})

test('the same quaternion pair gives the full force at any overlap depth',()=>{
  // (1+i)(-1-i) = -2i, unit pair-force gain.
  for (const d of [2,1.999,1,0.1])
    same(productForce(a,{...b,site:[0,d,0]}),[-2,0,0])
  same(productForce(b,a),[2,0,0])
  same(productForce(a,{...b,arrow:[-1,0,0]}),[0,0,0])
})

test('free spin up to contact, full turning rate immediately afterwards',()=>{
  const incoming = [a,{...b,site:[0,4,0]}].map(r=>({
    ...r,position:r.site,vector:r.arrow,
  }))
  const trial = {driver:'overlap',range:'rims',duration:2,unit:1,incoming}
  const at = prepareEncounter(trial)
  const contact = at(1)[0]
  same(contact.site,[0,1,0])
  same(contact.direction,a.direction)
  same(contact.arrow,[Math.cos(1),0,-Math.sin(1)])
  const dt = 1/192
  const next = at(1+dt)[0]
  const along = (v: readonly number[])=>v.reduce((s,x,i)=>s+x*contact.arrow[i],0)
  close(along(next.direction)/dt,-2,0.001)
  close(next.arrow[1]/dt,2,0.001)
})

test('surface intersection uses spatial distance even along the viewing axis',()=>{
  const view = {scale:1, project:([x,y]: readonly number[])=>({x,y})}
  const at = (site: number[]) => intersectionRing([a,{...b,site}],view)
  assert.equal(at([0,0,3]),null)
  const face = at([0,0,1]), edge = at([0,1,0])
  assert.ok(face && edge)
  close(face.minor,Math.sqrt(3)/2)
  close(edge.minor,0)
  close(edge.radius,Math.sqrt(3)/2)
})

test('unequal trial preserves momentum and energy under step refinement',()=>{
  const incoming = [a,{...b,energy:1.25,site:[0,4,0]}].map(r=>({
    ...r,position:r.site,vector:r.arrow,
  }))
  const trial = {driver:'overlap',range:'rims',duration:4,unit:1,incoming}
  const base = prepareEncounter(trial), refined = prepareEncounter(trial,2)
  for (const t of [0,1,2,3,4]) {
    const pair = base(t), reference = refined(t)
    close(pair[0].energy+pair[1].energy,2.25,1e-7)
    for (const [k,p] of pair.entries()) {
      same(p.site, reference[k].site, 1e-4)
      same(p.direction, reference[k].direction, 1e-4)
      close(p.direction.reduce((s,v,i)=>s+v*p.arrow[i],0),0)
    }
    for (const i of [0,1,2])
      close(pair.reduce((s,p)=>s+p.energy*p.direction[i],0),i===1 ? -.25 : 0)
  }
})

test('simultaneous sphere contacts are invariant under particle reordering',()=>{
  const incoming = [
    {position:[1.1,.5,0], vector:[-1,1,0], rate:-1, hand:1},
    {position:[-1.1,.5,0], vector:[-1,1,0], rate:-1, hand:1},
    {position:[0,-1.2,0], vector:[-1,-1,0], rate:-1, hand:1},
    {position:[0,0,-2.6], vector:[-1,1,0], rate:1, hand:-1},
  ].map(r=>({...r,direction:[0,0,r.rate],energy:1}))
  const trial = {duration:5,unit:1,driver:'overlap',range:'rims',incoming}
  const first = prepareEncounter(trial)
  const reverse = prepareEncounter({...trial,incoming:incoming.slice().reverse()})
  for (let i=0;i<=80;i++) {
    const rays = first(i/16), other = reverse(i/16).reverse()
    rays.forEach((r,k)=>{
      for (const key of ['arrow','site','direction'] as const) same(r[key],other[k][key],1e-8)
      close(r.energy,other[k].energy,1e-8)
    })
    for (let k=0;k<3;k++) {
      const momentum = rays.reduce((sum,r)=>sum+r.energy*r.direction[k],0)
      close(momentum,k===2 ? -2 : 0,1e-7)
    }
  }
})
