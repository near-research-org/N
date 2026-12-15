import test from 'node:test'
import assert from 'node:assert/strict'
import {
  defaultDirection, unitDirection, transverseVector, rotateAbout, orientPhoton,
  orientVector, unorientVector, frameHeadings,
} from '../renderer/src/photon-basis.ts'
import { cross } from './transport.ts'
import { photonScene } from './photon.ts'
import { photonView, flightFrame, photonEnergy, continuousPhoton } from '../renderer/src/photon.ts'

const x = [1,0,0], y = [0,1,0], z = [0,0,1]
const axes = [x,y,z,[0,-1,0],[2,-3,4],[-1e-9,-1,2e-9]]
const dot = (a: readonly number[],b: readonly number[]) => a.reduce((sum,v,i) => sum+v*b[i],0)
const close = (a: number,b: number) => assert.ok(Math.abs(a-b)<1e-12, `${a} ≠ ${b}`)
const near = (a: readonly number[],b: readonly number[]) => a.forEach((v,i) => close(v,b[i]))

test('direction normalizes finite nonzero triples without disturbing the default', () => {
  assert.deepEqual(defaultDirection,y)
  near(unitDirection([3,0,4]),[.6,0,.8])
  for (const n of [Number.MIN_VALUE,Number.MAX_VALUE])
    near(unitDirection([n,n,0]),[Math.SQRT1_2,Math.SQRT1_2,0])
  for (const v of [null,[],[1,2],[1,2,3,4],[0,0,0],[0,1,NaN],[1,Infinity,2],[0,'1',0]])
    assert.throws(()=>unitDirection(v),RangeError)
})

test('local +Y transports by a proper rotation and its inverse undoes it', () => {
  const v = [-1,7,5]
  assert.deepEqual(orientVector(v,y),v)
  near(orientVector(x,[2,0,0]),[0,-1,0])
  near(orientVector(v,[0,-2,0]),[-1,-7,-5])
  for (const d of axes) {
    const [i,j,k] = [x,y,z].map(a=>orientVector(a,d))
    near(j,unitDirection(d))
    near(cross(i,j),k)
    near(unorientVector(orientVector(v,d),d),v)
    close(Math.hypot(...orientVector(v,d)),Math.hypot(...v))
  }
})

test('rotation is right handed and commutes with transporting the whole frame', () => {
  near(rotateAbout(x,[0,4,0],Math.PI/2),[0,0,-1])
  near(rotateAbout(x,[1,1,1],2*Math.PI/3),y)
  for (const d of axes) {
    const v = [2,-3,4]
    near(rotateAbout(orientVector(v,d),d,-.7),orientVector(rotateAbout(v,y,-.7),d))
  }
})

test('projection preserves length, including parallel and antiparallel seeds', () => {
  near(transverseVector([3,12,4],y),[7.8,0,10.4])
  for (const d of axes) for (const v of [d,d.map(n=>-3*n),[2,1,-3]]) {
    const a = transverseVector(v,d)
    close(dot(a,unitDirection(d)),0)
    close(Math.hypot(...a),Math.hypot(...v))
    near(transverseVector(a,d),a)
    assert.deepEqual(transverseVector(v,d),a)
  }
})

test('headings form the requested right-handed pair and reject a longitudinal seed', () => {
  assert.deepEqual(frameHeadings([0,0,2],[0,4,0]),{first:z,second:x,direction:y})
  for (const d of axes) {
    const seed = transverseVector([1,4,3],d)
    const {first,second,direction} = frameHeadings(seed,d)
    near(first,unitDirection(seed))
    near(cross(first,second),direction)
    close(Math.hypot(...second),1)
  }
  assert.doesNotThrow(()=>frameHeadings([1e6,1e-7,0],y))
  for (const v of [[0,0,0],[1,1e-9,0],y,[NaN,0,1]])
    assert.throws(()=>frameHeadings(v,y),RangeError)
})

test('the entire photon, both hands and every sampled edge follow the prepared ray', () => {
  const seed = photonScene({root:'photon'})
  assert.equal(orientPhoton(seed,y),seed)
  for (const d of axes) {
    const scene = orientPhoton(seed,d)
    for (const series of [scene.frames,scene.oppositeFrames]) {
      const n = unitDirection(d)
      for (const time of [-10.75,0,1,2.25,27.5]) {
        const f = flightFrame(series,time)
        const {edge,site} = continuousPhoton(f,time-f.time)
        near(site,n.map(v=>v*time))
        near(edge[1].map((x,i)=>(x-edge[0][i])/2),[0,...n])
        near(cross(f.frame.first,f.frame.second),n)
        close(dot(f.frame.first,f.frame.second),0)
        near(f.ray.velocityOverC,n)
      }
    }
  }
  assert.deepEqual(seed.frames[1].ray.displacement,y)
})

test('a +x flight and quarter turn land on the expected world axes on screen', () => {
  const scene = orientPhoton(photonScene({root:'photon'}),x)
  for (const series of [scene.frames,scene.oppositeFrames]) {
    const frame = series[1]
    for (const target of [null,'photon']) {
      const camera = {x:0,y:0,dx:0,dy:0,zoom:1,target}
      const shot = photonView(scene,frame,camera,680,800,0,photonEnergy(Math.PI/2),y)
      const {view,trail,radius} = shot
      const center = view.project(x)
      close(view.current.x,center.x)
      close(view.current.y,center.y)
      close(trail[0].x,center.x+frame.handedness*radius*view.axes[2].x)
      close(trail[0].y,center.y+frame.handedness*radius*view.axes[2].y)
      close(trail[trail.length-1].center.x,view.origin.x)
      close(trail[trail.length-1].center.y,view.origin.y)
    }
  }
})

import { photonFromVector } from '../renderer/src/photon-basis.ts'
import { photonStep } from './photon.ts'
import { editPhotonAngle } from '../renderer/src/photon-angles.ts'
import { primeOf } from '../renderer/src/hurwitz.ts'

test('decode every packed frame against XY and YX on the original edge', () => {
  const seed = photonScene({root:'photon'})
  assert.equal(photonFromVector(seed,[-1,0,-1]),seed)
  for (const a of [-1,0,1]) for (const b of [-1,0,1]) for (const c of [-1,0,1]) {
    const p = [a,b,c]
    if (dot(p,p) !== 2) continue
    const scene = photonFromVector(seed,p)
    for (const sign of [1,-1]) {
      const d = p.map(v=>sign*(1-v*v))
      for (const [order,series] of [['xy',scene.frames],['yx',scene.oppositeFrames]] as const) {
        const f = series[0]
        near(primeOf(f),[0,...p])
        near(f.ray.velocityOverC.map(v=>v*sign),d)
        const actual = photonStep(f.edge,[0,0,0],order)
        near(actual.nextPrime,primeOf(series[1]))
        near(actual.nextSite,series[1].ray.displacement)
        near(actual.nextEdge.flat(),series[1].edge.flat())
        const next = flightFrame(series,sign)
        near(next.ray.displacement,d)
        near(primeOf(next),[0,...cross(p,d).map(v => order === 'xy' ? v : -v)])
      }
    }
  }
})

test('moving the quarter turn moves the axis, continuous edits preserve the plane', () => {
  const seed = photonScene({root:'photon'})
  const vector = editPhotonAngle([-1,0,-1],0,.25)
  assert.deepEqual(vector,[0,-1,-1])
  const tilted = editPhotonAngle(vector,1,1/6)
  for (const v of [vector,tilted]) {
    const scene = photonFromVector(seed,v)
    near(scene.frames[1].ray.displacement,x)
    near(primeOf(scene.frames[0]),[0,...v])
    near(flightFrame(scene.frames,-1).ray.displacement,[-1,0,0])
  }
  assert.deepEqual(editPhotonAngle(vector,1,.25),[-1,0,-1])
  for (const v of [[0,0,0],[1,0,0],[1,1,1]]) assert.throws(()=>photonFromVector(seed,v))
})
