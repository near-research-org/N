import test from 'node:test'
import assert from 'node:assert/strict'
import { graph } from './graph.ts'
import { trace } from './studies.ts'
import { flight, lattice, focusScale } from '../renderer/src/flight.ts'

const w = 1280, h = 720
const anchor = { x:w/2, y:h/2 }
const camera = { x:0, y:0, zoom:1 }
const close = (a: number,b: number) => assert.ok(Math.abs(a-b) < 1e-8, a+' ≠ '+b)
function onLine({ x,y }: typeof anchor, { from:a, to:b }: { from: typeof anchor, to: typeof anchor }) {
  close((x-a.x)*(b.y-a.y), (y-a.y)*(b.x-a.x))
}

function flightFrames(root: string) {
  return [...trace(graph(), { root })].map(frame => {
    assert.ok(frame.ray)
    return { ...frame, ray: frame.ray }
  })
}

test('one step of either ray reaches the next Planck line, also in follow mode', () => {
  for (const root of ['photon','motion']) {
    const frames = flightFrames(root)
    for (const follow of [false,true]) {
      for (const frame of frames) {
        const view = flight(frames, frame, camera, follow, anchor, 40)
        const { lines, stride, plane } = lattice(view,w,h)
        assert.deepEqual(plane,[1,2])
        assert.equal(stride,1)
        const y = frame.time === 0 ? 0 : frame.time*(root === 'photon' ? 1 : -1)
        const lineAt = (axis: number, value: number) => {
          const line = lines.find(line => line.axis === axis && line.value === value)
          assert.ok(line)
          return line
        }
        const column = (n: number) => lineAt(1,n)
        onLine(view.current,column(y))
        onLine(view.current,lineAt(2,0))
        onLine(view.origin,column(0))
        close(column(1).from.x - column(0).from.x, 40*Math.cos(.27))
        if (follow) assert.deepEqual(view.current,anchor)
      }
    }
  }
})

test('the grid stays put while the photon moves with a fixed camera at any angle', () => {
  const frames = flightFrames('photon')
  for (const [x,y,zoom] of [[0,0,1],[1.4,.66,.5],[Math.PI/2+.27,-.32,1],[.27,Math.PI/2-.32,1.5]]) {
    const grids = frames.map(f=>lattice(flight(frames,f,{x,y,zoom},false,anchor,40),w,h))
    assert.deepEqual(grids.at(-1),grids[0])
    assert.ok(grids[0].lines.length > 0)
    for (const { from, to } of grids[0].lines) {
      assert.ok([from.x,from.y,to.x,to.y].every(Number.isFinite))
    }
  }
})

test('zoom changes the projection while the physical lattice stays integral', () => {
  const frames = flightFrames('motion')
  for (const zoom of [.25,1,2,60]) {
    const view = flight(frames, frames[3], { x:.27, y:-.32, zoom }, true, anchor, 20)
    const { stride, lines } = lattice(view,w,h)
    assert.equal(stride, zoom < 1 ? 2 : 1)
    for (const line of lines) {
      assert.equal(Math.abs(line.value%stride),0)
      if (line.axis === 1) close(line.from.x, anchor.x + (line.value+3)*20*zoom)
      if (line.axis === 2) close(line.from.y, anchor.y - line.value*20*zoom)
    }
  }
})

test('focusing an outer symbol keeps the opposite edge clear of playback', () => {
  const points = [{x:300,y:150,r:23},{x:510,y:360,r:23},{x:300,y:570,r:23}]
  const fit = focusScale(points,points[0],w,h,1)
  assert.ok(fit > 0 && fit < 1)
  assert.ok(h/2 + (420 + 23)*fit < h-92)
  close(focusScale(points,points[2],w,h,1),fit)
  close(focusScale(points,points[1],w,h,1),1)
  const zoomed = points.map(({x,y,r}) => ({x:2*x+10, y:2*y-40, r:2*r}))
  close(focusScale(zoomed,zoomed[0],w,h,2),fit)
})
