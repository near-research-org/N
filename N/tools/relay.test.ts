import {test} from 'node:test'
import assert from 'node:assert/strict'
import {Ray, right_angle, scatter_rays} from './collision.ts'
import {A,a,b,trial,readings,sources} from '../experiments/relay.ts'

test('relay reuses the original outgoing ray at tick ten',t=>{
  const collide = t.mock.fn(scatter_rays)
  const frames = trial([1,1,1],'presence','turn',collide)
  assert.deepEqual(frames.flatMap(([,hits],i)=>hits.length ? [i] : []),[5,10])
  const [link,out] = readings(frames)
  assert.ok(link)
  assert.deepEqual(link,right_angle(a,b).outgoing[0])
  assert.equal(link,collide.mock.calls[1].arguments[0])
  assert.deepEqual(out,new Ray(1,[0,0,1],link.hand))
})

function total(items:Ray[]) {
  return items.reduce((sum,r)=>{
    const values = [r.energy,...r.momentum]
    return sum.map((x,i)=>x+values[i])
  },[0,0,0,0])
}

test('relay readings and conservation for every input',()=>{
  for (let i=0;i<8;i++) {
    const bits = [i>>2,(i>>1)&1,i&1]
    for (const mode of ['presence','hand']) for (const channel of ['straight','turn']) {
      const frames = trial(bits,mode,channel)
      const [link,out] = readings(frames)
      if (channel==='straight') {
        assert.equal(link,null)
        assert.equal(out,null)
      } else if (mode==='presence') {
        assert.equal(!!link,bits.slice(0,2).every(Boolean))
        assert.equal(!!out,bits.every(Boolean))
      } else {
        assert.equal(link?.hand,2*bits[0]-1)
        assert.equal(out?.hand,2*bits[0]-1)
      }
      frames.forEach(([rays],tick)=>{
        const initial = sources.slice(0,tick>=5 ? 3 : 2)
          .filter((_,j)=>mode==='hand' || bits[j]).map(([,,ray])=>ray)
        assert.equal(rays.size,initial.length)
        assert.deepEqual(total([...rays.values()].map(([,r])=>r)),total(initial))
      })
    }
  }
})

test('relay requires opposite axis-aligned rays',()=>{
  assert.throws(()=>scatter_rays(A,A),RangeError)
  assert.throws(()=>scatter_rays(new Ray(1,[.6,.8,0],1),new Ray(1,[-.6,-.8,0],1)),RangeError)
})
