// Conditional elastic light-by-light scattering in Planck units, separate
// from N's free update. One-loop massless charged-fermion approximation,
// Bern et al. eqs. 2.3–2.5 https://arxiv.org/pdf/hep-ph/0109079
// For hard invariants large compared with active fermion masses squared.
// No absolute rate, mass thresholds, weak loops or product optical phase.
import {Event, Ray, encounter} from './collision.ts'
import type {Photon} from './sdk.ts'

const {PI, log, sqrt, hypot, cos, sin} = Math
const sum = (values:number[]) => values.reduce((x,y) => x+y,0)

// Squared amplitudes up to one factor, ordered hh, h-h, -hh, -h-h.
export function weights(c:number, same_hand:boolean) {
  const t = (c-1)/2, u = -(1+c)/2
  if (same_hand) {
    const r = log(t/u)
    const direct = -.5*(t*t+u*u)*(r*r+PI*PI) - (t-u)*r - 1
    return [direct**2,1,1,1]
  }
  function crossed(a:number,b:number) {
    const r = log(-a), f = (a*a+1)/(b*b), g = (a-1)/b
    return (-.5*f*r*r-g*r-1)**2 + (PI*(f*r+g))**2
  }
  // The first returned photon is leg 4 in the paper.
  return [1,crossed(t,u),crossed(u,t),1]
}

const distributions = new Map<boolean,number[]>()
function distribution(same:boolean) {
  const existing = distributions.get(same)
  if (existing) return existing
  // c = 1 - v² resolves the integrable forward log singularity.
  const cdf:number[] = []
  let total = 0
  for (let i=0; i<4096; i++) {
    const v = (i+.5)/4096
    total += v*sum(weights(1-v*v,same))
    cdf.push(total)
  }
  distributions.set(same,cdf)
  return cdf
}

// Preserve the original MT19937 reference events. Seed
// MT19937 with little-endian words and combine 27 + 26 bits per draw.
function seeded(seed:number) {
  if (!Number.isSafeInteger(seed)) throw RangeError('Expected an integer seed')
  const key = [Math.abs(seed) >>> 0]
  if (Math.abs(seed) >= 2**32) key.push(Math.floor(Math.abs(seed)/2**32))
  const state = new Uint32Array(624)
  state[0] = 19650218
  const mix = (i:number,m:number) => Math.imul(state[i] ^ (state[i] >>> 30),m)
  for (let i=1;i<624;i++) state[i] = mix(i-1,1812433253)+i
  let i = 1
  for (let k=0;k<624+623;k++) {
    const j = k%key.length
    state[i] = k<624 ? (state[i]^mix(i-1,1664525))+key[j]+j
                     : (state[i]^mix(i-1,1566083941))-i
    if (++i===624) {
      state[0] = state[623]
      i = 1
    }
  }
  state[0] = 0x80000000
  i = 0
  function word() {
    const pair = (state[i]&0x80000000) | (state[(i+1)%624]&0x7fffffff)
    let y = state[i] = state[(i+397)%624] ^ (pair>>>1) ^ ((pair&1) ? 0x9908b0df : 0)
    i = (i+1)%624
    y ^= y>>>11
    y ^= (y<<7)&0x9d2c5680
    y ^= (y<<15)&0xefc60000
    return y ^ (y>>>18)
  }
  return {random:() => ((word()>>>5)*2**26+(word()>>>6))/2**53}
}

export function draw(h1:number,h2:number,rng:{random:()=>number}):[number,number,[number,number]] {
  const same = h1===h2, cdf = distribution(same)
  const p = rng.random()*cdf[cdf.length-1]
  let i = 0, end = cdf.length
  while (i<end) {
    const mid = (i+end)>>>1
    if (cdf[mid]<=p) i = mid+1
    else end = mid
  }
  const lower = i ? cdf[i-1] : 0
  const v = (i+(p-lower)/(cdf[i]-lower))/cdf.length
  let c = Math.min(1-v*v,1-2**-53)
  if (rng.random()<.5) c = -c
  const phi = 2*PI*rng.random()
  const w = weights(c,same)
  let threshold = rng.random()*sum(w), index = 0
  while (index<3 && threshold>=w[index]) threshold -= w[index++]
  return [c,phi,[index&2 ? -h1 : h1,index&1 ? -h1 : h1]]
}

export function dot(a:number[],b:number[]) {
  return a.reduce((s,x,i)=>s+x*b[i],0)
}
export function unit(v:number[]) {
  const length = hypot(...v)
  return v.map(x=>x/length)
}
export function cross([x,y,z]:number[],[i,j,k]:number[]) {
  return [y*k-z*j,z*i-x*k,x*j-y*i]
}

export function scatter(a:Photon,b:Photon,{seed}:{seed:number}) {
  const [dt,site,first,second] = encounter(a,b)
  // Boost to the pair rest frame, where energies are M/2.
  const mass = sqrt(a.E)*sqrt(b.E)*sqrt(2*(1-dot(first.direction,second.direction)))
  const total = a.E+b.E
  if (!(mass>0 && Number.isFinite(mass) && Number.isFinite(total)))
    throw RangeError('Energy outside numerical range for collision')
  const other = second.momentum
  const momentum = first.momentum.map((x,i)=>x+other[i])
  const axis = unit(first.momentum.map((x,i)=>x-(a.E+mass/2)*momentum[i]/(total+mass)))
  const least = axis.map(Math.abs).indexOf(Math.min(...axis.map(Math.abs)))
  const u = unit(cross(axis,axis.map((_,i)=>Number(i===least))))
  const v = cross(axis,u)
  const [c,phi,hands] = draw(first.hand,second.hand,seeded(seed))
  const normal = axis.map((z,i)=>c*z+sqrt(1-c*c)*(cos(phi)*u[i]+sin(phi)*v[i]))
  function boost(sign:number,hand:number) {
    const shift = 1+sign*dot(normal,momentum)/(total+mass)
    const lab = normal.map((d,i)=>(sign*mass*d+shift*momentum[i])/2)
    return new Ray(hypot(...lab),unit(lab),hand)
  }
  return new Event(dt,site,[first,second],[boost(1,hands[0]),boost(-1,hands[1])],
    Math.acos(Math.abs(c))*180/PI,'QED reference')
}
