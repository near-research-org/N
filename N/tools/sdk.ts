// The experiment API and the viewer sample the same prepared trajectory.
// Local time is signed. Length, energy and elapsed time use Planck units.
import catalogue from './catalogue.json' with {type:'json'}
import { optical_mode } from './photon_fields.ts'
import { sampleMotion, samplePhotons, writeViewer, type Interval } from './photon-run.ts'
import { _symbol_preparations } from './symbols.ts'

export class Frame extends Array<number> {
  static get [Symbol.species]() { return Array }
  constructor(t:number,x:number,y:number,z:number) {
    super(t,x,y,z)
    Object.freeze(this)
  }
  get t() {return this[0]}
  get x() {return this[1]}
  get y() {return this[2]}
  get z() {return this[3]}
}

export class Hurwitz extends Frame {
  constructor(t:number,x:number,y:number,z:number) {
    super(t,x,y,z)
    if (arguments.length!==4 || !this.every(Number.isFinite) ||
        !Number.isInteger(2*t) || !this.every(v=>v-Math.floor(v)===t-Math.floor(t)))
      throw RangeError('Hurwitz coordinates must be all integers or all half-integers')
  }
}

// These are doubled coordinates, in the original declaration order.
export const CATALOGUE = Object.freeze(catalogue.map(([t,x,y,z])=>new Hurwitz(t,x,y,z)))
const frameOf = ([t,x,y,z]:number[]) => new Frame(t,x,y,z)
const degrees = (angle:number)=>angle*180/Math.PI

export class MotionSample {
  readonly t:number
  readonly site:number[]
  readonly frame:Frame
  readonly energy:number
  readonly arrow:number[]
  constructor(t:number,site:number[],frame:number[],energy:number,arrow:number[]) {
    this.t=t
    this.site=site
    this.frame=frameOf(frame)
    this.energy=energy
    this.arrow=arrow
  }
  get E() {return this.energy}
  get Q() {return frameOf([this.energy*this.frame.t,...this.arrow])}
  get angles() {
    const [x,y,z] = this.arrow
    return new Frame(degrees(Math.acos(this.frame.t)),
      degrees(Math.atan2(Math.hypot(y,z),x)),degrees(Math.atan2(Math.hypot(x,z),y)),
      degrees(Math.atan2(Math.hypot(x,y),z)))
  }
}

export class Sample extends MotionSample {
  readonly x2:number[]
  readonly y2:number[]
  readonly h:number
  constructor(t:number,x2:number[],y2:number[],site:number[],h:number,frame:number[],energy:number,arrow:number[]) {
    super(t,site,frame,energy,arrow)
    this.x2=x2
    this.y2=y2
    this.h=h
  }
  get q1() {return frameOf(this.x2.map(v=>v/2))}
  get q2() {return frameOf(this.y2.map(v=>v/2))}
  get mode() {return optical_mode(this)}
}

function site(position:readonly number[]) {
  if (!Array.isArray(position) || position.length!==3 || !position.every(Number.isFinite))
    throw TypeError('Expected three finite site coordinates')
  const result=position.slice()
  Object.freeze(result)
  return result
}

function validateEnergy(energy:number) {
  if (!(Number.isFinite(energy) && energy>0)) throw RangeError('Energy must be positive and finite')
  return energy
}

interface SampleOptions {
  start?:number
  until?:number
  every?:number
  html?:string
  readouts?:boolean
}
function validate({start,until,every,readouts}:Required<Omit<SampleOptions,'html'>>) {
  if (!Number.isFinite(start) || !Number.isFinite(until) || until<0 || !Number.isFinite(every) || every<=0)
    throw RangeError('Expected a finite start, nonnegative duration and positive interval')
  if (typeof readouts!=='boolean') throw TypeError('Expected a boolean readout preference')
}

export interface PhotonOptions {
  t?:number
  x?:number
  y?:number
  z?:number
  E?:number
  energy?:number
  hand?:number
  position?:readonly number[]
}
export class Photon {
  readonly hand:number
  readonly energy:number
  readonly t:number
  readonly x:number
  readonly y:number
  readonly z:number
  readonly position:number[]
  constructor({hand=-1,energy,E,t=1,x=-1,y=0,z=-1,position=[0,0,0]}:PhotonOptions={}) {
    if (hand!==-1 && hand!==1) throw RangeError('Expected hand -1 or 1')
    if (!Number.isFinite(t) || Math.abs(t)>1) throw RangeError('Expected signed local rate between -1 and 1')
    if (![x,y,z].every(Number.isFinite) || !Number.isFinite(Math.hypot(x,y,z)) || [x,y,z].filter(v=>v===0).length!==1)
      throw RangeError('A prepared photon needs exactly one zero spatial component')
    if (E!==undefined && energy!==undefined && Object.hasOwn(arguments[0],'E')) throw TypeError('Specify E or energy only once')
    this.energy=validateEnergy(energy??E??1)
    this.hand=hand
    this.t=t
    this.x=x
    this.y=y
    this.z=z
    this.position=site(position)
    Object.freeze(this)
  }

  static from_degrees({t=0,x=135,y=90,z=135,E=1,hand=-1,position}:Omit<PhotonOptions,'energy'>={}) {
    function component(a:number) {
      if (!(a>=0 && a<=180)) throw RangeError('Expected angles between 0 and 180 degrees')
      return a===90 ? 0 : Math.cos(a*Math.PI/180)
    }
    const vector=[x,y,z].map(component)
    if (Math.abs(Math.hypot(...vector)-1)>1e-9) throw RangeError('Spatial angles must describe one unit direction')
    const [a,b,c]=[x,y,z].map((v,i)=>v===45?1:v===135?-1:vector[i]*Math.SQRT2)
    return new Photon({t:component(t),x:a,y:b,z:c,hand,E,position})
  }

  static pointer({start_degrees,rotation_degrees,position}:{
    start_degrees:number,rotation_degrees:number,position?:readonly number[]
  }) {
    const angle=start_degrees*Math.PI/180
    return new Photon({x:Math.cos(angle),y:0,z:Math.sin(angle),energy:Math.abs(rotation_degrees)*Math.PI/180,
      hand:rotation_degrees>0?-1:1,position})
  }

  get direction() {return [this.x,this.y,this.z].map(v=>Number(v===0))}
  get E() {return this.energy}
  wave_at(elapsed:number,location:readonly number[]) {
    if (Math.abs(this.t)!==1 || !Number.isFinite(elapsed)) throw RangeError('Expected full speed and finite time')
    const d=this.direction
    const distance=site(location).reduce((s,x,i)=>s+(x-this.position[i])*d[i],0)
    return this.sample({until:0,start:this.t*elapsed-distance})[0].mode
  }
  _preparation() {
    const {hand,energy,t:rate,x,y,z,position}=this
    return {hand,energy,rate,vector:[x,y,z],position}
  }
  sample({start=0,until=8,every=.25,html,readouts=true}:SampleOptions={}): Sample[] {
    validate({start,until,every,readouts})
    if (html!==undefined) writeViewer({...this._preparation(),start,until,html,readouts,symbols:_symbol_preparations()})
    return [...stream(this,{start,until,every})]
  }
}

export function photon(options:PhotonOptions={}) {return new Photon(options)}

export class Particle {
  readonly q:Hurwitz
  readonly position:number[]
  readonly E:number
  readonly label:string
  constructor(q:readonly number[],position:readonly number[]=[0,0,0],E=1,label='') {
    if (!Array.isArray(q) || q.length!==4) throw TypeError('Expected one Hurwitz number (t,x,y,z)')
    this.q=new Hurwitz(q[0],q[1],q[2],q[3])
    this.position=site(position)
    this.E=validateEnergy(E)
    this.label=label
    Object.freeze(this)
  }
  _preparation() {return {hurwitz:this.q,energy:this.E,position:this.position}}
  sample({start=0,until=4,every=1,html,readouts=true}:SampleOptions={}) {
    validate({start,until,every,readouts})
    if (html!==undefined) {
      const label=this.label || '('+this.q.join(', ')+')'
      const symbols={..._symbol_preparations(),[label]:this._preparation()}
      writeViewer({...this._preparation(),start,html,readouts,label,symbols})
    }
    return [...stream(this,{start,until,every})]
  }
}

// Without a duration, the caller can stop at the first observed event.
export function stream(body:Photon,interval:Interval):Generator<Sample>
export function stream(body:Particle|Photon,interval:Interval):Generator<MotionSample>
export function* stream(body:Particle|Photon,interval:Interval) {
  if (body instanceof Photon) {
    for (const [t,x,y,site,h,frame,arrow] of samplePhotons(body._preparation(),interval))
      yield new Sample(t,x,y,site,h,frame,body.E,arrow)
  } else {
    for (const [t,site,frame,arrow] of sampleMotion(body._preparation(),interval))
      yield new MotionSample(t,site,frame,body.E,arrow)
  }
}
