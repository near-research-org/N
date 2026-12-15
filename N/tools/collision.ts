// Use --probe to inspect contact without choosing a scattering channel.
import {extname, resolve} from 'node:path'
import {parseArgs} from 'node:util'
import {Photon} from './sdk.ts'
import {Contact, Edge} from './photon_fields.ts'
import {scatter} from '../renderer/src/scattering.ts'
import {writeViewer} from './photon-run.ts'
import * as qed from './qed.ts'

export class Ray {
  readonly energy:number
  readonly direction:number[]
  readonly hand:number
  readonly vector:number[] | null
  readonly rate:number | null

  constructor(energy:number,direction:number[],hand:number,vector:number[]|null=null,rate:number|null=null) {
    this.energy = energy
    this.direction = direction
    this.hand = hand
    this.vector = vector
    this.rate = rate
  }
  get momentum() { return this.direction.map(x=>x*this.energy) }
  // Flight angles to +x, +y, +z in degrees, independent of optical phase.
  get angles() {
    return this.direction.map(x=>Math.acos(Math.max(-1,Math.min(x,1)))*180/Math.PI)
  }
}

type Pair = [Ray,Ray]
export class Event {
  readonly meeting:number
  readonly position:number[]
  readonly incoming:Pair
  readonly outgoing:Pair
  readonly angle:number
  readonly model:string

  constructor(meeting:number,position:number[],incoming:Pair,outgoing:Pair,angle:number,model:string) {
    this.meeting = meeting
    this.position = position
    this.incoming = incoming
    this.outgoing = outgoing
    this.angle = angle
    this.model = model
  }
  at(elapsed:number):[number[],Ray][] {
    if (!Number.isFinite(elapsed) || elapsed<0) throw RangeError('Expected a finite nonnegative interval')
    const rays = elapsed<this.meeting ? this.incoming : this.outgoing
    return rays.map(r=>[this.position.map((x,i)=>x+(elapsed-this.meeting)*r.direction[i]),r])
  }
  snapshot() {
    return {...this,incoming:this.incoming.map(r=>({...r})),outgoing:this.outgoing.map(r=>({...r}))}
  }
}

export function encounter(a:Photon,b:Photon):[number,number[],Ray,Ray] {
  function incoming(p:Photon) {
    if (Math.abs(p.t)!==1) throw RangeError('Collision requires full-speed photons (t = 0° or 180°)')
    return new Ray(p.E,p.direction.map(x=>p.t*x || 0),p.hand,[p.x,p.y,p.z],p.t)
  }
  const first = incoming(a), second = incoming(b)
  const gap = a.position.map((x,i)=>b.position[i]-x)
  const dv = first.direction.map((x,i)=>x-second.direction[i])
  if (!dv.some(Boolean)) throw RangeError('Parallel photons have no unique collision')
  const speeds = dv.map(Math.abs)
  const i = speeds.indexOf(Math.max(...speeds))
  const dt = gap[i]/dv[i]
  if (!(dt>0 && Number.isFinite(dt)) || gap.some((x,j)=>x!==dt*dv[j]))
    throw RangeError('Photon centres must meet at the same future instant')
  return [dt,a.position.map((x,j)=>x+dt*first.direction[j]),first,second]
}

export function contact(a:Photon,b:Photon) {
  const [dt,site,first,second] = encounter(a,b)
  if (a.direction.some((x,i)=>x!==b.direction[i]))
    throw RangeError('Field overlap requires opposite headings')
  // Only the structural edge is periodic. Keep the optical clock intact.
  const edge = (p:Photon)=>Edge.from_sample(p.sample({until:0,start:p.t*(dt%4)})[0])
  return new Contact(dt,site,[edge(a),edge(b)],[first.energy,second.energy])
}

export class Overlap {
  readonly site:number[]
  readonly first:number[]
  readonly second:number[]
  constructor(site:number[],first:number[],second:number[]) {
    this.site = site
    this.first = first
    this.second = second
  }
}

export function overlap(a:Photon,b:Photon) {
  const hit = contact(a,b)
  const [first,second] = hit.fields
  return new Overlap(hit.site,first,second)
}

export function right_angle(a:Photon,b:Photon,{html,readouts=true}:{html?:string,readouts?:boolean}={}) {
  const [dt,site,first,second] = encounter(a,b)
  const event = new Event(dt,site,[first,second],scatter_rays(first,second),90,'N · 90° channel')
  return export_event(event,html,{readouts})
}

// The caller checks coincidence. This channel supplies no outgoing phase.
export function scatter_rays(first:Ray,second:Ray):Pair {
  const d = first.direction
  if (d.length!==3 || d.filter(x=>x===0).length!==2 || !d.some(x=>Math.abs(x)===1)
      || second.direction.length!==3 || d.some((x,i)=>x!==-second.direction[i]))
    throw RangeError('The N right-angle channel requires head-on travel along an axis')
  const axis = d.findIndex(Boolean), sign = d[axis]
  const legs = scatter(first.energy,second.energy)
  // Rotate the renderer's +y/-y channel to the prepared axis.
  function orient({energy,direction:[x,y]}:typeof legs[number],hand:number) {
    const direction = [0,0,0]
    direction[axis] = sign*y || 0
    direction[(axis+2)%3] = sign*x
    return new Ray(energy,direction,hand)
  }
  return [orient(legs[0],first.hand),orient(legs[1],second.hand)]
}

export function export_event(event:Event,html?:string,{readouts=true}={}) {
  if (typeof readouts!=='boolean') throw TypeError('readouts must be true or false')
  if (html!==undefined) {
    if (extname(html).toLowerCase()!=='.html') throw RangeError('use an .html output path')
    writeViewer({html:resolve(html),collision:event.snapshot(),readouts})
  }
  return event
}

export const a = Photon.from_degrees({position:[0,-5,0],t:0,x:135,y:90,z:135,E:1})
export const b = Photon.from_degrees({position:[0,5,0],t:180,x:45,y:90,z:135,E:1})
const signed = (h:number)=>h>0 ? '+'+h : String(h)

export function probe(left:Photon,right:Photon) {
  const hit = contact(left,right)
  console.log('Meet at',hit.site,'after',hit.meeting,'Planck times')
  console.log('Combined structural fields',...hit.fields)
  const l = left.wave_at(hit.meeting,hit.site), r = right.wave_at(hit.meeting,hit.site)
  console.log('Combined optical fields',...l.fields.combined(r.fields))
  console.log('Directions from reusing the four endpoints')
  for (const [p,q] of hit.pairings()) console.log(' ',p.direction,q.direction)
  console.log('Optical matches and differences from incoming derivatives')
  console.log('  axis                     hands       time         space')
  for (const match of hit.compare(l,r)) {
    const [p,q] = match.modes
    console.log(' ',JSON.stringify(p.direction).padEnd(24),signed(p.hand),signed(q.hand),
      match.time_error.toPrecision(5).padStart(13),match.space_error.toPrecision(5).padStart(13))
  }
}

export function export_examples() {
  console.log(overlap(a,b))
  const channel = right_angle(a,b,{html:resolve(import.meta.dirname,'../collision.html')})
  const reference = qed.scatter(new Photon({...a,energy:1e-18}),new Photon({...b,energy:1e-18}),{seed:0})
  export_event(reference,resolve(import.meta.dirname,'../reference.html'))
  for (const event of [channel,reference]) {
    console.log(event.model,'  folded angle',event.angle.toFixed(2)+'°')
    for (const [site,ray] of event.at(2*event.meeting))
      console.log('site',site,'  E',ray.energy.toPrecision(5),'  hand',signed(ray.hand),
        '  flight',...ray.angles.map(v=>v.toFixed(2)+'°'))
  }
}

if (import.meta.main) {
  const {values} = parseArgs({options:{probe:{type:'boolean'},help:{type:'boolean',short:'h'}}})
  if (values.help) console.log('Use --probe to inspect contact without exporting the channel and QED reference.')
  else if (values.probe) probe(a,b)
  else export_examples()
}
