import { paintGlass, paintReflection } from './glass.mjs'
import { flight, drawGrid, projection } from './flight.mjs'
import { defaultVector, primeOf } from './hurwitz.mjs'
import { defaultDirection, rotateAbout, orientVector, packedAxis } from './photon-basis.mjs'
import { encounterAt, encounterSteps } from './encounter.mjs'
import { feedbackTrajectory } from './feedback.mjs'
import { cross, squared } from '../../tools/transport.mjs'
import { basis, energyPower, eventAt, meeting, phaseAdvance } from './scattering.mjs'

const { min, max, abs, hypot, PI } = Math

// E_P = ℏ/t_P. For positive optical frequency E/E_P = ω t_P.
// The ray traverses one ℓ_P in one t_P, so its pitch is 2π/(E/E_P).
export function photonEnergy(planckEnergy) {
  if (!(planckEnergy > 0 && Number.isFinite(planckEnergy))) throw RangeError('Expected positive energy')
  const cyclesPerTick = planckEnergy/(2*PI)
  return {planckEnergy, cyclesPerTick, wavelength:2*PI/planckEnergy}
}

export const initialEnergy = photonEnergy(1)

// Allow decimal and scientific notation. Zero is outside the k > 0 ray.
export function parseEnergy(text) {
  if (!/^\+?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?$/.test(text.trim())) return null
  const value = Number(text)
  return value > 0 && Number.isFinite(value) ? value : null
}

// Relative false colour, with one turn per tick as the middle of the
// scale. Planck-scale photons are far outside human colour vision.
export function spectrum(energy, dark) {
  const u = 1/(1+energy.wavelength**2)
  const hue = 285*u-10
  const middle = 1-Math.abs(2*u-1)
  return {
    position: u,
    ink:   `hsl(${hue} 92% ${dark ? 68+middle*5 : 44-middle*12}%)`,
    glow:  `hsl(${hue} 100% ${dark ? 61 : 52}%)`,
    core:  `hsl(${hue} 100% ${dark ? 86 : 47-middle*13}%)`,
  }
}

// A projected direction is dimensionless. It positions the highlights
// inside a single point marker, never the location of that marker.
function direction(axes, [,i,j,k]) {
  return {
    x: i*axes[0].x + j*axes[1].x + k*axes[2].x,
    y: i*axes[0].y + j*axes[1].y + k*axes[2].y,
  }
}

// The arrow follows the projected phase. At an exact
// end-on view there is no projected direction to mark.
function radial({x,y}) {
  const length = hypot(x,y)
  return length < 1e-8 ? null : {x:x/length, y:y/length}
}

// The free arrow has length E in playground units. A tilt along the ray
// stays fixed, so only the transverse part sweeps a circle.
export function opticalOrbit(vector, hand, axis = defaultDirection) {
  const length = hypot(...vector)
  if (!(length > 0 && Number.isFinite(length))) throw RangeError('Expected a nonzero finite direction')
  const unit = vector.map(x => x/length)
  return angle => rotateAbout(unit,axis,hand*angle)
}

// PhotonRoll.compass / travel: the vector part of the ordered product
// (change per radian) * spin, divided by the squared spin length.
// The signed local clock already accounts for the sense of traversal.
function spinTransport(vector, turn, position, energy) {
  // Scaling cancels in the quotient. Keep the two products in range.
  const scale = max(...vector.map(abs)) || 1
  const spin = vector.map(x => x/scale)
  const density = squared(spin)
  const product = (a,b) => cross(a,b).map(x => density ? x/density : 0)
  const tangent = cross(spin,turn) // derivative of rotateAbout(spin,turn,-phase)
  const direction = product(tangent,spin)

  // Integrate the product exactly. The rotating part contributes a
  // constant flux. A component parallel to the turn stays unchanged,
  // so its contribution integrates to the change of spin times that component.
  const transverse = cross(turn,tangent)
  const parallel = spin.map((x,i) => x-transverse[i])
  const tilted = parallel.some(Boolean)
  const drift = tilted ? product(tangent,transverse) : direction
  function siteAt(time) {
    const site = position.map((p,i) => p+drift[i]*time)
    if (!tilted) return site
    const next = rotateAbout(spin,turn,-phaseAdvance(energy,time))
    const delta = product(next.map((x,i) => x-spin[i]),parallel)
    return site.map((x,i) => x+delta[i]/energy)
  }
  const directionAt = time => tilted
    ? rotateAbout(direction,turn,-phaseAdvance(energy,time)) : direction
  return {direction,directionAt,siteAt}
}

export function hurwitzTrajectory([rate,...v], position, energy) {
  // Preserve the SDK's spin basis. Only the ordered product moves the site.
  const turn = packedAxis(v) ?? defaultDirection
  const {direction,directionAt,siteAt} = spinTransport(v,turn,position,energy)
  const orbit = v.some(Boolean) ? opticalOrbit(v,-1,turn) : () => [0,0,0]
  function read(time) {
    const angle = phaseAdvance(energy,time)
    const frame = [rate,...rotateAbout(v,turn,-angle)]
    const site = siteAt(time)
    const arrow = orbit(angle).map(x => energy*x)
    return {frame,site,arrow}
  }
  return {rate,direction,directionAt,orbit,siteAt,read}
}

export function hurwitzScene(scene, position, energy) {
  const free = hurwitzTrajectory(scene.hurwitz,position,energy)
  const trajectory = scene.feedback ? feedbackTrajectory(free,energy,scene.feedback) : free
  const ray = {displacement:position, velocityOverC:trajectory.direction}
  return {...scene,trajectory,frames:[{time:0,ray}]}
}

// Reconstruct a finite trail. The scattering scene keeps its own pair
// of transverse primes and fixed display scale.
function phaseHistory(view, site, prime, next, time, theta, energy, radius, orbit, traceSite) {
  // Bound the trail in time and turns, independently of input energy.
  const span = min(abs(time),4,1+.75*energy.wavelength,3*energy.wavelength)
  const count = span ? Math.ceil(max(36,span*energy.cyclesPerTick*96)) : 0
  const p = !orbit && direction(view.axes,prime), q = !orbit && direction(view.axes,next)
  // Camera-facing component = screen right crossed with screen up.
  const facing = view.axes.map((_,i) => {
    const a = view.axes[(i+1)%3], b = view.axes[(i+2)%3]
    return a.y*b.x - a.x*b.y
  })
  const depth = v => facing.reduce((sum,z,i) => sum+z*v[i+1],0)
  const pz = !orbit && depth(prime), qz = !orbit && depth(next)
  // The free arrow reaches the crystal surface in 3D. The independent
  // scattering illustration keeps its original inset arrows.
  const reach = orbit ? radius : .72*radius
  return Array.from({length:count+1},(_,index) => {
    const age = count ? Math.sign(time)*span*(index/count) : 0
    const angle = theta-energy.planckEnergy*age
    const center = view.project(traceSite ? traceSite(time-age) : site.map((x,k) => x-age*view.direction[k]))
    let tip, z
    if (orbit) {
      const v = [0,...orbit(angle,time-age)]
      tip = direction(view.axes,v)
      z = depth(v)
    } else {
      const c = Math.cos(angle)/Math.SQRT2, s = Math.sin(angle)/Math.SQRT2
      tip = {x:p.x*c+q.x*s,y:p.y*c+q.y*s}
      z = pz*c + qz*s
    }
    return {
      time: time-age, center, depth:z,
      x: center.x + reach*tip.x, y: center.y + reach*tip.y,
    }
  })
}

function siteAt(frame, progress) {
  return frame.ray.displacement.map((x,k) => x + progress * frame.ray.velocityOverC[k])
}

// The free frame repeats every four ticks, translated along the ray.
// Use the signed time for the optical phase and translate only the site.
export function flightFrame(frames,time) {
  const tick = Math.floor(time)
  if (frames[tick]) return frames[tick]
  const f = frames[((tick % 4) + 4) % 4]
  return {...f, time:tick, ray:{...f.ray,displacement:siteAt(f,tick-f.time)}}
}

// The experimental t coordinate controls traversal of one signed timeline.
// A negative rate rewinds the playhead itself, including through zero.
export function advanceTime(from, rate, interval) {
  return from + rate * interval
}

// Continue the structural quarter-turn about the signed flight axis.
// Both endpoints rotate together. The energy-dependent optical phase
// belongs to the arrow and runs on a separate clock.
export function continuousPhoton(frame, progress) {
  if (progress === 0) return { edge:frame.edge, site:frame.ray.displacement }
  const axis = frame.ray.velocityOverC
  const angle = frame.handedness * progress * PI/2
  const c = Math.cos(angle), s = Math.sin(angle)
  const edge = frame.edge.map(([w,...v]) => {
    const tangent = cross(axis,v)
    const along = v.reduce((sum,x,i) => sum+x*axis[i],0)
    return [w,...v.map((x,i) => x*c + tangent[i]*s + axis[i]*along*(1-c))]
  })
  return {edge, site:siteAt(frame,progress)}
}

export function photonView(scene, frame, cam, w, h, progress = 0, energy = initialEnergy, vector) {
  const yaw = Math.acos(min(.74,max(.45,.5*w/h)))
  const camera = { ...cam, x:cam.x+yaw+.27, y:cam.y-.055 }
  const anchor = { x:w/2+cam.dx, y:h/2+cam.dy }
  const follow = !!cam.target
  const time = frame.time+progress
  const site = scene.trajectory?.siteAt(time) ?? siteAt(frame,progress).map((v,i) => v+(scene.position?.[i] ?? 0))
  const { axes } = flight(scene.frames,frame,camera,follow,anchor,1)
  const axis = frame.ray.velocityOverC
  const projected = direction(axes,[0,...axis])
  const travel = follow ? 0 : (scene.frames.length-1)/2
  const scale = min(
    w*.33/max(1,travel*abs(projected.x)),
    h*.23/max(1,travel*abs(projected.y)),
    min(w,h)*.22,
  )
  const view = flight(scene.frames,frame,camera,follow,anchor,scale,site)
  // Preserve the existing display scale of the arrow. Use its unprojected
  // length for the glass too, with a guard for extreme offscreen values.
  const unitRadius = .72*min(196,max(14,min(w,h)*(follow ? .12 : .068)*cam.zoom))
  const radius = min(1e6,unitRadius*energy.planckEnergy)
  const theta = phaseAdvance(energy.planckEnergy,time)
  if (scene.trajectory) {
    const {tipAt} = scene.trajectory
    const orbit = tipAt ? (_,t)=>tipAt(t) : scene.trajectory.orbit
    const trail = phaseHistory(view,site,null,null,time,theta,energy,radius,orbit,scene.trajectory.siteAt)
    return {view,radius,trail,phase:radial(direction(view.axes,[0,...orbit(theta,time)]))}
  }
  const prime = primeOf(frame)
  // Use the chosen hand's seed basis. The arrow follows the optical
  // clock at a fixed site, displayed at the moving marker. Resetting its
  // angle to the current prime each tick would force the quarter-turn.
  const seed = frame.handedness === scene.frames[0].handedness
    ? scene.frames[0] : scene.oppositeFrames[0]
  const orbit = opticalOrbit(vector ?? orientVector(defaultVector,axis),frame.handedness,axis)
  const trail = phaseHistory(view,site,primeOf(seed),seed.nextPrime,time,theta,energy,radius,orbit)
  const [[a,na],[b,nb]] = seed.orders
  const plus = frame.handedness === 1
  const c = Math.cos(theta), s = Math.sin(theta)
  const blend = (u,v) => u.map((x,k) => x*c+v[k]*s)
  return {
    view, prime, radius, trail,
    phase:radial(direction(view.axes,[0,...orbit(theta)])),
    first:direction(view.axes,blend(a,plus ? b : nb)),
    second:direction(view.axes,blend(b,plus ? na : a)),
  }
}

// Build the fading stroke from translucent, progressively longer passes.
// This keeps the fade in time order even when two turns cross on screen.
function paintTrail(ctx, {trail,radius}, color, opacity = 1) {
  if (trail.length < 2) return
  const width = min(6,max(2,radius*.078))
  const passes = 36
  ctx.save()
  ctx.beginPath()
  ctx.moveTo(trail[0].x,trail[0].y)
  function stroke(weight,color,strength) {
    ctx.lineWidth = width*weight
    ctx.strokeStyle = color
    ctx.globalAlpha = opacity*strength/passes
    ctx.stroke()
  }
  let i = 0
  for (let k=1; k<=passes; ++k) {
    const t = k/passes
    const end = Math.ceil(t*(trail.length-1))
    while (i < end) {
      const p = trail[++i]
      ctx.lineTo(p.x,p.y)
    }
    const fade = 1-t
    stroke(1+4*fade, color.glow, .12+.52*fade)
    stroke(.28+1.3*fade, color.ink, .6+2.7*fade)
    stroke(.18+.42*fade, color.core, .36+4.2*fade*fade)
  }
  ctx.restore()
}

function paintFace(ctx, {view,phase,trail,radius:r}, {dark}, color) {
  paintReflection(ctx, {view,radius:r}, dark)
  const {x,y} = view.current
  const head = trail[0]
  ctx.save()
  ctx.translate(x,y)
  // The arrowhead ends exactly at the newest point of the trail.
  // Foreshorten it with the projected prime, down to a central pivot
  // when the viewer looks straight along the arrow.
  const length = hypot(head.x-x,head.y-y)
  const shaft = min(8,max(1.25,.042*r))
  ctx.strokeStyle = dark ? '#101217d9' : '#ffffffe6'
  ctx.fillStyle = color.ink
  ctx.lineWidth = min(9,max(1.7,.046*r))
  ctx.globalAlpha = .94+.06*head.depth
  if (phase && length > shaft*2) {
    ctx.rotate(Math.atan2(phase.y,phase.x))
    const size = min(55,.28*r,length*.52)
    ctx.beginPath()
    ctx.moveTo(0,-shaft)
    ctx.lineTo(length-size*.78,-shaft)
    ctx.lineTo(length-size,-size*.51)
    ctx.lineTo(length,0)
    ctx.lineTo(length-size,size*.51)
    ctx.lineTo(length-size*.78,shaft)
    ctx.lineTo(0,shaft)
    ctx.closePath()
    ctx.stroke()
    ctx.fill()
  }
  ctx.beginPath()
  ctx.arc(0,0,shaft*1.25,0,2*PI)
  ctx.fill()
  ctx.restore()
}

// The hit region follows the projected shaft, even after a camera turn.
// The rest of the glass remains available for camera selection.
export function arrowTarget({view,trail,radius},id) {
  const {x,y} = view.current
  const dx = trail[0].x-x, dy = trail[0].y-y
  return {id,x,y,radius,angle:Math.atan2(dy,dx),length:hypot(dx,dy)}
}

export function drawPhoton(ctx, {scene,frame,progress = 0,energy,onArrows,vector}, w, h, cam, hover, palette) {
  const shot = photonView(scene,frame,cam,w,h,progress,energy,vector)
  onArrows?.([arrowTarget(shot,0)])
  const {view,radius,trail} = shot
  drawGrid(ctx,view,w,h,null,palette,false)
  const {x,y} = view.current
  const hot = hover && hypot(x-hover.x,y-hover.y) <= radius+5
  paintGlass(ctx,shot,palette,hot)
  const color = spectrum(energy ?? initialEnergy,palette.dark)
  paintTrail(ctx,shot,color)
  paintFace(ctx,shot,palette,color)
  return hot ? {id:'photon'} : null
}

export function pairView(seed,energies,time,cam,w,h) {
  const {rays,incoming} = eventAt(energies,time)
  const camera = {...cam,x:cam.x+PI/4+.27,y:cam.y+.6-.32}
  const anchor = {x:w/2+cam.dx,y:h/2+cam.dy}
  const origin = [0,0,0]
  const focus = rays.find(leg => cam.target === 'ray'+leg.id)
  const span = Math.max(.56,abs(Math.sin(camera.y+.32)))
  const scale = min(.365*w,.32*h/span)/meeting
  const view = projection(camera,anchor,scale,focus?.site ?? origin)
  view.origin = view.project(origin)
  view.plane = [0,1]
  view.unitPower = -energyPower
  const radius = min(196,max(14,min(w,h)*(focus ? .12 : .093)*cam.zoom))
  function segment({direction,energy,site,duration,phaseAtStart}) {
    const mode = photonEnergy(energy)
    const ray = {...view,current:view.project(site),direction}
    const [p,q] = basis(seed,direction)
    const angle = phaseAtStart + phaseAdvance(energy,duration)
    const trail = phaseHistory(ray,site,p,q,duration,angle,mode,radius)
    const phase = radial({x:trail[0].x-ray.current.x,y:trail[0].y-ray.current.y})
    return {view:ray,trail,radius,phase,mode}
  }
  const shots = rays.map(segment)
  // End the incoming histories at the encounter. Let their light fade
  // independently, without drawing a fictitious path between arrow tips.
  const elapsed = time-meeting
  const remnants = elapsed>0 && elapsed<3 ? incoming.map(leg =>
    segment({...leg,site:origin,duration:meeting,phaseAtStart:0})) : []
  return {shots,remnants,opacity:Math.max(0,1-elapsed/3)**2}
}

// Python samples the event once. Project only its two straight segments.
// The arrows here represent momentum. The model supplies no optical phase.
export const contactTime = 4
// Use the same signed optical orbit as the single-photon readout.
// The N channel carries the phase basis through the turn, as in basis().
// QED has no measured outgoing phase, so leave those fields empty.
export function selectedOptics(event,time,index) {
  const initial = event.incoming[index]
  const elapsed = time/contactTime*event.meeting
  const out = time >= contactTime
  const ray = out ? event.outgoing[index] : initial
  const {hand,energy:E} = ray
  if (out && event.model === 'QED reference')
    return {hand,E,rate:null,direction:null}
  const {vector,rate,direction:axis} = initial
  let direction = opticalOrbit(vector,initial.hand,axis)(
    phaseAdvance(initial.energy,min(elapsed,event.meeting)))
  if (out) {
    const normal = cross(axis,ray.direction)
    const cosine = axis.reduce((s,v,i)=>s+v*ray.direction[i],0)
    const angle = Math.atan2(hypot(...normal),cosine)
    if (angle) direction = rotateAbout(direction,normal,angle)
    direction = rotateAbout(direction,ray.direction,hand*phaseAdvance(E,elapsed-event.meeting))
  }
  return {hand,E,rate,direction}
}

export function collisionView(event,time,cam,w,h) {
  const camera = {...cam,x:cam.x+PI/4+.27,y:cam.y+.28}
  const anchor = {x:w/2+cam.dx,y:h/2+cam.dy}
  const unit = event.meeting/contactTime
  const origin = event.position.map(x => x/unit)
  const offset = time-contactTime
  const rays = offset < 0 ? event.incoming : event.outgoing
  const site = (ray,t) => ray.direction.map((v,k) => origin[k]+v*t)
  const focus = rays.find((_,i) => cam.target === 'ray'+i)
  const view = projection(camera,anchor,min(.39*w,.265*h)/contactTime,focus ? site(focus,offset) : origin)
  view.origin = view.project([0,0,0])
  view.plane = [0,1]
  const scale = min(196,min(w,h)*.085*cam.zoom)
  const peak = Math.max(...event.incoming.concat(event.outgoing).map(r=>r.energy))
  function segment(r,t,start,id) {
    const current = view.project(site(r,t))
    const radius = scale*(r.energy/peak)
    const delta = direction(view.axes,[0,...r.direction])
    const trail = Array.from({length:49},(_,i)=>{
      const p = view.project(site(r,t+(start-t)*i/48))
      return {x:p.x+radius*delta.x,y:p.y+radius*delta.y,depth:0}
    })
    return {view:{...view,current,direction:r.direction},trail,radius,phase:radial(delta),id}
  }
  return {
    shots:rays.map((r,i)=>segment(r,offset,offset<0 ? -contactTime : 0,i)),
    remnants:offset>=0 ? event.incoming.map((r,i)=>segment(r,0,-contactTime,i)) : [],
    opacity:Math.max(0,1-offset/contactTime)**2,
  }
}

const encounterBounds = new WeakMap()

// Enclose every sphere at every integration step. Interpolating position
// and momentum between steps stays inside the same bound by convexity.
function groupBounds(trial,at) {
  if (!encounterBounds.has(trial)) {
    const mid = [0,1,2].map(i => {
      const coords = trial.incoming.map(r => r.position[i])
      return (min(...coords)+max(...coords))/2
    })
    const steps = encounterSteps(trial)
    let extent = 0
    for (let i=0;i<=steps;i++) {
      for (const {site,energy} of at(trial.duration*(i/steps))) {
        extent = max(extent,hypot(site[0]-mid[0],site[1]-mid[1],site[2]-mid[2])+energy)
      }
    }
    encounterBounds.set(trial,{mid,extent})
  }
  return encounterBounds.get(trial)
}

// Trace each spinning tip in world space using the same scale for
// displacement, arrow length and sphere radius.
function encounterView(trial,time,cam,w,h) {
  const at = t => encounterAt(trial,t)
  const rays = at(time)
  const [a,b] = trial.incoming
  const group = rays.length > 2 ? groupBounds(trial,at) : null
  const mid = group?.mid ?? a.position.map((x,i) => (x+b.position[i])/2)
  const focus = rays.find((_,i) => cam.target === 'ray'+i)
  const extent = group?.extent ?? (max(trial.duration*trial.unit/2, hypot(...a.position.map((x,i)=>x-mid[i]))) + max(a.energy,b.energy))
  const showRing = trial.driver === 'overlap' || trial.driver === 'euler-heisenberg' || (group && trial.range === 'rims')
  const camera = showRing && !group
    ? {...cam,x:cam.x+.27,y:cam.y-.58}
    : {...cam,x:cam.x+.61,y:cam.y-.58}
  const view = projection(camera,{x:w/2+cam.dx,y:h/2+cam.dy},
    min(.46*w,.39*h)/extent,focus?.site ?? mid)
  view.origin = view.project([0,0,0])
  view.plane = [1,2]
  const history = Array.from({length:Math.ceil(time*48)+1},
    (_,i) => at(max(0,time-i/48)))
  const shots = rays.map((ray,id) => {
    const current = view.project(ray.site)
    const trail = history.map(pair => {
      const {site,energy,arrow} = pair[id]
      return {...view.project(site.map((x,i) => x+energy*arrow[i])),depth:0}
    })
    const phase = radial({x:trail[0].x-current.x,y:trail[0].y-current.y})
    return {id,view:{...view,current,direction:ray.direction},radius:ray.energy*view.scale,
      trail,phase}
  })
  const rings = []
  if (showRing) for (let i=0;i<rays.length;i++) {
    for (let j=i+1;j<rays.length;j++) {
      const ring = intersectionRing([rays[i],rays[j]],view)
      if (ring) rings.push(ring)
    }
  }
  return {shots,remnants:[],rings}
}

// Orthographic projection of the actual circle where the surfaces meet.
// Two outlines can overlap on screen even when the spheres are apart.
export function intersectionRing([a,b],view) {
  const delta = b.site.map((v,i) => v-a.site[i])
  const d = hypot(...delta)
  if (d >= a.energy+b.energy || d <= abs(a.energy-b.energy)) return null
  const along = (d*d+(a.energy-b.energy)*(a.energy+b.energy))/(2*d)
  const center = view.project(a.site.map((v,i) => v+delta[i]*along/d))
  const p = view.project(a.site), q = view.project(b.site)
  const dx = q.x-p.x, dy = q.y-p.y
  const projected = hypot(dx,dy)/(d*view.scale)
  const radius = view.scale*Math.sqrt(max(0,a.energy*a.energy-along*along))
  return {center,radius,minor:radius*Math.sqrt(max(0,1-projected*projected)),
    angle:Math.atan2(dy,dx)+PI/2}
}

function rayTint({id}) {
  if (id === 0) return {ink:'#ef6340',glow:'#ff6030',core:'#ffa376'}
  if (id === 1) return {ink:'#3984ed',glow:'#408cff',core:'#78ccff'}
  const hue = (146+(id-2)*137.508)%360
  return {ink:`hsl(${hue} 76% 43%)`,glow:`hsl(${hue} 86% 54%)`,core:`hsl(${hue} 95% 74%)`}
}

function paintLabels(ctx,shots,labels,palette,w,h) {
  const placed = []
  ctx.save()
  ctx.font = '600 13px GeistMono, monospace'
  ctx.textAlign = 'center'
  ctx.textBaseline = 'middle'
  ctx.lineWidth = 4
  ctx.strokeStyle = palette.back
  for (const shot of shots) {
    const label = labels[shot.id]
    if (!label) continue
    const center = shot.view.current
    const width = ctx.measureText(label).width/2+4
    let best = null
    for (let i=0;i<12;i++) {
      const angle = i*PI/6
      const x = center.x+(shot.radius+width)*Math.sin(angle)
      const y = center.y-(shot.radius+13)*Math.cos(angle)
      const overlaps = placed.some(p=>abs(x-p.x)<width+p.width && abs(y-p.y)<19)
      const blocked = shots.some(s=>s!==shot &&
        hypot(x-s.view.current.x,y-s.view.current.y)<s.radius+width)
      const clipped = x<width || w-x<width || y<54 || h-y<85
      const penalty = (overlaps ? 4 : 0)+(blocked ? 1 : 0)+(clipped ? 8 : 0)
      if (!best || penalty<best.penalty) best = {x,y,width,penalty}
      if (!penalty) break
    }
    placed.push(best)
    ctx.strokeText(label,best.x,best.y)
    ctx.fillStyle = rayTint(shot).ink
    ctx.fillText(label,best.x,best.y)
  }
  ctx.restore()
}

export function drawPair(ctx,{pair,time},w,h,cam,hover,palette) {
  const renderer = pair.driver ? encounterView : collisionView
  const {shots,remnants,opacity,rings=[]} = renderer(pair,time,cam,w,h)
  drawGrid(ctx,shots[0].view,w,h,null,palette,false)
  let hit = null, closest = Infinity
  shots.forEach(({view:{current:{x,y}},radius},i) => {
    if (!hover) return
    const distance = hypot(hover.x-x,hover.y-y)
    if (distance <= radius+5 && distance < closest) {
      closest = distance
      hit = {id:'ray'+i}
    }
  })
  for (const s of remnants) paintTrail(ctx,s,rayTint(s),opacity)
  shots.forEach((s,i) => paintGlass(ctx,s,palette,hit?.id === 'ray'+i))
  for (const ring of rings) {
    ctx.save()
    ctx.beginPath()
    ctx.ellipse(ring.center.x,ring.center.y,ring.radius,ring.minor,ring.angle,0,2*PI)
    ctx.strokeStyle = palette.dark ? '#80e8dd' : '#087666'
    ctx.lineWidth = 1.8
    ctx.fillStyle = palette.dark ? '#80e8dd21' : '#08766618'
    ctx.fill()
    ctx.stroke()
    ctx.restore()
  }
  for (const s of shots) paintTrail(ctx,s,rayTint(s),pair.driver ? .4 : 1)
  for (const s of shots) paintFace(ctx,s,palette,rayTint(s))
  if (Array.isArray(pair.labels)) paintLabels(ctx,shots,pair.labels,palette,w,h)
  return hit
}
