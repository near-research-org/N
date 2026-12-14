import { paintGlass, paintReflection } from './glass.mjs'
import { flight, drawGrid, projection } from './flight.mjs'
import { primeOf } from './hurwitz.mjs'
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

// EdgeFlight.readout gives perpendicular successive primes of squared
// norm two, in the plane perpendicular to travel. Their order sets the
// turn. Reconstruct a finite history in the current camera, including
// when seeking or following. The radius is only a marker size in pixels.
function phaseHistory(view, site, prime, next, time, theta, energy, radius) {
  // Bound the trail in time and turns, independently of input energy.
  const span = min(time,4,1+.75*energy.wavelength,3*energy.wavelength)
  const count = span ? Math.ceil(max(36,span*energy.cyclesPerTick*96)) : 0
  const p = direction(view.axes,prime), q = direction(view.axes,next)
  // Camera-facing component = screen right crossed with screen up.
  const facing = view.axes.map((_,i) => {
    const a = view.axes[(i+1)%3], b = view.axes[(i+2)%3]
    return a.y*b.x - a.x*b.y
  })
  const depth = v => facing.reduce((sum,z,i) => sum+z*v[i+1],0)
  const pz = depth(prime), qz = depth(next)
  return Array.from({length:count+1},(_,index) => {
    const age = count ? span*(index/count) : 0
    const angle = theta-energy.planckEnergy*age
    const c = Math.cos(angle)/Math.SQRT2, s = Math.sin(angle)/Math.SQRT2
    const center = view.project(site.map((x,k) => x-age*view.direction[k]))
    return {
      time: time-age, center, depth: pz*c + qz*s,
      x: center.x + .72*radius*(p.x*c + q.x*s),
      y: center.y + .72*radius*(p.y*c + q.y*s),
    }
  })
}

export function photonView(scene, frame, cam, w, h, progress = 0, energy = initialEnergy) {
  const yaw = Math.acos(min(.74,max(.45,.5*w/h)))
  const camera = { ...cam, x:cam.x+yaw+.27, y:cam.y-.055 }
  const anchor = { x:w/2+cam.dx, y:h/2+cam.dy }
  const follow = !!cam.target
  const site = frame.ray.displacement.map((x,k) => x+progress*frame.ray.velocityOverC[k])
  const { axes } = flight(scene.frames,frame,camera,follow,anchor,1)
  const travel = follow ? 0 : (scene.frames.length-1)/2
  const scale = min(
    w*.33/max(1,travel*abs(axes[1].x)),
    h*.23/max(1,travel*abs(axes[1].y)),
    min(w,h)*.22,
  )
  const view = flight(scene.frames,frame,camera,follow,anchor,scale,site)
  const radius = min(196,max(14,min(w,h)*(follow ? .12 : .068)*cam.zoom))
  const prime = primeOf(frame)
  // Use the chosen hand's seed basis. The arrow follows the optical
  // clock at a fixed site, displayed at the moving marker. Resetting its
  // angle to the current prime each tick would force the quarter-turn.
  const seed = frame.handedness === scene.frames[0].handedness
    ? scene.frames[0] : scene.oppositeFrames[0]
  const time = frame.time+progress
  const theta = phaseAdvance(energy.planckEnergy,time)
  const trail = phaseHistory(view,site,primeOf(seed),seed.nextPrime,time,theta,energy,radius)
  const head = trail[0]
  const [[a,na],[b,nb]] = seed.orders
  const plus = frame.handedness === 1
  const c = Math.cos(theta), s = Math.sin(theta)
  const blend = (u,v) => u.map((x,k) => x*c+v[k]*s)
  return {
    view, prime, radius, trail,
    phase:radial({x:head.x-view.current.x, y:head.y-view.current.y}),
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
  const shaft = max(1.25,.042*r)
  ctx.strokeStyle = dark ? '#101217d9' : '#ffffffe6'
  ctx.fillStyle = color.ink
  ctx.lineWidth = max(1.7,.046*r)
  ctx.globalAlpha = .94+.06*head.depth
  if (phase && length > shaft*2) {
    ctx.rotate(Math.atan2(phase.y,phase.x))
    const size = min(.28*r,length*.52)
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

export function drawPhoton(ctx, {scene,frame,progress = 0,energy,onArrows}, w, h, cam, hover, palette) {
  const shot = photonView(scene,frame,cam,w,h,progress,energy)
  onArrows?.([arrowTarget(shot,0)])
  const {view,radius,trail} = shot
  drawGrid(ctx,view,w,h,null,palette)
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

export function drawPair(ctx,{seed,pair,time,onArrows},w,h,cam,hover,palette) {
  const {shots,remnants,opacity} = pairView(seed,pair,time,cam,w,h)
  onArrows?.(shots.map(arrowTarget))
  drawGrid(ctx,shots[0].view,w,h,null,palette)
  let hit = null, closest = Infinity
  shots.forEach(({view:{current:{x,y}},radius},i) => {
    if (!hover) return
    const distance = hypot(hover.x-x,hover.y-y)
    if (distance <= radius+5 && distance < closest) {
      closest = distance
      hit = {id:'ray'+i}
    }
  })
  const tint = s => spectrum(s.mode,palette.dark)
  for (const s of remnants) paintTrail(ctx,s,tint(s),opacity)
  shots.forEach((s,i) => paintGlass(ctx,s,palette,hit?.id === 'ray'+i))
  for (const s of shots) paintTrail(ctx,s,tint(s))
  for (const s of shots) paintFace(ctx,s,palette,tint(s))
  return hit
}
