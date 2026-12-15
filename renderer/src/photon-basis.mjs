import { cross } from '../../tools/transport.mjs'

export const defaultDirection = Object.freeze([0,1,0])
const dot = (a,b) => a[0]*b[0] + a[1]*b[1] + a[2]*b[2]

export function unitDirection(v) {
  if (!Array.isArray(v) || v.length !== 3 || ![...v].every(Number.isFinite))
    throw RangeError('Expected three finite coordinates')
  const scale = Math.max(...v.map(Math.abs))
  if (!scale) throw RangeError('Expected a nonzero vector')
  // Keep unit inputs stable and rescale extreme magnitudes before division.
  const length = Math.hypot(...v)
  if (Math.abs(length-1) <= Number.EPSILON) return v.slice()
  if (!Number.isFinite(length) || length < 1e-300) return unitDirection(v.map(x => x/scale))
  return v.map(x => x/length)
}

function rodrigues(v,axis,c,s) {
  const tangent = cross(axis,v)
  const along = dot(axis,v)*(1-c)
  // Avoid rounding an unchanged component on coordinate-axis flights.
  return v.map((x,i) => !axis[(i+1)%3] && !axis[(i+2)%3]
    ? x : c*x + s*tangent[i] + along*axis[i])
}

export function rotateAbout(v,axis,angle) {
  return rodrigues(v,unitDirection(axis),Math.cos(angle),Math.sin(angle))
}

// Shortest rotation from local +Y to the ray. At the antipode choose
// a half turn around +X. The inverse only changes the sign of the sine.
function orient(v,axis,sign) {
  const [x,y,z] = unitDirection(axis)
  const s = Math.hypot(x,z)
  if (!s) return y > 0 ? v.slice() : [v[0],-v[1],-v[2]]
  return rodrigues(v,[z/s,0,-x/s],y,sign*s)
}

export const orientVector = (v,axis) => orient(v,axis,1)
export const unorientVector = (v,axis) => orient(v,axis,-1)

export function transverseVector(vector,axis) {
  const direction = unitDirection(axis), unit = unitDirection(vector)
  const length = Math.hypot(...vector)
  if (!Number.isFinite(length)) throw RangeError('Expected a finite length')
  if (!dot(unit,direction)) return vector.slice()
  // The double cross removes the longitudinal component. If the
  // bearing is undefined use the transported local +X direction.
  const normal = cross(unit,direction)
  if (Math.hypot(...normal) <= 8*Number.EPSILON) return orientVector([length,0,0],direction)
  return unitDirection(cross(direction,normal)).map(x => length*x)
}

export function frameHeadings(seed,axis) {
  const first = unitDirection(seed), direction = unitDirection(axis)
  if (Math.abs(dot(first,direction)) > 1e-12)
    throw RangeError('Expected a seed perpendicular to the ray')
  return {first,second:cross(direction,first),direction}
}

// Rotate the original +Y preparation as a whole. A proper rotation preserves
// both multiplication orders, the angle between the arms and handedness.
export function orientPhoton(scene, direction, transform) {
  const axis = unitDirection(direction)
  if (!transform && axis.every((v,i) => v === defaultDirection[i])) return scene
  const rotate = transform ?? (v => orientVector(v,axis))
  const quaternion = ([w,...v]) => [w,...rotate(v)]
  function turn(f) {
    const frame = frameHeadings(rotate(f.frame.first),axis)
    const along = distance => axis.map(v => v*distance || 0)
    return {...f, frame,
      edge:f.edge.map(quaternion), orders:f.orders.map(pair => pair.map(quaternion)),
      nextPrime:quaternion(f.nextPrime), arms:f.arms.map(rotate),
      values:f.values?.map(quaternion),
      ray:{...f.ray, velocityOverC:axis, fluxOverC:along(f.ray.density),
        displacement:along(f.ray.displacement[1]), metres:along(f.ray.metres[1])}}
  }
  return {...scene, frames:scene.frames.map(turn), oppositeFrames:scene.oppositeFrames.map(turn)}
}

// On the packed square p has two signed units and one zero. The zero
// identifies the common normal even between corners of that same square.
// Decode once at preparation, never from a rotating tip crossing an axis.
export function packedAxis(vector) {
  if (vector.filter(v => v === 0).length !== 1) return null
  return vector.map(v => v === 0 ? 1 : 0)
}

export function photonFromVector(scene, vector) {
  const u = unitDirection(vector)
  const axis = packedAxis(vector)
  if (!axis) throw RangeError('One spatial angle must be a quarter turn')
  const p = u.map(v => v*Math.SQRT2)
  if (p[0] === -1 && p[1] === 0 && p[2] === -1) return scene
  // For q = p d, the two arms are (p+q)/2 and (p-q)/2.
  // In the original preparation they are -k and -i respectively.
  const q = cross(p,axis)
  const i = p.map((v,k) => (q[k]-v)/2)
  const k = p.map((v,j) => -(v+q[j])/2)
  return orientPhoton(scene,axis,([a,b,c]) =>
    axis.map((v,j) => a*i[j]+b*v+c*k[j] || 0))
}
