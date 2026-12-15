import type { PhotonFrame } from '../../tools/photon.ts'
import { rotateAbout } from './photon-basis.ts'

// PrimeSquare.vertex uses the first reading from each signed pair.
// These are undoubled [1,i,j,k] coefficients at a single moving site.
export function primeOf(frame: Pick<PhotonFrame,'orders'>) {
  const [[a],[b]] = frame.orders
  return a.map((x,k) => x + b[k])
}

// ToN.HurwitzFrame.pack stores the heading sign and the transverse
// prime in one norm-3 number. Between lattice samples continue the
// quarter turn in the plane of the two successive primes.
export const defaultVector = [-1,0,-1]

export function hurwitzFrame(frame: PhotonFrame, progress = 0, rate = 1, vector?: readonly number[]) {
  const axis = frame.frame.direction
  if (vector && (axis[0] || axis[2] || axis[1] !== 1 || vector.some((v,i) => v !== defaultVector[i]))) {
    const angle = frame.handedness*((frame.time%4)+progress)*Math.PI/2
    return [rate,...rotateAbout(vector,axis,angle)]
  }
  const p = primeOf(frame)
  if (progress === 0) return [rate, ...p.slice(1)]
  const angle = progress * Math.PI/2
  const c = Math.cos(angle), s = Math.sin(angle)
  return [rate, ...p.slice(1).map((x,i) => c*x + s*frame.nextPrime[i+1])]
}

// PrimeSquare.cornerToCorner. Right multiplication by j advances one tick.
export function step([w,x,y,z]: readonly number[]) {
  return [0-y,0-z,w,x]
}

export function orbit(p: readonly number[]) {
  const a = step(p), b = step(a)
  return [p,a,b,step(b)]
}

// Photon corners and their signed unit midpoints have coefficients 0, ±1.
export function name(q: readonly number[]) {
  let text = ''
  q.forEach((n,k) => {
    if (!n) return
    text += text ? (n < 0 ? ' − ' : ' + ') : (n < 0 ? '−' : '')
    text += ['1','i','j','k'][k]
  })
  return text || '0'
}
