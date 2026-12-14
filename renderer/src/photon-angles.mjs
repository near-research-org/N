const tau = 2*Math.PI
const referenceEnergy = tau/4

// At level zero the visible arrow turns at the frame's quarter-turn rate.
export function energyLevel(energy) {
  return Math.log(energy/referenceEnergy)
}

export function energyFromLevel(level) {
  return referenceEnergy * Math.exp(level)
}

// The editor uses degrees. The motion helpers below use fractions of a turn.
export function readTurn(text) {
  const raw = text.trim().replace(/°$/, '').trim()
  if (!/^[+]?(?:\d+(?:\.\d*)?|\.\d+)$/.test(raw)) return NaN
  const degrees = Number(raw)
  return degrees <= 180 ? degrees/360 : NaN
}

export function formatTurn(turn) {
  return Number((turn*360).toFixed(2))+'°'
}

export function rateTurn(rate) {
  return Math.acos(rate)/tau
}

export function rateFromTurn(turn) {
  return turn === .25 ? 0 : Math.cos(tau*turn)
}

export function directionTurns([x,y,z]) {
  // atan2 retains small tilts near an axis without dividing by the length.
  return [Math.atan2(Math.hypot(y,z),x)/tau,
          Math.atan2(Math.hypot(x,z),y)/tau,
          Math.atan2(Math.hypot(x,y),z)/tau]
}

// Change one direction angle. Keep the previous bearing in the plane
// of the other two axes. At a pole, tilt toward the next positive axis.
export function setDirectionTurn(vector,index,turn) {
  const length = Math.hypot(...vector)
  const j = (index+1)%3, k = (index+2)%3
  const other = Math.hypot(vector[j],vector[k])
  const radius = turn === 0 || turn === .5 ? 0 : length*Math.sin(tau*turn)
  const next = []
  next[index] = length*rateFromTurn(turn)
  next[j] = other ? radius*(vector[j]/other) : radius
  next[k] = other ? radius*(vector[k]/other) : 0
  return next
}

// Moving the quarter turn exchanges the two coordinates, retaining
// exactly one zero. All other edits stay in the current rotation plane.
export function editPhotonAngle(vector,index,turn) {
  const zero = vector.indexOf(0)
  if (index === zero || !(turn > 0 && turn < .5)) return vector
  if (turn !== .25) return setDirectionTurn(vector,index,turn)
  const next = vector.slice()
  next[zero] = vector[index]
  next[index] = 0
  return next
}
