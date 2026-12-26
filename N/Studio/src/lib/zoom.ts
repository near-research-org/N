// A lattice edge represents one ℓₚ in the viewer. Keep physical widths in
// metres and convert to pixels only when projecting the scene.
// https://physics.nist.gov/cgi-bin/cuu/Value?plkl
export const latticeEdge = 1.616255e-35
const au = 149_597_870_700
const ly = 299_792_458 * 365.25 * 86_400
const pc = 648_000 / Math.PI * au
// Approximate present diameter, not a boundary on the simulation.
// https://www.nasa.gov/science-research/astrophysics/how-big-is-space-we-asked-a-nasa-expert-episode-61/
export const universeWidth = 92e9 * ly

export const units = {
  'ℓₚ': latticeEdge, qm: 1e-30, rm: 1e-27, ym: 1e-24, zm: 1e-21,
  am: 1e-18, fm: 1e-15, pm: 1e-12, nm: 1e-9, 'µm': 1e-6, mm: 1e-3, cm: 1e-2,
  m: 1, km: 1e3, Mm: 1e6, Gm: 1e9, au, ly, pc, kpc: 1e3 * pc, Mpc: 1e6 * pc, Gpc: 1e9 * pc,
}

export type Unit = keyof typeof units
export const unitNames = Object.keys(units) as Unit[]

export function stepUnit(unit: Unit, steps: number): Unit {
  const next = unitNames.indexOf(unit) - steps
  return unitNames[Math.max(0, Math.min(unitNames.length - 1, next))]
}

// The bracket always spans one unit. At the two extremes, fit the
// particles or the observable diameter to the available viewport.
export function unitPixels(unit: Unit, width: number, fit: number): number {
  if (unit === 'ℓₚ') return fit
  if (unit === 'Gpc') return width * units.Gpc / universeWidth
  return 120
}

// At small scales draw every second, fifth or tenth lattice line. A guide
// always falls on a real lattice coordinate, even far from the origin.
export function gridStride(scale: number): number {
  if (scale >= 24) return 1
  const minimum = 24 / scale
  const power = 10 ** Math.floor(Math.log10(minimum))
  return power * (minimum <= 2 * power ? 2 : minimum <= 5 * power ? 5 : 10)
}

// A pinch reports the ratio since it began. Measure from that baseline to
// avoid accumulating rounding errors when several pointer moves arrive together.
export function pinchSteps(ratio: number): number {
  return ratio > 0 && Number.isFinite(ratio) ? Math.round(Math.log2(ratio)) : 0
}

export function wheelSteps(pixelThreshold = 80) {
  let remainder = 0
  let last = -Infinity
  let pinch = false
  return (event: Pick<WheelEvent, 'timeStamp' | 'deltaMode' | 'deltaY' | 'ctrlKey'> & { deltaX?: number }) => {
    const { timeStamp, deltaMode, deltaX = 0, deltaY, ctrlKey } = event
    const delta = Math.abs(deltaX) > Math.abs(deltaY) ? deltaX : deltaY
    if (timeStamp - last > 180 || pinch !== ctrlKey || delta * remainder < 0) remainder = 0
    last = timeStamp
    pinch = ctrlKey
    // Three lines, one page or a typical mouse notch. A trackpad pinch
    // arrives as a stream of smaller ctrl-wheel deltas.
    const threshold = deltaMode === 1 ? 3 : deltaMode === 2 ? 1 : ctrlKey ? 18 : pixelThreshold
    remainder += delta
    if (Math.abs(remainder) < threshold) return 0
    const direction = Math.sign(remainder)
    remainder %= threshold
    return -direction
  }
}
