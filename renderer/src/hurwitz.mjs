// PrimeSquare.vertex uses the first reading from each signed pair.
// These are undoubled [1,i,j,k] coefficients at a single moving site.
export function primeOf(frame) {
  const [[a],[b]] = frame.orders
  return a.map((x,k) => x + b[k])
}

// PrimeSquare.cornerToCorner. Right multiplication by j advances one tick.
export function step([w,x,y,z]) {
  return [0-y,0-z,w,x]
}

export function orbit(p) {
  const a = step(p), b = step(a)
  return [p,a,b,step(b)]
}

// Photon corners and their signed unit midpoints have coefficients 0, ±1.
export function name(q) {
  let text = ''
  q.forEach((n,k) => {
    if (!n) return
    text += text ? (n < 0 ? ' − ' : ' + ') : (n < 0 ? '−' : '')
    text += ['1','i','j','k'][k]
  })
  return text || '0'
}
