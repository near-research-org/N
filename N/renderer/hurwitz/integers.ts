// The four integer components here are twice the displayed w, x, y, z.
// Keep the signed basis and the ordering used by the original unit table.
export type Coordinates = [number, number, number, number]
function coordinates(at: (index: number) => number): Coordinates {
  return [at(0), at(1), at(2), at(3)]
}
const signRow = (mask: number) => coordinates(i => mask & (8 >> i) ? 1 : -1)
const evenSigns = [0,3,5,6,15,12,10,9].map(signRow)
const signRows = [...evenSigns, ...evenSigns.map(([w,x,y,z]): Coordinates => [-w,x,y,z])]
const axes = [0,1,2,3].map(i => coordinates(j => i === j ? (i ? -2 : 2) : 0))
export const units = [...signRows, ...axes, ...axes.map(q => coordinates(i => -q[i] || 0))]
export const unitColours = ['white','red','green','blue','black','cyan','magenta','yellow']

export function normOf([w,x,y,z]: Coordinates) {
  return (w*w + x*x + y*y + z*z)/4
}
export function formatCoordinate(n: number) {
  if (!n) return '0'
  const a = Math.abs(n)
  return (n < 0 ? '−' : '+') + (a === 1 ? '' : Math.floor(a/2)) + (a%2 ? '½' : '')
}
export function isPrime(n: number) {
  if (!Number.isSafeInteger(n) || n < 2) return false
  if (n%2 === 0) return n === 2
  for (let k=3; k*k<=n; k+=2) if (n%k === 0) return false
  return true
}

// Generate magnitudes first. A Hurwitz integer has either all integral
// coordinates or all half-odd coordinates. In doubled coordinates this
// means that both pairs must share one parity. Match complementary sums
// of squares, keeping all ordered pairs, including equal components.
function shapes(n: number) {
  if (!Number.isSafeInteger(n) || n < 0 || !Number.isSafeInteger(4*n))
    throw RangeError('Expected an exact nonnegative norm')
  const target = 4*n, result: Coordinates[] = []
  for (const parity of [0,1]) {
    const pairs = new Map<number, [number, number][]>()
    for (let a=parity; a*a<=target; a+=2) {
      for (let b=parity; a*a+b*b<=target; b+=2) {
        const sum = a*a + b*b
        const bucket = pairs.get(sum)
        if (bucket) bucket.push([a,b])
        else pairs.set(sum, [[a,b]])
      }
    }
    for (const [sum,left] of pairs) {
      const right = pairs.get(target-sum)
      if (right) for (const [w,x] of left) for (const [y,z] of right)
        result.push([w,x,y,z])
    }
  }
  return result.sort((a,b) => b[0]-a[0] || b[1]-a[1] || b[2]-a[2] || b[3]-a[3])
}

// Fix the sign of zero to avoid duplicate coordinates. Keep each magnitude
// pattern together, so changing a sign is easy to see in the table.
export function shell(n: number) {
  if (n === 1) return units.map((q): Coordinates => [...q])
  const result: Coordinates[] = []
  for (const shape of shapes(n)) {
    for (const signs of signRows) {
      if (shape.some((v,i) => !v && signs[i] < 0)) continue
      result.push(coordinates(i => shape[i]*signs[i]))
    }
  }
  return result
}
