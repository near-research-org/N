// The four integer components here are twice the displayed w, x, y, z.
// Keep the signed basis and the ordering used by the original unit table.
const signRow = mask => [8,4,2,1].map(b => mask & b ? 1 : -1)
const evenSigns = [0,3,5,6,15,12,10,9].map(signRow)
const signRows = [...evenSigns, ...evenSigns.map(([w,x,y,z]) => [-w,x,y,z])]
const axes = [0,1,2,3].map(i => [0,1,2,3].map(j => i === j ? (i ? -2 : 2) : 0))
const units = [...signRows, ...axes, ...axes.map(q => q.map(n => -n || 0))]
const unitColours = ['white','red','green','blue','black','cyan','magenta','yellow']

function normOf([w,x,y,z]) {
  return (w*w + x*x + y*y + z*z)/4
}
function formatCoordinate(n) {
  if (!n) return '0'
  const a = Math.abs(n)
  return (n < 0 ? '−' : '+') + (a === 1 ? '' : Math.floor(a/2)) + (a%2 ? '½' : '')
}
function isPrime(n) {
  if (!Number.isSafeInteger(n) || n < 2) return false
  if (n%2 === 0) return n === 2
  for (let k=3; k*k<=n; k+=2) if (n%k === 0) return false
  return true
}

// Generate magnitudes first. A Hurwitz integer has either all integral
// coordinates or all half-odd coordinates. In doubled coordinates this
// means that both pairs must share one parity. Match complementary sums
// of squares, keeping all ordered pairs, including equal components.
function shapes(n) {
  if (!Number.isSafeInteger(n) || n < 0 || !Number.isSafeInteger(4*n))
    throw RangeError('Expected an exact nonnegative norm')
  const target = 4*n, result = []
  for (const parity of [0,1]) {
    const pairs = new Map()
    for (let a=parity; a*a<=target; a+=2) {
      for (let b=parity; a*a+b*b<=target; b+=2) {
        const sum = a*a + b*b
        if (!pairs.has(sum)) pairs.set(sum, [])
        pairs.get(sum).push([a,b])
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
function shell(n) {
  if (n === 1) return units.map(q => [...q])
  const result = []
  for (const shape of shapes(n)) {
    for (const signs of signRows) {
      if (shape.some((v,i) => !v && signs[i] < 0)) continue
      result.push(shape.map((v,i) => v*signs[i]))
    }
  }
  return result
}
