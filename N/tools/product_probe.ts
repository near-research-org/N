// Ordered quaternion update in undoubled coordinates. Only seed(1) is the SDK photon.
import { Decimal } from "decimal.js"

// Keep precision local, including during long sequences of unnormalized updates.
const D = Decimal.clone({ precision: 96, rounding: Decimal.ROUND_HALF_EVEN })
type Pair = [Decimal[], Decimal[]]
type Input = readonly [readonly Decimal.Value[], readonly Decimal.Value[]]

export function mul(p: readonly number[], q: readonly number[]): number[]
export function mul(p: readonly Decimal[], q: readonly Decimal[]): Decimal[]
export function mul(p: readonly number[] | readonly Decimal[], q: readonly number[] | readonly Decimal[]) {
  if (typeof p[0] === "number") {
    const [a,b,c,d] = p as number[], [w,x,y,z] = q as number[]
    return [a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y, a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w]
  }
  const [a,b,c,d] = p as Decimal[], [w,x,y,z] = q as Decimal[]
  return [
    a.mul(w).sub(b.mul(x)).sub(c.mul(y)).sub(d.mul(z)),
    a.mul(x).add(b.mul(w)).add(c.mul(z)).sub(d.mul(y)),
    a.mul(y).sub(b.mul(z)).add(c.mul(w)).add(d.mul(x)),
    a.mul(z).add(b.mul(y)).sub(c.mul(x)).add(d.mul(w)),
  ]
}

export function squared(v: readonly number[]): number
export function squared(v: readonly Decimal[]): Decimal
export function squared(v: readonly number[] | readonly Decimal[]) {
  return v.length && typeof v[0] !== "number"
    ? (v as Decimal[]).reduce((s,x) => s.add(x.mul(x)), new D(0))
    : (v as number[]).reduce((s,x) => s+x*x, 0)
}

export function seed(value: Decimal.Value): Pair {
  const k = new D(value)
  if (!(k.gt(0) && k.lt(2))) throw new RangeError("Use 0 < k < 2 for a nonzero travel axis")
  const a = k.div(-2), h = k.sqrt().div(2), offset = k.mul(new D(2).sub(k)).sqrt().div(2)
  return [[a,h,offset.neg(),h.neg()], [a,h,offset,h.neg()]]
}

function checkOrder(order: string) {
  if (order !== "xy" && order !== "yx") throw new RangeError("Expected xy or yx")
}

function decimals([x,y]: Input): Pair {
  return [x.map(v => new D(v)), y.map(v => new D(v))]
}

export function step(pair: Input, order = "xy"): Pair {
  checkOrder(order)
  const [x,y] = decimals(pair)
  const shift = order === "xy" ? mul(x,y) : mul(y,x)
  const translate = (q: Decimal[]) => q.map((v,i) => v.add(shift[i]))
  return [translate(x), translate(y)]
}

function conj([a,b,c,d]: Decimal[]) {
  return [a,b.neg(),c.neg(),d.neg()]
}

function unit(q: Decimal[]) {
  const length = squared(q).sqrt()
  return q.map(x => x.div(length))
}

// Principal power by binary subdivision. Near -1 use |Im q|²/(1-Re q)
// for the scalar part of 1+q to avoid losing the axis to cancellation.
function power(q: Decimal[], exponent: Decimal): Decimal[] {
  if (exponent.lt(0)) return power(conj(q), exponent.neg())
  let result = [new D(1),new D(0),new D(0),new D(0)]
  let n = BigInt(exponent.trunc().toFixed()), fraction = exponent.sub(n.toString()), base = q
  while (n) {
    if (n % 2n) result = unit(mul(result,base))
    n /= 2n
    if (n) base = unit(mul(base,base))
  }
  const threshold = new D(10).pow(-D.precision)
  while (!fraction.isZero()) {
    const [w,...v] = q
    q = unit([w.gte(0) ? w.add(1) : squared(v).div(new D(1).sub(w)), ...v])
    fraction = fraction.mul(2)
    if (fraction.gte(1)) {
      result = unit(mul(result,q))
      fraction = fraction.sub(1)
    }
    if (q.slice(1).every(x => x.abs().lt(threshold))) break
  }
  return result
}

// Real time in product steps on pairs preserving both lengths. Both endpoints
// share the same rotation, with no extra revolutions.
export function advance(pair: Input, time: Decimal.Value, order = "xy"): Pair {
  checkOrder(order)
  const t = new D(time), [x,y] = decimals(pair)
  if (x.length !== 4 || y.length !== 4 || ![...x,...y,t].every(z => z.isFinite()))
    throw new RangeError("Expected a finite time and two finite quaternions")
  if ([x,y].some(q => q.every(z => z.isZero()))) return [x,y]
  const k = squared(x), l = squared(y), tol = new D("1e-14")
  if (k.add(x[0].mul(2)).abs().gt(tol.mul(k)) || l.add(y[0].mul(2)).abs().gt(tol.mul(l))
      || mul(x,y)[0].abs().gt(tol.mul(k.mul(l).sqrt())))
    throw new RangeError("Both lengths must survive two product steps")
  // ToN.ProductFlow.step gives R = 1 + conj(X) + Y for order XY.
  const vector = y.slice(1).map((b,i) => b.sub(x[i+1]))
  if (vector.every(v => v.isZero())) {
    if (!t.isInteger()) throw new RangeError("The antipodal pair supplies no rotation axis")
    return t.mod(2).isZero() ? [x,y] : step([x,y],order)
  }
  const rotor = power(unit([x[0].add(1).add(y[0]), ...vector]), t.div(order === "xy" ? 2 : -2))
  const rotate = (q: Decimal[]) => mul(mul(conj(rotor),q),rotor)
  return [rotate(x),rotate(y)]
}

export function read(pair: Input): [Decimal[], Decimal, Decimal, number] {
  const [x,y] = decimals(pair)
  const a = mul(x,y).map(u => u.neg()), b = mul(y,x), product = mul(a,b)
  const density = squared(a.slice(1)).add(squared(b.slice(1))).div(2)
  const travel = squared(y.slice(1).map((v,i) => v.sub(x[i+1]))).sqrt()
  const angle = Math.atan2(squared(product.slice(1)).sqrt().toNumber(), -product[0].toNumber())
  return [product,density,travel,angle*180/Math.PI]
}

// Return of the endpoints only. The site keeps moving.
export function first_return(pair: Input, order: string, limit = 24) {
  const start = decimals(pair)
  const tol = squared(start[0]).sqrt().mul("1e-16")
  let current = start
  for (let n = 1; n <= limit; n++) {
    current = step(current,order)
    if (current.every((p,i) => p.every((a,j) => a.sub(start[i][j]).abs().lt(tol)))) return n
  }
  return null
}

if (import.meta.main) {
  console.log("   k    angle °   step length   field density    return XY / YX")
  for (const k of ["0.5","1","1.5"]) {
    const pair = seed(k), [,density,travel,angle] = read(pair)
    console.log(k.padStart(4),angle.toFixed(2).padStart(9)+"°",travel.toFixed(6).padStart(13),
      density.toFixed(4).padStart(13),"       ",first_return(pair,"xy"),"/",first_return(pair,"yx"))
  }
}
