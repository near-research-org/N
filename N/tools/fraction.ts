/** Reduced rationals. Numeric inputs retain their exact binary64 value. */
type Rational = Fraction | number | bigint

export function gcd(a: bigint, b: bigint): bigint {
  while (b) [a, b] = [b, a % b]
  return a < 0n ? -a : a
}

export function lcm(a: bigint, b: bigint): bigint {
  if (!a || !b) return 0n
  const result = a / gcd(a, b) * b
  return result < 0n ? -result : result
}

function parts(value: Rational | string): [bigint, bigint] {
  if (value instanceof Fraction) return [value.numerator, value.denominator]
  if (typeof value === 'bigint') return [value, 1n]
  if (typeof value === 'number') {
    if (!Number.isFinite(value)) throw new RangeError('Expected a finite number')
    let denominator = 1n
    while (!Number.isInteger(value)) {
      value *= 2
      denominator <<= 1n
    }
    return [BigInt(value), denominator]
  }
  const ratio = /^([+-]?\d+)\/(\d+)$/.exec(value.trim())
  if (ratio) return [BigInt(ratio[1]), BigInt(ratio[2])]
  const decimal = /^([+-]?)(\d*)(?:\.(\d*))?(?:[eE]([+-]?\d+))?$/.exec(value.trim())
  if (!decimal || !(decimal[2] || decimal[3])) throw new TypeError('Expected a rational number')
  const digits = decimal[3] ?? ''
  const n = BigInt(decimal[1] + decimal[2] + digits)
  const scale = BigInt(digits.length) - BigInt(decimal[4] ?? 0)
  return scale < 0n ? [n * 10n ** -scale, 1n] : [n, 10n ** scale]
}

export class Fraction {
  readonly numerator: bigint
  readonly denominator: bigint

  constructor(value: Rational | string, denominator: bigint | number = 1n) {
    const [n, base] = parts(value)
    const d = base * BigInt(denominator)
    if (!d) throw new RangeError('Zero denominator')
    const factor = gcd(n, d) * (d < 0n ? -1n : 1n)
    this.numerator = n / factor
    this.denominator = d / factor
    Object.freeze(this)
  }

  add(value: Rational) {
    const [n, d] = parts(value)
    return new Fraction(this.numerator * d + n * this.denominator, this.denominator * d)
  }

  sub(value: Rational) {
    const [n, d] = parts(value)
    return new Fraction(this.numerator * d - n * this.denominator, this.denominator * d)
  }

  mul(value: Rational) {
    const [n, d] = parts(value)
    return new Fraction(this.numerator * n, this.denominator * d)
  }

  div(value: Rational) {
    const [n, d] = parts(value)
    return new Fraction(this.numerator * d, this.denominator * n)
  }

  floor() {
    const n = this.numerator, d = this.denominator
    return n / d - (n < 0n && n % d ? 1n : 0n)
  }

  mod(value: Rational) { return this.sub(new Fraction(value).mul(this.div(value).floor())) }
  neg() { return new Fraction(-this.numerator, this.denominator) }
  abs(): Fraction { return this.numerator < 0n ? this.neg() : this }
  eq(value: Rational) { return this.sub(value).numerator === 0n }
  lt(value: Rational) { return this.sub(value).numerator < 0n }
  gt(value: Rational) { return this.sub(value).numerator > 0n }

  toString() {
    return this.denominator === 1n ? String(this.numerator) : this.numerator + '/' + this.denominator
  }

  valueOf(): number {
    if (this.numerator < 0n) return -this.neg().valueOf()
    if (!this.numerator) return 0
    // Scale to 53 significant bits, then round ties to even before conversion.
    const n = this.numerator, d = this.denominator
    let exponent = n.toString(2).length - d.toString(2).length
    if ((n << BigInt(-exponent)) < d) exponent--
    const scale = Math.max(-1074, exponent - 52)
    const top = n << BigInt(Math.max(0, -scale))
    const bottom = d << BigInt(Math.max(0, scale))
    const quotient = top / bottom, twice = (top % bottom) * 2n
    const up = twice > bottom || (twice === bottom && quotient % 2n !== 0n)
    return Number(quotient + BigInt(up)) * 2 ** scale
  }
}
