import assert from "node:assert/strict"
import test from "node:test"
import { Decimal } from "decimal.js"
import { Photon } from "./sdk.ts"
import { advance, first_return, mul, read, seed, squared, step } from "./product_probe.ts"

const orders = ["xy","yx"]
const hands = [[-1,"xy"],[1,"yx"]] as const
type Pair = ReturnType<typeof seed>

function pairNear(actual: Pair, expected: readonly (readonly Decimal.Value[])[], tol = "1e-23") {
  actual.forEach((p,i) => p.forEach((a,j) => assert.ok(a.sub(expected[i][j]).abs().lt(tol))))
}

test("fractional product against SDK", () => {
  for (const [hand,order] of hands) {
    for (const s of new Photon({hand,energy:2.7}).sample({until:5,every:.125}))
      pairNear(advance(seed(1),s.t,order),[s.q1,s.q2],"1e-14")
  }
})

test("all shifted Hurwitz units", () => {
  // Independently select pairs by applying the original update twice.
  const candidates: Decimal[][] = []
  const values = [-2,-1,0,1,2]
  for (const a of values) for (const b of values) for (const c of values) for (const d of values) {
    if (a !== 2 && a*a+b*b+c*c+d*d === 4)
      candidates.push([a/2-1,b/2,c/2,d/2].map(x => new Decimal(x)))
  }
  assert.equal(candidates.length,23)
  for (const order of orders) {
    const periods: Record<number,number> = {}
    for (const x of candidates) for (const y of candidates) {
      const pair: Pair = [x,y], one = step(pair,order), two = step(one,order)
      if (pair.some((p,i) => !squared(two[i]).eq(squared(p)))) {
        assert.throws(() => advance(pair,.5,order),/lengths/)
        continue
      }
      const period = first_return(pair,order,4)
      assert.ok(period)
      periods[period] = (periods[period] ?? 0)+1
      pairNear(advance(pair,1,order),one)
      if (period === 2) {
        assert.throws(() => advance(pair,.5,order),/axis/)
        continue
      }
      const half = advance(pair,.5,order)
      pairNear(advance(half,.5,order),one)
      pairNear(advance(half,-.5,order),pair)
      pairNear(advance(pair,period,order),pair)
    }
    assert.deepEqual(periods,{4:24,3:48,2:22})
  }
})

test("composition for real coefficients", () => {
  for (const order of orders) {
    for (const k of ["0.0001",".37","1.29","1.9999"]) {
      const pair = seed(k), a = advance(pair,".137",order)
      pairNear(advance(a,".863",order),step(pair,order))
      pairNear(advance(a,"2.125",order),advance(pair,"2.262",order))
      pairNear(advance(a,"-.137",order),pair)
      pairNear(advance(pair,2,order),step(step(pair,order),order))
    }
    const fixed = [[0,0,0,0],[2,1,0,0]] as const
    assert.deepEqual(advance(fixed,.43,order).map(q => q.map(Number)),fixed)
  }
})

test("four spins as two whole inputs", () => {
  // N.Pairing.Ensemble.crossTerms, in undoubled coordinates.
  const up = [-.5,.5,.5,.5], clock = [0,0,1,0]
  const a = [-1,0,0,0], b = mul(clock,up), c = mul(up,b), d = clock
  const add = (p: number[], q: number[]) => p.map((x,i) => x+q[i])
  const totals = [add(a,c),add(b,d)] as const
  assert.deepEqual(add(mul(a,b),mul(c,d)),clock)
  assert.deepEqual(mul(...totals),[0,0,-1,0])
  for (const matched of [[a,b],[c,d]] as const)
    assert.throws(() => advance(matched,.5),/lengths/)
  pairNear(advance(advance(totals,.5),.5),step(totals))
})

test("unit pair matches SDK even when optical energy changes", () => {
  for (const [hand,order] of hands) for (const energy of [1,2]) {
    let pair = seed(1)
    for (const s of new Photon({hand,energy}).sample({until:8,every:1})) {
      assert.deepEqual(pair.map(p => p.map(Number)),[[...s.q1],[...s.q2]])
      pair = step(pair,order)
    }
  }
})

test("first returns and measured heading angles", () => {
  for (const [k,period] of [[.5,6],[1,4],[1.5,3]]) for (const order of orders) {
    assert.equal(first_return(seed(k),order),period)
    assert.ok(Math.abs(read(seed(k))[3]-360/period) < 5e-8)
  }
})

test("product and travel without renormalizing", () => {
  for (let i = 1; i < 40; i++) {
    const k = new Decimal(i).div(20)
    for (const order of orders) {
      let pair = seed(k)
      for (let n = 0; n < 120; n++) {
        const [product,density,d] = read(pair)
        const errors = [squared(pair[0]).sub(k),squared(pair[1]).sub(k),
          mul(...pair)[0],density.sub(k.mul(k)),d.mul(d).add(k.sub(1).pow(2)).sub(1),
          product[0].div(density).add(1).sub(k),product[2].div(density).sub(d),product[1],product[3]]
        for (const error of errors) assert.ok(error.abs().lt("1e-48"))
        pair = step(pair,order)
      }
    }
  }
})

test("equal lengths and initial purity alone are insufficient", () => {
  const a = new Decimal("-.4"), b = new Decimal(".34").sqrt(), h = new Decimal(".5")
  const pair: Pair = [[a,h,b.neg(),h.neg()],[a,h,b,h.neg()]]
  assert.ok(squared(pair[0]).sub(1).abs().lt("5e-8"))
  assert.ok(squared(pair[1]).sub(1).abs().lt("5e-8"))
  assert.ok(mul(...pair)[0].abs().lt("5e-8"))
  assert.ok(squared(step(pair)[0]).sub("1.2").abs().lt("5e-8"))
})
