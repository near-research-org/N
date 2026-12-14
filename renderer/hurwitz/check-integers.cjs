const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const vm = require('node:vm')
const source = fs.readFileSync(path.join(__dirname, 'integers.js'), 'utf8')
const {units, shell, isPrime, formatCoordinate, normOf} =
  vm.runInNewContext(source + '\n;({units, shell, isPrime, formatCoordinate, normOf})')

// Preserve the viewer's existing order independently of enumeration order.
const key = q => q.join(',')
const signs = '---- --++ -+-+ -++- ++++ ++-- +-+- +--+ +--- +-++ ++-+ +++- -+++ -+-- --+- ---+'
const expectedUnits = signs.split(' ').map(s => key([...s].map(c => c === '+' ? 1 : -1)))
expectedUnits.push('2,0,0,0','0,-2,0,0','0,0,-2,0','0,0,0,-2',
                   '-2,0,0,0','0,2,0,0','0,0,2,0','0,0,0,2')
assert.deepEqual(Array.from(units, key), expectedUnits)

// Exhaust both allowed lattices inside a box, using doubled coordinates.
const limit = 16
const bound = 2 * Math.sqrt(limit)
const expected = Array.from({length: limit + 1}, () => new Set())
for (const start of [-bound, -bound + 1])
  for (let w = start; w <= bound; w += 2)
    for (let x = start; x <= bound; x += 2)
      for (let y = start; y <= bound; y += 2)
        for (let z = start; z <= bound; z += 2) {
          const n = (w*w + x*x + y*y + z*z) / 4
          if (n <= limit) expected[n].add(key([w,x,y,z]))
        }

function check(n) {
  const rows = shell(n)
  const seen = new Set()
  for (const q of rows) {
    assert.equal(q.length, 4)
    assert.ok(q.every(c => Number.isInteger(c) && (c - q[0]) % 2 === 0))
    assert.equal(q.reduce((total, c) => total + c*c, 0), 4*n)
    assert.equal(normOf(q), n)
    seen.add(key(q))
  }
  assert.equal(seen.size, rows.length, 'duplicate at norm ' + n)
  return seen
}
for (const [n, points] of expected.entries()) assert.deepEqual(check(n), points)
assert.deepEqual(expected[1], new Set(expectedUnits))

// For positive n the count is 24 times the sum of the odd divisors of n.
for (const n of [25, 27, 32, 49, 60, 64, 97, 128]) {
  let count = 0
  for (let d = 1; d <= n; d += 2) if (n % d === 0) count += 24*d
  assert.equal(check(n).size, count, 'wrong count at norm ' + n)
}

for (let n = 0; n <= 257; n++) {
  let prime = n >= 2
  for (let d = 2; d < n; d++) if (n % d === 0) prime = false
  assert.equal(isPrime(n), prime, 'wrong primality at norm ' + n)
}
for (const [n, text] of [[0,'0'],[-0,'0'],[1,'+½'],[-1,'−½'],[2,'+1'],[-2,'−1'],
                        [3,'+1½'],[-3,'−1½'],[20,'+10'],[-21,'−10½']])
  assert.equal(formatCoordinate(n), text)

console.log('Verified unit order, all coordinates through norm 16, eight higher shells, primality through 257 and signed fractions.')
