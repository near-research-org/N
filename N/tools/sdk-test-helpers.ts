import assert from 'node:assert/strict'
import { mkdtempSync, readFileSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import type { TestContext } from 'node:test'

export const tau = 2 * Math.PI
export function near(actual: number | null, expected: number) {
  assert.ok(actual !== null && Math.abs(actual - expected) < 5e-8, `${actual} ≈ ${expected}`)
}

export function page(t: TestContext) {
  const folder = mkdtempSync(join(tmpdir(), 'n-sdk-'))
  t.after(() => rmSync(folder, { recursive: true, force: true }))
  return join(folder, 'example.html')
}

export function snapshot(html: string) {
  const source = readFileSync(html, 'utf8')
  return JSON.parse(source.split('id="photon-run">')[1].split('</script>')[0])
}
