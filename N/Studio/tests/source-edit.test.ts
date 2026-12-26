import { test } from 'node:test'
import assert from 'node:assert/strict'
import { linkSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, symlinkSync, unlinkSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { displayName, COMPOSITES, isCompositePath, isProgramPath, KERNEL, pathFromSlug, PROGRAMS, urlForPath } from '../src/lib/paths.ts'

const paths = [...Object.values(PROGRAMS), ...Object.values(COMPOSITES)]
const excluded = ['Math/FTN.n', 'Math/other.n', 'Math/Primitives.Other.n',
  'Math/interactions.in', 'Math/interactions.Math.in', 'Math/interactions.Physics.in', 'Math/interactions.Computation.in',
  'Math/Composites.in', 'Math/Composites.Math.in', 'Math/Composites.Physics.in', 'Math/Composites.Computation.in',
  'Math/Composites.Other.n', 'Math/Primitives.in', 'Math/other.in']

test('only Primitives, Composites and their masks have N source routes', () => {
  assert.deepEqual(PROGRAMS, {
    Primitives: 'Math/Primitives.n',
    Math: 'Math/Primitives.Math.n',
    Physics: 'Math/Primitives.Physics.n',
    Computation: 'Math/Primitives.Computation.n',
  })
  assert.deepEqual(COMPOSITES, {
    Primitives: 'Math/Composites.n',
    Math: 'Math/Composites.Math.n',
    Physics: 'Math/Composites.Physics.n',
    Computation: 'Math/Composites.Computation.n',
  })
  assert.equal(pathFromSlug(), KERNEL)
  for (const path of paths) {
    assert.ok(isProgramPath(path))
    const stem = path.slice(0, path.lastIndexOf('.'))
    assert.equal(displayName(path), stem.split('/')[1])
    assert.equal(urlForPath(path), '/' + stem)
    assert.equal(pathFromSlug(path.split('/')), path)
    assert.equal(pathFromSlug(urlForPath(path).slice(1).split('/')), path)
  }
  for (const path of [...excluded, 'Math/Primitives.math.n', '../Math/Primitives.n', 'Math/./Primitives.n',
    'Math/composites.n', 'Math/Composites.math.n', '../Math/Composites.n']) {
    assert.ok(!isProgramPath(path))
    assert.ok(!isProgramPath(pathFromSlug(path.split('/'))))
  }
})

// Exercise the actual write lock and path checks in a disposable checkout.
test('both programs and their masks accept drafts but reject stale or unauthorized edits', async t => {
  const cwd = process.cwd()
  const root = realpathSync(mkdtempSync(join(tmpdir(), 'n-editor-')))
  t.after(() => { process.chdir(cwd); rmSync(root, { recursive: true, force: true }) })
  mkdirSync(join(root, 'Math'))
  mkdirSync(join(root, 'N/Studio'), { recursive: true })
  const original = 'dynamize Example as ε\n'
  for (const path of [...paths, ...excluded]) writeFileSync(join(root, path), original)
  process.chdir(join(root, 'N/Studio'))
  const server = await import('../src/lib/studio-server.ts')
  assert.equal(server.ROOT, root)
  assert.equal(server.KERNEL, KERNEL)
  const write = server.writeSourceFile
  const canEdit = server.canEditProgram(new Headers({host: 'localhost:4173'}))
  assert.equal(canEdit, true)
  assert.equal(server.canEditProgram(new Headers({host: 'public.example'})), false)
  const files = server.listFiles(canEdit)
  assert.deepEqual(new Set(files.map(f => f.path)), new Set(paths))
  assert.ok(files.every(f => !f.readonly))
  assert.ok(server.listFiles(false).every(f => f.readonly))

  for (const path of paths) {
    const content = isCompositePath(path)
      ? 'import Primitives\n\ndynamize NorthEast as NE\n    with N and E\n      at 3, 0, 3'
      : 'dynamize North as'
    await assert.rejects(write({ path, content, original }, false), { status: 403 })
    await assert.rejects(write({ path, content }, false, canEdit), { status: 400 })
    const [first, second]: PromiseSettledResult<unknown>[] = await Promise.allSettled([
      write({ path, original, content }, false, canEdit),
      write({ path, original, content: 'stale' }, false, canEdit),
    ])
    assert.equal(first.status, 'fulfilled')
    assert.equal(second.status, 'rejected')
    assert.equal(second.reason.status, 409)
    assert.equal(readFileSync(join(root, path), 'utf8'), content)
  }
  for (const path of excluded) {
    assert.throws(() => server.resolveSourcePath(path), { status: 403 })
    await assert.rejects(write({ path, content: 'denied', original }, false, canEdit), { status: 403 })
    assert.equal(readFileSync(join(root, path), 'utf8'), original)
  }

  for (const path of [PROGRAMS.Math, COMPOSITES.Primitives]) {
    const target = join(root, path)
    for (const link of [symlinkSync, linkSync]) {
      unlinkSync(target)
      link(join(root, 'Math/FTN.n'), target)
      assert.throws(() => server.resolveSourcePath(path), { status: 403 })
      await assert.rejects(write({ path, content: 'denied', original }, false, canEdit), { status: 403 })
    }
  }
  assert.equal(readFileSync(join(root, 'Math/FTN.n'), 'utf8'), original)
})
