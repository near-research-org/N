import assert from 'node:assert/strict'
import { spawn, type ChildProcess } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { once } from 'node:events'
import {
  existsSync, linkSync, lstatSync, mkdtempSync, readFileSync, readdirSync, renameSync, rmSync, symlinkSync, writeFileSync,
} from 'node:fs'
import { request } from 'node:http'
import { relative, resolve } from 'node:path'
import { after, before, test } from 'node:test'
import { formatNSource } from '../src/lib/formatter.ts'
import { indexSource, parseSource, rotateLoop, sourceImports } from '../src/lib/language.ts'
import { joinSource, splitPreamble } from '../src/lib/paths.ts'
import type { FileDocument, FileEntry, FormatResponse, HealthResponse, VerifyResult } from '../src/lib/types.ts'

const studio = resolve(import.meta.dirname, '..')
const root = resolve(studio, '../..')
const hello = 'Experimental/Hello.lean'
const kernel = 'Math/Primitives.n'
function domainFiles() {
  const paths = [kernel]
  for (const folder of ['ComputerScience', 'Experimental', 'Langlands', 'StandardModel']) {
    const dir = resolve(root, folder)
    for (const name of readdirSync(dir, { recursive: true, encoding: 'utf8' })) {
      if (!name.endsWith('.lean') || name.split('/').some(part => part.startsWith('.'))) continue
      const stat = lstatSync(resolve(dir, name))
      if (stat.isFile() && stat.nlink === 1) paths.push(folder + '/' + name)
    }
  }
  return paths.sort()
}
const read = (path: string) => readFileSync(resolve(root, path), 'utf8')
let server: ChildProcess
let url: string

before(async () => {
  server = spawn(process.execPath, ['node_modules/next/dist/bin/next', 'start', '-H', '127.0.0.1', '-p', '0'], {
    cwd: studio, stdio: ['ignore', 'pipe', 'inherit'], env: { ...process.env, NEXT_TELEMETRY_DISABLED: '1' },
  })
  await new Promise<void>((ready, reject) => {
    let logs = ''
    const timeout = setTimeout(() => reject(new Error(logs || 'Next failed to start')), 20_000)
    server.once('error', reject)
    server.once('exit', code => { clearTimeout(timeout); reject(new Error('Next exited ' + code + logs)) })
    server.stdout!.on('data', chunk => {
      logs += chunk
      const match = logs.match(/http:\/\/127\.0\.0\.1:\d+/)
      if (match && logs.includes('Ready')) {
        url = match[0]
        clearTimeout(timeout)
        ready()
      }
    })
  })
  console.log('Testing production server at', url)
})

after(async () => {
  if (server?.pid && server.exitCode === null) {
    const exited = once(server, 'exit')
    server.kill('SIGTERM')
    const timeout = setTimeout(() => server.kill('SIGKILL'), 8000)
    const [code, signal] = await exited
    clearTimeout(timeout)
    assert.ok(code === 0 || code === 143 || signal === 'SIGTERM', 'Next did not shut down cleanly')
  }
  for (const dir of ['N/Studio/.studio-scratch', 'Flake/Lean/.lake/studio-scratch']) {
    if (existsSync(resolve(root, dir))) assert.deepEqual(readdirSync(resolve(root, dir)), [])
  }
})

async function api<T = unknown>(route: string, body?: object, status = 200, headers = {}): Promise<T> {
  const response = await fetch(url + '/api/' + route, {
    ...(body && { method: 'POST', body: JSON.stringify(body) }),
    headers: { 'Content-Type': 'application/json', ...headers }, signal: AbortSignal.timeout(90_000),
  })
  const data = await response.text()
  assert.equal(response.status, status, route + ' ' + data.slice(0, 500))
  return JSON.parse(data)
}
const file = (path: string, status = 200) => api<FileDocument>('file?path=' + encodeURIComponent(path), undefined, status)
function verified(result: VerifyResult) {
  for (const key of ['ok', 'lintOk', 'leanOk', 'auditOk'] as const) {
    assert.equal(result[key], true, key + ' ' + JSON.stringify(result.diagnostics))
  }
  assert.equal(result.axiomsUsed, 0)
  assert.ok((result.declarationsAudited ?? 0) > 0)
}

test('health reports live n-dev Lean', async () => {
  const health = await api<HealthResponse>('health')
  assert.equal(health.ok, true)
  assert.equal(health.container, 'n-dev')
  assert.match(health.leanToolchain, /Lean .*version 4\.32\.2\b/)
})

test('file list and file content match the domain folders and the editable program', async () => {
  const files = await api<FileEntry[]>('files')
  const expected = domainFiles()
  assert.deepEqual(files.filter(f => f.group !== 'Scratch').map(f => f.path).sort(), expected)
  assert.deepEqual(files.filter(f => f.readonly).map(f => f.path), [])
  for (const path of expected) {
    const { content, readonly } = await file(path)
    assert.equal(content, read(path))
    assert.equal(readonly, false)
    const { preamble, body } = splitPreamble(content)
    assert.equal(joinSource(preamble, body), content)
    assert.doesNotMatch(body, /^(?:module|prelude|import)\b/)
  }
})

test('live domain discovery tracks nested files and renames without following links', async t => {
  const dir = mkdtempSync(resolve(root, 'StandardModel/Live'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const folder = relative(root, dir)
  const original = folder + '/First.lean'
  const renamed = folder + '/Second.lean'
  const source = 'prelude\nimport StandardModel.Bosons\n\ndynamize σ₁¹ and σ₁¹ as Pair and κ₂²\n    with H and H\n'
  const listing = async () => (await api<FileEntry[]>('files')).map(f => f.path).filter(p => p.startsWith(folder + '/'))
  assert.deepEqual(await listing(), [])
  writeFileSync(resolve(root, original), source)
  writeFileSync(resolve(dir, 'skip.txt'), '')
  writeFileSync(resolve(dir, '.hidden.lean'), '')
  symlinkSync(resolve(root, kernel), resolve(dir, 'Linked.lean'))
  symlinkSync(resolve(root, 'N'), resolve(dir, 'Outside'))
  linkSync(resolve(dir, 'skip.txt'), resolve(dir, 'Hard.lean'))
  assert.deepEqual(await listing(), [original])
  assert.equal((await file(original)).content, source)
  for (const name of ['Linked.lean', 'Outside/Verifier.lean', 'Hard.lean', '.hidden.lean', '../Bosons.lean']) {
    await file(folder + '/' + name, 403)
    await api('save', { path: folder + '/' + name, original: 'stale', content: 'denied' }, 403)
  }
  renameSync(resolve(root, original), resolve(root, renamed))
  assert.deepEqual(await listing(), [renamed])
  await file(original, 403)
  const next = await api<FileDocument>('file?axes=1&path=' + encodeURIComponent(renamed))
  assert.equal(next.axes?.['σ₁¹'], 3)
  assert.equal(next.readonly, false)
  await api('save', { path: renamed, original: source, content: source + '\n' })
  assert.equal(read(renamed), source + '\n')
  rmSync(resolve(root, renamed))
  assert.deepEqual(await listing(), [])
})

test('three Fermion generations share one equilibrium and turn independently', async () => {
  const path = 'StandardModel/Fermions.lean'
  const { content, axes } = await api<FileDocument>('file?axes=1&path=' + encodeURIComponent(path))
  const result = await api<VerifyResult>('verify', { path, code: content })
  verified(result)
  assert.deepEqual(result.diagnostics, [])
  const { body, offset } = splitPreamble(content)
  const cycles = [
    ['g and γ as Up and u', 'γ and W as Electron and e', 'W and Z as Down and d', 'Z and g as ElectronNeutrino and ν'],
    ['g and W as Charm and ch', 'γ and Z as Muon and μ', 'W and g as Strange and s', 'Z and γ as MuonNeutrino and νμ'],
    ['g and Z as Top and t', 'γ and g as Tauon and ττ', 'W and γ as Bottom and b', 'Z and W as TauNeutrino and ντ'],
  ]
  for (const [mode, groups, starts] of [
    ['forward', cycles.map(rows => rows.slice(0, 3)), [4, 37, 70]],
    ['static', [['H and H as Vacuum and v']], [85]],
    ['backward', cycles.map(rows => [rows[2], rows[3], rows[0]]), [22, 55, 88]],
  ] as const) {
    const { html, lineNumbers, lineCount } = parseSource(body, mode, axes, 0, offset)
    const text = html.replace(/<[^>]+>/g, '').trim().split('\u200b').filter(Boolean).map(s => s.trim().replace(/\s+/g, ' '))
    assert.deepEqual(text, groups.map(rows => {
      const named = rows.map((row, i) => ['with', 'or', 'and'][i] + ' ' + row)
      return ['dynamize σ₁¹ and σ₁¹ as Fermion and ψ₂²', ...named].join(' ')
    }))
    assert.equal(html.match(/data-header/g)?.length, groups.length)
    assert.equal(lineNumbers.length, lineCount)
    assert.deepEqual(lineNumbers, starts.flatMap((start, i) => Array.from({ length: groups[i].length + 2 }, (_, j) => start + j)))
  }
  const missing = await api<VerifyResult>('verify', { code: content.slice(0, content.lastIndexOf('dynamize')) })
  verified(missing)
  assert.ok(missing.diagnostics.some(d => d.severity === 'warning' && d.message.includes('missing static')))
  const moving = await api<VerifyResult>('verify', { code: content.replace(/H\s+and\s+H/, 'H and g') })
  assert.equal(moving.leanOk, false)
  assert.ok(moving.diagnostics.some(d => d.message.includes('every axis to be neutral')))
  // A shared endpoint must retain its state across the two witnesses.
  const mismatch = content.replace(/with W\s+and Z\s+as Down\s+and d/, 'with W and Z as Down and e')
  const wrongAlias = await api<VerifyResult>('verify', { code: mismatch })
  assert.equal(wrongAlias.leanOk, false)
  assert.ok(wrongAlias.diagnostics.some(d => d.message.includes('does not match the checked row')))
})

test('state coloring follows declarations across imports and local shadowing', () => {
  const code = [
    '/- commented out', 'import Ignored', '-/', 'import Synthetic.Source',
    'dynamize A and B as Ring and R',
    '    with ↑ and ∅ as Blue and x',
    '      or ─ and ↻ as Red and y',
    '     and ↓ and ∅ as Green and z',
  ].join('\n')
  assert.deepEqual(sourceImports(code), ['Synthetic.Source'])
  const index = indexSource(code, {})
  const pair = 'dynamize R and R as Pair and P\n    with x and Red as Mixed and m'
  const { html } = parseSource(pair, 'forward', index)
  assert.match(html, /class="sym val-mem-pos">x</)
  assert.match(html, /class="sym val-time-pos">Red</)
  assert.match(html, /--state-poles:var\(--pole-mem-pos\) 30%,var\(--pole-time-pos\) 70%">m</)
  for (const typed of ['Red′', 'y′']) {
    const derived = parseSource(pair.replace('Red', typed), 'forward', index).html
    assert.ok(derived.includes('class="sym val-time-neg">' + typed + '<'))
    assert.match(derived, /--state-poles:var\(--pole-mem-pos\) 30%,var\(--pole-time-neg\) 70%">m</)
  }
  assert.equal(index['x′'], undefined)
  const fixed = indexSource(code.replaceAll('and ∅', 'and ↻'), {})
  assert.equal(fixed['y′'], fixed.y)
  const shadowed = indexSource(code.replace('↑ and ∅', '─ and ↺'), index)
  assert.match(parseSource(pair, 'forward', shadowed).html, /class="sym val-time-neg">x</)
})

test('imported state poles propagate through paired and nested rows without carrier rims', async () => {
  const load = (name: string) => api<FileDocument>('file?axes=1&path=StandardModel/' + name + '.lean')
  const fermions = await load('Fermions')
  const hadrons = await load('Hadrons')
  const { body } = splitPreamble(hadrons.content)
  const equilibrium = parseSource(body, 'static', hadrons.axes).html.replace(/<[^>]+>/g, '')
  assert.match(equilibrium, /with v\s+and v\s+as Condensate\s+and Ω/)
  assert.equal(equilibrium.match(/dynamize/g)?.length, 1)
  for (const mode of ['forward', 'backward'] as const) {
    const prefix = mode === 'forward' ? 'val-' : 'anti-'
    const { html } = parseSource(fermions.content, mode, fermions.axes)
    for (const [state, role] of Object.entries({ g: 'mem-pos', γ: 'time-pos', W: 'mem-neg', Z: 'time-neg' })) {
      const omitted = mode === 'forward' ? 'Z' : 'γ'
      assert.equal(html.split('<span class="sym ' + prefix + role + '">' + state + '</span>').length - 1,
        state === omitted ? 3 : 5)
    }
    const pairs = [...html.matchAll(/class="sym sym-state" style="--state-poles:([^"]+)">([^<]+)</g)]
    assert.equal(pairs.length, 9)
    for (const [, gradient] of pairs) assert.equal(gradient.split(',').length, 2)
    const up = pairs.find(([, , state]) => state === 'u')![1]
    assert.equal(up, 'var(--pole-mem-pos) 30%,var(--pole-time-pos) 70%')
    assert.equal(html.match(/data-prism/g)?.length, 9)
    const nested = parseSource(hadrons.content, mode, hadrons.axes).html
    assert.ok(nested.includes('--state-poles:' + up + '">u<'))
    assert.ok(nested.includes('--state-poles:var(--pole-mem-neg) 30%,var(--pole-time-neg) 70%">d<'))
    assert.equal(nested.match(/data-prism/g)?.length, 27)
    assert.doesNotMatch(nested, /̄/)
    const lines = nested.split(/<span data-block=/).slice(1).map(s =>
      s.slice(s.indexOf('>') + 1).replace(/<[^>]+>|\p{M}/gu, ''))
    for (let i = 0; i < lines.length; i += 4) {
      const block = lines.slice(i, i + 4)
      const named = block.filter(line => line.includes(' as '))
      assert.equal(new Set(block.map(line => line.indexOf(' and ', line.search(/\S/)))).size, 1)
      assert.equal(new Set(named.map(line => line.indexOf(' as '))).size, 1)
      assert.equal(new Set(named.map(line => line.lastIndexOf(' and '))).size, 1)
    }
    const aliases = parseSource('dynamize σ₁¹ and σ₁¹ as Sample and S₂²\n    with Gluon and Photon as First and K', mode, fermions.axes)
    assert.ok(aliases.html.includes('--state-poles:' + up + '">K<'))
  }
})

test('moving diagonals fail even through aliases and nested products', async () => {
  for (const [module, axis, pairs] of [
    ['Bosons', 'σ₁¹', ['g and g', 'γ and γ', 'W and W']],
    ['Bosons', 'σ₁¹', ['g and Gluon', 'γ and Photon', 'W and WBoson']],
    ['Fermions', 'ψ₂²', ['u and u', 'e and e', 'd and d']],
    ['Fermions', 'ψ₂²', ['u and d̄', 'e and ν̄', 'd and ū']],
  ] as const) {
    const code = [
      'prelude', 'import StandardModel.' + module, '',
      `dynamize ${axis} and ${axis} as Diagonal and ρ`,
      ...pairs.map((pair, i) => ['    with ', '      or ', '     and '][i] + pair), '',
    ].join('\n')
    const result = await api<VerifyResult>('verify', { code })
    assert.equal(result.leanOk, false)
    assert.ok(result.diagnostics.some(d => d.message.includes('invariant diagonal')))
  }
})

test('a nested orbit depends on relative phases and ignores the choice of opening tick', async () => {
  const header = 'prelude\nimport StandardModel.Fermions\n\n'
  const body = [
    'dynamize ψ₂² and ψ₂² as Cross and Ω₄⁴',
    '    with Up and Strangē',
    '      or Electron and MuonNeutrinō',
    '     and Down and Charm̄',
  ].join('\n')
  for (const shift of [0, 1, -1]) {
    verified(await api<VerifyResult>('verify', { code: header + rotateLoop(body, 1, shift) }))
  }
  const duplicate = await api<VerifyResult>('verify', { code: header + body + '\n\n' + rotateLoop(body, 1, 1) })
  assert.equal(duplicate.leanOk, false)
  assert.ok(duplicate.diagnostics.some(d => d.message.includes('duplicate orbit')))
  const broken = await api<VerifyResult>('verify', { code: header + body.replace('MuonNeutrinō', 'Muon̄') })
  assert.equal(broken.leanOk, false)
  assert.ok(broken.diagnostics.some(d => /invalid (`dynamize` step|three-row)/.test(d.message)))
})

test('C11 checks each quadrature cycle, its dual and the equilibrium', async () => {
  for (const [path, start, halt, cycles] of [
    [kernel, 'τ', '0(─ ∅)', 1],
    ['StandardModel/Bosons.lean', 'g', 'H(─ ∅)', 1],
    ['StandardModel/Fermions.lean', 'u: g', 'H(─ ∅) + H(─ ∅)', 3],
    ['StandardModel/Hadrons.lean', 'p: u/g', Array(4).fill('v/H(─ ∅)').join(' + '), 9],
  ] as const) {
    const result = await api<VerifyResult>('run', { path, code: read(path) })
    verified(result)
    const expectedWarnings = parseSource(read(path)).blocks.flatMap(({ rows }) =>
      rows.some(row => row.alias) ? rows.filter(row => !row.axisBranch && !row.alias).map(row => row.line) : [])
    assert.deepEqual(result.diagnostics.map(d => d.line), expectedWarnings)
    for (const warning of result.diagnostics) {
      assert.equal(warning.severity, 'warning')
      assert.match(warning.message, /missing row alias/)
    }
    assert.equal(result.runOk, true, result.compileError || result.stderr)
    assert.equal(result.exitCode, 0)
    const lines = result.stdout!.trim().split('\n')
    assert.equal(lines.length, 2 * cycles + 1)
    assert.ok(lines[0].includes(start + '(↑ ∅)'))
    if (path === kernel) assert.ok(lines[1].includes('̄(↓ ∅)'))
    else if (path === 'StandardModel/Fermions.lean') assert.match(lines[1], /^Fermion: d: W\(↓ ∅\)/)
    else if (path === 'StandardModel/Hadrons.lean') assert.match(lines[1], /^Hadron: n: d\/W\(↓ ∅\)/)
    for (const line of lines.slice(0, -1)) {
      const ticks = line.replace(/^[^:]+: /, '').split(' → ')
      assert.equal(ticks.pop(), 'closed')
      assert.equal(ticks.length, 5)
      assert.equal(ticks[0], ticks[4])
      assert.equal(new Set(ticks.slice(0, 4)).size, 4)
    }
    if (path === 'StandardModel/Bosons.lean') {
      assert.equal(lines[0], 'Spin: g(↑ ∅) → γ(─ ↻) → W(↓ ∅) → Z(─ ↺) → g(↑ ∅) → closed')
      assert.equal(lines[1], 'Spin: W(↓ ∅) → Z(─ ↺) → g(↑ ∅) → γ(─ ↻) → W(↓ ∅) → closed')
    } else if (path === kernel) {
      assert.equal(lines[0], 'Prime: τ(↑ ∅) → ι(─ ↻) → π(↓ ∅) → ι′(─ ↺) → τ(↑ ∅) → closed')
      assert.match(lines[1], /\(↓ ∅\) → [^()]*\(─ ↺\) → [^()]*\(↑ ∅\) → [^()]*′[^()]*\(─ ↻\) → [^()]*\(↓ ∅\)/)
    }
    assert.ok(lines.at(-1)!.endsWith(halt + ' → ∅'))
  }
})

test('gauge offsets reserve the full orbit and keep each visible separator consecutive', () => {
  let axes = {}
  for (const [path, count] of [
    [kernel, 3], ['StandardModel/Bosons.lean', 3],
    ['StandardModel/Fermions.lean', 3], ['StandardModel/Hadrons.lean', 9],
  ] as const) {
    const { body, offset } = splitPreamble(read(path))
    assert.doesNotMatch(body, /̄|γ′/)
    axes = indexSource(body, axes)
    const { blocks } = parseSource(body, 'forward', axes)
    const sharedStatic = path === 'StandardModel/Fermions.lean' || path === 'StandardModel/Hadrons.lean'
    const hasVariants = path === 'StandardModel/Bosons.lean'
    if (hasVariants) {
      assert.deepEqual(blocks.filter(b => b.name === 'Color').map(b => b.rows.length), [3, 3, 3, 1, 3, 3, 3])
      assert.deepEqual(blocks.filter(b => b.name === 'Spin').map(b => b.rows.length), [3, 3, 1])
    } else {
      assert.deepEqual(blocks.map(b => b.rows.length), [...Array(sharedStatic ? 2 * count : count).fill(3), 1])
    }
    const stride = 5 // header + explicit rows + separator
    for (const mode of ['forward', 'static', 'backward'] as const) {
      const reference = parseSource(body, mode, axes)
      for (const gauge of [0, 1, 2] as const) {
        const { html, lineNumbers, lineCount } = parseSource(body, mode, axes, gauge, offset)
        if (hasVariants) {
          assert.equal(html.slice(html.indexOf('\u200b')), reference.html.slice(reference.html.indexOf('\u200b')))
        } else {
          assert.equal(html, reference.html)
        }
        const frozen = mode === 'static'
        const visible = frozen && sharedStatic ? [count - 1] : Array.from({ length: count }, (_, i) => i)
        const shift = frozen ? 3 * stride : (mode === 'backward' ? 3 * stride + 3 : 0) + gauge * stride
        assert.equal(lineCount, lineNumbers.length)
        assert.deepEqual(lineNumbers, visible.flatMap(i => Array.from({ length: frozen ? 3 : stride },
          (_, j) => offset + 1 + i * (6 * stride + 3) + shift + j)))
        assert.equal(html.match(/data-header/g)?.length, visible.length)
        assert.equal(html.match(/data-loop-row="first"/g)?.length ?? 0, frozen ? 0 : count)
        assert.equal(html.match(/data-loop-row="last"/g)?.length ?? 0, frozen ? 0 : count)
        const text = html.replace(/<[^>]+>/g, '').replace(/\s+/g, ' ')
        if (!sharedStatic && frozen) {
          assert.match(text, /with ─ and ∅ as (Zero and 0|Higgs and H)/)
          assert.doesNotMatch(text, /[↑↓↻↺]/)
        } else if (!sharedStatic && mode === 'backward') {
          const crossing = path === kernel ? 'Iota and ι' : 'ZBoson and Z'
          assert.ok(text.includes('or ─ and ↺ as ' + crossing + ' and ↑ and ∅ as '), text)
          assert.match(text, /with ↓ and ∅ as (Pi and π|WBoson and W)/)
          assert.match(text, /and ↑ and ∅ as (Tau and τ|Gluon and g)/)
        }
      }
    }
    for (const block of blocks.filter(b => b.rows.length > 1)) {
      const rotated = rotateLoop(body, block.line, 1)
      assert.notEqual(rotated, body)
      assert.equal(rotateLoop(rotated, block.line, 2), body)
    }
  }
})

test('nested companion triples retain the exact selected source order through rotation', () => {
  const compact = (text: string) => text.trim().replace(/\s+/g, ' ')
  for (const file of ['Fermions', 'Hadrons']) {
    const { body } = splitPreamble(read('Physics/' + file + '.lean'))
    const { blocks } = parseSource(body)
    for (const mode of ['forward', 'backward'] as const) {
      const selected = blocks.slice(0, -1).filter((_, i) => i % 2 === (mode === 'forward' ? 0 : 1))
      for (const delta of [0, 1, -1]) {
        const source = selected.reduce((code, b) => rotateLoop(code, b.line, delta), body)
        const lines = source.split('\n')
        // Each gauge displays one of the three generations in each group.
        for (const gauge of [0, 1, 2] as const) {
          const visible = selected.filter((_, i) => i % 3 === gauge)
          const { html, sourceLines } = parseSource(source, mode, {}, gauge)
          const groups = html.replace(/<[^>]+>/g, '').split('\u200b').filter(Boolean).map(compact)
          assert.deepEqual(groups, visible.map(b => compact(lines.slice(b.line - 1, b.line + 3).join(' '))))
          assert.deepEqual(visible.map((_, i) => sourceLines[i * 5]), visible.map(b => b.line))
        }
      }
    }
  }
})

test('each source variant displays its own rows, labels and rotation target exactly once', () => {
  const { body } = splitPreamble(read('StandardModel/Bosons.lean'))
  const names = [
    'Red', 'White', 'Blue', 'Green', 'Gray', 'Cyan', 'Black', 'Yellow', 'Magenta',
    'Color', 'Spin', 'Gluon', 'Photon', 'WBoson', 'ZBoson', 'Higgs', 'g', 'γ', 'W', 'Z', 'H',
  ]
  const rename = (source: string) => source.replace(/[^\s]+/g, word =>
    names.includes(word) ? 'Alias' + names.indexOf(word) : word)
  const compact = (text: string) => text.trim().replace(/\s+/g, ' ')
  for (const source of [body, rename(body)]) {
    const { blocks } = parseSource(source)
    const lines = source.split('\n')
    const isReal = source === body
    for (const [mode, palettes] of [
      ['forward', ['Red White Blue', 'Green White Red', 'Blue White Green']],
      ['static', ['Gray', 'Gray', 'Gray']],
      ['backward', ['Cyan Black Yellow', 'Magenta Black Cyan', 'Yellow Black Magenta']],
    ] as const) {
      const fixed = mode === 'static'
      const colorGlyphs = fixed ? ['─'] : mode === 'forward' ? ['↑', '─', '↓'] : ['↓', '─', '↑']
      for (const gauge of [0, 1, 2] as const) {
        const color = blocks[fixed ? 3 : mode === 'forward' ? gauge : 4 + gauge]
        const spin = blocks[mode === 'forward' ? 8 : fixed ? 10 : 9]
        const words = isReal ? palettes[gauge] : rename(palettes[gauge])
        assert.deepEqual(color.rows.map(r => r.left), words.split(' '))
        assert.deepEqual(color.rows.map(r => r.right), colorGlyphs)
        const { html, sourceLines } = parseSource(source, mode, {}, gauge)
        const groups = html.replace(/<[^>]+>/g, '').split('\u200b').filter(Boolean).map(compact)
        assert.equal(groups.length, 3)
        for (const [index, block] of [[0, color], [2, spin]] as const) {
          const length = block.rows.length + 1
          const start = index * (length + 1)
          const selected = Array.from({ length }, (_, i) => block.line + i)
          assert.deepEqual(sourceLines.slice(start, start + length), selected)
          assert.equal(groups[index], compact(selected.map(n => lines[n - 1]).join(' ')))
          assert.ok(html.includes(`data-block="${block.line}" data-header`))
          if (!fixed) {
            const rotated = rotateLoop(source, block.line, 1)
            const view = parseSource(rotated, mode, {}, gauge)
            assert.equal(view.sourceLines[start], block.line)
            const moved = view.html.replace(/<[^>]+>/g, '').split('\u200b').map(compact)
            assert.equal(moved[index], compact(selected.map(n => rotated.split('\n')[n - 1]).join(' ')))
          }
        }
      }
    }
  }
})

test('each Color view checks its source aliases against the kernel selectors', async () => {
  const { preamble, body } = splitPreamble(read('StandardModel/Bosons.lean'))
  const { blocks } = parseSource(body)
  const lines = body.split('\n')
  const selectors = new Map([['↑', 'N.positive'], ['─', 'N.neutral'], ['↓', '(N.Counter N.positive)']])
  const scopes = ['Color', 'Color.forward1', 'Color.forward2', 'Color.static',
    'Color.backward0', 'Color.backward1', 'Color.backward2']
  const imported: string[] = ['prelude', 'import StandardModel.Bosons', '']
  for (const [i, block] of blocks.filter(b => b.name === 'Color').entries()) {
    const source = lines.slice(block.line - 1, block.rows.at(-1)!.line).join('\n')
    const witnesses = block.rows.map(({ left, right }) => [
      `private function check${left} : N.Product (N.Product c¹) :=`,
      `    N.closed c¹ Color.${left} ${selectors.get(right)} (N.refl c¹ Color.${left}) (N.Product c¹)`,
      '      (fun (x : c¹) => fun (_ : c¹) => fun (k : N.Product c¹) => k x)',
    ].join('\n'))
    verified(await api<VerifyResult>('verify', { code: preamble + source + '\n\n' + witnesses.join('\n') + '\n' }))
    imported.push(...witnesses.map(term => term.replace('check', 'check' + i).replaceAll('Color.', scopes[i] + '.')))
  }
  verified(await api<VerifyResult>('verify', { code: imported.join('\n') + '\n' }))
})

test('the backward crossing has its own checked alias distinct from Photon', async () => {
  const code = [
    'prelude', 'import StandardModel.Bosons', '',
    'private function checkZ : N.Product (N.Product σ₁¹) :=',
    '    N.closed σ₁¹ ZBoson Z (N.refl σ₁¹ Z) (N.Product σ₁¹)',
    '      (fun (x : σ₁¹) => fun (_ : σ₁¹) => fun (k : N.Product σ₁¹) => k x)', '',
  ].join('\n')
  verified(await api<VerifyResult>('verify', { code }))
  assert.equal((await api<VerifyResult>('verify', { code: code.replace('ZBoson', 'Photon') })).leanOk, false)
})

test('all three color gauges rotate forward and anti colors in lockstep', () => {
  const css = readFileSync(resolve(studio, 'src/app/globals.css'), 'utf8')
  for (const gauge of [0, 1, 2]) {
    const rule = css.split(`[data-color-gauge="${gauge}"] {`)[1]?.split('}')[0]
    assert.ok(rule)
    for (const [prefix, colors] of [['fwd', ['red', 'green', 'blue']], ['anti', ['cyan', 'magenta', 'yellow']]] as const) {
      colors.forEach((name, i) => assert.ok(rule.includes(`--${prefix}-${name}: var(--base-${colors[(i + gauge) % 3]});`)))
    }
  }
})

test('Studio opens the six primitives at the root and former viewer paths', async () => {
  const primitives = [
    ['N', '1,0,0', '#eb3d3d'], ['S', '-1,0,0', '#1fccdf'],
    ['U', '0,1,0', '#29c75c'], ['D', '0,-1,0', '#e03dbd'],
    ['E', '0,0,1', '#337af5'], ['W', '0,0,-1', '#f0c729'],
  ]
  for (const path of ['/', '/Math/Primitives', '/Math/Primitives.n', '/Math/FTN', '/Math/FTN.n', '/StandardModel/Bosons']) {
    const response = await fetch(url + path)
    assert.equal(response.status, 200)
    const html = (await response.text()).replace(/<script\b[^]*?<\/script>/gi, '')
    assert.match(html, /N Studio/)
    assert.match(html, /data-view="particles" data-tick="0"/)
    assert.equal(html.match(/data-particle="/g)?.length, primitives.length)
    const scene = html.match(/<div class="ring-scene"[^]*?<\/div><\/div>(?=<div class="zoom-scale")/)?.[0]
    assert.ok(scene)
    assert.match(scene, /<canvas/)
    assert.doesNotMatch(scene, /class="lattice-sites"/)
    assert.equal(scene.match(/data-axis="/g)?.length, 6)
    for (const [alias, position, color] of primitives) {
      const axis: string = scene.split(`data-axis="${alias}"`)[1]?.split('</span>')[0]
      assert.ok(axis?.endsWith(`>${alias}`), alias)
      const ball: string = scene.split(`data-particle="${alias}"`)[1]?.split('data-particle=')[0]
      assert.ok(ball?.includes(`data-position="${position}" data-direction="${alias}"`), alias)
      assert.ok(ball.includes(`aria-label="Follow particle ${alias}" aria-pressed="false"`), alias)
      assert.ok(ball.includes(`data-ball="${color}"`), alias)
      assert.ok(ball.includes(`>${alias}</button>`), alias)
    }
    assert.match(scene, /data-focus="origin"/)
    assert.doesNotMatch(scene, /data-cue=/)
    const symbol = scene.split('data-particle="N"')[1]?.split('</button>')[0]
    assert.match(symbol, /text-shadow:/)
    assert.doesNotMatch(symbol, /stroke[=:]|paint-order/)
    assert.doesNotMatch(scene, /data-spot=|data-heading=|data-orbit=|data-site=|data-target=/)
    // The program can contain words such as Clockwise that are absent from the controls.
    const viewer = html.replace(/<code>[^]*?<\/code>/g, '')
    assert.match(viewer, /class="zoom-scale" role="slider"[^>]+aria-valuetext="ℓₚ"/)
    assert.match(viewer, /class="scale-track"><span data-active="true">ℓₚ<\/span>/)
    assert.doesNotMatch(viewer, /class="zoom-menu|aria-haspopup="menu"/)
    assert.match(scene, /data-unit="ℓₚ"/)
    assert.doesNotMatch(viewer, /zoom-ruler|Planck length|View width|aria-label="Zoom (in|out)"/)
    assert.doesNotMatch(viewer, /<header|<dialog|Choose ring|Particle styles|Face ring|Show axes|Reset view|Particle colors|Internal spin|>(Now|Next|Clockwise|Play)<[\/]/)
    const dock = html.match(/<div class="ring-dock"[^]*?<\/div>/)?.[0]
    assert.ok(dock)
    const buttons = [...dock.matchAll(/<button [^>]*aria-label="([^"]+)"[^>]*>(.*?)<\/button>/g)]
    assert.deepEqual(buttons.map(m => m[1]), ['Reset time', 'Rewind', 'Step backward', 'Play', 'Step forward', 'Fast forward'])
    for (const button of buttons) {
      assert.match(button[2], /<svg/)
      assert.equal(button[2].replace(/<[^>]*>/g, '').trim(), '')
    }
    assert.match(html, /aria-expanded="false" aria-controls="source-preview" aria-label="Show source"/)
    const panel = html.match(/<aside id="source-preview" hidden=""[^]*?<\/aside>/)?.[0]
    assert.ok(panel)
    assert.match(panel, /data-slot="sidebar"/)
    assert.doesNotMatch(panel, /<select|aria-label="Edit source"|>Edit<|>Save<|source-title|FTN|Draft/)
    assert.match(panel, /role="tablist"[^>]*aria-label="N files"/)
    assert.match(panel, /role="tabpanel"/)
    const tabs = [...panel.matchAll(/<button [^>]*role="tab"[^>]*>(.*?)<\/button>/g)]
    assert.match(tabs[0][1], /Explorer$/)
    assert.doesNotMatch(panel, /Close Explorer/)
    if (path === '/') {
      assert.equal(tabs.length, 1)
      assert.match(tabs[0][0], /aria-selected="true"/)
      for (const base of ['Primitives', 'Composites']) {
        assert.ok(panel.includes(base + '</button>'))
        for (const suffix of ['', '.Math', '.Physics', '.Computation']) {
          const filename = base + suffix + '.n'
          assert.ok(panel.includes(`title="Math/${filename}"`))
        }
      }
      continue
    }
    assert.equal(tabs.length, 2)
    assert.doesNotMatch(panel, /class="source-tree"/)
    assert.match(tabs[1][0], /aria-selected="true"/)
    assert.match(tabs[1][0], /title="Math\/Primitives\.n"/)
    assert.match(panel, /aria-label="Close Primitives\.n"/)
    const code = panel.match(/<code>([^]*?)<\/code>/)?.[1]
    assert.ok(code)
    const text = code.replace(/<[^>]*>/g, '')
    assert.equal(text, read(kernel).replace(/\r\n/g, '\n'))
    assert.deepEqual([...text.matchAll(/^dynamize (\w+)/gm)].map(m => m[1]), ['North', 'South', 'Up', 'Down', 'East', 'West'])
    assert.match(code, /class="source-keyword">dynamize</)
    assert.match(code, /class="source-keyword">with</)
    assert.match(code, /class="source-keyword">and</)
    assert.match(code, /class="source-property">Direction</)
    assert.match(code, /class="source-keyword">at</)
    assert.match(code, /class="source-number">1</)
    for (const [alias] of primitives) {
      assert.equal(code.split(`class="source-symbol">${alias}<`).length - 1, 2)
      assert.match(text, new RegExp(`^dynamize +\\w+ +as ${alias}\\n +with Direction +as ${alias}\\n +and Position +at `, 'm'))
    }
    assert.doesNotMatch(code, />define</)
    assert.doesNotMatch(code, /aria-current="step"/)
    assert.doesNotMatch(html, /<textarea|contenteditable="true"|periodic table|Particle spin preview/i)
    assert.doesNotMatch(html, /aria-label="(?:Math|Physics|Mixed Prime|Domain view|Color gauge|Allowed colors)"/)
  }
})

test('Studio highlights distinct drafts without saving, verifying or running them', async () => {
  const saved = read(kernel)
  const highlight = (code: string) => api<{ start: number; end: number; kind: string }[][]>('highlight', { code })
  const [draft, note] = await Promise.all([highlight('with name as'), highlight('-- define ζ')])
  assert.deepEqual(draft, [[
    { start: 0, end: 4, kind: 'keyword' }, { start: 5, end: 9, kind: 'property' },
    { start: 10, end: 12, kind: 'keyword' },
  ]])
  assert.deepEqual(note, [[{ start: 0, end: 11, kind: 'comment' }]])
  await api('highlight', { code: 42 }, 400)
  await api('highlight', { code: saved }, 403, { origin: 'https://untrusted.example' })
  assert.equal(read(kernel), saved)
})

test('N source routes delegate to the CLI without writing the saved program', async () => {
  const code = read(kernel)
  const send = (endpoint: string, text: string) => api<VerifyResult>(endpoint, { path: kernel, code: text })
  const formatted = await api<FormatResponse>('format', {
    path: kernel, code: code.replace('dynamize North', 'dynamize   North'),
  })
  assert.deepEqual(formatted, { ok: true, code })
  const verify = await send('verify', code)
  assert.equal(verify.ok, true)
  assert.equal(verify.axiomsUsed, null)
  assert.equal(verify.auditOk, false)
  const run = await send('run', code.replace(/^(dynamize North +as )N$/m, '$1T'))
  assert.equal(run.runOk, true)
  assert.match(run.stdout ?? '', /T at \(1, 0, 0\)/)
  assert.equal(run.stdout?.match(/ at \(/g)?.length, 6)
  assert.doesNotMatch(run.stdout ?? '', /collision/i)
  for (const endpoint of ['verify', 'run']) {
    const failed = await send(endpoint, code.replace(/^(dynamize South +as )S$/m, '$1N'))
    assert.equal(failed.ok, false)
    assert.match(failed.diagnostics[0].message, /names and symbols/)
    assert.ok(!failed.stdout)
    await api(endpoint, { path: '../Math/Primitives.n', code }, 403)
  }
  assert.equal(read(kernel), code)
})

test('masks select a notation without changing the running source', async () => {
  const base = read(kernel)
  const masks = {
    Math: ['i', '−i', 'j', '−j', 'k', '−k'],
    Physics: ['r', 'r̅', 'g', 'g̅', 'b', 'b̅'],
    Computation: ['100', '011', '010', '101', '001', '110'],
  }
  for (const [name, labels] of Object.entries(masks)) {
    const path = `Math/Primitives.${name}.n`
    const code = read(path)
    for (const route of ['/?mask=' + name, '/' + path]) {
      const response = await fetch(url + route)
      assert.equal(response.status, 200)
      const page = (await response.text()).replace(/<script\b[^]*?<\/script>/gi, '')
      assert.ok(page.includes(`data-mask="${name}"`))
      const viewer = page.match(/<div class="ring-scene"[^]*?<\/div><\/div>(?=<div class="zoom-scale")/)?.[0] ?? ''
      assert.equal(viewer.match(/data-particle=/g)?.length, 6)
      assert.equal(viewer.match(/data-axis=/g)?.length, 6)
      for (const [index, key] of ['N', 'S', 'U', 'D', 'E', 'W'].entries()) {
        for (const group of ['axis', 'particle']) {
          const label: string | undefined = viewer.split(`data-${group}="${key}"`)[1]
            ?.split(`data-${group}=`)[0].match(/>([^<]*)<\/(?:button|span)>/)?.[1]
          const axis = name === 'Computation' && group === 'axis'
            ? ['OneHot₀', 'OneCold₀', 'OneHot₁', 'OneCold₁', 'OneHot₂', 'OneCold₂'][index] : undefined
          assert.equal(label, axis ?? labels[index], `${name} ${group} ${key}`)
          if (axis) assert.ok(viewer.includes(`aria-label="Follow particle ${labels[index]} (${axis})"`))
        }
      }
    }
    const run = await api<VerifyResult>('run', { path, code })
    assert.ok(run.ok && run.runOk && run.lintOk)
    assert.deepEqual(run.diagnostics, [])
    assert.equal(read(path), code)
  }
  assert.equal(read(kernel), base)
})

test('Composites opens with fifteen unmixed two-particle pairs on every mask', async () => {
  for (const mask of ['Primitives', 'Math', 'Physics', 'Computation']) {
    const path = 'Math/Composites' + (mask === 'Primitives' ? '' : '.' + mask) + '.n'
    const response = await fetch(url + '/' + path)
    assert.equal(response.status, 200)
    const html = (await response.text()).replace(/<script\b[^]*?<\/script>/gi, '')
    assert.ok(html.includes(`data-mask="${mask}"`))
    assert.match(html, /data-view="particles" data-tick="0"/)
    assert.doesNotMatch(html, /data-example=|data-composite=|class="scene-time"|All pairs|Tick 0/)
    assert.equal(html.match(/class="ring-scene"/g)?.length, 1)
    assert.equal(html.match(/data-origin=/g)?.length, 1)
    const values = (attribute: string) => [...html.matchAll(new RegExp(attribute + '="([^"]+)"', 'g'))].map(m => m[1])
    assert.equal(new Set(values('data-position')).size, 30)
    assert.equal(new Set(values('data-particle')).size, 30)
    const pairs = values('data-group')
    assert.equal(pairs.length, 30)
    assert.equal(new Set(pairs).size, 15)
    for (const pair of new Set(pairs)) assert.equal(pairs.filter(p => p === pair).length, 2)
    const run = await api<VerifyResult>('run', { path, code: read(path) })
    assert.ok(run.ok && run.runOk && run.lintOk)
    assert.equal(run.diagnostics.length, mask === 'Physics' ? 15 : mask === 'Computation' ? 9 : 0)
  }
})

test('old bookmarks open the full Composites file', async () => {
  for (const route of ['/Math/Composites.in?example=Magenta', '/Math/Composites.Math.in', '/Math/interactions.Math.in']) {
    const response = await fetch(url + route)
    const html = (await response.text()).replace(/<script\b[^]*?<\/script>/gi, '')
    assert.equal(html.match(/data-particle=/g)?.length, 30)
    assert.ok(html.includes(route.includes('.Math.') ? 'data-mask="Math"' : 'data-mask="Primitives"'))
  }
})

test('host, origin and path jail reject untrusted reads and writes', async () => {
  const status = await new Promise<number | undefined>((done, reject) => {
    request(url + '/api/files', { headers: { Host: 'bad.invalid' } }, res => {
      res.resume()
      done(res.statusCode)
    }).on('error', reject).end()
  })
  assert.equal(status, 403)
  await api('format', { code: '' }, 403, { Origin: 'https://bad.invalid' })
  await api('file?path=N/Primes.lean&path=N/Primes.lean', undefined, 403)
  for (const path of ['../Flake/Git/config', 'N/Studio/scratch/../../N/Primes.lean', 'N/Verifier.lean', 'N/Lsp.lean', '/etc/passwd', 'N/Studio/scratch/.lean']) {
    await file(path, 403)
    await api('save', { path, original: 'stale', content: 'denied' }, 403)
  }
  await api('save', { path: kernel, original: 'stale', content: 'denied' }, 409)
  await api('save', { path: kernel, content: 'denied' }, 400)
  await api('new', { name: '../Bad' }, 400)
  await api('format', { code: '' }, 415, { 'Content-Type': 'text/plain' })
})

test('format aligns columns and preserves the preamble', async () => {
  const header = 'prelude\nimport N.Primes\n\n'
  const code = header + 'dynamize Wave as σ\nloop ↑ and ↻ as cos\nthen ─ and ↻ as sin\nloop ↑ and ↻ as cos\n'
  const result = await api<FormatResponse>('format', { code })
  assert.equal(result.ok, true)
  assert.equal(result.code, header + 'dynamize Wave as  σ\n    loop    ↑ and ↻ as cos\n    then    ─ and ↻ as sin\n    loop    ↑ and ↻ as cos\n')
  for (const path of domainFiles()) {
    const source = read(path)
    const formatted = await api<FormatResponse>('format', { code: source, path })
    assert.equal(formatted.code, formatNSource(source))
    assert.equal(formatNSource(formatted.code), formatted.code)
  }
})

test('new scratch with a moving and static trace verifies, saves and rejects stale writes and symlinks', async t => {
  const name = 'Test' + randomUUID().replaceAll('-', '')
  const path = 'N/Studio/scratch/' + name + '.lean'
  const link = 'N/Studio/scratch/Link' + name + '.lean'
  t.after(() => {
    for (const item of [link, path]) rmSync(resolve(root, item), { force: true })
  })
  const created = await api<FileDocument>('new', { name })
  assert.equal(created.path, path)
  assert.equal(created.content.match(/^dynamize θ¹ +and ε₁ +as Wave +and σ₁¹$/gm)?.length, 2)
  assert.match(created.content, /with ─ +and ∅ +as Rest +and ρ/)
  assert.deepEqual(parseSource(created.content).blocks.map(b => b.rows.length), [3, 1])
  assert.match(created.content, /^prelude\nimport N.Primes\n/)
  verified(await api<VerifyResult>('verify', { code: created.content, path }))
  assert.ok((await api<FileEntry[]>('files')).some(f => f.path === path))
  await api('new', { name }, 409)
  const content = created.content + '-- saved\n'
  await api('save', { path, original: created.content, content })
  await api('save', { path, original: created.content, content: 'stale' }, 409)
  assert.equal((await file(path)).content, content)
  symlinkSync(resolve(root, path), resolve(root, link))
  await file(link, 403)
  await api('save', { path: link, content: 'denied' }, 403)
})

test('single axis and single trace verify concurrently without duplicate anti blocks', async () => {
  const axis = 'prelude\nimport N.Primes\n\ndynamize Direction as δ¹\n    loop High as ↑\n    then Mid as ─\n    then Low as ↓\n    then Mid as ─\n    loop High as ↑\n'
  const trace = 'prelude\nimport N.Primes\n\ndynamize θ¹ and ε₁ as Wave as ω₁¹\n    loop ↑ and ∅ as a\n    then ─ and ↻ as b\n    then ↓ and ∅ as c\n    loop ↑ and ∅ as a\n'
  assert.equal(trace.match(/^dynamize /gm)?.length, 1)
  const results = await Promise.all([axis, trace].map(code => api<VerifyResult>('verify', { code })))
  results.forEach(verified)
})

test('axis rotation moves each branch with its symbol, preserving alignment and neighboring blocks', () => {
  const code = read(kernel)
  for (const name of ['Polarity', 'Evolution']) {
    const lines = code.split('\n')
    const header = lines.findIndex(line => line.startsWith('dynamize ' + name)) + 1
    assert.ok(header > 0)
    const [first, second, third] = lines.slice(header, header + 3)
    lines.splice(header, 3, second.replace('      or', '    with'), third.replace('     and', '      or'),
      first.replace('    with', '     and'))
    const rotated = rotateLoop(code, header, 1)
    assert.equal(rotated, lines.join('\n'))
    assert.equal(rotateLoop(rotated, header, -1), code)
  }
})

test('quadrature rotation keeps π on its state and preserves the adjacent equilibrium', () => {
  const code = read(kernel)
  const lines = code.split('\n')
  const header = lines.findIndex(line => line.startsWith('dynamize θ¹ and ε₁ as Prime and ℙ₁¹')) + 1
  assert.ok(header > 0)
  lines.splice(
    header,
    3,
    lines[header + 1].replace('      or', '    with'),
    lines[header + 2].replace('     and', '      or'),
    lines[header].replace('    with', '     and'),
  )
  let rotated = rotateLoop(code, header, 1)
  assert.equal(rotated, lines.join('\n'))
  for (let i = 0; i < 2; i++) rotated = rotateLoop(rotated, header, 1)
  assert.equal(rotated, code)
  const annotated = 'dynamize Ring as ρ\r\n    loop ↑ and ↻ as a -- first\r\n    then ↓ and ↺ as b\r\n    loop ↑ and ↻ as a -- closed'
  const turn = rotateLoop(annotated, 1, -1)
  assert.equal(turn, 'dynamize Ring as ρ\r\n    loop ↓ and ↺ as b -- first\r\n    then ↑ and ↻ as a\r\n    loop ↓ and ↺ as b -- closed')
  assert.equal(rotateLoop(turn, 1, 1), annotated)
})

test('rotation ignores unclosed loops, non-loop blocks and non-header lines', () => {
  const axis = 'dynamize Axis as δ\n    loop High as ↑\n    then Mid as ─\n'
  for (const code of [axis, axis + '    loop Low as ↓', axis.replace('dynamize', 'structure') + '    loop High as ↑']) {
    assert.equal(rotateLoop(code, 1, 1), code)
    assert.doesNotMatch(parseSource(code).html, /data-loop-row/)
  }
  const closed = axis + '    loop High as ↑'
  for (const line of [0, 2, 5]) assert.equal(rotateLoop(closed, line, 1), closed)
})

test('Lean audits a rotated axis and both other openings of Prime with zero axioms', async () => {
  const axis = 'dynamize Direction as δ¹\n    loop High as ↑\n    then Mid as ─\n    then Low as ↓\n    then Mid as ─\n    loop High as ↑\n'
  // Mid occurs twice, so start the axis at the opposite pole.
  const opposite = rotateLoop(rotateLoop(axis, 1, 1), 1, 1)
  assert.match(opposite, /loop Low as ↓/)
  verified(await api<VerifyResult>('verify', { code: 'prelude\nimport N.Primes\n\n' + opposite }))
  const kernelSource = read(kernel)
  const prime = kernelSource.slice(kernelSource.indexOf('dynamize θ¹ and ε₁ as Prime and ℙ₁¹'))
  for (const delta of [1, -1]) {
    const trace = rotateLoop(prime, 1, delta)
    assert.equal(trace.split('\n')[1].trim().replace(/\s+/g, ' '),
      delta === 1 ? 'with ─ and ↻ as Iota and ι' : 'with ↓ and ∅ as Pi and π')
    const code = kernelSource.replace(prime, trace)
    const result = await api<VerifyResult>('run', { code })
    verified(result)
    assert.equal(result.runOk, true, result.compileError || result.stderr)
  }
})

test('a reflected quadrature derives the other crossing without a manual label', async () => {
  const code = [
    'prelude', 'import N.Primes', '',
    'dynamize θ¹ and ε₁ as Mirror and M₁¹',
    '    with ↑ and ∅ as First and a',
    '      or ─ and ↺ as Second and b',
    '     and ↓ and ∅ as Third and c', '',
    'dynamize θ¹ and ε₁ as Mirror and M₁¹',
    '    with ─ and ∅ as Rest and r', '',
  ].join('\n')
  const result = await api<VerifyResult>('run', { code })
  verified(result)
  assert.deepEqual(result.diagnostics, [])
  assert.equal(result.runOk, true, result.compileError || result.stderr)
  assert.match(result.stdout!, /a\(↑ ∅\) → b\(─ ↺\) → c\(↓ ∅\) → b′\(─ ↻\) → a\(↑ ∅\) → closed/)
})

test('all concise cycles omit the return and reject malformed triples', async () => {
  const elementary = 'prelude\nimport N.Primes\n\ndynamize θ¹ and ε₁ as Ring and R₁¹\n'
  const nested = 'prelude\nimport StandardModel.Bosons\n\ndynamize σ₁¹ and σ₁¹ as Pair and P₂²\n'
  for (const [code, message] of [
    [elementary + '    loop ↑ and ∅\n    then ─ and ↻\n    then ↓ and ∅\n    then ─ and ↺\n    loop ↑ and ∅\n', 'redundant return row'],
    [elementary + '    with ↑ and ∅\n      or ─ and ↻\n      or ↓ and ∅\n     and ─ and ↺\n', 'redundant return row'],
    [elementary + '    with ↑ and ∅ as a\n      or ─ and ↻ as b\n      or ↓ and ∅ as c\n     and ─ and ↺ as b\n', 'redundant return row'],
    [elementary + '    with ↑ and ∅\n      or ↑ and ∅\n     and ↓ and ∅\n', 'invalid three-row'],
    [elementary + '    with ─ and ↻\n      or ↓ and ↻\n     and ─ and ↻\n', 'invalid three-row'],
    [elementary + '    with ↑ and ∅\n      or ─ and ↻\n      or ↓ and ∅\n', 'finish a moving'],
    [nested + '    with g and γ\n      or γ and W\n      or W and Z\n     and Z and g\n', 'redundant return row'],
  ]) {
    const result = await api<VerifyResult>('verify', { code })
    assert.equal(result.leanOk, false)
    assert.ok(result.diagnostics.some(d => d.message.includes(message)), JSON.stringify(result.diagnostics))
  }
})

test('a rotated fixed direction retains its phase at a neutral opening', async () => {
  const code = [
    'prelude', 'import N.Primes', '',
    'dynamize θ¹ and ε₁ as Pendulum and R₁¹',
    '    with ─ and ↺ as a',
    '      or ↓ and ↺ as b',
    '     and ↑ and ↺ as c', '',
    'dynamize θ¹ and ε₁ as Pendulum and R₁¹',
    '    with ─ and ∅ as Rest and r', '',
  ].join('\n')
  const result = await api<VerifyResult>('run', { code })
  verified(result)
  assert.equal(result.runOk, true, result.compileError || result.stderr)
  assert.match(result.stdout!, /a\(─ ↺\) → b\(↓ ↺\) → a′\(─ ↺\) → c\(↑ ↺\) → a\(─ ↺\) → closed/)
})

test('a derived crossing is a checked term and has no independent pole alias', async () => {
  const header = 'prelude\nimport N.Primes\n\n'
  const code = header + [
    'private function crossing : ℙ₁¹ := Iota′',
    'private function checked : N.Product (N.Product ℙ₁¹) :=',
    '    N.closed ℙ₁¹ crossing ι′ (N.refl ℙ₁¹ ι′) (N.Product ℙ₁¹)',
    '      (fun (x : ℙ₁¹) => fun (_ : ℙ₁¹) => fun (k : N.Product ℙ₁¹) => k x)', '',
  ].join('\n')
  const result = await api<VerifyResult>('verify', { code })
  verified(result)
  assert.deepEqual(result.diagnostics, [])
  assert.equal((await api<VerifyResult>('verify', { code: code.replace('Iota′', 'Iota') })).leanOk, false)
  assert.equal((await api<VerifyResult>('verify', { code: code.replace('Iota′', 'Tau′') })).leanOk, false)
})

test('removed syntax, duplicate pole aliases, and malformed indices produce Lean diagnostics', async () => {
  for (const [code, expected] of [
    ['prelude\nimport StandardModel.Bosons\n\nstructure Legacy as ℋ with c and χ\n', '`structure` has been removed'],
    ['prelude\nimport StandardModel.Bosons\n\ndynamize c¹ and χ₁ as Bad as β\n    loop ↑ and ∅ as Same as s\n    then ─ and ↻ as Cross as x\n    then ↓ and ∅ as Same as s\n    loop ↑ and ∅ as Same as s\n', 'duplicate row alias'],
    ['prelude\nimport StandardModel.Bosons\n\ndynamize c¹ and χ₁ as Bad as γ²₂\n    loop ─ and ∅ as H\n    loop ─ and ∅ as H\n', 'write time subscripts before'],
    ['prelude\nimport StandardModel.Bosons\n\ndynamize c¹ and χ₁ as Bad as γ₀²\n    loop ─ and ∅ as H\n    loop ─ and ∅ as H\n', 'zero rank index is forbidden'],
  ]) {
    const result = await api<VerifyResult>('verify', { code })
    assert.equal(result.ok, false)
    assert.equal(result.leanOk, false)
    assert.ok(result.diagnostics.some(d => d.message.includes(expected)), JSON.stringify(result.diagnostics))
  }
})

test('bare tensor headers warn once each and still verify without axioms', async () => {
  const code = [
    'prelude', 'import N.Primes', '',
    'dynamize Gain as R', '    with High as ↑', '      or Middle as ─', '     and Low as ↓', '',
    'dynamize R and ε₁ as Signal and S', '    with ↑ and ∅', '      or ─ and ↻', '     and ↓ and ∅', '',
    'dynamize R and ε₁ as Signal and S', '    with ─ and ∅', '',
  ].join('\n')
  const result = await api<VerifyResult>('verify', { code })
  verified(result)
  assert.deepEqual(result.diagnostics.map(d => d.line), [4, 9, 14])
  for (const d of result.diagnostics) {
    assert.equal(d.severity, 'warning')
    assert.match(d.message, /missing explicit tensor rank/)
  }
})

test('the kernel rejects wrong axis and product ranks, including imported tensor products', async () => {
  for (const [source, correct, wrong] of [
    ['dynamize Gain as R¹\n    with High as ↑\n      or Center as ─\n     and Low as ↓', 'R¹', 'R₁'],
    ['dynamize Pause as R₁\n    with Still as ∅', 'R₁', 'R¹'],
    ['dynamize θ¹ and ε₁ as Signal and S₁¹\n    with ─ and ∅', 'S₁¹', 'S₂¹'],
    ['dynamize ψ₂² and ψ₂² as Composite and C₄⁴\n    with v and v', 'C₄⁴', 'C₂²'],
  ]) {
    const code = 'prelude\nimport StandardModel.Fermions\n\n' + source + '\n'
    verified(await api<VerifyResult>('verify', { code }))
    const failed = await api<VerifyResult>('verify', { code: code.replace(correct, wrong) })
    assert.equal(failed.lintOk, true)
    assert.equal(failed.leanOk, false)
    assert.ok(failed.diagnostics.some(d => d.severity === 'error' && /rank mismatch/.test(d.message)),
      JSON.stringify(failed.diagnostics))
  }
})

test('dynamize rejects layout-only products with previously valid field types', async () => {
  const code = [
    'prelude', 'import N.Primes', '',
    'dynamize Tensor as 𝒯²', '    with First as θ¹', '     and Second as θ¹', '',
  ].join('\n')
  const result = await api<VerifyResult>('verify', { code })
  assert.equal(result.ok, false)
  assert.equal(result.leanOk, false)
  assert.ok(result.diagnostics.some(d => d.severity === 'error' && d.line >= 4))
})

test('imported carriers and ranked aliases expose compiled cyclic tensors without axioms', async () => {
  const code = [
    'prelude', 'import StandardModel.Hadrons', 'import Langlands.Tensors', '',
    'private function axisDescriptor : N.CyclicTensor Polarity := θ¹.exportCyclicTensor',
    'private function pairDescriptor : N.CyclicTensor Prime := Prime.exportCyclicTensor',
    'private function symbolDescriptor : N.CyclicTensor Prime := ℙ₁¹.exportCyclicTensor',
    'private function spinDescriptor : N.CyclicTensor Spin := Spin.exportCyclicTensor',
    'private function fermionDescriptor : N.CyclicTensor Fermion := Fermion.exportCyclicTensor',
    'private function hadronDescriptor : N.CyclicTensor Hadron := Hadron.exportCyclicTensor',
    'private function metricDescriptor : N.CyclicTensor Metric := Metric.exportCyclicTensor', '',
  ].join('\n')
  const result = await api<VerifyResult>('verify', { code })
  verified(result)
  assert.deepEqual(result.diagnostics, [])
})

test('lint and Lean failures prevent native execution and report source locations', async () => {
  for (const [code, lint, line] of [
    ['prelude\nimport N.Primes\n\nenumerate Broken\n with Red as ↑\n and Blue as ↓\n', false, 4],
    [read(hello).replace('↓Hello', '↓Hallo'), true, 8],
  ] as const) {
    const r = await api<VerifyResult>('run', { code })
    assert.equal(r.lintOk, lint)
    assert.equal(r.runOk, false)
    assert.equal(r.cCode, '')
    assert.equal(r.exitCode, null)
    assert.equal(r.diagnostics[0].line, line, JSON.stringify(r.diagnostics))
    assert.ok(Number.isInteger(r.diagnostics[0].col))
    assert.doesNotMatch(r.diagnostics[0].message, /StudioScratch|studio-scratch/)
  }
})

test('native C11 run returns source, stdout and exit status', async () => {
  const result = await api<VerifyResult>('run', { path: hello, code: read(hello) })
  verified(result)
  assert.equal(result.runOk, true, result.compileError || result.stderr)
  assert.equal(result.exitCode, 0)
  assert.match(result.cCode ?? '', /int main\(void\)/)
  assert.equal(result.stdout, 'Hello world\n')
  assert.equal(result.rawStdout?.trimEnd(), 'Hello world')
})

test('a carrier needs axis evidence and its paired states use plain pools', () => {
  const code = 'dynamize Prime as ℙ\n    loop ↑ and ↻ as π\n    then ─ and ↻\n    loop ↑ and ↻ as π'
  for (const anti of [false, true]) {
    const { html } = parseSource(code, anti)
    assert.doesNotMatch(html, anti ? /aura-fwd/ : /aura-anti/)
    assert.deepEqual([...html.matchAll(/data-prism><span class="sym [^"]+">([^<]+)</g)].map(m => m[1]), ['ℙ'])
    assert.equal(html.match(/class="sym sym-state"/g)?.length, 2)
    assert.doesNotMatch(parseSource('dynamize Prime as ℙ', anti).html, /data-prism/)
  }
})

test('a trace with explicit input axes mints only the new type and keeps each input single-axis', () => {
  const code = [
    'dynamize Polarity as θ', ' loop High as ↑',
    'dynamize Evolution as ε', ' loop East as ↻',
    'dynamize θ and ε as Prime as ℙ', ' loop ↑ and ↻ as π',
  ].join('\n')
  for (const anti of [false, true]) {
    const { html, blocks } = parseSource(code, anti)
    assert.equal(blocks.at(-1)?.name, 'Prime')
    assert.equal(blocks.at(-1)?.symbol, 'ℙ')
    assert.ok(html.replace(/<[^>]*>/g, '').includes('dynamize θ and ε as Prime as ℙ'))
    assert.deepEqual([...html.matchAll(/data-prism><span class="sym [^"]+">([^<]+)</g)].map(m => m[1]), ['ℙ'])
    assert.match(html, /--state-poles:[^"]+">π</)
  }
})

test('file-wide symmetry flips directions, auras and coupled states without renaming identifiers', () => {
  const code = [
    'dynamize Oak as α', ' loop High as ↑', ' then Still as ─', ' loop High as ↑',
    'dynamize Elm as β', ' loop West as ↻', ' then Halt as ∅', ' loop West as ↻',
    'structure Grove as κ', ' with Oak as α', ' and Elm as β',
    'dynamize Grove as κ', ' loop ↑ and ↻ as τ', ' then ─ and ∅', ' loop ↑ and ↻ as τ',
  ].join('\n')
  const original = parseSource(code)
  const flipped = parseSource(code, true)
  const plain = flipped.html.replace(/<[^>]*>/g, '')
  assert.match(plain, /dynamize Oak as α loop High as ↓ then Still as ─/)
  assert.match(plain, /dynamize Elm as β loop West as ↺/)
  assert.doesNotMatch(flipped.html, /aura-fwd/)
  assert.doesNotMatch(original.html, /aura-anti/)
  assert.match(plain, /structure Grove as κ with Oak as α and Elm as β/)
  assert.match(plain, /dynamize Grove as κ loop ↓ and ↺ as τ/)
  assert.equal(flipped.html.match(/aura-anti" data-prism/g)?.length, 2)
  assert.equal(original.html.match(/aura-fwd" data-prism/g)?.length, 2)
  for (const { html } of [original, flipped]) {
    const prisms = [...html.matchAll(/data-prism><span class="sym [^"]+">([^<]+)</g)]
    assert.deepEqual(prisms.map(match => match[1]), ['κ', 'κ'])
    assert.equal(html.match(/class="sym sym-state"/g)?.length, 2)
  }
  assert.deepEqual(original.blocks, flipped.blocks)
  assert.equal(parseSource(code).html, original.html)
  const comment = 'dynamize /- loop ↓ -/ Oak as α -- loop ↑'
  assert.equal(parseSource(comment, true).html.replace(/<[^>]*>/g, ''), comment)
})

test('time selects declared states and changing gauge preserves unrelated identifiers', () => {
  const primes = [
    'dynamize Polarity   as θ',
    '    loop Positivity as ↑',
    '    then Neutrality as ─',
    '    then Negativity as ↓',
    '    then Neutrality as ─',
    '    loop Positivity as ↑',
    '',
    'dynamize Evolution         as ε',
    '    loop Clockwise         as ↻',
    '    then Staticwise        as ∅',
    '    then Counter-clockwise as ↺',
    '    then Staticwise        as ∅',
    '    loop Clockwise         as ↻',
    '',
    'dynamize θ and ε as Prime as ℙ',
    '    loop ↑ and ∅ as Tau   as τ',
    '    then ─ and ↻ as Iota  as ι',
    '    then ↓ and ∅ as Pi    as π',
    '    then ─ and ↺ as Iota  as ι',
    '    loop ↑ and ∅ as Tau   as τ',
  ].join('\n')
  const pBack = parseSource(primes, 'backward').html.replace(/<[^>]*>/g, '')
  assert.match(pBack, /loop Negativity as ↓/)
  assert.match(pBack, /then Positivity as ↑/)
  assert.match(pBack, /loop Counter-clockwise as ↺/)
  assert.match(pBack, /then Clockwise\s+as ↻/)
  assert.match(pBack, /loop ↓ and ∅ as Pi\s+as π/)
  assert.match(pBack, /then ↑ and ∅ as Tau\s+as τ/)
  const pStatic = parseSource(primes, 'static')
  const pStaticText = pStatic.html.replace(/<[^>]*>/g, '')
  assert.match(pStaticText, /loop Neutrality as ─\s+loop Neutrality as ─/)
  assert.doesNotMatch(pStaticText, /then |Positivity|Negativity/)
  assert.match(pStaticText, /loop Staticwise as ∅\s+loop Staticwise as ∅/)
  assert.doesNotMatch(pStaticText, /Clockwise|Counter-clockwise/)
  assert.match(pStaticText, /loop ─ and ∅\s+loop ─ and ∅/)
  assert.equal(pStatic.lineCount, 11)

  const beam = [
    'dynamize Shade as c',
    '    loop Red   as ↑',
    '    then White as ─',
    '    then Blue  as ↓',
    '    then White as ─',
    '    loop Red   as ↑',
    '',
    'dynamize Helicity     as χ',
    '    loop Right-handed as ↻',
    '    then Zero         as ∅',
    '    then Left-handed  as ↺',
    '    then Zero         as ∅',
    '    loop Right-handed as ↻',
    '',
    'dynamize c and χ as Beam  as σ',
    '    loop ↑ and ∅ as Red   as r',
    '    then ─ and ↻ as Green as g',
    '    then ↓ and ∅ as Blue  as b',
    '    then ─ and ↺ as White as w',
    '    loop ↑ and ∅ as Red   as r',
  ].join('\n')
  for (const mode of ['forward', 'backward', 'static'] as const) {
    for (const gauge of [1, 2] as const) {
      assert.equal(parseSource(beam, mode, {}, gauge).html, parseSource(beam, mode).html)
    }
  }
  const sBackHtml = parseSource(beam, 'backward', {}, 0).html
  const sBack = sBackHtml.replace(/<[^>]*>/g, '')
  assert.deepEqual([...sBackHtml.matchAll(/data-prism><span class="sym [^"]+">([^<]+)</g)].map(m => m[1]), ['σ'])
  assert.match(sBack, /loop Blue\s+as ↓/)
  assert.match(sBack, /then White\s+as ─/)
  assert.match(sBack, /then Red\s+as ↑/)
  assert.match(sBack, /loop Left-handed\s+as ↺/)
  assert.match(sBack, /loop ↓ and ∅ as Blue\s+as b/)
  assert.match(sBack, /then ─ and ↺ as White\s+as w/)
  assert.match(sBack, /then ↑ and ∅ as Red\s+as r/)
  assert.match(sBack, /then ─ and ↻ as Green\s+as g/)
  const sStatic = parseSource(beam, 'static', {}, 2)
  const sStaticText = sStatic.html.replace(/<[^>]*>/g, '')
  assert.match(sStaticText, /loop White\s+as ─\s+loop White\s+as ─/)
  assert.match(sStaticText, /loop Zero\s+as ∅\s+loop Zero\s+as ∅/)
  assert.match(sStaticText, /loop ─ and ∅\s+loop ─ and ∅/)
  assert.doesNotMatch(sStaticText, /then /)
  assert.equal(sStatic.lineCount, 11)
})

test('all ranked source headers keep their base and indices in each time and gauge', () => {
  for (const path of [kernel, 'StandardModel/Bosons.lean', 'StandardModel/Fermions.lean',
    'StandardModel/Hadrons.lean', 'Langlands/Tensors.lean', 'Langlands/Calculus.lean', 'Langlands/Lagrangian.lean']) {
    const { body } = splitPreamble(read(path))
    const lines = body.split('\n')
    const { blocks } = parseSource(body)
    assert.ok(blocks.length > 0, path)
    for (const block of blocks) assert.match(block.symbol ?? '', /[₁-₉¹²³⁴-⁹]$/u, path)
    for (const mode of ['forward', 'static', 'backward'] as const) {
      for (const gauge of [0, 1, 2] as const) {
        const { html, sourceLines, lineNumbers, lineCount } = parseSource(body, mode, {}, gauge)
        assert.equal(lineCount, lineNumbers.length)
        const headers = [...html.matchAll(/<span data-block="(\d+)" data-header>(.*?)<\/span>(?=<span(?: data-block|>)|$)/g)]
        assert.ok(headers.length, path)
        if (path.startsWith('Langlands/')) assert.equal(headers.length, new Set(blocks.map(b => b.symbol)).size)
        if (mode === 'static') assert.doesNotMatch(html, /[↑↓↻↺]/)
        for (const [, block, markup] of headers) {
          assert.ok(sourceLines.includes(Number(block)))
          const header = lines[Number(block) - 1]
          const rendered = markup.replace(/<[^>]+>/g, '').trim().replace(/\s+/g, ' ')
          assert.equal(rendered, header.trim().replace(/\s+/g, ' '))
          const ranks = header.match(/[₀-₉]+|[⁰¹²³⁴-⁹]+/gu)
          const painted = [...markup.matchAll(/class="sym-(sub|sup)">([^<]+)</g)]
          assert.deepEqual(painted.map(m => m[2]), ranks, header)
          for (const [, role, text] of painted) assert.equal(role, /[₀-₉]/.test(text) ? 'sub' : 'sup')
        }
      }
    }
  }
})

test('ranked aliases retain subscript and superscript text', () => {
  const names = ['γ₂²', 'ℱ₂²', '𝕊₂²', 'Σ₂²', 'Σ₃³', '∇₂', '𝒯₃¹', 'ζ₂²']
  for (const name of [...names, 'ℤ¹⁰', 'ℤ²⁰', 'X₁₀²⁰']) {
    const { html, blocks } = parseSource('dynamize Sample as ' + name)
    assert.equal(blocks[0].symbol, name)
    assert.equal(html.replace(/<[^>]*>/g, ''), 'dynamize Sample as ' + name)
  }
})
