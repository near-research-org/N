import assert from 'node:assert/strict'
import { spawn, type ChildProcess } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { once } from 'node:events'
import { existsSync, readFileSync, readdirSync, rmSync, symlinkSync } from 'node:fs'
import { request } from 'node:http'
import { resolve } from 'node:path'
import { after, before, test } from 'node:test'
import { symbolCompletion } from '../src/lib/completion.ts'
import { formatNSource } from '../src/lib/formatter.ts'
import { parseSource, rotateLoop } from '../src/lib/language.ts'
import { joinSource, splitPreamble } from '../src/lib/paths.ts'
import { SYMBOL_GROUPS } from '../src/lib/symbols.ts'
import type { FileDocument, FileEntry, FormatResponse, HealthResponse, VerifyResult } from '../src/lib/types.ts'

const studio = resolve(import.meta.dirname, '..')
const root = resolve(studio, '..')
const hello = 'Experimental/Hello.lean'
const kernel = 'N/Primes.lean'
const expected = [
  hello, 'Experimental/UNSAT.lean', 'Langlands/Tensors.lean', 'Langlands/Lattice.lean',
  'Langlands/Calculus.lean', 'Langlands/Trigonometry.lean', 'Langlands/Primes.lean',
  'Langlands/Lagrangian.lean', 'StandardModel/Spin.lean', 'StandardModel/Higgs.lean',
  'StandardModel/Photon.lean', 'ComputerScience/IO.lean', 'ComputerScience/Process.lean',
  'ComputerScience/QByte.lean', 'ComputerScience/String/ASCII.lean', kernel,
]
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
  for (const dir of ['Studio/.studio-scratch', 'Flake/Lean/.lake/studio-scratch']) {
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
  assert.match(health.leanToolchain, /Lean .*version/)
})

test('file list and file content match the 16 allowlisted sources', async () => {
  const files = await api<FileEntry[]>('files')
  assert.deepEqual(files.filter(f => f.group !== 'Scratch').map(f => f.path), expected)
  for (const path of expected) {
    const { content, readonly } = await file(path)
    assert.equal(content, read(path))
    assert.equal(readonly, path === kernel)
    const { preamble, body } = splitPreamble(content)
    assert.equal(joinSource(preamble, body), content)
    assert.doesNotMatch(body, /^(?:module|prelude|import)\b/)
  }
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

test('N/Primes SSR has breadcrumb menus, file-wide symmetry and no manual run controls or footer', async () => {
  const response = await fetch(url + '/N/Primes')
  assert.equal(response.status, 200)
  const html = await response.text()
  assert.match(html, /N Studio/)
  assert.match(html, /n\.svg/)
  const textarea = html.match(/<textarea[^>]*id="code"[^>]*>([^]*?)<\/textarea>/i)
  assert.ok(textarea)
  assert.match(textarea[0], /readonly/i)
  assert.equal(textarea[1], splitPreamble(read(kernel)).body)
  assert.match(html, /id="ink"/)
  const header = html.match(/<header\b[^]*?<\/header>/)?.[0]
  assert.ok(header)
  assert.match(header, /data-slot="breadcrumb"/)
  assert.equal(header.match(/aria-haspopup="menu"/g)?.length, 2)
  assert.match(header, /id="domain"/)
  assert.match(header, /id="file"/)
  assert.match(header, /aria-label="Color gauge"/)
  for (const name of ['Red', 'Green', 'Blue']) assert.ok(header.includes(name + ' color gauge'))
  assert.doesNotMatch(header, /id="(?:verify|run|dual)"|>Run<|>Verify</)
  assert.match(html, /aria-label="Time dynamics"/)
  assert.match(html, /id="time-forward"[^>]*aria-pressed="true"/)
  assert.match(html, /id="time-static"[^>]*aria-pressed="false"/)
  assert.match(html, /id="time-backward"[^>]*aria-pressed="false"/)
  assert.doesNotMatch(html, /<footer|id="(?:dock|result|drawer)"|C11 · exit 0|✓ 0 ax/)
  assert.equal(html.match(/data-loop-row="first"/g)?.length, 3)
  assert.equal(html.match(/data-loop-row="last"/g)?.length, 3)
  assert.match(html, /<section id="workspace" data-color-gauge="0" data-time="forward" data-anti="false"/)
  assert.match(html, /data-prism/)
  const frozen = parseSource(splitPreamble(read(kernel)).body, 'static').html.replace(/<[^>]+>/g, '')
  assert.doesNotMatch(frozen, /[↑↓↻↺]/)
  assert.match(frozen, /─/)
  assert.match(frozen, /∅/)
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
  for (const path of ['../Flake/Git/config', 'Studio/scratch/../../N/Primes.lean', 'N/Verifier.lean', '/etc/passwd', 'Studio/scratch/.lean']) {
    await file(path, 403)
    await api('save', { path, original: 'stale', content: 'denied' }, 403)
  }
  await api('save', { path: kernel, original: 'stale', content: 'denied' }, 403)
  await api('new', { name: '../Bad' }, 400)
  await api('format', { code: '' }, 415, { 'Content-Type': 'text/plain' })
})

test('format aligns columns and preserves the preamble', async () => {
  const header = 'prelude\nimport N.Primes\n\n'
  const code = header + 'dynamize Wave as σ\nloop ↑ and ↻ as cos\nthen ─ and ↻ as sin\nloop ↑ and ↻ as cos\n'
  const result = await api<FormatResponse>('format', { code })
  assert.equal(result.ok, true)
  assert.equal(result.code, header + 'dynamize Wave as  σ\n    loop    ↑ and ↻ as cos\n    then    ─ and ↻ as sin\n    loop    ↑ and ↻ as cos\n')
  for (const path of expected) {
    const source = read(path)
    const formatted = await api<FormatResponse>('format', { code: source, path })
    assert.equal(formatted.code, formatNSource(source))
    assert.equal(formatNSource(formatted.code), formatted.code)
  }
})

test('new single-orbit scratch verifies with zero axioms, saves, rejects stale writes and symlinks', async t => {
  const name = 'Test' + randomUUID().replaceAll('-', '')
  const path = 'Studio/scratch/' + name + '.lean'
  const link = 'Studio/scratch/Link' + name + '.lean'
  t.after(() => {
    for (const item of [link, path]) rmSync(resolve(root, item), { force: true })
  })
  const created = await api<FileDocument>('new', { name })
  assert.equal(created.path, path)
  assert.equal(created.content.match(/^dynamize Wave/gm)?.length, 1)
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
  const axis = 'prelude\nimport N.Primes\n\ndynamize Direction as δ\n    loop High as ↑\n    then Mid as ─\n    then Low as ↓\n    then Mid as ─\n    loop High as ↑\n'
  const trace = read('Langlands/Trigonometry.lean').split(/\n\n(?=dynamize Wave|structure Circle)/).slice(0, 2).join('\n\n') + '\n'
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
    const [first, second, third, fourth] = lines.slice(header, header + 4)
    const endpoint = second.replace('then', 'loop')
    lines.splice(header, 5, endpoint, third, fourth, first.replace('loop', 'then'), endpoint)
    const rotated = rotateLoop(code, header, 1)
    assert.equal(rotated, lines.join('\n'))
    assert.equal(rotateLoop(rotated, header, -1), code)
  }
})

test('quadrature rotation keeps π on its state and restores both loop endpoints after a full turn', () => {
  const code = read(kernel)
  const lines = code.split('\n')
  const header = lines.findIndex(line => line.startsWith('dynamize θ and ε as Prime as ℙ')) + 1
  assert.ok(header > 0)
  lines.splice(
    header,
    5,
    '    loop ─ and ↻ as Iota  as ι',
    '    then ↓ and ∅ as Pi    as π',
    '    then ─ and ↺ as Iota  as ι',
    '    then ↑ and ∅ as Tau   as τ',
    '    loop ─ and ↻ as Iota  as ι',
  )
  let rotated = rotateLoop(code, header, 1)
  assert.equal(rotated, lines.join('\n'))
  for (let i = 0; i < 3; i++) rotated = rotateLoop(rotated, header, 1)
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

test('Lean audits a rotated axis and both quarter turns of Prime with zero axioms', async () => {
  const axis = 'dynamize Direction as δ\n    loop High as ↑\n    then Mid as ─\n    then Low as ↓\n    then Mid as ─\n    loop High as ↑\n'
  // Mid occurs twice, so start the axis at the opposite pole.
  const opposite = rotateLoop(rotateLoop(axis, 1, 1), 1, 1)
  assert.match(opposite, /loop Low as ↓/)
  verified(await api<VerifyResult>('verify', { code: 'prelude\nimport N.Primes\n\n' + opposite }))
  const kernelSource = read(kernel)
  const prime = kernelSource.slice(kernelSource.indexOf('dynamize θ and ε as Prime as ℙ'))
  for (const delta of [1, -1]) {
    const trace = rotateLoop(prime, 1, delta)
    assert.equal(trace.split('\n')[1], delta === 1 ? '    loop ─ and ↻ as Iota  as ι' : '    loop ─ and ↺ as Iota  as ι')
    // A namespace avoids redeclaring the imported π in the root scope.
    const code = ['prelude', 'import N.Primes', '', 'namespace Rotated', trace, 'end Rotated', ''].join('\n')
    verified(await api<VerifyResult>('verify', { code }))
  }
})

test('rank mismatch and malformed indices produce Lean diagnostics', async () => {
  for (const [alias, expected] of [['γ₁¹', "Expected 'γ₂²'"], ['γ²₂', 'write time subscripts before'], ['γ₀²', 'zero rank index is forbidden']]) {
    const code = 'prelude\nimport StandardModel.Spin\n\nstructure Photon as ' + alias + ' with σ and σ\n'
    const result = await api<VerifyResult>('verify', { code })
    assert.equal(result.ok, false)
    assert.equal(result.leanOk, false)
    assert.ok(result.diagnostics[0].message.includes(expected), JSON.stringify(result.diagnostics))
  }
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

test('tag completion ranks exact words first and replaces only the trigger', () => {
  const examples = {
    theta: 'θ', epsilon: 'ε', prime: 'ℙ', pi: 'π', up: '↑', down: '↓', neutral: '─',
    cw: '↻', ccw: '↺', empty: '∅', sigma: 'σ', gamma: 'γ', hbar: 'ℏ', overbar: '\u0304',
  }
  for (const [word, value] of Object.entries(examples)) {
    const prefix = '𝒯 as '
    const match = symbolCompletion(prefix + word + ' -- end', prefix.length + word.length)
    assert.ok(match, word)
    assert.equal(match.start, prefix.length)
    assert.equal(match.end, prefix.length + word.length)
    assert.equal(match.options[0].value ?? match.options[0].label, value)
  }
  for (const group of SYMBOL_GROUPS) for (const item of group.items) {
    for (const word of item.tags.split(' ')) {
      const match = symbolCompletion(word, word.length)
      assert.ok(match?.options.some(o => o.label === item.label), word + ' ' + item.label)
    }
  }
  assert.equal(symbolCompletion('the', 3)?.options[0].label, 'θ')
  assert.equal(symbolCompletion('theorem', 3), null)
  assert.equal(symbolCompletion('foo_theta', 9), null)
})

test('standalone prime trace couples both axes and its aliases in both views', () => {
  const code = 'dynamize Prime as ℙ\n    loop ↑ and ↻ as π\n    then ─ and ↻\n    loop ↑ and ↻ as π'
  for (const anti of [false, true]) {
    const { html } = parseSource(code, anti)
    assert.doesNotMatch(html, anti ? /aura-fwd/ : /aura-anti/)
    assert.deepEqual([...html.matchAll(/data-prism><span class="sym [^"]+">([^<]+)</g)].map(m => m[1]), ['ℙ', 'π', 'π'])
    assert.match(parseSource('dynamize Prime as ℙ', anti).html, /data-prism/)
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
    assert.deepEqual([...html.matchAll(/data-prism><span class="sym [^"]+">([^<]+)</g)].map(m => m[1]), ['ℙ', 'π'])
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
  assert.equal(flipped.html.match(/aura-anti" data-prism/g)?.length, 4)
  assert.equal(original.html.match(/aura-fwd" data-prism/g)?.length, 4)
  for (const { html } of [original, flipped]) {
    const prisms = [...html.matchAll(/data-prism><span class="sym [^"]+">([^<]+)</g)]
    assert.deepEqual(prisms.map(match => match[1]), ['κ', 'κ', 'τ', 'τ'])
  }
  assert.deepEqual(original.blocks, flipped.blocks)
  assert.equal(parseSource(code).html, original.html)
  const comment = 'dynamize /- loop ↓ -/ Oak as α -- loop ↑'
  assert.equal(parseSource(comment, true).html.replace(/<[^>]*>/g, ''), comment)
})

test('real dual names and RGB/CMY/Gray gauge palettes swap truthfully across time and gauge', () => {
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
  const pStatic = parseSource(primes, 'static').html.replace(/<[^>]*>/g, '')
  assert.match(pStatic, /loop Neutrality as ─/)
  assert.doesNotMatch(pStatic, /Positivity|Negativity/)
  assert.match(pStatic, /loop Staticwise as ∅/)
  assert.doesNotMatch(pStatic, /Clockwise|Counter-clockwise/)

  const spin = [
    'dynamize Color as c',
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
    'dynamize c and χ as Spin  as σ',
    '    loop ↑ and ∅ as Red   as r',
    '    then ─ and ↻ as Green as g',
    '    then ↓ and ∅ as Blue  as b',
    '    then ─ and ↺ as White as w',
    '    loop ↑ and ∅ as Red   as r',
  ].join('\n')
  const sGreen = parseSource(spin, 'forward', {}, 1).html.replace(/<[^>]*>/g, '')
  assert.match(sGreen, /loop Green as ↑/)
  assert.match(sGreen, /then White as ─/)
  assert.match(sGreen, /then Red\s+as ↓/)
  assert.match(sGreen, /loop ↑ and ∅ as Green as g/)
  assert.match(sGreen, /then ─ and ↻ as Blue\s+as b/)
  assert.match(sGreen, /then ↓ and ∅ as Red\s+as r/)
  const sBackHtml = parseSource(spin, 'backward', {}, 0).html
  const sBack = sBackHtml.replace(/<[^>]*>/g, '')
  assert.deepEqual([...sBackHtml.matchAll(/data-prism><span class="sym [^"]+">([^<]+)</g)].map(m => m[1]), ['σ'])
  assert.match(sBack, /loop Cyan\s+as ↓/)
  assert.match(sBack, /then Black\s+as ─/)
  assert.match(sBack, /then Yellow as ↑/)
  assert.match(sBack, /loop Left-handed\s+as ↺/)
  assert.match(sBack, /loop ↓ and ∅ as Cyan\s+as c/)
  assert.match(sBack, /then ─ and ↺ as Magenta as m/)
  assert.match(sBack, /then ↑ and ∅ as Yellow\s+as y/)
  assert.match(sBack, /then ─ and ↻ as Black\s+as k/)
  const sStatic = parseSource(spin, 'static', {}, 2).html.replace(/<[^>]*>/g, '')
  assert.match(sStatic, /loop Gray\s+as ─/)
  assert.match(sStatic, /loop Zero\s+as ∅/)
  assert.match(sStatic, /loop ─ and ∅ as Gray as g/)
})

test('ranked aliases retain subscript and superscript text', () => {
  const labels = SYMBOL_GROUPS.flatMap(g => g.items.map(i => i.label))
  const names = ['γ₂²', 'ℱ₂²', '𝕊₂²', 'Σ₂²', 'Σ₃³', '∇₂', '𝒯₃¹', 'ζ₂²']
  for (const name of names) assert.ok(labels.includes(name))
  for (const name of [...names, 'ℤ¹⁰', 'ℤ²⁰', 'X₁₀²⁰']) {
    const { html, blocks } = parseSource('structure Sample as ' + name)
    assert.equal(blocks[0].symbol, name)
    assert.equal(html.replace(/<[^>]*>/g, ''), 'structure Sample as ' + name)
  }
})
