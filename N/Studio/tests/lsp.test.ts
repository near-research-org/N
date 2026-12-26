import assert from 'node:assert/strict'
import { execFileSync, spawn } from 'node:child_process'
import { once } from 'node:events'
import { test } from 'node:test'
import { createMessageConnection } from 'vscode-jsonrpc/node.js'

const cwd = new URL('../../../Flake/Lean/', import.meta.url)

test('n lsp highlights and plays open documents across edits on one connection', { timeout: 60_000 }, async t => {
  execFileSync('lake', ['build', 'n'], { cwd })
  const server = spawn('.lake/build/bin/n', ['lsp'], { cwd })
  const rpc = createMessageConnection(server.stdout, server.stdin)
  t.after(() => { rpc.dispose(); server.kill() })
  rpc.listen()
  const init = await rpc.sendRequest<{
    capabilities: {
      textDocumentSync: number
      semanticTokensProvider: { full: boolean; legend: { tokenTypes: string[] } }
      executeCommandProvider: { commands: string[] }
    }
  }>('initialize', { processId: process.pid, rootUri: null, capabilities: {} })
  assert.equal(init.capabilities.textDocumentSync, 1)
  assert.ok(init.capabilities.executeCommandProvider.commands.includes('n.playback'))
  const provider = init.capabilities.semanticTokensProvider
  assert.equal(provider.full, true)
  const kinds = provider.legend.tokenTypes
  await rpc.sendNotification('initialized', {})
  const textDocument = { uri: 'untitled:α.n' }
  const tokens = () => rpc.sendRequest<{ data: number[] }>('textDocument/semanticTokens/full', { textDocument })
  await rpc.sendNotification('textDocument/didOpen', {
    textDocument: { ...textDocument, languageId: 'n', version: 1, text: 'define Zeta as ζ\r\n\r\n  with color as' },
  })
  const first = await tokens()
  assert.deepEqual(first.data, [
    0, 0, 6, kinds.indexOf('keyword'), 0,
    0, 7, 4, kinds.indexOf('type'), 0,
    0, 5, 2, kinds.indexOf('keyword'), 0,
    0, 3, 1, kinds.indexOf('variable'), 0,
    2, 2, 4, kinds.indexOf('keyword'), 0,
    0, 5, 5, kinds.indexOf('property'), 0,
    0, 6, 2, kinds.indexOf('keyword'), 0,
  ])
  await rpc.sendNotification('textDocument/didChange', {
    textDocument: { ...textDocument, version: 2 },
    contentChanges: [{ text: 'dynamize Z as ζ\n\twith Tau as τ\n🔬 -- as ζ🔬' }],
  })
  const changed = await tokens()
  assert.equal(kinds[changed.data[5 * 5 + 3]], 'enumMember')
  assert.deepEqual(changed.data.slice(-5), [1, 3, 9, kinds.indexOf('comment'), 0])
  const scene = [
    'define Cyan as x̅ -- opposite', '  with Direction as x̅',
    'define Tao as τ', '  with Direction as +x', '  with Position at -12,0, +1',
    '', 'define Iota as ι', '  with Direction as +Z', '  with Position at Origin',
    '  with Position at 2, -- unfinished',
    'dynamize Photon as γ', '  with τ + ι at 1,0,+1',
    '  with τ+ι at Origin', '  with π + τ+ι + α at +3,-2,0', '  with τ + ι +',
  ]
  await rpc.sendNotification('textDocument/didChange', {
    textDocument: { ...textDocument, version: 3 },
    contentChanges: [{ text: scene.join('\n') }],
  })
  const highlightedWords = async (lines: string[]) => {
    const { data } = await tokens()
    let line = 0
    let start = 0
    const words: [string, string][] = []
    for (let i = 0; i < data.length; i += 5) {
      line += data[i]
      start = (data[i] ? 0 : start) + data[i + 1]
      words.push([lines[line].slice(start, start + data[i + 2]), kinds[data[i + 3]]])
    }
    return words
  }
  const words = (await highlightedWords(scene)).filter(([word, kind]) =>
    word === 'at' || word === 'Photon' || !['keyword', 'type', 'property'].includes(kind))
  assert.deepEqual(words, [
    ['x̅', 'variable'], ['-- opposite', 'comment'], ['x̅', 'variable'],
    ['τ', 'variable'], ['+x', 'variable'], ['at', 'keyword'],
    ['-12', 'number'], ['0', 'number'], ['+1', 'number'],
    ['ι', 'variable'], ['+Z', 'variable'], ['at', 'keyword'], ['Origin', 'variable'],
    ['at', 'keyword'], ['2', 'number'], ['-- unfinished', 'comment'],
    ['Photon', 'type'], ['γ', 'variable'],
    ['τ', 'variable'], ['+', 'operator'], ['ι', 'variable'], ['at', 'keyword'],
    ['1', 'number'], ['0', 'number'], ['+1', 'number'],
    ['τ', 'variable'], ['+', 'operator'], ['ι', 'variable'], ['at', 'keyword'], ['Origin', 'variable'],
    ['π', 'variable'], ['+', 'operator'], ['τ', 'variable'], ['+', 'operator'],
    ['ι', 'variable'], ['+', 'operator'], ['α', 'variable'], ['at', 'keyword'],
    ['+3', 'number'], ['-2', 'number'], ['0', 'number'],
    ['τ', 'variable'], ['+', 'operator'], ['ι', 'variable'], ['+', 'operator'],
  ])
  const symbols = [
    ['', 'i', 'variable'], ['', '-i', 'variable'], ['', 'j', 'variable'],
    ['', '-j', 'variable'], ['', 'k', 'variable'], ['', '-k', 'variable'],
    ['AntiRed', 'r̅', 'variable'], ['AntiGreen', 'g̅', 'variable'], ['AntiBlue', 'b̅', 'variable'],
    ['', '100', 'number'], ['', '001', 'number'],
  ]
  const declarations = symbols.map(([name, symbol]) =>
    `dynamize ${name ? name + ' as ' : ''}${symbol}\n  with Direction as ${symbol}`)
  await rpc.sendNotification('textDocument/didChange', {
    textDocument: { ...textDocument, version: 4 },
    contentChanges: [{ text: declarations.join('\n') }],
  })
  const token = (line: number, delta: number, length: number, kind: string) =>
    [line, delta, length, kinds.indexOf(kind), 0]
  assert.deepEqual((await tokens()).data, symbols.flatMap(([name, symbol, kind], i) => [
    ...token(i === 0 ? 0 : 1, 0, 8, 'keyword'),
    ...(name ? [...token(0, 9, name.length, 'type'), ...token(0, name.length + 1, 2, 'keyword')] : []),
    ...token(0, name ? 3 : 9, symbol.length, kind),
    ...token(1, 2, 4, 'keyword'), ...token(0, 5, 9, 'property'),
    ...token(0, 10, 2, 'keyword'), ...token(0, 3, symbol.length, kind),
  ]))
  await rpc.sendNotification('textDocument/didChange', {
    textDocument: { ...textDocument, version: 5 },
    contentChanges: [{ text: 'define Red as ?\ndynamize Red as ?\n  with Tau as ?\ndynamize ? -- pending' }],
  })
  const open = await tokens()
  assert.equal(open.data.filter((kind, i) => i % 5 === 3 && kind === kinds.indexOf('operator')).length, 4)
  await rpc.sendNotification('textDocument/didChange', {
    textDocument: { ...textDocument, version: 6 },
    contentChanges: [{ text: 'import Primitives\n\ndynamize Black as DSW\n  with S + D + W at Origin' }],
  })
  assert.deepEqual((await tokens()).data, [
    ...token(0, 0, 6, 'keyword'), ...token(0, 7, 10, 'type'),
    ...token(2, 0, 8, 'keyword'), ...token(0, 9, 5, 'type'),
    ...token(0, 6, 2, 'keyword'), ...token(0, 3, 3, 'variable'),
    ...token(1, 2, 4, 'keyword'), ...token(0, 5, 1, 'variable'),
    ...token(0, 2, 1, 'operator'), ...token(0, 2, 1, 'variable'),
    ...token(0, 2, 1, 'operator'), ...token(0, 2, 1, 'variable'),
    ...token(0, 2, 2, 'keyword'), ...token(0, 3, 6, 'variable'),
  ])
  await rpc.sendNotification('textDocument/didChange', {
    textDocument: { ...textDocument, version: 7 },
    contentChanges: [{ text: 'dynamize North as N\n  with Direction as N\n  and Position at 1, 0, 0' }],
  })
  assert.deepEqual((await tokens()).data, [
    ...token(0, 0, 8, 'keyword'), ...token(0, 9, 5, 'type'),
    ...token(0, 6, 2, 'keyword'), ...token(0, 3, 1, 'variable'),
    ...token(1, 2, 4, 'keyword'), ...token(0, 5, 9, 'property'),
    ...token(0, 10, 2, 'keyword'), ...token(0, 3, 1, 'variable'),
    ...token(1, 2, 3, 'keyword'), ...token(0, 4, 8, 'property'),
    ...token(0, 9, 2, 'keyword'), ...token(0, 3, 1, 'number'),
    ...token(0, 3, 1, 'number'), ...token(0, 3, 1, 'number'),
  ])
  await rpc.sendNotification('textDocument/didChange', {
    textDocument: { ...textDocument, version: 8 },
    contentChanges: [{ text: 'mask\n  with Direction as N' }],
  })
  assert.deepEqual((await tokens()).data, [
    ...token(0, 0, 4, 'variable'),
    ...token(1, 2, 4, 'keyword'), ...token(0, 5, 9, 'property'),
    ...token(0, 10, 2, 'keyword'), ...token(0, 3, 1, 'variable'),
  ])
  const composites = [
    ['NE', 'N and E', '3, 0, 3'],
    ['0', 'N and S', '0, 1, -1'],
    ['i+k', 'i and k', '3, 0, 3'],
    ['i-k', 'i and -k', '3, 0, -3'],
    ['-i+j', 'j and -i', '-3, 3, 0'],
    ['-i-k', '-i and -k', '-3, 0, -3'],
    ['101', '100 and 001', '3, 0, 3'],
    ['?', 'r̅ and g and b̅', 'Origin'],
  ]
  for (const [i, [symbol, members, position]] of composites.entries()) {
    const name = symbol === '0' ? 'Zero' : 'NorthEast'
    const text = `import Primitives\n\ndynamize ${name} as ${symbol}\n    with ${members}\n      at ${position}`
    await rpc.sendNotification('textDocument/didChange', {
      textDocument: { ...textDocument, version: 9 + i }, contentChanges: [{ text }],
    })
    assert.deepEqual(await highlightedWords(text.split('\n')), [
      ['import', 'keyword'], ['Primitives', 'type'], ['dynamize', 'keyword'], [name, 'type'],
      ['as', 'keyword'], [symbol, symbol === '?' ? 'operator' : symbol === '101' ? 'number' : 'variable'],
      ['with', 'keyword'],
      ...members.split(' ').map(m => [m, m === 'and' ? 'keyword' : /^\d+$/.test(m) ? 'number' : 'variable']),
      ['at', 'keyword'], ...position.split(', ').map(p => [p, p === 'Origin' ? 'variable' : 'number']),
    ])
  }
  await rpc.sendNotification('textDocument/didClose', { textDocument })
  await assert.rejects(tokens, { code: -32602 })
  await assert.rejects(rpc.sendRequest('textDocument/hover', { textDocument }), { code: -32601 })

  await t.test('playback reads live primitive and notation text by URI', async () => {
    const uri = 'untitled:Primitives.Computation.n'
    const baseUri = 'untitled:Primitives.n'
    const play = (doc: { uri: string; baseUri?: string }) =>
      rpc.sendRequest<{
        particles: { symbol: string; axisSymbol?: string; position: number[] }[]
        mask?: { rows: { symbol: string }[] }
      }>('workspace/executeCommand', { command: 'n.playback', arguments: [doc] })
    const open = (uri: string, text: string) => rpc.sendNotification('textDocument/didOpen', {
      textDocument: { uri, languageId: 'n', version: 1, text },
    })
    const pair = (north: string, south: string, n: string, s: string) => [
      `dynamize ${north}`, `    with Direction as ${n}`, '     and Position  at 1, 0, 0', '',
      `dynamize ${south}`, `    with Direction as ${s}`, '     and Position  at -1, 0, 0',
    ].join('\n')
    await open(baseUri, pair('North as N', 'South as S', 'N', 'S'))
    const base = await play({ uri: baseUri })
    assert.deepEqual(base.particles.map(p => p.symbol), ['N', 'S'])
    await assert.rejects(play({ uri, baseUri }), { code: -32602 })
    await open(uri, pair('100', '011', 'OneHot₀', 'OneCold₀'))
    const check = async (directions: string[]) => {
      const scene = await play({ uri, baseUri })
      assert.deepEqual(scene.mask?.rows.map(r => r.symbol), ['100', '011'])
      assert.deepEqual(scene.particles.map(p => p.axisSymbol), directions)
      assert.deepEqual(scene.particles.map(p => [p.symbol, p.position]), [
        ['N', [1, 0, 0]], ['S', [-1, 0, 0]],
      ])
    }
    await check(['OneHot₀', 'OneCold₀'])
    const change = (version: number, text: string) => rpc.sendNotification('textDocument/didChange', {
      textDocument: { uri, version }, contentChanges: [{ text }],
    })
    await change(2, 'dynamize')
    await assert.rejects(play({ uri, baseUri }), { code: -32602 })
    await change(3, pair('100', '011', 'Keep', 'Flip'))
    await check(['Keep', 'Flip'])
    await rpc.sendNotification('textDocument/didClose', { textDocument: { uri: baseUri } })
    await assert.rejects(play({ uri, baseUri }), { code: -32602 })
    await rpc.sendNotification('textDocument/didClose', { textDocument: { uri } })
  })
  assert.equal(await rpc.sendRequest('shutdown'), null)
  const exited = once(server, 'exit')
  await rpc.sendNotification('exit')
  assert.deepEqual(await exited, [0, null])
})
