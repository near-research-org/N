import { spawn } from 'node:child_process'
import { readFile } from 'node:fs/promises'
import { createMessageConnection } from 'vscode-jsonrpc/node.js'
import { loadPlayback, nBinary, readPlayback } from './n-cli.ts'
import { isCompositePath, KERNEL, type ProgramPath } from './paths.ts'
import type { Playback } from './program.ts'
import { resolveSourcePath, withJobSlot } from './studio-server.ts'

export type Token = { start: number; end: number; kind: string }
type InitializeResult = {
  capabilities: { semanticTokensProvider: { legend: { tokenTypes: string[] } } }
}

// Next bundles the preview and API separately. Share one connection per Node process.
const studio = globalThis as typeof globalThis & { nStudioLsp?: ReturnType<typeof connect> }

function connect() {
  const child = spawn(nBinary, ['lsp'], { stdio: ['pipe', 'pipe', 'ignore'] })
  const rpc = createMessageConnection(child.stdout, child.stdin)
  function stop() {
    if (studio.nStudioLsp?.rpc === rpc) delete studio.nStudioLsp
    rpc.dispose()
    child.kill()
  }
  child.once('error', stop)
  rpc.onClose(stop)
  rpc.onError(stop)
  rpc.listen()
  const legend = rpc.sendRequest<InitializeResult>('initialize', {
    processId: process.pid, rootUri: null,
    capabilities: { textDocument: { semanticTokens: {
      requests: { full: true }, formats: ['relative'], tokenModifiers: [],
      tokenTypes: ['keyword', 'type', 'property', 'enumMember', 'variable', 'comment', 'number', 'operator'],
    } } },
  }).then(async result => {
    await rpc.sendNotification('initialized', {})
    return result.capabilities.semanticTokensProvider.legend.tokenTypes
  })
  return { rpc, legend, stop, sequence: 0 }
}

// LSP and JavaScript both count UTF-16 units. Preserve the server's legend order.
function unpack(data: number[], legend: string[]): Token[][] {
  const rows: Token[][] = []
  let line = 0
  let start = 0
  for (let i = 0; i < data.length; i += 5) {
    line += data[i]
    start = (data[i] ? 0 : start) + data[i + 1]
    while (rows.length <= line) rows.push([])
    rows[line].push({ start, end: start + data[i + 2], kind: legend[data[i + 3]] })
  }
  return rows
}

// One document snapshot supplies both the semantic tokens and the checked scene.
async function analyze(text: string, scene?: { base?: string }) {
  return withJobSlot(async () => {
    const server = studio.nStudioLsp ??= connect()
    const timer = setTimeout(server.stop, 3000)
    const opened: { uri: string }[] = []
    async function open(source: string) {
      const document = { uri: 'untitled:studio-' + ++server.sequence + '.n' }
      await server.rpc.sendNotification('textDocument/didOpen', {
        textDocument: { ...document, languageId: 'n', version: 1, text: source },
      })
      opened.push(document)
      return document
    }
    try {
      const legend = await server.legend
      const textDocument = await open(text)
      const result = await server.rpc.sendRequest<{ data: number[] }>(
        'textDocument/semanticTokens/full', { textDocument })
      const tokens = unpack(result.data, legend)
      if (!scene) return { tokens }
      const baseUri = scene.base === undefined ? undefined : (await open(scene.base)).uri
      try {
        const model = await server.rpc.sendRequest<unknown>('workspace/executeCommand', {
          command: 'n.playback', arguments: [{ uri: textDocument.uri, baseUri }],
        })
        return { tokens, model }
      } catch (error) {
        // A draft can fail verification and still have useful highlighting.
        if (error instanceof Error && 'code' in error && error.code === -32602) return { tokens, error: error.message }
        throw error
      }
    } catch (error) {
      server.stop()
      throw error
    } finally {
      clearTimeout(timer)
      for (const textDocument of opened) {
        if (server === studio.nStudioLsp) await server.rpc.sendNotification('textDocument/didClose', { textDocument })
      }
    }
  })
}

export async function highlightN(text: string): Promise<Token[][]> {
  return text ? (await analyze(text)).tokens : []
}

export async function studioDocument(source: string | null, path: ProgramPath):
    Promise<{ tokens: Token[][]; playback: Playback }> {
  if (source === null) return { tokens: [], playback: { error: 'Source unavailable.' } }
  // Import resolution stays with the CLI. The LSP only sees open documents.
  if (isCompositePath(path)) {
    const [playback, tokens] = await Promise.all([loadPlayback(source, path), highlightN(source).catch(() => [])])
    return { playback, tokens }
  }
  try {
    const base = path === KERNEL ? undefined : await readFile(resolveSourcePath(KERNEL), 'utf8')
    const { tokens, model, error } = await analyze(source, { base })
    return { tokens, playback: error ? { error } : await readPlayback(source, path, model) }
  } catch {
    return { tokens: [], playback: { error: 'Unable to load the scene from n lsp.' } }
  }
}
