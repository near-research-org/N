import { once } from 'node:events'
import { watch } from 'node:fs'
import { createServer, type IncomingMessage, type ServerResponse, type Server } from 'node:http'
import { BlockList } from 'node:net'
import { hostname, networkInterfaces } from 'node:os'
import { basename, dirname } from 'node:path'
import { build, buildSync, type BuildOptions, type OutputFile } from 'esbuild'
import { buildTable } from './hurwitz/build.ts'
import { particleSymbol } from './src/symbols.ts'

const shell = (title = 'Photon · 𝒩') => `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="color-scheme" content="light dark">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>${title.replaceAll('&','&amp;').replaceAll('<','&lt;')}</title>
  <link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 40 40'%3E%3Crect fill='%23181b20' width='40' height='40' rx='9'/%3E%3Ctext x='20' y='32' text-anchor='middle' fill='white' font-family='STIX Two Math,math,serif' font-size='34'%3E𝒩%3C/text%3E%3C/svg%3E">
  <link rel="stylesheet" href="/app.css">
  <script defer src="/app.js"></script>
</head>
<body><div id="root"></div></body>
</html>`

const viewerOptions = {
  absWorkingDir: import.meta.dirname,
  entryPoints: ['src/app.tsx'],
  bundle: true,
  jsx: 'automatic',
  loader: { '.woff2': 'dataurl' },
  minify: true,
  outfile: 'app.js',
  write: false,
} satisfies BuildOptions

type Assets = Map<string, [mime: string, content: string]>

function viewerAssets({ outputFiles }: { outputFiles: OutputFile[] }) {
  const assets: Assets = new Map([['/', ['text/html', shell()]]])
  for (const { path, text } of outputFiles) {
    const type = path.endsWith('.css') ? 'text/css' : 'text/javascript'
    assets.set('/' + basename(path), [type, text])
  }
  return assets
}

// Inline the same renderer and fonts used by the local server. The snapshot
// contains whole ticks, so file size is independent of the sampling rate.
interface ViewerSnapshot {
  scene: { id?: string, title?: string, hurwitz?: unknown }
  library?: unknown
  collision?: unknown
  experiments?: unknown
}

export async function standalonePhoton<T extends ViewerSnapshot>(snapshot: T) {
  return inlinePhoton(snapshot, viewerAssets(await build(viewerOptions)))
}

export function standalonePhotonSync<T extends ViewerSnapshot>(snapshot: T) {
  return inlinePhoton(snapshot, viewerAssets(buildSync(viewerOptions)))
}

function inlinePhoton(snapshot: ViewerSnapshot, assets: Assets) {
  const css = assets.get('/app.css')?.[1]
  const js = assets.get('/app.js')?.[1]
  if (!css || !js) throw Error('Missing viewer bundle')
  const data = JSON.stringify(snapshot).replaceAll('<','\\u003c')
  const symbol = snapshot.library ? snapshot.scene.title :
    snapshot.collision || snapshot.experiments ? undefined :
    snapshot.scene.hurwitz ? snapshot.scene.title : particleSymbol(snapshot.scene.id)
  return shell(symbol)
    .replace('<link rel="stylesheet" href="/app.css">', () => `<style>${css}</style>`)
    .replace('<script defer src="/app.js"></script>', '')
    .replace('</body>', () => `<script type="application/json" id="photon-run">${data}</script>
<script>${js}</script></body>`)
}

// Use the Mac's private Ethernet or Wi-Fi address, never a wildcard or VPN.
function localNetwork() {
  const privateRanges = new BlockList()
  privateRanges.addSubnet('10.0.0.0', 8)
  privateRanges.addSubnet('172.16.0.0', 12)
  privateRanges.addSubnet('192.168.0.0', 16)
  const nic = Object.entries(networkInterfaces())
    .filter(([name]) => /^en\d+$/.test(name))
    .flatMap(([, addresses]) => addresses ?? [])
    .find(a => a.family === 'IPv4' && !a.internal && a.cidr && privateRanges.check(a.address))
  if (!nic?.cidr) throw Error('No active private Wi-Fi or Ethernet address found.')
  const subnet = new BlockList()
  subnet.addSubnet(nic.address, Number(nic.cidr.split('/')[1]))
  return { address: nic.address, subnet }
}

interface ServeOptions {
  file: string
  port: number
  readView: () => unknown
  lan?: boolean
}

function listeningPort(server: Server) {
  const address = server.address()
  if (!address || typeof address === 'string') throw Error('Expected a TCP listener')
  return address.port
}

export async function serve({ file, port, readView, lan = false }: ServeOptions) {
  const network = lan ? localNetwork() : undefined
  const assets = viewerAssets(await build(viewerOptions))
  assets.set('/hurwitz', ['text/html', buildTable()])
  const streams = new Set<ServerResponse>()

  function snapshot() {
    try {
      return JSON.stringify(readView())
    } catch (error) {
      return JSON.stringify({ error: error instanceof Error ? error.message : String(error) })
    }
  }

  function handle(req: IncomingMessage, res: ServerResponse) {
    res.setHeader('Cache-Control', 'no-store')
    res.setHeader('Cross-Origin-Resource-Policy', 'same-origin')
    if (req.method !== 'GET') return res.writeHead(405, { Allow: 'GET' }).end()
    const path = req.url?.split('?')[0] ?? ''
    if (path === '/api/events') {
      res.writeHead(200, { 'Content-Type': 'text/event-stream' })
      streams.add(res)
      res.once('close', () => streams.delete(res))
      res.write(`data: ${snapshot()}\n\n`)
      return
    }
    const asset = path === '/api/view' ? ['application/json', snapshot()] : assets.get(path)
    if (!asset) return res.writeHead(404).end()
    res.writeHead(200, { 'Content-Type': asset[0] + '; charset=utf-8' }).end(asset[1])
  }

  function refresh() {
    if (!streams.size) return
    const event = `data: ${snapshot()}\n\n`
    for (const stream of streams) {
      // A stalled EventSource can reconnect for a fresh snapshot.
      if (stream.writableNeedDrain) stream.destroy()
      else stream.write(event)
    }
  }

  // Atomic updates replace the workspace file, so watch its parent.
  let timer: NodeJS.Timeout | undefined
  const watcher = watch(dirname(file), (_, changed) => {
    if (changed && changed !== basename(file)) return
    clearTimeout(timer)
    timer = setTimeout(refresh, 80)
  })
  const heartbeat = setInterval(() => {
    for (const stream of streams) stream.write(': connected\n\n')
  }, 20000)
  heartbeat.unref()
  const server = createServer(handle)
  const shared = network && createServer((req, res) => {
    if (!req.socket.remoteAddress || !network.subnet.check(req.socket.remoteAddress)) return res.writeHead(403).end()
    handle(req, res)
  })
  server.once('close', () => {
    if (shared?.listening) {
      shared.close()
      shared.closeAllConnections()
    }
    clearTimeout(timer)
    clearInterval(heartbeat)
    watcher.close()
  })
  server.listen(port, '127.0.0.1')
  try {
    await once(server, 'listening')
    if (shared && network) {
      shared.listen(listeningPort(server), network.address)
      await once(shared, 'listening')
    }
  } catch (error) {
    clearInterval(heartbeat)
    watcher.close()
    server.close()
    throw error
  }
  console.log(`http://127.0.0.1:${listeningPort(server)}/`)
  if (shared && network) {
    if (hostname().endsWith('.local')) console.log(`http://${hostname()}:${listeningPort(shared)}/`)
    console.log(`http://${network.address}:${listeningPort(shared)}/`)
  }
  return server
}
