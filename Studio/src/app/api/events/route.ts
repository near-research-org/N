import fs from 'node:fs'
import path from 'node:path'
import { assertTrustedRequest, errorResponse, listFiles, ROOT } from '@/lib/studio-server'

export const runtime = 'nodejs'
export const dynamic = 'force-dynamic'

function snapshotSources(): Map<string, string> {
  const map = new Map<string, string>()
  for (const entry of listFiles()) {
    try {
      const st = fs.statSync(path.join(ROOT, entry.path))
      map.set(entry.path, `${st.mtimeMs}:${st.size}`)
    } catch {
      // ignore transiently missing files
    }
  }
  return map
}

export async function GET(req: Request): Promise<Response> {
  try {
    assertTrustedRequest(req)
  } catch (err) {
    return errorResponse(err)
  }

  const encoder = new TextEncoder()
  let timer: ReturnType<typeof setInterval> | null = null
  let pingTimer: ReturnType<typeof setInterval> | null = null

  const stream = new ReadableStream<Uint8Array>({
    start(controller) {
      let prev = snapshotSources()
      const send = (payload: Record<string, unknown>) => {
        try {
          controller.enqueue(encoder.encode(`data: ${JSON.stringify(payload)}\n\n`))
        } catch {
          // stream closed
        }
      }

      timer = setInterval(() => {
        try {
          const next = snapshotSources()
          if (next.size !== prev.size || [...next.keys()].some(k => !prev.has(k))) {
            send({ type: 'files-changed' })
          }
          for (const [filePath, meta] of next.entries()) {
            if (prev.get(filePath) !== meta) {
              send({ type: 'file-changed', path: filePath })
            }
          }
          prev = next
        } catch {
          // ignore
        }
      }, 600)

      pingTimer = setInterval(() => {
        try {
          controller.enqueue(encoder.encode(': ping\n\n'))
        } catch {
          // stream closed
        }
      }, 20_000)

      req.signal.addEventListener('abort', () => {
        if (timer) clearInterval(timer)
        if (pingTimer) clearInterval(pingTimer)
        try { controller.close() } catch {}
      })
    },
    cancel() {
      if (timer) clearInterval(timer)
      if (pingTimer) clearInterval(pingTimer)
    },
  })

  return new Response(stream, {
    headers: {
      'Content-Type': 'text/event-stream; charset=utf-8',
      'Cache-Control': 'no-cache, no-transform',
      Connection: 'keep-alive',
    },
  })
}
