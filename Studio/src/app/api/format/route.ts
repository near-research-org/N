import { formatNSource } from '@/lib/formatter'
import {
  assertTrustedRequest,
  errorResponse,
  parseJsonBody,
  readStringField,
  resolveSourcePath,
  withJobSlot,
} from '@/lib/studio-server'

export const runtime = 'nodejs'
export const dynamic = 'force-dynamic'

export async function POST(req: Request): Promise<Response> {
  try {
    assertTrustedRequest(req)
    const body = await parseJsonBody(req)
    const code = readStringField(body, 'code')
    if ('path' in body) {
      resolveSourcePath(body.path, false)
    }
    const formatted = await withJobSlot(async () => formatNSource(code))
    return Response.json(
      { ok: true, code: formatted },
      { headers: { 'Cache-Control': 'no-store' } },
    )
  } catch (err) {
    return errorResponse(err)
  }
}
