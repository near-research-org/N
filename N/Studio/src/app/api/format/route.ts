import { formatN } from '@/lib/n-cli'
import { formatNSource } from '@/lib/formatter'
import { isProgramPath } from '@/lib/paths'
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
      resolveSourcePath(body.path)
    }
    const result = isProgramPath(body.path)
      ? await formatN(code)
      : { ok: true, code: await withJobSlot(async () => formatNSource(code)) }
    return Response.json(
      result,
      { headers: { 'Cache-Control': 'no-store' } },
    )
  } catch (err) {
    return errorResponse(err)
  }
}
