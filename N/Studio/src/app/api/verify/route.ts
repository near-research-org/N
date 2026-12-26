import { checkN } from '@/lib/n-cli'
import { isProgramPath } from '@/lib/paths'
import {
  assertTrustedRequest,
  errorResponse,
  parseJsonBody,
  readStringField,
  resolveSourcePath,
  runPipeline,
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
      ? await checkN(code, false, body.path)
      : await withJobSlot(() => runPipeline(code, false))
    return Response.json(result, { headers: { 'Cache-Control': 'no-store' } })
  } catch (err) {
    return errorResponse(err)
  }
}
