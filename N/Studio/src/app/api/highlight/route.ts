import { highlightN } from '@/lib/n-lsp'
import {
  assertTrustedRequest, canEditProgram, errorResponse, parseJsonBody, readStringField, requireCondition,
} from '@/lib/studio-server'

export const runtime = 'nodejs'

export async function POST(req: Request): Promise<Response> {
  try {
    assertTrustedRequest(req)
    requireCondition(canEditProgram(req.headers), 403, 'Local or Tailscale access required.')
    const code = readStringField(await parseJsonBody(req), 'code')
    return Response.json(await highlightN(code), { headers: { 'Cache-Control': 'no-store' } })
  } catch (error) {
    return errorResponse(error)
  }
}
