import {
  assertTrustedRequest,
  canEditProgram,
  errorResponse,
  parseJsonBody,
  writeSourceFile,
} from '@/lib/studio-server'

export const runtime = 'nodejs'
export const dynamic = 'force-dynamic'

export async function POST(req: Request): Promise<Response> {
  try {
    assertTrustedRequest(req)
    const body = await parseJsonBody(req)
    const result = await writeSourceFile(body, false, canEditProgram(req.headers))
    return Response.json(result, { headers: { 'Cache-Control': 'no-store' } })
  } catch (err) {
    return errorResponse(err)
  }
}
