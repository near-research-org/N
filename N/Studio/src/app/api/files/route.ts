import { assertTrustedRequest, canEditProgram, errorResponse, listFiles } from '@/lib/studio-server'

export const runtime = 'nodejs'
export const dynamic = 'force-dynamic'

export async function GET(req: Request): Promise<Response> {
  try {
    assertTrustedRequest(req)
    return Response.json(listFiles(canEditProgram(req.headers)), { headers: { 'Cache-Control': 'no-store' } })
  } catch (err) {
    return errorResponse(err)
  }
}
