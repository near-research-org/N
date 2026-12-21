import { assertTrustedRequest, errorResponse, getHealth } from '@/lib/studio-server'

export const runtime = 'nodejs'
export const dynamic = 'force-dynamic'

export async function GET(req: Request): Promise<Response> {
  try {
    assertTrustedRequest(req)
    const health = await getHealth()
    return Response.json(health, { headers: { 'Cache-Control': 'no-store' } })
  } catch (err) {
    return errorResponse(err)
  }
}
