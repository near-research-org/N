import fsp from 'node:fs/promises'
import { isProgramPath } from '@/lib/paths'
import {
  assertTrustedRequest,
  canEditProgram,
  errorResponse,
  importedAxes,
  requireCondition,
  resolveSourcePath,
} from '@/lib/studio-server'

export const runtime = 'nodejs'
export const dynamic = 'force-dynamic'

export async function GET(req: Request): Promise<Response> {
  try {
    assertTrustedRequest(req)
    const url = new URL(req.url)
    const paths = url.searchParams.getAll('path')
    requireCondition(paths.length === 1, 403, 'Forbidden path')
    const relPath = paths[0]
    const full = resolveSourcePath(relPath)
    const content = await fsp.readFile(full, 'utf-8')
    return Response.json(
      { path: relPath, content, readonly: isProgramPath(relPath) && !canEditProgram(req.headers), axes: url.searchParams.has("axes") ? importedAxes(content) : undefined },
      { headers: { 'Cache-Control': 'no-store' } },
    )
  } catch (err) {
    return errorResponse(err)
  }
}
