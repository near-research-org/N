import { readFile } from 'node:fs/promises'
import { headers } from 'next/headers'
import { StudioApp } from '@/components/StudioApp'
import { assertTrustedRequest, KERNEL, resolveSourcePath } from '@/lib/studio-server'

export const dynamic = 'force-dynamic'

export default async function StudioPage() {
  let source: string | null = null
  try {
    assertTrustedRequest({ headers: await headers() })
    source = await readFile(resolveSourcePath(KERNEL), 'utf8')
  } catch {
    // Studio reports an unavailable program without exposing filesystem details.
  }
  return <StudioApp source={source} />
}
