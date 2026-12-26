import { readFile } from 'node:fs/promises'
import { headers } from 'next/headers'
import { studioDocument } from '@/lib/n-lsp'
import { StudioApp } from '@/components/StudioApp'
import { assertTrustedRequest, canEditProgram, listFiles, resolveSourcePath } from '@/lib/studio-server'
import { pathFromSlug, PROGRAMS, type Notation, type ProgramPath } from '@/lib/paths'

export const dynamic = 'force-dynamic'

export default async function StudioPage({ params, searchParams }: {
  params: Promise<{ slug?: string[] }>
  searchParams: Promise<{ mask?: string | string[] }>
}) {
  const { slug } = await params
  const { mask: selected } = await searchParams
  const choices = Object.keys(PROGRAMS) as Notation[]
  const route = pathFromSlug(slug)
  const notation = choices.find(name => name === selected)
    ?? choices.find(name => PROGRAMS[name] === route) ?? 'Primitives'
  const path = PROGRAMS[notation]
  let source: string | null = null
  let editable = false
  let paths: ProgramPath[] = []
  try {
    const requestHeaders = await headers()
    assertTrustedRequest({ headers: requestHeaders })
    editable = canEditProgram(requestHeaders)
    const available = new Set(listFiles(editable).map(file => file.path))
    paths = Object.values(PROGRAMS).filter(file => available.has(file))
    source = await readFile(resolveSourcePath(path), 'utf8')
  } catch {
    // Studio reports an unavailable program without exposing filesystem details.
  }
  const { playback, tokens } = await studioDocument(source, path)
  return <StudioApp paths={paths} notation={notation} source={source} editPath={editable ? path : undefined} path={path}
    playback={playback} tokens={tokens} />
}
