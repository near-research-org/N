import { readFile } from 'node:fs/promises'
import { headers } from 'next/headers'
import { redirect } from 'next/navigation'
import { studioDocument } from '@/lib/n-lsp'
import { StudioApp } from '@/components/StudioApp'
import { assertTrustedRequest, canEditProgram, listFiles, resolveSourcePath } from '@/lib/studio-server'
import { COMPOSITES, pathFromSlug, PROGRAMS, type Notation, type ProgramPath } from '@/lib/paths'

export const dynamic = 'force-dynamic'

export default async function StudioPage({ params, searchParams }: {
  params: Promise<{ slug?: string[] }>
  searchParams: Promise<{ mask?: string | string[] }>
}) {
  const { slug } = await params
  const { mask: selected } = await searchParams
  const choices = Object.keys(PROGRAMS) as Notation[]
  // Keep old bookmarks working without allowing the old paths in file APIs.
  const requested = slug?.join('/')
  const legacy = choices.find(name => {
    const old = COMPOSITES[name].replace(/\.n$/, '.in')
    const original = old.replace('Composites', 'interactions')
    return requested === old || requested === original || requested + '.in' === original
  })
  if (legacy) {
    const mask = choices.find(name => name === selected) ?? legacy
    redirect('/' + COMPOSITES[mask])
  }
  const route = pathFromSlug(slug)
  const files = choices.some(name => COMPOSITES[name] === route) ? COMPOSITES : PROGRAMS
  const notation = choices.find(name => name === selected)
    ?? choices.find(name => files[name] === route) ?? 'Primitives'
  const path = files[notation]
  let source: string | null = null
  let editable = false
  let paths: ProgramPath[] = []
  try {
    const requestHeaders = await headers()
    assertTrustedRequest({ headers: requestHeaders })
    editable = canEditProgram(requestHeaders)
    const available = new Set(listFiles(editable).map(file => file.path))
    paths = [...Object.values(PROGRAMS), ...Object.values(COMPOSITES)].filter(file => available.has(file))
    source = await readFile(resolveSourcePath(path), 'utf8')
  } catch {
    // Studio reports an unavailable program without exposing filesystem details.
  }
  const { playback, tokens } = await studioDocument(source, path)
  return <StudioApp paths={paths} notation={notation} source={source} editPath={editable ? path : undefined} path={path}
    playback={playback} tokens={tokens} />
}
