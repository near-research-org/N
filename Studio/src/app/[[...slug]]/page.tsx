import fs from 'node:fs'
import { StudioApp } from '@/components/StudioApp'
import { pathFromSlug } from '@/lib/paths'
import { importedAxes, KERNEL, listFiles, resolveSourcePath } from '@/lib/studio-server'
import type { FileDocument } from '@/lib/types'

export const dynamic = 'force-dynamic'

interface PageProps {
  params: Promise<{ slug?: string[] }>
}

function loadInitialFile(requested: string): FileDocument {
  const candidates = [requested, 'StandardModel/Bosons.lean', KERNEL]
  for (const candidate of candidates) {
    try {
      const full = resolveSourcePath(candidate, false)
      if (fs.existsSync(full)) {
        return {
          path: candidate,
          content: fs.readFileSync(full, 'utf-8'),
          readonly: candidate === KERNEL,
        }
      }
    } catch {
      // fall through to default
    }
  }
  return { path: 'StandardModel/Bosons.lean', content: '', readonly: false }
}

export default async function StudioPage({ params }: PageProps) {
  const { slug } = await params
  const requested = pathFromSlug(slug)
  const initialFiles = listFiles()
  const initialFile = loadInitialFile(requested)
  initialFile.axes = importedAxes(initialFile.content)
  return <StudioApp initialFiles={initialFiles} initialFile={initialFile} />
}
