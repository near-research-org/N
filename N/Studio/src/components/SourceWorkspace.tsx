'use client'

import { createContext, startTransition, useCallback, useContext, useEffect, useLayoutEffect, useState, type ReactNode } from 'react'
import { usePathname, useRouter } from 'next/navigation'
import type { ProgramPath } from '@/lib/paths'
import type { EditorSession } from './SourceEditor'

type Buffer = {
  original: string
  text: string
  saving?: boolean
  error?: string
}

type Buffers = Partial<Record<ProgramPath, Buffer>>
type FileTab = { path: ProgramPath; session: EditorSession }
type Tabs = { route: ProgramPath; explorer: boolean; files: FileTab[] }

function useWorkspaceState() {
  const [open, setOpen] = useState(false)
  const [tabs, setTabs] = useState<Tabs>()
  const [collapsed, setCollapsed] = useState<Record<string, boolean>>({})
  const [buffers, setBuffers] = useState<Buffers>({})

  const update = useCallback((path: ProgramPath, change: (buffer?: Buffer) => Buffer | undefined) => {
    setBuffers(previous => ({ ...previous, [path]: change(previous[path]) }))
  }, [])

  const dirty = Object.values(buffers).some(isDirty)
  useEffect(() => {
    if (!dirty) return
    function warn(event: BeforeUnloadEvent) {
      event.preventDefault()
      event.returnValue = true
    }
    window.addEventListener('beforeunload', warn)
    return () => window.removeEventListener('beforeunload', warn)
  }, [dirty])
  return { open, setOpen, tabs, setTabs, collapsed, setCollapsed, buffers, update }
}

function withFile(files: FileTab[], path: ProgramPath): Tabs {
  return {
    route: path, explorer: false,
    files: files.some(tab => tab.path === path) ? files : [...files, { path, session: {} }],
  }
}

// The scene keeps its route when Explorer is selected, even with no files open.
export function useSourceTabs(path: ProgramPath) {
  const { tabs, setTabs } = useSourceWorkspace()
  const router = useRouter()
  const home = usePathname() === '/'
  const current = tabs?.route === path ? tabs : !tabs && home
    ? { route: path, explorer: true, files: [] }
    : withFile(tabs?.files ?? [], path)
  useLayoutEffect(() => {
    if (tabs !== current) setTabs(current)
  }, [current, tabs, setTabs])

  function select(file: ProgramPath | 'explorer') {
    if (file === 'explorer') setTabs({ ...current, explorer: true })
    else if (file === path && !home) setTabs(withFile(current.files, file))
    else startTransition(() => {
      setTabs(withFile(current.files, file))
      router.push('/' + file, { scroll: false })
    })
  }

  function close(file: ProgramPath) {
    const index = current.files.findIndex(tab => tab.path === file)
    const files = current.files.filter(tab => tab.path !== file)
    if (file !== path || current.explorer || !files.length) {
      setTabs({ ...current, explorer: current.explorer || !files.length, files })
      return
    }
    const next = (files[index] ?? files[index - 1]).path
    startTransition(() => {
      setTabs(withFile(files, next))
      router.replace('/' + next, { scroll: false })
    })
  }

  return { files: current.files, active: current.explorer ? 'explorer' as const : path, select, close }
}

export const normalize = (text: string) => text.replaceAll('\r\n', '\n')

export function isDirty(buffer?: Buffer) {
  return !!buffer && (buffer.saving || buffer.text !== normalize(buffer.original))
}

const Workspace = createContext<ReturnType<typeof useWorkspaceState> | null>(null)

// A file can still be saving after the editor switches to another path.
function Autosave({ path, draft }: { path: ProgramPath; draft: Buffer }) {
  const router = useRouter()
  const { update } = useSourceWorkspace()
  useEffect(() => {
    if (draft.saving || !isDirty(draft)) return
    const original = draft.original
    const content = original.includes('\r\n') ? draft.text.replaceAll('\n', '\r\n') : draft.text
    let started = false
    async function write() {
      if (started) return
      started = true
      update(path, current => ({ ...current!, saving: true, error: undefined }))
      try {
        const response = await fetch('/api/save', {
          method: 'POST', headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ path, original, content }),
        })
        const result = await response.json()
        if (!response.ok || !result.ok) {
          throw new Error(response.status === 409
            ? 'The file changed on disk. Your edits are still here.'
            : result.error || 'Could not save this file.')
        }
        // A later keystroke must be saved against this revision, even if it was an undo.
        update(path, current => ({ original: content, text: current!.text }))
        router.refresh()
      } catch (error) {
        update(path, current => ({ ...current!, saving: false,
          error: error instanceof Error ? error.message : 'Could not confirm the save.' }))
      }
    }
    if (draft.error) {
      window.addEventListener('online', write)
      return () => window.removeEventListener('online', write)
    }
    const timer = setTimeout(write, 350)
    const flush = () => { if (document.hidden) void write() }
    document.addEventListener('visibilitychange', flush)
    return () => {
      clearTimeout(timer)
      document.removeEventListener('visibilitychange', flush)
    }
  }, [path, draft, update, router])
  return null
}

export function SourceWorkspace({ children }: { children: ReactNode }) {
  const workspace = useWorkspaceState()
  return (
    <Workspace.Provider value={workspace}>
      {children}
      {(Object.keys(workspace.buffers) as ProgramPath[]).map(path => {
        const draft = workspace.buffers[path]
        return draft && <Autosave key={path} path={path} draft={draft} />
      })}
    </Workspace.Provider>
  )
}

export function useSourceWorkspace() {
  return useContext(Workspace)!
}
