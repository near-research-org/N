import { useEffect, useEffectEvent, useLayoutEffect, useRef, useState } from 'react'
import type { ColorGauge, TimeDirection } from '@/lib/language'
import { toast } from 'sonner'
import { displayName, joinSource, pathFromSlug, splitPreamble, urlForPath } from '@/lib/paths'
import type { FileDocument, FileEntry, FormatResponse, VerifyResult } from '@/lib/types'

async function api<T>(route: string, body?: object, signal?: AbortSignal): Promise<T> {
  const response = await fetch('/api/' + route, {
    signal,
    ...(body && { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body) }),
  })
  const data = await response.json()
  if (!response.ok) throw new Error(data.error || response.statusText)
  return data
}

function message(error: unknown) {
  return error instanceof Error ? error.message : String(error)
}

function readFile(path: string) {
  return api<FileDocument>('file?axes=1&path=' + encodeURIComponent(path))
}

function buffer(file: FileDocument) {
  return { ...file, ...splitPreamble(file.draft ?? file.content) }
}
type BufferState = ReturnType<typeof buffer>
const source = (doc: BufferState) => joinSource(doc.preamble, doc.body)
const dirty = (doc: BufferState) => !doc.readonly && source(doc) !== doc.content

// Retain a cursor's distance from the end of its line as columns are aligned.
function remap(before: string, after: string, pos: number) {
  const row = before.slice(0, pos).split('\n').length - 1
  const end = before.indexOf('\n', pos)
  const distance = (end < 0 ? before.length : end) - pos
  const lines = after.split('\n')
  return lines.slice(0, row).reduce((n, line) => n + line.length + 1, 0)
    + Math.max(0, (lines[row]?.length ?? 0) - distance)
}

export function useStudio(initialFile: FileDocument, initialFiles: FileEntry[]) {
  const [doc, setDoc] = useState(() => buffer(initialFile))
  const [time, setTime] = useState<TimeDirection>('forward')
  const [gauge, setGauge] = useState<ColorGauge>(0)
  const [files, setFiles] = useState(initialFiles)
  const [opening, setOpening] = useState(false)
  const [checking, setChecking] = useState(false)
  const [diagnostics, setDiagnostics] = useState<VerifyResult['diagnostics']>([])
  const code = useRef<HTMLTextAreaElement>(null)
  const editor = useRef<HTMLDivElement>(null)
  const selection = useRef<[number, number] | null>(null)
  const current = useRef(doc)
  const drafts = useRef(new Map<string, BufferState>())
  const saving = useRef<Promise<boolean> | null>(null)
  const verifying = useRef<AbortController | null>(null)
  const formatting = useRef<AbortController | null>(null)
  const rotated = useRef(false)
  const navigation = useRef(0)
  const revision = useRef(0)
  const full = source(doc)

  function update(next: BufferState) {
    current.current = next
    if (dirty(next)) drafts.current.set(next.path, next)
    else drafts.current.delete(next.path)
    setDoc(next)
  }

  function replace(next: BufferState, caret?: [number, number]) {
    revision.current++
    rotated.current = false
    verifying.current?.abort()
    formatting.current?.abort()
    selection.current = caret ?? null
    setDiagnostics([])
    setChecking(true)
    update(next)
  }

  useLayoutEffect(() => {
    if (selection.current) {
      code.current?.setSelectionRange(...selection.current)
      selection.current = null
    }
  }, [doc])

  async function save(notify = false) {
    const path = current.current.path
    while (saving.current) {
      if (!(await saving.current)) return
    }
    const target = current.current
    if (target.path !== path || !dirty(target)) return
    const content = source(target)
    saving.current = api('save', { path, content, original: target.content })
      .then(() => {
        if (current.current.path === path) update({ ...current.current, content })
        if (notify) toast.success('Saved ' + displayName(path))
        return true
      })
      .catch(error => {
        toast.error(message(error))
        return false
      })
      .finally(() => { saving.current = null })
    await saving.current
  }

  async function format(notify = false) {
    const target = current.current
    if (target.readonly || opening) return
    formatting.current?.abort()
    const controller = new AbortController()
    formatting.current = controller
    const text = source(target)
    try {
      const r = await api<FormatResponse>('format', { path: target.path, code: text }, controller.signal)
      if (controller.signal.aborted || !r.ok) return
      const area = code.current
      if (area && r.code !== text) {
        const next = { ...current.current, ...splitPreamble(r.code) }
        const move = (pos: number) => remap(target.body, next.body, pos)
        replace(next, [move(area.selectionStart), move(area.selectionEnd)])
      }
      if (notify) toast.success('Rivers aligned')
    } catch (error) {
      if (!controller.signal.aborted && notify) toast.error(message(error))
    }
  }

  // /api/run performs lint, Lean and the axiom audit before executing C11.
  const autoCheck = useEffectEvent(async (signal: AbortSignal) => {
    const target = current.current
    setChecking(true)
    try {
      const r = await api<VerifyResult>('run', { path: target.path, code: source(target) }, signal)
      if (signal.aborted) return
      setDiagnostics(r.diagnostics.filter(d => d.severity === 'error'))
      if (r.ok && !rotated.current) void format()
    } catch (error) {
      if (!signal.aborted) toast.error(message(error))
    } finally {
      if (!signal.aborted) setChecking(false)
    }
  })

  const autoSave = useEffectEvent(() => void save())
  const autoFormat = useEffectEvent(() => void format())
  useEffect(() => {
    if (!dirty(doc)) return
    // Keep the live buffer responsive, then align a settled spin before saving
    // and checking it, even when the new starting state fails verification.
    const align = rotated.current ? setTimeout(autoFormat, 240) : undefined
    const persist = setTimeout(autoSave, 550)
    return () => {
      clearTimeout(align)
      clearTimeout(persist)
    }
  }, [doc])
  useEffect(() => {
    const controller = new AbortController()
    verifying.current = controller
    const timer = setTimeout(() => void autoCheck(controller.signal), 650)
    return () => {
      clearTimeout(timer)
      controller.abort()
    }
  }, [doc.path, full])

  async function open(path: string, loaded?: FileDocument, push = true) {
    const request = ++navigation.current
    setOpening(true)
    formatting.current?.abort()
    try {
      await save()
      if (request !== navigation.current) return
      const next = drafts.current.get(path) ?? buffer(loaded ?? await readFile(path))
      if (request !== navigation.current) return
      setTime('forward')
      setGauge(0)
      replace(next, [0, 0])
      editor.current?.scrollTo(0, 0)
      if (push && location.pathname !== urlForPath(path)) history.pushState(null, '', urlForPath(path))
    } catch (error) {
      history.replaceState(null, '', urlForPath(current.current.path))
      toast.error(message(error))
    } finally {
      if (request === navigation.current) setOpening(false)
    }
  }

  async function create(name: string) {
    const created = await api<FileDocument>('new', { name })
    await open(created.path)
    await refreshFiles()
  }

  async function refreshFiles() {
    try { setFiles(await api<FileEntry[]>('files')) }
    catch (error) { toast.error(message(error)) }
  }

  async function sync() {
    const target = current.current
    const version = revision.current
    try {
      const next = await readFile(target.path)
      if (version !== revision.current || next.content === current.current.content) return
      if (dirty(current.current) || saving.current) {
        if (next.content !== source(current.current)) toast('Updated on disk. Unsaved edits kept.')
        return
      }
      const area = code.current
      replace(buffer(next), area ? [area.selectionStart, area.selectionEnd] : undefined)
      toast('Synced ' + displayName(next.path))
    } catch (error) { toast.error(message(error)) }
  }

  useEffect(() => {
    document.title = displayName(doc.path) + ' · N Studio'
    if (location.pathname !== urlForPath(doc.path)) history.replaceState(null, '', urlForPath(doc.path))
  }, [doc.path])

  const shortcut = useEffectEvent((e: KeyboardEvent) => {
    if (!e.metaKey && !e.ctrlKey) return
    if (e.key.toLowerCase() === 's') {
      e.preventDefault()
      void format().then(() => save(true))
    } else if (e.shiftKey && e.key.toLowerCase() === 'f') {
      e.preventDefault()
      void format(true)
    }
  })
  const navigate = useEffectEvent(() => {
    const path = pathFromSlug(location.pathname.split('/'))
    if (path !== current.current.path) void open(path, undefined, false)
  })
  const syncDisk = useEffectEvent(sync)
  const refresh = useEffectEvent(refreshFiles)
  useEffect(() => {
    const events = new EventSource('/api/events')
    events.onopen = () => void syncDisk()
    events.onmessage = event => {
      const change = JSON.parse(event.data)
      if (change.type === 'files-changed') void refresh()
      if (change.type === 'file-changed' && change.path === current.current.path) void syncDisk()
    }
    const visibility = () => {
      if (document.hidden) autoSave()
      else void syncDisk()
    }
    const pageHide = () => {
      const target = current.current
      if (!dirty(target)) return
      void fetch('/api/save', {
        method: 'POST', keepalive: true, headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ path: target.path, content: source(target), original: target.content }),
      }).catch(() => {})
    }
    window.addEventListener('keydown', shortcut)
    window.addEventListener('popstate', navigate)
    window.addEventListener('pagehide', pageHide)
    document.addEventListener('visibilitychange', visibility)
    return () => {
      events.close()
      verifying.current?.abort()
      formatting.current?.abort()
      window.removeEventListener('keydown', shortcut)
      window.removeEventListener('popstate', navigate)
      window.removeEventListener('pagehide', pageHide)
      document.removeEventListener('visibilitychange', visibility)
    }
  }, [])

  return {
    time, setTime, anti: time === 'backward', gauge, setGauge,
    flip: () => setTime(value => value === 'forward' ? 'static' : value === 'static' ? 'backward' : 'forward'),
    doc, files, opening, checking, diagnostics, code, editor,
    dirty: dirty(doc), readOnly: doc.readonly || opening,
    hasDraft: (path: string) => drafts.current.has(path),
    edit: (body: string, origin: 'input' | 'rotation' = 'input') => {
      const area = code.current
      const before = current.current.body
      if (origin === 'input') setTime('forward')
      replace({ ...current.current, body }, origin === 'rotation' && area
        ? [remap(before, body, area.selectionStart), remap(before, body, area.selectionEnd)]
        : undefined)
      rotated.current = origin === 'rotation'
    },
    blur: () => { void format().then(() => save()) },
    open, create, refreshFiles, format,
  }
}
