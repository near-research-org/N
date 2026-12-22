import { useEffect, useEffectEvent, useRef, useState } from 'react'
import { toast } from 'sonner'
import { installPhaseKernel, type ColorGauge, type TimeDirection } from '@/lib/language'
import { loadNPhaseKernel } from '@/lib/n-web'
import { displayName, pathFromSlug, splitPreamble, urlForPath } from '@/lib/paths'
import type { FileDocument, FileEntry, VerifyResult } from '@/lib/types'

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

function snapshot(file: FileDocument) {
  return { ...file, ...splitPreamble(file.content) }
}

export function useStudio(initialFile: FileDocument, initialFiles: FileEntry[]) {
  const [doc, setDoc] = useState(() => snapshot(initialFile))
  const [time, setTime] = useState<TimeDirection>('forward')
  const [gauge, setGauge] = useState<ColorGauge>(0)
  const [files, setFiles] = useState(initialFiles)
  const [opening, setOpening] = useState(false)
  const [check, setCheck] = useState<{ doc: typeof doc; diagnostics: VerifyResult['diagnostics'] }>()
  const navigation = useRef(0)

  // Only verify the file on disk. Rotation, time and gauge are local views.
  useEffect(() => {
    const controller = new AbortController()
    const { signal } = controller
    api<VerifyResult>('verify', { path: doc.path, code: doc.content }, signal)
      .then(result => {
        if (!signal.aborted) setCheck({ doc, diagnostics: result.diagnostics.filter(d => d.severity !== 'info') })
      })
      .catch(error => {
        if (!signal.aborted) setCheck({ doc, diagnostics: [
          { line: 1, col: 0, severity: 'error', message: message(error) },
        ] })
      })
    return () => controller.abort()
  }, [doc])

  async function open(path: string, push = true) {
    const request = ++navigation.current
    setOpening(true)
    try {
      const next = await readFile(path)
      if (request !== navigation.current) return
      setTime('forward')
      setGauge(0)
      setDoc(snapshot(next))
      if (push && location.pathname !== urlForPath(path)) history.pushState(null, '', urlForPath(path))
    } catch (error) {
      if (request !== navigation.current) return
      history.replaceState(null, '', urlForPath(doc.path))
      toast.error(message(error))
    } finally {
      if (request === navigation.current) setOpening(false)
    }
  }

  async function refreshFiles() {
    try { setFiles(await api<FileEntry[]>('files')) }
    catch (error) { toast.error(message(error)) }
  }

  useEffect(() => {
    void loadNPhaseKernel().then(installPhaseKernel).catch(() => {})
  }, [])

  useEffect(() => {
    document.title = displayName(doc.path) + ' · N Studio'
    if (location.pathname !== urlForPath(doc.path)) history.replaceState(null, '', urlForPath(doc.path))
  }, [doc.path])

  const navigate = useEffectEvent(() => {
    const path = pathFromSlug(location.pathname.split('/'))
    if (path !== doc.path || opening) void open(path, false)
  })
  const refresh = useEffectEvent(refreshFiles)
  const syncDisk = useEffectEvent(async (path?: string) => {
    if (path && path !== doc.path) return
    try {
      const next = await readFile(doc.path)
      if (next.content !== doc.content || JSON.stringify(next.axes) !== JSON.stringify(doc.axes)) {
        setDoc(current => current === doc ? snapshot(next) : current)
      }
    } catch (error) { toast.error(message(error)) }
  })
  useEffect(() => {
    const events = new EventSource('/api/events')
    events.onopen = () => void syncDisk()
    events.onmessage = event => {
      const change = JSON.parse(event.data)
      if (change.type === 'files-changed') void refresh()
      if (change.type === 'file-changed') void syncDisk(change.path)
    }
    const visibility = () => { if (!document.hidden) void syncDisk() }
    window.addEventListener('popstate', navigate)
    document.addEventListener('visibilitychange', visibility)
    return () => {
      events.close()
      window.removeEventListener('popstate', navigate)
      document.removeEventListener('visibilitychange', visibility)
    }
  }, [])

  return {
    time, setTime, anti: time === 'backward', gauge, setGauge,
    doc, files, opening, open, refreshFiles, checking: check?.doc !== doc,
    diagnostics: check?.doc === doc ? check.diagnostics : [],
  }
}
