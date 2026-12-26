import { useEffect, useLayoutEffect, useMemo, useRef } from 'react'
import { useRouter } from 'next/navigation'
import { Files, TriangleAlert, X } from 'lucide-react'
import { Tabs, TabsList, TabsTrigger, TabsContent } from './ui/tabs'
import { Sidebar, SidebarContent, SidebarTrigger } from './ui/sidebar'
import { HighlightedLine } from './HighlightedLine'
import { SourceEditor } from './SourceEditor'
import { Button } from './ui/button'
import { SourceExplorer, filename } from './SourceExplorer'
import { isDirty, normalize, useSourceTabs, useSourceWorkspace } from './SourceWorkspace'
import { isProgramPath, type ProgramPath } from '@/lib/paths'
import type { Token } from '@/lib/n-lsp'
import type { SourceLine as Line, runAt } from '@/lib/program'

export function SourcePreview({ paths, path, warnings = [], source, editPath, lines, tokens, frame }: {
  paths: ProgramPath[]; path: ProgramPath; warnings?: string[]
  source: string | null; editPath?: string; tokens: Token[][]
  lines: Line[]; frame?: ReturnType<typeof runAt>
}) {
  const router = useRouter()
  const { open, setOpen, buffers, update } = useSourceWorkspace()
  const { files, active, select, close } = useSourceTabs(path)
  const symbols = useMemo(() => new Set(lines.flatMap(line => line.symbol ? [line.symbol] : [])), [lines])
  const current = frame?.phase.line
  const activeFile = useRef<HTMLDivElement>(null)
  const strip = useRef<HTMLDivElement>(null)
  const draft = buffers[path]
  const text = draft?.text ?? normalize(source ?? '')
  const editable = editPath === path && source !== null

  useLayoutEffect(() => {
    if (open) activeFile.current?.scrollIntoView({ block: 'nearest', inline: 'nearest' })
  }, [open, active, files])

  function change(next: string) {
    if (!editable || source === null) return
    update(path, buffer => ({
      original: buffer?.original ?? source, text: next, saving: buffer?.saving,
    }))
  }

  // Keep the local text until the refreshed route confirms the write.
  useEffect(() => {
    if (draft && !isDirty(draft) && draft.original === source) {
      update(path, current => current === draft ? undefined : current)
    }
  }, [draft, source, path, update])

  const label = open ? 'Close source' : 'Show source'
  return (
    <div className={open ? 'source-panel' : 'source-trigger'} onKeyDown={event => {
      if (event.key === 'Escape' && !event.defaultPrevented) {
        event.stopPropagation()
        setOpen(false)
      }
    }}>
      <SidebarTrigger className="source-toggle" type="button" aria-expanded={open} aria-controls="source-preview"
        aria-label={label} title={label} onClick={() => {
          if (!open) router.refresh()
          setOpen(!open)
        }} />
      <Sidebar id="source-preview" hidden={!open} aria-label="Program source" className="w-full bg-background">
        <Tabs value={active} activationMode="manual" className="h-full min-h-0 gap-0"
          onValueChange={file => { if (file === 'explorer' || isProgramPath(file)) select(file) }}>
          <div className="source-tabs">
            <TabsList variant="line" aria-label="N files" onWheel={event => {
              if (strip.current && !event.ctrlKey && !event.deltaX) strip.current.scrollLeft += event.deltaY
            }}>
              <TabsTrigger value="explorer" className="source-explorer-tab"><Files />Explorer</TabsTrigger>
              <div className="source-file-tabs" ref={strip}>
                {files.map(({ path: file }) => (
                  <div key={file} className="source-file-tab" ref={file === active ? activeFile : null}>
                    <TabsTrigger value={file} title={file} aria-label={filename(file)}
                      onKeyDown={event => {
                        if (event.key === 'Delete') { event.preventDefault(); close(file) }
                      }}>
                      <span className="truncate">{filename(file)}</span>
                      {isDirty(buffers[file]) && <span className="file-dirty" data-error={!!buffers[file]?.error} aria-label="Unsaved changes" />}
                    </TabsTrigger>
                    <Button type="button" size="icon-xs" variant="ghost" aria-label={'Close ' + filename(file)}
                      className="close-file" onClick={() => close(file)}><X /></Button>
                  </div>
                ))}
              </div>
            </TabsList>
          </div>
          <TabsContent value="explorer" className="min-h-0 overflow-y-auto">
            <SourceExplorer paths={paths} onOpen={select} />
          </TabsContent>
          {files.map(({ path: file, session }) => (
            <TabsContent key={file} value={file} className="flex min-h-0 flex-col">
              <SidebarContent className="overflow-hidden">
                {draft?.error && <div className="source-notice" role="alert">{draft.error}</div>}
                {!!warnings.length && <details className="source-warnings">
                  <summary><TriangleAlert size={14} />{warnings.length} unknown symbol{warnings.length === 1 ? '' : 's'}</summary>
                  {warnings.map(warning => <div key={warning}>{warning}</div>)}
                </details>}
                {open && editable
                  ? <SourceEditor key={path} session={session} text={text} tokens={draft ? [] : tokens}
                      symbols={symbols} current={current} onChange={change} />
                  : <pre><code>{lines.length ? lines.map((line, index) => (
                    <span key={index}>
                      <span className="source-line" aria-current={index + 1 === current ? 'step' : undefined}>
                        <HighlightedLine text={line.text} symbols={symbols} tokens={tokens[index]} />
                      </span>{index < lines.length - 1 && '\n'}
                    </span>
                  )) : 'Source unavailable'}</code></pre>}
              </SidebarContent>
            </TabsContent>
          ))}
        </Tabs>
      </Sidebar>
    </div>
  )
}
