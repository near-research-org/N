'use client'

import { useState } from 'react'
import { Check, ChevronDown, LockKeyhole, Plus } from 'lucide-react'
import { Tooltip, TooltipContent, TooltipTrigger } from '@/components/ui/tooltip'
import { Button } from '@/components/ui/button'
import { Breadcrumb, BreadcrumbItem, BreadcrumbList, BreadcrumbSeparator } from '@/components/ui/breadcrumb'
import {
  DropdownMenu, DropdownMenuContent, DropdownMenuItem, DropdownMenuSeparator, DropdownMenuSub,
  DropdownMenuSubContent, DropdownMenuSubTrigger, DropdownMenuTrigger,
} from '@/components/ui/dropdown-menu'
import { Dialog, DialogContent, DialogTitle } from '@/components/ui/dialog'
import { Input } from '@/components/ui/input'
import { ScrollArea } from '@/components/ui/scroll-area'
import { KEYWORDS, type TimeDirection } from '@/lib/language'
import { domainLabel, urlForPath } from '@/lib/paths'
import { DOCK_GLYPHS, SYMBOL_GROUPS } from '@/lib/symbols'
import type { FileDocument, FileEntry } from '@/lib/types'
import { Editor, insert } from './Editor'
import { useStudio } from './useStudio'

type Studio = ReturnType<typeof useStudio>
type Modal = 'new' | 'symbols' | null

function FileNavigation({ studio, onNew }: { studio: Studio; onNew: () => void }) {
  const { files, doc, opening } = studio
  const domain = urlForPath(doc.path).split('/')[1]
  const label = (path: string) => urlForPath(path).split('/').slice(2).join(' / ')
  const domains = [...new Set(files.map(file => file.group))]
  const refresh = (open: boolean) => { if (open) void studio.refreshFiles() }
  const choices = (group: string) => files.filter(item => item.group === group).map(item =>
    <DropdownMenuItem key={item.path} onSelect={() => { if (item.path !== doc.path) void studio.open(item.path) }}>
      <span className="truncate">{label(item.path)}</span>
      {studio.hasDraft(item.path) && ' •'}
      {item.readonly && <LockKeyhole aria-label="Read only" className="size-3 text-muted-foreground" />}
      {item.path === doc.path && <Check className="ml-auto size-3.5" />}
    </DropdownMenuItem>)
  return <Breadcrumb className="min-w-0">
    <BreadcrumbList className="flex-nowrap gap-0.5">
      <BreadcrumbItem className="min-w-0">
        <DropdownMenu onOpenChange={refresh}>
          <DropdownMenuTrigger asChild>
            <Button id="domain" disabled={opening} variant="ghost" className="min-w-0 shrink px-2 font-normal">
              <span className="truncate">{domainLabel(domain)}</span><ChevronDown className="size-3.5" />
            </Button>
          </DropdownMenuTrigger>
          <DropdownMenuContent className="w-48" aria-label="Domains">
            {domains.map(group => <DropdownMenuSub key={group}>
              <DropdownMenuSubTrigger>{domainLabel(group)}</DropdownMenuSubTrigger>
              <DropdownMenuSubContent className="max-h-[70dvh] w-48 overflow-y-auto">
                {choices(group)}
              </DropdownMenuSubContent>
            </DropdownMenuSub>)}
          </DropdownMenuContent>
        </DropdownMenu>
      </BreadcrumbItem>
      <BreadcrumbSeparator />
      <BreadcrumbItem className="min-w-0">
        <DropdownMenu onOpenChange={refresh}>
          <DropdownMenuTrigger asChild>
            <Button id="file" disabled={opening} variant="ghost" className="min-w-0 shrink px-2 text-foreground">
              {studio.dirty && <span aria-label="Unsaved changes" className="size-1.5 shrink-0 rounded-full bg-amber-500" />}
              <span className="truncate">{label(doc.path)}</span><ChevronDown className="size-3.5 text-muted-foreground" />
            </Button>
          </DropdownMenuTrigger>
          <DropdownMenuContent className="w-56" aria-label="Files">
            {choices(domain)}
            <DropdownMenuSeparator />
            <DropdownMenuItem id="new" onSelect={onNew}><Plus /> New Scratch</DropdownMenuItem>
          </DropdownMenuContent>
        </DropdownMenu>
      </BreadcrumbItem>
    </BreadcrumbList>
  </Breadcrumb>
}

const swatches = [
  { id: 0, forward: 'Red', anti: 'Cyan' },
  { id: 1, forward: 'Green', anti: 'Magenta' },
  { id: 2, forward: 'Blue', anti: 'Yellow' },
] as const

const timeModes: ReadonlyArray<{ id: TimeDirection; label: string; glyph: string; tone: string }> = [
  {
    id: 'forward',
    label: 'Direction of time: Forward',
    glyph: '↻',
    tone: 'bg-black text-white hover:bg-black dark:border-white/35',
  },
  {
    id: 'static',
    label: 'Direction of time: Static',
    glyph: '∅',
    tone: 'bg-neutral-500 text-white hover:bg-neutral-500 border-black/15 dark:border-white/25',
  },
  {
    id: 'backward',
    label: 'Direction of time: Backward',
    glyph: '↺',
    tone: 'border-black/20 bg-white text-black hover:bg-white',
  },
]

function MemoryGauge({ studio }: { studio: Studio }) {
  const { time, gauge, setGauge } = studio
  const anti = time === 'backward'
  const frozen = time === 'static'
  return <div className="ml-auto flex shrink-0 items-center" onMouseDown={event => event.preventDefault()}>
    <div role="group" aria-label="Color gauge"
      className="flex items-center rounded-full border bg-popover p-0.5 text-popover-foreground shadow-xs">
      {swatches.map(swatch => {
        const color = anti ? swatch.anti : swatch.forward
        const active = gauge === swatch.id
        return <Tooltip key={swatch.id}>
          <TooltipTrigger asChild>
            <Button type="button" variant="ghost" size="icon-xs" className="rounded-full"
              aria-label={color + ' color gauge'} aria-pressed={active} onClick={() => setGauge(swatch.id)}>
              <span aria-hidden="true"
                style={{ backgroundColor: frozen ? '#888e99' : `var(--base-${color.toLowerCase()})` }}
                className={'size-2.5 rounded-full ' + (active ? 'ring-2 ring-foreground ring-offset-2 ring-offset-popover' : '')} />
            </Button>
          </TooltipTrigger>
          <TooltipContent>{color} color gauge</TooltipContent>
        </Tooltip>
      })}
    </div>
  </div>
}

function TimeRail({ studio }: { studio: Studio }) {
  const { time, setTime } = studio
  return <div role="group" aria-label="Time dynamics"
    onMouseDown={event => event.preventDefault()}
    className="mx-1 flex shrink-0 flex-col items-center gap-1.5 self-center rounded-full border bg-popover p-1 text-popover-foreground shadow-sm sm:mx-3">
    {timeModes.map(mode => {
      const active = time === mode.id
      return <Tooltip key={mode.id}>
        <TooltipTrigger asChild>
          <Button id={`time-${mode.id}`} type="button" size="icon" aria-pressed={active} aria-label={mode.label}
            onClick={() => setTime(mode.id)}
            className={`size-[30px] rounded-full shadow-xs transition-all ${mode.tone} ${active
              ? 'ring-2 ring-foreground ring-offset-2 ring-offset-popover shadow-sm'
              : 'opacity-55 hover:opacity-100'}`}>
            <span aria-hidden="true" className="text-lg leading-none font-normal [font-family:STIXGeneral,serif]">{mode.glyph}</span>
          </Button>
        </TooltipTrigger>
        <TooltipContent side="left">{mode.label}</TooltipContent>
      </Tooltip>
    })}
  </div>
}

function NewScratch({ studio, close }: { studio: Studio; close: () => void }) {
  const [error, setError] = useState('')
  const [creating, setCreating] = useState(false)
  return <form className="grid gap-4" onSubmit={async e => {
    e.preventDefault()
    setCreating(true)
    try {
      await studio.create(String(new FormData(e.currentTarget).get('name')))
      close()
    } catch (err) {
      setError(err instanceof Error ? err.message : String(err))
      setCreating(false)
    }
  }}>
    <DialogTitle>New Scratch</DialogTitle>
    <label htmlFor="newname" className="flex items-center gap-1 font-mono text-xs">Studio/scratch/
      <Input id="newname" name="name" placeholder="MyWave" autoFocus autoComplete="off" spellCheck={false}
        pattern="[A-Za-z][A-Za-z0-9_]{0,63}" maxLength={64} required />.lean
    </label>
    {error && <p className="bad" role="alert">{error}</p>}
    <Button type="submit" disabled={creating}>Create</Button>
  </form>
}

function Symbols({ choose }: { choose: (value: string) => void }) {
  const [query, setQuery] = useState('')
  const q = query.toLowerCase().trim()
  const groups = SYMBOL_GROUPS.map(group => ({
    ...group, items: group.items.filter(item => item.label.includes(q) || item.tags.toLowerCase().includes(q)),
  })).filter(group => group.items.length)
  return <>
    <DialogTitle>Math symbols</DialogTitle>
    <Input autoFocus id="symbol-search" aria-label="Search symbols" type="search" placeholder="Filter (phi, real, arrow, bar…)"
      value={query} onChange={e => setQuery(e.target.value)} autoComplete="off" spellCheck={false} />
    <ScrollArea id="symbol-grid" className="h-[50dvh]" key={q}>
      {groups.length === 0 && <p className="text-muted-foreground">No matching symbols.</p>}
      {groups.map(group => <section key={group.name} className="mb-4 pr-2">
        <h3 className="mb-2 text-xs text-muted-foreground">{group.name}</h3>
        <div className="grid grid-cols-[repeat(auto-fill,minmax(42px,1fr))] gap-1">
          {group.items.map(item => <Button variant="outline" key={item.label} title={item.tags}
            className={'h-10 px-0 font-mono text-lg ' + (group.isVal ? 'val' : 'sym')}
            onClick={() => choose(item.value ?? item.label)}>{item.label}</Button>)}
        </div>
      </section>)}
    </ScrollArea>
  </>
}

function Dock({ studio, more }: { studio: Studio; more: () => void }) {
  return <div id="dock" aria-label="Insert symbols" className="space-y-1 border-t bg-muted/30 py-1.5"
    onMouseDown={e => e.preventDefault()}>
    {[DOCK_GLYPHS, KEYWORDS.filter(k => !['prelude', 'import'].includes(k))].map((row, index) =>
      <div key={index} className="flex gap-1 overflow-x-auto px-2 [scrollbar-width:none]">
        {index === 0 && <Button variant="outline" aria-label="All math symbols" onClick={more}
          disabled={studio.readOnly} className="type font-mono text-base">∑</Button>}
        {row.map((label, i) => <Button key={label} variant="outline" disabled={studio.readOnly}
          className={'min-w-9 font-mono ' + (index ? 'kw text-xs' : i < 8 ? 'val text-base' : 'sym text-base')}
          onClick={() => insert(studio, label === '◌̄' ? '\u0304' : label)}>{label}</Button>)}
      </div>)}
  </div>
}

export function StudioApp({ initialFile, initialFiles }: { initialFile: FileDocument; initialFiles: FileEntry[] }) {
  const studio = useStudio(initialFile, initialFiles)
  const [modal, show] = useState<Modal>(null)
  return <div id="studio" className="flex min-h-0 flex-col">
    <header className="flex h-12 shrink-0 items-center gap-2 border-b px-2 sm:px-4">
      <FileNavigation studio={studio} onNew={() => show('new')} />
      <MemoryGauge studio={studio} />
    </header>
    <main className="flex min-h-0 min-w-0 flex-1">
      <Editor key={studio.doc.path} studio={studio} />
      <TimeRail studio={studio} />
    </main>
    {!studio.readOnly && <Dock studio={studio} more={() => show('symbols')} />}
    <Dialog open={modal !== null} onOpenChange={open => { if (!open) show(null) }}>
      <DialogContent key={modal} aria-describedby={undefined} className="max-h-[90dvh] overflow-y-auto">
        {modal === 'new' && <NewScratch studio={studio} close={() => show(null)} />}
        {modal === 'symbols' && <Symbols choose={value => {
          show(null)
          requestAnimationFrame(() => insert(studio, value))
        }} />}
      </DialogContent>
    </Dialog>
  </div>
}
