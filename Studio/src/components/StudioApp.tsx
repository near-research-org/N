'use client'

import { Fragment, useState } from 'react'
import { Box, Check, ChevronDown, Code2 } from 'lucide-react'
import { Tooltip, TooltipContent, TooltipTrigger } from '@/components/ui/tooltip'
import { Button } from '@/components/ui/button'
import { Breadcrumb, BreadcrumbItem, BreadcrumbList, BreadcrumbSeparator } from '@/components/ui/breadcrumb'
import {
  DropdownMenu, DropdownMenuContent, DropdownMenuItem, DropdownMenuSub,
  DropdownMenuSubContent, DropdownMenuSubTrigger, DropdownMenuTrigger,
} from '@/components/ui/dropdown-menu'
import type { TimeDirection } from '@/lib/language'
import { advanceUI, stepUI, type UIState } from '@/lib/n-web'
import { domainLabel, urlForPath } from '@/lib/paths'
import type { FileDocument, FileEntry } from '@/lib/types'
import { Editor } from './Editor'
import { Viewport } from './Viewport'
import { useStudio } from './useStudio'

type Studio = ReturnType<typeof useStudio>

interface TreeNode {
  name: string
  children: Map<string, TreeNode>
  file?: FileEntry
}

function buildFileTree(files: FileEntry[]): TreeNode {
  const root: TreeNode = { name: '', children: new Map() }
  for (const file of files) {
    const parts = urlForPath(file.path).split('/').filter(Boolean)
    let node = root
    for (const part of parts) {
      let child = node.children.get(part)
      if (!child) {
        child = { name: part, children: new Map() }
        node.children.set(part, child)
      }
      node = child
    }
    node.file = file
  }
  return root
}

function FileNavigation({ studio }: { studio: Studio }) {
  const { files, doc, opening } = studio
  const tree = buildFileTree(files)
  const segments = urlForPath(doc.path).split('/').filter(Boolean)
  const refresh = (open: boolean) => { if (open) void studio.refreshFiles() }
  const labelFor = (name: string, depth: number) => (depth === 0 ? domainLabel(name) : name)

  function renderNodes(parent: TreeNode, depth: number) {
    return [...parent.children.values()].map(node => {
      if (node.file && node.children.size === 0) {
        const item = node.file
        return <DropdownMenuItem key={item.path} onSelect={() => { if (item.path !== doc.path) void studio.open(item.path) }}>
          <span className="truncate">{labelFor(node.name, depth)}</span>
          {item.path === doc.path && <Check className="ml-auto size-3.5" />}
        </DropdownMenuItem>
      }
      return <DropdownMenuSub key={node.name}>
        <DropdownMenuSubTrigger>{labelFor(node.name, depth)}</DropdownMenuSubTrigger>
        <DropdownMenuSubContent className="max-h-[70dvh] w-48 overflow-y-auto">
          {renderNodes(node, depth + 1)}
        </DropdownMenuSubContent>
      </DropdownMenuSub>
    })
  }

  let cursor: TreeNode = tree
  const levels = segments.map((seg, depth) => {
    const parent = cursor
    cursor = cursor.children.get(seg) ?? { name: seg, children: new Map() }
    return { seg, depth, parent }
  })

  return <Breadcrumb className="min-w-0">
    <BreadcrumbList className="flex-nowrap gap-0.5">
      {levels.map(({ seg, depth, parent }) => {
        const isFirst = depth === 0
        const isLast = depth === levels.length - 1
        return <Fragment key={`${depth}-${seg}`}>
          {!isFirst && <BreadcrumbSeparator />}
          <BreadcrumbItem className="min-w-0">
            <DropdownMenu onOpenChange={refresh}>
              <DropdownMenuTrigger asChild>
                <Button
                  id={isFirst ? 'domain' : isLast ? 'file' : undefined}
                  disabled={opening}
                  variant="ghost"
                  className={`min-w-0 shrink px-2 ${isLast ? 'text-foreground' : 'font-normal'}`}
                >
                  <span className="truncate">{labelFor(seg, depth)}</span>
                  <ChevronDown className={`size-3.5 ${isLast ? 'text-muted-foreground' : ''}`} />
                </Button>
              </DropdownMenuTrigger>
              <DropdownMenuContent className={isLast ? 'w-56' : 'w-48'} aria-label={isFirst ? 'Domains' : isLast ? 'Files' : seg}>
                {renderNodes(parent, depth)}
              </DropdownMenuContent>
            </DropdownMenu>
          </BreadcrumbItem>
        </Fragment>
      })}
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

export function StudioApp({ initialFile, initialFiles }: { initialFile: FileDocument; initialFiles: FileEntry[] }) {
  const studio = useStudio(initialFile, initialFiles)
  const [view, setView] = useState<'code' | 'viewport'>('code')
  const [uiState, setUiState] = useState<UIState>('mounted')
  const showingViewport = view === 'viewport'
  function toggleView() {
    stepUI('update')
    const committed = stepUI('commit')
    setUiState(advanceUI(committed, 1))
    setView(v => (v === 'code' ? 'viewport' : 'code'))
  }
  return <div id="studio" data-view={view} data-ui-state={uiState} data-runtime-state={studio.runtimeState} className="flex min-h-0 flex-col">
    <header className="flex h-12 shrink-0 items-center gap-2 border-b px-2 sm:px-4">
      <FileNavigation studio={studio} />
      <MemoryGauge studio={studio} />
      <Tooltip>
        <TooltipTrigger asChild>
          <Button
            type="button"
            variant={showingViewport ? 'secondary' : 'ghost'}
            size="icon-xs"
            aria-label={showingViewport ? 'Switch to source view' : 'Switch to 3D viewport'}
            aria-pressed={showingViewport}
            onClick={toggleView}
          >
            {showingViewport ? <Code2 className="size-3.5" /> : <Box className="size-3.5" />}
          </Button>
        </TooltipTrigger>
        <TooltipContent>{showingViewport ? 'Source view' : '3D viewport'}</TooltipContent>
      </Tooltip>
    </header>
    <main className="flex min-h-0 min-w-0 flex-1">
      {showingViewport ? (
        <Viewport
          key={studio.doc.path}
          docPath={studio.doc.path}
          time={studio.time}
          gauge={studio.gauge}
        />
      ) : (
        <Editor key={studio.doc.path} studio={studio} />
      )}
      <TimeRail studio={studio} />
    </main>
  </div>
}
