'use client'

import { useCallback, useEffect, useRef, useState } from 'react'
import {
  ChevronDown,
  ChevronLeft,
  ChevronRight,
  FastForward,
  Pause,
  Play,
  Rewind,
  RotateCcw,
  SkipBack,
  SkipForward,
  Trash2,
  X,
} from 'lucide-react'
import { Button } from '@/components/ui/button'
import { computeArm64Snapshot, extractLiveQBytes } from '@/lib/assembly'
import {
  CONSTRUCT_BY_ID,
  CONSTRUCTS,
  DEFAULT_CONSTRUCT_ID,
  type ConstructEntry,
  type ConstructFolder,
} from '@/lib/constructs'
import { ELEMENT_NAMES } from '@/lib/elements'
import { COMPOSITE_NAMES } from '@/lib/fermion'
import { HADRON_NAMES } from '@/lib/hadrons'
import {
  colorToPol,
  createParticle,
  POINT_COLORS,
  PointSandbox,
  polAtPhase,
  polToNamedColor,
  stepLatticeDiscrete,
  type AnchorPos,
  type CompositeClusterInfo,
  type Evolution,
  type LatticeAxis,
  type LatticeCoord,
  type LatticeParticle,
  type PointColor,
  type Vec3T,
} from './PointSandbox'

const PHYSICS_SPIN_SYMBOLS = ['g', 'γ', 'W', 'Z'] as const
const PHYSICS_SPIN_NAMES = ['Gluon', 'Photon', 'W Boson', 'Z Boson'] as const
const QUBIT_SPIN_SYMBOLS = ['1', '↓', '0', '↑'] as const
const QUBIT_SPIN_NAMES = ['Qubit · One', 'Qubit · Falling', 'Qubit · Zero', 'Qubit · Rising'] as const

const COLOR_LOOKUP = new Map(POINT_COLORS.map(c => [c.id, c]))

/**
 * Direction strictly follows from color: vel === pol.
 * - Red [1,0,0] = +x      ↔ Cyan [-1,0,0] = -x
 * - Green [0,1,0] = +y    ↔ Magenta [0,-1,0] = -y
 * - Blue [0,0,1] = +z     ↔ Yellow [0,0,-1] = -z
 * - White [1,1,1] = +xyz  ↔ Black [-1,-1,-1] = -xyz
 * - Gray [0,0,0] = Static ∅
 */
function applyColorDirection(p: LatticeParticle, color: PointColor): LatticeParticle {
  const isQubit = p.computeKind === 'qubit'

  if (color === 'gray') {
    const curNamed = polToNamedColor(p.pol) ?? p.lastChromatic
    const lastChromatic: Exclude<PointColor, 'gray'> = curNamed === 'gray' ? p.lastChromatic : curNamed
    const gray: Vec3T = [0, 0, 0]
    return {
      ...p,
      evolution: 'static',
      vel: gray,
      pol: gray,
      basePol: gray,
      phase: isQubit ? 1 : 0,
      lastChromatic,
      spinSymbols: undefined,
      symbol: isQubit ? '-' : 'H',
      name: isQubit ? 'Qubit · Neutral' : 'Higgs Boson',
    }
  }

  const pol = colorToPol(color)
  const evolution: Evolution =
    color === 'red' || color === 'green' || color === 'blue' || color === 'white' ? 'forward' : 'backward'
  const axis: LatticeAxis = pol[0] !== 0 ? 'x' : pol[1] !== 0 ? 'y' : 'z'

  let baseColor: PointColor
  let nextPhase: number

  if (color === 'green') {
    baseColor = 'green'
    nextPhase = 0
  } else if (color === 'blue') {
    baseColor = 'red'
    nextPhase = 2
  } else if (color === 'white') {
    baseColor = 'red'
    nextPhase = 1
  } else if (color === 'black') {
    baseColor = 'red'
    nextPhase = 3
  } else if (color === 'magenta') {
    baseColor = 'magenta'
    nextPhase = 0
  } else if (color === 'yellow') {
    baseColor = 'cyan'
    nextPhase = 2
  } else if (color === 'cyan') {
    baseColor = 'cyan'
    nextPhase = 0
  } else {
    baseColor = 'red'
    nextPhase = 0
  }

  const spinSymbols = isQubit ? QUBIT_SPIN_SYMBOLS : PHYSICS_SPIN_SYMBOLS
  const names = isQubit ? QUBIT_SPIN_NAMES : PHYSICS_SPIN_NAMES

  return {
    ...p,
    evolution,
    axis,
    vel: [...pol] as Vec3T,
    pol: [...pol] as Vec3T,
    basePol: colorToPol(baseColor),
    phase: nextPhase,
    lastChromatic: color,
    spinSymbols,
    symbol: spinSymbols[nextPhase],
    name: names[nextPhase],
  }
}

const COLOR_DIRECTION_GRID: ReadonlyArray<{
  color: PointColor
  label: string
  aria: string
}> = [
  { color: 'white', label: '⬈ +xyz', aria: 'White (+x +y +z)' },
  { color: 'green', label: '↑ +y', aria: 'Green (Up +y)' },
  { color: 'blue', label: '↗ +z', aria: 'Blue (+z)' },
  { color: 'cyan', label: '← -x', aria: 'Cyan (Left -x)' },
  { color: 'gray', label: '∅', aria: 'Gray (Static)' },
  { color: 'red', label: '→ +x', aria: 'Red (Right +x)' },
  { color: 'yellow', label: '↙ -z', aria: 'Yellow (-z)' },
  { color: 'magenta', label: '↓ -y', aria: 'Magenta (Down -y)' },
  { color: 'black', label: '⬋ -xyz', aria: 'Black (-x -y -z)' },
]

function ColorDirectionPad({
  activeColor,
  onSelect,
}: {
  activeColor: PointColor | null
  onSelect: (color: PointColor) => void
}) {
  return (
    <div role="group" aria-label="Color and direction" className="grid grid-cols-3 gap-1">
      {COLOR_DIRECTION_GRID.map(cell => {
        const meta = COLOR_LOOKUP.get(cell.color)!
        const active = activeColor === cell.color
        return (
          <Button
            key={cell.color}
            type="button"
            variant={active ? 'secondary' : 'ghost'}
            size="xs"
            aria-label={cell.aria}
            aria-pressed={active}
            onClick={() => onSelect(cell.color)}
            className={`h-7 justify-center gap-1 rounded-lg px-1 font-mono text-[10px] transition-all ${
              active ? 'font-semibold ring-1 ring-foreground/45 shadow-xs' : 'opacity-75 hover:opacity-100'
            }`}
          >
            <span
              aria-hidden="true"
              style={{ backgroundColor: meta.hex }}
              className="size-2.5 shrink-0 rounded-full border border-foreground/25"
            />
            <span>{cell.label}</span>
          </Button>
        )
      })}
    </div>
  )
}

interface SimSnapshot {
  particles: LatticeParticle[]
  flashes: Array<{ ix: number; iy: number; iz: number; rgb: [number, number, number] }>
}

interface SimTimeline {
  frames: SimSnapshot[]
  index: number
}

const ALL_COMPOSITE_NAMES: Record<string, string> = {
  ...COMPOSITE_NAMES,
  ...HADRON_NAMES,
  ...ELEMENT_NAMES,
}

const CONSTRUCT_STORAGE_KEY = 'n-studio-construct'

interface ExecResult {
  ok: boolean
  arch?: string
  mode?: string
  byteCount?: number
  bytesHex?: string
  disasm?: string[]
  stdout?: string
  stderr?: string
  exitCode?: number
  durationMs?: number
  error?: string
}

const FOLDERS: ReadonlyArray<{ id: ConstructFolder; label: string }> = [
  { id: 'physics', label: 'Physics' },
  { id: 'compute', label: 'Compute' },
  { id: 'assembly', label: 'Assembly' },
]

function timelineForConstruct(id: string): SimTimeline {
  if (id === 'empty') return { frames: [{ particles: [], flashes: [] }], index: 0 }
  const entry = CONSTRUCT_BY_ID.get(id) ?? CONSTRUCT_BY_ID.get(DEFAULT_CONSTRUCT_ID)!
  return { frames: [{ particles: entry.create(), flashes: [] }], index: 0 }
}

function zoomForConstruct(id: string): number {
  if (id === 'empty') return 6.8
  return CONSTRUCT_BY_ID.get(id)?.zoom ?? 6.8
}

export function StudioApp() {
  const [constructId, setConstructId] = useState<string>(DEFAULT_CONSTRUCT_ID)
  const [pickerOpen, setPickerOpen] = useState(false)
  const [pickerFolder, setPickerFolder] = useState<ConstructFolder>('physics')
  const [timeline, setTimeline] = useState<SimTimeline>(() => timelineForConstruct(DEFAULT_CONSTRUCT_ID))
  const nextIdRef = useRef<number>(1000)
  const [selectedId, setSelectedId] = useState<number | null>(null)
  const [selectedCluster, setSelectedCluster] = useState<CompositeClusterInfo | null>(null)
  const [anchor, setAnchor] = useState<AnchorPos | null>(null)
  const [dragging, setDragging] = useState(false)
  const [playbackRate, setPlaybackRate] = useState<number>(0)
  const [asmStep, setAsmStep] = useState<number>(0)
  const [execPending, setExecPending] = useState(false)
  const [execResult, setExecResult] = useState<ExecResult | null>(null)
  const [showDisasm, setShowDisasm] = useState(false)

  // Restore last selected single construct across refreshes (fresh default: Higgs)
  useEffect(() => {
    try {
      const raw = window.localStorage.getItem(CONSTRUCT_STORAGE_KEY)
      if (raw === 'empty' || (raw && CONSTRUCT_BY_ID.has(raw))) {
        setConstructId(raw)
        const entry = CONSTRUCT_BY_ID.get(raw)
        if (entry) setPickerFolder(entry.folder)
        setTimeline(timelineForConstruct(raw))
      }
    } catch {
      // ignore storage errors
    }
  }, [])

  const activeConstruct = CONSTRUCT_BY_ID.get(constructId) ?? null
  const currentFrame = timeline.frames[timeline.index] ?? timeline.frames[0]
  const particles = currentFrame.particles
  const flashes = currentFrame.flashes
  const execMode = activeConstruct?.executable ?? null
  const isArm64Program = execMode !== null
  const liveBytesRes = isArm64Program ? extractLiveQBytes(particles) : null
  const arm64Snap =
    execMode && liveBytesRes?.ok
      ? computeArm64Snapshot(liveBytesRes.bytes, execMode, asmStep)
      : null

  const particlesRef = useRef(particles)
  particlesRef.current = particles
  const execModeRef = useRef<'syscall' | 'binary' | null>(execMode)
  execModeRef.current = execMode
  const execFiredStepRef = useRef<number>(-1)

  const selected = selectedId !== null ? particles.find(p => p.id === selectedId) ?? null : null
  const selectedColorNow = selected ? polToNamedColor(selected.pol) : null
  const selectedClusterColorNow = selectedCluster ? polToNamedColor(selectedCluster.pol) : null
  const selectedDisplaySymbol = selected
    ? selected.spinSymbols
      ? selected.spinSymbols[
          ((selected.phase % selected.spinSymbols.length) + selected.spinSymbols.length) % selected.spinSymbols.length
        ]
      : selected.symbol
    : undefined
  const selectedDisplayName = selected
    ? selected.spinSymbols
      ? (selected.computeKind === 'qubit' ? QUBIT_SPIN_NAMES : PHYSICS_SPIN_NAMES)[
          ((selected.phase % 4) + 4) % 4
        ]
      : selected.name
    : undefined

  const mutateCurrent = useCallback((fn: (prev: LatticeParticle[]) => LatticeParticle[]) => {
    setTimeline(tl => {
      const base = tl.frames.slice(0, tl.index + 1)
      const cur = base[base.length - 1]
      base[base.length - 1] = { particles: fn(cur.particles), flashes: [] }
      return { frames: base, index: base.length - 1 }
    })
  }, [])

  const triggerArm64Exec = useCallback(async (mode: 'syscall' | 'binary') => {
    const extracted = extractLiveQBytes(particlesRef.current)
    if (!extracted.ok) {
      setExecResult({ ok: false, error: extracted.error })
      return
    }
    setExecPending(true)
    try {
      const res = await fetch('/api/exec', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ bytes: extracted.bytes, mode }),
      })
      const data = (await res.json()) as ExecResult
      setExecResult(data)
    } catch (err: unknown) {
      setExecResult({ ok: false, error: err instanceof Error ? err.message : String(err) })
    } finally {
      setExecPending(false)
    }
  }, [])

  const advanceTick = useCallback(
    (delta: 1 | -1) => {
      const mode = execModeRef.current
      if (mode) {
        const maxSteps = mode === 'syscall' ? 6 : 8
        setAsmStep(cur => {
          const next = Math.max(0, Math.min(maxSteps, cur + delta))
          if (next === 0 || next >= maxSteps) {
            setPlaybackRate(0)
          }
          if (next < 5) {
            execFiredStepRef.current = -1
            setExecResult(null)
          } else if (next >= 5 && execFiredStepRef.current < 5) {
            execFiredStepRef.current = 5
            void triggerArm64Exec(mode)
          }
          return next
        })
        return
      }
      setTimeline(tl => {
        if (delta < 0) {
          if (tl.index <= 0) {
            setPlaybackRate(0)
            return tl
          }
          return { ...tl, index: tl.index - 1 }
        }
        if (tl.index + 1 < tl.frames.length) {
          return { ...tl, index: tl.index + 1 }
        }
        const cur = tl.frames[tl.index]
        const { next, flashes: nextFlashes } = stepLatticeDiscrete(cur.particles)
        const nextFrames = [...tl.frames, { particles: next, flashes: nextFlashes }]
        if (nextFrames.length > 500) nextFrames.shift()
        return { frames: nextFrames, index: nextFrames.length - 1 }
      })
    },
    [triggerArm64Exec],
  )

  const handleClickParticle = useCallback((id: number, nextAnchor: AnchorPos) => {
    setPlaybackRate(0)
    setSelectedCluster(null)
    setSelectedId(cur => (cur === id ? null : id))
    setAnchor(nextAnchor)
  }, [])

  const handleClickComposite = useCallback((info: CompositeClusterInfo, nextAnchor: AnchorPos) => {
    setPlaybackRate(0)
    setSelectedId(null)
    setSelectedCluster(cur => (cur?.id === info.id ? null : info))
    setAnchor(nextAnchor)
  }, [])

  const handleClickEmptySite = useCallback(
    (coord: LatticeCoord, nextAnchor: AnchorPos) => {
      setPlaybackRate(0)
      setSelectedCluster(null)
      const id = nextIdRef.current++
      const base = createParticle(id, coord.ix, coord.iy, coord.iz, 'red')
      const fresh = applyColorDirection(
        pickerFolder === 'compute' ? { ...base, computeKind: 'qubit' } : base,
        'red',
      )
      mutateCurrent(prev => [...prev, fresh])
      setSelectedId(id)
      setAnchor(nextAnchor)
    },
    [mutateCurrent, pickerFolder],
  )

  const handleClearSelection = useCallback(() => {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPickerOpen(false)
  }, [])

  function removeSelected() {
    if (selectedCluster) {
      const ids = new Set(selectedCluster.memberIds)
      mutateCurrent(prev => prev.filter(p => !ids.has(p.id)))
      setSelectedCluster(null)
      setAnchor(null)
      return
    }
    if (!selected) return
    const targetId = selected.id
    mutateCurrent(prev => prev.filter(p => p.id !== targetId))
    setSelectedId(null)
    setAnchor(null)
  }

  function selectColorDirection(color: PointColor) {
    if (selectedCluster) {
      const ids = new Set(selectedCluster.memberIds)
      const pol = colorToPol(color)
      const evolution: Evolution =
        color === 'gray'
          ? 'static'
          : color === 'red' || color === 'green' || color === 'blue' || color === 'white'
            ? 'forward'
            : 'backward'
      const axis: LatticeAxis = pol[0] !== 0 ? 'x' : pol[1] !== 0 ? 'y' : 'z'
      mutateCurrent(prev => prev.map(p => (ids.has(p.id) ? applyColorDirection(p, color) : p)))
      setSelectedCluster(c => (c ? { ...c, pol, vel: [...pol] as Vec3T, evolution, axis } : null))
      return
    }
    if (!selected) return
    const targetId = selected.id
    mutateCurrent(prev => prev.map(p => (p.id === targetId ? applyColorDirection(p, color) : p)))
  }

  function togglePlay() {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPickerOpen(false)
    if (execMode && playbackRate === 0) {
      const maxSteps = execMode === 'syscall' ? 6 : 8
      if (asmStep >= maxSteps) {
        execFiredStepRef.current = -1
        setExecResult(null)
        setAsmStep(0)
      }
    }
    setPlaybackRate(r => (r === 0 ? 1 : 0))
  }

  function rewind() {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPlaybackRate(r => (r >= 0 ? -1 : r === -1 ? -2 : r === -2 ? -4 : -1))
  }

  function fastForward() {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPlaybackRate(r => (r <= 0 ? 2 : r === 1 ? 2 : r === 2 ? 4 : 1))
  }

  function step(delta: 1 | -1) {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPlaybackRate(0)
    advanceTick(delta)
  }

  function resetTime() {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPlaybackRate(0)
    setAsmStep(0)
    execFiredStepRef.current = -1
    setExecResult(null)
    setShowDisasm(false)
    setTimeline(tl => ({ ...tl, index: 0 }))
  }

  function selectConstruct(next: string) {
    setSelectedId(null)
    setSelectedCluster(null)
    setAnchor(null)
    setPickerOpen(false)
    setPlaybackRate(0)
    setAsmStep(0)
    execFiredStepRef.current = -1
    setExecResult(null)
    setShowDisasm(false)
    setConstructId(next)
    const entry = CONSTRUCT_BY_ID.get(next)
    if (entry) setPickerFolder(entry.folder)
    setTimeline(timelineForConstruct(next))
    try {
      window.localStorage.setItem(CONSTRUCT_STORAGE_KEY, next)
    } catch {
      // ignore storage errors
    }
  }

  function stepConstruct(delta: -1 | 1) {
    const idx = CONSTRUCTS.findIndex(c => c.id === constructId)
    const nextIdx =
      idx === -1
        ? (delta > 0 ? 0 : CONSTRUCTS.length - 1)
        : (idx + delta + CONSTRUCTS.length) % CONSTRUCTS.length
    selectConstruct(CONSTRUCTS[nextIdx].id)
  }

  function nudgeSelectedQByte(delta: -1 | 1) {
    if (!selectedCluster || selectedCluster.rank !== 8) return
    const sortedIds = [...selectedCluster.memberIds].sort((a, b) => a - b)
    const byId = new Map(particles.map(p => [p.id, p]))
    let curVal = 0
    for (const id of sortedIds) {
      const p = byId.get(id)
      if (!p) return
      const sym = p.spinSymbols
        ? p.spinSymbols[((p.phase % p.spinSymbols.length) + p.spinSymbols.length) % p.spinSymbols.length]
        : p.symbol
      curVal = (curVal << 1) | (sym === '1' ? 1 : 0)
    }
    const nextVal = (curVal + delta + 256) & 0xff
    const bitById = new Map<number, 0 | 1>()
    for (let i = 0; i < 8; i++) {
      bitById.set(sortedIds[i], ((nextVal >> (7 - i)) & 1) as 0 | 1)
    }
    mutateCurrent(prev =>
      prev.map(p => {
        const bit = bitById.get(p.id)
        if (bit === undefined) return p
        const nextPhase = bit === 1 ? 0 : 2
        const nextPol = polAtPhase(p.basePol, p.evolution, nextPhase)
        const named = polToNamedColor(nextPol)
        return {
          ...p,
          phase: nextPhase,
          pol: nextPol,
          lastChromatic: named && named !== 'gray' ? named : p.lastChromatic,
        }
      }),
    )
    const hex = nextVal.toString(16).toUpperCase().padStart(2, '0')
    const symbol = nextVal >= 0x21 && nextVal <= 0x7e ? String.fromCharCode(nextVal) : hex
    setSelectedCluster(c =>
      c
        ? {
            ...c,
            symbol,
            displayName: `QByte 0x${hex}`,
            memberSymbols: [hex[0], hex[1]],
          }
        : null,
    )
    if (isArm64Program) {
      setAsmStep(0)
      execFiredStepRef.current = -1
      setExecResult(null)
    }
  }

  let popoverStyle: React.CSSProperties | undefined
  const activePopover = selected || selectedCluster
  if (activePopover && anchor && !dragging) {
    const popW = 246
    const popH = selectedCluster ? 168 : 150
    const pad = 12
    const left = Math.max(pad, Math.min(anchor.width - popW - pad, anchor.x - popW / 2))
    const preferAbove = anchor.y - 52 - popH >= pad
    const top = preferAbove
      ? anchor.y - 46 - popH
      : Math.min(anchor.height - popH - 80, anchor.y + 42)
    popoverStyle = { left, top, width: popW }
  }

  const rateLabel = playbackRate === 0 ? null : `${playbackRate}×`

  return (
    <div id="studio" data-view="sandbox" className="relative flex min-h-0 flex-1 flex-col overflow-hidden">
      <div className="relative min-h-0 min-w-0 flex-1 overflow-hidden select-none">
        <PointSandbox
          particles={particles}
          flashes={flashes}
          selectedId={selectedId}
          selectedClusterId={selectedCluster?.id ?? null}
          activeClusterId={arm64Snap?.activeClusterId ?? null}
          initialZoom={zoomForConstruct(constructId)}
          cameraKey={constructId}
          playbackRate={playbackRate}
          onAdvanceTick={advanceTick}
          onClickParticle={handleClickParticle}
          onClickComposite={handleClickComposite}
          onClickEmptySite={handleClickEmptySite}
          onClearSelection={handleClearSelection}
          onUpdateAnchor={setAnchor}
          onDragState={setDragging}
        />

        {/* Single-construct top-left stepper & dropdown picker */}
        <div
          onPointerDown={e => e.stopPropagation()}
          onMouseDown={e => e.preventDefault()}
          className="pointer-events-auto absolute top-3 left-3 z-20 flex flex-col items-start gap-1.5"
        >
          <div className="flex items-center gap-0.5 rounded-full border bg-popover/90 px-1 py-1 text-popover-foreground shadow-xs backdrop-blur-md">
            <Button
              type="button"
              variant="ghost"
              size="icon-xs"
              aria-label="Previous construct"
              onClick={() => stepConstruct(-1)}
              className="size-6 rounded-full text-muted-foreground hover:text-foreground"
            >
              <ChevronLeft className="size-3.5" />
            </Button>
            <Button
              type="button"
              variant="ghost"
              size="xs"
              aria-expanded={pickerOpen}
              onClick={() => setPickerOpen(v => !v)}
              className="h-6 gap-1.5 rounded-full px-2.5 text-xs font-medium"
            >
              <span>{activeConstruct ? activeConstruct.label : 'Empty Lattice'}</span>
              {activeConstruct && (
                <span className="font-mono text-[11px] text-muted-foreground">{activeConstruct.symbol}</span>
              )}
              <ChevronDown className={`size-3 text-muted-foreground transition-transform ${pickerOpen ? 'rotate-180' : ''}`} />
            </Button>
            <Button
              type="button"
              variant="ghost"
              size="icon-xs"
              aria-label="Next construct"
              onClick={() => stepConstruct(1)}
              className="size-6 rounded-full text-muted-foreground hover:text-foreground"
            >
              <ChevronRight className="size-3.5" />
            </Button>
            {particles.length > 0 && (
              <Button
                type="button"
                variant="ghost"
                size="xs"
                onClick={() => selectConstruct('empty')}
                className="h-6 rounded-full px-2 text-xs text-muted-foreground hover:text-foreground"
              >
                Clear
              </Button>
            )}
          </div>

          {pickerOpen && (
            <div className="w-[min(90vw,310px)] rounded-2xl border bg-popover/95 p-2.5 text-popover-foreground shadow-lg backdrop-blur-md">
              <div className="mb-2 flex items-center gap-1 rounded-full bg-muted/60 p-0.5">
                {FOLDERS.map(f => (
                  <Button
                    key={f.id}
                    type="button"
                    variant={pickerFolder === f.id ? 'secondary' : 'ghost'}
                    size="xs"
                    onClick={() => setPickerFolder(f.id)}
                    className="h-6 flex-1 rounded-full text-xs font-medium"
                  >
                    {f.label}
                  </Button>
                ))}
              </div>
              <div className="flex max-h-[55vh] flex-col gap-2.5 overflow-y-auto pr-0.5">
                {(() => {
                  const entries = CONSTRUCTS.filter(c => c.folder === pickerFolder)
                  const groups = new Map<string, ConstructEntry[]>()
                  for (const e of entries) {
                    const list = groups.get(e.group)
                    if (list) list.push(e)
                    else groups.set(e.group, [e])
                  }
                  return [...groups.entries()].map(([groupName, list]) => (
                    <div key={groupName} className="flex flex-col gap-1">
                      <span className="px-1 text-[10px] font-medium tracking-wide text-muted-foreground uppercase">
                        {groupName}
                      </span>
                      <div className="flex flex-wrap gap-1">
                        {list.map(item => (
                          <Button
                            key={item.id}
                            type="button"
                            variant={constructId === item.id ? 'secondary' : 'ghost'}
                            size="xs"
                            onClick={() => selectConstruct(item.id)}
                            className="h-7 gap-1.5 rounded-full border border-transparent px-2.5 text-xs data-[active=true]:border-border"
                            data-active={constructId === item.id}
                          >
                            <span>{item.label}</span>
                            <span className="font-mono text-[10px] text-muted-foreground">{item.symbol}</span>
                          </Button>
                        ))}
                      </div>
                    </div>
                  ))
                })()}
              </div>
            </div>
          )}
        </div>

        {/* Composite inspector popover — opens when tapping any composite center */}
        {selectedCluster && popoverStyle && (
          <div
            role="dialog"
            aria-label="Composite controls"
            style={popoverStyle}
            onPointerDown={e => e.stopPropagation()}
            onMouseDown={e => e.preventDefault()}
            className="pointer-events-auto absolute z-20 flex flex-col gap-2 rounded-2xl border bg-popover/95 p-2.5 text-popover-foreground shadow-lg backdrop-blur-md"
          >
            <div className="flex items-center justify-between gap-2 px-0.5 text-xs">
              <div className="flex items-baseline gap-1.5">
                <span className="font-semibold text-foreground">
                  {selectedCluster.displayName ||
                    (selectedCluster.symbol && ALL_COMPOSITE_NAMES[selectedCluster.symbol]) ||
                    `Rank ${selectedCluster.rank}`}
                </span>
                {selectedCluster.symbol && (
                  <span className="font-mono text-muted-foreground">{selectedCluster.symbol}</span>
                )}
              </div>
              <div className="flex items-center gap-1">
                <span className="font-mono text-[11px] text-muted-foreground">
                  {selectedCluster.memberSymbols.join(' + ')}
                </span>
                <Button
                  type="button"
                  variant="ghost"
                  size="icon-xs"
                  aria-label="Remove composite"
                  onClick={removeSelected}
                  className="size-6 rounded-full text-muted-foreground hover:text-destructive"
                >
                  <Trash2 className="size-3.5" />
                </Button>
              </div>
            </div>

            {selectedCluster.rank === 8 && selectedCluster.displayName?.startsWith('QByte') && (
              <div className="flex items-center justify-between gap-1.5 rounded-xl bg-muted/60 px-2 py-1 text-xs">
                <span className="text-[11px] text-muted-foreground">Byte</span>
                <div className="flex items-center gap-1">
                  <Button
                    type="button"
                    variant="ghost"
                    size="xs"
                    onClick={() => nudgeSelectedQByte(-1)}
                    className="h-6 w-6 rounded-full p-0 font-mono text-xs"
                  >
                    −
                  </Button>
                  <Button
                    type="button"
                    variant="ghost"
                    size="xs"
                    onClick={() => nudgeSelectedQByte(1)}
                    className="h-6 w-6 rounded-full p-0 font-mono text-xs"
                  >
                    +
                  </Button>
                </div>
              </div>
            )}

            <ColorDirectionPad activeColor={selectedClusterColorNow} onSelect={selectColorDirection} />
          </div>
        )}

        {/* Single-particle inspector popover */}
        {selected && popoverStyle && (
          <div
            role="dialog"
            aria-label="Particle controls"
            style={popoverStyle}
            onPointerDown={e => e.stopPropagation()}
            onMouseDown={e => e.preventDefault()}
            className="pointer-events-auto absolute z-20 flex flex-col gap-2 rounded-2xl border bg-popover/95 p-2.5 text-popover-foreground shadow-lg backdrop-blur-md"
          >
            <div className="flex items-center justify-between gap-2 px-0.5 text-xs">
              <div className="flex items-baseline gap-1.5">
                <span className="font-semibold text-foreground">{selectedDisplayName || 'Point'}</span>
                {selectedDisplaySymbol && (
                  <span className="font-mono text-muted-foreground">{selectedDisplaySymbol}</span>
                )}
              </div>
              <Button
                type="button"
                variant="ghost"
                size="icon-xs"
                aria-label="Remove particle"
                onClick={removeSelected}
                className="size-6 rounded-full text-muted-foreground hover:text-destructive"
              >
                <Trash2 className="size-3.5" />
              </Button>
            </div>

            <ColorDirectionPad activeColor={selectedColorNow} onSelect={selectColorDirection} />
          </div>
        )}

        {isArm64Program && (asmStep > 0 || execPending || execResult) && (
          <div
            onPointerDown={e => e.stopPropagation()}
            onMouseDown={e => e.preventDefault()}
            className="pointer-events-auto absolute bottom-18 left-1/2 z-20 w-[min(92vw,372px)] -translate-x-1/2 rounded-2xl border bg-popover/95 p-3 text-popover-foreground shadow-lg backdrop-blur-md"
          >
            <div className="flex items-center justify-between gap-2 text-xs">
              <div className="flex items-center gap-2 font-mono">
                <span className="font-semibold text-emerald-500">
                  {arm64Snap ? `${arm64Snap.pcHex} · ${arm64Snap.insnText}` : 'arm64'}
                </span>
              </div>
              <div className="flex items-center gap-1">
                {execResult?.disasm && execResult.disasm.length > 0 && (
                  <Button
                    type="button"
                    variant="ghost"
                    size="xs"
                    onClick={() => setShowDisasm(v => !v)}
                    className="h-5 rounded-full px-2 text-[11px] text-muted-foreground"
                  >
                    {showDisasm ? 'Hide asm' : 'Asm'}
                  </Button>
                )}
                <Button
                  type="button"
                  variant="ghost"
                  size="icon-xs"
                  aria-label="Reset execution"
                  onClick={resetTime}
                  className="size-5 rounded-full text-muted-foreground"
                >
                  <X className="size-3" />
                </Button>
              </div>
            </div>

            {arm64Snap && (
              <div className="mt-1.5 flex flex-wrap gap-x-3 gap-y-0.5 font-mono text-[11px] text-muted-foreground">
                <span>x0={arm64Snap.regs.x0}</span>
                <span>x1=0x{arm64Snap.regs.x1.toString(16)}</span>
                <span>x2={arm64Snap.regs.x2}</span>
                <span>x16={arm64Snap.regs.x16}</span>
              </div>
            )}

            {execPending && (
              <p className="mt-1.5 font-mono text-[11px] text-muted-foreground">executing arm64 syscall…</p>
            )}

            {execResult && (
              execResult.ok ? (
                <div className="mt-1.5">
                  <pre className="overflow-x-auto rounded-lg bg-muted/60 px-2.5 py-1.5 font-mono text-xs text-foreground">
                    {execResult.stdout || '(no stdout)'}
                  </pre>
                  <p className="mt-1 font-mono text-[10px] text-muted-foreground">
                    {execResult.arch} · exit {execResult.exitCode ?? 0} · {execResult.byteCount}B · {execResult.durationMs}ms
                  </p>
                </div>
              ) : (
                <p className="mt-1.5 font-mono text-xs text-destructive">{execResult.error}</p>
              )
            )}

            {showDisasm && execResult?.disasm && (
              <pre className="mt-1.5 max-h-36 overflow-auto rounded-lg bg-muted/40 px-2.5 py-1.5 font-mono text-[10px] leading-relaxed text-muted-foreground">
                {execResult.disasm.join('\n')}
              </pre>
            )}
          </div>
        )}

        <div
          role="group"
          aria-label="Playback controls"
          onPointerDown={e => e.stopPropagation()}
          onMouseDown={e => e.preventDefault()}
          className="pointer-events-auto absolute bottom-4 left-1/2 z-10 flex -translate-x-1/2 items-center gap-1 rounded-full border bg-popover/90 px-2 py-1 text-popover-foreground shadow-sm backdrop-blur-md"
        >
          <Button
            type="button"
            variant="ghost"
            size="icon-xs"
            aria-label="Reset time"
            onClick={resetTime}
            className="size-8 rounded-full text-muted-foreground hover:text-foreground"
          >
            <RotateCcw className="size-3.5" />
          </Button>
          <Button
            type="button"
            variant={playbackRate < 0 ? 'secondary' : 'ghost'}
            size="icon-xs"
            aria-label="Rewind"
            aria-pressed={playbackRate < 0}
            onClick={rewind}
            className="size-8 rounded-full"
          >
            <Rewind className="size-3.5" />
          </Button>
          <Button
            type="button"
            variant="ghost"
            size="icon-xs"
            aria-label="Step back"
            onClick={() => step(-1)}
            className="size-8 rounded-full"
          >
            <SkipBack className="size-3.5" />
          </Button>
          <Button
            type="button"
            variant={playbackRate !== 0 ? 'default' : 'secondary'}
            size="icon"
            aria-label={playbackRate !== 0 ? 'Pause' : 'Play'}
            aria-pressed={playbackRate !== 0}
            onClick={togglePlay}
            className="size-9 rounded-full"
          >
            {playbackRate !== 0 ? <Pause className="size-4" /> : <Play className="size-4 translate-x-[0.5px]" />}
          </Button>
          <Button
            type="button"
            variant="ghost"
            size="icon-xs"
            aria-label="Step forward"
            onClick={() => step(1)}
            className="size-8 rounded-full"
          >
            <SkipForward className="size-3.5" />
          </Button>
          <Button
            type="button"
            variant={playbackRate > 1 ? 'secondary' : 'ghost'}
            size="icon-xs"
            aria-label="Fast forward"
            aria-pressed={playbackRate > 1}
            onClick={fastForward}
            className="size-8 rounded-full"
          >
            <FastForward className="size-3.5" />
          </Button>
          {rateLabel && (
            <span className="px-1.5 font-mono text-[11px] font-medium text-muted-foreground tabular-nums">
              {rateLabel}
            </span>
          )}
        </div>
      </div>
    </div>
  )
}
