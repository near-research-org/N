'use client'

import { useCallback, useEffect, useRef, useState } from 'react'
import {
  ArrowLeftRight,
  ChevronUp,
  FastForward,
  Grid3X3,
  LockKeyhole,
  LockKeyholeOpen,
  Minus,
  PanelRight,
  Pause,
  Play,
  Plus,
  Rewind,
  RotateCcw,
  SkipBack,
  SkipForward,
  Trash2,
  X,
} from 'lucide-react'
import { UniverseDialog } from '@/components/UniverseDialog'
import { PeriodicTableModal } from '@/components/PeriodicTableModal'
import { Button } from '@/components/ui/button'
import { CONSTRUCT_BY_ID, DEFAULT_CONSTRUCT_ID } from '@/lib/constructs'
import { translateName, translateSymbol, type DomainLens } from '@/lib/domain-lens'
import { createNuclideUniverse, ELEMENT_NAMES, zoomForNuclide } from '@/lib/elements'
import { MIXED_PRIME_SOURCE, parseUniverse } from '@/lib/universe'
import {
  advanceRun,
  createSetup,
  currentFrame,
  newSetup,
  resetRun,
  sealRun,
  type SimTimeline,
} from '@/lib/simulation-run'
import { COMPOSITE_NAMES } from '@/lib/fermion'
import {
  nuclideSymbol,
  PERIODIC_ELEMENT_BY_Z,
  toSuperscript,
  type PeriodicElement,
} from '@/lib/periodic-table'
import { buildCameraBasis, project3D } from '@/lib/viewport-model'
import { getNWasmRuntime } from '@/lib/wasm-runtime'
import {
  attachWasmExports,
  FWD_SPIN_SYMBOLS as PHYSICS_FWD_SYMBOLS,
  BWD_SPIN_SYMBOLS as PHYSICS_BWD_SYMBOLS,
  colorToPol,
  combineVec3,
  computePairStep,
  createParticle,
  PAIR_COMPOSITE_SYMBOL,
  POINT_COLORS,
  polAtPhase,
  polToNamedColor,
  polToRgb,
  stepLatticeDiscrete,
  velFromPol,
  type Evolution,
  type LatticeAxis,
  type LatticeCoord,
  type LatticeParticle,
  type PairStepOutcome,
  type PointColor,
  type Vec3T,
} from '@/lib/lattice'
import { DEFAULT_CAM, PointSandbox, type AnchorPos, type CompositeClusterInfo } from './PointSandbox'

const QUBIT_SPIN_SYMBOLS = ['1', '↓', '0', '↑'] as const

const SYMBOL_DISPLAY_NAME: Record<string, string> = {
  g: 'Gluon',
  γ: 'Photon',
  W: 'W Boson',
  Z: 'Z Boson',
  H: 'Higgs Boson',
  '1': 'Qubit · One',
  '↓': 'Qubit · Falling',
  '0': 'Qubit · Zero',
  '↑': 'Qubit · Rising',
  '-': 'Qubit · Neutral',
}

const COLOR_LOOKUP = new Map(POINT_COLORS.map(c => [c.id, c]))

const FORWARD_COLORS: readonly PointColor[] = ['red', 'green', 'blue']
const STATIC_COLORS: readonly PointColor[] = ['white', 'gray', 'black']
const BACKWARD_COLORS: readonly PointColor[] = ['cyan', 'magenta', 'yellow']

const DUAL_CHROMA: Record<string, PointColor> = {
  red: 'cyan',
  green: 'magenta',
  blue: 'yellow',
  cyan: 'red',
  magenta: 'green',
  yellow: 'blue',
}

function evolutionGroupForColor(color: PointColor): Evolution {
  if (color === 'red' || color === 'green' || color === 'blue') return 'forward'
  if (color === 'cyan' || color === 'magenta' || color === 'yellow') return 'backward'
  return 'static'
}

function mapColorToEvolutionGroup(current: PointColor, lastChromatic: Exclude<PointColor, 'gray'>, target: Evolution): PointColor {
  if (target === 'static') {
    return STATIC_COLORS.includes(current) ? current : 'gray'
  }
  const base: PointColor =
    FORWARD_COLORS.includes(current) || BACKWARD_COLORS.includes(current)
      ? current
      : FORWARD_COLORS.includes(lastChromatic) || BACKWARD_COLORS.includes(lastChromatic)
        ? lastChromatic
        : 'red'
  if (target === 'forward') {
    return FORWARD_COLORS.includes(base) ? base : (DUAL_CHROMA[base] ?? 'red')
  }
  return BACKWARD_COLORS.includes(base) ? base : (DUAL_CHROMA[base] ?? 'cyan')
}

/**
 * Direction strictly follows from color:
 * - Forward (→):  Red (+x), Green (+y), Blue (+z)
 * - Static  (∅):  White (γ ↻), Gray (H ∅), Black (Z ↺)
 * - Backward (←): Cyan (-x), Magenta (-y), Yellow (-z)
 */
function applyColorDirection(p: LatticeParticle, color: PointColor): LatticeParticle {
  const isQubit = p.computeKind === 'qubit'
  const evolution = evolutionGroupForColor(color)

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
      singletSplit: undefined,
    }
  }

  const pol = colorToPol(color)
  const axis: LatticeAxis = pol[0] !== 0 ? 'x' : pol[1] !== 0 ? 'y' : 'z'

  const priorChromatic: Exclude<PointColor, 'gray'> =
    FORWARD_COLORS.includes(p.lastChromatic) || BACKWARD_COLORS.includes(p.lastChromatic)
      ? p.lastChromatic
      : 'red'

  let baseColor: PointColor
  let nextPhase: number
  let isBwdOrbit = false

  if (color === 'red' || color === 'green' || color === 'blue') {
    baseColor = color
    nextPhase = 0
    isBwdOrbit = false
  } else if (color === 'cyan' || color === 'magenta' || color === 'yellow') {
    baseColor = color
    nextPhase = 0
    isBwdOrbit = true
  } else if (color === 'white') {
    baseColor = priorChromatic
    isBwdOrbit = BACKWARD_COLORS.includes(priorChromatic)
    nextPhase = isBwdOrbit ? 3 : 1
  } else {
    // black (Z Boson)
    baseColor = priorChromatic
    isBwdOrbit = BACKWARD_COLORS.includes(priorChromatic)
    nextPhase = isBwdOrbit ? 1 : 3
  }

  const spinSymbols = isQubit
    ? QUBIT_SPIN_SYMBOLS
    : isBwdOrbit
      ? PHYSICS_BWD_SYMBOLS
      : PHYSICS_FWD_SYMBOLS
  const nextSymbol = spinSymbols[nextPhase]
  const keepLastChromatic: Exclude<PointColor, 'gray'> =
    color === 'white' || color === 'black' ? priorChromatic : color

  return {
    ...p,
    evolution,
    axis,
    vel: velFromPol(pol),
    pol: [...pol] as Vec3T,
    basePol: colorToPol(baseColor),
    phase: nextPhase,
    lastChromatic: keepLastChromatic,
    spinSymbols,
    symbol: nextSymbol,
    name: SYMBOL_DISPLAY_NAME[nextSymbol] ?? nextSymbol,
    singletSplit: undefined,
  }
}

function sphereBackground(color: PointColor): string {
  if (color === 'black') {
    return 'radial-gradient(circle at 34% 33%, #464c5e 4%, #161820 30%, #050608 100%)'
  }
  if (color === 'white') {
    return 'radial-gradient(circle at 34% 33%, #ffffff 0%, #ffffff 58%, #eef2f6 88%, #cbd5e1 100%)'
  }
  if (color === 'gray') {
    return 'radial-gradient(circle at 34% 33%, #c0c6d0 4%, #8b919d 34%, #626874 84%, #464b56 100%)'
  }
  const rgb = COLOR_LOOKUP.get(color)?.rgb ?? [139, 145, 157]
  const [r, g, b] = rgb
  return `radial-gradient(circle at 34% 33%, #ffffff 0%, rgb(${r},${g},${b}) 28%, rgb(${Math.round(r * 0.56)},${Math.round(g * 0.56)},${Math.round(b * 0.56)}) 84%, rgb(${Math.round(r * 0.22)},${Math.round(g * 0.22)},${Math.round(b * 0.22)}) 100%)`
}

function sphereTextColor(color: PointColor): string {
  const rgb = COLOR_LOOKUP.get(color)?.rgb ?? [139, 145, 157]
  const lum = 0.299 * rgb[0] + 0.587 * rgb[1] + 0.114 * rgb[2]
  return lum > 165 ? 'rgba(15,23,42,0.92)' : 'rgba(255,255,255,0.98)'
}

function ParticleOrb({
  color,
  glyph,
  active,
  size = 'md',
  disabled = false,
  ariaLabel,
  title,
  onClick,
}: {
  color: PointColor
  glyph: string
  active: boolean
  size?: 'md' | 'lg'
  disabled?: boolean
  ariaLabel: string
  title: string
  onClick: () => void
}) {
  const dim = size === 'lg' ? 'size-10 text-base' : 'size-9 text-sm'
  const textColor = sphereTextColor(color)
  const isLight = color === 'white' || color === 'yellow'
  return (
    <button
      type="button"
      aria-label={ariaLabel}
      disabled={disabled}
      aria-pressed={active}
      title={title}
      onClick={onClick}
      style={{
        background: sphereBackground(color),
        color: textColor,
        textShadow: isLight ? undefined : '0 1px 2px rgba(0,0,0,0.45)',
      }}
      className={`${dim} relative inline-flex shrink-0 cursor-pointer items-center justify-center rounded-full border border-foreground/20 font-semibold transition-transform hover:scale-105 active:scale-95 disabled:pointer-events-none disabled:opacity-50 [font-family:STIXGeneral,ui-serif,serif] ${
        active ? 'ring-2 ring-foreground ring-offset-2 ring-offset-popover shadow-sm' : 'opacity-90 hover:opacity-100'
      }`}
    >
      {glyph}
    </button>
  )
}

const DOMAIN_VIEWS = [
  { id: 'physics', glyph: 'σ', title: 'Physics' },
  { id: 'math', glyph: 'ℙ', title: 'Math' },
] as const

const PATTERN_LABELS: Record<
  DomainLens,
  {
    bound: { name: string; sym: string; italic?: boolean }
    free: { name: string; sym: string; italic?: boolean }
    hadron: { name: string; sym: string; italic?: boolean }
    nucleus: { name: string; sym: string; italic?: boolean }
  }
> = {
  physics: {
    bound: { name: 'Matter', sym: 'm', italic: true },
    free: { name: 'Radiation', sym: 'r', italic: true },
    hadron: { name: 'Hadron', sym: 'ℋ', italic: false },
    nucleus: { name: 'Nucleus', sym: '²H', italic: false },
  },
  math: {
    bound: { name: 'Zeta', sym: 'ζ', italic: true },
    free: { name: 'Reals', sym: 'ℝ', italic: false },
    hadron: { name: 'Holonomy', sym: 'F', italic: true },
    nucleus: { name: '3-Form', sym: 'Ω', italic: false },
  },
  compute: {
    bound: { name: 'Memory', sym: 'μ', italic: true },
    free: { name: 'Compute', sym: 'λ', italic: true },
    hadron: { name: 'Pipeline', sym: '𝒫', italic: false },
    nucleus: { name: 'QByte', sym: 'ℬ', italic: false },
  },
}

const PROTON_CYCLE: ReadonlyArray<{
  sym: string
  name: string
  pairA: string
  pairB: string
  phaseOffset: number
}> = [
  { sym: 'p', name: 'Proton', pairA: 'u', pairB: 'd', phaseOffset: 0 },
  { sym: 'β', name: 'Beta', pairA: 'e', pairB: 'ν', phaseOffset: 1 },
  { sym: 'n', name: 'Neutron', pairA: 'd', pairB: 'u', phaseOffset: 2 },
  { sym: 'β⁺', name: 'Positron', pairA: 'ν', pairB: 'e', phaseOffset: 3 },
]

type NucleusConstructId = 'deuteron' | 'helium4' | 'oxygen16'

const NUCLEUS_CONSTRUCT_IDS: ReadonlySet<string> = new Set<NucleusConstructId>([
  'deuteron',
  'helium4',
  'oxygen16',
])

const NUCLEUS_CYCLES: Record<
  NucleusConstructId,
  ReadonlyArray<{
    sym: string
    name: string
    composition: Record<DomainLens, string>
    phaseOffset: number
  }>
> = {
  deuteron: [
    { sym: '²H', name: 'Deuteron', composition: { physics: 'p + n · 8', math: 'F⁰ + F² · 2³', compute: 'wf + wx · 1B' }, phaseOffset: 0 },
    { sym: 'ββ⁺', name: 'Beta · Positron', composition: { physics: 'β + β⁺ · 8', math: 'F¹ + F³ · 2³', compute: 'wd + wc · 1B' }, phaseOffset: 1 },
    { sym: '²H′', name: 'Deuteron (Swap)', composition: { physics: 'n + p · 8', math: 'F² + F⁰ · 2³', compute: 'wx + wf · 1B' }, phaseOffset: 2 },
    { sym: 'β⁺β', name: 'Positron · Beta', composition: { physics: 'β⁺ + β · 8', math: 'F³ + F¹ · 2³', compute: 'wc + wd · 1B' }, phaseOffset: 3 },
  ],
  helium4: [
    { sym: '⁴He', name: 'Helium-4 (Alpha)', composition: { physics: '2p + 2n · 16', math: '2(F⁰+F²) · 2⁴', compute: '16 qutrits · 2B' }, phaseOffset: 0 },
    { sym: '⁴β', name: 'Alpha · β-Phase', composition: { physics: '2β + 2β⁺ · 16', math: '2(F¹+F³) · 2⁴', compute: '16 qutrits · 2B' }, phaseOffset: 1 },
    { sym: '⁴He′', name: 'Helium-4 (Swap)', composition: { physics: '2n + 2p · 16', math: '2(F²+F⁰) · 2⁴', compute: '16 qutrits · 2B' }, phaseOffset: 2 },
    { sym: '⁴β⁺', name: 'Alpha · β⁺-Phase', composition: { physics: '2β⁺ + 2β · 16', math: '2(F³+F¹) · 2⁴', compute: '16 qutrits · 2B' }, phaseOffset: 3 },
  ],
  oxygen16: [
    { sym: '¹⁶O', name: 'Oxygen-16 Core', composition: { physics: '8p + 8n · 64', math: '4×4×4 · 2⁶', compute: '64 qutrits · 8B' }, phaseOffset: 0 },
    { sym: '¹⁶β', name: 'Oxygen-16 · β-Phase', composition: { physics: '8β + 8β⁺ · 64', math: '4×4×4 · 2⁶', compute: '64 qutrits · 8B' }, phaseOffset: 1 },
    { sym: '¹⁶O′', name: 'Oxygen-16 (Swap)', composition: { physics: '8n + 8p · 64', math: '4×4×4 · 2⁶', compute: '64 qutrits · 8B' }, phaseOffset: 2 },
    { sym: '¹⁶β⁺', name: 'Oxygen-16 · β⁺-Phase', composition: { physics: '8β⁺ + 8β · 64', math: '4×4×4 · 2⁶', compute: '64 qutrits · 8B' }, phaseOffset: 3 },
  ],
}

const EVOLUTION_TABS: ReadonlyArray<{ id: Evolution; glyph: string; label: string }> = [
  { id: 'forward', glyph: '→', label: 'Forward' },
  { id: 'static', glyph: '∅', label: 'Static' },
  { id: 'backward', glyph: '←', label: 'Backward' },
]

const ALLOWED_COLORS_BY_EVOLUTION: Record<Evolution, readonly PointColor[]> = {
  forward: FORWARD_COLORS,
  static: STATIC_COLORS,
  backward: BACKWARD_COLORS,
}

const COLOR_PARTICLE_SYMBOL: Record<PointColor, string> = {
  red: 'g',
  green: 'g',
  blue: 'g',
  white: 'γ',
  gray: 'H',
  black: 'Z',
  cyan: 'W',
  magenta: 'W',
  yellow: 'W',
}

interface NextPreviewState {
  curColor: PointColor
  curSymbol: string
  curName: string
  stepVec: Vec3T
  nextColor: PointColor
  nextSymbol: string
  nextName: string
  nextStepVec: Vec3T
  isFrozen: boolean
}

function getParticlePreview(p: LatticeParticle): NextPreviewState {
  const isQubit = p.computeKind === 'qubit'
  const curColor = polToNamedColor(p.pol) ?? 'gray'
  const baseNamed = polToNamedColor(p.basePol)
  const isBwdOrbit = baseNamed !== null && BACKWARD_COLORS.includes(baseNamed)
  const spinSyms =
    p.spinSymbols ?? (isQubit ? QUBIT_SPIN_SYMBOLS : isBwdOrbit ? PHYSICS_BWD_SYMBOLS : PHYSICS_FWD_SYMBOLS)
  const isFrozen = p.basePol[0] === 0 && p.basePol[1] === 0 && p.basePol[2] === 0

  if (isFrozen) {
    const sym = isQubit ? '-' : 'H'
    return {
      curColor: 'gray',
      curSymbol: sym,
      curName: SYMBOL_DISPLAY_NAME[sym] ?? 'Higgs Boson',
      stepVec: [0, 0, 0],
      nextColor: 'gray',
      nextSymbol: sym,
      nextName: SYMBOL_DISPLAY_NAME[sym] ?? 'Higgs Boson',
      nextStepVec: [0, 0, 0],
      isFrozen: true,
    }
  }

  const curIdx = ((p.phase % spinSyms.length) + spinSyms.length) % spinSyms.length
  const nextIdx = (curIdx + 1) % spinSyms.length
  const nextPol = polAtPhase(p.basePol, p.evolution === 'static' ? 'forward' : p.evolution, nextIdx)
  const nextColor = polToNamedColor(nextPol) ?? 'gray'
  const curSym = p.spinSymbols ? spinSyms[curIdx] : (p.symbol ?? spinSyms[curIdx])
  const nextSym = spinSyms[nextIdx]
  return {
    curColor,
    curSymbol: curSym,
    curName: SYMBOL_DISPLAY_NAME[curSym] ?? curSym,
    stepVec: velFromPol(p.pol),
    nextColor,
    nextSymbol: nextSym,
    nextName: SYMBOL_DISPLAY_NAME[nextSym] ?? nextSym,
    nextStepVec: velFromPol(nextPol),
    isFrozen: false,
  }
}

function CadParticlePreview({
  yaw,
  pitch,
  preview,
  domainLens,
}: {
  yaw: number
  pitch: number
  preview: NextPreviewState
  domainLens: DomainLens
}) {
  const size = 188
  const cam = buildCameraBasis(yaw, pitch, 3.6, size, size)
  const origin = project3D(cam, 0, 0, 0) ?? { x: size / 2, y: size / 2, depth: 3.6, scale: 1 }

  const refAxes: ReadonlyArray<{ neg: [number, number, number]; pos: [number, number, number]; negCol: string; posCol: string }> = [
    { neg: [-1.15, 0, 0], pos: [1.15, 0, 0], negCol: '#1fccdf', posCol: '#eb3d3d' },
    { neg: [0, -1.15, 0], pos: [0, 1.15, 0], negCol: '#e03dbd', posCol: '#29c75c' },
    { neg: [0, 0, -1.15], pos: [0, 0, 1.15], negCol: '#eab308', posCol: '#337af5' },
  ]

  const isSpatialStep = preview.stepVec[0] !== 0 || preview.stepVec[1] !== 0 || preview.stepVec[2] !== 0
  const targetVec: Vec3T = isSpatialStep ? preview.stepVec : preview.nextStepVec
  const hasTarget = !preview.isFrozen && (targetVec[0] !== 0 || targetVec[1] !== 0 || targetVec[2] !== 0)
  const nextPt = hasTarget ? (project3D(cam, targetVec[0] * 0.95, targetVec[1] * 0.95, targetVec[2] * 0.95) ?? origin) : origin

  const dx = nextPt.x - origin.x
  const dy = nextPt.y - origin.y
  const dist = Math.hypot(dx, dy)
  const ang = Math.atan2(dy, dx)
  const arrowTipX = dist > 1 ? origin.x + (dx / dist) * Math.max(0, dist - 18) : nextPt.x
  const arrowTipY = dist > 1 ? origin.y + (dy / dist) * Math.max(0, dist - 18) : nextPt.y
  const curHex = COLOR_LOOKUP.get(preview.curColor)?.hex ?? '#8b919d'
  const nextHex = COLOR_LOOKUP.get(preview.nextColor)?.hex ?? '#8b919d'
  const lineCol = isSpatialStep ? curHex : nextHex

  const curShownSym = translateSymbol(preview.curSymbol, domainLens)
  const nextShownSym = translateSymbol(preview.nextSymbol, domainLens)

  const orbs = hasTarget
    ? [
        { key: 'cur', x: origin.x, y: origin.y, depth: origin.depth, color: preview.curColor, symbol: curShownSym, size: 34, ghost: false },
        { key: 'next', x: nextPt.x, y: nextPt.y, depth: nextPt.depth, color: preview.nextColor, symbol: nextShownSym, size: 28, ghost: true },
      ].sort((a, b) => b.depth - a.depth)
    : [{ key: 'cur', x: origin.x, y: origin.y, depth: origin.depth, color: preview.curColor, symbol: curShownSym, size: 36, ghost: false }]

  const curColorLabel = COLOR_LOOKUP.get(preview.curColor)?.label ?? preview.curColor
  const nextColorLabel = COLOR_LOOKUP.get(preview.nextColor)?.label ?? preview.nextColor

  return (
    <div className="flex flex-col items-center gap-2">
      <div
        aria-label="3D particle trajectory preview"
        style={{ width: size, height: size }}
        className="relative rounded-full border border-border/60 bg-muted/35 shadow-inner"
      >
        <svg width={size} height={size} viewBox={`0 0 ${size} ${size}`} className="pointer-events-none absolute inset-0">
          <circle cx={size / 2} cy={size / 2} r={size * 0.45} fill="none" stroke="currentColor" strokeOpacity={0.08} strokeWidth={1} />
          {refAxes.map((ax, i) => {
            const pNeg = project3D(cam, ax.neg[0], ax.neg[1], ax.neg[2])
            const pPos = project3D(cam, ax.pos[0], ax.pos[1], ax.pos[2])
            return (
              <g key={i}>
                {pNeg && <line x1={origin.x} y1={origin.y} x2={pNeg.x} y2={pNeg.y} stroke={ax.negCol} strokeOpacity={0.34} strokeWidth={1.2} />}
                {pPos && <line x1={origin.x} y1={origin.y} x2={pPos.x} y2={pPos.y} stroke={ax.posCol} strokeOpacity={0.38} strokeWidth={1.2} />}
              </g>
            )
          })}
          {hasTarget && dist > 18 && (
            <g>
              <line
                x1={origin.x}
                y1={origin.y}
                x2={arrowTipX}
                y2={arrowTipY}
                stroke={lineCol}
                strokeWidth={2.4}
                strokeDasharray={isSpatialStep ? undefined : '4 3'}
                strokeLinecap="round"
              />
              <path
                d={`M ${arrowTipX - Math.cos(ang - 0.5) * 7} ${arrowTipY - Math.sin(ang - 0.5) * 7} L ${arrowTipX} ${arrowTipY} L ${arrowTipX - Math.cos(ang + 0.5) * 7} ${arrowTipY - Math.sin(ang + 0.5) * 7}`}
                fill="none"
                stroke={lineCol}
                strokeWidth={2.2}
                strokeLinecap="round"
                strokeLinejoin="round"
              />
            </g>
          )}
        </svg>

        {orbs.map(orb => {
          const textColor = sphereTextColor(orb.color)
          const isLight = orb.color === 'white' || orb.color === 'yellow'
          return (
            <div
              key={orb.key}
              style={{
                left: orb.x,
                top: orb.y,
                width: orb.size,
                height: orb.size,
                background: sphereBackground(orb.color),
                color: textColor,
                opacity: orb.ghost ? 0.84 : 1,
                textShadow: isLight ? undefined : '0 1px 2px rgba(0,0,0,0.45)',
              }}
              className={`pointer-events-none absolute -translate-x-1/2 -translate-y-1/2 inline-flex items-center justify-center rounded-full border border-foreground/20 font-semibold [font-family:STIXGeneral,ui-serif,serif] ${
                orb.ghost ? 'text-xs ring-1 ring-dashed ring-foreground/35' : 'text-sm shadow-md'
              }`}
            >
              {orb.symbol}
            </div>
          )
        })}
      </div>

      {/* Concise next-state readout: color + particle symbols only */}
      <div className="flex items-center gap-1.5 text-xs text-muted-foreground">
        {preview.isFrozen ? (
          <span>
            {curColorLabel}{' '}
            <span className="font-semibold text-foreground [font-family:STIXGeneral,ui-serif,serif]">
              {curShownSym}
            </span>
          </span>
        ) : (
          <>
            <span>
              {curColorLabel}{' '}
              <span className="font-semibold text-foreground [font-family:STIXGeneral,ui-serif,serif]">
                {curShownSym}
              </span>
            </span>
            <span>{isSpatialStep ? '→' : preview.curColor === 'white' ? '↻' : '↺'}</span>
            <span>
              {nextColorLabel}{' '}
              <span className="font-semibold text-foreground [font-family:STIXGeneral,ui-serif,serif]">
                {nextShownSym}
              </span>
            </span>
          </>
        )}
      </div>
    </div>
  )
}

interface FermionPreviewState {
  a: NextPreviewState
  b: NextPreviewState
  kind: PairStepOutcome['kind']
  curPosA: [number, number, number]
  curPosB: [number, number, number]
  nextPosA: [number, number, number]
  nextPosB: [number, number, number]
  curSymbol: string | null
  curName: string
  nextSymbol: string | null
  nextName: string
  isFrozen: boolean
  collisionColor?: PointColor
  collisionSymbol?: string
}

function orderPairMembers(a: LatticeParticle, b: LatticeParticle): [LatticeParticle, LatticeParticle] {
  return a.id <= b.id ? [a, b] : [b, a]
}

function getFermionPreview(p0: LatticeParticle, p1: LatticeParticle): FermionPreviewState {
  const [m0, m1] = orderPairMembers(p0, p1)
  const a = getParticlePreview(m0)
  const b = getParticlePreview(m1)
  const outcome = computePairStep(m0, m1)

  // Center coordinates around the pair midpoint for clean 3D CAD projection
  const mx = (m0.ix + m1.ix) / 2
  const my = (m0.iy + m1.iy) / 2
  const mz = (m0.iz + m1.iz) / 2
  const curPosA: [number, number, number] = [m0.ix - mx, m0.iy - my, m0.iz - mz]
  const curPosB: [number, number, number] = [m1.ix - mx, m1.iy - my, m1.iz - mz]
  const nextPosA: [number, number, number] = [outcome.toA.ix - mx, outcome.toA.iy - my, outcome.toA.iz - mz]
  const nextPosB: [number, number, number] = [outcome.toB.ix - mx, outcome.toB.iy - my, outcome.toB.iz - mz]

  const curSymbol = PAIR_COMPOSITE_SYMBOL[`${a.curSymbol}+${b.curSymbol}`] ?? null
  const curName = (curSymbol && COMPOSITE_NAMES[curSymbol]) || `${a.curName} + ${b.curName}`

  const nextSymbol =
    outcome.kind === 'split' ? null : (PAIR_COMPOSITE_SYMBOL[`${a.nextSymbol}+${b.nextSymbol}`] ?? null)
  const nextName = (nextSymbol && COMPOSITE_NAMES[nextSymbol]) || `${a.nextName} + ${b.nextName}`
  const isFrozen = a.isFrozen && b.isFrozen

  return {
    a,
    b,
    kind: outcome.kind === 'headon' ? 'static' : outcome.kind,
    curPosA,
    curPosB,
    nextPosA,
    nextPosB,
    curSymbol,
    curName,
    nextSymbol,
    nextName,
    isFrozen,
  }
}

function blendedPillBackground(c0: PointColor, c1: PointColor): string {
  const rgb0 = COLOR_LOOKUP.get(c0)?.rgb ?? [139, 145, 157]
  const rgb1 = COLOR_LOOKUP.get(c1)?.rgb ?? [139, 145, 157]
  const mid = [(rgb0[0] + rgb1[0]) / 2, (rgb0[1] + rgb1[1]) / 2, (rgb0[2] + rgb1[2]) / 2]
  return `linear-gradient(135deg, rgb(${rgb0[0]},${rgb0[1]},${rgb0[2]}) 0%, rgb(${Math.round(mid[0])},${Math.round(mid[1])},${Math.round(mid[2])}) 50%, rgb(${rgb1[0]},${rgb1[1]},${rgb1[2]}) 100%)`
}

function blendedTextColor(c0: PointColor, c1: PointColor): string {
  const rgb0 = COLOR_LOOKUP.get(c0)?.rgb ?? [139, 145, 157]
  const rgb1 = COLOR_LOOKUP.get(c1)?.rgb ?? [139, 145, 157]
  const mid = [(rgb0[0] + rgb1[0]) / 2, (rgb0[1] + rgb1[1]) / 2, (rgb0[2] + rgb1[2]) / 2]
  const lum = 0.299 * mid[0] + 0.587 * mid[1] + 0.114 * mid[2]
  return lum > 165 ? 'rgba(15,23,42,0.92)' : 'rgba(255,255,255,0.98)'
}

function CadFermionPreview({
  yaw,
  pitch,
  preview,
  activeSlot,
  domainLens,
}: {
  yaw: number
  pitch: number
  preview: FermionPreviewState
  activeSlot: 0 | 1
  domainLens: DomainLens
}) {
  const symA = translateSymbol(preview.a.curSymbol, domainLens)
  const symB = translateSymbol(preview.b.curSymbol, domainLens)
  const nextSymA = translateSymbol(preview.a.nextSymbol, domainLens)
  const nextSymB = translateSymbol(preview.b.nextSymbol, domainLens)
  const curCompSym = preview.curSymbol ? translateSymbol(preview.curSymbol, domainLens) : null
  const nextCompSym = preview.nextSymbol ? translateSymbol(preview.nextSymbol, domainLens) : null
  const collSym = preview.collisionSymbol ? translateSymbol(preview.collisionSymbol, domainLens) : undefined
  const size = 188
  const scaleCoord = 0.62
  const cam = buildCameraBasis(yaw, pitch, 4.1, size, size)
  const origin = project3D(cam, 0, 0, 0) ?? { x: size / 2, y: size / 2, depth: 4.1, scale: 1 }

  const refAxes: ReadonlyArray<{ neg: [number, number, number]; pos: [number, number, number]; negCol: string; posCol: string }> = [
    { neg: [-1.25, 0, 0], pos: [1.25, 0, 0], negCol: '#1fccdf', posCol: '#eb3d3d' },
    { neg: [0, -1.25, 0], pos: [0, 1.25, 0], negCol: '#e03dbd', posCol: '#29c75c' },
    { neg: [0, 0, -1.25], pos: [0, 0, 1.25], negCol: '#eab308', posCol: '#337af5' },
  ]

  const ptA = project3D(cam, preview.curPosA[0] * scaleCoord, preview.curPosA[1] * scaleCoord, preview.curPosA[2] * scaleCoord) ?? origin
  const ptB = project3D(cam, preview.curPosB[0] * scaleCoord, preview.curPosB[1] * scaleCoord, preview.curPosB[2] * scaleCoord) ?? origin
  const nextPtA =
    project3D(cam, preview.nextPosA[0] * scaleCoord, preview.nextPosA[1] * scaleCoord, preview.nextPosA[2] * scaleCoord) ?? ptA
  const nextPtB =
    project3D(cam, preview.nextPosB[0] * scaleCoord, preview.nextPosB[1] * scaleCoord, preview.nextPosB[2] * scaleCoord) ?? ptB
  const nextMid =
    project3D(
      cam,
      ((preview.nextPosA[0] + preview.nextPosB[0]) / 2) * scaleCoord,
      ((preview.nextPosA[1] + preview.nextPosB[1]) / 2) * scaleCoord,
      ((preview.nextPosA[2] + preview.nextPosB[2]) / 2) * scaleCoord,
    ) ?? origin

  const colA = COLOR_LOOKUP.get(preview.a.curColor)?.hex ?? '#8b919d'
  const colB = COLOR_LOOKUP.get(preview.b.curColor)?.hex ?? '#8b919d'
  const rgbA = polToRgb(colorToPol(preview.a.curColor))
  const rgbB = polToRgb(colorToPol(preview.b.curColor))
  const mixCol = `rgb(${Math.round((rgbA[0] + rgbB[0]) / 2)},${Math.round((rgbA[1] + rgbB[1]) / 2)},${Math.round((rgbA[2] + rgbB[2]) / 2)})`

  const nextRgbA = polToRgb(colorToPol(preview.a.nextColor))
  const nextRgbB = polToRgb(colorToPol(preview.b.nextColor))
  const nextMixCol = `rgb(${Math.round((nextRgbA[0] + nextRgbB[0]) / 2)},${Math.round((nextRgbA[1] + nextRgbB[1]) / 2)},${Math.round((nextRgbA[2] + nextRgbB[2]) / 2)})`

  const drawStepArrow = (from: { x: number; y: number }, to: { x: number; y: number }, stroke: string, key: string) => {
    const dx = to.x - from.x
    const dy = to.y - from.y
    const dist = Math.hypot(dx, dy)
    if (dist < 10) return null
    const ang = Math.atan2(dy, dx)
    const tipX = from.x + (dx / dist) * Math.max(4, dist - 14)
    const tipY = from.y + (dy / dist) * Math.max(4, dist - 14)
    return (
      <g key={key}>
        <line x1={from.x} y1={from.y} x2={tipX} y2={tipY} stroke={stroke} strokeWidth={2} strokeLinecap="round" />
        <path
          d={`M ${tipX - Math.cos(ang - 0.5) * 6} ${tipY - Math.sin(ang - 0.5) * 6} L ${tipX} ${tipY} L ${tipX - Math.cos(ang + 0.5) * 6} ${tipY - Math.sin(ang + 0.5) * 6}`}
          fill="none"
          stroke={stroke}
          strokeWidth={1.9}
          strokeLinecap="round"
          strokeLinejoin="round"
        />
      </g>
    )
  }

  const items: Array<{
    key: string
    x: number
    y: number
    depth: number
    size: number
    bg: string
    fg: string
    glyph: string
    ghost: boolean
    focused?: boolean
  }> = [
    {
      key: 'a',
      x: ptA.x,
      y: ptA.y,
      depth: ptA.depth,
      size: 26,
      bg: sphereBackground(preview.a.curColor),
      fg: sphereTextColor(preview.a.curColor),
      glyph: symA,
      ghost: false,
      focused: activeSlot === 0,
    },
    {
      key: 'b',
      x: ptB.x,
      y: ptB.y,
      depth: ptB.depth,
      size: 26,
      bg: sphereBackground(preview.b.curColor),
      fg: sphereTextColor(preview.b.curColor),
      glyph: symB,
      ghost: false,
      focused: activeSlot === 1,
    },
  ]

  if (preview.kind === 'spin') {
    items.push({
      key: 'next-fermion',
      x: nextMid.x,
      y: nextMid.y,
      depth: nextMid.depth - 0.05,
      size: 26,
      bg: blendedPillBackground(preview.a.nextColor, preview.b.nextColor),
      fg: blendedTextColor(preview.a.nextColor, preview.b.nextColor),
      glyph: nextCompSym ?? `${nextSymA}+${nextSymB}`,
      ghost: true,
    })
  } else if (preview.kind === 'split') {
    items.push(
      {
        key: 'split-a',
        x: nextPtA.x,
        y: nextPtA.y,
        depth: nextPtA.depth,
        size: 22,
        bg: sphereBackground(preview.a.nextColor),
        fg: sphereTextColor(preview.a.nextColor),
        glyph: nextSymA,
        ghost: true,
      },
      {
        key: 'split-b',
        x: nextPtB.x,
        y: nextPtB.y,
        depth: nextPtB.depth,
        size: 22,
        bg: sphereBackground(preview.b.nextColor),
        fg: sphereTextColor(preview.b.nextColor),
        glyph: nextSymB,
        ghost: true,
      },
    )
  } else if (preview.kind === 'headon' && preview.collisionColor) {
    items.push({
      key: 'collision',
      x: origin.x,
      y: origin.y,
      depth: origin.depth - 0.5,
      size: 30,
      bg: sphereBackground(preview.collisionColor),
      fg: sphereTextColor(preview.collisionColor),
      glyph: collSym ?? translateSymbol('H', domainLens),
      ghost: true,
    })
  }

  items.sort((u, v) => v.depth - u.depth)

  return (
    <div className="flex flex-col items-center gap-2">
      <div
        aria-label="3D fermion interaction preview"
        style={{ width: size, height: size }}
        className="relative rounded-full border border-border/60 bg-muted/35 shadow-inner"
      >
        <svg width={size} height={size} viewBox={`0 0 ${size} ${size}`} className="pointer-events-none absolute inset-0">
          <circle cx={size / 2} cy={size / 2} r={size * 0.45} fill="none" stroke="currentColor" strokeOpacity={0.08} strokeWidth={1} />
          {refAxes.map((ax, i) => {
            const pNeg = project3D(cam, ax.neg[0], ax.neg[1], ax.neg[2])
            const pPos = project3D(cam, ax.pos[0], ax.pos[1], ax.pos[2])
            return (
              <g key={i}>
                {pNeg && <line x1={origin.x} y1={origin.y} x2={pNeg.x} y2={pNeg.y} stroke={ax.negCol} strokeOpacity={0.32} strokeWidth={1.2} />}
                {pPos && <line x1={origin.x} y1={origin.y} x2={pPos.x} y2={pPos.y} stroke={ax.posCol} strokeOpacity={0.36} strokeWidth={1.2} />}
              </g>
            )
          })}
          {/* Current bond bridge */}
          <line x1={ptA.x} y1={ptA.y} x2={ptB.x} y2={ptB.y} stroke={mixCol} strokeOpacity={0.62} strokeWidth={5.5} strokeLinecap="round" />
          {/* Next rotated bond for discrete spin */}
          {preview.kind === 'spin' && (
            <line
              x1={nextPtA.x}
              y1={nextPtA.y}
              x2={nextPtB.x}
              y2={nextPtB.y}
              stroke={nextMixCol}
              strokeOpacity={0.55}
              strokeWidth={4.5}
              strokeDasharray="4 3"
              strokeLinecap="round"
            />
          )}
          {/* Exact per-boson 1-edge step arrows */}
          {(preview.kind === 'spin' || preview.kind === 'split') && (
            <>
              {drawStepArrow(ptA, nextPtA, colA, 'step-a')}
              {drawStepArrow(ptB, nextPtB, colB, 'step-b')}
            </>
          )}
          {preview.kind === 'static' && !preview.isFrozen && (
            <circle
              cx={origin.x}
              cy={origin.y}
              r={36}
              fill="none"
              stroke={mixCol}
              strokeOpacity={0.55}
              strokeWidth={1.6}
              strokeDasharray="4 4"
            />
          )}
        </svg>

        {items.map(orb => (
          <div
            key={orb.key}
            style={{
              left: orb.x,
              top: orb.y,
              width: orb.size,
              height: orb.size,
              background: orb.bg,
              color: orb.fg,
              opacity: orb.ghost ? 0.88 : 1,
              textShadow: orb.fg.includes('255') ? '0 1px 2px rgba(0,0,0,0.45)' : undefined,
            }}
            className={`pointer-events-none absolute -translate-x-1/2 -translate-y-1/2 inline-flex items-center justify-center rounded-full border border-foreground/20 font-semibold [font-family:STIXGeneral,ui-serif,serif] ${
              orb.ghost
                ? 'text-xs ring-1 ring-dashed ring-foreground/35'
                : orb.focused
                  ? 'text-xs shadow-md ring-2 ring-foreground'
                  : 'text-xs shadow-md'
            }`}
          >
            {orb.glyph}
          </div>
        ))}
      </div>

      {/* Concise Fermion/Composite interaction readout: symbols only, zero axis text */}
      <div className="flex flex-col items-center gap-0.5 text-xs text-muted-foreground">
        {preview.isFrozen ? (
          <div className="flex items-center gap-1.5">
            <span className="font-semibold text-foreground [font-family:STIXGeneral,ui-serif,serif]">
              {curCompSym ?? translateSymbol('v', domainLens)}
            </span>
            <span className="text-[11px]">
              ({symA} + {symB})
            </span>
          </div>
        ) : preview.kind === 'headon' ? (
          <div className="flex items-center gap-1.5">
            <span className="font-semibold text-foreground [font-family:STIXGeneral,ui-serif,serif]">
              {symA} + {symB}
            </span>
            <span>→</span>
            <span className="font-semibold text-foreground [font-family:STIXGeneral,ui-serif,serif]">
              {collSym}
            </span>
          </div>
        ) : preview.kind === 'split' ? (
          <div className="flex items-center gap-1.5 [font-family:STIXGeneral,ui-serif,serif]">
            <span className="font-semibold text-foreground">
              {curCompSym ?? `${symA}+${symB}`}
            </span>
            <span>→</span>
            <span className="font-semibold text-foreground">{nextSymA}</span>
            <span>,</span>
            <span className="font-semibold text-foreground">{nextSymB}</span>
          </div>
        ) : (
          <>
            <div className="flex items-center gap-1.5">
              <span className="font-semibold text-foreground [font-family:STIXGeneral,ui-serif,serif]">
                {curCompSym ?? `${symA}+${symB}`}
              </span>
              <span>{preview.kind === 'spin' ? '→' : '↻'}</span>
              <span className="font-semibold text-foreground [font-family:STIXGeneral,ui-serif,serif]">
                {nextCompSym ?? `${nextSymA}+${nextSymB}`}
              </span>
            </div>
            <span className="text-[11px] [font-family:STIXGeneral,ui-serif,serif]">
              {symA} + {symB} {preview.kind === 'spin' ? '→' : '↻'} {nextSymA} + {nextSymB}
            </span>
          </>
        )}
      </div>
    </div>
  )
}

function EvolutionAndColorControls({
  disabled,
  activeColor,
  activeSymbol,
  domainLens,
  onSelectEvolution,
  onSelectColor,
}: {
  disabled: boolean
  activeColor: PointColor
  activeSymbol?: string
  domainLens: DomainLens
  onSelectEvolution: (ev: Evolution) => void
  onSelectColor: (color: PointColor) => void
}) {
  const activeEv = evolutionGroupForColor(activeColor)
  const allowed = ALLOWED_COLORS_BY_EVOLUTION[activeEv]

  return (
    <div className="flex flex-col items-center gap-3">
      {/* 1. Evolution Picker */}
      <div role="group" aria-label={domainLens === 'math' ? 'Evolution ε₁' : 'Evolution'} className="flex w-full items-center gap-1 rounded-full bg-muted/60 p-1">
        {EVOLUTION_TABS.map(tab => {
          const active = activeEv === tab.id
          return (
            <Button
              key={tab.id}
              type="button"
              variant={active ? 'secondary' : 'ghost'}
              size="xs"
              aria-label={tab.label}
              aria-pressed={active}
              disabled={disabled}
              onClick={() => onSelectEvolution(tab.id)}
              className={`h-7 flex-1 rounded-full text-sm font-medium [font-family:STIXGeneral,serif] ${
                active ? 'shadow-xs' : 'text-muted-foreground'
              }`}
            >
              {tab.glyph}
            </Button>
          )
        })}
      </div>

      {/* 2. Only the 3 colors allowed by that evolution, with domain symbols */}
      <div role="group" aria-label="Allowed colors" className="flex items-center justify-center gap-3.5">
        {allowed.map(color => {
          const rawSym = activeColor === color && activeSymbol ? activeSymbol : COLOR_PARTICLE_SYMBOL[color]
          const shownSym = translateSymbol(rawSym, domainLens)
          const colorLabel = COLOR_LOOKUP.get(color)?.label ?? color
          const shownName = translateName(rawSym, SYMBOL_DISPLAY_NAME[rawSym] ?? rawSym, domainLens)
          return (
            <ParticleOrb
              key={color}
              color={color}
              glyph={shownSym}
              size="lg"
              active={activeColor === color}
              ariaLabel={`${colorLabel} ${shownName}`}
              title={`${colorLabel} ${shownName}`}
              disabled={disabled}
              onClick={() => onSelectColor(color)}
            />
          )
        })}
      </div>
    </div>
  )
}

const DOMAIN_LENS_STORAGE_KEY = 'n-studio-domain-lens'

const PARTICLE_DEFAULT_COLOR: Record<string, PointColor> = {
  higgs: 'gray',
  gluon: 'red',
  photon: 'white',
  'w-boson': 'cyan',
  'z-boson': 'black',
  up: 'red',
}

function createStaticOscillator(): LatticeParticle[] {
  const blue = colorToPol('blue')
  const cyan = colorToPol('cyan')
  const white = colorToPol('white')
  return [
    {
      id: 1,
      symbol: 'g',
      name: 'Gluon',
      spinSymbols: PHYSICS_FWD_SYMBOLS,
      ix: 0,
      iy: 0,
      iz: 0,
      pol: [...blue] as Vec3T,
      phase: 0,
      basePol: [...blue] as Vec3T,
      vel: velFromPol(blue),
      axis: 'z',
      evolution: 'forward',
      lastChromatic: 'blue',
      trail: [],
    },
    {
      id: 2,
      symbol: 'γ',
      name: 'Photon',
      spinSymbols: PHYSICS_BWD_SYMBOLS,
      ix: 0,
      iy: 0,
      iz: -1,
      pol: [...white] as Vec3T,
      phase: 3,
      basePol: [...cyan] as Vec3T,
      vel: [0, 0, 0],
      axis: 'x',
      evolution: 'static',
      lastChromatic: 'cyan',
      trail: [],
    },
  ]
}

type WriteTritColor = 'red' | 'green' | 'blue'

function createMemorySwap(writeColor: WriteTritColor): LatticeParticle[] {
  const probeCoord: Record<WriteTritColor, [number, number, number]> = {
    red: [-1, 0, -1],
    green: [0, -1, -1],
    blue: [0, 0, -2],
  }
  const [px, py, pz] = probeCoord[writeColor]
  const pol = colorToPol(writeColor)
  return [
    ...createStaticOscillator(),
    {
      id: 3,
      symbol: 'g',
      name: 'Gluon',
      spinSymbols: PHYSICS_FWD_SYMBOLS,
      ix: px,
      iy: py,
      iz: pz,
      pol: [...pol] as Vec3T,
      phase: 0,
      basePol: [...pol] as Vec3T,
      vel: velFromPol(pol),
      axis: writeColor === 'red' ? 'x' : writeColor === 'green' ? 'y' : 'z',
      evolution: 'forward',
      lastChromatic: writeColor,
      trail: [],
    },
  ]
}

function particlesForConstruct(id: string, writeColor: WriteTritColor = 'red'): LatticeParticle[] {
  if (id === 'empty') return []
  if (id === 'static-pair') return createStaticOscillator()
  if (id === 'mem-swap') return createMemorySwap(writeColor)
  const entry = CONSTRUCT_BY_ID.get(id) ?? CONSTRUCT_BY_ID.get(DEFAULT_CONSTRUCT_ID)!
  return entry.create()
}

function zoomForConstruct(id: string): number {
  if (id === 'empty') return 5.8
  if (id === 'static-pair') return 8.2
  if (id.startsWith('universe-')) return 10
  if (id === 'mem-swap') return 8.4
  return CONSTRUCT_BY_ID.get(id)?.zoom ?? 7.8
}

export function StudioApp() {
  const [constructId, setConstructId] = useState<string>('periodic-nuclide')
  const [domainLens, setDomainLens] = useState<DomainLens>('physics')
  const [activeZ, setActiveZ] = useState<number>(1)
  const [activeNeutrons, setActiveNeutrons] = useState<number>(1)
  const [includeShells, setIncludeShells] = useState<boolean>(false)
  const [periodicOpen, setPeriodicOpen] = useState<boolean>(true)
  const [swapWriteColor, setSwapWriteColor] = useState<WriteTritColor>('red')
  const [brushColor, setBrushColor] = useState<PointColor>('red')
  const [sidebarOpen, setSidebarOpen] = useState(true)
  const [mobileDrawerOpen, setMobileDrawerOpen] = useState(false)
  const [drawerDragY, setDrawerDragY] = useState(0)
  const drawerDragStartRef = useRef<number | null>(null)
  const [camAngles, setCamAngles] = useState<{ yaw: number; pitch: number }>({
    yaw: DEFAULT_CAM.yaw,
    pitch: DEFAULT_CAM.pitch,
  })
  const handleCameraAngles = useCallback((yaw: number, pitch: number) => {
    setCamAngles({ yaw, pitch })
  }, [])
  const [timeline, renderTimeline] = useState<SimTimeline>(() => createSetup(createNuclideUniverse(1, 1, false)))
  const timelineRef = useRef(timeline)
  const locked = timeline.initial !== null
  const setTimeline = useCallback((next: SimTimeline) => {
    // Commit synchronously for canvas events and timers between React renders.
    timelineRef.current = next
    renderTimeline(next)
  }, [])
  const canEdit = useCallback(() => !locked && timelineRef.current === timeline, [locked, timeline])
  const nextIdRef = useRef<number>(1000)
  const [selectedId, setSelectedId] = useState<number | null>(null)
  const [selectedCluster, setSelectedCluster] = useState<CompositeClusterInfo | null>(null)
  const [selectedPairIds, setSelectedPairIds] = useState<[number, number] | null>(null)
  const [activeSlot, setActiveSlot] = useState<0 | 1>(0)
  const [playbackRate, renderPlaybackRate] = useState(0)
  const rateRef = useRef(0)
  const setPlaybackRate = useCallback((rate: number) => {
    rateRef.current = rate
    renderPlaybackRate(rate)
  }, [])

  // Instantiate the tiny browser WebAssembly runtime shim once on mount
  useEffect(() => {
    let alive = true
    void getNWasmRuntime().then(rt => {
      // A run started before the accelerator is ready keeps its original backend.
      if (!alive || timelineRef.current.initial) return
      attachWasmExports(rt.exports)
    })
    return () => {
      alive = false
    }
  }, [])

  const { particles, flashes } = currentFrame(timeline)

  const selected = selectedId !== null ? particles.find(p => p.id === selectedId) ?? null : null
  const selectedPair: [LatticeParticle, LatticeParticle] | null = (() => {
    if (!selectedPairIds) return null
    const a = particles.find(p => p.id === selectedPairIds[0])
    const b = particles.find(p => p.id === selectedPairIds[1])
    if (!a || !b) return null
    return orderPairMembers(a, b)
  })()
  const selectedPairDist = selectedPair
    ? Math.abs(selectedPair[0].ix - selectedPair[1].ix) +
      Math.abs(selectedPair[0].iy - selectedPair[1].iy) +
      Math.abs(selectedPair[0].iz - selectedPair[1].iz)
    : null
  const activePairBoson = selectedPair ? selectedPair[activeSlot] : null
  const activePairClusterId =
    selectedPair && selectedPairDist === 1
      ? [...selectedPair.map(m => m.id)].sort((a, b) => a - b).join('-')
      : null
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
    ? selectedDisplaySymbol && SYMBOL_DISPLAY_NAME[selectedDisplaySymbol]
      ? SYMBOL_DISPLAY_NAME[selectedDisplaySymbol]
      : selected.name
    : undefined

  const mutateCurrent = useCallback((fn: (prev: LatticeParticle[]) => LatticeParticle[]) => {
    if (!canEdit()) return
    setConstructId(id => id.startsWith('universe-') ? 'universe-setup' : id)
    setTimeline(createSetup(fn(particles)))
  }, [canEdit, particles, setTimeline])

  const advanceTick = useCallback((delta: 1 | -1) => {
    // A queued animation callback must not start a new setup or undo a pause.
    const current = timelineRef.current
    if (!current.initial || Math.sign(rateRef.current) !== delta) return
    const next = advanceRun(current, delta)
    if (next !== current) setTimeline(next)
    if (delta < 0 && next.index === 0) setPlaybackRate(0)
  }, [setTimeline, setPlaybackRate])

  const handleClickParticle = useCallback((id: number) => {
    setPlaybackRate(0)
    setSelectedCluster(null)
    setSelectedPairIds(null)
    setSelectedId(cur => {
      const next = cur === id ? null : id
      if (next !== null && typeof window !== 'undefined' && window.innerWidth < 768) {
        setMobileDrawerOpen(true)
      }
      return next
    })
  }, [setPlaybackRate])

  const handleClickComposite = useCallback((info: CompositeClusterInfo) => {
    setPlaybackRate(0)
    setSelectedId(null)
    if (info.memberIds.length === 2) {
      setSelectedCluster(null)
      const nextPair: [number, number] = [info.memberIds[0], info.memberIds[1]]
      setSelectedPairIds(cur => {
        if (
          cur &&
          ((cur[0] === nextPair[0] && cur[1] === nextPair[1]) ||
            (cur[0] === nextPair[1] && cur[1] === nextPair[0]))
        ) {
          return null
        }
        if (typeof window !== 'undefined' && window.innerWidth < 768) {
          setMobileDrawerOpen(true)
        }
        return nextPair
      })
      setActiveSlot(0)
      return
    }
    setSelectedPairIds(null)
    setSelectedCluster(cur => (cur?.id === info.id ? null : info))
  }, [setPlaybackRate])

  const handleClickEmptySite = useCallback(
    (coord: LatticeCoord) => {
      if (!canEdit()) return
      setPlaybackRate(0)
      setSelectedCluster(null)
      // Large atom presets can already contain IDs above 1000.
      const id = particles.reduce((next, p) => Math.max(next, p.id + 1), nextIdRef.current)
      nextIdRef.current = id + 1
      const base = createParticle(id, coord.ix, coord.iy, coord.iz, brushColor)
      const fresh = applyColorDirection(base, brushColor)
      const existingNeighbors = particles.filter(
        p => Math.abs(p.ix - coord.ix) + Math.abs(p.iy - coord.iy) + Math.abs(p.iz - coord.iz) === 1,
      )
      mutateCurrent(prev => {
        const nextList = [...prev, fresh]
        if (existingNeighbors.length === 1) {
          const nb = existingNeighbors[0]
          return nextList.map(p => (p.id === nb.id || p.id === fresh.id ? { ...p, bondLabel: undefined } : p))
        }
        return nextList
      })
      if (existingNeighbors.length === 1) {
        const ordered = orderPairMembers(existingNeighbors[0], fresh)
        setSelectedId(null)
        setSelectedPairIds([ordered[0].id, ordered[1].id])
        setActiveSlot(ordered[0].id === fresh.id ? 0 : 1)
      } else if (particles.length === 1) {
        const ordered = orderPairMembers(particles[0], fresh)
        setSelectedId(null)
        setSelectedPairIds([ordered[0].id, ordered[1].id])
        setActiveSlot(ordered[0].id === fresh.id ? 0 : 1)
      } else {
        setSelectedPairIds(null)
        setSelectedId(id)
      }
    },
    [canEdit, mutateCurrent, brushColor, particles, setPlaybackRate],
  )

  const handleClearSelection = useCallback(() => {
    setSelectedId(null)
    setSelectedCluster(null)
    setSelectedPairIds(null)
  }, [])

  function removeSelected() {
    if (!canEdit()) return
    if (selectedPair) {
      const ids = new Set([selectedPair[0].id, selectedPair[1].id])
      mutateCurrent(prev => prev.filter(p => !ids.has(p.id)))
      setSelectedPairIds(null)
      return
    }
    if (selectedCluster) {
      const ids = new Set(selectedCluster.memberIds)
      mutateCurrent(prev => prev.filter(p => !ids.has(p.id)))
      setSelectedCluster(null)
      return
    }
    if (!selected) return
    const targetId = selected.id
    mutateCurrent(prev => prev.filter(p => p.id !== targetId))
    setSelectedId(null)
  }

  function swapPairOrder() {
    if (!canEdit()) return
    if (!selectedPair) return
    const [m0, m1] = selectedPair
    mutateCurrent(prev =>
      prev.map(p => {
        if (p.id === m0.id) {
          return {
            ...p,
            pol: [...m1.pol] as Vec3T,
            basePol: [...m1.basePol] as Vec3T,
            phase: m1.phase,
            vel: [...m1.vel] as Vec3T,
            axis: m1.axis,
            evolution: m1.evolution,
            lastChromatic: m1.lastChromatic,
            spinSymbols: m1.spinSymbols,
            symbol: m1.symbol,
            name: m1.name,
            bondLabel: undefined,
          }
        }
        if (p.id === m1.id) {
          return {
            ...p,
            pol: [...m0.pol] as Vec3T,
            basePol: [...m0.basePol] as Vec3T,
            phase: m0.phase,
            vel: [...m0.vel] as Vec3T,
            axis: m0.axis,
            evolution: m0.evolution,
            lastChromatic: m0.lastChromatic,
            spinSymbols: m0.spinSymbols,
            symbol: m0.symbol,
            name: m0.name,
            bondLabel: undefined,
          }
        }
        return p
      }),
    )
    setActiveSlot(s => (s === 0 ? 1 : 0))
  }

  function selectEvolutionGroup(target: Evolution) {
    const curColor = activePadColor ?? brushColor
    const targetBoson = activePairBoson ?? selected
    const lastChromatic: Exclude<PointColor, 'gray'> =
      targetBoson?.lastChromatic ?? (brushColor === 'gray' ? 'red' : brushColor)
    const nextColor = mapColorToEvolutionGroup(curColor, lastChromatic, target)
    selectColorDirection(nextColor)
  }

  function selectColorDirection(color: PointColor) {
    if (!canEdit()) return
    setBrushColor(color)
    if (selectedPair && activePairBoson) {
      const targetId = activePairBoson.id
      const otherId = selectedPair[activeSlot === 0 ? 1 : 0].id
      mutateCurrent(prev =>
        prev.map(p => {
          if (p.id === targetId) return { ...applyColorDirection(p, color), bondLabel: undefined }
          if (p.id === otherId) return { ...p, bondLabel: undefined }
          return p
        }),
      )
      return
    }
    if (selectedCluster) {
      const ids = new Set(selectedCluster.memberIds)
      const pol = colorToPol(color)
      const evolution = evolutionGroupForColor(color)
      const axis: LatticeAxis = pol[0] !== 0 ? 'x' : pol[1] !== 0 ? 'y' : 'z'
      mutateCurrent(prev => prev.map(p => (ids.has(p.id) ? applyColorDirection(p, color) : p)))
      setSelectedCluster(c => (c ? { ...c, pol, vel: velFromPol(pol), evolution, axis } : null))
      return
    }
    if (!selected) return
    const targetId = selected.id
    mutateCurrent(prev => prev.map(p => (p.id === targetId ? applyColorDirection(p, color) : p)))
  }

  function startRun() {
    setPeriodicOpen(false)
    setSelectedCluster(null)
    setTimeline(sealRun(timelineRef.current))
  }

  function togglePlay() {
    if (rateRef.current !== 0) {
      setPlaybackRate(0)
      return
    }
    startRun()
    setPlaybackRate(1)
  }

  function rewind() {
    if (timelineRef.current.index === 0) return
    setSelectedCluster(null)
    const rate = rateRef.current
    setPlaybackRate(rate === -1 ? -2 : rate === -2 ? -4 : -1)
  }

  function fastForward() {
    startRun()
    const rate = rateRef.current
    setPlaybackRate(rate === 2 ? 4 : rate === 4 ? 1 : 2)
  }

  function step(delta: 1 | -1) {
    setSelectedCluster(null)
    setPlaybackRate(0)
    setPeriodicOpen(false)
    setTimeline(advanceRun(timelineRef.current, delta))
  }

  function restoreInitial(editable: boolean) {
    const current = timelineRef.current
    if (!current.initial || current.initial !== timeline.initial) return
    setPlaybackRate(0)
    setSelectedCluster(null)
    const next = editable ? newSetup(current) : resetRun(current)
    setTimeline(next)
    selectInitialParticles(currentFrame(next).particles)
  }

  function selectInitialParticles(ps: LatticeParticle[]) {
    setSelectedPairIds(ps.length === 2 ? [ps[0].id, ps[1].id] : null)
    setSelectedId(ps.length === 1 ? ps[0].id : null)
    setActiveSlot(0)
  }

  function selectSwapWriteColor(nextColor: WriteTritColor) {
    if (!canEdit()) return
    setSwapWriteColor(nextColor)
    selectConstruct('mem-swap', nextColor)
  }

  function loadNuclide(z: number, neutrons: number, shells: boolean) {
    if (!canEdit()) return
    const el = PERIODIC_ELEMENT_BY_Z.get(z) ?? PERIODIC_ELEMENT_BY_Z.get(1)!
    const safeN = Math.max(0, Math.min(200, neutrons))
    handleClearSelection()
    setActiveZ(el.z)
    setActiveNeutrons(safeN)
    setIncludeShells(shells)
    setConstructId('periodic-nuclide')
    setTimeline(createSetup(createNuclideUniverse(el.z, safeN, shells)))
  }

  // Phase pickers prepare the initial conditions. They never seek inside a run.
  function chooseInitialPhase(targetIdx: number) {
    if (!canEdit()) return
    handleClearSelection()
    let ps = isPeriodicMode
      ? createNuclideUniverse(activeZ, activeNeutrons, includeShells)
      : particlesForConstruct(constructId, swapWriteColor)
    for (let i = 0; i < targetIdx; i++) ps = stepLatticeDiscrete(ps).next
    setTimeline(createSetup(ps.map(p => ({ ...p, trail: [] }))))
  }

  function handleSelectPeriodicElement(el: PeriodicElement) {
    loadNuclide(el.z, Math.max(0, el.massNumber - el.z), includeShells)
  }

  function handleToggleShells(next: boolean) {
    loadNuclide(activeZ, activeNeutrons, next)
  }

  function loadUniverse(name: string, rays: LatticeParticle[]) {
    if (!canEdit()) return
    setConstructId('universe-' + name)
    setSelectedCluster(null)
    setTimeline(createSetup(rays))
    selectInitialParticles(rays)
  }

  function selectConstruct(next: string, writeColor = swapWriteColor) {
    if (!canEdit()) return
    setSelectedCluster(null)
    setConstructId(next)
    if (next !== 'empty') setBrushColor(PARTICLE_DEFAULT_COLOR[next] ?? 'red')
    const ps = particlesForConstruct(next, writeColor)
    setTimeline(createSetup(ps))
    selectInitialParticles(ps)
  }

  const noopAnchor = useCallback((_a: AnchorPos | null) => {}, [])
  const activePadColor: PointColor =
    (activePairBoson
      ? polToNamedColor(activePairBoson.pol)
      : selected
        ? selectedColorNow
        : selectedCluster
          ? selectedClusterColorNow
          : brushColor) ?? brushColor
  const previewParticle: LatticeParticle =
    activePairBoson ?? selected ?? applyColorDirection(createParticle(0, 0, 0, 0, activePadColor), activePadColor)
  const previewState = getParticlePreview(previewParticle)
  const fermionPreview =
    selectedPair && selectedPairDist === 1 ? getFermionPreview(selectedPair[0], selectedPair[1]) : null
  const pairSlotA = selectedPair ? getParticlePreview(selectedPair[0]) : null
  const pairSlotB = selectedPair ? getParticlePreview(selectedPair[1]) : null

  const playLabel = !locked ? 'Start' : playbackRate !== 0 ? 'Pause' : 'Play'
  const rateLabel = playbackRate === 0 || playbackRate === 1 ? null : `${playbackRate}×`

  function selectDomainLens(next: (typeof DOMAIN_VIEWS)[number]['id']) {
    setDomainLens(next)
    try {
      window.localStorage.setItem(DOMAIN_LENS_STORAGE_KEY, next)
    } catch {
      // ignore storage errors
    }
  }

  const mobileTriggerLabel =
    fermionPreview && selectedPair
      ? translateName(
          fermionPreview.curSymbol,
          `${translateName(fermionPreview.a.curSymbol, fermionPreview.a.curName, domainLens)} + ${translateName(fermionPreview.b.curSymbol, fermionPreview.b.curName, domainLens)}`,
          domainLens,
        )
      : selected
        ? translateName(selectedDisplaySymbol, selectedDisplayName || 'Point', domainLens)
        : translateName(previewState.curSymbol, previewState.curName, domainLens)
  const mobileTriggerGlyph =
    fermionPreview && selectedPair
      ? (fermionPreview.curSymbol
          ? translateSymbol(fermionPreview.curSymbol, domainLens)
          : `${translateSymbol(fermionPreview.a.curSymbol, domainLens)}+${translateSymbol(fermionPreview.b.curSymbol, domainLens)}`)
      : translateSymbol(selectedDisplaySymbol ?? previewState.curSymbol, domainLens)
  const mobileTriggerBg =
    fermionPreview && selectedPair
      ? blendedPillBackground(fermionPreview.a.curColor, fermionPreview.b.curColor)
      : sphereBackground(activePadColor)
  const mobileTriggerFg =
    fermionPreview && selectedPair
      ? blendedTextColor(fermionPreview.a.curColor, fermionPreview.b.curColor)
      : sphereTextColor(activePadColor)

  function handleDrawerPointerDown(e: React.PointerEvent<HTMLDivElement>) {
    drawerDragStartRef.current = e.clientY
    e.currentTarget.setPointerCapture(e.pointerId)
  }
  function handleDrawerPointerMove(e: React.PointerEvent<HTMLDivElement>) {
    if (drawerDragStartRef.current === null) return
    const dy = Math.max(0, e.clientY - drawerDragStartRef.current)
    setDrawerDragY(dy)
  }
  function handleDrawerPointerEnd() {
    if (drawerDragStartRef.current === null) return
    if (drawerDragY > 56) {
      setMobileDrawerOpen(false)
    }
    drawerDragStartRef.current = null
    setDrawerDragY(0)
  }

  const isMemSwapMode = constructId === 'mem-swap'
  const isProtonMode = constructId === 'proton'
  const isPeriodicMode = constructId === 'periodic-nuclide'
  const isNucleusMode = isPeriodicMode || NUCLEUS_CONSTRUCT_IDS.has(constructId)
  const activePeriodicEl = PERIODIC_ELEMENT_BY_Z.get(activeZ) ?? PERIODIC_ELEMENT_BY_Z.get(1)!
  const activeMassNumber = activePeriodicEl.z + activeNeutrons
  const activeNuclideSym = nuclideSymbol(activeMassNumber, activePeriodicEl.symbol)
  const activeNuclideName =
    activePeriodicEl.z === 1 && activeNeutrons === 0
      ? 'Protium'
      : activePeriodicEl.z === 1 && activeNeutrons === 1
        ? 'Deuterium'
        : activePeriodicEl.z === 1 && activeNeutrons === 2
          ? 'Tritium'
          : `${activePeriodicEl.name}-${activeMassNumber}`
  const tickNow = timeline.tick
  const protonPhaseIdx = (() => {
    if (!isProtonMode) return 0
    const owner = particles.find(p => p.hadronLabel)
    return owner ? ((owner.phase % 4) + 4) % 4 : ((tickNow % 4) + 4) % 4
  })()
  const activeProtonStop = PROTON_CYCLE[protonPhaseIdx] ?? PROTON_CYCLE[0]
  const nucleusPhaseIdx = (() => {
    if (!isNucleusMode) return 0
    const owner = particles.find(p => p.elementLabel) ?? particles.find(p => p.hadronLabel)
    return owner ? ((owner.phase % 4) + 4) % 4 : ((tickNow % 4) + 4) % 4
  })()
  const activeNuclideStops = (() => {
    const supA = toSuperscript(activeMassNumber)
    if (activePeriodicEl.z === 1 && activeNeutrons === 0 && !includeShells) {
      return [
        { sym: 'p', label: 'Proton (¹H core)' },
        { sym: 'β', label: 'Beta' },
        { sym: 'n', label: 'Neutron' },
        { sym: 'β⁺', label: 'Positron' },
      ]
    }
    return [
      { sym: activeNuclideSym, label: activeNuclideName },
      { sym: `${supA}β`, label: `${activeNuclideName} · β` },
      { sym: `${activeNuclideSym}′`, label: `${activeNuclideName} · Swap` },
      { sym: `${supA}β⁺`, label: `${activeNuclideName} · β⁺` },
    ]
  })()
  const activeCameraZoom = isPeriodicMode
    ? zoomForNuclide(activeZ, activeNeutrons, includeShells)
    : zoomForConstruct(constructId)
  const activeCameraKey = isPeriodicMode
    ? `nuclide-${activeZ}-${activeNeutrons}-${includeShells ? 'atom' : 'core'}`
    : constructId
  // Derive live stored trit & emitted readout trit directly from the actual simulated particles
  const swapReadout = (() => {
    if (!isMemSwapMode || particles.length === 0) return null
    const anchor = particles.find(p => p.spinSymbols?.[0] === 'W')
    if (!anchor) return null
    const fwdParticles = particles.filter(p => p.id !== anchor.id)
    let stored: LatticeParticle | null = null
    let bestD = Infinity
    for (const f of fwdParticles) {
      const d = Math.abs(f.ix - anchor.ix) + Math.abs(f.iy - anchor.iy) + Math.abs(f.iz - anchor.iz)
      if (d < bestD) {
        bestD = d
        stored = f
      }
    }
    const emitted = fwdParticles.find(f => f.id !== stored?.id) ?? null
    const storedColor = stored ? polToNamedColor(stored.basePol) : null
    const emittedColor = emitted ? polToNamedColor(emitted.basePol) : null
    return {
      storedColor,
      emittedColor,
      swapped: tickNow >= 1,
    }
  })()

  const layer1Glyph = domainLens === 'math' ? 'ℙ₁¹' : domainLens === 'compute' ? '𝒰₁¹' : 'σ₁¹'
  const patternLabels = PATTERN_LABELS[domainLens]

  const inspectorControls = (onClose: () => void, isMobile: boolean) => (
    <>
      <div className="flex items-center gap-1.5">
        <div role="group" aria-label="Domain view" className="flex flex-1 items-center gap-0.5 rounded-full bg-muted/60 p-0.5">
          {DOMAIN_VIEWS.map(tab => (
            <Button
              key={tab.id}
              type="button"
              variant={domainLens === tab.id ? 'secondary' : 'ghost'}
              size="xs"
              aria-label={tab.title}
              aria-pressed={domainLens === tab.id}
              title={tab.title}
              onClick={() => selectDomainLens(tab.id)}
              className={`h-7 flex-1 rounded-full text-sm font-semibold [font-family:STIXGeneral,ui-serif,serif] md:h-6 md:text-xs ${
                domainLens === tab.id ? 'shadow-xs' : 'text-muted-foreground'
              }`}
            >
              {tab.glyph}
            </Button>
          ))}
        </div>
        <Button
          type="button"
          variant="ghost"
          size="icon-xs"
          aria-label={isMobile ? 'Close drawer' : 'Hide sidebar'}
          onClick={onClose}
          className="size-7 shrink-0 rounded-full text-muted-foreground hover:text-foreground md:size-6"
        >
          {isMobile ? <X className="size-4" /> : <PanelRight className="size-3.5" />}
        </Button>
      </div>

      {/* Pattern switcher */}
      <div role="group" aria-label="Pattern" className="flex w-full items-center gap-0.5 rounded-full bg-muted/60 p-0.5">
        <Button
          type="button"
          variant={constructId === 'static-pair' ? 'secondary' : 'ghost'}
          size="xs"
          aria-label={patternLabels.bound.name}
          aria-pressed={constructId === 'static-pair'}
          title={patternLabels.bound.name}
          disabled={locked}
          onClick={() => selectConstruct('static-pair')}
          className={`h-7 flex-1 rounded-full text-sm font-semibold [font-family:STIXGeneral,ui-serif,serif] md:h-6 md:text-xs ${
            constructId === 'static-pair' ? 'shadow-xs' : 'text-muted-foreground'
          } ${patternLabels.bound.italic ? 'italic' : ''}`}
        >
          {patternLabels.bound.sym}
        </Button>
        <Button
          type="button"
          variant={constructId === 'gluon' ? 'secondary' : 'ghost'}
          size="xs"
          aria-label={patternLabels.free.name}
          aria-pressed={constructId === 'gluon'}
          title={patternLabels.free.name}
          disabled={locked}
          onClick={() => selectConstruct('gluon')}
          className={`h-7 flex-1 rounded-full text-sm font-semibold [font-family:STIXGeneral,ui-serif,serif] md:h-6 md:text-xs ${
            constructId === 'gluon' ? 'shadow-xs' : 'text-muted-foreground'
          } ${patternLabels.free.italic ? 'italic' : ''}`}
        >
          {patternLabels.free.sym}
        </Button>
        {domainLens === 'compute' && (
          <Button
            type="button"
            variant={constructId === 'mem-swap' ? 'secondary' : 'ghost'}
            size="xs"
            aria-label="Memory Read / Write / Swap"
            aria-pressed={constructId === 'mem-swap'}
            title="Memory Read / Write / Swap (XCHG)"
            disabled={locked}
            onClick={() => selectConstruct('mem-swap')}
            className={`h-7 flex-1 rounded-full text-sm font-semibold [font-family:STIXGeneral,ui-serif,serif] md:h-6 md:text-xs ${
              constructId === 'mem-swap' ? 'shadow-xs' : 'text-muted-foreground'
            }`}
          >
            ⇄
          </Button>
        )}
        <Button
          type="button"
          variant={constructId === 'proton' ? 'secondary' : 'ghost'}
          size="xs"
          aria-label={patternLabels.hadron.name}
          aria-pressed={constructId === 'proton'}
          title={patternLabels.hadron.name}
          disabled={locked}
          onClick={() => selectConstruct('proton')}
          className={`h-7 flex-1 rounded-full text-sm font-semibold [font-family:STIXGeneral,ui-serif,serif] md:h-6 md:text-xs ${
            constructId === 'proton' ? 'shadow-xs' : 'text-muted-foreground'
          } ${patternLabels.hadron.italic ? 'italic' : ''}`}
        >
          {patternLabels.hadron.sym}
        </Button>
        <Button
          type="button"
          variant={isNucleusMode ? 'secondary' : 'ghost'}
          size="xs"
          aria-label={patternLabels.nucleus.name}
          aria-pressed={isNucleusMode}
          title={patternLabels.nucleus.name}
          disabled={locked}
          onClick={() => loadNuclide(activeZ, activeNeutrons, includeShells)}
          className={`h-7 flex-1 rounded-full text-sm font-semibold [font-family:STIXGeneral,ui-serif,serif] md:h-6 md:text-xs ${
            isNucleusMode ? 'shadow-xs' : 'text-muted-foreground'
          } ${patternLabels.nucleus.italic ? 'italic' : ''}`}
        >
          {domainLens === 'physics' ? activeNuclideSym : patternLabels.nucleus.sym}
        </Button>
      </div>

      <div className="flex items-center gap-1.5">
        <Button
          type="button"
          aria-label="Mixed Prime"
          variant="outline"
          size="sm"
          disabled={locked}
          onClick={() => loadUniverse('approach', parseUniverse(MIXED_PRIME_SOURCE))}
          className="flex-1 gap-1.5 rounded-full text-xs"
        >
          <span className="font-semibold [font-family:STIXGeneral,ui-serif,serif]">ℙ₁¹</span>
          Mixed Prime
        </Button>
        <UniverseDialog
          locked={locked}
          name={constructId.startsWith('universe-') ? constructId.slice(9) : 'setup'}
          initial={timeline.initial?.particles ?? particles}
          onLoad={loadUniverse}
        />
      </div>

      {/* Periodic Table + Core/Atom + Isotope stepper */}
      {isNucleusMode && (
        <div className="flex flex-col gap-2 rounded-2xl border border-border/60 bg-muted/35 p-2.5">
          <div className="flex items-center justify-between gap-1.5">
            <div className="flex min-w-0 items-baseline gap-1.5 text-xs">
              <span className="truncate font-semibold text-foreground">{activeNuclideName}</span>
              <span className="shrink-0 font-semibold text-muted-foreground [font-family:STIXGeneral,ui-serif,serif]">
                {activeNuclideSym}
              </span>
            </div>
            <Button
              type="button"
              variant="secondary"
              size="xs"
              disabled={locked}
              onClick={() => setPeriodicOpen(true)}
              className="h-6 shrink-0 gap-1 rounded-full px-2 text-[11px] font-medium shadow-xs"
            >
              <Grid3X3 className="size-3" />
              Table
            </Button>
          </div>

          <div className="flex items-center justify-between gap-1.5 text-[11px] text-muted-foreground">
            <span className="font-mono">
              {activePeriodicEl.z}p · {activeNeutrons}n
              {includeShells ? ` · ${activePeriodicEl.z}β` : ''}
            </span>
            <div className="flex items-center gap-0.5">
              <Button
                type="button"
                variant="ghost"
                size="icon-xs"
                aria-label="Remove neutron"
                title="Remove neutron (-n)"
                disabled={locked || activeNeutrons <= 0}
                onClick={() => loadNuclide(activeZ, activeNeutrons - 1, includeShells)}
                className="size-5 rounded-full"
              >
                <Minus className="size-3" />
              </Button>
              <span className="px-1 font-mono text-[10px]">n</span>
              <Button
                type="button"
                variant="ghost"
                size="icon-xs"
                aria-label="Add neutron"
                title="Add neutron (+n)"
                disabled={locked}
                onClick={() => loadNuclide(activeZ, activeNeutrons + 1, includeShells)}
                className="size-5 rounded-full"
              >
                <Plus className="size-3" />
              </Button>
            </div>
          </div>

          <div role="group" aria-label="Core or Atom view" className="flex items-center gap-0.5 rounded-full bg-background/60 p-0.5">
            <Button
              type="button"
              variant={!includeShells ? 'secondary' : 'ghost'}
              size="xs"
              disabled={locked}
              onClick={() => handleToggleShells(false)}
              className={`h-6 flex-1 rounded-full text-[11px] font-medium ${!includeShells ? 'shadow-xs text-foreground' : 'text-muted-foreground'}`}
            >
              Core ({activeMassNumber * 4})
            </Button>
            <Button
              type="button"
              variant={includeShells ? 'secondary' : 'ghost'}
              size="xs"
              disabled={locked}
              onClick={() => handleToggleShells(true)}
              className={`h-6 flex-1 rounded-full text-[11px] font-medium ${includeShells ? 'shadow-xs text-foreground' : 'text-muted-foreground'}`}
            >
              Atom (+β)
            </Button>
          </div>

          <div role="group" aria-label="Nucleus cycle" className="flex items-center gap-0.5 rounded-full bg-background/60 p-0.5">
            {activeNuclideStops.map((stop, idx) => {
              const active = idx === nucleusPhaseIdx
              const stopSym = translateSymbol(stop.sym, domainLens)
              return (
                <Button
                  key={idx}
                  type="button"
                  variant={active ? 'secondary' : 'ghost'}
                  size="xs"
                  aria-label={stop.label}
                  aria-pressed={active}
                  title={stop.label}
                  disabled={locked}
                  onClick={() => chooseInitialPhase(idx)}
                  className={`h-6 flex-1 rounded-full px-1 text-[10px] font-semibold [font-family:STIXGeneral,ui-serif,serif] ${
                    active ? 'shadow-xs text-foreground' : 'text-muted-foreground'
                  }`}
                >
                  {stopSym}
                </Button>
              )
            })}
          </div>
        </div>
      )}

      {/* Live Hadron / Proton 4-tick cycle panel: p -> β -> n -> β⁺ */}
      {isProtonMode && (
        <div className="flex flex-col gap-2 rounded-2xl border border-border/60 bg-muted/35 p-2.5">
          <div className="flex items-center justify-between text-xs">
            <div className="flex items-baseline gap-1.5">
              <span className="font-semibold text-foreground">
                {translateName(activeProtonStop.sym, activeProtonStop.name, domainLens)}
              </span>
              <span className="font-semibold text-muted-foreground [font-family:STIXGeneral,ui-serif,serif]">
                {translateSymbol(activeProtonStop.sym, domainLens)}
              </span>
            </div>
            <span className="text-[11px] text-muted-foreground [font-family:STIXGeneral,ui-serif,serif]">
              {translateSymbol(activeProtonStop.pairA, domainLens)} + {translateSymbol(activeProtonStop.pairB, domainLens)}
            </span>
          </div>

          <div role="group" aria-label="Hadron cycle" className="flex items-center gap-0.5 rounded-full bg-background/60 p-0.5">
            {PROTON_CYCLE.map(stop => {
              const active = stop.phaseOffset === protonPhaseIdx
              const stopSym = translateSymbol(stop.sym, domainLens)
              const stopName = translateName(stop.sym, stop.name, domainLens)
              return (
                <Button
                  key={stop.sym}
                  type="button"
                  variant={active ? 'secondary' : 'ghost'}
                  size="xs"
                  aria-label={stopName}
                  aria-pressed={active}
                  title={stopName}
                  disabled={locked}
                  onClick={() => chooseInitialPhase(stop.phaseOffset)}
                  className={`h-6 flex-1 rounded-full text-xs font-semibold [font-family:STIXGeneral,ui-serif,serif] ${
                    active ? 'shadow-xs text-foreground' : 'text-muted-foreground'
                  }`}
                >
                  {stopSym}
                </Button>
              )
            })}
          </div>
        </div>
      )}

      {/* Live Atomic Memory Read / Write / Swap Panel */}
      {isMemSwapMode && (
        <div className="flex flex-col gap-2.5 rounded-2xl border border-border/60 bg-muted/35 p-2.5">
          <div className="flex items-center justify-between text-xs">
            <span className="font-semibold text-foreground">
              {swapWriteColor === 'blue' ? 'Read μ' : 'Write / Swap μ'}
            </span>
            <span className="font-mono text-[10px] text-muted-foreground">t = {tickNow}</span>
          </div>

          <div className="flex items-center justify-center gap-3">
            {(['red', 'green', 'blue'] as const).map(col => (
              <ParticleOrb
                key={col}
                color={col}
                glyph={translateSymbol('g', domainLens)}
                size="md"
                active={swapWriteColor === col}
                ariaLabel={`Write ${col}`}
                title={col === 'blue' ? 'Read (Blue -> Blue)' : `Write ${col} (swap with Blue)`}
                disabled={locked}
                onClick={() => selectSwapWriteColor(col)}
              />
            ))}
          </div>

          {swapReadout && (
            <div className="grid grid-cols-2 gap-1 font-mono text-[10px]">
              <div className="flex items-center justify-between rounded-lg border border-border/50 bg-background/70 px-2 py-1">
                <span className="text-muted-foreground">μ</span>
                <span className="font-semibold capitalize text-foreground">
                  {swapReadout.storedColor ?? '—'}
                </span>
              </div>
              <div className="flex items-center justify-between rounded-lg border border-border/50 bg-background/70 px-2 py-1">
                <span className="text-muted-foreground">{swapReadout.swapped ? 'out λ' : 'in λ'}</span>
                <span className="font-semibold capitalize text-foreground">
                  {swapReadout.emittedColor ?? '—'}
                </span>
              </div>
            </div>
          )}
        </div>
      )}

      {/* Selected interaction / particle header */}
      <div className="flex items-center justify-between gap-2 text-xs">
        {fermionPreview && selectedPair ? (
          <div className="flex min-w-0 flex-col">
            <div className="flex items-baseline gap-1.5">
              <span className="truncate font-semibold text-foreground">
                {translateName(
                  fermionPreview.curSymbol,
                  `${translateName(fermionPreview.a.curSymbol, fermionPreview.a.curName, domainLens)} + ${translateName(fermionPreview.b.curSymbol, fermionPreview.b.curName, domainLens)}`,
                  domainLens,
                )}
              </span>
              {fermionPreview.curSymbol && (
                <span className="font-semibold text-muted-foreground [font-family:STIXGeneral,ui-serif,serif]">
                  {translateSymbol(fermionPreview.curSymbol, domainLens)}
                </span>
              )}
            </div>
            <div className="flex items-baseline gap-2 text-muted-foreground">
              <span className="text-[11px] [font-family:STIXGeneral,ui-serif,serif]">
                {translateSymbol(fermionPreview.a.curSymbol, domainLens)} + {translateSymbol(fermionPreview.b.curSymbol, domainLens)}
              </span>
              <span className="font-mono text-[10px]">d = {selectedPairDist}</span>
            </div>
          </div>
        ) : selectedPair && pairSlotA && pairSlotB ? (
          <div className="flex min-w-0 flex-col">
            <div className="flex items-baseline gap-1.5">
              <span className="truncate font-semibold text-foreground [font-family:STIXGeneral,ui-serif,serif]">
                {translateSymbol(pairSlotA.curSymbol, domainLens)} + {translateSymbol(pairSlotB.curSymbol, domainLens)}
              </span>
              <span className="font-mono text-[10px] text-muted-foreground">d = {selectedPairDist}</span>
            </div>
            <span className="truncate text-[10px] text-muted-foreground">
              {translateName(pairSlotA.curSymbol, pairSlotA.curName, domainLens)} · {translateName(pairSlotB.curSymbol, pairSlotB.curName, domainLens)}
            </span>
          </div>
        ) : selectedCluster ? (
          <div className="flex min-w-0 flex-col">
            <div className="flex items-baseline gap-1.5">
              <span className="truncate font-semibold text-foreground">
                {selectedCluster.displayName ||
                  translateName(
                    selectedCluster.symbol,
                    (selectedCluster.symbol && (ELEMENT_NAMES[selectedCluster.symbol] || COMPOSITE_NAMES[selectedCluster.symbol])) || 'Composite',
                    domainLens,
                  )}
              </span>
              {selectedCluster.symbol && (
                <span className="font-mono text-muted-foreground">
                  {translateSymbol(selectedCluster.symbol, domainLens)}
                </span>
              )}
            </div>
            <span className="font-mono text-[10px] text-muted-foreground">
              {selectedCluster.memberSymbols.map(s => translateSymbol(s, domainLens)).join(' + ')}
            </span>
          </div>
        ) : selected ? (
          <div className="flex min-w-0 flex-col">
            <div className="flex items-baseline gap-1.5">
              <span className="truncate font-semibold text-foreground">
                {translateName(selectedDisplaySymbol, selectedDisplayName || 'Point', domainLens)}
              </span>
              {selectedDisplaySymbol && (
                <span className="font-semibold text-muted-foreground [font-family:STIXGeneral,ui-serif,serif]">
                  {translateSymbol(selectedDisplaySymbol, domainLens)}
                </span>
              )}
            </div>
            <span className="font-mono text-[10px] text-muted-foreground">
              ({selected.ix}, {selected.iy}, {selected.iz})
            </span>
          </div>
        ) : (
          <div className="flex min-w-0 flex-col">
            <span className="font-semibold text-foreground">
              {locked ? 'Inspect' : translateName(previewState.curSymbol, previewState.curName, domainLens)}
            </span>
            <span className="text-[10px] text-muted-foreground">
              {locked ? 'Select a particle' : 'Tap any lattice dot'}
            </span>
          </div>
        )}

        <div className="flex shrink-0 items-center gap-0.5">
          {(selected || selectedPair || selectedCluster) && (
            <Button
              type="button"
              variant="ghost"
              size="icon-xs"
              aria-label="Remove selected"
              disabled={locked}
              onClick={removeSelected}
              className="size-7 rounded-full text-muted-foreground hover:text-destructive md:size-6"
            >
              <Trash2 className="size-3.5" />
            </Button>
          )}
          {particles.length > 0 ? (
            <Button
              type="button"
              variant="ghost"
              size="xs"
              disabled={locked}
              onClick={() => selectConstruct('empty')}
              className="h-7 rounded-full px-2 text-xs text-muted-foreground hover:text-foreground md:h-6 md:px-1.5 md:text-[11px]"
            >
              Clear
            </Button>
          ) : (
            <Button
              type="button"
              variant="ghost"
              size="xs"
              aria-label={patternLabels.bound.name}
              title={patternLabels.bound.name}
              disabled={locked}
              onClick={() => selectConstruct('static-pair')}
              className={`h-7 rounded-full px-2 text-sm font-semibold text-muted-foreground hover:text-foreground [font-family:STIXGeneral,ui-serif,serif] md:h-6 md:px-1.5 md:text-xs ${patternLabels.bound.italic ? 'italic' : ''}`}
            >
              {patternLabels.bound.sym}
            </Button>
          )}
        </div>
      </div>

      {selectedPair && (
        <div aria-label="Particle positions" className="flex justify-evenly gap-2 font-mono text-[11px] text-muted-foreground">
          {selectedPair.map(p => <span key={p.id}>({p.ix}, {p.iy}, {p.iz})</span>)}
        </div>
      )}

      {/* When inspecting an interaction pair: pick which boson to tune or swap order */}
      {selectedPair && pairSlotA && pairSlotB && (
        <div className="flex items-center justify-center gap-3 rounded-2xl bg-muted/40 py-2">
          <ParticleOrb
            color={pairSlotA.curColor}
            glyph={translateSymbol(pairSlotA.curSymbol, domainLens)}
            size="md"
            active={activeSlot === 0}
            ariaLabel={`${layer1Glyph} 1 (${translateName(pairSlotA.curSymbol, pairSlotA.curName, domainLens)})`}
            title={`${layer1Glyph} 1: ${translateName(pairSlotA.curSymbol, pairSlotA.curName, domainLens)}`}
            onClick={() => setActiveSlot(0)}
          />
          <Button
            type="button"
            variant="ghost"
            size="icon-xs"
            aria-label="Swap order"
            title="Swap order"
            disabled={locked}
            onClick={swapPairOrder}
            className="size-7 rounded-full text-muted-foreground hover:text-foreground"
          >
            <ArrowLeftRight className="size-3.5" />
          </Button>
          <ParticleOrb
            color={pairSlotB.curColor}
            glyph={translateSymbol(pairSlotB.curSymbol, domainLens)}
            size="md"
            active={activeSlot === 1}
            ariaLabel={`${layer1Glyph} 2 (${translateName(pairSlotB.curSymbol, pairSlotB.curName, domainLens)})`}
            title={`${layer1Glyph} 2: ${translateName(pairSlotB.curSymbol, pairSlotB.curName, domainLens)}`}
            onClick={() => setActiveSlot(1)}
          />
        </div>
      )}

      {(!locked || selected || selectedPair) && (
        <>
          <EvolutionAndColorControls
            disabled={locked}
            activeColor={activePadColor}
            activeSymbol={previewState.curSymbol}
            domainLens={domainLens}
            onSelectEvolution={selectEvolutionGroup}
            onSelectColor={selectColorDirection}
          />

          <div className="h-px bg-border/70" />

          {particles.length > (fermionPreview ? 2 : 1) && (
            <span className="text-center text-[11px] text-muted-foreground">
              {fermionPreview ? 'Pair in isolation' : 'Particle in isolation'}
            </span>
          )}
          {fermionPreview ? (
            <CadFermionPreview yaw={camAngles.yaw} pitch={camAngles.pitch} preview={fermionPreview} activeSlot={activeSlot} domainLens={domainLens} />
          ) : (
            <CadParticlePreview yaw={camAngles.yaw} pitch={camAngles.pitch} preview={previewState} domainLens={domainLens} />
          )}
        </>
      )}
    </>
  )

  return (
    <div id="studio" data-view="sandbox" data-locked={locked} data-tick={tickNow} className="relative flex min-h-0 flex-1 overflow-hidden">
      <div className="relative min-h-0 min-w-0 flex-1 overflow-hidden select-none">
        <PointSandbox
          particles={particles}
          flashes={flashes}
          selectedId={selectedId}
          selectedClusterId={activePairClusterId ?? selectedCluster?.id ?? null}
          domainLens={domainLens}
          initialZoom={activeCameraZoom}
          cameraKey={activeCameraKey}
          playbackRate={playbackRate}
          onAdvanceTick={advanceTick}
          onClickParticle={handleClickParticle}
          onClickComposite={handleClickComposite}
          onClickEmptySite={locked ? undefined : handleClickEmptySite}
          onClearSelection={handleClearSelection}
          onUpdateAnchor={noopAnchor}
          onCameraAngles={handleCameraAngles}
        />

        {/* Desktop collapsed sidebar button */}
        {!sidebarOpen && (
          <div className="pointer-events-auto absolute top-3 right-3 z-20 hidden md:block">
            <Button
              type="button"
              variant="secondary"
              size="icon-xs"
              aria-label="Show sidebar"
              onClick={() => setSidebarOpen(true)}
              className="size-8 rounded-full border bg-popover/90 shadow-xs backdrop-blur-md"
            >
              <PanelRight className="size-4" />
            </Button>
          </div>
        )}

        {/* Mobile floating drawer trigger pill (top-right, keeps full canvas clear) */}
        {!mobileDrawerOpen && (
          <div className="pointer-events-auto absolute top-3 right-3 z-20 md:hidden">
            <button
              type="button"
              aria-label="Open particle controls"
              onClick={() => setMobileDrawerOpen(true)}
              className="flex items-center gap-2 rounded-full border bg-popover/92 py-1 pr-2.5 pl-1.5 text-xs font-medium text-popover-foreground shadow-sm backdrop-blur-md active:scale-95"
            >
              <span
                style={{ background: mobileTriggerBg, color: mobileTriggerFg }}
                className="inline-flex size-6 items-center justify-center rounded-full border border-foreground/20 text-[11px] font-semibold [font-family:STIXGeneral,ui-serif,serif]"
              >
                {mobileTriggerGlyph}
              </span>
              <span className="max-w-32 truncate">
                {selectedPair && !fermionPreview ? `d = ${selectedPairDist}` : locked && !selected && !selectedPair ? 'Inspect' : mobileTriggerLabel}
              </span>
              <ChevronUp className="size-3.5 text-muted-foreground" />
            </button>
          </div>
        )}

        <div
          role="group"
          aria-label="Playback controls"
          onPointerDown={e => e.stopPropagation()}
          onMouseDown={e => e.preventDefault()}
          className="pointer-events-auto absolute bottom-[max(1rem,env(safe-area-inset-bottom))] left-1/2 z-40 flex min-w-64 -translate-x-1/2 flex-col items-center gap-1 rounded-3xl border bg-popover/95 p-2 text-popover-foreground shadow-sm backdrop-blur-md"
        >
          <div className="flex h-6 w-full items-center gap-2 px-2 text-[11px] font-medium">
            <span className="flex items-center gap-1">
              {locked ? <LockKeyhole className="size-3" /> : <LockKeyholeOpen className="size-3" />}
              {locked ? 'Locked' : 'Setup'}
            </span>
            <span className="font-mono text-muted-foreground tabular-nums">Tick {tickNow}</span>
            {!locked && <span className="ml-auto text-muted-foreground">Start locks edits</span>}
            {rateLabel && <span className="font-mono text-muted-foreground">{rateLabel}</span>}
            {locked && (
              <Button
                type="button"
                variant="secondary"
                size="xs"
                title="Return to your initial particles and edit them"
                onClick={() => restoreInitial(true)}
                className="ml-auto rounded-full text-[11px]"
              >
                New setup
              </Button>
            )}
          </div>
          <div className="flex items-center gap-1">
            <Button
              type="button"
              variant="ghost"
              size="icon-xs"
              aria-label="Reset time"
              title="Return to tick zero"
              disabled={!locked}
              onClick={() => restoreInitial(false)}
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
              disabled={timeline.index === 0}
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
              disabled={timeline.index === 0}
              onClick={() => step(-1)}
              className="size-8 rounded-full"
            >
              <SkipBack className="size-3.5" />
            </Button>
            <Button
              type="button"
              variant="default"
              size="icon"
              aria-label={playLabel}
              title={locked ? playLabel : 'Lock the initial setup and run'}
              aria-pressed={playbackRate !== 0}
              onClick={togglePlay}
              className="h-9 w-20 gap-1.5 rounded-full text-xs"
            >
              {playbackRate !== 0 ? <Pause className="size-3.5" /> : <Play className="size-3.5" />}
              {playLabel}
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
          </div>
        </div>
      </div>

      {/* Desktop Right Sidebar */}
      {sidebarOpen && (
        <aside className="z-20 hidden w-64 shrink-0 flex-col gap-3.5 overflow-y-auto border-l bg-popover/95 p-3.5 text-popover-foreground backdrop-blur-md md:flex">
          {inspectorControls(() => setSidebarOpen(false), false)}
        </aside>
      )}

      {/* Mobile Bottom Drawer */}
      {mobileDrawerOpen && (
        <div className="fixed inset-0 z-30 flex flex-col justify-end pb-[calc(6rem+max(1rem,env(safe-area-inset-bottom)))] md:hidden">
          <button
            type="button"
            aria-label="Dismiss drawer"
            onClick={() => setMobileDrawerOpen(false)}
            className="absolute inset-0 bg-black/25 backdrop-blur-[1px]"
          />
          <div
            role="dialog"
            aria-label="Particle controls"
            onPointerDown={e => e.stopPropagation()}
            style={{ transform: drawerDragY > 0 ? `translateY(${drawerDragY}px)` : undefined }}
            className="relative mx-2 flex max-h-[75dvh] flex-col gap-3 overflow-y-auto rounded-3xl border bg-popover/98 px-4 pt-2 pb-4 text-popover-foreground shadow-2xl backdrop-blur-xl transition-transform"
          >
            {/* Swipe-down drag handle */}
            <div
              onPointerDown={handleDrawerPointerDown}
              onPointerMove={handleDrawerPointerMove}
              onPointerUp={handleDrawerPointerEnd}
              onPointerCancel={handleDrawerPointerEnd}
              className="flex touch-none justify-center py-1.5"
            >
              <div className="h-1.5 w-11 rounded-full bg-muted-foreground/30" />
            </div>
            {inspectorControls(() => setMobileDrawerOpen(false), true)}
          </div>
        </div>
      )}

      <PeriodicTableModal
        open={!locked && periodicOpen}
        activeZ={activeZ}
        includeShells={includeShells}
        onToggleShells={handleToggleShells}
        onSelectElement={handleSelectPeriodicElement}
        onClose={() => setPeriodicOpen(false)}
      />
    </div>
  )
}
