import { stepLatticeDiscrete, type LatticeParticle } from './lattice.ts'

const HISTORY_LIMIT = 500

type Snapshot = {
  particles: LatticeParticle[]
  flashes: ReturnType<typeof stepLatticeDiscrete>['flashes']
}

export interface SimTimeline {
  // A separate seed keeps the run locked even at tick zero and survives history eviction.
  initial: Snapshot | null
  frames: Snapshot[]
  index: number
  tick: number
}

export function createSetup(particles: LatticeParticle[]): SimTimeline {
  return { initial: null, frames: [{ particles, flashes: [] }], index: 0, tick: 0 }
}

export function currentFrame(run: SimTimeline): Snapshot {
  return run.frames[run.index]
}

export function sealRun(run: SimTimeline): SimTimeline {
  if (run.initial) return run
  const initial = structuredClone(currentFrame(run))
  return { initial, frames: [initial], index: 0, tick: 0 }
}

export function advanceRun(run: SimTimeline, delta: 1 | -1): SimTimeline {
  if (delta === -1) {
    if (run.index === 0) return run
    return { ...run, index: run.index - 1, tick: run.tick - 1 }
  }
  const sealed = sealRun(run)
  if (sealed.index + 1 < sealed.frames.length) {
    return { ...sealed, index: sealed.index + 1, tick: sealed.tick + 1 }
  }
  const { next, flashes } = stepLatticeDiscrete(currentFrame(sealed).particles)
  const frames = sealed.frames.slice(1 - HISTORY_LIMIT)
  frames.push({ particles: next, flashes })
  return { ...sealed, frames, index: frames.length - 1, tick: sealed.tick + 1 }
}

export function resetRun(run: SimTimeline): SimTimeline {
  if (!run.initial) return run
  return { initial: run.initial, frames: [run.initial], index: 0, tick: 0 }
}

export function newSetup(run: SimTimeline): SimTimeline {
  return run.initial ? createSetup(structuredClone(run.initial.particles)) : run
}
