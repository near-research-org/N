import type { PhotonScene } from '../../tools/photon.ts'
import type { Collision, HurwitzScene, OpticalEvent } from './photon.ts'
import type { Trial } from './encounter.ts'

type SymbolSource = Pick<HurwitzScene, 'hurwitz' | 'feedback'> & {
  kind: 'primeWave', id: string, title: string
}
export type NeutrinoScene = {kind: 'neutrino', id: string, title: string, selection?: never}
export type WaveScene = PhotonScene & {position?: number[]}
export type DisplayScene = NeutrinoScene | WaveScene | (SymbolSource & HurwitzScene)
export type Experiment = Trial & {label: string}
export type Pair = Experiment | (Collision & OpticalEvent)
export interface Run {
  scene: (PhotonScene & {title: string}) | SymbolSource
  start: number
  hand?: number
  rate?: number
  energy?: number
  vector?: number[]
  position?: number[]
  readouts?: boolean
  experiments?: Experiment[]
  collision?: Collision & OpticalEvent
  updates?: string
  library?: {label: string, run?: Run}[]
}
