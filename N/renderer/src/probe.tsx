import { useId } from 'react'
import { operations } from '../../tools/runtime.ts'
import { unitName } from '../../tools/observations.ts'
import { squared } from '../../tools/transport.ts'

import type { StudyFrame, StudyScene } from '../../tools/studies.ts'

export type Hit = {
  id: string, x: number, y: number, width: number, height: number, r: number, left: number, right: number
}

const ink = ['var(--violet)','var(--teal)']

// Orthographic view of Im(q). The surface outlines the w=0 section of
// w²+x²+y²+z²=1. Scalar poles coincide at the centre, so also print w.
function project([,x,y,z]: number[]) {
  return [(x-z)/Math.sqrt(2), (x-2*y+z)/Math.sqrt(6)]
}

function Shell({ values }: { values: number[][] }) {
  const id = useId()
  return (
    <svg className="shell" viewBox="-1.14 -1.14 2.28 2.28" aria-hidden="true">
      <defs>
        <radialGradient id={id} cx="38%" cy="30%" r="70%">
          <stop offset="0" stopColor="#b8b9fa" stopOpacity=".04" />
          <stop offset=".78" stopColor="#969cf2" stopOpacity=".16" />
          <stop offset="1" stopColor="#8575ec" stopOpacity=".32" />
        </radialGradient>
      </defs>
      <circle r="1" fill={'url(#'+id+')'} stroke="#9488d4" strokeWidth=".018" />
      {[0,60,120].map(angle =>
        <ellipse key={angle} rx="1" ry={1/Math.sqrt(3)} transform={'rotate('+angle+')'}
          fill="none" stroke="#847bb5" strokeOpacity=".54" strokeWidth=".012" />)}
      {values.map((q,i) => {
        const [x,y] = project(q)
        const same = i === 1 && project(values[0]).every((n,j) => n === [x,y][j])
        return <g key={i} stroke={ink[i]}>
          <line x2={x} y2={y} strokeWidth=".036" strokeDasharray={q[1]+q[2]+q[3]<0 ? '.07 .04' : ''} />
          <circle cx={x} cy={y} r={same ? .13 : .083} fill={same ? 'none' : ink[i]}
            stroke={same ? ink[i] : 'var(--sheet)'} strokeWidth=".025" />
        </g>
      })}
    </svg>
  )
}

export function Probe({ hit, scene, frame }: {hit: Hit | null, scene: StudyScene, frame: StudyFrame}) {
  if (!hit) return null
  const { id, x, y, width, height, r } = hit
  const point = scene.points.find(p => p.id === id)
  if (!point) return null
  const root = point === scene.points[0]
  const probe = scene.probes[id]
  const now = root ? frame : probe?.ticks?.[frame.time]
  const reading: Partial<StudyFrame> = now ?? probe?.source ?? {}
  const { quaternion, arms, halfDifference, frame: axes, ray } = reading
  const values = axes ? [[0,...axes.first],[0,...axes.second]] :
    halfDifference ? [[0,...halfDifference]] : quaternion ? [quaternion] : arms
  const name = point.rule ? '𝒩 '+point.rule : id === '/action' ? 'output' : id
  const compact = width < 620
  const dock = width-hit.right >= 322 ? hit.right+28 : hit.left >= 322 ? hit.left-306 : null
  const beside = x < width/2 ? x + r + 19 : x - r - 297
  const placement = compact ? { left: '50%', transform: 'translateX(-50%)',
    [y < height/2 ? 'bottom' : 'top']: 72 } :
    { left: Math.max(10,Math.min(dock ?? beside,width-288)),
      top: Math.min(Math.max(y-80,75), Math.max(12,height-280)) }
  return (
    <aside className="probe" style={placement} aria-label="Point reading">
      <div className="probe-title">{operations.get(point.op)!.name} · {name}</div>
      <div className="probe-sub">{now ? <>{frame.time} <var className="planck">t<sub>P</sub></var></> : 'Source definition'}
        {values && ' · ' + (ray ? 'Paired turns' : axes ? 'Half-differences' : halfDifference ? 'Half-difference' : quaternion ? 'Signed chain' : 'Input pair')}</div>
      {values && <div className="probe-data">
        <Shell values={values} />
        <div>
          {values.map((q,i) => <div className="value" key={i}>
            <i style={{background:ink[i]}} />{unitName(q)} <span>w = {q[0]}</span>
          </div>)}
          {ray ? <><div>Density {ray.density}</div><div>Flux / c = {unitName(ray.fluxOverC)}</div></> :
            reading.intensity != null && !halfDifference ? <div>Intensity {reading.intensity}</div> :
            <div>‖q‖² = {values.map(squared).join(', ')}</div>}
        </div>
      </div>}
      {values && <div className="probe-note">Unit energy shell · spatial projection</div>}
      {!values && point.inputs.length > 0 && <div className="probe-note">Inputs · {point.inputs.join(' · ')}</div>}
    </aside>
  )
}
