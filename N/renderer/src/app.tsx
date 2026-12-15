import { useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState } from 'react'
import type { ChangeEvent, ComponentProps, ReactNode } from 'react'
import { createRoot } from 'react-dom/client'
import { Diagram } from './diagram.tsx'
import { hurwitzScene, selectedOptics, contactTime, advanceTime, flightFrame, opticalOrbit, parseEnergy, photonEnergy } from './photon.ts'
import { defaultVector } from './hurwitz.ts'
import { photonFromVector } from './photon-basis.ts'
import { gamma, particleSymbol } from './symbols.ts'
import { encounterAt } from './encounter.ts'
import { eventAt, meeting, phaseAdvance } from './scattering.ts'
import { beam, flavours, codes, endTime as flightEnd, energyPower as nuPower, timePower, minBeamEnergy, percentages } from './neutrino.ts'
import { colours } from './neutrino-view.ts'
import { directionTurns, formatTurn, rateTurn } from './photon-angles.ts'
import type { StudyScene } from '../../tools/studies.ts'
import type { PhotonFrame, PhotonScene } from '../../tools/photon.ts'
import type { ArrowTarget, HurwitzFrame, Trajectory, PhotonEnergy } from './photon.ts'
import type { DisplayScene, Experiment, NeutrinoScene, Pair, Run } from './studio.ts'
import './style.css'

declare module 'react' {
  interface CSSProperties {
    [key: `--${string}`]: string | number | undefined
  }
}

const interval = 1000
const icons = {
  down: 'M5 9l7 7 7-7',
  reset: 'M3.5 10a8.6 8.6 0 1 1 1.6 7M3.5 4v6h6',
  play: 'M7 4.8Q7 3 8.6 4l12 7.1q1.2.9 0 1.8l-12 7.1Q7 21 7 19Z',
  pause: 'M6 4h4v16H6zm8 0h4v16h-4z',
}
function Icon({ name, size = 20 }: { name: keyof typeof icons, size?: number }) {
  const solid = ['play', 'pause'].includes(name)
  return (
    <svg
      width={size}
      height={size}
      viewBox="0 0 24 24"
      aria-hidden="true"
      fill={solid ? 'currentColor' : 'none'}
      stroke={solid ? 'none' : 'currentColor'}
      strokeWidth="1.7"
      strokeLinecap="round"
      strokeLinejoin="round"
    >
      <path d={icons[name]} />
    </svg>
  )
}
function Button({ label, icon, children, ...attrs }: ComponentProps<'button'> & { label: string, icon: keyof typeof icons }) {
  return (
    <button title={label} aria-label={label} {...attrs}>
      <Icon name={icon} />
      {children}
    </button>
  )
}

function Timeline({ time, change, max, playing, toggle, power }: {
  time: number, change: (time: number) => void, max: number,
  playing: boolean, toggle: () => void, power: number
}) {
  // Pausing and dragging preserve the continuous playhead. The source
  // still has only whole ticks, reachable directly with the arrow keys.
  const t = playing ? time.toFixed(1) : Number(time.toFixed(2)).toString()
  const ticks = Array.from({ length: Math.min(41, max + 1) })
  const elapsed = t + (power ? ' × 10 to the power of '+power+' Planck times' : Number(t) === 1 ? ' Planck time' : ' Planck times')
  return (
    <div className="timeline">
      <Button
        className="play"
        label={playing ? 'Pause' : 'Play'}
        icon={playing ? 'pause' : 'play'}
        onClick={toggle}
      />
      <div className="rail" style={{ '--place': (time / max) * 100 + '%' }}>
        <div className="rule">
          {ticks.map((_, i) => (
            <i key={i} />
          ))}
        </div>
        <input
          type="range"
          min="0"
          max={max}
          step="any"
          value={time}
          aria-label="Time"
          aria-valuetext={elapsed}
          onChange={(e) => change(+e.target.value)}
        />
      </div>
      <output title={elapsed} aria-label={'Time elapsed, ' + elapsed}>
        {t}{power > 0 && <> × 10<sup>{power}</sup></>} <var className="planck" title="Planck time" aria-label="Planck time">t<sub>P</sub></var>
      </output>
    </div>
  )
}

// The colour strip is a quick way to scrub. The numeric field can go
// beyond either end of the strip, including values much smaller than 1.
function BeamEnergy({ text, choose, arrow, power, close }: {
  text: string, choose: (text: string) => void, arrow: ArrowTarget, power: number, close: () => void
}) {
  const [draft,setDraft] = useState<string | null>(null)
  const original = useRef(text)
  const field = useRef<HTMLInputElement>(null)
  const {x,y} = arrow
  // Keep the energy slider under the pointer as its crystal changes size.
  const radius = useRef(arrow.radius).current
  const above = y-radius > 134 || y+radius+116 > window.innerHeight
  const offset = radius+15
  const units = power ? ' × 10 to the minus '+(-power)+' Planck energies' : ' Planck energies'
  const valid = (raw: string) => {
    const value = parseEnergy(raw)
    return value != null && Number.isFinite(value) && value >= minBeamEnergy
  }
  const invalid = draft != null && !valid(draft)
  useLayoutEffect(() => { field.current?.focus() }, [])
  function edit(value: string) {
    setDraft(value)
    if (valid(value)) choose(value)
  }
  function scrub(e: ChangeEvent<HTMLInputElement>) {
    const u = Number(e.target.value)
    const n = 10**(u*2-1)
    edit(String(Number(n.toPrecision(3))))
  }
  return (
    <div className={'energy '+(above ? 'above' : 'below')} role="group"
      aria-label="Initial neutrino energy" style={{'--x':x+'px','--y':(y+(above ? -offset : offset))+'px'}}
      onKeyDown={e => {
        if (e.key === 'Escape') { choose(original.current); close() }
        if (e.key === 'Enter' && !invalid) close()
      }}>
      <label htmlFor="initial-energy">Energy</label>
      <input className="spectrum" type="range" min="0" max="1" step="any"
        aria-label="Adjust energy" aria-valuetext={text+units}
        title="Beam energy" value={(Math.log10(Number(text))+1)/2} onChange={scrub} />
      <input id="initial-energy" ref={field} type="text" className="energy-value"
        title={'Relativistic beam · minimum '+minBeamEnergy.toPrecision(3)+' in these units'}
        aria-label={power ? 'Initial energy in 10 to the minus '+(-power)+' Planck units' : 'Initial energy in Planck units'}
        autoComplete="off" spellCheck="false" value={draft ?? text} aria-invalid={invalid}
        style={{width:Math.min(12,Math.max(4,(draft ?? text).length+1))+'ch'}}
        onFocus={e => e.target.select()} onChange={e => edit(e.target.value)}
        onBlur={() => setDraft(null)} />
      {power < 0 && <span className="multiple">× 10<sup>−{-power}</sup></span>}
      <var className="planck" title="Planck energy" aria-label="Planck energy">E<sub>P</sub></var>
    </div>
  )
}

function route() {
  const [name,code] = location.hash.slice(1).split('/')
  const neutrino = name==='neutrino' || name==='antineutrino'
  const kind = neutrino || name==='scattering' ? name : 'photon'
  const source = codes.includes(code) ? codes.indexOf(code) : 1
  const title = neutrino ? flavours[source]+' '+kind : kind==='scattering' ? 'Photon scattering' : gamma
  const start = name === 'photon' && Number.isFinite(Number(code)) ? Number(code) : 0
  return {kind,title,source,start,neutrino,anti:kind==='antineutrino',scattering:kind==='scattering'}
}

type Menu = {
  kind: string, title: string, source: number, items?: never, trial?: never, choose?: never
} | {
  kind?: never, title: string, source?: never, items: {label: string, file?: string}[],
  trial: number, choose: (index: number) => void
}

function ParticleTitle({kind,title,source,items,trial,choose,compact=false}: Menu & {compact?: boolean}) {
  const [open,setOpen] = useState(false)
  const root = useRef<HTMLDivElement>(null)
  const trigger = useRef<HTMLButtonElement>(null)
  useEffect(()=>{
    if (!open) return
    const outside = (e: PointerEvent) => { if (e.target instanceof Node && !root.current?.contains(e.target)) setOpen(false) }
    const escape = (e: KeyboardEvent) => { if (e.key==='Escape') { setOpen(false); trigger.current?.focus() } }
    document.addEventListener('pointerdown',outside)
    document.addEventListener('keydown',escape)
    return ()=>{
      document.removeEventListener('pointerdown',outside)
      document.removeEventListener('keydown',escape)
    }
  },[open])
  return <header>
    {!compact && <><span className="mark">𝒩</span><span className="divider" /></>}
    <div ref={root} className="particles" onBlur={e=>{
      if (!e.currentTarget.contains(e.relatedTarget)) setOpen(false)
    }}>
      <button ref={trigger} className="title" aria-expanded={open} onClick={()=>setOpen(!open)}>
        {title}<Icon name="down" size={15}/>
      </button>
      {open && <nav aria-label={compact ? 'Symbols' : items ? 'Initial preparations' : 'Particles'}>
        {items ? items.map(({label,file},i) =>
          <button key={file ?? i} aria-current={i===trial ? 'true' : undefined}
            onClick={()=>{choose(i);setOpen(false);trigger.current?.focus()}}>{label}</button>
        ) : ['photon','scattering','neutrino','antineutrino'].map(key=>{
          const link = '#'+key+(key.endsWith('neutrino') ? '/'+codes[source] : '')
          const name = key==='scattering' ? 'Photon scattering' : particleSymbol(key) ?? key[0].toUpperCase()+key.slice(1)
          return <a key={key} href={link} aria-current={kind===key ? 'page' : undefined}
            onClick={()=>setOpen(false)}>{name}</a>
        })}
      </nav>}
    </div>
  </header>
}

function FlavourReadings({state,time,restart}: {
  state: ReturnType<typeof beam>, time: number, restart: (index: number) => void
}) {
  const p = percentages(state.probabilities(time))
  return <div className="flavours" role="group" aria-label="Detection probabilities. Choose a starting flavour">
    {flavours.map((name,i)=>{
      const species = name+' '+(state.anti ? 'antineutrino' : 'neutrino')
      return <button key={name} onClick={()=>restart(i)} aria-pressed={state.source===i}
        aria-label={'Prepare '+species} aria-description={'Detection probability '+p[i]+' percent'}
        title={'Start with '+species.toLowerCase()}
        style={{'--light':colours.light[i],'--dark':colours.dark[i]}}>
        <var><span className={state.anti ? 'barred' : ''}>ν</span><sub>{['e','μ','τ'][i]}</sub></var>
        <span>{p[i]}%</span>
      </button>
    })}
  </div>
}

function decimal(x: number) {
  const display = String(Number(x.toPrecision(6)))
  return display.length > 10 ? x.toExponential(3) : display
}

function SymbolReadings({E, rate, direction, bit}: {
  E: number, rate: number, direction: number[], bit?: number
}) {
  // Show the actual coordinates. The displayed arrow length is set by energy.
  const values = [E, rate, ...direction]
  const labels = ['E','t','x','y','z']
  if (bit != null) {
    labels.push('bit')
    values.push(bit)
  }
  return <section className="photon-readings symbol-readings" aria-label="Spin">
    <table aria-label="Energy and Hurwitz coordinates">
      <thead><tr>
        {labels.map(label => <th scope="col" key={label}><var>{label}</var></th>)}
      </tr></thead>
      <tbody><tr>
        {values.map((value,i) => <td key={labels[i]} title={String(value)}>
          {Number(value.toFixed(4))}
        </td>)}
      </tr></tbody>
    </table>
  </section>
}

function PhotonReadings({frame,time,rate,vector,energy,pair,selected,trajectory,symbol}: {
  frame: PhotonFrame | HurwitzFrame, time: number, rate: number, vector: readonly number[],
  energy: PhotonEnergy, pair: Pair | null, selected: string,
  trajectory?: Trajectory, symbol: boolean
}) {
  if (pair && pair.driver !== undefined) {
    const i = Number(selected.slice(3))
    if (!pair.incoming[i]) return null
    const ray = encounterAt(pair,time)[i]
    // The solver transports a unit arrow. Restore the length of the
    // prepared spatial coordinates for the regular SDK reader.
    const length = Math.hypot(...pair.incoming[i].vector)
    return <SymbolReadings E={ray.energy} rate={ray.rate} direction={ray.arrow.map(x=>x*length)} />
  }
  if (trajectory) {
    const reading = trajectory.read(time)
    const {frame:[rate,...direction]} = reading
    const bit = 'bit' in reading && typeof reading.bit === 'number' ? reading.bit : undefined
    return <SymbolReadings E={energy.planckEnergy} {...{rate,direction,bit}} />
  }
  if (!('handedness' in frame)) return null
  const optical = pair ? selectedOptics(pair,time,selected === 'ray0' ? 0 : 1) : {
    E:energy.planckEnergy, hand:frame.handedness, rate,
    direction:opticalOrbit(vector,frame.handedness,frame.ray.velocityOverC)(
      phaseAdvance(energy.planckEnergy,time)),
  }
  if (symbol && optical.direction && optical.rate != null) return <SymbolReadings E={optical.E} direction={optical.direction} rate={optical.rate} />
  const {E, hand, direction} = optical
  const turns = direction && optical.rate != null ? [rateTurn(optical.rate), ...directionTurns(direction)] : [null,null,null,null]
  return <section className="photon-readings" aria-label="Continuous photon state">
    <table aria-label="Photon optical readout Q, energy in Planck units and four angles in degrees">
      <thead><tr>
        <th scope="col"><var>Q</var>{hand != null && <sub>{hand === -1 ? 'XY' : 'YX'}</sub>} = <var>E</var></th>
        {['t','x','y','z'].map(name => <th scope="col" key={name}>
          {name === 't' && <span className="tuple-open">(</span>}
          cos <var>{name}</var>{name === 'z' ? <span className="tuple-close">)</span> : ','}
        </th>)}
      </tr></thead>
      <tbody><tr>
        <td title={E+' in Planck units'}>{decimal(E)}</td>
        {turns.map((turn,i) => <td key={i}>{turn == null ? '—' : formatTurn(turn)}</td>)}
      </tr></tbody>
    </table>
  </section>
}

function originalPair() {
  const {incoming,outgoing} = eventAt([1,1],0)
  return {meeting,position:[0,0,0],angle:90,
    incoming:incoming.map((ray,i)=>({...ray,hand:-1,rate:i ? -1 : 1,
      vector:i ? [1,0,-1] : defaultVector})),
    outgoing:outgoing.map(ray=>({...ray,hand:-1}))}
}

type Picker = (trial: number, choose: (index: number) => void) => ReactNode
type Route = ReturnType<typeof route>
function Viewer({ scene:sourceScene, current, run, picker }: {
  scene: Run['scene'] | PhotonScene | NeutrinoScene
  current: Pick<Route, 'kind' | 'title' | 'start'> & Partial<Route>
  run?: Run
  picker?: Picker
}) {
  const {kind,neutrino,anti=false,source=1,scattering} = current
  const trials = run?.experiments
  const [choice,choose] = useState<string | number>(trials?.[0]?.file ?? 0)
  const trial = Math.max(0,trials?.findIndex((item,i)=>(item.file ?? i)===choice) ?? 0)
  const experiment = trials?.[trial]
  useEffect(()=>{
    if (experiment?.file && experiment.file!==choice) choose(experiment.file)
  },[choice,experiment])
  const title = experiment?.label ?? current.title
  const pair = useMemo<Pair | null>(() => experiment ?? run?.collision ?? (scattering ? originalPair() : null),
    [experiment,run?.collision,scattering])
  const symbol = !pair && ('hurwitz' in sourceScene ? sourceScene.title : particleSymbol(sourceScene.id))
  const photon = !neutrino
  const vector = run?.vector ?? defaultVector
  const scene = useMemo<DisplayScene>(() => {
    if (sourceScene.kind === 'neutrino') return sourceScene
    if ('hurwitz' in sourceScene) {
      if (!run?.position || run.energy == null) throw Error('Missing Hurwitz preparation')
      return hurwitzScene(sourceScene,run.position,run.energy)
    }
    if (pair) return sourceScene
    return {...photonFromVector(sourceScene,vector),position:run?.position}
  }, [sourceScene,pair,vector,run])
  const trajectory = 'trajectory' in scene ? scene.trajectory : undefined
  const frames = scene.kind === 'neutrino' || 'trajectory' in scene ? null :
    run?.hand != null && scene.frames[0].handedness !== run.hand ? scene.oppositeFrames : scene.frames
  const seed = 'trajectory' in scene ? scene.frames[0] : frames?.[0]
  const [values,setValues] = useState([String(run?.energy ?? 1)])
  const energy = useMemo(() => photonEnergy(parseEnergy(values[0]) ?? NaN),[values])
  const state = useMemo(()=>neutrino ? beam(source,anti,Number(values[0])) : null,[neutrino,source,anti,values])
  const power = nuPower
  const [editing,setEditing] = useState<number | null>(null)
  const [arrows,setArrows] = useState<ArrowTarget[]>([])
  const locate = useCallback((next: ArrowTarget[]) => setArrows(prev =>
    prev.length === next.length && next.every((p,i) =>
      (Object.keys(p) as (keyof ArrowTarget)[]).every(k => p[k] === prev[i][k])) ? prev : next),[])
  const [t, setTime] = useState(0)
  const rate = trajectory?.rate ?? run?.rate ?? 1
  const [playing, play] = useState(false)
  const [started,setStarted] = useState(false)
  const initialSelection = symbol ? 'photon' : experiment?.reader != null ? 'ray'+experiment.reader : null
  const [selected,setSelected] = useState(initialSelection)
  const readouts = run?.readouts ?? true
  const [moved, setMoved] = useState(false)
  const [reset, setReset] = useState(0)
  const max = experiment?.duration ?? (neutrino ? flightEnd : pair ? 2*contactTime : Infinity)
  const time = Math.min(t, max)
  const frame = frames && !pair ? flightFrame(frames,time) : seed ?? null
  const preparing = neutrino && time === 0 && !playing

  function resetRun() {
    seek(current.start)
    if (photon) resetView()
    setStarted(false)
  }
  function restart(index: number) {
    seek(0)
    location.hash = kind+'/'+codes[index]
  }
  useLayoutEffect(resetRun,[source,current.start,trial])
  function resetView() {
    setSelected(initialSelection)
    setEditing(null)
    setReset((r) => r + 1)
    setMoved(false)
  }
  function seek(n: number) {
    setEditing(null)
    play(false)
    if (n < time) trajectory?.reset?.()
    setTime(kind === 'photon' && !('feedback' in scene && scene.feedback) ? n : Math.min(max, Math.max(0, n)))
  }
  function toggle() {
    setEditing(null)
    if (!max || (pair && time >= max)) return
    if (playing) return play(false)
    if (photon) setStarted(true)
    if (time >= max) setTime(0)
    play(true)
  }
  useEffect(() => {
    document.title = symbol || title+' · 𝒩'
  }, [symbol,title])
  useLayoutEffect(() => {
    if (!playing || rate === 0) return
    // The browser supplies only the interval between paints. Position,
    // phase and readings all use this particle's signed local time.
    const start = performance.now()
    const from = time
    let id: number
    function animate(now: number) {
      const next = Math.min(max, advanceTime(from,rate,Math.max(0,now-start)/interval))
      setTime(next)
      if (next < max) id = requestAnimationFrame(animate)
      else play(false)
    }
    id = requestAnimationFrame(animate)
    return () => cancelAnimationFrame(id)
  }, [playing, max, rate])

  useEffect(() => {
    function key(e: KeyboardEvent) {
      const target = e.target instanceof Element ? e.target : null
      if (e.altKey || e.ctrlKey || e.metaKey || target?.closest('.energy')) return
      if (target?.closest('.particles nav')) return
      if (e.code === 'KeyH' && neutrino && !e.repeat) location.hash = (anti ? 'neutrino' : 'antineutrino')+'/'+codes[source]
      if (e.code === 'KeyE' && preparing && !e.repeat) {
        e.preventDefault()
        setEditing(0)
      }
      if (e.key === 'Home') {
        e.preventDefault()
        resetRun()
      }
      if (e.code === 'Space' && target?.tagName !== 'BUTTON') {
        e.preventDefault()
        toggle()
      }
      if ((symbol || !photon) && ['ArrowLeft', 'ArrowRight'].includes(e.key)) {
        e.preventDefault()
        if (symbol) setStarted(true)
        if (trajectory) seek(advanceTime(time,rate,e.key === 'ArrowRight' ? 1 : -1))
        else seek(e.key === 'ArrowRight' ? Math.floor(time)+1 : Math.ceil(time)-1)
      }
    }
    window.addEventListener('keydown', key)
    return () => window.removeEventListener('keydown', key)
  })
  return (
    <main className={neutrino ? 'neutrino' : scattering ? 'scattering' : undefined}
      onPointerDownCapture={e => {
        if (editing != null && e.target instanceof Element && !e.target.closest('.energy,.arrow-edit')) setEditing(null)
      }}>
      <Diagram
        key={scene.id + ':' + reset}
        scene={scene}
        readouts={readouts}
        frame={frame}
        energy={energy}
        vector={vector}
        pair={pair}
        seed={seed}
        beam={state}
        time={time}
        onArrows={preparing ? locate : undefined}
        onSelect={photon && (!experiment || experiment.reader != null) ? setSelected : undefined}
        onMove={setMoved}
      />
      {preparing && editing != null && <div className="dismiss-energy" aria-hidden="true" />}
      {preparing && arrows.map(({id,x,y,angle,length}) => {
        const label = 'Edit '+title.toLowerCase()+' energy'
        return <button key={id} type="button" className="arrow-edit" aria-label={label}
          title={label} aria-expanded={editing === id}
          aria-keyshortcuts={id ? 'Shift+E' : 'E'}
          style={{left:x,top:y,width:Math.max(24,length+20),transform:'rotate('+angle+'rad)'}}
          onClick={() => setEditing(editing === id ? null : id)} />
      })}
      {preparing && editing != null && arrows[editing] &&
        <BeamEnergy key={editing} arrow={arrows[editing]} power={power}
          text={values[editing]} close={() => setEditing(null)}
          choose={text => setValues(prev => prev.map((v,i) => i===editing ? text : v))} />}
      {picker?.(trial,choose) ?? (trials && trials.length>1 ? <ParticleTitle title={title} items={trials} trial={trial}
        choose={i=>choose(trials[i].file ?? i)}/> : run ? <header>
        {!symbol && <><span className="mark">𝒩</span><span className="divider" /></>}
        <span className="title">{title}</span></header>
        : <ParticleTitle {...current} source={source}/>)}
      <footer>
        {readouts && selected && frame && <PhotonReadings trajectory={trajectory}
          {...{frame,time,rate,vector,energy,pair,selected}} symbol={!!symbol} />}
        {state && <FlavourReadings state={state} time={time} restart={restart} />}
        {!photon && moved && <Button className="reset" label="Reset camera" icon="reset" onClick={resetView} />}
        {experiment ? <div className="experiment timeline">
          <Button className="play" label={playing ? 'Pause' : time>=max ? 'Replay' : 'Play'}
            icon={playing ? 'pause' : 'play'} onClick={()=>{
              if (time>=max) { setTime(0); play(true) }
              else toggle()
            }}/>
          <div className="rail" style={{'--place': (time/max)*100+'%'}}>
            <div className="rule"/>
            <input type="range" min="0" max={max} step="any" value={time} aria-label="Scrub trajectory"
              onChange={e=>seek(+e.target.value)}/>
          </div>
          <Button label="Reset" icon="reset" onClick={resetRun}/>
        </div> : photon ? <div className="photon-controls">
          {time >= max ? null : started && !playing
            ? <button className="resume" onClick={toggle}>Resume</button>
            : <Button className="play" label={playing ? 'Pause' : 'Play'} icon={playing ? 'pause' : 'play'} onClick={toggle}/>}
          {started && <Button label="Reset" icon="reset" onClick={resetRun}>Reset</Button>}
        </div> : <Timeline {...{max,playing,time,toggle}}
          power={timePower} change={seek} />}
      </footer>
    </main>
  )
}

function App() {
  const [current,setCurrent] = useState(route)
  useEffect(() => {
    const change = () => setCurrent(route())
    window.addEventListener('hashchange',change)
    return () => window.removeEventListener('hashchange',change)
  },[])
  const [photon, setPhoton] = useState<PhotonScene>()
  const [error, setError] = useState<string>()
  const scene = useMemo<PhotonScene | NeutrinoScene | undefined>(()=>current.neutrino ? {id:'neutrino',kind:'neutrino',title:current.title} : photon,
    [current,photon])
  useEffect(() => {
    if (current.neutrino) return
    const stream = new EventSource('/api/events')
    stream.onmessage = (e) => {
      const msg: {error?: string, scenes: (PhotonScene | StudyScene)[]} = JSON.parse(e.data)
      setError(msg.error)
      if (!msg.error) setPhoton(msg.scenes.find(s => s.kind === 'primeWave'))
    }
    stream.onerror = () => setError('Reconnecting to 𝒩…')
    return () => stream.close()
  }, [current.neutrino])
  return (
    <>
      {scene && <Viewer scene={scene} current={current} key={scene.id + ':' + (scene.selection ?? '') + ':' + current.scattering} />}
      {!current.neutrino && error && (
        <div className="notice" role="status">
          {error}
        </div>
      )}
    </>
  )
}

const snapshot = document.getElementById('photon-run')
const run: Run | null = snapshot && JSON.parse(snapshot.textContent)
function ExportedViewer({run}: {run: Run}) {
  const [data,setData] = useState(run)
  const [index,choose] = useState(() => run.library?.findIndex(item => item.label === run.scene.title) ?? 0)
  useEffect(()=>{
    if (!run.updates || location.protocol!=='file:') return
    let previous=JSON.stringify(run.experiments)
    let pending: HTMLScriptElement | null = null
    const updates = run.updates
    function refresh(){
      if (pending || document.hidden) return
      const script: HTMLScriptElement & {trials?: Experiment[]} = document.createElement('script')
      pending=script
      script.src=encodeURIComponent(updates)+'?v='+Date.now()
      script.onload=script.onerror=()=>{
        script.remove()
        pending=null
        if (!Array.isArray(script.trials)) return
        const value=JSON.stringify(script.trials)
        if (value===previous) return
        previous=value
        setData({...run,experiments:script.trials})
      }
      document.head.append(script)
    }
    refresh()
    const timer=setInterval(refresh,1000)
    document.addEventListener('visibilitychange',refresh)
    return ()=>{
      clearInterval(timer)
      pending?.remove()
      document.removeEventListener('visibilitychange',refresh)
    }
  },[])
  if (data.experiments?.length===0) return <div className="notice" role="status">No experiments in the folder.</div>
  const library = run.library
  if (library && library.length>1) {
    const selected = library[index]
    const active = selected.run ? {...selected.run,readouts:run.readouts} : run
    // Keep a single symbol picker. A system expands in place into its
    // prepared inputs while selected.
    const picker: Picker = (trial,chooseTrial) => {
      const items = library.flatMap((entry,i) =>
        i===index && active.experiments
          ? active.experiments.map(({label},k)=>({label,select:()=>chooseTrial(k)}))
          : [{label:entry.label,select:()=>choose(i)}])
      const current = index+trial
      return <ParticleTitle compact title={items[current].label} items={items}
        trial={current} choose={i=>items[i].select()}/>
    }
    return <Viewer key={selected.label} scene={active.scene} run={active} picker={picker}
      current={{kind:'photon',title:selected.label,start:active.start}}/>
  }
  const title=run.collision ? (run.collision.model==='QED reference' ? 'QED reference' : 'Photon scattering') : run.scene.title
  return <Viewer scene={run.scene} current={{kind:'photon',title,start:run.start}} run={data}/>
}
createRoot(document.getElementById('root')!).render(run ? <ExportedViewer run={run}/> : <App/>)
