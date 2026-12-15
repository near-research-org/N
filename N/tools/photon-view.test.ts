import { fileURLToPath } from 'node:url'
import test from 'node:test'
import assert from 'node:assert/strict'
import { readView } from './studies.ts'
import { hurwitzScene, hurwitzTrajectory, advanceTime, continuousPhoton, flightFrame, initialEnergy, photonEnergy, parseEnergy, spectrum, photonView, drawPhoton } from '../renderer/src/photon.ts'
import { readScalar } from '../renderer/src/turns.ts'
import { hurwitzFrame, step } from '../renderer/src/hurwitz.ts'
import { photonScene } from './photon.ts'
import { initialCamera, lattice } from '../renderer/src/flight.ts'

const camera = {x:0, y:0, dx:0, dy:0, zoom:1}
const file = new URL('./photon-view.test.ts.missing', import.meta.url)
const [wave, reverse] = readView(fileURLToPath(file), {spatial:true}).scenes
assert.ok('oppositeFrames' in wave)
const scene = wave
assert.ok('points' in reverse)
const { frames } = scene
const w = 890, h = 760
// These energies give the same orientation at every integer tick.
const aliases = [1,5,9].map(ratio => ({mode:photonEnergy(ratio*Math.PI/2),ratio}))
const quarterTurn = aliases[0].mode
const energies = [1,2.75,8.3,...aliases.map(({mode}) => mode.planckEnergy)]
type Point = { x: number, y: number }
function close(p: Point | null,q: Point | null) {
  assert.ok(p && q)
  if (Math.hypot(p.x-q.x,p.y-q.y) < 1e-8) return
  assert.fail(JSON.stringify([p,q]))
}

const offset = (p: Point & { center: Point }) => ({x:p.x-p.center.x,y:p.y-p.center.y})
function unitTip(shot: ReturnType<typeof photonView>,mode: typeof initialEnergy) {
  const {x,y} = offset(shot.trail[0])
  return {x:x/mode.planckEnergy,y:y/mode.planckEnergy}
}

test('local reversal retraces the site, frame and optical phase across zero', () => {
  const start = -1.375
  for (const samples of [frames,scene.oppositeFrames]) {
    const observe = (time: number,rate: number) => {
      const frame = flightFrame(samples,time)
      const dt = time-frame.time
      const shot = photonView(scene,frame,camera,w,h,dt,photonEnergy(2.75))
      const [t,...xyz] = hurwitzFrame(frame,dt,rate)
      assert.equal(t,rate)
      assert.ok(Math.abs(xyz.reduce((n,x) => n+x*x,0)-2)<1e-12)
      assert.deepEqual(continuousPhoton(frame,dt).site,[0,time,0])
      return {xyz,arrow:shot.trail[0],site:shot.view.current}
    }
    for (const rate of [1,.5,.25]) {
      const turn = advanceTime(start,rate,13)
      for (let i=0;i<=104;i++) {
        const forward = advanceTime(start,rate,i/8)
        const backward = advanceTime(turn,-rate,13-i/8)
        assert.equal(forward,backward)
        assert.deepEqual(observe(forward,rate),observe(backward,-rate))
      }
    }
    assert.equal(advanceTime(start,0,10),start)
  }
})

test('continued playback agrees with a longer run and allows arbitrary seeks', () => {
  const long = photonScene({root:'photon',steps:40})
  for (const key of ['frames','oppositeFrames'] as const) {
    for (const t of [9.5,32.75,8,0,39.1,12.5,9.5]) {
      const f = flightFrame(scene[key],t)
      const expected = long[key][Math.floor(t)]
      assert.equal(f.time,expected.time)
      assert.deepEqual(continuousPhoton(f,t-f.time),continuousPhoton(expected,t-expected.time))
    }
    const far = flightFrame(scene[key],1e6+.5)
    assert.deepEqual(continuousPhoton(far,.5).site,[0,1e6+.5,0])
    assert.deepEqual(far.edge,scene[key][0].edge)
  }
})

test('continuous photon follows both hands through fractional times and rejoins every stored edge', () => {
  const near = (a: number,b: number) => assert.ok(Math.abs(a-b) < 1e-12, a+' differs from '+b)
  for (const samples of [frames,scene.oppositeFrames]) {
    const original = structuredClone(samples)
    const half = continuousPhoton(samples[0],.5)
    const [i,k] = samples === frames ? [Math.SQRT2,0] : [0,-Math.SQRT2]
    for (const q of half.edge) {
      near(q[1],i)
      near(q[3],k)
    }
    for (const frame of samples) {
      const start = continuousPhoton(frame,0)
      assert.deepEqual(start,{edge:frame.edge,site:frame.ray.displacement})
      const next = samples[frame.time+1]
      if (!next) continue
      for (const fraction of [.75,.125,.5,1]) {
        const {edge,site} = continuousPhoton(frame,fraction)
        assert.deepEqual(site,[0,frame.time+fraction,0])
        for (const q of edge) near(Math.hypot(...q),2)
        edge[0].forEach((x,j) => near(edge[1][j]-x,[0,0,2,0][j]))
        if (fraction === 1) edge.flat().forEach((x,j) => near(x,next.edge.flat()[j]))
      }
    }
    assert.deepEqual(samples,original)
  }
})

test('the spatial viewer uses the structural expression for the free photon only', () => {
  assert.equal(scene.kind,'primeWave')
  assert.ok(!('points' in scene && scene.points) && !('probes' in scene && scene.probes))
  assert.equal(reverse.root,'motion')
  assert.ok(reverse.points && reverse.probes)
})

test('a quarter-turn per tick matches the prime at the current ray site', () => {
  const expected = [[0,-1,0,-1],[0,1,0,-1],[0,1,0,1],[0,-1,0,1]]
  for (const cam of [camera, {...camera,target:'photon'}, {...camera,x:1,y:.37,zoom:1.2}]) {
    for (const f of frames) {
      const {view,prime,trail,radius,first,second} = photonView(scene,f,cam,w,h,0,quarterTurn)
      const [i,,k] = view.axes
      const negative = (p: Point) => ({x:-p.x,y:-p.y})
      close(first,[negative(k),i,k,negative(i)][f.time%4])
      close(second,[negative(i),negative(k),i,k][f.time%4])
      assert.deepEqual(prime,expected[f.time%4])
      close(view.current,view.project([0,f.time,0]))
      close(trail[0].center,view.current)
      const scale = radius/Math.SQRT2
      close(offset(trail[0]),{
        x:scale*(prime[1]*i.x+prime[3]*k.x),
        y:scale*(prime[1]*i.y+prime[3]*k.y),
      })
    }
  }
})

test('each tick uses its own site and prime, independent of intervening samples', () => {
  const original = structuredClone(frames)
  for (const target of [null,'photon']) {
    const cam = {...camera,target}
    const initial = photonView(scene,frames[0],cam,w,h)
    for (const frame of frames) {
      const {view,prime} = photonView(scene,frame,cam,w,h)
      const center = target ? initial.view.current : initial.view.project([0,frame.time,0])
      close(view.current,center)
      assert.deepEqual(prime,frame.orders[0][0].map((n,k)=>n+frame.orders[1][0][k]))
      // The two endpoints frame the flight. The seed and elapsed time
      // suffice to reconstruct the optical phase between samples.
      const otherFrames = frames.map((f,i) => {
        if (i===0 || i===frames.length-1 || f===frame) return f
        return new Proxy(f,{get(){throw Error('used unrelated tick '+i)}})
      })
      const isolated = photonView({...scene,frames:otherFrames},frame,cam,w,h)
      close(isolated.view.current,center)
      assert.deepEqual(isolated.prime,prime)
    }
  }
  assert.deepEqual(frames,original)
})

test('the opening camera follows the photon through fractional ticks and leaves other scenes fixed', () => {
  const cam = initialCamera(scene)
  assert.equal(cam.target,'photon')
  assert.deepEqual(initialCamera(reverse),{...camera,target:null})
  const center = {x:w/2,y:h/2}
  const opening = photonView(scene,frames[0],cam,w,h).view
  for (const samples of [frames,scene.oppositeFrames]) {
    for (let t=0;t<=samples.length-1;t+=.25) {
      const f = samples[Math.floor(t)]
      const {view} = photonView(scene,f,cam,w,h,t-f.time)
      close(view.current,center)
      close(view.project([0,t,0]),center)
      close(view.origin,opening.project([0,-t,0]))
    }
  }
})

test('the projected marker stays inside the fixed camera during the full flight', () => {
  for (const [w,h] of [[890,760],[1280,720],[1440,900],[560,780]]) {
    for (const frame of frames) {
      const {view:{current:{x,y}},radius:r} = photonView(scene,frame,camera,w,h)
      assert.ok(x-r>30 && x+r<w-30)
      assert.ok(y-r>90 && y+r<h-90)
    }
  }
})

// Record the actual canvas calls, including the centre of each filled
// disk. Counting model states alone missed the old four-corner overlay.
test('drawing emits one site without a prime label', () => {
  const palette = {
    back:"", caption:"", dark:false, grid:['','',''], core:[], violet:[], teal:[], origin:'a', bReading:'b',
  }
  for (const frame of frames) {
    const arcs: (Point & {r: number})[] = [], text: string[] = [], fills: [string,unknown][] = []
    const gradient = { addColorStop() {} }
    const stack: Point[] = []
    let translation = {x:0,y:0}
    const recorder: Partial<CanvasRenderingContext2D> = {
      fillStyle:"",
      save(){stack.push(translation)}, restore(){const offset=stack.pop(); assert.ok(offset); translation=offset},
      beginPath(){},moveTo(){},lineTo(){},stroke(){},closePath(){},
      fill(){},fillRect(){},clip(){},rotate(){},ellipse(){},bezierCurveTo(){},quadraticCurveTo(){},
      createLinearGradient(){return gradient},
      createRadialGradient(){return gradient},
      translate(x: number,y: number){translation={x:translation.x+x,y:translation.y+y}},
      arc(x: number,y: number,r: number){arcs.push({x:translation.x+x,y:translation.y+y,r})},
      measureText(s: string){return {width:s.length*9} as TextMetrics},
      strokeText(s: string){text.push(s)},
      fillText(s: string){fills.push([s,this.fillStyle])},
    }
    const ctx = recorder as CanvasRenderingContext2D
    const {view,radius,trail} = photonView(scene,frame,camera,w,h)
    const data = {scene,frame}
    const hit = drawPhoton(ctx,data,w,h,camera,view.current,palette)
    assert.equal(hit?.id,'photon')
    // The shell may have several layers and a smaller internal phase marker.
    assert.ok(arcs.some(a => Math.abs(a.r-radius)<1e-8))
    for (const shell of arcs.filter(a => a.r>=radius*.9)) close(shell,view.project([0,frame.time,0]))
    assert.deepEqual(text,[])
    assert.deepEqual(fills,[])
    const oldCorner = view.project([1,frame.time,-1])
    assert.notEqual(drawPhoton(ctx,data,w,h,camera,oldCorner,palette)?.id,'photon')
    if (frame.time === 4) {
      assert.equal(drawPhoton(ctx,data,w,h,camera,trail[0],palette)?.id,'photon')
      const outside = trail.find(p => Math.hypot(p.x-view.current.x,p.y-view.current.y)>radius+10)
      assert.ok(outside)
      assert.equal(drawPhoton(ctx,data,w,h,camera,outside,palette),null)
      assert.equal(drawPhoton(ctx,data,w,h,camera,trail.at(-1),palette),null)
    }
  }
})

test('the one site and the grid coincide on every tick, fixed and following', () => {
  for (const target of [null,'photon']) {
    const cam = {...camera, target}
    const initial = photonView(scene,frames[0],cam,w,h).view
    for (const f of frames) {
      const {view} = photonView(scene,f,cam,w,h)
      close(view.current, target ? {x:w/2,y:h/2} : initial.project([0,f.time,0]))
      const {lines,stride} = lattice(view,w,h)
      assert.equal(stride,1)
      const column = lines.find(l => l.axis===1 && l.value===f.time)
      assert.ok(column)
      close({x:column.from.x,y:view.current.y},view.current)
      if (!target) assert.deepEqual(lines,lattice(initial,w,h).lines)
    }
  }
})

test('both hands advance the same straight vector, while the next primes go opposite ways', () => {
  const opposite = scene.oppositeFrames
  assert.equal(opposite.length,frames.length)
  for (const f of frames) {
    const g = opposite[f.time]
    assert.equal(f.handedness,-1)
    assert.equal(g.handedness,1)
    assert.deepEqual(f.ray,g.ray)
    const current = (v: typeof frames[number]) => v.orders[0][0].map((a,i) => a + v.orders[1][0][i])
    assert.deepEqual(current(g),current(frames[(4-f.time%4)%4]))
    for (const samples of [frames,opposite]) {
      assert.deepEqual(samples[f.time].nextPrime,current(samples[(f.time+1)%4]))
    }
    for (const cam of [camera,{...camera,target:'photon'},{...camera,x:.71,y:.83,zoom:2}]) {
      const a = photonView(scene,f,cam,w,h,0,quarterTurn)
      const b = photonView(scene,g,cam,w,h,0,quarterTurn)
      close(a.view.current,b.view.current)
      if (f.time%2===0) close(a.trail[0],b.trail[0])
      else close({x:(a.trail[0].x+b.trail[0].x)/2,y:(a.trail[0].y+b.trail[0].y)/2},a.view.current)
    }
  }
})

test('arbitrary energies rotate continuously from the seed while the sampled ray and primes stay fixed', () => {
  for (const cam of [camera,{...camera,x:.71,y:.83,zoom:2,target:'photon'}]) {
    for (const samples of [frames,scene.oppositeFrames]) for (const energy of energies) {
      const mode = photonEnergy(energy)
      const wavelength = 2*Math.PI/energy
      for (let t=0;t<=samples.length-1;t+=.25) {
        const f = samples[Math.floor(t)]
        const {trail,view,radius,phase,prime} = photonView(scene,f,cam,w,h,t-f.time,mode)
        assert.deepEqual(prime,f.orders[0][0].map((a,i)=>a+f.orders[1][0][i]))
        close(view.current,view.project([0,t,0]))
        const head = offset(trail[0])
        const length = Math.hypot(head.x,head.y)
        close(phase,{x:head.x/length,y:head.y/length})
        assert.equal(trail[0].time,t)
        close(trail[0].center,view.current)
        if (t === 0) assert.equal(trail.length,1)
        else assert.ok(trail.length>1)
        const span = Math.min(t,4,1+.75*wavelength,3*wavelength)
        assert.ok(Math.abs(trail[trail.length-1].time-(t-span))<1e-8)
        const [i,,k] = view.axes
        let previous = Infinity
        for (const p of trail) {
          assert.ok(p.time>=-1e-10 && p.time<previous)
          previous = p.time
          close(p.center,view.project([0,p.time,0]))
          // Independent reference: both hands start at −i−k, turning
          // in opposite senses in the plane perpendicular to travel.
          const angle = -3*Math.PI/4 - f.handedness*energy*p.time
          const a = Math.cos(angle), b = Math.sin(angle)
          close(offset(p),{
            x:radius*(i.x*a+k.x*b),
            y:radius*(i.y*a+k.y*b),
          })
          const {x,y} = offset(p)
          const length = Math.hypot(x/radius,y/radius,p.depth)
          assert.ok(Math.abs(length-1)<1e-8)
        }
      }
    }
  }
})

test('playback interpolates one step and one signed quarter-turn without altering samples', () => {
  const original = structuredClone(scene)
  for (const samples of [frames,scene.oppositeFrames]) {
    for (const cam of [camera,{...camera,x:.73,y:.19},{...camera,target:'photon'}]) {
      for (let t=0;t<samples.length-1;t++) {
        const frame = samples[t]
        const start = photonView(scene,frame,cam,w,h,0,quarterTurn)
        const stop = photonView(scene,samples[t+1],cam,w,h,0,quarterTurn)
        for (const u of [.125,.25,.5,.875,1]) {
          const show = photonView(scene,frame,cam,w,h,u,quarterTurn)
          close(show.view.current,show.view.project([0,t+u,0]))
          if ('target' in cam && cam.target) close(show.view.current,start.view.current)
          else close(show.view.origin,start.view.origin)
          const mix = (p: Point,q: Point) => ({
            x:p.x*Math.cos(u*Math.PI/2)+q.x*Math.sin(u*Math.PI/2),
            y:p.y*Math.cos(u*Math.PI/2)+q.y*Math.sin(u*Math.PI/2),
          })
          close(show.first,mix(start.first,stop.first))
          close(show.second,mix(start.second,stop.second))
          close(offset(show.trail[0]),mix(offset(start.trail[0]),offset(stop.trail[0])))
          if (u===1) {
            close(show.view.current,stop.view.current)
            close(show.trail[0],stop.trail[0])
          }
        }
      }
    }
  }
  assert.deepEqual(scene,original)
})

test('phase matches the prime at whole ticks for the quarter-turn aliases', () => {
  for (const cam of [camera,{...camera,x:.57,y:.45,target:'photon'}]) {
    const seed = photonView(scene,frames[0],cam,w,h).phase
    assert.ok(seed)
    for (const samples of [frames,scene.oppositeFrames]) for (const f of samples) {
      const reference = photonView(scene,f,cam,w,h,0,quarterTurn)
      for (const {mode} of aliases) {
        const shot = photonView(scene,f,cam,w,h,0,mode)
        assert.ok(!('zero' in shot))
        const {x,y} = offset(shot.trail[0])
        close(shot.phase,{x:x/Math.hypot(x,y),y:y/Math.hypot(x,y)})
        close(shot.phase,reference.phase)
        close(shot.view.current,reference.view.current)
        close(unitTip(shot,mode),unitTip(reference,quarterTurn))
        if (f.time%4 === 0) close(shot.phase,seed)
        if (f.time%4 === 2) close(shot.phase,{x:-seed.x,y:-seed.y})
      }
    }
  }
})

test('one Planck energy is the default for both hands', () => {
  assert.deepEqual(initialEnergy,photonEnergy(1))
  for (const samples of [frames,scene.oppositeFrames]) {
    const shot = photonView(scene,samples[2],camera,w,h,.5)
    const explicit = photonView(scene,samples[2],camera,w,h,.5,photonEnergy(1))
    close(shot.phase,explicit.phase)
    close(shot.trail[0],explicit.trail[0])
  }
})

test('the relative spectrum goes from red to violet in both themes', () => {
  const colors = [1,2.75,8.3,100].map(photonEnergy)
  for (const dark of [false,true]) {
    const swatches = colors.map(energy => spectrum(energy,dark))
    let previous = -1
    for (const swatch of swatches) {
      assert.ok(swatch.position>=0 && swatch.position<=1 && swatch.position>previous)
      previous = swatch.position
    }
    for (const key of ['ink','glow','core'] as const) {
      const hues = swatches.map(swatch => parseFloat(swatch[key].slice(4)))
      assert.ok(Math.abs(hues[0])<20)
      assert.ok(hues[hues.length-1]>250 && hues[hues.length-1]<300)
      assert.ok(hues.every((hue,i) => i===0 || hue>hues[i-1]))
    }
  }
})

test('Planck energy input accepts only positive decimal or scientific numbers', () => {
  for (const [text,value] of [['1',1],['2.75',2.75],['8.3e-4',.00083],['5E+2',500],
    ['.25',.25],[' 2 ',2]] as const) {
    assert.equal(parseEnergy(text),value,text)
  }
  for (const text of ['',' ','0','-1','π','π/2','5 pi / 2','1/2','2π','-π','NaN','Infinity','1e999','2e','π/0','π/','3xyz']) {
    assert.equal(parseEnergy(text),null,text)
  }
})

test('arbitrary positive energies set the rotation frequency and wavelength in Planck units', () => {
  for (const value of [0,-1,Infinity,NaN]) assert.throws(() => photonEnergy(value),RangeError)
  for (const energy of energies) {
    const mode = photonEnergy(energy)
    assert.equal(mode.planckEnergy,energy)
    assert.ok(Math.abs(mode.cyclesPerTick-energy/(2*Math.PI))<1e-12)
    assert.ok(Math.abs(mode.wavelength-2*Math.PI/energy)<1e-12)
    assert.ok(Math.abs(mode.cyclesPerTick*mode.wavelength-1)<1e-12)
  }
})

test('very slow and fast rotations have bounded, finite trails', () => {
  for (const energy of [1e-20,1e12,Number.MAX_VALUE]) for (const samples of [frames,scene.oppositeFrames]) {
    const mode = photonEnergy(energy)
    assert.ok(Number.isFinite(mode.wavelength) && Number.isFinite(mode.cyclesPerTick))
    const {trail,phase,first,second} = photonView(scene,samples[7],camera,w,h,.375,mode)
    assert.ok(trail.length>1 && trail.length<=300)
    for (const p of [phase,first,second,...trail]) assert.ok(p && Number.isFinite(p.x) && Number.isFinite(p.y))
    for (const p of trail) assert.ok(Number.isFinite(p.depth) && Number.isFinite(p.time))
  }
})

test('faster rotations change phase between ticks without changing forward travel', () => {
  const base = aliases[0].mode
  for (const samples of [frames,scene.oppositeFrames]) for (const {mode,ratio} of aliases.slice(1)) {
    for (const f of samples.slice(0,-1)) {
      const shot = (u: number,mode: typeof initialEnergy) => photonView(scene,f,camera,w,h,u,mode)
      const next = photonView(scene,samples[f.time+1],camera,w,h,0,quarterTurn)
      // A half-turn ahead after 1/2 tick at 5×, or 1/4 tick at 9×.
      const half = 2/(ratio-1)
      const end = shot(1,mode), quarter = shot(1/ratio,mode)
      const slow = shot(half,base), fast = shot(half,mode)
      for (const prop of ['first','second','phase'] as const) {
        close(end[prop],next[prop])
        close(quarter[prop],next[prop])
        const p = slow[prop]
        assert.ok(p)
        close(fast[prop],{x:-p.x,y:-p.y})
      }
      for (const u of [0,.125,.25,.5,.75,1]) {
        const a = shot(u,base), b = shot(u,mode)
        close(a.view.current,b.view.current)
        assert.ok(Math.abs(a.radius*ratio-b.radius)<1e-9)
        if (u===0 || u===1) close(unitTip(a,base),unitTip(b,mode))
      }
    }
  }
})

test('free glass and arrow scale together with energy, leaving the site fixed', () => {
  const base = photonView(scene,frames[0],camera,w,h)
  for (const E of [.5,1,2]) {
    const shot = photonView(scene,frames[0],camera,w,h,0,photonEnergy(E),[1,2,0])
    assert.equal(shot.radius,base.radius*E)
    close(shot.view.current,base.view.current)
    const [i,j] = shot.view.axes
    const scale = shot.radius/Math.sqrt(5)
    close(offset(shot.trail[0]),{x:scale*(i.x+2*j.x),y:scale*(i.y+2*j.y)})
  }
})

test('tilted preparations keep y and turn the other two components with either hand', () => {
  for (const samples of [frames,scene.oppositeFrames]) {
    for (const t of [-1,-.5,0,1,4,5.25]) {
      const frame = flightFrame(samples,t)
      const progress = t-frame.time
      const shot = photonView(scene,frame,camera,w,h,progress,quarterTurn,[1,2,0])
      const [,x,y,z] = hurwitzFrame(frame,progress,1,[1,2,0])
      assert.equal(y,2)
      close({x,y:z},{x:Math.cos(t*Math.PI/2), y:-frame.handedness*Math.sin(t*Math.PI/2)})
      const [i,j,k] = shot.view.axes
      const scale = shot.radius/Math.sqrt(5)
      close(offset(shot.trail[0]),{x:scale*(i.x*x+j.x*y+k.x*z),y:scale*(i.y*x+j.y*y+k.y*z)})
    }
  }
})

test('preparation fields accept signed fractions of pi and tau', () => {
  for (const raw of ['τ/4','tau / 4','π/2','0.5 * pi']) assert.equal(readScalar(raw),Math.PI/2)
  assert.equal(readScalar('−2π'),-2*Math.PI)
  assert.equal(readScalar('1e-3'),.001)
  for (const raw of ['','*pi','tau/0','pi+2','Infinity','pi()','2/']) assert.ok(Number.isNaN(readScalar(raw)))
})

test('the unprojected optical tip lies on the crystal through camera and energy changes', () => {
  for (const cam of [camera,{...camera,x:1.2,y:-.3,zoom:1.5,target:'photon'}]) {
    for (const E of [.25,1,Math.PI/2,3]) {
      const shot = photonView(scene,frames[1],cam,w,h,.375,photonEnergy(E),[2,-3,1])
      for (const point of shot.trail) {
        const {x,y} = offset(point)
        const length = Math.hypot(x,y,point.depth*shot.radius)
        assert.ok(Math.abs(length-shot.radius)<1e-9)
      }
    }
  }
})

test('the continuous spin follows the Hurwitz step throughout the x-z plane', () => {
  for (const v of [[1,0,0],[0,0,1],[-1,0,0],[0,0,-1],[-1,0,-1],[1,0,1],[3,0,4]]) {
    const motion = hurwitzTrajectory([1,...v],[0,0,0],1)
    const next = step([0,...v])
    motion.read(Math.PI/2).frame.slice(1).forEach((x,i) => assert.ok(Math.abs(x-next[i+1]) < 1e-14))
  }
})

test('all 24 packed Hurwitz headings follow the signed local rate', () => {
  for (const t of [-1,1]) for (const a of [-1,1]) for (const b of [-1,1]) {
    for (const i of [0,1,2]) {
      const q = [a,b]
      q.splice(i,0,0)
      const {read} = hurwitzTrajectory([t,...q],[0,0,0],1)
      assert.deepEqual(read(2*t).site,q.map(x=>x===0 ? 2*t : 0))
    }
  }
})

test('changing a label preserves every projected tip and site, including γ', () => {
  for (const hurwitz of [[1,1,0,0],[1,-1,0,-1],[.5,.5,-.5,1.5]]) {
    const scenes = ['σ','γ','ω'].map(title=>hurwitzScene(
      {kind:'primeWave',id:'hurwitz',title,hurwitz},[2,-3,5],1))
    for (const t of [-.75,.1,.5,1,2,3,4,2*Math.PI,4097,1e6]) {
      const shots = scenes.map(s=>photonView(s,s.frames[0],initialCamera(s),w,h,t))
      const {view,trail} = shots[0]
      for (const shot of shots.slice(1)) assert.deepEqual(trail,shot.trail)
      for (const p of trail) close(p.center,view.project(scenes[0].trajectory.read(p.time).site))
      close(view.current,trail[0].center)
    }
  }
})

test('the measured change of spin times spin gives the measured velocity', () => {
  const h = 1e-5
  for (const v of [[1,0,0],[0,0,1],[-1,0,-1],[0,3,4],[1,2,0],[.5,-.5,1.5]]) {
    for (const E of [.5,1,2.3]) {
      const {read} = hurwitzTrajectory([1,...v],[1,2,3],E)
      for (const t of [-3,-.35,0,.6,4]) {
        const prev = read(t-h), curr = read(t), next = read(t+h)
        const [x,y,z] = curr.arrow
        const [a,b,c] = next.arrow.map((r,i)=>(r-prev.arrow[i])/(2*h*E))
        const expected = [b*z-c*y,c*x-a*z,a*y-b*x].map(r=>r/(x*x+y*y+z*z))
        const velocity = next.site.map((r,i)=>(r-prev.site[i])/(2*h))
        for (let k=0;k<3;k++) assert.ok(Math.abs(velocity[k]-expected[k]) < 1e-8)
      }
    }
  }
})

test('vanishing spin change has no transport', () => {
  for (const v of [[0,0,0],[0,1,0]]) {
    const {read} = hurwitzTrajectory([1,...v],[2,3,4],2)
    assert.deepEqual(read(5).site,[2,3,4])
    assert.deepEqual(read(5).frame,read(0).frame)
  }
})
