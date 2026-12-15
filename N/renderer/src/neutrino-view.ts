import { projection, drawGrid, type Camera, type Point, type GridPalette } from './flight.ts'
import { paintGlass, paintReflection } from './glass.ts'
import { endTime, timePower, type Beam } from './neutrino.ts'

type TracePoint = Point & { weight: number }
type BeamState = {
  beam: Beam
  time: number
  onArrows?: (targets: ReturnType<typeof neutrinoView>['target'][]) => void
}

const { max, min, hypot, sqrt, PI } = Math
export const colours = {
  light:['#008a79','#654ae4','#cd5609'],
  dark:['#41e4c2','#aa98ff','#ffab50'],
}

// One origin. The coloured needles are a projection of internal labels
// onto the same glass, never offsets to three different mass trajectories.
// The tip distance in the internal frame is proportional to |amplitude|.
// Its history uses the same projection as the present state, even on seek.
export function neutrinoView(beam: Beam,time: number,cam: Camera,w: number,h: number) {
  const follow = cam.target === 'neutrino'
  const camera = {...cam,x:cam.x+.27-PI/4,y:cam.y-.32+Math.asin(1/sqrt(3))}
  const anchor = {x:w/2+cam.dx,y:h*.465+cam.dy}
  const scale = follow ? min(w,h)*.146 : min(w*.042,h*.036)
  const site = [0,time,0]
  const projected = projection(camera,anchor,scale,follow ? site : [0,endTime/2,0])
  const view = {
    ...projected, current: projected.project(site), origin: projected.project([0,0,0]),
    direction: [0,1,0], plane: [0,1], unitPower: timePower,
  }
  const radius = min(212,max(16,min(w,h)*(follow ? .165 : .081)*cam.zoom))
  const unit = radius*.9
  // Each prime is a common half-unit plus one signed unit axis.
  // Show that difference, with the shared half-unit at the pivot.
  const axes = beam.primes.map(([w,x,y,z])=>{
    const i = x-w, j = y-w, k = z-w
    const component = (dim: keyof Point) => unit*(i*view.axes[0][dim]+j*view.axes[1][dim]+k*view.axes[2][dim])
    return {x:component('x'),y:component('y')}
  })
  const span = min(time,beam.period*2,follow ? 5.5 : 9)
  const count = span ? Math.ceil(max(56,90*span/beam.period)) : 0
  const traces: TracePoint[][] = [[],[],[]]
  for (let t=0;t<=count;t++) {
    const when = time - (count ? span*(t/count) : 0)
    const center = view.project([0,when,0])
    const p = beam.probabilities(when)
    for (let i=0;i<3;i++) {
      const weight = sqrt(p[i])
      traces[i].push({x:center.x+axes[i].x*weight,y:center.y+axes[i].y*weight,weight})
    }
  }
  const {x,y} = view.current
  const tip = traces[beam.source][0]
  const target = {id:0,x,y,radius,angle:Math.atan2(tip.y-y,tip.x-x),length:hypot(tip.x-x,tip.y-y)}
  return {view,radius,traces,target}
}

function trail(ctx: CanvasRenderingContext2D,trace: TracePoint[],radius: number,ink: string,dark: boolean) {
  if (trace.length<2) return
  ctx.save()
  ctx.strokeStyle = ink
  const width = min(5,max(2,radius*.036))
  // Light falls off with both history and the amplitude at that instant.
  // Stroke in continuous strips, keeping fades smooth on a moving camera.
  for (const [size,gain] of [[3.6,.085],[1.85,.19],[.73,.84]]) {
    ctx.lineWidth = width * size
    for (let i=1;i<trace.length;i+=3) {
      const end = min(trace.length-1,i+2)
      const alpha = trace[i].weight*(1-(i-1)/(trace.length-1))**1.45
      if (alpha<.006) continue
      ctx.globalAlpha = alpha*gain*(dark ? 1 : .92)
      ctx.beginPath()
      ctx.moveTo(trace[i-1].x,trace[i-1].y)
      for (let k=i;k<=end;k++) ctx.lineTo(trace[k].x,trace[k].y)
      ctx.stroke()
    }
  }
  ctx.restore()
}

// A bevel on each side gives the glass needle a bright ridge. Geometry,
// opacity and glow are display choices. The endpoint is the model readout.
function needle(ctx: CanvasRenderingContext2D,center: Point,tip: TracePoint,radius: number,ink: string,dark: boolean) {
  const dx = tip.x-center.x, dy = tip.y-center.y
  const length = hypot(dx,dy)
  if (length<.25) return
  ctx.save()
  ctx.translate(center.x,center.y)
  ctx.rotate(Math.atan2(dy,dx))
  const width = min(length*.27,max(2,radius*.086*sqrt(tip.weight)))
  const mid = length*.64
  ctx.globalAlpha = min(1,tip.weight*4)
  const outline = () => {
    ctx.beginPath()
    ctx.moveTo(0,0)
    ctx.lineTo(mid,-width)
    ctx.lineTo(length,0)
    ctx.lineTo(mid,width)
    ctx.closePath()
  }
  outline()
  ctx.fillStyle = ink
  ctx.shadowBlur = radius*.12
  ctx.shadowColor = ink+(dark ? 'c4' : '48')
  ctx.fill()
  ctx.shadowBlur = 0
  ctx.strokeStyle = dark ? ink+'ee' : ink
  ctx.lineWidth = .9
  ctx.stroke()
  ctx.clip()
  const shine = ctx.createLinearGradient(0,0,length,0)
  shine.addColorStop(0,'#ffffff0d')
  shine.addColorStop(.63,'#ffffffad')
  shine.addColorStop(1,'#ffffff1c')
  ctx.fillStyle = shine
  ctx.fillRect(0,-width,length,width)
  ctx.beginPath()
  ctx.moveTo(0,0)
  ctx.lineTo(mid,width)
  ctx.lineTo(mid,0)
  ctx.closePath()
  ctx.fillStyle = '#141e3d3b'
  ctx.fill()
  ctx.beginPath()
  ctx.moveTo(0,0)
  ctx.lineTo(length,0)
  ctx.strokeStyle = '#ffffffcf'
  ctx.lineWidth = max(.7,radius*.009)
  ctx.stroke()
  ctx.restore()
}

export function drawNeutrino(ctx: CanvasRenderingContext2D, {beam,time,onArrows}: BeamState,
                             w: number, h: number, cam: Camera, hover: Point | null | undefined,
                             palette: GridPalette & { dark: boolean }) {
  const shot = neutrinoView(beam,time,cam,w,h)
  const {view,radius,traces,target} = shot
  const tones = colours[palette.dark ? 'dark' : 'light']
  onArrows?.([target])
  drawGrid(ctx,view,w,h,null,palette)
  const {x,y} = view.current
  const hot = hover && hypot(x-hover.x,y-hover.y) <= radius+5
  for (let i=0;i<3;i++) trail(ctx,traces[i],radius,tones[i],palette.dark)
  paintGlass(ctx,shot,palette,hot)
  for (let i=0;i<3;i++) needle(ctx,view.current,traces[i][0],radius,tones[i],palette.dark)
  ctx.beginPath()
  ctx.arc(x,y,max(1.6,radius*.032),0,2*PI)
  ctx.fillStyle = palette.dark ? '#edf1ff' : '#343749'
  ctx.fill()
  paintReflection(ctx,shot,palette.dark)
  return hot ? {id:'neutrino'} : null
}
