import {useLayoutEffect, useRef} from 'react'
import {draw, turns} from 'n'
import {photonView} from '../../renderer/src/photon'

const spin = turns({hurwitz: [1, 0, 0, 1], energy: 2}, () => -1)
const period = spin.energy.wavelength
const size = 480
const palette = {dark:true, grid:['#fff7e608','#fff6dc14','#fff9ea28'], back:'#10100f'}
export const gold = '#f5c580', blue = '#87d9fa', white = '#fff9e7'

export type Arc = [number, number]
export type Band = {arc:Arc, color:string, opacity?:number}
export type Mark = {at:number, color:string, label?:string, size?:number}
export type Frame = {
  turn:number
  bands?:Band[]
  marks?:Mark[]
  label?:string
}

// The film follows the spin from the moving centre. A stop records the
// direction of the tip. All highlights share the viewer's lens and clock.
export function Orbit({frame, yaw, pitch}: {frame: Frame, yaw:number, pitch:number}) {
  const ref = useRef<HTMLCanvasElement>(null)
  useLayoutEffect(() => {
    const canvas = ref.current!
    const camera = {x:Math.PI/6 + .05 + yaw, y:pitch-.14, zoom:1.86, dx:0, dy:0, target:'photon'}
    const time = frame.turn * period
    draw(canvas, spin, time, {width:size,height:size,camera,palette})
    const ctx = canvas.getContext('2d')!
    const {view, radius} = photonView(spin.scene, spin.frame, camera, size, size, 0, spin.energy)
    const {x,y} = view.current
    function point(turn:number, offset=0) {
      const t = turn - Math.floor(turn)
      const tip = spin.scene.trajectory.tipAt(t*period)
      const r = radius + offset
      let u=x, v=y
      for (let k=0; k<3; k++) {
        u += r*tip[k]*view.axes[k].x
        v += r*tip[k]*view.axes[k].y
      }
      return {x:u,y:v}
    }
    ctx.save()
    ctx.scale(canvas.width/size,canvas.height/size)
    ctx.lineCap = 'round'
    for (const {arc:[a,b], color, opacity=1} of frame.bands ?? []) {
      const n = Math.max(1,Math.ceil((b-a)*240))
      ctx.beginPath()
      for(let j=0;j<=n;j++){
        const p = point(a+(b-a)*j/n, 13)
        if (j===0) ctx.moveTo(p.x,p.y)
        else ctx.lineTo(p.x,p.y)
      }
      ctx.globalAlpha=opacity
      ctx.strokeStyle=color
      ctx.lineWidth=Math.min(9, 2.8+(b-a)*500)
      ctx.shadowColor=color
      ctx.shadowBlur=b-a>.015 ? 14 : 0
      ctx.stroke()
    }
    ctx.shadowBlur=0
    ctx.globalAlpha=1
    for (const {at,color,label,size:r=8} of frame.marks ?? []) {
      const p = point(at,13)
      ctx.beginPath()
      ctx.arc(p.x,p.y,r,0,2*Math.PI)
      ctx.fillStyle = color
      ctx.strokeStyle = palette.back
      ctx.lineWidth=3
      ctx.fill()
      ctx.stroke()
      if (label) {
        const q=point(at,46)
        ctx.textAlign='center'
        ctx.textBaseline='middle'
        ctx.fillStyle=color
        ctx.font='600 24px system-ui, sans-serif'
        ctx.fillText(label,q.x,q.y)
      }
    }
    ctx.restore()
  }, [yaw,pitch,frame])

  return <div className="spin">
    <canvas ref={ref} width={size*2} height={size*2}/>
    {frame.label && <em>{frame.label}</em>}
  </div>
}
