import type { Point } from './flight.ts'

type Glass = { view: { current: Point }, radius: number }

const {max,PI} = Math

// Keep the centre transparent. Restrict the highlights to a thin
// bevel so the grid and the tip of the trail remain visible through it.
export function paintGlass(ctx: CanvasRenderingContext2D, {view,radius:r}: Glass, {dark}: {dark: boolean}, hot: boolean | null | undefined) {
  const {x,y} = view.current
  ctx.save()
  ctx.translate(x,y)
  ctx.beginPath()
  ctx.arc(0,0,r,0,2*PI)
  const glass = ctx.createRadialGradient(0,0,.68*r,0,0,r)
  glass.addColorStop(0, dark ? '#e3f2ff05' : '#ffffff14')
  glass.addColorStop(.55, dark ? '#e3f2ff0a' : '#7493a709')
  glass.addColorStop(.86, dark ? '#cbdeed32' : '#51647a25')
  glass.addColorStop(.95, dark ? '#d2e9fa21' : '#bfd0dd2e')
  glass.addColorStop(1, '#ffffff12')
  ctx.fillStyle = glass
  ctx.fill()
  ctx.lineWidth = max(1.15,r*.018)
  ctx.strokeStyle = dark ? (hot ? '#ffffff' : '#cad6e5c4') : (hot ? '#364358' : '#536578a6')
  ctx.stroke()
  ctx.restore()
}

export function paintReflection(ctx: CanvasRenderingContext2D, {view,radius:r}: Glass, dark: boolean) {
  const {x,y} = view.current
  ctx.save()
  ctx.translate(x,y)
  // Two thin reflections on the inner lip of the clear glass.
  const shine = ctx.createLinearGradient(-r,-r,r,r)
  shine.addColorStop(0,'#ffffff00')
  shine.addColorStop(.15,'#ffffffed')
  shine.addColorStop(.25,'#ffffff00')
  shine.addColorStop(.74,'#ffffff00')
  shine.addColorStop(.85,'#ffffffba')
  shine.addColorStop(1,'#ffffff00')
  ctx.beginPath()
  ctx.arc(0,0,r*.943,0,2*PI)
  ctx.lineWidth = max(1,r*.028)
  ctx.strokeStyle = shine
  ctx.stroke()
  ctx.beginPath()
  ctx.ellipse(-.53*r,-.66*r,.16*r,.032*r,-.68,0,2*PI)
  ctx.fillStyle = dark ? '#ffffff91' : '#ffffffea'
  ctx.fill()

  ctx.restore()
}
