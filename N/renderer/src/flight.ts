export type Point = { x: number, y: number }
type Orientation = Point & { zoom: number }
export type Camera = Orientation & { dx: number, dy: number, target?: string | null }
type CameraScene = { kind?: string, trajectory?: { direction: number[] } }
type RayFrame = { ray?: { displacement: number[], velocityOverC: number[] } }
export type GridView = ReturnType<typeof projection> & {
  current: Point
  origin: Point
  direction: number[]
  plane?: number[]
  unitPower?: number
}
export type GridPalette = { grid: readonly string[], back: string, origin: string, caption: string }

export function initialCamera(scene: CameraScene, pair = false): Required<Camera> {
  if (scene.trajectory && !scene.trajectory.direction.some(Boolean)) return {x:0, y:0, dx:0, dy:0, zoom:1, target:null}
  return { x: 0, y: 0, dx: 0, dy: 0, zoom: 1, target: scene.kind === 'neutrino' ? 'neutrino' : scene.kind === 'primeWave' && !pair ? 'photon' : null }
}

// Coordinates in the trace count Planck lengths. Keep the camera and
// the spatial lattice in the same orthographic projection as the ray.
export function flight(frames: readonly RayFrame[], frame: RayFrame, camera: Orientation, follow: boolean,
                       anchor: Point, pixelsPerLength: number, here = frame.ray?.displacement): GridView {
  const first = frames[0]?.ray?.displacement
  const last = frames.at(-1)?.ray?.displacement
  if (!first || !last || !frame.ray || !here) throw new TypeError('Flight requires ray coordinates')
  const mid = follow ? here : first.map((x,i) => (x+last[i])/2)
  const view = projection(camera,anchor,pixelsPerLength,mid)
  return { ...view, current:view.project(here), origin:view.project(first),
    direction:frame.ray.velocityOverC }
}

export function projection(camera: Orientation, anchor: Point, pixelsPerLength: number, mid: number[]) {
  const { cos, sin } = Math
  const scale = pixelsPerLength * camera.zoom
  const yaw = camera.x - 0.27, pitch = camera.y + 0.32
  const axes = [
    { x: sin(yaw), y: sin(pitch)*cos(yaw) },
    { x: cos(yaw), y: -sin(pitch)*sin(yaw) },
    { x: 0, y: -cos(pitch) },
  ]
  function project([x,y,z]: number[]) {
    const a = x-mid[0], b = y-mid[1], c = z-mid[2]
    return {
      x: anchor.x + scale*(axes[0].x*a + axes[1].x*b),
      y: anchor.y + scale*(axes[0].y*a + axes[1].y*b + axes[2].y*c),
    }
  }
  return { project, axes, scale }
}

// Fit projected symbol bounds about the selected point. Remove the
// user zoom from the bounds so selecting again never compounds the fit.
export function focusScale(points: (Point & {r: number})[], target: Point, width: number, height: number, zoom: number) {
  const margin = width < 780 || height < 520 ? 68 : 92
  const roomX = Math.max(1,width / 2 - 22)
  const roomY = Math.max(1,height / 2 - margin)
  let fit = 1
  for (const {x,y,r} of points) {
    fit = Math.min(fit, roomX * zoom / (Math.abs(x-target.x) + 1.4*r),
                        roomY * zoom / (Math.abs(y-target.y) + 1.4*r))
  }
  return fit
}

const det = (a: Point,b: Point) => a.x*b.y - b.x*a.y

// Use a fixed coordinate plane through zero containing the direction
// of motion. Looking nearly down the ray, use the transverse plane so
// the grid does not collapse. Time cannot move a fixed camera's grid.
// Invert the projection at the viewport corners to bound the visible lines.
export function lattice(view: GridView, width: number, height: number) {
  const { axes, scale, direction, project, origin } = view
  const pairs = [[1,2],[0,2],[0,1]]
  const area = ([i,j]: number[]) => Math.abs(det(axes[i],axes[j]))
  const aligned = pairs.filter((_,normal) => direction[normal] === 0)
  const best = (list: number[][]) => list.reduce((a,b) => area(b) > area(a) ? b : a)
  const plane = view.plane ?? (aligned.length ? best(aligned) : best(pairs))
  const [i,j] = area(plane) >= .25 ? plane : best(pairs)
  const points = [[0,0],[width,0],[width,height],[0,height]]
    .map(([x,y]) => ({ x:x-origin.x, y:y-origin.y }))
  const stride = 2 ** Math.max(0, Math.ceil(Math.log2(8 / (scale*area([i,j])))))
  const lines = []
  for (const [axis,along] of [[i,j],[j,i]]) {
    const vec = axes[along]
    const denom = scale * det(axes[axis],vec)
    const values = points.map(p => det(p,vec)/denom)
    const lo = Math.ceil(Math.min(...values)/stride)
    const hi = Math.floor(Math.max(...values)/stride)
    for (let n=lo; n<=hi && Number.isSafeInteger(n); n++) {
      const location = [0,0,0]
      location[axis] = n*stride
      const p = project(location)
      // Extend to the two opposite edges that are further apart along vec.
      const horizontal = Math.abs(vec.x) > Math.abs(vec.y)
      const edge = (t: number) => horizontal
        ? { x:t, y:p.y+(t-p.x)*vec.y/vec.x }
        : { x:p.x+(t-p.y)*vec.x/vec.y, y:t }
      lines.push({ axis, value:n*stride, major:n%4===0,
        from:edge(0), to:edge(horizontal ? width : height) })
    }
  }
  return { lines, stride, plane:[i,j] }
}

export function drawGrid(ctx: CanvasRenderingContext2D, view: GridView, width: number, height: number,
                         radius: number | null, palette: GridPalette, showScale = true) {
  const grid = lattice(view,width,height)
  ctx.save()
  for (const level of [0,1,2]) {
    ctx.beginPath()
    ctx.lineWidth = level===2 ? 1.25 : 1
    ctx.strokeStyle = palette.grid[level]
    for (const { from,to,value,major } of grid.lines) {
      if ((value===0 ? 2 : major ? 1 : 0) !== level) continue
      ctx.moveTo(from.x,from.y)
      ctx.lineTo(to.x,to.y)
    }
    ctx.stroke()
  }
  // Fade the lattice under the controls without fading the construction.
  const fade = ctx.createLinearGradient(0,0,0,height)
  const margin = Math.min(.25,112/height)
  for (const [at,alpha] of [[0,0],[margin*.5,.08],[margin,1],[1-margin,1],[1-margin*.5,.08],[1,0]]) {
    fade.addColorStop(at,'rgba(0,0,0,'+alpha+')')
  }
  ctx.globalCompositeOperation = 'destination-in'
  ctx.fillStyle = fade
  ctx.fillRect(0,0,width,height)
  ctx.restore()

  const { current,origin } = view
  if (radius != null && Math.hypot(current.x-origin.x,current.y-origin.y) > radius+8 &&
      origin.y > 76 && origin.y < height-78) {
    ctx.save()
    ctx.beginPath()
    ctx.arc(origin.x,origin.y,4,0,Math.PI*2)
    ctx.fillStyle = palette.back
    ctx.fill()
    ctx.lineWidth = 1.75
    ctx.strokeStyle = palette.origin
    ctx.stroke()
    ctx.restore()
  }
  if (showScale && grid.stride > 1) {
    ctx.save()
    ctx.font = '12px Geist, sans-serif'
    ctx.fillStyle = palette.caption
    ctx.fillText('Grid · '+grid.stride+(view.unitPower ? ' × 10'+String(view.unitPower).replace(/\d/g,d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[Number(d)]) : '')+' Planck lengths',18,76)
    ctx.restore()
  }
}
