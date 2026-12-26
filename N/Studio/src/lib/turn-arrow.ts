export type Point = { x: number; y: number }

// d is the one-tick displacement. The next heading n selects which side of
// the chord to use, but never contributes to the location of the tip.
export function turnArrow(d: Point, n: Point, unit: number, straight: boolean) {
  const xy = (p: Point) => `${p.x} ${p.y}`
  const tip = d
  // In the ring's plane the four sites are 0, d, d+n, n. Their circle has
  // center (d+n)/2, radius 1/√2 and tangent d+n at d. Our camera has no
  // roll, so the projected circle's two radii lie along the screen axes.
  const rx = Math.hypot(d.x, n.x) * Math.SQRT1_2
  const ry = Math.hypot(d.y, n.y) * Math.SQRT1_2
  const sweep = d.x * n.y - d.y * n.x > 0 ? 1 : 0
  const arc = !straight && Math.min(rx, ry) > unit * 1e-8
  const shaft = arc ? `A ${rx} ${ry} 0 0 ${sweep} ${xy(tip)}` : `L ${xy(tip)}`
  const tangent = { x: d.x + n.x, y: d.y + n.y }
  const aim = arc && Math.hypot(tangent.x, tangent.y) > unit * .01 ? tangent : d
  const angle = Math.atan2(aim.y, aim.x)
  const length = Math.min(unit * .19, Math.hypot(tip.x, tip.y) * .34)
  const wing = (side: number) => ({
    x: tip.x - length * Math.cos(angle + side * .77),
    y: tip.y - length * Math.sin(angle + side * .77),
  })
  const body = `M 0 0 ${shaft}`
  const head = `M ${xy(wing(-1))} L ${xy(tip)} L ${xy(wing(1))}`
  return { path: `${body} ${head}`, body, head, tip }
}
