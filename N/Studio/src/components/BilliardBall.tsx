import { useEffect, useMemo } from 'react'
import { CanvasTexture, SRGBColorSpace } from 'three'
import { identity, type layout } from '@/lib/space'

// Capture the original glossy finish in a Three.js matcap. Painting the
// base color first lets the white reflection stay white on every sphere.
function finish(color: string) {
  const canvas = document.createElement('canvas')
  canvas.width = canvas.height = 256
  const ctx = canvas.getContext('2d')!
  ctx.translate(128, 128)
  ctx.scale(128, 128)
  ctx.fillStyle = color
  ctx.fillRect(-1, -1, 2, 2)

  const shade = ctx.createRadialGradient(-.32, -.5, 0, -.26, -.42, 1.48)
  shade.addColorStop(0, 'rgba(255,255,255,.18)')
  shade.addColorStop(.39, 'rgba(255,255,255,0)')
  shade.addColorStop(.56, 'rgba(37,18,37,.035)')
  shade.addColorStop(.83, 'rgba(26,16,33,.36)')
  shade.addColorStop(.94, 'rgba(22,20,33,.51)')
  shade.addColorStop(1, 'rgba(20,19,34,.28)')
  ctx.fillStyle = shade
  ctx.fillRect(-1, -1, 2, 2)

  const rim = ctx.createRadialGradient(0, 0, 0, 0, 0, 1)
  rim.addColorStop(.65, 'rgba(24,24,39,0)')
  rim.addColorStop(.96, 'rgba(24,24,39,.19)')
  rim.addColorStop(1, 'rgba(24,24,39,.1)')
  ctx.fillStyle = rim
  ctx.fillRect(-1, -1, 2, 2)

  ctx.beginPath()
  ctx.moveTo(.66, .49)
  ctx.quadraticCurveTo(.54, .68, .31, .76)
  ctx.strokeStyle = 'rgba(255,255,255,.22)'
  ctx.lineWidth = .029
  ctx.lineCap = 'round'
  ctx.stroke()

  ctx.translate(-.44, -.56)
  ctx.rotate(-Math.PI / 5)
  ctx.save()
  ctx.scale(.37, .21)
  const shine = ctx.createRadialGradient(0, 0, 0, 0, 0, 1)
  shine.addColorStop(0, 'rgba(255,255,255,.92)')
  shine.addColorStop(.43, 'rgba(255,255,255,.51)')
  shine.addColorStop(1, 'rgba(255,255,255,0)')
  ctx.fillStyle = shine
  ctx.fillRect(-1, -1, 2, 2)
  ctx.restore()
  ctx.beginPath()
  ctx.roundRect(-.127, -.048, .218, .071, .033)
  ctx.fillStyle = 'rgba(255,255,255,.64)'
  ctx.fill()

  const texture = new CanvasTexture(canvas)
  texture.colorSpace = SRGBColorSpace
  return texture
}

export function BilliardBalls({ color, sites, radius }: Pick<ReturnType<typeof layout>, 'sites' | 'radius'> & {
  color: string
}) {
  const matcap = useMemo(() => finish(color), [color])
  useEffect(() => () => matcap.dispose(), [matcap])
  return sites.map(({ ball, position }) => (
    <mesh key={identity(ball)} position={position} scale={radius} renderOrder={2}>
      <sphereGeometry args={[1, 48, 32]} />
      {/* Composite after the guides, with depth testing between spheres. */}
      <meshMatcapMaterial transparent matcap={matcap} />
    </mesh>
  ))
}
