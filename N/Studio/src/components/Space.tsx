import { Canvas } from '@react-three/fiber'
import { Grid, Line, OrbitControls } from '@react-three/drei'
import { DoubleSide, Quaternion, TOUCH } from 'three'
import { useTheme } from 'next-themes'
import { cameraPosition, gridRotation, type layout } from '@/lib/space'
import { gridStride } from '@/lib/zoom'
import { BilliardBalls } from './BilliardBall'

const camera = { position: cameraPosition.toArray(), near: .1, far: 50000, zoom: 1 }

export function Space({ sites, guides, radius, scale, diagonal, rotation, onRotate, surface }: ReturnType<typeof layout> & {
  scale: number
  diagonal: number
  rotation: Quaternion
  onRotate: (rotation: Quaternion) => void
  surface: React.RefObject<HTMLDivElement | null>
}) {
  const { resolvedTheme } = useTheme()
  const dark = resolvedTheme === 'dark'
  const cell = scale * gridStride(scale)
  return (
    <Canvas orthographic flat frameloop="demand" resize={{ debounce: 0 }} camera={camera} eventSource={surface} eventPrefix="client">
      <OrbitControls touches={{ ONE: TOUCH.ROTATE }} enablePan={false} enableZoom={false} enableDamping={false} rotateSpeed={.82}
        onChange={e => { if (e) onRotate(e.target.object.quaternion.clone()) }} />
      <Grid args={[diagonal * 4, diagonal * 4]} rotation={gridRotation(rotation)} side={DoubleSide}
        cellSize={cell} sectionSize={5 * cell} cellThickness={.8} sectionThickness={1}
        cellColor={dark ? '#323339' : '#dee0e4'} sectionColor={dark ? '#3b3c44' : '#e2e4e8'}
        fadeDistance={diagonal * 1.8} fadeFrom={0} fadeStrength={1.2} ref={mesh => {
          if (mesh && !Array.isArray(mesh.material)) mesh.material.depthWrite = false
        }} />
      {guides.map(({ label, end, hex }) => (
        <Line key={label} points={[[0, 0, 0], end]} color={hex} lineWidth={1.5} transparent opacity={.68} renderOrder={1} depthWrite={false} />
      ))}
      {radius >= .5 && Array.from(Map.groupBy(sites, s => s.ball.color), ([color, group]) => (
        <BilliardBalls key={color} color={color} sites={group} radius={radius} />
      ))}
    </Canvas>
  )
}
