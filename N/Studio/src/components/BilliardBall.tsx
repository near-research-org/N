import { useId } from 'react'
import type { ballView } from '@/lib/ring-view'

const ivory = '#fffaf0'
const ink = '#131722'

// The label faces the viewer. Only the four plane cues orbit with the axes.
function NumberSpot({ symbol }: { symbol: string }) {
  const size = Array.from(symbol).length === 1 ? 84 : 68
  return (
    <g data-spot={symbol}>
      <circle r=".465" fill={ivory} stroke={ink} strokeWidth=".026" />
      <text transform="scale(.01)" className="draft-symbol" fill={ink} textAnchor="middle"
        y={size * .22} fontSize={size}>{symbol}</text>
    </g>
  )
}

export function BilliardBall({ color, radius, symbol, view }: {
  color: string; radius: number; symbol?: string; view: ReturnType<typeof ballView>
}) {
  const id = useId()
  return (
    <g data-ball={color} data-style="solid" transform={`scale(${radius})`}>
      <defs>
        <radialGradient id={id + '-shade'} cx=".37" cy=".29" r=".74" fx=".34" fy=".25">
          <stop stopColor="white" stopOpacity=".18" />
          <stop offset=".39" stopColor="white" stopOpacity="0" />
          <stop offset=".56" stopColor="#251225" stopOpacity=".035" />
          <stop offset=".83" stopColor="#1a1021" stopOpacity=".36" />
          <stop offset=".94" stopColor="#161421" stopOpacity=".51" />
          <stop offset="1" stopColor="#141322" stopOpacity=".28" />
        </radialGradient>
        <radialGradient id={id + '-shine'}>
          <stop stopColor="white" stopOpacity=".92" />
          <stop offset=".43" stopColor="white" stopOpacity=".51" />
          <stop offset="1" stopColor="white" stopOpacity="0" />
        </radialGradient>
        <radialGradient id={id + '-rim'}>
          <stop offset=".65" stopColor="#181827" stopOpacity="0" />
          <stop offset=".96" stopColor="#181827" stopOpacity=".19" />
          <stop offset="1" stopColor="#181827" stopOpacity=".1" />
        </radialGradient>
      </defs>
      <circle r="1" fill={color} />
      {symbol && <NumberSpot symbol={symbol} />}
      <circle r="1" fill={`url(#${id}-shade)`} stroke="#1a1825" strokeOpacity=".16" strokeWidth=".012" />
      <circle r="1" fill={`url(#${id}-rim)`} />
      <g transform="translate(-.44 -.56) rotate(-36)">
        <ellipse rx=".37" ry=".21" fill={`url(#${id}-shine)`} />
        <rect x="-.127" y="-.048" width=".218" height=".071" rx=".033" fill="white" opacity=".64" />
      </g>
      <path d="M .66 .49 Q .54 .68 .31 .76" stroke="white" strokeOpacity=".22"
        strokeWidth=".029" strokeLinecap="round" fill="none" />
      {view.cues.map(cue => (
        <circle key={cue.label} data-cue={cue.label} cx={cue.x} cy={cue.y}
          r=".078" fill={cue.color} stroke={ivory} strokeOpacity=".85" strokeWidth=".022" />
      ))}
    </g>
  )
}
