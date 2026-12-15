'use client'

import { useLayoutEffect, useRef, type ComponentPropsWithoutRef } from 'react'
import { draw, type Construction, type DrawOptions } from './index.ts'

type VisualProps = Omit<ComponentPropsWithoutRef<'canvas'>, 'width' | 'height'> & DrawOptions & {
  visual: Construction
  time: number
  pixelRatio?: number
}

export function Visual({visual,time,width=480,height=240,pixelRatio=2,camera,palette,hover,...props}: VisualProps) {
  const canvas = useRef<HTMLCanvasElement>(null)
  useLayoutEffect(() => {
    if (canvas.current) draw(canvas.current,visual,time,{width,height,camera,palette,hover})
  },[visual,time,width,height,pixelRatio,camera,palette,hover])
  return <canvas {...props} ref={canvas} width={width*pixelRatio} height={height*pixelRatio}/>
}
