import type { Metadata } from 'next'
import type { ReactNode } from 'react'
import './style.css'

export const metadata: Metadata = {
  title: 'Problema 1 · La hipótesis del continuo',
  description: '¿Hay un tamaño de infinito entre las vueltas de una flecha que gira para siempre y los instantes de una sola vuelta? El primer problema de Hilbert en 𝒩.',
}

export default function Layout({children}: {children: ReactNode}) {
  return <html lang="es"><body>{children}</body></html>
}
