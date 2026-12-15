import type { Metadata } from 'next'
import type { ReactNode } from 'react'
import './style.css'

export const metadata: Metadata = {
  title: 'Problema 1 · La hipótesis del continuo',
  description: 'La primera pregunta de Hilbert, la independencia de la hipótesis del continuo y la construcción de una ruta que falta en cualquier lista.',
}

export default function Layout({children}: {children: ReactNode}) {
  return <html lang="es"><body>{children}</body></html>
}
