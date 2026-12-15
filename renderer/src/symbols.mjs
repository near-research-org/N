// The SDK export, tab title and particle picker share the same names.
export const gamma = 'γ'

export function particleSymbol(id) {
  if (id === 'photon' || id === 'free') return gamma
}
