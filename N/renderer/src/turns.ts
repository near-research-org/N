// τ is one full turn. For scalar coordinates it is a choice of
// notation only. Accept a single signed multiple or fraction, never code.
const tau = 2*Math.PI

export function readScalar(text: string) {
  const raw = text.trim().toLowerCase().replaceAll('−','-')
  const parts = raw.match(/^([+-]?)((?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?)?\s*(?:\*?\s*(pi|π|tau|τ))?(?:\s*\/\s*(\d+(?:\.\d*)?|\.\d+))?$/)
  if (!parts || !(parts[2] || parts[3]) || (!parts[2] && raw.includes('*'))) return NaN
  const [,sign,multiple,unit,divisor] = parts
  const scale = !unit ? 1 : unit==='τ'||unit==='tau' ? tau : Math.PI
  const value = (sign==='-' ? -1 : 1)*Number(multiple ?? 1)*scale/Number(divisor ?? 1)
  return Number.isFinite(value) ? value : NaN
}
