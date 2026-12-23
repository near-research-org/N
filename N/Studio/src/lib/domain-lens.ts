export type DomainLens = 'physics' | 'math' | 'compute'

/**
 * Exact 1-to-1 symbol translation across all three domains:
 * - Physics (σ): ToE.lean / Fermions.lean -> g, γ, W, Z, H & 25 pairs
 * - Math    (ℙ): FTN.lean / Tensors.lean  -> τ, ι, π, ι′, 0 & numeric ℙ Memory/Time ranks
 * - Compute (ℳ): UTM.lean / QByte.lean    -> 2-bit crumbs (00, 01, 10, 11, ∅) & 4-bit hex nibbles (0..F)
 */
const MATH_SYMBOL_MAP: Record<string, string> = {
  g: 'τ',
  γ: 'ι',
  W: 'π',
  Z: 'ι′',
  H: '0',
  u: 'ℙ₁¹',
  e: 'ℙ₁¹',
  d: 'ℙ₁¹',
  ν: 'ℙ₁¹',
  ch: 'ℙ²',
  μ: 'ℙ₂',
  s: 'ℙ²',
  νμ: 'ℙ₂',
  t: 'ℙ₁¹',
  ττ: 'ℙ₁¹',
  b: 'ℙ₁¹',
  ντ: 'ℙ₁¹',
  'g²': 'ℙ²',
  'γ²': 'ℙ₂',
  'W²': 'ℙ²',
  'Z²': 'ℙ₂',
  gH: 'ℙ¹',
  Hg: 'ℙ¹',
  γH: 'ℙ₁',
  Hγ: 'ℙ₁',
  WH: 'ℙ¹',
  HW: 'ℙ¹',
  ZH: 'ℙ₁',
  HZ: 'ℙ₁',
  v: 'ℙ⁰',
}

const MATH_NAME_MAP: Record<string, string> = {
  g: 'Tau',
  γ: 'Iota',
  W: 'Pi',
  Z: 'Iota′',
  H: 'Zero',
  u: 'Mixed Prime',
  e: 'Mixed Prime',
  d: 'Mixed Prime',
  ν: 'Mixed Prime',
  t: 'Mixed Prime',
  ττ: 'Mixed Prime',
  b: 'Mixed Prime',
  ντ: 'Mixed Prime',
  ch: 'Bivector Prime',
  s: 'Bivector Prime',
  'g²': 'Bivector Prime',
  'W²': 'Bivector Prime',
  μ: 'Metric Prime',
  νμ: 'Metric Prime',
  'γ²': 'Metric Prime',
  'Z²': 'Metric Prime',
  gH: 'Contravariant Prime',
  Hg: 'Contravariant Prime',
  WH: 'Contravariant Prime',
  HW: 'Contravariant Prime',
  γH: 'Covariant Prime',
  Hγ: 'Covariant Prime',
  ZH: 'Covariant Prime',
  HZ: 'Covariant Prime',
  v: 'Scalar Prime',
}

const COMPUTE_SYMBOL_MAP: Record<string, string> = {
  // 2-bit di-bits / crumbs (ℳ₁¹)
  g: '00',
  γ: '01',
  W: '10',
  Z: '11',
  H: '∅',
  // 4-bit hex nibbles (ℳ₂²): (slot0 << 2) | slot1 -> exact 0..F partition
  'g²': '0',
  u: '1',
  ch: '2',
  t: '3',
  ττ: '4',
  'γ²': '5',
  e: '6',
  μ: '7',
  s: '8',
  b: '9',
  'W²': 'A',
  d: 'B',
  ν: 'C',
  νμ: 'D',
  ντ: 'E',
  'Z²': 'F',
  // Partial / null-coupled nibbles
  gH: '0-',
  Hg: '-0',
  γH: '1-',
  Hγ: '-1',
  WH: '2-',
  HW: '-2',
  ZH: '3-',
  HZ: '-3',
  v: '∅',
}

const COMPUTE_NAME_MAP: Record<string, string> = {
  g: 'Literal',
  γ: 'AND',
  W: 'Negated',
  Z: 'NOR',
  H: 'NOT',
  'g²': 'Nibble 0x0',
  u: 'Nibble 0x1',
  ch: 'Nibble 0x2',
  t: 'Nibble 0x3',
  ττ: 'Nibble 0x4',
  'γ²': 'Nibble 0x5',
  e: 'Nibble 0x6',
  μ: 'Nibble 0x7',
  s: 'Nibble 0x8',
  b: 'Nibble 0x9',
  'W²': 'Nibble 0xA',
  d: 'Nibble 0xB',
  ν: 'Nibble 0xC',
  νμ: 'Nibble 0xD',
  ντ: 'Nibble 0xE',
  'Z²': 'Nibble 0xF',
  gH: 'High 00',
  Hg: 'Low 00',
  γH: 'High 01',
  Hγ: 'Low 01',
  WH: 'High 10',
  HW: 'Low 10',
  ZH: 'High 11',
  HZ: 'Low 11',
  v: 'Null',
}

export function translateSymbol(sym: string, lens: DomainLens): string {
  if (lens === 'physics') return sym
  if (lens === 'math') return MATH_SYMBOL_MAP[sym] ?? sym
  return COMPUTE_SYMBOL_MAP[sym] ?? sym
}

export function translateName(sym: string | null | undefined, fallbackName: string, lens: DomainLens): string {
  if (lens === 'physics' || !sym) return fallbackName
  if (lens === 'math') return MATH_NAME_MAP[sym] ?? fallbackName
  return COMPUTE_NAME_MAP[sym] ?? fallbackName
}
