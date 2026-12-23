export type DomainLens = 'physics' | 'math'

/**
 * Exact 1-to-1 symbol translation between:
 * - Physics (Physics/ToE.lean, Physics/Fermions.lean): Bosons (g, γ, W, Z, H) & all 25 2-boson pairs
 * - Math (Math/FTN.lean, Math/Primes.lean, Math/Tensors.lean):
 *   - ℙ₁¹ singles: τ, ι, π, ι′, 0
 *   - ℙ₂² pairs: blackboard ℙ with numeric Memory superscript (¹, ²) and Time subscript (₁, ₂)
 *     matching active polarity (τ/π) and chirality (ι/ι′) slots.
 */
const MATH_SYMBOL_MAP: Record<string, string> = {
  // 5 ℙ₁¹ singles (FTN.lean)
  g: 'τ',
  γ: 'ι',
  W: 'π',
  Z: 'ι′',
  H: '0',
  // Gen 1 (+1): 1 Memory + 1 Time
  u: 'ℙ₁¹',
  e: 'ℙ₁¹',
  d: 'ℙ₁¹',
  ν: 'ℙ₁¹',
  // Gen 2 (+2): alternates 2 Memory (ℙ²) <-> 2 Time (ℙ₂)
  ch: 'ℙ²',
  μ: 'ℙ₂',
  s: 'ℙ²',
  νμ: 'ℙ₂',
  // Gen 3 (+3): 1 Memory + 1 Time
  t: 'ℙ₁¹',
  ττ: 'ℙ₁¹',
  b: 'ℙ₁¹',
  ντ: 'ℙ₁¹',
  // Offset 0: In-phase doubles (2 Memory or 2 Time)
  'g²': 'ℙ²',
  'γ²': 'ℙ₂',
  'W²': 'ℙ²',
  'Z²': 'ℙ₂',
  // Zero-coupled: 1 Memory (ℙ¹) or 1 Time (ℙ₁)
  gH: 'ℙ¹',
  Hg: 'ℙ¹',
  γH: 'ℙ₁',
  Hγ: 'ℙ₁',
  WH: 'ℙ¹',
  HW: 'ℙ¹',
  ZH: 'ℙ₁',
  HZ: 'ℙ₁',
  // Unit / Zero (0 + 0)
  v: 'ℙ⁰',
}

const MATH_NAME_MAP: Record<string, string> = {
  // 5 ℙ₁¹ singles
  g: 'Tau',
  γ: 'Iota',
  W: 'Pi',
  Z: 'Iota′',
  H: 'Zero',
  // Mixed (1,1)
  u: 'Mixed Prime',
  e: 'Mixed Prime',
  d: 'Mixed Prime',
  ν: 'Mixed Prime',
  t: 'Mixed Prime',
  ττ: 'Mixed Prime',
  b: 'Mixed Prime',
  ντ: 'Mixed Prime',
  // 2 Memory / 2 Time
  ch: 'Bivector Prime',
  s: 'Bivector Prime',
  'g²': 'Bivector Prime',
  'W²': 'Bivector Prime',
  μ: 'Metric Prime',
  νμ: 'Metric Prime',
  'γ²': 'Metric Prime',
  'Z²': 'Metric Prime',
  // 1 Memory / 1 Time
  gH: 'Contravariant Prime',
  Hg: 'Contravariant Prime',
  WH: 'Contravariant Prime',
  HW: 'Contravariant Prime',
  γH: 'Covariant Prime',
  Hγ: 'Covariant Prime',
  ZH: 'Covariant Prime',
  HZ: 'Covariant Prime',
  // 0 Memory, 0 Time
  v: 'Scalar Prime',
}

export function translateSymbol(sym: string, lens: DomainLens): string {
  if (lens === 'physics') return sym
  return MATH_SYMBOL_MAP[sym] ?? sym
}

export function translateName(sym: string | null | undefined, fallbackName: string, lens: DomainLens): string {
  if (lens === 'physics' || !sym) return fallbackName
  return MATH_NAME_MAP[sym] ?? fallbackName
}
