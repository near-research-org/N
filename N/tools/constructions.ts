import type { PointEntry } from './graph.ts'

// Shared points in the starter graph. Each input is an edge to a point.
// 𝒩 binds a subgraph by opening named points. Binding takes no time.
export const examples: PointEntry[] = [
  ['⊥', '⊥'],
  ['identity', '⊙', '⊥', '⊥'],
  ['lift', '↑', 'identity'],
  ['step', 'τ', 'identity'],
  ['storedIdentity', '∘', 'identity', 'identity'],
  ['identities', '∥', 'identity', 'storedIdentity'],

  // SpinProbe.Photon.turn and studio. The second turn takes the result
  // of the first interaction as its input. Reversing that order flips d.
  ['tickLift', '⊙', 'step', 'lift'],
  ['evolveLift', 'τ', 'lift'],
  ['firstTurn', '∥', 'tickLift', 'evolveLift'],
  ['turn', '𝒩', 'firstTurn', 'lift'],
  ['secondTurn', 'turn', 'tickLift'],
  ['photon', '∥', 'firstTurn', 'secondTurn'],
  ['reversedTurn', 'turn', 'evolveLift'],
  ['motion', '∥', 'firstTurn', 'reversedTurn'],

  ['pair', '∥', 'identity', 'identity'],
  ['shell', '⊙', 'lift', 'step'],
  ['split', '⊙', 'pair', 'step'],
  ['twoShells', '⊙', 'shell', 'split'],
  ['signs', '∥', 'identity', '⊥'],
  ['unary', '∥', 'lift', 'step'],
  ['binary', '∥', 'pair', 'storedIdentity'],
  ['branches', '∥', 'unary', 'binary'],
  ['forms', '∥', 'signs', 'branches'],

  // The original seven-symbol example with one shared input.
  ['negatedLift', '⊙', '⊥', 'lift'],
  ['delayed', '∘', 'step', '⊥'],
  ['forkBody', '∥', 'negatedLift', 'delayed'],
  ['fork', '𝒩', 'forkBody', 'identity'],
  ['seven', 'fork', '⊥'],
].map(([id, op, ...inputs]) => ({ id, op, inputs }))

export const gallery = [
  {
    root: 'photon', title: 'Photon',
    note: 'Two orders of interaction give the first turn. Its left input seeds the second turn. After four Planck times the orientation repeats and the photon has travelled four Planck lengths.',
    result: 'SpinProbe.Photon.direction',
  },
  {
    root: 'motion', title: 'Reversed frame',
    note: 'The second turn uses the evolved input. The first turn stays the same and the photon travels in the opposite direction.',
    result: 'SpinProbe.Photon.motionDirection',
  },
  {
    root: 'identities', title: 'Two identities', on: 'identity',
    note: 'The two branches evolve before acting. On the right, the stored sequence executes twice as many ticks as the left branch.',
    result: 'SpinProbe.Slit.cycle',
  },
  {
    root: 'identities', title: 'Shared clock', on: 'identity', after: true,
    note: 'The branches act first. Evolution then adds one tick to each resulting leaf, keeping their readings aligned.',
    result: 'SpinProbe.Slit.once',
  },
  {
    root: 'seven', title: 'Seven symbols',
    note: '𝒩 binds the fork with one open input. Here the same refutation feeds both sides. Lift, parallel, sequence and refutation are violet. Evolution and interaction are teal.',
  },
  {
    root: 'twoShells', title: 'Two shells',
    note: 'The lift acts on a tick, then the resulting shell acts on a pair. A tick around the pair differs from a tick on each branch.',
  },
  {
    root: 'forms', title: 'Structural forms',
    note: 'The branches construct the two signs, two unary forms and two binary forms. The positive sign arises from refutation acting on itself.',
  },
]
