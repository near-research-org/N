// The six operations on finite categories in N.Category.
// Evaluated trees and named graph points have different equality criteria.
export const operations = new Map([
  ['⊥', { arity: 0, name: 'Refutation' }],
  ['↑', { arity: 1, name: 'Lift' }],
  ['∥', { arity: 2, name: 'Parallel' }],
  ['∘', { arity: 2, name: 'Sequence' }],
  ['τ', { arity: 1, name: 'Evolution' }],
  ['⊙', { arity: 2, name: 'Interaction' }],
])

export interface Tree {
  readonly k: 'construct' | '⊥' | '↑' | 'tick' | '∥' | '∘'
  readonly args: readonly Tree[]
  readonly nodes: number
  readonly depth: number
}

// Count occurrences, including shared subtrees, before expanding a result.
function node(k: Tree['k'], ...args: Tree[]): Tree {
  let nodes = 1, depth = 1
  for (const child of args) {
    nodes += child.nodes
    depth = Math.max(depth, 1 + child.depth)
  }
  if (nodes > 1_000_000 || depth > 1024) throw Error('Tree size or depth budget exceeded')
  return Object.freeze({ k, args: Object.freeze(args), nodes, depth })
}
export const identity = node('construct')
const negative = node('⊥')

export function equal(a: Tree, b: Tree): boolean {
  return a === b || (a.k === b.k && a.args.every((x, i) => equal(x, b.args[i])))
}

export function dual(tree: Tree): Tree {
  const { k, args } = tree
  if (k === 'construct') return negative
  if (k === '⊥') return identity
  if (k === '∘') return node(k, dual(args[1]), dual(args[0]))
  return node(k, ...args.map(dual))
}

export function evolve(tree: Tree): Tree {
  return tree.args.length ? node(tree.k, ...tree.args.map(evolve)) : node('tick', tree)
}

export function act({ k, args: [a, b] }: Tree, x: Tree): Tree {
  switch (k) {
    case 'construct': return x
    case '⊥': return dual(x)
    case '∥': return node(k, act(a, x), act(b, x))
    case '∘': return act(a, act(b, x))
    case '↑':
    case 'tick': return node(k, act(a, x))
    default: throw Error('Unknown form ' + k)
  }
}

export function apply(op: string, args: readonly Tree[]): Tree {
  switch (op) {
    case '⊥': return negative
    case '↑':
    case '∥':
    case '∘': return node(op, ...args)
    case 'τ': return evolve(args[0])
    case '⊙': return act(args[0], args[1])
    default: throw Error('Unknown operation ' + op)
  }
}

// Compact, explicit diagnostics for stored results. Stored ticks at the root
// are different from applying τ throughout a category.
export function format(tree: Tree): string {
  let n = 0
  while (tree.k === 'tick') {
    n++
    tree = tree.args[0]
  }
  const label = tree.k === 'construct' ? 'positive' : tree.k
  const body = tree.args.length ? label + '(' + tree.args.map(format).join(', ') + ')' : label
  return n ? 'tick' + (n > 1 ? '×' + n : '') + '(' + body + ')' : body
}

// N.oneObservation and N.OpenRules.futureAction reduce both action
// comparisons to the positive leaf now and after one simultaneous tick.
export function compare(left: Tree, right: Tree) {
  const probe = (a: Tree, b: Tree): [Tree, Tree] => [act(a, identity), act(b, identity)]
  const now = probe(left, right)
  const next = probe(evolve(left), evolve(right))
  const sameAction = equal(...now)
  const sameFutureAction = sameAction && equal(...next)
  return {
    sameTree: equal(left, right),
    sameAction,
    sameFutureAction,
    witness: sameFutureAction ? null : {
      input: 'positive',
      time: sameAction ? 1 : 0,
      outputs: (sameAction ? next : now).map(format),
    },
    criteria: ['N.oneObservation', 'N.OpenRules.futureAction'],
  }
}
