import { apply, operations } from './runtime.mjs'
import { examples } from './constructions.mjs'

// Each point has a stable id, an operation, and ordered edges to its inputs.
// A rule names an existing graph and designates points to replace as a unit.
export function graph(points = []) {
  const index = new Map()
  for (const p of [...examples, ...points]) {
    if (typeof p.id !== 'string' || !p.id || /[\s/\0]/u.test(p.id) ||
        ((operations.has(p.id) || p.id === '𝒩') && !examples.includes(p)))
      throw Error('Invalid or reserved point name ' + p.id)
    if (index.has(p.id)) throw Error('Duplicate point ' + p.id)
    if (typeof p.op !== 'string' || !Array.isArray(p.inputs) || p.inputs.some(x => typeof x !== 'string'))
      throw Error('Invalid operation or inputs for ' + p.id)
    if (p.position !== undefined && (!Array.isArray(p.position) || p.position.length !== 3 ||
        !p.position.every(Number.isFinite))) throw Error(p.id + ' needs three finite coordinates')
    index.set(p.id, p)
  }

  function get(id) {
    const entry = index.get(id)
    if (!entry) throw Error('Unknown point ' + id)
    return entry
  }

  function deps(p) {
    return operations.has(p.op) || p.op === '𝒩' ? p.inputs : [p.op, ...p.inputs]
  }

  const active = new Set(), done = new Map()
  function point(id) {
    const p = resolve(id)
    if (p.op === '𝒩') throw Error(id + ' is an open rule. Supply ' + p.params.join(', '))
    return p
  }

  function resolve(id) {
    if (done.has(id)) return done.get(id)
    if (active.has(id)) throw Error('Cycle: ' + [...active, id].join(' → '))
    if (active.size >= 512) throw Error('Graph is too deep to inspect at ' + id)
    active.add(id)
    try {
      const entry = get(id)
      const { op, inputs } = entry
      let result
      if (op === '𝒩') {
        const [body, ...params] = inputs
        if (!params.length || new Set(params).size !== params.length)
          throw Error(id + ' needs a body and distinct open points')
        const template = point(body)
        const cuts = new Set(params.map(point))
        const seen = new Set()
        function visit(p) {
          if (seen.has(p)) return
          seen.add(p)
          if (!cuts.has(p)) p.children.forEach(visit)
        }
        visit(template)
        for (const cut of cuts) if (!seen.has(cut)) throw Error(cut.id + ' is not exposed in ' + body)
        result = { id, op, template, params }
      } else {
        const primitive = operations.get(op)
        const rule = primitive ? null : resolve(op)
        if (rule && rule.op !== '𝒩') throw Error(op + ' is a point. Expected an operation or rule')
        const arity = primitive ? primitive.arity : rule.params.length
        if (inputs.length !== arity)
          throw Error(id + ' uses ' + op + ', expected ' + arity + ' inputs, got ' + inputs.length)
        const children = inputs.map(point)
        if (primitive) {
          result = { id, op, children }
        } else {
          // Rewire one copy of each affected point. Unchanged branches and
          // repeated arguments keep their original identities.
          const memo = new Map(rule.params.map((param, i) => [point(param), children[i]]))
          function bind(p) {
            if (memo.has(p)) return memo.get(p)
            const next = p.children.map(bind)
            const q = next.some((v, i) => v !== p.children[i])
              ? { id: id + '/' + p.id, op: p.op, children: next } : p
            memo.set(p, q)
            return q
          }
          result = { ...bind(rule.template), id, rule: op }
        }
        if (entry.position) result.position = entry.position
      }
      done.set(id, result)
      return result
    } catch (e) {
      if (e.message.startsWith('Unknown point')) throw Error(e.message + ' referenced by ' + id)
      throw e
    } finally {
      active.delete(id)
    }
  }

  const values = new WeakMap()
  function evaluate(p) {
    if (!values.has(p)) values.set(p, apply(p.op, p.children.map(evaluate)))
    return values.get(p)
  }
  function inspect(id) {
    const entry = get(id)
    const p = resolve(id)
    const uses = [...index.values()].filter(x => deps(x).includes(id)).map(x => x.id)
    const info = { ...entry, uses, example: examples.includes(entry) }
    if (p.op === '𝒩') return { ...info, params: p.params }
    const { nodes, depth } = evaluate(p)
    return { ...info, nodes, depth }
  }
  return {
    names: () => [...index.keys()],
    point,
    inspect,
    evaluate: id => evaluate(point(id)),
    evaluatePoint: evaluate,
    check: () => [...index.keys()].map(inspect),
  }
}

// A link is an ordered use of an input. Only an explicit Studio pin
// survives serialization. Automatic typesetting belongs to the viewer.
export function connections(root) {
  const order = [], seen = new Set()
  function visit(p) {
    if (seen.has(p)) return
    seen.add(p)
    p.children.forEach(visit)
    order.push(p)
  }
  visit(root)
  return order.reverse().map(p => ({
    id: p.id, op: p.op, ...(p.rule && { rule: p.rule }), inputs: p.children.map(c => c.id),
    ...(p.position && { diagramPin: p.position }),
  }))
}
