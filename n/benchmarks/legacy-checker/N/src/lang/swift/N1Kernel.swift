// N1Kernel.swift: a second, independent implementation of the N1 kernel.
//
// It re-implements the semantics of src/lang/kernel.py from the spec (src/lang/README.md) and that
// source: placements, substitution, holes and binders, contexts, merging, defined functions, the
// builtin `distinct`, disjoint pairs (Metamath's $d), and the theorem checker. It shares no code with
// the Python kernel and calls no Python and no prover.
//
// Canonical form (its own): every node lives once in a hash-consed store, and the petals of a
// placement are kept sorted by store index, a deterministic total order of this implementation.
// Two lines are equal exactly when they are the same store index.
//
// Where kernel.py leaves an invariant of the spec to its front end (syntax.py), this kernel checks it
// itself (README.md, "Stricter than kernel.py"):
//   - a term variable's value is one term: not a spread, a merge or a tuple, and not a role mark;
//   - a context's value is a term with holes, under the same conditions;
//   - spreads and merges stand only among the petals of a placement, and a tuple only as the argument
//     of a context (with at least two arguments);
//   - a variable has one kind in all of a rule's patterns, also within a single pattern;
//   - a context used bare takes one argument wherever it is applied;
//   - a rule-premise discharged by a theorem or rule with disjoint pairs needs those pairs declared by
//     the proof (the theorem is used with its own variables), which kernel.py does not check.

struct Rejected: Error, CustomStringConvertible {
    let message: String
    init(_ message: String) { self.message = message }
    var description: String { message }
}

/// The node forms of the export: ["A", name], ["P", [petals]], ["V", name], ["S", name],
/// ["C", name, arg], ["B", name], ["H", k], ["U", x], ["F", name, [args]], ["T", [args]].
enum Kind: UInt8 {
    case mark       // A  a marked leaf (label). Marks named #1, #2, ... are role marks.
    case place      // P  a placement: a center with petals around it, unordered, multiplicity kept
    case term       // V  a term variable: one placement
    case spread     // S  a spread variable: several petals (only among the petals of a placement)
    case context    // C  a context variable filled with an argument, or a tuple of arguments
    case bare       // B  a context variable used bare: its value goes in holes and all
    case hole       // H  a hole, de Bruijn index k
    case splice     // U  the petals of x merged in (only among the petals of a placement)
    case function   // F  a defined function applied: opaque, fixed only by its equations
    case tuple      // T  the ordered arguments of a context with several holes
}

typealias Node = Int

enum VarKind { case term, spread, context }

/// A substitution value: one node (term and context variables) or a list (spread variables).
enum Value { case one(Node), many([Node]) }

/// A rule's hypothesis: a pattern (cite a line) or a rule-premise [hyps |- concl] (cite a theorem).
enum Hyp { case line(Node), premise([Node], Node) }

/// A step's reference. For a pattern hypothesis a plain name is a line label; for a rule-premise it is
/// a theorem name, and `theorem` adds lines of the current proof as extra hypotheses: T[l3, l5].
enum Ref { case plain(String), theorem(String, [String]) }

struct Step {
    let label: String
    let rule: String
    let subst: [(String, Value)]
    let refs: [Ref]
}

/// A disjoint pair (Metamath's $d): two variables whose values may share no variable.
struct Pair: Hashable {
    let a: Int, b: Int
    init(_ x: Int, _ y: Int) { a = min(x, y); b = max(x, y) }
}

final class Rule {
    let name: String
    let layer: String
    let hyps: [Hyp]
    let concl: Node
    let fresh: Set<Int>             // symbols of the variables that must be fresh
    let dv: Set<Pair>               // disjoint pairs of term variables
    let vars: [Int: VarKind]        // every variable of the rule, with its kind
    let arity: [Int: Int]           // the number of arguments of each context variable

    init(name: String, layer: String, hyps: [Hyp], concl: Node, fresh: Set<Int>, dv: Set<Pair>,
         vars: [Int: VarKind], arity: [Int: Int]) {
        self.name = name; self.layer = layer; self.hyps = hyps; self.concl = concl
        self.fresh = fresh; self.dv = dv; self.vars = vars; self.arity = arity
    }
}

final class Kernel {

    // MARK: Names, compared by their exact Unicode scalars (not by Swift's canonical equivalence)

    private var symbolIndex: [[UInt32]: Int] = [:]
    private(set) var names: [String] = []

    func symbol(_ s: String) -> Int {
        let key = s.unicodeScalars.map { $0.value }
        if let i = symbolIndex[key] { return i }
        names.append(s)
        symbolIndex[key] = names.count - 1
        return names.count - 1
    }

    // MARK: The store of canonical nodes

    private struct Key: Hashable {
        let kind: Kind
        let a: Int          // the name's symbol (A V S C B F), the index (H), else 0
        let kids: [Node]    // the petals (P, sorted), the argument (C, U), the arguments (F, T)
    }

    private var keys: [Key] = []
    private var index: [Key: Node] = [:]
    private var looseOf: [[Int]] = []       // holes not bound inside the node, relative to its top (sorted)
    private var groundOf: [Bool] = []       // built from marks and placements only
    private var hasVarOf: [Bool] = []       // contains a variable (V S C B)
    private var binderOf: [Bool] = []       // a placement with the mark `all` among its petals

    private var allMark: Node = -1
    private var distinctName = 0
    private var unfoldMemo: [Node: Node] = [:]
    private var chainMemo: [Node] = []
    private var wellFormedMemo = Set<Int>()

    private(set) var rules: [Int: Rule] = [:]

    init() {
        allMark = intern(.mark, symbol("all"), [])
        distinctName = symbol("distinct")
    }

    /// The node with this key. Callers pass canonical kids; only `place` makes placements.
    private func intern(_ kind: Kind, _ a: Int, _ kids: [Node]) -> Node {
        let key = Key(kind: kind, a: a, kids: kids)
        if let n = index[key] { return n }
        var loose: [Int] = []
        var ground = false, hasVar = false, binder = false
        switch kind {
        case .mark:
            ground = true
        case .hole:
            loose = [a]
        case .term, .spread, .bare:
            hasVar = true
        case .place:
            binder = kids.contains(allMark)
            ground = kids.allSatisfy { groundOf[$0] }
            hasVar = kids.contains { hasVarOf[$0] }
            var s = Set<Int>()
            for c in kids {
                for h in looseOf[c] {
                    if !binder { s.insert(h) } else if h > 0 { s.insert(h - 1) }   // the binder binds _0
                }
            }
            loose = s.sorted()
        case .context, .splice, .function, .tuple:
            hasVar = kind == .context || kids.contains { hasVarOf[$0] }
            var s = Set<Int>()
            for c in kids { s.formUnion(looseOf[c]) }
            loose = s.sorted()
        }
        let n = keys.count
        keys.append(key)
        looseOf.append(loose)
        groundOf.append(ground)
        hasVarOf.append(hasVar)
        binderOf.append(binder)
        index[key] = n
        return n
    }

    // MARK: Constructors (every result is canonical)

    func mark(_ name: String) -> Node { intern(.mark, symbol(name), []) }
    func termVar(_ name: String) -> Node { intern(.term, symbol(name), []) }
    func spreadVar(_ name: String) -> Node { intern(.spread, symbol(name), []) }
    func bareVar(_ name: String) -> Node { intern(.bare, symbol(name), []) }
    func context(_ name: String, _ arg: Node) -> Node { intern(.context, symbol(name), [arg]) }
    func splice(_ x: Node) -> Node { intern(.splice, 0, [x]) }
    func function(_ name: String, _ args: [Node]) -> Node { intern(.function, symbol(name), args) }
    func tuple(_ args: [Node]) -> Node { intern(.tuple, 0, args) }

    func hole(_ k: Int) throws -> Node {
        guard k >= 0 else { throw Rejected("a hole's index is a natural number") }
        return intern(.hole, k, [])
    }

    /// A placement: merging is N's own act, so a petal x* with x a placement contributes x's petals;
    /// a mark has no petals to merge; any other x* stays as an opaque merge. Petals are then sorted.
    func place(_ children: [Node]) throws -> Node {
        var petals: [Node] = []
        petals.reserveCapacity(children.count)
        for c in children {
            if keys[c].kind == .splice {
                let x = keys[c].kids[0]
                if keys[x].kind == .place { petals.append(contentsOf: keys[x].kids); continue }
                if keys[x].kind == .mark { throw Rejected("a mark has no petals to merge") }
            }
            petals.append(c)
        }
        petals.sort()
        return intern(.place, 0, petals)
    }

    func isRoleMark(_ n: Node) -> Bool {
        keys[n].kind == .mark && names[keys[n].a].unicodeScalars.first == "#"
    }

    /// The labelled application f(a1, ..., an): the placement (f (#1 a1) ... (#n an)).
    func app(_ label: String, _ args: [Node]) throws -> Node {
        var petals = [mark(label)]
        for (i, a) in args.enumerated() {
            if isRoleMark(a) { throw Rejected("a role mark cannot be an argument") }
            petals.append(try place([mark("#\(i + 1)"), a]))
        }
        return try place(petals)
    }

    // MARK: Holes, contexts, substitution

    private struct FillKey: Hashable { let node: Node; let depth: Int }

    /// Fill the holes of index `depth` (relative to n's top) with the closed term t; holes beyond move
    /// in by one. A binder (a placement with the mark `all`) puts its petals one level deeper. Whether
    /// a placement is a binder is read before filling, as in kernel.py.
    private func fill(_ n: Node, _ t: Node, _ depth: Int, _ memo: inout [FillKey: Node]) throws -> Node {
        guard let top = looseOf[n].last, top >= depth else { return n }      // no hole to fill or move in n
        let memoKey = FillKey(node: n, depth: depth)
        if let r = memo[memoKey] { return r }
        let k = keys[n]
        let r: Node
        switch k.kind {
        case .hole:
            r = k.a == depth ? t : intern(.hole, k.a - 1, [])                 // here k.a > depth
        case .place:
            let d = binderOf[n] ? depth + 1 : depth
            r = try place(k.kids.map { try fill($0, t, d, &memo) })           // the mark `all` has no holes
        case .context, .splice, .function, .tuple:
            r = intern(k.kind, k.a, try k.kids.map { try fill($0, t, depth, &memo) })
        case .mark, .term, .spread, .bare:
            r = n
        }
        memo[memoKey] = r
        return r
    }

    /// P[a] or P[a1, ..., an]: curried, the last argument fills _0 first, so P[a, b] binds _1 := a, _0 := b.
    func applyContext(_ value: Node, _ arg: Node) throws -> Node {
        let args = keys[arg].kind == .tuple ? keys[arg].kids : [arg]
        for a in args where !looseOf[a].isEmpty {
            throw Rejected("a context may only be filled with closed terms")
        }
        var out = value
        for a in args.reversed() {
            var memo: [FillKey: Node] = [:]
            out = try fill(out, a, 0, &memo)
        }
        return out
    }

    /// Apply a substitution (values are canonical patterns in the proof's own variables) to a rule pattern.
    func subst(_ n: Node, _ s: [Int: Value]) throws -> Node {
        if !hasVarOf[n] { return n }
        let k = keys[n]
        switch k.kind {
        case .term, .bare:
            guard let v = s[k.a] else { return n }
            guard case .one(let x) = v else { throw Rejected("\(names[k.a]) is a spread variable here") }
            return x
        case .context:
            let arg = try subst(k.kids[0], s)
            guard let v = s[k.a] else { return intern(.context, k.a, [arg]) }
            guard case .one(let x) = v else { throw Rejected("\(names[k.a]) is a spread variable here") }
            return try applyContext(x, arg)
        case .spread:
            throw Rejected("a spread variable may only stand among the petals of a placement")
        case .splice, .function, .tuple:
            return intern(k.kind, k.a, try k.kids.map { try subst($0, s) })
        case .place:
            var out: [Node] = []
            for c in k.kids {
                if keys[c].kind == .spread, let v = s[keys[c].a] {
                    guard case .many(let xs) = v else { throw Rejected("\(names[keys[c].a]) is not a spread value") }
                    out.append(contentsOf: xs)
                } else {
                    out.append(try subst(c, s))
                }
            }
            return try place(out)
        case .mark, .hole:
            return n
        }
    }

    // MARK: Ground placements, unfolding, distinct

    private func chain(_ n: Int) throws -> Node {
        if chainMemo.isEmpty { chainMemo.append(try place([])) }
        while chainMemo.count <= n { chainMemo.append(try place([chainMemo[chainMemo.count - 1]])) }
        return chainMemo[n]
    }

    /// The pure placement a ground term stands for. A mark is N placed: (() tail ((()))), where tail
    /// nests the chains of its name's code points, (c1 (c2 (... ()))). One-to-one on names; the fixed
    /// third petal keeps marks apart from data.
    func unfold(_ n: Node) throws -> Node {
        if let u = unfoldMemo[n] { return u }
        let k = keys[n]
        let u: Node
        switch k.kind {
        case .mark:
            var tail = try place([])
            for ch in names[k.a].unicodeScalars.reversed() {
                tail = try place([chain(Int(ch.value)), tail])
            }
            u = try place([place([]), tail, place([place([place([])])])])
        case .place:
            u = try place(k.kids.map { try unfold($0) })
        default:
            throw Rejected("only ground placements unfold")
        }
        unfoldMemo[n] = u
        return u
    }

    /// The builtin rule: two ground placements whose unfoldings differ are not equal.
    func distinct(_ a: Node, _ b: Node) throws -> Node {
        guard groundOf[a], groundOf[b] else { throw Rejected("distinct needs ground placements") }
        if try unfold(a) == unfold(b) { throw Rejected("distinct: the placements are equal") }
        return try app("not", [app("eq", [a, b])])
    }

    // MARK: Well-formedness, variables, arities

    private enum Position: Int { case term = 0, petal = 1, argument = 2 }

    private func wellFormed(_ n: Node, _ pos: Position) throws {
        let memoKey = n &* 3 &+ pos.rawValue
        if wellFormedMemo.contains(memoKey) { return }
        let k = keys[n]
        switch k.kind {
        case .spread:
            guard pos == .petal else { throw Rejected("a spread variable may only stand among the petals of a placement") }
        case .splice:
            guard pos == .petal else { throw Rejected("a merge x* may only stand among the petals of a placement") }
            try wellFormed(k.kids[0], .term)
        case .tuple:
            guard pos == .argument else { throw Rejected("a tuple of arguments may only be the argument of a context") }
            guard k.kids.count >= 2 else { throw Rejected("a tuple of arguments has at least two") }
            for c in k.kids { try wellFormed(c, .term) }
        case .place:
            for c in k.kids { try wellFormed(c, .petal) }
        case .context:
            try wellFormed(k.kids[0], .argument)
        case .function:
            for c in k.kids { try wellFormed(c, .term) }
        case .mark, .term, .bare, .hole:
            break
        }
        wellFormedMemo.insert(memoKey)
    }

    /// The variable nodes (V S C B) occurring in n, each distinct node once.
    private func variableNodes(_ root: Node) -> [Node] {
        var out: [Node] = []
        var seen = Set<Node>()
        var stack = [root]
        while let n = stack.popLast() {
            guard hasVarOf[n], seen.insert(n).inserted else { continue }
            switch keys[n].kind {
            case .term, .spread, .bare, .context: out.append(n)
            default: break
            }
            stack.append(contentsOf: keys[n].kids)
        }
        return out
    }

    private func variableNames(_ n: Node) -> Set<Int> { Set(variableNodes(n).map { keys[$0].a }) }

    private func occurs(_ name: Int, _ n: Node) -> Bool { variableNodes(n).contains { keys[$0].a == name } }

    private func occurs(_ name: Int, _ v: Value) -> Bool {
        switch v {
        case .one(let x): return occurs(name, x)
        case .many(let xs): return xs.contains { occurs(name, $0) }
        }
    }

    /// A rule (an axiom, or a theorem's statement), with the checks every rule must pass.
    func makeRule(name: String, layer: String, hyps: [Hyp], concl: Node, fresh: [String],
                  dv: [Set<Int>]) throws -> Rule {
        var patterns: [Node] = []
        for h in hyps {
            switch h {
            case .line(let x): patterns.append(x)
            case .premise(let hs, let c): patterns += hs; patterns.append(c)
            }
        }
        patterns.append(concl)
        for p in patterns { try wellFormed(p, .term) }
        var vars: [Int: VarKind] = [:]
        var arity: [Int: Int] = [:]
        var usedBare = Set<Int>()
        for p in patterns {
            for v in variableNodes(p) {
                let k = keys[v]
                let kind: VarKind
                switch k.kind {
                case .term: kind = .term
                case .spread: kind = .spread
                default: kind = .context
                }
                if let old = vars[k.a], old != kind {
                    throw Rejected("variable \(names[k.a]) used as two kinds")
                }
                vars[k.a] = kind
                if k.kind == .context {
                    let arg = k.kids[0]
                    let count = keys[arg].kind == .tuple ? keys[arg].kids.count : 1
                    if let old = arity[k.a], old != count {
                        throw Rejected("context \(names[k.a]) used with \(old) and \(count) arguments")
                    }
                    arity[k.a] = count
                } else if k.kind == .bare {
                    usedBare.insert(k.a)
                }
            }
        }
        for v in usedBare.sorted() {
            if let count = arity[v], count != 1 {
                throw Rejected("context \(names[v]) used bare and with \(count) arguments")
            }
            arity[v] = 1
        }
        var freshSet = Set<Int>()
        for f in fresh {
            let s = symbol(f)
            guard vars[s] != nil else { throw Rejected("fresh variable \(f) does not occur") }
            freshSet.insert(s)
        }
        var pairs = Set<Pair>()
        for p in dv {
            guard p.count == 2, p.allSatisfy({ vars[$0] == .term }) else {
                throw Rejected("a disjoint pair must be two term variables of the rule")
            }
            let xs = p.sorted()
            pairs.insert(Pair(xs[0], xs[1]))
        }
        for p in patterns where !looseOf[p].isEmpty {
            throw Rejected("a statement has a loose hole")
        }
        return Rule(name: name, layer: layer, hyps: hyps, concl: concl, fresh: freshSet, dv: pairs,
                    vars: vars, arity: arity)
    }

    /// Disjoint pairs as given (lists of names), as sets of symbols.
    private func pairSets(_ lists: [[String]]) -> [Set<Int>] { lists.map { Set($0.map { symbol($0) }) } }

    private func showPair(_ p: Pair) -> String { [names[p.a], names[p.b]].sorted().joined(separator: " and ") }

    // MARK: Axioms and theorems

    @discardableResult
    func addAxiom(name: String, layer: String, hyps: [Hyp], concl: Node, fresh: [String],
                  dv: [[String]] = []) throws -> Rule {
        let s = symbol(name)
        if s == distinctName { throw Rejected("distinct is built in") }
        if rules[s] != nil { throw Rejected("\(name) is already defined") }
        // The layer (placement, logic, time, space, ..., import, metamath) is the front end's record of
        // where an axiom comes from; the kernel only needs it to be one.
        if layer.isEmpty || layer == "theorem" { throw Rejected("an axiom needs a layer other than theorem") }
        let rule = try makeRule(name: name, layer: layer, hyps: hyps, concl: concl, fresh: fresh, dv: pairSets(dv))
        rules[s] = rule
        return rule
    }

    /// Check a theorem's proof against the rules defined so far. On success the theorem becomes a rule
    /// (with no fresh variables), usable by later steps and as the discharge of rule-premises.
    ///
    /// proofDV: the disjoint pairs the proof may use, which may name variables of the proof the statement
    /// does not use. dv: the theorem's own pairs as a rule, which must be exactly the pairs of proofDV
    /// among its statement's variables (recomputed here, so an export cannot drop a needed pair).
    @discardableResult
    func checkTheorem(name: String, hyps: [Hyp], concl: Node, fresh: [String], steps: [Step],
                      dv: [[String]] = [], proofDV: [[String]] = []) throws -> Rule {
        let s = symbol(name)
        if s == distinctName { throw Rejected("distinct is built in") }
        if rules[s] != nil { throw Rejected("\(name) is already defined") }
        var hypLines: [Node] = []
        for h in hyps {
            guard case .line(let x) = h else {
                throw Rejected("a theorem's hypotheses are statements; [.. |- ..] premises belong to rules")
            }
            hypLines.append(x)
        }
        if !fresh.isEmpty { throw Rejected("a theorem has no fresh variables") }
        var statementVars = Set<Int>()
        for x in hypLines + [concl] { statementVars.formUnion(variableNames(x)) }
        var proofPairs = Set<Pair>()
        var ownPairs: [Set<Int>] = []
        for p in pairSets(proofDV) {
            guard p.count == 1 || p.count == 2 else { throw Rejected("a disjoint pair names two variables") }
            if p.count == 2 { let xs = p.sorted(); proofPairs.insert(Pair(xs[0], xs[1])) }
            if p.isSubset(of: statementVars) { ownPairs.append(p) }
        }
        if Set(ownPairs) != Set(pairSets(dv)) {
            throw Rejected("the theorem's disjoint pairs must be those of its proof among its statement's variables")
        }
        let statement = try makeRule(name: name, layer: "theorem", hyps: hyps, concl: concl, fresh: [], dv: ownPairs)
        var lines: [Int: Node] = [:]
        for (i, h) in hypLines.enumerated() { lines[symbol("h\(i + 1)")] = h }
        var last: Node? = nil
        for step in steps {
            do {
                let out = try checkStep(step, lines, statementVars, proofPairs)
                lines[symbol(step.label)] = out
                last = out
            } catch let e as Rejected {
                throw Rejected("\(name)/\(step.label): \(e.message)")
            }
        }
        guard let l = last, l == concl else {
            throw Rejected("the last line is not the statement\n   statement \(show(concl))\n   last line \(last.map { show($0) } ?? "-")")
        }
        rules[s] = statement
        return statement
    }

    private func checkStep(_ step: Step, _ lines: [Int: Node], _ statementVars: Set<Int>,
                           _ proofPairs: Set<Pair>) throws -> Node {
        if lines[symbol(step.label)] != nil { throw Rejected("line \(step.label) defined twice") }

        if symbol(step.rule) == distinctName {
            if !step.refs.isEmpty { throw Rejected("distinct takes no lines") }
            var a: Node? = nil, b: Node? = nil
            for (v, value) in step.subst {
                guard case .one(let x) = value else { throw Rejected("distinct takes two placements, not lists") }
                if v == "A" && a == nil { a = x } else if v == "B" && b == nil { b = x } else {
                    throw Rejected("distinct takes exactly A and B")
                }
            }
            guard let a, let b else { throw Rejected("distinct takes exactly A and B") }
            return try distinct(a, b)
        }

        guard let rule = rules[symbol(step.rule)] else { throw Rejected("unknown rule \(step.rule)") }

        // Every variable of the rule gets a value, and nothing else does.
        var given: [Int: Value] = [:]
        for (v, value) in step.subst {
            let s = symbol(v)
            if given[s] != nil { throw Rejected("\(v) is given twice") }
            given[s] = value
        }
        let missing = rule.vars.keys.filter { given[$0] == nil }.map { names[$0] }.sorted()
        let extra = given.keys.filter { rule.vars[$0] == nil }.map { names[$0] }.sorted()
        if !missing.isEmpty || !extra.isEmpty {
            throw Rejected("\(step.rule) needs exactly its variables"
                           + (missing.isEmpty ? "" : " (missing \(missing.joined(separator: ", ")))")
                           + (extra.isEmpty ? "" : " (extra \(extra.joined(separator: ", ")))"))
        }

        // Kinds: a term variable gets one term, a spread variable a list of petals, a context variable a
        // term whose loose holes are among its own arguments' holes. (Sorted, so messages are stable.)
        let byName: (Int, Int) -> Bool = { self.names[$0] < self.names[$1] }
        for v in rule.vars.keys.sorted(by: byName) {
            let kind = rule.vars[v]!
            let value = given[v]!
            let vname = names[v]
            switch kind {
            case .spread:
                guard case .many(let xs) = value else { throw Rejected("\(vname) is a spread variable; give a list {...}") }
                for x in xs {
                    try wellFormed(x, .petal)
                    if !looseOf[x].isEmpty { throw Rejected("\(vname) has a loose hole") }
                }
            case .term:
                guard case .one(let x) = value else { throw Rejected("\(vname) is not a spread variable") }
                try checkOneTerm(x, vname)
                if !looseOf[x].isEmpty { throw Rejected("\(vname) has a loose hole") }
            case .context:
                guard case .one(let x) = value else { throw Rejected("\(vname) is not a spread variable") }
                try checkOneTerm(x, vname)
                let count = rule.arity[v] ?? 1
                if looseOf[x].contains(where: { $0 >= count }) {
                    throw Rejected("context \(vname) may bind only its own holes")
                }
            }
        }

        // Fresh variables: the value is a single variable of the proof, not in the theorem's statement
        // and not in any other value of this step (nor, below, in the extra hypothesis lines).
        var freshNames: [Int] = []
        for f in rule.fresh.sorted(by: byName) {
            var single: Int? = nil
            switch (rule.vars[f]!, given[f]!) {
            case (.term, .one(let x)) where keys[x].kind == .term:
                single = keys[x].a
            case (.spread, .many(let xs)) where xs.count == 1 && keys[xs[0]].kind == .spread:
                single = keys[xs[0]].a
            default:
                break
            }
            guard let fname = single else { throw Rejected("\(names[f]) must be a fresh variable of the proof") }
            if statementVars.contains(fname) {
                throw Rejected("fresh \(names[fname]) occurs in the theorem's statement")
            }
            for other in given.keys.sorted(by: byName) where other != f && occurs(fname, given[other]!) {
                throw Rejected("fresh \(names[fname]) occurs in the value of \(names[other])")
            }
            freshNames.append(fname)
        }

        // Disjoint pairs (Metamath's condition on substitution): for a pair (a, b) of the rule, every
        // variable of a's value and every variable of b's value differ and are declared disjoint.
        for p in rule.dv.sorted(by: { byName($0.a, $1.a) || ($0.a == $1.a && byName($0.b, $1.b)) }) {
            let xs = [p.a, p.b].sorted(by: byName)
            guard case .one(let va) = given[xs[0]]!, case .one(let vb) = given[xs[1]]! else {
                throw Rejected("a disjoint pair must be two term variables")
            }
            for u in variableNames(va).sorted(by: byName) {
                for w in variableNames(vb).sorted(by: byName) {
                    if u == w {
                        throw Rejected("\(step.rule) needs \(names[xs[0]]) and \(names[xs[1]]) disjoint; both hold \(names[u])")
                    }
                    if !proofPairs.contains(Pair(u, w)) {
                        throw Rejected("\(step.rule) needs \(showPair(Pair(u, w))) declared disjoint")
                    }
                }
            }
        }

        if step.refs.count != rule.hyps.count {
            throw Rejected("\(step.rule) takes \(rule.hyps.count) premises, got \(step.refs.count)")
        }
        var extraLines: [Node] = []
        for (i, (h, r)) in zip(rule.hyps, step.refs).enumerated() {
            switch h {
            case .premise(let premiseHyps, let premiseConcl):
                let tname: String, extras: [String]
                switch r {
                case .plain(let n): tname = n; extras = []
                case .theorem(let n, let e): tname = n; extras = e
                }
                guard let t = rules[symbol(tname)] else {
                    throw Rejected("premise \(i + 1) of \(step.rule) needs a checked theorem; no \(tname)")
                }
                if !t.fresh.isEmpty { throw Rejected("\(tname) has fresh variables; it is not a derived rule") }
                // t is used here with its own variables (its statement must equal the instantiated
                // premise), so its disjoint pairs must be declared by this proof too. (kernel.py does not
                // check this; README.md, "Stricter than kernel.py".)
                for p in t.dv.sorted(by: { byName($0.a, $1.a) || ($0.a == $1.a && byName($0.b, $1.b)) })
                where !proofPairs.contains(p) {
                    throw Rejected("\(tname) needs \(showPair(p)) declared disjoint")
                }
                var extraNodes: [Node] = []
                for e in extras {
                    guard let l = lines[symbol(e)] else { throw Rejected("no line \(e)") }
                    extraNodes.append(l)
                }
                extraLines += extraNodes
                let wantHyps = try premiseHyps.map { try subst($0, given) } + extraNodes
                let wantConcl = try subst(premiseConcl, given)
                var tHyps: [Node] = []
                var allLines = true
                for th in t.hyps {
                    if case .line(let x) = th { tHyps.append(x) } else { allLines = false }
                }
                if !allLines || tHyps != wantHyps || t.concl != wantConcl {
                    throw Rejected("\(tname) is not premise \(i + 1) of \(step.rule)\n"
                                   + "   needed \(wantHyps.map { show($0) }.joined(separator: ", ")) |- \(show(wantConcl))\n"
                                   + "   \(tname) \(t.hyps.map { showHyp($0) }.joined(separator: ", ")) |- \(show(t.concl))")
                }
            case .line(let pattern):
                guard case .plain(let label) = r else {
                    throw Rejected("premise \(i + 1) of \(step.rule) is a line, not a theorem")
                }
                guard let l = lines[symbol(label)] else { throw Rejected("no line \(label)") }
                let want = try subst(pattern, given)
                if want != l {
                    throw Rejected("line \(label) is not hypothesis \(i + 1) of \(step.rule)\n"
                                   + "   needed \(show(want))\n   line   \(show(l))")
                }
            }
        }
        for fname in freshNames {
            for x in extraLines where occurs(fname, x) {
                throw Rejected("fresh \(names[fname]) occurs in an extra hypothesis")
            }
        }
        let out = try subst(rule.concl, given)
        if !looseOf[out].isEmpty { throw Rejected("the result has a loose hole") }
        return out
    }

    /// A term or context value stands for one placement: not a spread, a merge or a tuple (which would
    /// change the number of petals where the variable stands), and not a role mark (arguments never are).
    private func checkOneTerm(_ x: Node, _ vname: String) throws {
        switch keys[x].kind {
        case .spread, .splice, .tuple:
            throw Rejected("\(vname) must be one term, not a spread, a merge or a tuple")
        default:
            break
        }
        if isRoleMark(x) { throw Rejected("\(vname) cannot be a role mark") }
        try wellFormed(x, .term)
    }

    // MARK: A compact printer, for messages

    func show(_ n: Node, limit: Int = 400) -> String {
        var out = ""
        render(n, &out, limit)
        return out.count > limit ? String(out.prefix(limit)) + " ..." : out
    }

    func showHyp(_ h: Hyp) -> String {
        switch h {
        case .line(let x): return show(x)
        case .premise(let hs, let c): return "[" + hs.map { show($0) }.joined(separator: ", ") + " |- " + show(c) + "]"
        }
    }

    private func render(_ n: Node, _ out: inout String, _ limit: Int) {
        if out.utf8.count > limit { return }
        let k = keys[n]
        func list(_ xs: [Node]) {
            for (i, x) in xs.enumerated() {
                if i > 0 { out += ", " }
                render(x, &out, limit)
            }
        }
        switch k.kind {
        case .mark, .term, .bare: out += names[k.a]
        case .spread: out += names[k.a] + "..."
        case .hole: out += "_\(k.a)"
        case .splice: render(k.kids[0], &out, limit); out += "*"
        case .function: out += names[k.a] + "("; list(k.kids); out += ")"
        case .tuple: out += "T("; list(k.kids); out += ")"
        case .context:
            out += names[k.a] + "["
            let arg = k.kids[0]
            if keys[arg].kind == .tuple { list(keys[arg].kids) } else { render(arg, &out, limit) }
            out += "]"
        case .place:
            if let (label, args) = unapp(n) {
                out += label + "("; list(args); out += ")"
            } else {
                out += "("
                for (i, c) in k.kids.enumerated() {
                    if i > 0 { out += " " }
                    render(c, &out, limit)
                }
                out += ")"
            }
        }
    }

    /// (label, args) if n is a labelled application (f (#1 a1) ... (#n an)).
    private func unapp(_ n: Node) -> (String, [Node])? {
        let petals = keys[n].kids
        let labels = petals.filter { keys[$0].kind == .mark && !isRoleMark($0) }
        guard labels.count == 1 else { return nil }
        var args: [Int: Node] = [:]
        for c in petals where c != labels[0] {
            guard keys[c].kind == .place, keys[c].kids.count == 2 else { return nil }
            let roles = keys[c].kids.filter { isRoleMark($0) }
            guard roles.count == 1, let i = Int(String(names[keys[roles[0]].a].dropFirst())), args[i] == nil else { return nil }
            args[i] = keys[c].kids.first { $0 != roles[0] }
        }
        guard args.keys.sorted() == Array(1..<(args.count + 1)) else { return nil }
        return (names[keys[labels[0]].a], (1..<(args.count + 1)).map { args[$0]! })
    }
}
