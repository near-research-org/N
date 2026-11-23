// Stream.swift: read an n1-export-v2 stream (tactics/export_mm.py) and re-check every theorem with
// the kernel, in one pass.
//
// n1-export-v1 repeats whole trees in every substitution; for set.mm that would be many gigabytes.
// n1-export-v2 writes every node once and then cites it by number, one record per line:
//
//   n1-export-v2                      the first line
//   meta "key" "value"                provenance, printed, no meaning for the kernel
//   A "name" | V "name" | S "name" | B "name" | H k | U i | C "name" i | F "name" i... | T i... | P i...
//                                     a node (the forms of n1-export-v1); it gets the next number
//   axiom "name" "layer" | theorem "name"     a rule starts; its statement's nodes come before it
//   hyp i | premise c h...            a hypothesis: a line, or a rule-premise [h... |- c]
//   concl i
//   fresh "X"...                      the fresh variables (at most one record)
//   dv "a" "b"                        a disjoint pair of the statement
//   pdv "a" "b"                       a disjoint pair the proof may use (theorems; also "a" alone)
//   step "label" "rule"               a proof step, then its values, then its references:
//   val "X" i | vals "Xs" i...        a variable's value: one node, or a spread's petals
//   ref "label" | thm "name" "line"...    a cited line, or a theorem discharging a rule-premise
//   end                               the rule ends; an axiom loads, a theorem is checked
//
// Records come in that order within a rule: hypotheses, the conclusion, fresh, dv, pdv, then the
// proof. Numbers are dense. A node outside a rule is global and can be cited until the end. A node
// inside a theorem's proof belongs to that proof: it cites global nodes and the proof's earlier nodes,
// and after `end` its number is given again. A statement cites global nodes only. Nodes are interned
// in the kernel's store, so numbers are only the export's shorthand: equality is the store's.
//
// The format is read strictly: one space between fields, no empty or unknown record, names as JSON
// strings, numbers as naturals without leading zeros, every line ended by a newline. A record that
// breaks the format refuses the whole export (exit code 2); a rule the kernel refuses is reported and
// the stream goes on, as in n1-export-v1.

import Foundation

/// The lines of a file, read in chunks; each line is handed to `body` without its newline.
func forEachLine(_ path: String, _ body: (UnsafeBufferPointer<UInt8>, Int) throws -> Void) throws {
    guard let handle = FileHandle(forReadingAtPath: path) else { throw Malformed("cannot read \(path)") }
    defer { try? handle.close() }
    var buf: [UInt8] = []
    var lineNumber = 0
    var eof = false
    while !eof {
        let chunk = try handle.read(upToCount: 1 << 22) ?? Data()
        if chunk.isEmpty { eof = true } else { buf.append(contentsOf: chunk) }
        var start = 0
        try buf.withUnsafeBufferPointer { p in
            guard let base = p.baseAddress else { return }
            while start < p.count, let hit = memchr(base + start, 0x0A, p.count - start) {
                let end = base.distance(to: hit.assumingMemoryBound(to: UInt8.self))
                lineNumber += 1
                try body(UnsafeBufferPointer(rebasing: p[start..<end]), lineNumber)
                start = end + 1
            }
        }
        buf.removeSubrange(0..<start)
    }
    if !buf.isEmpty { throw Malformed("line \(lineNumber + 1): the last line does not end with a newline") }
}

/// The fields of one record: a tag, then fields each after one space.
struct Fields {
    let b: UnsafeBufferPointer<UInt8>
    var i = 0

    init(_ b: UnsafeBufferPointer<UInt8>) { self.b = b }

    var more: Bool { i < b.count }

    mutating func tag() throws -> String {
        var j = i
        while j < b.count && b[j] != 0x20 { j += 1 }
        if j == i { throw Malformed("an empty record or a record starting with a space") }
        let s = String(decoding: UnsafeBufferPointer(rebasing: b[i..<j]), as: UTF8.self)
        i = j
        return s
    }

    private mutating func space() throws {
        guard i + 1 < b.count, b[i] == 0x20 else { throw Malformed("expected one space and a field") }
        i += 1
    }

    private func fieldEnds() throws {
        if i < b.count && b[i] != 0x20 { throw Malformed("a field runs into the next") }
    }

    /// A natural number: decimal digits, no leading zero.
    mutating func nat() throws -> Int {
        try space()
        let start = i
        var v = 0
        while i < b.count, b[i] >= 0x30, b[i] <= 0x39 {
            let (m, o1) = v.multipliedReportingOverflow(by: 10)
            let (a, o2) = m.addingReportingOverflow(Int(b[i] - 0x30))
            if o1 || o2 { throw Malformed("a number is too large") }
            v = a
            i += 1
        }
        if i == start { throw Malformed("expected a number") }
        if b[start] == 0x30 && i - start > 1 { throw Malformed("a number with a leading zero") }
        try fieldEnds()
        return v
    }

    /// A name: a JSON string (RFC 8259), valid UTF-8.
    mutating func name() throws -> String {
        try space()
        guard b[i] == 0x22 else { throw Malformed("expected a name (a JSON string)") }
        i += 1
        let start = i
        var plain = true            // printable ASCII without escapes: the bytes are the string
        while i < b.count && b[i] != 0x22 {
            let c = b[i]
            if c < 0x20 { throw Malformed("a control character in a name") }
            if c == 0x5C {
                plain = false
                i += 2              // the escaped byte is checked below
                continue
            }
            if c >= 0x80 { plain = false }
            i += 1
        }
        guard i < b.count else { throw Malformed("an unterminated name") }
        let end = i
        i += 1
        try fieldEnds()
        if plain { return String(decoding: UnsafeBufferPointer(rebasing: b[start..<end]), as: UTF8.self) }
        return try unescape(start, end)
    }

    private func unescape(_ start: Int, _ end: Int) throws -> String {
        var out: [UInt8] = []
        var j = start
        func hex4() throws -> UInt32 {
            guard j + 4 <= end else { throw Malformed("a short \\u escape") }
            var v: UInt32 = 0
            for _ in 0..<4 {
                let c = b[j]
                let d: UInt32
                switch c {
                case 0x30...0x39: d = UInt32(c - 0x30)
                case 0x61...0x66: d = UInt32(c - 0x61 + 10)
                case 0x41...0x46: d = UInt32(c - 0x41 + 10)
                default: throw Malformed("a bad \\u escape")
                }
                v = v * 16 + d
                j += 1
            }
            return v
        }
        while j < end {
            let c = b[j]
            j += 1
            if c != 0x5C { out.append(c); continue }
            guard j < end else { throw Malformed("an unterminated escape") }
            let e = b[j]
            j += 1
            switch e {
            case 0x22: out.append(0x22)
            case 0x5C: out.append(0x5C)
            case 0x2F: out.append(0x2F)
            case 0x62: out.append(0x08)
            case 0x66: out.append(0x0C)
            case 0x6E: out.append(0x0A)
            case 0x72: out.append(0x0D)
            case 0x74: out.append(0x09)
            case 0x75:
                var u = try hex4()
                if (0xD800...0xDBFF).contains(u) {
                    guard j + 1 < end, b[j] == 0x5C, b[j + 1] == 0x75 else { throw Malformed("a lone surrogate") }
                    j += 2
                    let low = try hex4()
                    guard (0xDC00...0xDFFF).contains(low) else { throw Malformed("a bad surrogate pair") }
                    u = 0x10000 + ((u - 0xD800) << 10) + (low - 0xDC00)
                } else if (0xDC00...0xDFFF).contains(u) {
                    throw Malformed("a lone surrogate")
                }
                guard let scalar = Unicode.Scalar(u) else { throw Malformed("a bad code point") }
                out.append(contentsOf: Array(String(Character(scalar)).utf8))
            default:
                throw Malformed("a bad escape")
            }
        }
        let s = String(decoding: out, as: UTF8.self)
        guard Array(s.utf8) == out else { throw Malformed("invalid UTF-8 in a name") }
        return s
    }

    func done() throws {
        if i != b.count { throw Malformed("unexpected fields at the end of the record") }
    }
}

/// The state of one pass over a stream: the export's numbers, the rule being read, the tallies.
final class StreamChecker {
    let k = Kernel()
    let quiet: Bool, verbose: Bool

    private var ids: [Node] = []        // the export's numbers: the global table, then the current proof's
    private var nglobal = 0

    private enum Phase: Int { case outside, hyps, concl, fresh, dv, pdv, proof }
    private var phase = Phase.outside
    private var isTheorem = false
    private var name = "", layer = ""
    private var hyps: [Hyp] = []
    private var concl: Node = -1
    private var fresh: [String] = []
    private var dv: [[String]] = [], pdv: [[String]] = []
    private var steps: [Step] = []
    private var stepLabel = "", stepRule = ""
    private var stepSubst: [(String, Value)] = []
    private var stepRefs: [Ref] = []
    private var inStep = false

    var axioms: [String: Int] = [:]
    var refused = 0, theorems = 0, ok = 0, checkedSteps = 0
    var rejectedNames: [String] = []
    var checking: TimeInterval = 0

    init(quiet: Bool, verbose: Bool) { self.quiet = quiet; self.verbose = verbose }

    private func node(_ f: inout Fields) throws -> Node {
        let i = try f.nat()
        guard i < ids.count else { throw Malformed("node \(i) is not defined") }
        return ids[i]
    }

    private func global(_ f: inout Fields) throws -> Node {
        let i = try f.nat()
        guard i < nglobal else { throw Malformed("node \(i) is not in the global table (a statement cites global nodes)") }
        return ids[i]
    }

    private func nodes(_ f: inout Fields) throws -> [Node] {
        var out: [Node] = []
        while f.more { out.append(try node(&f)) }
        return out
    }

    private func names(_ f: inout Fields) throws -> [String] {
        var out: [String] = []
        while f.more { out.append(try f.name()) }
        return out
    }

    private func closeStep() {
        guard inStep else { return }
        steps.append(Step(label: stepLabel, rule: stepRule, subst: stepSubst, refs: stepRefs))
        stepSubst = []
        stepRefs = []
        inStep = false
    }

    /// Move to phase `to` from one of the phases `from`.
    private func advance(_ to: Phase, from: Set<Phase>, _ what: String) throws {
        guard from.contains(phase) else {
            throw Malformed(phase == .outside ? "\(what) outside a rule" : "\(what) out of order in \(name)")
        }
        phase = to
    }

    func record(_ line: UnsafeBufferPointer<UInt8>) throws {
        var f = Fields(line)
        let tag = try f.tag()
        switch tag {
        case "A", "V", "S", "B", "H", "U", "C", "F", "T", "P":
            if phase != .outside {
                guard isTheorem, phase.rawValue >= Phase.concl.rawValue else {
                    throw Malformed("a node inside \(name)'s statement (its nodes come before the rule)")
                }
                closeStep()
                phase = .proof
            }
            let n: Node
            switch tag {
            case "A": n = k.mark(try f.name())
            case "V": n = k.termVar(try f.name())
            case "S": n = k.spreadVar(try f.name())
            case "B": n = k.bareVar(try f.name())
            case "H": n = try k.hole(try f.nat())
            case "U": n = k.splice(try node(&f))
            case "C": n = k.context(try f.name(), try node(&f))
            case "F": n = k.function(try f.name(), try nodes(&f))
            case "T": n = k.tuple(try nodes(&f))
            default: n = try k.place(try nodes(&f))
            }
            try f.done()
            ids.append(n)
            if phase == .outside { nglobal = ids.count }
        case "meta":
            guard phase == .outside else { throw Malformed("meta inside a rule") }
            let key = try f.name(), value = try f.name()
            try f.done()
            print("  meta      \(key): \(value)")
        case "axiom", "theorem":
            try advance(.hyps, from: [.outside], tag)
            isTheorem = tag == "theorem"
            name = try f.name()
            layer = isTheorem ? "theorem" : try f.name()
            try f.done()
            hyps = []; concl = -1; fresh = []; dv = []; pdv = []; steps = []
        case "hyp":
            try advance(.hyps, from: [.hyps], tag)
            hyps.append(.line(try global(&f)))
            try f.done()
        case "premise":
            try advance(.hyps, from: [.hyps], tag)
            let c = try global(&f)
            var hs: [Node] = []
            while f.more { hs.append(try global(&f)) }
            hyps.append(.premise(hs, c))
        case "concl":
            try advance(.concl, from: [.hyps], tag)
            concl = try global(&f)
            try f.done()
        case "fresh":
            try advance(.fresh, from: [.concl], tag)
            fresh = try names(&f)
            if fresh.isEmpty { throw Malformed("an empty fresh record") }
        case "dv":
            try advance(.dv, from: [.concl, .fresh, .dv], tag)
            dv.append([try f.name(), try f.name()])
            try f.done()
        case "pdv":
            guard phase == .outside || isTheorem else { throw Malformed("pdv in the axiom \(name)") }
            try advance(.pdv, from: [.concl, .fresh, .dv, .pdv], tag)
            var p = [try f.name()]
            if f.more { p.append(try f.name()) }
            try f.done()
            pdv.append(p)
        case "step":
            guard phase == .outside || isTheorem else { throw Malformed("step in the axiom \(name)") }
            try advance(.proof, from: [.concl, .fresh, .dv, .pdv, .proof], tag)
            closeStep()
            stepLabel = try f.name()
            stepRule = try f.name()
            try f.done()
            inStep = true
        case "val", "vals":
            guard phase == .proof, inStep, stepRefs.isEmpty else { throw Malformed("\(tag) outside a step's values") }
            let v = try f.name()
            if tag == "val" {
                stepSubst.append((v, .one(try node(&f))))
                try f.done()
            } else {
                stepSubst.append((v, .many(try nodes(&f))))
            }
        case "ref":
            guard phase == .proof, inStep else { throw Malformed("ref outside a step") }
            stepRefs.append(.plain(try f.name()))
            try f.done()
        case "thm":
            guard phase == .proof, inStep else { throw Malformed("thm outside a step") }
            let t = try f.name()
            stepRefs.append(.theorem(t, try names(&f)))
        case "end":
            guard phase.rawValue >= Phase.concl.rawValue else {
                throw Malformed(phase == .outside ? "end outside a rule" : "\(name) ends without a conclusion")
            }
            try f.done()
            closeStep()
            finish()
            phase = .outside
            ids.removeSubrange(nglobal...)
        default:
            throw Malformed("unknown record \(tag)")
        }
    }

    /// The rule just read: an axiom loads; a theorem is checked, and only a checked theorem becomes a rule.
    private func finish() {
        if !isTheorem {
            do {
                try k.addAxiom(name: name, layer: layer, hyps: hyps, concl: concl, fresh: fresh, dv: dv)
                axioms[layer, default: 0] += 1
                if verbose { print("  axiom     \(name)  (\(layer))") }
            } catch {
                refused += 1
                print("  REFUSED   axiom \(name): \(error)")
            }
            return
        }
        theorems += 1
        let t0 = Date()
        do {
            try k.checkTheorem(name: name, hyps: hyps, concl: concl, fresh: fresh, steps: steps, dv: dv, proofDV: pdv)
            ok += 1
            checkedSteps += steps.count
            if !quiet { print("  ok        \(name)  (\(steps.count) steps)") }
        } catch {
            rejectedNames.append(name)
            print("  REJECTED  \(name): \(error)")
        }
        checking += Date().timeIntervalSince(t0)
        if quiet && theorems % 5000 == 0 {
            print("  \(theorems) theorems, \(ok) ok, \(checkedSteps) steps")
            fflush(stdout)
        }
    }

    func finishStream() throws {
        if phase != .outside { throw Malformed("the export ends inside \(name)") }
    }
}

/// A record that breaks the format, with its line number.
struct AtLine: Error, CustomStringConvertible {
    let number: Int
    let error: Malformed
    var description: String { "\(error) (line \(number))" }
}

/// True if the file starts with the n1-export-v2 header line.
func isStream(_ path: String) -> Bool {
    guard let h = FileHandle(forReadingAtPath: path) else { return false }
    defer { try? h.close() }
    let head = (try? h.read(upToCount: 13)) ?? Data()
    return head == Data("n1-export-v2\n".utf8)
}

func peakMemoryMB() -> Int {
    var u = rusage()
    getrusage(RUSAGE_SELF, &u)
    return Int(u.ru_maxrss) / 1_000_000        // ru_maxrss is in bytes on macOS
}

func runStream(_ path: String, quiet: Bool, verbose: Bool) -> Int32 {
    let start = Date()
    let c = StreamChecker(quiet: quiet, verbose: verbose)
    print("N1 Swift kernel: \(path) (n1-export-v2 stream)")
    do {
        try forEachLine(path) { line, number in
            do {
                if number == 1 {
                    guard line.elementsEqual("n1-export-v2".utf8) else { throw Malformed("not n1-export-v2") }
                } else {
                    try c.record(line)
                }
            } catch let e as Malformed {
                throw AtLine(number: number, error: e)
            }
        }
        try c.finishStream()
    } catch {
        print("\(error)")
        return 2
    }
    let seconds = Date().timeIntervalSince(start)
    let layers = c.axioms.keys.sorted().map { "\($0) \(c.axioms[$0]!)" }.joined(separator: ", ")
    print("axioms trusted: \(c.axioms.values.reduce(0, +)) (\(layers))" + (c.refused > 0 ? "; \(c.refused) REFUSED" : ""))
    print("Swift kernel: \(c.ok) of \(c.theorems) theorems re-checked ok (\(c.checkedSteps) steps), "
          + "\(c.theorems - c.ok) rejected, in \(String(format: "%.2f", seconds)) s "
          + "(checking \(String(format: "%.2f", c.checking)) s, reading \(String(format: "%.2f", seconds - c.checking)) s; "
          + "peak memory \(peakMemoryMB()) MB)")
    if !c.rejectedNames.isEmpty { print("rejected: \(c.rejectedNames.joined(separator: ", "))") }
    return c.ok == c.theorems && c.refused == 0 ? 0 : 1
}
