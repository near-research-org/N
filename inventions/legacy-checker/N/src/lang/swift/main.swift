// main.swift: read an N1 export and re-check every theorem with the Swift kernel, in definition
// order. Exit code 0 iff every axiom loads and every theorem checks.
//
//   n1check EXPORT [-v] [-q]      -v also lists the axioms as they load; -q leaves out the ok lines
//
// EXPORT is n1-export-v1 JSON (python3 -B n1.py export OUT.json), read whole by the strict JSON reader
// below rather than JSONSerialization, which refuses nesting deeper than about 512 levels; or an
// n1-export-v2 stream (tactics/export_mm.py), read in one pass by Stream.swift.

import Foundation

// MARK: - A strict JSON reader (RFC 8259)

indirect enum JSON {
    case null
    case bool(Bool)
    case int(Int)
    case number(Double)                 // not an integer (or too large for one)
    case string(String)
    case array([JSON])
    case object([String: JSON])
}

struct JSONReader {
    private let b: [UInt8]
    private var i = 0

    init(_ bytes: [UInt8]) { b = bytes }

    struct Failure: Error, CustomStringConvertible {
        let description: String
    }

    private func fail(_ what: String) -> Failure { Failure(description: "JSON: \(what) at byte \(i)") }

    mutating func document() throws -> JSON {
        skipSpace()
        let v = try value()
        skipSpace()
        if i != b.count { throw fail("trailing data") }
        return v
    }

    private mutating func skipSpace() {
        while i < b.count, b[i] == 0x20 || b[i] == 0x0A || b[i] == 0x0D || b[i] == 0x09 { i += 1 }
    }

    private mutating func value() throws -> JSON {
        guard i < b.count else { throw fail("unexpected end") }
        switch b[i] {
        case UInt8(ascii: "{"): return try object()
        case UInt8(ascii: "["): return try array()
        case UInt8(ascii: "\""): return .string(try string())
        case UInt8(ascii: "t"): try literal("true"); return .bool(true)
        case UInt8(ascii: "f"): try literal("false"); return .bool(false)
        case UInt8(ascii: "n"): try literal("null"); return .null
        default: return try number()
        }
    }

    private mutating func literal(_ word: String) throws {
        for c in word.utf8 {
            guard i < b.count, b[i] == c else { throw fail("bad literal") }
            i += 1
        }
    }

    private mutating func array() throws -> JSON {
        i += 1
        var out: [JSON] = []
        skipSpace()
        if i < b.count, b[i] == UInt8(ascii: "]") { i += 1; return .array(out) }
        while true {
            skipSpace()
            out.append(try value())
            skipSpace()
            guard i < b.count else { throw fail("unterminated array") }
            if b[i] == UInt8(ascii: ",") { i += 1; continue }
            if b[i] == UInt8(ascii: "]") { i += 1; return .array(out) }
            throw fail("expected , or ]")
        }
    }

    private mutating func object() throws -> JSON {
        i += 1
        var out: [String: JSON] = [:]
        skipSpace()
        if i < b.count, b[i] == UInt8(ascii: "}") { i += 1; return .object(out) }
        while true {
            skipSpace()
            guard i < b.count, b[i] == UInt8(ascii: "\"") else { throw fail("expected a key") }
            let key = try string()
            skipSpace()
            guard i < b.count, b[i] == UInt8(ascii: ":") else { throw fail("expected :") }
            i += 1
            skipSpace()
            let v = try value()
            if out[key] != nil { throw fail("duplicate key \(key)") }
            out[key] = v
            skipSpace()
            guard i < b.count else { throw fail("unterminated object") }
            if b[i] == UInt8(ascii: ",") { i += 1; continue }
            if b[i] == UInt8(ascii: "}") { i += 1; return .object(out) }
            throw fail("expected , or }")
        }
    }

    private mutating func hex4() throws -> UInt32 {
        guard i + 4 <= b.count else { throw fail("short \\u escape") }
        var v: UInt32 = 0
        for _ in 0..<4 {
            let c = b[i]
            let d: UInt32
            switch c {
            case UInt8(ascii: "0")...UInt8(ascii: "9"): d = UInt32(c - UInt8(ascii: "0"))
            case UInt8(ascii: "a")...UInt8(ascii: "f"): d = UInt32(c - UInt8(ascii: "a") + 10)
            case UInt8(ascii: "A")...UInt8(ascii: "F"): d = UInt32(c - UInt8(ascii: "A") + 10)
            default: throw fail("bad \\u escape")
            }
            v = v * 16 + d
            i += 1
        }
        return v
    }

    private mutating func string() throws -> String {
        i += 1
        var bytes: [UInt8] = []
        while true {
            guard i < b.count else { throw fail("unterminated string") }
            let c = b[i]
            i += 1
            if c == UInt8(ascii: "\"") { break }
            if c < 0x20 { throw fail("control character in a string") }
            if c != UInt8(ascii: "\\") { bytes.append(c); continue }
            guard i < b.count else { throw fail("unterminated escape") }
            let e = b[i]
            i += 1
            switch e {
            case UInt8(ascii: "\""): bytes.append(0x22)
            case UInt8(ascii: "\\"): bytes.append(0x5C)
            case UInt8(ascii: "/"): bytes.append(0x2F)
            case UInt8(ascii: "b"): bytes.append(0x08)
            case UInt8(ascii: "f"): bytes.append(0x0C)
            case UInt8(ascii: "n"): bytes.append(0x0A)
            case UInt8(ascii: "r"): bytes.append(0x0D)
            case UInt8(ascii: "t"): bytes.append(0x09)
            case UInt8(ascii: "u"):
                var u = try hex4()
                if (0xD800...0xDBFF).contains(u) {
                    guard i + 1 < b.count, b[i] == UInt8(ascii: "\\"), b[i + 1] == UInt8(ascii: "u") else {
                        throw fail("lone surrogate")
                    }
                    i += 2
                    let low = try hex4()
                    guard (0xDC00...0xDFFF).contains(low) else { throw fail("bad surrogate pair") }
                    u = 0x10000 + ((u - 0xD800) << 10) + (low - 0xDC00)
                } else if (0xDC00...0xDFFF).contains(u) {
                    throw fail("lone surrogate")
                }
                guard let scalar = Unicode.Scalar(u) else { throw fail("bad code point") }
                bytes.append(contentsOf: Array(String(Character(scalar)).utf8))
            default:
                throw fail("bad escape")
            }
        }
        let s = String(decoding: bytes, as: UTF8.self)
        guard Array(s.utf8) == bytes else { throw fail("invalid UTF-8 in a string") }
        return s
    }

    private mutating func number() throws -> JSON {
        let start = i
        func digit() -> Bool { i < b.count && b[i] >= UInt8(ascii: "0") && b[i] <= UInt8(ascii: "9") }
        if i < b.count, b[i] == UInt8(ascii: "-") { i += 1 }
        guard digit() else { throw fail("bad value") }
        if b[i] == UInt8(ascii: "0") { i += 1 } else { while digit() { i += 1 } }
        var integral = true
        if i < b.count, b[i] == UInt8(ascii: ".") {
            integral = false
            i += 1
            guard digit() else { throw fail("bad number") }
            while digit() { i += 1 }
        }
        if i < b.count, b[i] == UInt8(ascii: "e") || b[i] == UInt8(ascii: "E") {
            integral = false
            i += 1
            if i < b.count, b[i] == UInt8(ascii: "+") || b[i] == UInt8(ascii: "-") { i += 1 }
            guard digit() else { throw fail("bad number") }
            while digit() { i += 1 }
        }
        let text = String(decoding: b[start..<i], as: UTF8.self)
        if integral, let v = Int(text) { return .int(v) }
        return .number(Double(text) ?? .nan)
    }
}

// MARK: - The export, decoded into kernel inputs

struct Malformed: Error, CustomStringConvertible {
    let description: String
    init(_ d: String) { description = "malformed export: " + d }
}

func string(_ j: JSON?, _ what: String) throws -> String {
    guard case .string(let s)? = j else { throw Malformed("\(what) is not a string") }
    return s
}

func array(_ j: JSON?, _ what: String) throws -> [JSON] {
    guard case .array(let a)? = j else { throw Malformed("\(what) is not a list") }
    return a
}

func object(_ j: JSON?, _ what: String, keys: Set<String>, optional: Set<String> = []) throws -> [String: JSON] {
    guard case .object(let o)? = j else { throw Malformed("\(what) is not an object") }
    let have = Set(o.keys)
    let missing = keys.subtracting(have), unknown = have.subtracting(keys).subtracting(optional)
    if !missing.isEmpty { throw Malformed("\(what) lacks \(missing.sorted().joined(separator: ", "))") }
    if !unknown.isEmpty { throw Malformed("\(what) has unknown keys \(unknown.sorted().joined(separator: ", "))") }
    return o
}

func node(_ k: Kernel, _ j: JSON) throws -> Node {
    let a = try array(j, "a node")
    let tag = try string(a.first, "a node's tag")
    func arity(_ n: Int) throws { if a.count != n { throw Malformed("node \(tag) takes \(n - 1) field(s)") } }
    switch tag {
    case "A": try arity(2); return k.mark(try string(a[1], "a mark's name"))
    case "P": try arity(2); return try k.place(try array(a[1], "petals").map { try node(k, $0) })
    case "V": try arity(2); return k.termVar(try string(a[1], "a variable's name"))
    case "S": try arity(2); return k.spreadVar(try string(a[1], "a variable's name"))
    case "B": try arity(2); return k.bareVar(try string(a[1], "a variable's name"))
    case "C": try arity(3); return k.context(try string(a[1], "a context's name"), try node(k, a[2]))
    case "H":
        try arity(2)
        guard case .int(let n) = a[1] else { throw Malformed("a hole's index is not an integer") }
        return try k.hole(n)
    case "U": try arity(2); return k.splice(try node(k, a[1]))
    case "F": try arity(3); return k.function(try string(a[1], "a function's name"), try array(a[2], "arguments").map { try node(k, $0) })
    case "T": try arity(2); return k.tuple(try array(a[1], "arguments").map { try node(k, $0) })
    default: throw Malformed("unknown node tag \(tag)")
    }
}

func hyp(_ k: Kernel, _ j: JSON) throws -> Hyp {
    if case .object = j {
        let o = try object(j, "a hypothesis", keys: ["rule_premise"])
        let p = try object(o["rule_premise"], "a rule-premise", keys: ["hyps", "concl"])
        return .premise(try array(p["hyps"], "a premise's hyps").map { try node(k, $0) }, try node(k, p["concl"]!))
    }
    return .line(try node(k, j))
}

/// A substitution value: a node (a list whose first item is its tag) or a list of nodes.
func value(_ k: Kernel, _ j: JSON) throws -> Value {
    let a = try array(j, "a substitution value")
    if case .string? = a.first { return .one(try node(k, j)) }
    return .many(try a.map { try node(k, $0) })
}

func ref(_ j: JSON) throws -> Ref {
    if case .string(let s) = j { return .plain(s) }
    let o = try object(j, "a reference", keys: ["thm", "extras"])
    return .theorem(try string(o["thm"], "a theorem reference"),
                    try array(o["extras"], "extras").map { try string($0, "an extra line") })
}

/// Disjoint pairs: [[a, b], ...] (a theorem's proof_dv may also hold [a], from a pair a, a).
func pairs(_ j: JSON?, _ what: String) throws -> [[String]] {
    guard let j else { return [] }
    return try array(j, what).map { try array($0, "a disjoint pair").map { try string($0, "a variable's name") } }
}

func step(_ k: Kernel, _ j: JSON) throws -> Step {
    let o = try object(j, "a step", keys: ["label", "rule", "subst", "refs"])
    guard case .object(let s)? = o["subst"] else { throw Malformed("a step's subst is not an object") }
    var subst: [(String, Value)] = []
    for name in s.keys.sorted() { subst.append((name, try value(k, s[name]!))) }
    return Step(label: try string(o["label"], "a label"), rule: try string(o["rule"], "a rule name"),
                subst: subst, refs: try array(o["refs"], "refs").map(ref))
}

// MARK: - Main

func run(_ args: [String]) -> Int32 {
    let verbose = args.contains("-v")
    let quiet = args.contains("-q")
    let paths = args.filter { !$0.hasPrefix("-") }
    guard paths.count == 1 else {
        print("usage: n1check EXPORT [-v] [-q]")
        return 2
    }
    if isStream(paths[0]) { return runStream(paths[0], quiet: quiet, verbose: verbose) }
    let start = Date()
    guard let data = FileManager.default.contents(atPath: paths[0]) else {
        print("cannot read \(paths[0])")
        return 2
    }
    let doc: [String: JSON], entries: [JSON]
    do {
        var reader = JSONReader([UInt8](data))
        let top = try reader.document()
        doc = try object(top, "the export", keys: ["format", "rules"])
        let format = try string(doc["format"], "format")
        guard format == "n1-export-v1" else { print("unknown export format \(format)"); return 2 }
        entries = try array(doc["rules"], "rules")
    } catch {
        print("\(error)")
        return 2
    }

    let k = Kernel()
    var axioms: [String: Int] = [:]
    var refused = 0, theorems = 0, ok = 0, steps = 0
    var rejectedNames: [String] = []
    print("N1 Swift kernel: \(paths[0]) (\(entries.count) entries)")
    for (n, entry) in entries.enumerated() {
        var name = "entry \(n + 1)"
        var isTheorem = false
        do {
            guard case .object(let o) = entry else { throw Malformed("entry \(n + 1) is not an object") }
            name = try string(o["name"], "a rule's name")
            let layer = try string(o["layer"], "\(name)'s layer")
            isTheorem = layer == "theorem"
            if isTheorem { theorems += 1 }
            let e = try object(entry, name, keys: isTheorem ? ["name", "layer", "fresh", "hyps", "concl", "steps"]
                                                            : ["name", "layer", "fresh", "hyps", "concl"],
                               optional: isTheorem ? ["dv", "proof_dv"] : ["dv"])
            let fresh = try array(e["fresh"], "\(name)'s fresh").map { try string($0, "a fresh variable") }
            let hyps = try array(e["hyps"], "\(name)'s hyps").map { try hyp(k, $0) }
            let concl = try node(k, e["concl"]!)
            let dv = try pairs(e["dv"], "\(name)'s dv")
            if isTheorem {
                let proof = try array(e["steps"], "\(name)'s steps").map { try step(k, $0) }
                try k.checkTheorem(name: name, hyps: hyps, concl: concl, fresh: fresh, steps: proof,
                                   dv: dv, proofDV: try pairs(e["proof_dv"], "\(name)'s proof_dv"))
                ok += 1
                steps += proof.count
                if !quiet { print("  ok        \(name)  (\(proof.count) steps)") }
            } else {
                try k.addAxiom(name: name, layer: layer, hyps: hyps, concl: concl, fresh: fresh, dv: dv)
                axioms[layer, default: 0] += 1
                if verbose { print("  axiom     \(name)  (\(layer))") }
            }
        } catch {
            if isTheorem {
                rejectedNames.append(name)
                print("  REJECTED  \(name): \(error)")
            } else {
                refused += 1
                print("  REFUSED   axiom \(name): \(error)")
            }
        }
    }
    let seconds = Date().timeIntervalSince(start)
    let layers = axioms.keys.sorted().map { "\($0) \(axioms[$0]!)" }.joined(separator: ", ")
    print("axioms trusted: \(axioms.values.reduce(0, +)) (\(layers))" + (refused > 0 ? "; \(refused) REFUSED" : ""))
    print("Swift kernel: \(ok) of \(theorems) theorems re-checked ok (\(steps) steps), "
          + "\(theorems - ok) rejected, in \(String(format: "%.2f", seconds)) s")
    if !rejectedNames.isEmpty { print("rejected: \(rejectedNames.joined(separator: ", "))") }
    return ok == theorems && refused == 0 ? 0 : 1
}

// Deep terms recurse deeply; run on a thread with a large stack rather than the main thread's 8 MB.
final class ExitCode: @unchecked Sendable { var value: Int32 = 1 }
let exitCode = ExitCode()
let done = DispatchSemaphore(value: 0)
let args = Array(CommandLine.arguments.dropFirst())
let worker = Thread {
    exitCode.value = run(args)
    done.signal()
}
worker.stackSize = 1 << 29
worker.start()
done.wait()
exit(exitCode.value)
