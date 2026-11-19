"""Catalog paging, resumable frontier storage and kernel replay for N search."""

import fcntl
import json
import math
import os
import re
import sqlite3
import subprocess
import tempfile
import time
import zlib
from contextlib import closing
from hashlib import sha256
from pathlib import Path

from .compiler import ROOT, find_bend, proof_source
from .lean import (
    LeanEmitError,
    _emit_resolved,
    lean_environment,
    namespace_for,
    typed_scope,
)
from .search_scope import projection
from .typed_library import index_path, scope_fields, value_scope

PAGE = 24


def catalog_record(row):
    return "\t".join((row[0], *projection(row[4])))


def catalog_page(catalog, siblings, goal, phase, last):
    if phase == 0:
        return ["context"], 1, ""
    if phase == 1:
        rows = [(name, value) for name, value in siblings if name > last][:PAGE]
        return (
            [row for _, row in rows],
            1 if len(rows) == PAGE else 2,
            rows[-1][0] if len(rows) == PAGE else "",
        )
    keys = goal["keys"]
    pairs = []
    if len(keys) == 2:
        for a, b in (keys, keys[::-1]):
            pairs += [(a, b), (a, "*"), ("*", b), ("*", "*")]
    pairs = list(dict.fromkeys(pairs))
    # Prefer the goal's conclusion keys. Subsequently page through the entire
    # library: a rewrite or a definitionally equal conclusion can have other keys.
    if catalog is None or phase > 2 + len(pairs):
        return [], None, ""
    if phase == 2 + len(pairs):
        rows = catalog.execute(
            "SELECT name,scope FROM rules WHERE name>? ORDER BY name LIMIT ?",
            (last, PAGE),
        ).fetchall()
    else:
        rows = catalog.execute(
            "SELECT name,scope FROM rules WHERE lhs=? AND rhs=? AND name>? ORDER BY name LIMIT ?",
            (*pairs[phase - 2], last, PAGE),
        ).fetchall()
    records = [
        catalog_record(zlib.decompress(blob).decode().split("\t")) for _, blob in rows
    ]
    return (
        records,
        phase if len(rows) == PAGE else phase + 1,
        rows[-1][0] if len(rows) == PAGE else "",
    )


def frontier_key(state):
    # Rename holes by first appearance. A circular rule that merely allocates
    # a fresh hole returns to the same comparison under the same givens.
    names = {}
    canonical = re.sub(
        r"\?[^# :;|]+", lambda m: names.setdefault(m[0], "?" + str(len(names))), state
    )
    return sha256(canonical.encode()).hexdigest()


def summarize(state):
    goals = []
    for row in state.split("|"):
        _, term, _ = row.split(":")
        symbols = list(
            dict.fromkeys(word[1:] for word in term.split() if word.startswith("c"))
        )
        goals.append(", ".join(symbols[:6]) or term[:100])
    return goals


def initialize(db):
    db.executescript("""
        CREATE TABLE IF NOT EXISTS frontier (
            id INTEGER PRIMARY KEY, priority INTEGER, path TEXT, goal TEXT, ancestors TEXT,
            phase INTEGER DEFAULT 0, cursor TEXT DEFAULT '');
        CREATE INDEX IF NOT EXISTS next_branch ON frontier(priority,id);
        CREATE TABLE IF NOT EXISTS result (key TEXT PRIMARY KEY, value TEXT);
        CREATE TABLE IF NOT EXISTS candidates (id INTEGER PRIMARY KEY, path TEXT UNIQUE);
        CREATE TABLE IF NOT EXISTS tried (branch INTEGER, step TEXT, PRIMARY KEY(branch,step));
    """)


def put(db, key, value):
    db.execute("INSERT OR REPLACE INTO result VALUES (?,?)", (key, json.dumps(value)))


def get(db, key, default=None):
    record = db.execute("SELECT value FROM result WHERE key=?", (key,)).fetchone()
    return json.loads(record[0]) if record else default


def enqueue(db, path, goal, ancestors, priority):
    key = frontier_key(goal["state"])
    if key in ancestors:
        return
    ancestors = [*ancestors, key]
    db.execute(
        "INSERT INTO frontier(priority,path,goal,ancestors) VALUES (?,?,?,?)",
        (priority, json.dumps(path), json.dumps(goal), json.dumps(ancestors)),
    )


def run_frontier(db, validate, catalog, siblings, planner, temp, seconds, root):
    deadline = time.monotonic() + seconds
    attempted = get(db, "attempted", 0)
    if get(db, "initialized") is None:
        with db:
            enqueue(db, [], root, [], 0)
            put(db, "initialized", True)
    while time.monotonic() < deadline and get(db, "proof") is None:
        candidates = db.execute(
            "SELECT id,path FROM candidates ORDER BY id LIMIT 32"
        ).fetchall()
        if candidates:
            validate(candidates, deadline)
            continue
        row = db.execute(
            "SELECT id,priority,path,goal,ancestors,phase,cursor FROM frontier ORDER BY priority,id LIMIT 1"
        ).fetchone()
        if row is None:
            return
        ident, priority, path, goal, ancestors, phase, cursor = row
        path, goal, ancestors = map(json.loads, (path, goal, ancestors))
        records, next_phase, cursor = catalog_page(
            catalog, siblings, goal, phase, cursor
        )
        offered = []
        if records:
            page, moves = temp / "page", temp / "moves"
            data = [goal["state"], str(len(path)), *records]
            page.write_text("\n".join(data) + "\n")
            subprocess.run(
                [planner, page, moves],
                check=True,
                timeout=max(0.001, deadline - time.monotonic()),
            )
            offered = list(dict.fromkeys(moves.read_text().splitlines()))
        with db:
            for line in offered:
                if db.execute(
                    "SELECT 1 FROM tried WHERE branch=? AND step=?", (ident, line)
                ).fetchone():
                    continue
                db.execute("INSERT INTO tried VALUES (?,?)", (ident, line))
                step, state = line.split("\t", 1)
                new_path = path + [step]
                if not state:
                    db.execute(
                        "INSERT OR IGNORE INTO candidates(path) VALUES (?)",
                        (json.dumps(new_path),),
                    )
                else:
                    enqueue(
                        db,
                        new_path,
                        {"state": state, "keys": []},
                        ancestors,
                        priority + 1,
                    )
            attempted += len(records)
            put(db, "attempted", attempted)
            if next_phase is None:
                db.execute("DELETE FROM frontier WHERE id=?", (ident,))
                db.execute("DELETE FROM tried WHERE branch=?", (ident,))
            else:
                db.execute(
                    "UPDATE frontier SET priority=?,phase=?,cursor=? WHERE id=?",
                    (priority + 1, next_phase, cursor, ident),
                )


def run_checked(cmd, project, env, deadline):
    result = subprocess.run(
        cmd,
        check=False,
        cwd=project,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=max(0.001, deadline - time.monotonic()),
    )
    if result.returncode:
        raise LeanEmitError("Kernel replay failed: " + result.stdout[-1600:])
    return result.stdout


def search(
    source,
    *,
    seconds=60,
    checkpoint=None,
    project=ROOT,
    modules=(),
    bend=None,
    output=None,
    namespace=None,
    save=False,
):
    source, project = Path(source).resolve(), Path(project).resolve()
    from .packages import package_build
    if output and Path(output).resolve() == source:
        raise ValueError("The certificate output must differ from the source.")
    with package_build(source, bend=bend, discover_proofs=True) as build:
        original = source.read_bytes()
        report, used = _search_resolved(build, seconds, checkpoint, project, modules, bend, output, namespace)
        if save and report["status"] == "proved":
            from .packages import save_imports
            save_imports(source, original, build, used)
        return report


def _search_resolved(build, seconds, checkpoint, project, modules, bend, output, namespace):
    source = build.source
    if not math.isfinite(seconds) or seconds <= 0:
        raise ValueError("Search time must be positive and finite.")
    if not proof_source(source):
        raise ValueError("Mark the goal comparison with ≅? to search this N source.")
    if any(
        not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*", m)
        for m in modules
    ):
        raise ValueError("Invalid module name.")
    lean, paths = lean_environment(project)
    original_paths = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    paths = [Path(p) for p in original_paths if p] + paths
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    if not typed_scope(source):
        text = _emit_resolved(source, namespace=namespace, bend=bend, _search=False)
        text = "".join(f"import {m}\n" for m in modules) + text
        with tempfile.TemporaryDirectory(prefix="n-native-replay-") as temp:
            replay = Path(temp) / "Proof.lean"
            replay.write_text(text)
            try:
                result = subprocess.run([lean, replay], cwd=project, env=env, text=True,
                                        capture_output=True, timeout=seconds)
            except subprocess.TimeoutExpired:
                return {"status": "unresolved", "diagnostic": "Kernel replay timed out."}, []
        log = (result.stdout + result.stderr).replace(str(replay), "Proof.lean").strip()
        if result.returncode:
            return {"status": "unresolved", "diagnostic": log}, []
        if output:
            from n import write_text
            write_text(build.annotate(text, replay_log=log), output)
        used = build.used(text, replay_log=log)
        report = {"status": "proved", "imports": build.closure(used)}
        sharing = [
            json.loads(line.removeprefix("  -- N symbol sharing "))
            for line in text.splitlines()
            if line.startswith("  -- N symbol sharing ")
        ]
        if sharing:
            report["symbol_sharing"] = sharing
        return report, used
    ns = ("NCanonical." + namespace) if namespace else namespace_for(source)
    emitted = _emit_resolved(
        source, namespace=ns.removeprefix("NCanonical."), bend=bend, _search=False
    )
    support = (ROOT / "src/lean/ReplaySearchSteps.lean").read_text()
    base = "".join(f"import {m}\n" for m in modules) + emitted + "\n" + support
    bend_exe = find_bend(bend)
    compiler = sha256()
    for f in sorted((ROOT / "src/bend").glob("*.bend")):
        compiler.update(f.read_bytes())
    compiler.update(Path(bend_exe).resolve().read_bytes())
    cache = (
        Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
        / "n-proof-search"
    )
    cache.mkdir(parents=True, exist_ok=True)
    planner = cache / ("moves-" + compiler.hexdigest())
    digest = sha256((compiler.hexdigest() + base).encode())
    digest.update(json.dumps(build.closure(build.records), sort_keys=True).encode())
    digest.update((ROOT / "src/canonical/proof_search.py").read_bytes())
    digest.update((ROOT / "src/canonical/search_scope.py").read_bytes())
    digest.update((project / "lean-toolchain").read_bytes())
    for m in modules:
        rel = Path(*m.split(".")).with_suffix(".olean")
        file = next((p / rel for p in paths if (p / rel).is_file()), None)
        if file is None:
            raise LeanEmitError(f"Missing compiled search module {m}.")
        digest.update(file.read_bytes())
    siblings = {}
    for meta in sorted(source.parent.glob("*.n.scope")):
        native = Path(str(meta)[:-6])
        if native == source or not native.exists():
            continue
        row = scope_fields(meta)
        if row and not value_scope(row):
            siblings[row[0]] = catalog_record(row)
            digest.update(meta.read_bytes())
            digest.update(native.read_bytes())
    catalog_file = index_path(source.parent / ".n-lean-catalog").resolve()
    catalog = None
    if catalog_file.is_file():
        stat = catalog_file.stat()
        digest.update(
            f"{catalog_file}:{stat.st_ino}:{stat.st_size}:{stat.st_mtime_ns}".encode()
        )
        catalog = sqlite3.connect(catalog_file.as_uri() + "?mode=ro", uri=True)
    check = Path(checkpoint or cache / (digest.hexdigest() + ".sqlite3")).resolve()
    if output and Path(output).resolve() in {source, check}:
        raise ValueError(
            "The certificate output must differ from the source and checkpoint."
        )
    try:
        with (
            tempfile.TemporaryDirectory(dir=cache) as work,
            closing(sqlite3.connect(check)) as db,
            open(str(check) + ".lock", "a") as lock,
        ):
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError as exc:
                raise LeanEmitError(
                    "This N search checkpoint is already in use."
                ) from exc
            initialize(db)
            if get(db, "library", digest.hexdigest()) != digest.hexdigest():
                raise ValueError(
                    "The conjecture, library, or compiler changed. Use a fresh checkpoint."
                )
            with db:
                put(db, "library", digest.hexdigest())
            temp = Path(work)
            if not planner.is_file():
                compiled = temp / "planner"
                subprocess.run(
                    [bend_exe, str(ROOT / "src/bend/SearchSteps.bend"), "-o", compiled],
                    cwd=ROOT,
                    check=True,
                )
                os.replace(compiled, planner)
            meta = scope_fields(Path(str(source) + ".scope"))
            conclusion, givens = projection(meta[4])
            initial = "?root:" + conclusion + ":" + givens
            initial = re.sub(r"(^|[ :;|])v([0-9]+)(?=[ ;|:]|$)", r"\1r\2", initial)
            root = {"state": initial, "keys": meta[5:7]}
            driver = temp / "Replay.lean"

            def validate(candidates, deadline):
                # Only complete N derivations reach Lean. Compile their shared
                # statement once and replay exactly the recorded instructions.
                if not (temp / "NSearchBase.olean").exists():
                    source_file = temp / "NSearchBase.lean"
                    source_file.write_text(base)
                    run_checked(
                        [
                            lean,
                            "-R",
                            temp,
                            "-o",
                            temp / "NSearchBase.olean",
                            source_file,
                        ],
                        project,
                        env,
                        deadline,
                    )
                batch = [
                    "import NSearchBase",
                    "open Lean Elab Command in",
                    "set_option maxHeartbeats 0 in",
                    "run_cmd liftTermElabM do",
                ]
                for ident, path_text in candidates:
                    ops = (
                        "#["
                        + ",".join(
                            json.dumps(s, ensure_ascii=False)
                            for s in json.loads(path_text)
                        )
                        + "]"
                    )
                    batch.extend(
                        [
                            "  let saved ← saveState",
                            "  try",
                            f"    NSearchReplay.check `{ns} {ops}",
                            f'    IO.println "NPROOF {ident}"',
                            "  catch e =>",
                            "    if e.isInterrupt || e.isMaxRecDepth then throw e",
                            f'    IO.println "NREJECT {ident}"',
                            "  saved.restore",
                        ]
                    )
                driver.write_text("\n".join(batch) + "\n")
                result = run_checked(
                    [lean, driver],
                    project,
                    dict(env, LEAN_PATH=str(temp) + os.pathsep + env["LEAN_PATH"]),
                    deadline,
                )
                marks = {
                    int(i): m
                    for m, i in re.findall(
                        r"^(NPROOF|NREJECT) (\d+)$", result, re.MULTILINE
                    )
                }
                if len(marks) != len(candidates):
                    raise LeanEmitError("Incomplete kernel replay batch.")
                with db:
                    for ident, path_text in candidates:
                        db.execute("DELETE FROM candidates WHERE id=?", (ident,))
                        if marks[ident] == "NPROOF":
                            put(db, "proof", {"steps": json.loads(path_text)})
                            break

            try:
                run_frontier(
                    db,
                    validate,
                    catalog,
                    sorted(siblings.items()),
                    planner,
                    temp,
                    seconds,
                    root,
                )
            except (TimeoutError, subprocess.TimeoutExpired):
                pass
            proof = get(db, "proof")
            report = {
                "status": "proved" if proof else "unresolved",
                "scope_entries_examined": get(db, "attempted", 0),
                "pending_branches": db.execute(
                    "SELECT count(*) FROM frontier"
                ).fetchone()[0],
                "checkpoint": str(check),
                "awaiting_replay": db.execute(
                    "SELECT count(*) FROM candidates"
                ).fetchone()[0],
            }
            used = []
            if proof:
                report.update(proof)
                ops = (
                    "#["
                    + ",".join(
                        json.dumps(s, ensure_ascii=False) for s in proof["steps"]
                    )
                    + "]"
                )
                from n import write_text

                text = (
                    base
                    + f"\nrun_cmd Lean.Elab.Command.liftTermElabM <| NSearchReplay.check `{ns} {ops}\n#print axioms {ns}.Scope1.by_search\n"
                )
                text = build.annotate(text, proof["steps"])
                used = build.used(text, proof["steps"])
                report["imports"] = build.closure(used)
                driver.write_text(text)
                subprocess.run(
                    [lean, driver],
                    env=env,
                    cwd=project,
                    check=True,
                    stdout=subprocess.PIPE,
                )
                if output:
                    write_text(text, output)
            else:
                report["examples"] = [
                    {
                        "steps": json.loads(path),
                        "open": summarize(json.loads(goal)["state"]),
                    }
                    for path, goal in db.execute(
                        "SELECT path,goal FROM frontier ORDER BY id DESC LIMIT 3"
                    )
                ]
            return report, used
    finally:
        if catalog:
            catalog.close()
