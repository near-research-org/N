# Resumable backward search. Search state is saved in SQLite between budgeted runs.
import Base
import ./CanonicalAmounts.bend as Amounts
import ./SearchScopes.bend as Scopes
import ./SearchSteps.bend as Steps
import ./NativeIO.bend as Host
import ./NativeDB.bend as DB

type Search is Data:
  Search{temp: String, source: String, project: String, lean: String, lean_path: String,
    checkpoint: String, fingerprint: String, catalog: Bool, namespace: String, output: String,
    base: String, annotate: String, package_stage: String, package_source: String, save: Bool}

def drop_lf(text: String) -> String:
  match text:
    case SCon{Chr{10}, tail}: String.reverse(tail)
    case rest: String.reverse(rest)

def chomp(text: String) -> String:
  drop_lf(String.reverse(text))

def row_fields(row: String) -> List<&2, String>:
  String.split(row, Chr{31})

def json(text: String) -> String:
  "\"" ++ Scopes.json_escape(text) ++ "\""

def query(sql: String) -> IO(String):
  IO.try(String, DB.query(0, sql))

def env(name: String) -> IO(String):
  do IO<String>:
    res : Result<&1, &1, U32 & String, String> <- IO.get_env(name)
    return Result.default(&1, &1, U32 & String, String, res, "")

def read(path: String) -> IO(String):
  IO.try(String, Host.read_text(path))

def write(path: String, contents: String) -> IO(Unit):
  IO.try(Unit, Host.atomic_write(path, contents))

def set_value(key: String, val: String) -> String:
  "INSERT OR REPLACE INTO result VALUES(" ++ DB.quote(key) ++ "," ++ DB.quote(val) ++ ");"

def get_value(key: String, fallback: String) -> String:
  "coalesce((SELECT value FROM result WHERE key=" ++ DB.quote(key) ++ ")," ++ DB.quote(fallback) ++ ")"

def goal(state: String, keys: String) -> String:
  "{\"state\":" ++ json(state) ++ ",\"keys\":" ++ keys ++ "}"

type Renaming is Data:
  Renaming{ordinal: Nat, from: String}

def count_hole(text: String) -> Nat:
  match text:
    case SCon{Chr{35}, _}: 0n
    case SCon{Chr{32}, _}: 0n
    case SCon{Chr{58}, _}: 0n
    case SCon{Chr{59}, _}: 0n
    case SCon{Chr{124}, _}: 0n
    case SCon{Chr{63}, _}: 0n
    case SCon{_, rest}: 1n+count_hole(rest)
    case _: 0n

def hole_at(names: List<&2, Renaming>, +name: String, +next: Nat) -> Nat:
  match names:
    case Nil{}: next
    case Con{Renaming{i, x}, rest}: Bool.pick(Nat, String.eq(x, name), i, hole_at(rest, name, next))

def add_name(new: Bool, i: Nat, name: String, names: List<&2, Renaming>) -> List<&2, Renaming>:
  match new:
    case True{}: Con{Renaming{i, name}, names}
    case False{}: names

@unsafe
def rename_state(text: String, +names: List<&2, Renaming>, +next: Nat, acc: String) -> String:
  match text:
    case SNil{}: String.reverse(acc)
    case SCon{Chr{63}, +rest}:
      +len = count_hole(rest)
      +name = String.take(rest, len)
      +i = hole_at(names, name, next)
      +new = Nat.is_eq(i, next)
      rename_state(String.drop(rest, len), add_name(new, i, name, names),
        Bool.pick(Nat, new, 1n+next, next), String.reverse("?" ++ Nat.show(i)) ++ acc)
    case SCon{ch, rest}: rename_state(rest, names, next, SCon{ch, acc})

def canonical_state(state: String) -> String:
  rename_state(state, Nil{}, 0n, "")

def enqueue(priority: String, path: String, +state: String, keys: String, +ancestors: String) -> String:
  +key = DB.quote(canonical_state(state))
  "INSERT INTO frontier(priority,path,goal,ancestors) SELECT " ++ priority ++ "," ++ path ++ "," ++
    DB.quote(goal(state, keys)) ++ ",json_insert(" ++ ancestors ++ ",'$[#]'," ++ key ++
    ") WHERE NOT EXISTS(SELECT 1 FROM json_each(" ++ ancestors ++ ") WHERE value=" ++ key ++ ");"

def schema() -> String:
  "CREATE TABLE IF NOT EXISTS frontier(id INTEGER PRIMARY KEY,priority INTEGER,path TEXT,goal TEXT,ancestors TEXT,phase INTEGER DEFAULT 0,cursor TEXT DEFAULT '');" ++
  "CREATE INDEX IF NOT EXISTS next_branch ON frontier(priority,id);" ++
  "CREATE TABLE IF NOT EXISTS result(key TEXT PRIMARY KEY,value TEXT);" ++
  "CREATE TABLE IF NOT EXISTS candidates(id INTEGER PRIMARY KEY,path TEXT UNIQUE);" ++
  "CREATE TABLE IF NOT EXISTS tried(branch INTEGER,step TEXT,PRIMARY KEY(branch,step));" ++
  "CREATE TEMP TABLE siblings(name TEXT PRIMARY KEY, scope TEXT NOT NULL);"

def sibling_entry(fields: List<&2, String>, +scope: String) -> String:
  match fields:
    case Con{name, _}:
      Bool.pick(String, String.is_empty(scope), "", "INSERT OR REPLACE INTO siblings VALUES(" ++
        DB.quote(name) ++ "," ++ DB.quote(scope) ++ ");")
    case _: ""

def sibling_sql(lines: List<&2, String>) -> String:
  match lines:
    case Nil{}: ""
    case Con{+row, rest}:
      +fields = String.split(row, '\t')
      sibling_entry(fields, Scopes.record(fields)) ++ sibling_sql(rest)

def array(values: List<&2, String>) -> String:
  match values:
    case Con{a, Con{b, _}}: "[" ++ json(a) ++ "," ++ json(b) ++ "]"
    case _: "[]"

def insert_root(projection: String, keys: List<&2, String>) -> IO(Unit):
  match projection:
    case "": IO.die(Unit, 2, "Invalid typed scope for N search.")
    case p:
      do IO<Unit>:
        _ : String <- query("BEGIN;" ++ enqueue("0", "'[]'", "?root:" ++ String.join(String.split(p, '\t'), ":"), array(keys), "'[]'") ++
          set_value("initialized", "true") ++ "COMMIT;")
        IO.pure(Unit, Unit{})

def initialize_root(already: String, metadata: List<&2, String>) -> IO(Unit):
  match already metadata:
    case "false" Con{_, Con{"typed", Con{_, Con{_, Con{packed, keys}}}}}:
      insert_root(Scopes.projection(packed, "r"), keys)
    case "true" _: IO.pure(Unit, Unit{})
    case _ _: IO.die(Unit, 2, "Invalid typed scope for N search.")

type Page is Data:
  Page{records: List<&2, String>, next_phase: String, cursor: String}

type KeyPair is Data:
  KeyPair{left: String, right: String}

def pair_has(pairs: List<&2, KeyPair>, +a: String, +b: String) -> Bool:
  match pairs:
    case Nil{}: False{}
    case Con{KeyPair{x, y}, rest}: {(String.eq(a, x) && String.eq(b, y)) || pair_has(rest, a, b) : Bool}

def unique_pairs(pairs: List<&2, KeyPair>, +seen: List<&2, KeyPair>) -> List<&2, KeyPair>:
  match pairs:
    case Nil{}: Nil{}
    case Con{KeyPair{+a, +b}, +rest}:
      Bool.pick(List<&2, KeyPair>, pair_has(seen, a, b), unique_pairs(rest, seen),
        Con{KeyPair{a, b}, unique_pairs(rest, Con{KeyPair{a, b}, seen})})

def pairs(keys: List<&2, String>) -> List<&2, KeyPair>:
  match keys:
    case Con{+a, Con{+b, Nil{}}}:
      unique_pairs([KeyPair{a, b}, KeyPair{a, "*"}, KeyPair{"*", b}, KeyPair{"*", "*"},
        KeyPair{b, a}, KeyPair{b, "*"}, KeyPair{"*", a}], Nil{})
    case _: Nil{}

def page_rules(+b: KeyPair) -> String:
  match b:
    case KeyPair{a, c}: "lhs=" ++ DB.quote(a) ++ " AND rhs=" ++ DB.quote(c) ++ " AND "

def catalog_clause(keys: List<&2, KeyPair>, offset: Nat) -> Maybe<&2, String>:
  match keys offset:
    case Con{p, _} 0n: Some{page_rules(p)}
    case Nil{} 0n: Some{""}
    case Con{_, rest} 1n+i: catalog_clause(rest, i)
    case _ _: None{}

def page_rows(raw: List<&2, String>, +in_catalog: Bool) -> List<&2, String>:
  match raw:
    case Nil{}: Nil{}
    case Con{"", rest}: page_rows(rest, in_catalog)
    case Con{+row, rest}: Con{Bool.pick(String, in_catalog, Scopes.record(String.split(row, '\t')), row), page_rows(rest, in_catalog)}

def row_name(fields: List<&2, String>) -> String:
  match fields:
    case Con{name, _}: name
    case _: ""

def cursor_row(rows: List<&2, String>) -> String:
  match rows:
    case Con{row, Nil{}}: row_name(String.split(row, '\t'))
    case Con{_, rest}: cursor_row(rest)
    case _: ""

def page_rows_done(+raw: String, +phase: Nat, in_catalog: Bool) -> Page:
  +rows = page_rows(String.lines(raw), False{})
  +full = Nat.is_eq(List.length(&2, String, rows), 24n)
  Page{page_rows(rows, in_catalog), Nat.show(Bool.pick(Nat, full, phase, 1n+phase)),
    Bool.pick(String, full, cursor_row(rows), "")}

def catalog_page(clause: Maybe<&2, String>, cursor: String, phase: Nat) -> IO(Page):
  match clause:
    case None{}: IO.pure(Page, Page{Nil{}, "", ""})
    case Some{clause}:
      do IO<Page>:
        raw : String <- IO.try(String, DB.query(1, "SELECT n_scope(scope) FROM rules WHERE " ++ clause ++
          "name>" ++ DB.quote(cursor) ++ " ORDER BY name LIMIT 24"))
        return page_rows_done(raw, phase, True{})

def page_for(+phase: Nat, cursor: String, keys: List<&2, String>, catalog: Bool) -> IO(Page):
  match phase catalog:
    case 0n _: IO.pure(Page, Page{["context"], "1", ""})
    case 1n _:
      do IO<Page>:
        raw : String <- query("SELECT scope FROM siblings WHERE name>" ++ DB.quote(cursor) ++ " ORDER BY name LIMIT 24")
        return page_rows_done(raw, 1n, False{})
    case _ True{}: catalog_page(catalog_clause(pairs(keys), Nat.sub(phase, 2n)), cursor, phase)
    case _ _: IO.pure(Page, Page{Nil{}, "", ""})

def next_phase(phase: String, cursor: String, +id: String) -> String:
  match phase:
    case "": "DELETE FROM frontier WHERE id=" ++ id ++ ";DELETE FROM tried WHERE branch=" ++ id ++ ";"
    case p: "UPDATE frontier SET priority=priority+1,phase=" ++ p ++ ",cursor=" ++ DB.quote(cursor) ++ " WHERE id=" ++ id ++ ";"

def add_move(+step: String, +state: String, +id: String) -> String:
  +path = "json_insert(path,'$[#]'," ++ DB.quote(step) ++ ")"
  +line = DB.quote(step ++ "\t" ++ state)
  +skip = "NOT EXISTS(SELECT 1 FROM tried WHERE branch=" ++ id ++ " AND step=" ++ line ++ ")"
  +branch = " FROM frontier WHERE id=" ++ id ++ " AND " ++ skip
  +key = DB.quote(canonical_state(state))
  Bool.pick(String, String.is_empty(state),
    "INSERT OR IGNORE INTO candidates(path) SELECT " ++ path ++ branch ++ ";",
    "INSERT INTO frontier(priority,path,goal,ancestors) SELECT priority+1," ++ path ++ "," ++
      DB.quote(goal(state, "[]")) ++ ",json_insert(ancestors,'$[#]'," ++ key ++ ")" ++ branch ++
      " AND NOT EXISTS(SELECT 1 FROM json_each(frontier.ancestors) WHERE value=" ++ key ++ ");") ++
    "INSERT OR IGNORE INTO tried VALUES(" ++ id ++ "," ++ line ++ ");"

def offer_row(fields: List<&2, String>, id: String) -> String:
  match fields:
    case Con{step, Con{state, Nil{}}}: add_move(step, state, id)
    case _: ""

def offered(moves: List<&2, String>, +id: String) -> String:
  match moves:
    case Nil{}: ""
    case Con{line, rest}: offer_row(String.split(line, '\t'), id) ++ offered(rest, id)

def advance(p: Page, +id: String, state: String, depth: String) -> IO(Bool):
  match p:
    case Page{+rows, phase, cursor}:
      do IO<Bool>:
        _ : String <- query("BEGIN;" ++ offered(String.lines(Steps.request(Con{state, Con{depth, rows}})), id) ++
          "INSERT OR REPLACE INTO result VALUES('attempted'," ++ get_value("attempted", "0") ++ "+" ++
          Nat.show(List.length(&2, String, rows)) ++ ");" ++ next_phase(phase, cursor, id) ++ "COMMIT;")
        return True{}

def number(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{n}: n
    case None{}: 0n

def key_pair(a: String, b: String) -> List<&2, String>:
  match a b:
    case "" _: Nil{}
    case _ "": Nil{}
    case x y: [x, y]

def frontier_row(fields: List<&2, String>, catalog: Bool) -> IO(Bool):
  match fields:
    case Con{id, Con{state, Con{depth, Con{phase, Con{cursor, Con{a, Con{b, Nil{}}}}}}}}:
      do IO<Bool>:
        p : Page <- page_for(number(Amounts.decimal(phase, Some{0n})), cursor, key_pair(a, b), catalog)
        advance(p, id, state, depth)
    case _: IO.pure(Bool, False{})

def frontier(catalog: Bool) -> IO(Bool):
  do IO<Bool>:
    row : String <- query("SELECT id,json_extract(goal,'$.state'),json_array_length(path),phase,cursor," ++
      "json_extract(goal,'$.keys[0]'),json_extract(goal,'$.keys[1]') FROM frontier ORDER BY priority,id LIMIT 1")
    frontier_row(row_fields(chomp(row)), catalog)

def run_lean(args: List<&2, String>, +lean: String, project: String, lean_path: String, time: U32) -> IO(Result<&1, &1, U32 & String, String>):
  Host.run(lean, String.join(args, "\u{1f}"), project, lean_path, time)

def replay_prog(fields: List<&2, String>, namespace: String) -> String:
  match fields:
    case Con{+id, Con{ops, Nil{}}}:
      "  let saved ← saveState\n  try\n    NSearchReplay.check `" ++ namespace ++ " #" ++ ops ++
        "\n    IO.println \"NPROOF " ++ id ++ "\"\n  catch e =>\n" ++
        "    if e.isInterrupt || e.isMaxRecDepth then throw e\n    IO.println \"NREJECT " ++ id ++ "\"\n  saved.restore\n"
    case _: ""

def replay_program(rows: List<&2, String>, +namespace: String) -> String:
  match rows:
    case Nil{}: ""
    case Con{row, rest}: replay_prog(row_fields(row), namespace) ++ replay_program(rest, namespace)

def valid_mark(ident: Maybe<&2, Nat>, proved: Bool) -> String:
  match ident proved:
    case Some{+n} True{}:
      "INSERT OR IGNORE INTO result SELECT 'proof',json_object('steps',json(path)) FROM candidates WHERE id=" ++
        Nat.show(n) ++ ";DELETE FROM candidates WHERE id=" ++ Nat.show(n) ++ ";"
    case Some{n} False{}: "DELETE FROM candidates WHERE id=" ++ Nat.show(n) ++ ";"
    case _ _: ""

def mark_action(fields: List<&2, String>) -> String:
  match fields:
    case Con{"NPROOF", Con{+id, Nil{}}}:
      valid_mark(Amounts.decimal(id, Some{0n}), True{})
    case Con{"NREJECT", Con{+id, Nil{}}}:
      valid_mark(Amounts.decimal(id, Some{0n}), False{})
    case _: ""


def replay_actions(lines: List<&2, String>) -> String:
  match lines:
    case Nil{}: ""
    case Con{line, rest}: mark_action(String.split(line, ' ')) ++ replay_actions(rest)


def checked_marks(complete: Bool, sql: String) -> IO(Bool):
  match complete:
    case True{}:
      do IO<Bool>:
        _ : String <- query("BEGIN;" ++ sql ++ "COMMIT;")
        return True{}
    case False{}: IO.die(Bool, 2, "Incomplete kernel replay batch.")

def replay_mark(+line: String) -> Bool:
  {String.starts_with(line, "NPROOF ") || String.starts_with(line, "NREJECT ") : Bool}

def apply_marks(result: Result<&1, &1, U32 & String, String>, expected: Nat) -> IO(Bool):
  match result:
    case Done{+log}:
      checked_marks(
        Nat.is_eq(expected, List.length(&2, String, List.filter(~String, ~(x => replay_mark(x)), String.lines(log)))),
        replay_actions(String.lines(log)))
    case Fail{(124, _)}: IO.pure(Bool, False{})
    case Fail{(_, error)}: IO.die(Bool, 2, "Kernel replay failed: " ++ error)


def finish_base(result: Result<&1, &1, U32 & String, String>) -> IO(Bool):
  match result:
    case Done{_}: IO.pure(Bool, True{})
    case Fail{(124, _)}: IO.pure(Bool, False{})
    case Fail{(_, message)}: IO.die(Bool, 2, "Kernel replay failed: " ++ message)

def compile_base(have: Bool, +temp: String, lean: String, project: String, path: String, ms: U32) -> IO(Bool):
  match have:
    case True{}: IO.pure(Bool, True{})
    case False{}:
      do IO<Bool>:
        compiled : Result<&1, &1, U32 & String, String> <- run_lean(
          ["-R", temp, "-o", temp ++ "/NSearchBase.olean", temp ++ "/NSearchBase.lean"], lean, project, path, ms)
        finish_base(compiled)

def budget(+deadline: Nat, now: Nat) -> U32:
  U32.from_nat(Nat.max(1n, Nat.sub(deadline, now)))

def replay_batch(ready: Bool, +temp: String, lean: String, project: String, lean_path: String,
                 namespace: String, +rows: List<&2, String>, deadline: Nat) -> IO(Bool):
  match ready:
    case False{}: IO.pure(Bool, False{})
    case True{}:
      do IO<Bool>:
        _ : Unit <- write(temp ++ "/Replay.lean", "import NSearchBase\nopen Lean Elab Command in\n" ++
          "set_option maxHeartbeats 0 in\nrun_cmd liftTermElabM do\n" ++ replay_program(rows, namespace))
        now : Nat <- IO.now()
        result : Result<&1, &1, U32 & String, String> <- run_lean(
          [temp ++ "/Replay.lean"], lean, project, temp ++ ":" ++ lean_path, budget(deadline, now))
        apply_marks(result, List.length(&2, String, rows))

def remember_base(checked: Bool, have: Bool, +temp: String) -> IO(Unit):
  match checked have:
    case True{} False{}:
      do IO<Unit>:
        _ : String <- IO.try(String, Host.run("ln", String.join([temp ++ "/NSearchBase.olean", temp ++ "/base-ready"], "\u{1f}"), "", "", 0))
        IO.pure(Unit, Unit{})
    case _ _: IO.pure(Unit, Unit{})

def replay(candidates: List<&2, String>, config: Search, +deadline: Nat) -> IO(Bool):
  match config:
    case Search{+temp, _, +project, +lean, +lean_path, _, _, _, namespace, _, _, _, _, _, _}:
      do IO<Bool>:
        +have : Bool <- Host.same_file(temp ++ "/NSearchBase.olean", temp ++ "/base-ready")
        now : Nat <- IO.now()
        +checked : Bool <- compile_base(have, temp, lean, project, lean_path, budget(deadline, now))
        _ : Unit <- remember_base(checked, have, temp)
        replay_batch(checked, temp, lean, project, lean_path, namespace, candidates, deadline)


def select_work(candidates: String, +config: Search, deadline: Nat) -> IO(Bool):
  match candidates config:
    case "" Search{_, _, _, _, _, _, _, catalog, _, _, _, _, _, _, _}: frontier(catalog)
    case rows _: replay(String.lines(chomp(rows)), config, deadline)

def no_work(proof: String, expired: Bool, config: Search, deadline: Nat) -> IO(Bool):
  match proof expired:
    case "" False{}:
      do IO<Bool>:
        candidates : String <- query("SELECT id,json(path) FROM candidates ORDER BY id LIMIT 32")
        select_work(candidates, config, deadline)
    case _ _: IO.pure(Bool, False{})

@unsafe
def run_frontier(again: Bool, +config: Search, +deadline: Nat) -> IO(Unit):
  match again:
    case False{}: IO.pure(Unit, Unit{})
    case True{}:
      do IO<Unit>:
        now : Nat <- IO.now()
        proof : String <- query("SELECT value FROM result WHERE key='proof'")
        next : Bool <- no_work(proof, Nat.is_le(deadline, now), config, deadline)
        run_frontier(next, config, deadline)

def report_prefix(fields: List<&2, String>, status: String, checkpoint: String) -> String:
  match fields:
    case Con{examined, Con{branches, Con{candidates, Nil{}}}}:
      "{\"status\":" ++ json(status) ++ ",\"scope_entries_examined\":" ++ examined ++
      ",\"pending_branches\":" ++ branches ++ ",\"checkpoint\":" ++ json(checkpoint) ++
      ",\"awaiting_replay\":" ++ candidates
    case _: "{\"status\":" ++ json(status)

def exit_unresolved(text: String) -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- IO.print(text)
    IO.die(Unit, 1, "")

def write_output(path: String, contents: String) -> IO(Unit):
  match path:
    case "": IO.pure(Unit, Unit{})
    case p: IO.try(Unit, Host.atomic_write(p, contents))

def save_packages(save: Bool, tool: String, stage: String, source: String, used: String) -> IO(Unit):
  match save:
    case False{}: IO.pure(Unit, Unit{})
    case True{}:
      do IO<Unit>:
        _ : String <- IO.try(String, Host.run(tool, String.join(["save", stage, source, used], "\u{1f}"), "", "", 0))
        IO.pure(Unit, Unit{})

def package_result(tool: String, +stage: String, lean_file: String, steps: String, log: String,
                   source: String, save: Bool, +temp: String) -> IO(String):
  match tool:
    case "": IO.pure(String, "{}")
    case +cmd:
      do IO<String>:
        +imports : String <- IO.try(String, Host.run(cmd, String.join(["annotate", stage, lean_file, steps, log], "\u{1f}"), "", "", 0))
        _ : Unit <- write(temp ++ "/used.json", imports)
        _ : Unit <- save_packages(save, cmd, stage, source, temp ++ "/used.json")
        return String.trim(imports)


def include_sharing(include: Bool, line: String, rest: List<&2, String>) -> List<&2, String>:
  match include:
    case True{}: Con{line, rest}
    case False{}: rest

def sharing_rows(lines: List<&2, String>, +prefix: String) -> List<&2, String>:
  match lines:
    case Nil{}: Nil{}
    case Con{+line, rest}:
      include_sharing(String.starts_with(line, prefix), String.drop(line, String.length(prefix)), sharing_rows(rest, prefix))

def sharing_field(rows: List<&2, String>) -> String:
  match rows:
    case Nil{}: ""
    case +items: ",\"symbol_sharing\":[" ++ String.join(items, ",") ++ "]"

def native_result(result: Result<&1, &1, U32 & String, String>, config: Search) -> IO(Unit):
  match result config:
    case Done{log} Search{+temp, _, _, _, _, _, _, _, _, output, _, annotate, stage, source, save}:
      do IO<Unit>:
        _ : Unit <- write(temp ++ "/log", log)
        imports : String <- package_result(annotate, stage, temp ++ "/NSearchBase.lean", "-", temp ++ "/log", source, save, temp)
        +checked : String <- read(temp ++ "/NSearchBase.lean")
        _ : Unit <- write_output(output, checked)
        IO.print("{\"status\":\"proved\",\"imports\":" ++ imports ++
          sharing_field(sharing_rows(String.lines(checked), "  -- N symbol sharing ")) ++ "}")
    case Fail{(124, _)} _:
      exit_unresolved("{\"status\":\"unresolved\",\"diagnostic\":\"Kernel replay timed out.\"}")
    case Fail{(_, message)} _:
      exit_unresolved("{\"status\":\"unresolved\",\"diagnostic\":" ++ json(String.trim(message)) ++ "}")

def native_search(+config: Search, ms: U32) -> IO(Unit):
  match config:
    case Search{temp, _, project, lean, path, _, _, _, _, _, _, _, _, _, _}:
      do IO<Unit>:
        result : Result<&1, &1, U32 & String, String> <- run_lean([temp ++ "/NSearchBase.lean"], lean, project, path, ms)
        native_result(result, config)


def name_in(names: List<&2, String>, +wanted: String) -> Bool:
  match names:
    case Nil{}: False{}
    case Con{name, rest}: {String.eq(name, wanted) || name_in(rest, wanted) : Bool}

def display_terms(words: List<&2, String>, +seen: List<&2, String>, fuel: Nat) -> List<&2, String>:
  match words fuel:
    case Con{SCon{Chr{99}, +name}, +rest} 1n+ +n:
      Bool.pick(List<&2, String>, name_in(seen, name), display_terms(rest, seen, 1n+n),
        Con{name, display_terms(rest, Con{name, seen}, n)})
    case Con{_, rest} 1n+n: display_terms(rest, seen, 1n+n)
    case _ _: Nil{}

def display_goal(fields: List<&2, String>) -> String:
  match fields:
    case Con{_, Con{+term, _}}:
      +names = display_terms(String.split(term, ' '), Nil{}, 6n)
      json(Bool.pick(String, List.is_empty(&2, String, names), String.take(term, 100n), String.join(names, ", ")))
    case _: json("")

def display_goals(rows: List<&2, String>) -> List<&2, String>:
  match rows:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{display_goal(String.split(row, ':')), display_goals(rest)}

def example(fields: List<&2, String>) -> String:
  match fields:
    case Con{steps, Con{state, Nil{}}}:
      "{\"steps\":" ++ steps ++ ",\"open\":[" ++ String.join(display_goals(String.split(state, '|')), ",") ++ "]}"
    case _: ""

def examples(rows: List<&2, String>) -> List<&2, String>:
  match rows:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{example(row_fields(row)), examples(rest)}

def unresolved_report(summary: String) -> IO(Unit):
  do IO<Unit>:
    row : String <- query("SELECT path,json_extract(goal,'$.state') FROM frontier ORDER BY id DESC LIMIT 3")
    exit_unresolved(summary ++ ",\"examples\":[" ++ String.join(examples(String.lines(chomp(row))), ",") ++ "]}")

def typed_result(proof: String, counts: List<&2, String>, config: Search) -> IO(Unit):
  match proof config:
    case "" Search{_, _, _, _, _, checkpoint, _, _, _, _, _, _, _, _, _}:
      unresolved_report(report_prefix(counts, "unresolved", checkpoint))
    case +ops Search{+temp, _, project, lean, path, checkpoint, _, _, +namespace, output, base, annotate, stage, source, save}:
      do IO<Unit>:
        _ : Unit <- write(temp ++ "/Certificate.lean", base ++
          "\nrun_cmd Lean.Elab.Command.liftTermElabM <| NSearchReplay.check `" ++ namespace ++
          " #" ++ ops ++ "\n#print axioms " ++ namespace ++ ".Scope1.by_search\n")
        _ : String <- IO.try(String, run_lean([temp ++ "/Certificate.lean"], lean, project, path, 0))
        _ : Unit <- write(temp ++ "/steps.json", ops)
        imports : String <- package_result(annotate, stage, temp ++ "/Certificate.lean", temp ++ "/steps.json", "-", source, save, temp)
        certificate : String <- read(temp ++ "/Certificate.lean")
        _ : Unit <- write_output(output, certificate)
        IO.print(report_prefix(counts, "proved", checkpoint) ++ ",\"steps\":" ++ ops ++ ",\"imports\":" ++ imports ++ "}")

def report(config: Search) -> IO(Unit):
  do IO<Unit>:
    counts : String <- query("SELECT " ++ get_value("attempted", "0") ++
      ",(SELECT count(*) FROM frontier),(SELECT count(*) FROM candidates)")
    proof : String <- query("SELECT json(json_extract(value,'$.steps')) FROM result WHERE key='proof'")
    typed_result(chomp(proof), row_fields(chomp(counts)), config)

def open_catalog(path: String) -> IO(Unit):
  match path:
    case "": IO.pure(Unit, Unit{})
    case p: IO.try(Unit, DB.open(1, p, 1))

def check_fingerprint(ok: Bool, fingerprint: String) -> IO(Unit):
  match ok:
    case False{}: IO.die(Unit, 2, "The conjecture, library, or compiler changed. Use a fresh checkpoint.")
    case True{}:
      do IO<Unit>:
        _ : String <- query(set_value("library", json(fingerprint)))
        IO.pure(Unit, Unit{})

def check_destination(same: Bool) -> IO(Unit):
  match same:
    case True{}: IO.die(Unit, 2, "The certificate output must differ from the source and checkpoint.")
    case False{}: IO.pure(Unit, Unit{})

def line_length(text: String) -> Nat:
  match text:
    case SCon{Chr{10}, _}: 0n
    case SCon{_, rest}: 1n+line_length(rest)
    case _: 0n

def ordinary_search(+config: Search, ms: Nat, catalog_file: String) -> IO(Unit):
  match config:
    case Search{+temp, +source, _, _, _, +checkpoint, +fingerprint, _, _, +output, _, _, _, +original, _}:
      do IO<Unit>:
        same_source : Bool <- Host.same_file(output, original)
        same_checkpoint : Bool <- Host.same_file(output, checkpoint)
        _ : Unit <- check_destination(Bool.or(same_source, same_checkpoint))
        _ : Unit <- IO.try(Unit, DB.lock(checkpoint ++ ".lock"))
        _ : Unit <- IO.try(Unit, DB.open(0, checkpoint, 0))
        _ : Unit <- open_catalog(catalog_file)
        siblings : String <- read(temp ++ "/siblings")
        _ : String <- query(schema() ++ sibling_sql(String.lines(siblings)))
        id : String <- query("SELECT " ++ get_value("library", json(fingerprint)))
        _ : Unit <- check_fingerprint(String.eq(chomp(id), json(fingerprint)), fingerprint)
        initialized : String <- query("SELECT " ++ get_value("initialized", "false"))
        +metadata : String <- read(source ++ ".scope")
        _ : Unit <- initialize_root(chomp(initialized), String.split(String.take(String.drop(metadata, 10n),
          line_length(String.drop(metadata, 10n))), '\t'))
        now : Nat <- IO.now()
        _ : Unit <- run_frontier(True{}, config, Nat.add(now, ms))
        report(config)

def select_mode(typed: String, +config: Search, +ms: Nat, catalog: String) -> IO(Unit):
  match typed:
    case "typed": ordinary_search(config, ms, catalog)
    case _: native_search(config, U32.from_nat(ms))

def full_namespace(+name: String) -> String:
  Bool.pick(String, {String.eq(name, "NCanonical") || String.starts_with(name, "NCanonical.") : Bool}, name, "NCanonical." ++ name)

def go(args: List<String>) -> IO(Unit):
  match args:
    case Con{+source, Con{project, Con{+temp, Con{mode, Con{ms, Con{namespace, Con{output, Con{checkpoint, Con{fingerprint, Con{+catalog, Nil{}}}}}}}}}}}:
      do IO<Unit>:
        lean : String <- env("FTN_LEAN")
        lean_path : String <- env("LEAN_PATH")
        tool : String <- env("N_PACKAGE_TOOL")
        stage : String <- env("N_PACKAGE_STAGE")
        original : String <- env("N_PACKAGE_SOURCE")
        save : String <- env("N_SAVE_IMPORTS")
        base : String <- read(temp ++ "/NSearchBase.lean")
        select_mode(mode, Search{temp, source, project, lean, lean_path, checkpoint, fingerprint,
          Bool.not(String.is_empty(catalog)), full_namespace(namespace), output, base, tool, stage,
          original, String.eq(save, "1")}, number(Amounts.decimal(ms, Some{0n})), catalog)
    case _: IO.die(Unit, 2, "Expected a prepared N proof-search request.")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(args)
