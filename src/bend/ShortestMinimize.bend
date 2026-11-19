import Base
import bend-net-json@0.3.0.0/json.bend as Json
import ./LeanEnvelope.bend as Envelope
import ./CanonicalTypedImport.bend as Typed
import ./ConjectureMarker.bend as Marker
import ./NativeIO.bend as Host
import ./MinimizeArgs.bend as Opt
import ./MinimizeIO.bend as M
import ./ShortestPolicy.bend as Search

type Params is Data:
  Params{project: String, modules: List<&2, String>, rules: List<&2, String>, excluded: List<&2, String>,
         occurrences: Nat, limit: Nat, incumbent: String, output: String, milliseconds: U32}

type Query is Data:
  Query{params: Params, namespace: String, base: String, origin: String,
        steps: Maybe<&2, Search.Path>}

def validation(ok: Bool, error: String) -> IO(Unit):
  match ok:
    case True{}: IO.pure(Unit, Unit{})
    case False{}: IO.die(Unit, 2, error)

def options(time: Maybe<&2, U32>, limit: Maybe<&2, Nat>, occurrences: Maybe<&2, Nat>,
            +incumbent: String, +bound: String, project: String, modules: List<&2, String>,
            rules: List<&2, String>, excluded: List<&2, String>, output: String) -> IO(Params):
  match time limit occurrences:
    case None{} _ _: IO.die(Params, 2, "Search time must be positive and finite.")
    case Some{ms} Some{depth} Some{count}:
      do IO<Params>:
        validation(Bool.xor(String.is_empty(incumbent), String.is_empty(bound)),
          "Choose an incumbent or a maximum step count for shortest search.")
        return Params{project, modules, rules, excluded, count, depth, incumbent, output, ms}
    case _ _ _: IO.die(Params, 2, "Occurrence and step bounds must be nonnegative.")

def get_params(options: IO(Params), +modules: List<&2, String>, +rules: List<&2, String>,
               +excluded: List<&2, String>) -> IO(Params):
  do IO<Params>:
    validation(List.all(~&2, ~String, ~Opt.valid_module, modules), "Invalid module name.")
    validation(List.all(~&2, ~String, ~Opt.valid_declaration, List.append(&2, String, rules, excluded)),
      "Use qualified declaration names for shortest-search rules and exclusions.")
    result : Params <- options
    return result

def parse(root: String, +args: List<&2, Opt.Option>) -> IO(Params):
  +modules = Opt.values(args, "--module", Nil{})
  +rules = Opt.values(args, "--rule", Nil{})
  +excluded = Opt.values(args, "--exclude", Nil{})
  +bound = Opt.setting(args, "--max-steps", "")
  get_params(options(Opt.duration(Opt.setting(args, "--seconds", "60")),
    Opt.number(Opt.setting(args, "--max-steps", "0")), Opt.number(Opt.setting(args, "--occurrences", "0")),
    Opt.setting(args, "--incumbent", ""), bound, Opt.setting(args, "--project", root), modules, rules, excluded,
    Opt.setting(args, "--output", "")), modules, rules, excluded)

def printable(value: String) -> Bool:
  match value:
    case SNil{}: True{}
    case SCon{Chr{+code}, rest}:
      {(32 <= code : U32) && ((code <= 126 : U32) || (160 < code : U32)) && printable(rest) : Bool}

def strings(items: List<&2, Json.Val>, steps: List<&2, String>) -> Maybe<&2, Search.Path>:
  match items:
    case Nil{}: Some{Search.Path{List.reverse(&2, String, steps)}}
    case Con{Json.Str{""}, _}: None{}
    case Con{Json.Str{+op}, rest}:
      Bool.pick(Maybe<&2, Search.Path>, printable(op), strings(rest, Con{op, steps}), None{})
    case _: None{}

def steps_value(value: Maybe<&2, Json.Val>) -> Maybe<&2, Search.Path>:
  match value:
    case Some{Json.Arr{items}}: strings(items, Nil{})
    case _: None{}

def read_steps(value: Maybe<&2, Json.Val>) -> Maybe<&2, Search.Path>:
  match value:
    case Some{Json.Obj{fields}}: steps_value(Json.get(Json.Obj{fields}, "steps"))
    case _: steps_value(value)

def validated_steps(steps: Maybe<&2, Search.Path>) -> IO(Maybe<&2, Search.Path>):
  match steps:
    case Some{value}: IO.pure(Maybe<&2, Search.Path>, Some{value})
    case None{}: IO.die(Maybe<&2, Search.Path>, 2,
      "An incumbent must be a JSON array of N replay steps or a search report with steps.")

def incumbent(path: String) -> IO(Maybe<&2, Search.Path>):
  match path:
    case "": IO.pure(Maybe<&2, Search.Path>, None{})
    case path:
      do IO<Maybe<&2, Search.Path>>:
        text : String <- M.read(path)
        validated_steps(read_steps(Json.parse(text)))

def import_lines(modules: List<&2, String>) -> String:
  match modules:
    case Nil{}: ""
    case Con{name, rest}: "import " ++ name ++ "\n" ++ import_lines(rest)

def record_line(rows: List<&2, String>) -> String:
  match rows:
    case ["N scope 1", row, ""]: row
    case ["N scope 1", row]: row
    case _: ""

def typed_fields(fields: List<&2, String>) -> String:
  match fields:
    case Con{origin, Con{"typed", _}}: origin
    case _: ""

def origin(lines: List<&2, String>) -> String:
  match lines:
    case Con{"N scope 1", Con{line, _}}: typed_fields(String.split(line, '\t'))
    case _: ""

def make_query(statement: String, +params: Params, name: String, provenance: String, support: String,
               picks: Maybe<&2, Search.Path>) -> IO(Query):
  match params:
    case Params{_, modules, _, _, _, _, _, _, _}:
      IO.pure(Query, Query{params, name, import_lines(modules) ++ statement ++ "\n" ++ support, provenance, picks})

def typed_query(scope: Maybe<&2, Typed.Scope>, +source: String, +ns: String, +provenance: String,
                +params: Params, support: String, picks: Maybe<&2, Search.Path>) -> IO(Query):
  match scope:
    case Some{+typed}:
      do IO<Query>:
        validation({Bool.not(String.is_empty(provenance)) && printable(provenance) : Bool}, "Invalid typed goal origin.")
        validation(String.eq(Marker.transform(source, False{}), Typed.scope_source(typed)),
          "The N source differs from its imported scope; reimport the Lean statement.")
        make_query(Envelope.render(ns, Typed.declarations(typed, False{})), params, ns, provenance, support, picks)
    case None{}: IO.die(Query, 2, "Shortest search requires a marked typed N goal from from-lean.")

def query(+source: String, +metadata: String, +entry: String, params: Params, support: String,
          picks: Maybe<&2, Search.Path>) -> IO(Query):
  do IO<Query>:
    validation(Marker.active(Marker.goals(Marker.legacy_file(entry), source)),
      "Shortest search requires a marked typed N goal from from-lean.")
    typed_query(Typed.read(String.split(record_line(String.lines(metadata)), '\t')), source,
      Envelope.full_namespace(Envelope.path_namespace(entry)), origin(String.lines(metadata)), params, support, picks)

def lean_values(items: List<&2, String>) -> String:
  match items:
    case Nil{}: ""
    case Con{one, Nil{}}: Json.encode(Json.Str{one})
    case Con{one, rest}: Json.encode(Json.Str{one}) ++ ", " ++ lean_values(rest)

def lean_array(items: List<&2, String>) -> String:
  "#[" ++ lean_values(items) ++ "]"

def lean_incumbent(steps: Maybe<&2, Search.Path>) -> String:
  match steps:
    case None{}: "none"
    case Some{Search.Path{ops}}: "(some " ++ lean_array(ops) ++ ")"

def invocation(name: String, rules: List<&2, String>, excluded: List<&2, String>, occurrences: Nat) -> String:
  "`" ++ name ++ " " ++ lean_array(rules) ++ " " ++ lean_array(excluded) ++ " " ++ Nat.show(occurrences)

def lean_command() -> String:
  "\nset_option maxHeartbeats 0\nset_option synthInstance.maxHeartbeats 0\nset_option Elab.async false\n" ++
    "run_cmd Lean.Elab.Command.liftTermElabM <| NSearchReplay."

type Events is Data:
  Events{started: Bool, done: Bool, incumbent: Maybe<&2, Search.Path>, minimal: Maybe<&2, Search.Path>,
         exhausted: Json.Val, diagnostic: String}

def or_path(first: Maybe<&2, Search.Path>, second: Maybe<&2, Search.Path>) -> Maybe<&2, Search.Path>:
  match first:
    case Some{path}: Some{path}
    case None{}: second

def or_value(value: Maybe<&2, Json.Val>, fallback: Json.Val) -> Json.Val:
  Maybe.default(&2, Json.Val, value, fallback)

def flag(value: Maybe<&2, Json.Val>) -> Bool:
  match value:
    case Some{Json.Flag{on}}: on
    case _: False{}

def event_value(state: Events, value: Maybe<&2, Json.Val>) -> Events:
  match state value:
    case Events{started, done, best, minimal, exhausted, diagnostic} Some{+row}:
      Events{{started || flag(Json.get(row, "started")) : Bool}, {done || flag(Json.get(row, "done")) : Bool},
        or_path(steps_value(Json.get(row, "incumbent")), best), or_path(steps_value(Json.get(row, "minimal")), minimal),
        or_value(Json.get(row, "exhausted"), exhausted), diagnostic}
    case _ _: state

def consume_event(is_event: Bool, +row: String, state: Events) -> Events:
  match is_event state:
    case True{} _: event_value(state, Json.parse(String.drop(row, String.length("NSHORTEST "))))
    case False{} Events{started, done, best, minimal, exhausted, diagnostic}:
      Events{started, done, best, minimal, exhausted, Search.diagnostic(diagnostic ++ row ++ "\n")}

def events(lines: List<&2, String>, state: Events) -> Events:
  match lines:
    case Nil{}: state
    case Con{+line, rest}: events(rest, consume_event(String.starts_with(line, "NSHORTEST "), line, state))

def base_report(params: Params, excluded: List<&2, String>, exhausted: Json.Val)
                -> List<&2, Sigma<&2, &2, String, _ => Json.Val>>:
  match params:
    case Params{_, modules, rules, _, occurrences, _, _, _, _}:
      [("exhausted_through", exhausted), ("modules", Json.Arr{Search.json_strings(modules)}),
        ("rules", Json.Arr{Search.json_strings(rules)}), ("occurrence_limit", Json.Num{Nat.show(occurrences)}),
        ("excluded_declarations", Json.Arr{Search.json_strings(excluded)})]

def report(fields: List<&2, Sigma<&2, &2, String, _ => Json.Val>>, imports: String, ok: Bool) -> IO(Unit):
  M.report("{\"imports\":" ++ imports ++ "," ++ String.drop(Json.encode(M.object(fields)), 1n), ok)

type Replay is Data:
  Replay{ctx: M.Context, entry: M.Entry, params: Params, ns: String, base: String, command: String,
         excluded: List<&2, String>}

def persist(output: String, ctx: M.Context, stage: String, +temp: String,
            base: String, command: String, ns: String, +steps: List<&2, String>) -> IO(Unit):
  match output:
    case "": IO.pure(Unit, Unit{})
    case output:
      +certificate = temp ++ "/Proof.lean"
      +steps_path = temp ++ "/steps.json"
      do IO<Unit>:
        M.write_file(certificate, base ++ lean_command() ++ "checkShortest " ++ command ++ " " ++ lean_array(steps) ++
          "\n#print axioms " ++ ns ++ ".Scope1.by_search\n")
        M.write_file(steps_path, Search.step_array(steps))
        text : String <- M.annotate(ctx, stage, certificate, steps_path)
        M.write(output, text)

def save_proof(ctx: M.Context, stage: String, params: Params, base: String, command: String,
               ns: String, steps: List<&2, String>) -> IO(Unit):
  match ctx params:
    case M.Context{root, wrapper, binary, +work, packages} Params{_, _, _, _, _, _, _, output, _}:
      persist(output, M.Context{root, wrapper, binary, work, packages}, stage, work, base, command, ns, steps)

def proved(params: Params, excluded: List<&2, String>, exhausted: Json.Val, imports: String,
           +interrupted: Bool, message: String, +steps: List<&2, String>) -> IO(Unit):
  +fields : List<&2, Sigma<&2, &2, String, _ => Json.Val>> = [("status", Json.Str{"proved"}), ("optimality", Json.Str{Bool.pick(String, interrupted, "best-known", "minimal")}),
    ("steps", Json.Arr{Search.json_strings(steps)}), ("step_count", Json.Num{Nat.show(List.length(&2, String, steps))})]
  +rows = List.append(&2, Sigma<&2, &2, String, _ => Json.Val>, fields, base_report(params, excluded, exhausted))
  report(List.append(&2, Sigma<&2, &2, String, _ => Json.Val>, rows,
    Bool.pick(List<&2, Sigma<&2, &2, String, _ => Json.Val>>, interrupted, [("diagnostic", Json.Str{message})], Nil{})),
    imports, True{})

def finish(proof: Maybe<&2, Search.Path>, interrupted: Bool, +message: String, exhausted: Json.Val,
           replay: Replay) -> IO(Unit):
  match proof interrupted replay:
    case None{} _ Replay{_, M.Entry{_, _, imports}, params, _, _, _, excluded}:
      +rows = base_report(params, excluded, exhausted)
      +fields : List<&2, Sigma<&2, &2, String, _ => Json.Val>> = [("status", Json.Str{"unresolved"}), ("optimality", Json.Str{"unresolved"})]
      report(List.append(&2, Sigma<&2, &2, String, _ => Json.Val>, fields,
        List.append(&2, Sigma<&2, &2, String, _ => Json.Val>, rows,
          Bool.pick(List<&2, Sigma<&2, &2, String, _ => Json.Val>>, interrupted, [("diagnostic", Json.Str{message})], Nil{}))),
        imports, False{})
    case Some{Search.Path{+steps}} _ Replay{+ctx, M.Entry{_, stage, imports}, +params, ns, base, command, excluded}:
      do IO<Unit>:
        save_proof(ctx, stage, params, base, command, ns, steps)
        proved(params, excluded, exhausted, imports, interrupted, message, steps)

def parse_result(code: U32, state: Events, replay: Replay) -> IO(Unit):
  match code state:
    case 0 Events{_, +done, incumbent, +minimal, exhausted, _}:
      do IO<Unit>:
        validation({done || Maybe.is_some(&2, Search.Path, minimal) : Bool}, "Incomplete shortest-search replay.")
        finish(or_path(minimal, incumbent), False{}, "", exhausted, replay)
    case 124 Events{_, _, incumbent, minimal, exhausted, _}:
      finish(or_path(minimal, incumbent), True{}, "Shortest search timed out.", exhausted, replay)
    case 130 Events{_, _, incumbent, minimal, exhausted, _}:
      finish(or_path(minimal, incumbent), True{}, "Shortest search was interrupted.", exhausted, replay)
    case _ Events{False{}, _, _, _, _, diagnostic}:
      IO.die(Unit, 2, String.trim(diagnostic))
    case _ Events{True{}, _, incumbent, minimal, exhausted, diagnostic}:
      finish(or_path(minimal, incumbent), True{}, String.trim(diagnostic), exhausted, replay)

def result(raw: Result<&1, &1, U32 & String, String>, replay: Replay) -> IO(Unit):
  match raw:
    case Done{stdout}: parse_result(0, events(String.lines(stdout), Events{False{}, False{}, None{}, None{}, Json.Null{}, ""}), replay)
    case Fail{(code, stdout)}: parse_result(code, events(String.lines(stdout), Events{False{}, False{}, None{}, None{}, Json.Null{}, ""}), replay)

def launch(ctx: M.Context, replay: Replay, project: String, worker: String, driver: String, +config: String,
           time: U32) -> IO(Unit):
  match ctx:
    case M.Context{root, wrapper, executable, _, _}:
      do IO<Unit>:
        M.write_file(config, worker)
        raw : Result<&1, &1, U32 & String, String> <- Host.run(executable,
          M.args(["--shortest-worker", root, wrapper, project, driver, config]), "", "", time)
        result(raw, replay)

def json_incumbent(picks: Maybe<&2, Search.Path>) -> Json.Val:
  match picks:
    case Some{Search.Path{ops}}: Json.Arr{Search.json_strings(ops)}
    case None{}: Json.Null{}

def worker_config(picks: Maybe<&2, Search.Path>, +rules: List<&2, String>, occurrences: Nat, limit: Nat) -> String:
  Json.encode(M.object([("incumbent", json_incumbent(picks)), ("rules", Json.Arr{Search.json_strings(rules)}),
    ("occurrences", Json.Num{Nat.show(occurrences)}), ("limit", Json.Num{Nat.show(limit)})]))

def execute_query(+ctx: M.Context, entry: M.Entry, +work: String, worker: String, +params: Params,
                  +ns: String, +base: String, origin: String, +picks: Maybe<&2, Search.Path>) -> IO(Unit):
  match params:
    case Params{project, _, +rules, excluded, +occurrences, limit, _, _, milliseconds}:
      +denied = Search.unique(Con{origin, excluded}, Nil{})
      +command = invocation(ns, rules, denied, occurrences)
      +driver = work ++ "/Shortest.lean"
      do IO<Unit>:
        M.write_file(driver, base ++ "\n" ++ worker ++ lean_command() ++ "shortestWorker " ++ command ++ " " ++ lean_incumbent(picks) ++ "\n")
        launch(ctx, Replay{ctx, entry, params, ns, base, command, denied}, project,
          worker_config(picks, rules, occurrences, limit), driver, work ++ "/worker.json", milliseconds)

def execute(+ctx: M.Context, entry: M.Entry, worker: String, found: Query) -> IO(Unit):
  match ctx found:
    case M.Context{_, _, _, +work, _} Query{+params, +ns, +base, origin, +picks}:
      execute_query(ctx, entry, work, worker, params, ns, base, origin, picks)

def prepare(+ctx: M.Context, +entry: M.Entry, +params: Params, picks: Maybe<&2, Search.Path>) -> IO(Unit):
  match ctx entry:
    case M.Context{+root, _, _, _, _} M.Entry{+source, _, _}:
      do IO<Unit>:
        marked : String <- M.read(source)
        valid : Bool <- M.exists(source ++ ".scope")
        validation(valid, "Shortest search requires a marked typed N goal from from-lean.")
        metadata : String <- M.read(source ++ ".scope")
        replay : String <- M.read(root ++ "/src/lean/ReplaySearchSteps.lean")
        shortest : String <- M.read(root ++ "/src/lean/ShortestSearch.lean")
        worker : String <- M.read(root ++ "/src/lean/ShortestWorker.lean")
        found : Query <- query(marked, metadata, source, params, replay ++ "\n" ++ shortest, picks)
        execute(ctx, entry, worker, found)

def run(+ctx: M.Context, +source: String, +params: Params) -> IO(Unit):
  match params:
    case Params{_, _, _, _, _, _, +path, output, _}:
      do IO<Unit>:
        M.check_output(source, output, path)
        checked : Maybe<&2, Search.Path> <- incumbent(path)
        entry : M.Entry <- M.link(ctx, source, 0)
        prepare(ctx, entry, params, checked)

def naturals(value: Maybe<&2, Json.Val>) -> Nat:
  match value:
    case Some{Json.Num{text}}: Maybe.default(&2, Nat, Nat.read(text), 0n)
    case _: 0n

def dispatch_worker(session: Search.Session, checked: Maybe<&2, Search.Path>,
                    rules: Maybe<&2, Search.Path>, limit: Nat, occurrences: Nat) -> IO(Unit):
  match rules:
    case Some{Search.Path{rules}}: Search.search(checked, limit, Search.Rules{Search.globals(rules), occurrences}, session)
    case None{}: IO.die(Unit, 2, "Invalid shortest worker rules.")

def launch_worker(root: String, wrapper: String, project: String, driver: String,
                  settings: Maybe<&2, Json.Val>) -> IO(Unit):
  match settings:
    case None{}: IO.die(Unit, 2, "Invalid shortest worker configuration.")
    case Some{+json}:
      do IO<Unit>:
        session : Search.Session <- Search.spawn(wrapper, root, project, driver)
        dispatch_worker(session, steps_value(Json.get(json, "incumbent")), steps_value(Json.get(json, "rules")),
          naturals(Json.get(json, "limit")), naturals(Json.get(json, "occurrences")))

def worker(root: String, wrapper: String, project: String, driver: String, config: String) -> IO(Unit):
  do IO<Unit>:
    raw : String <- M.read(config)
    launch_worker(root, wrapper, project, driver, Json.parse(raw))


def handle_arguments(parsed: Result<&2, &2, String, Opt.Args>, +ctx: M.Context) -> IO(Unit):
  match parsed ctx:
    case Done{Opt.Args{source, args}} M.Context{root, _, _, _, _}:
      do IO<Unit>:
        options : Params <- parse(root, args)
        run(ctx, source, options)
    case Fail{message} _: IO.die(Unit, 2, message)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case ["--shortest-worker", root, wrapper, project, driver, config]:
      worker(root, wrapper, project, driver, config)
    case Con{root, Con{wrapper, Con{self, Con{temp, Con{packages, Con{"search", rest}}}}}}:
      handle_arguments(Opt.parse(rest, True{}), M.Context{root, wrapper, self, temp, packages})
    case _: IO.die(Unit, 2, "Usage: n search SOURCE --shortest.")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
