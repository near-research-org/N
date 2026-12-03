import Base
import ../kernel/rationals.bend as B
import ./http.bend as Http
import ./protocol.bend as HT
import ./visuals.bend as Vis
import ./atlas.bend as Atlas
import ./prover.bend as Prover
import ./state.bend as ST
import ./views.bend as Views

# ============================================================================
# Theory of N (`ToN`) — Pure Zero-Postulate Bend 2 HyperTUI Studio Entrypoint
# (`hypertui/main.bend`)
#
# Complete HTTP/1.1 + Vim CLI HyperTUI v1 engine connecting ALL modernized
# `hypertui/` modules (`http.bend`, `protocol.bend`, `visuals.bend`,
# `atlas.bend`, `prover.bend`, `state.bend`, `views.bend`):
#   - 13 live worlds: `/`, `/home`, `/foundation`, `/scales`, `/atlas`,
#     `/module`, `/connections`, `/prover`, `/physics`, `/spin`, `/spacetime`,
#     `/graph`, `/category`, `/ledger`
#   - Dual content negotiation:
#       1. `application/vnd.hypertui+json` with real inline `image/png`
#          blocks rasterized via `Vis.svg_to_png_b64` and exact same-origin
#          control `href`s & mutation `redirect`s
#       2. Dark-obsidian interactive HTML (`Vis.render_interactive_html`)
#          with direct vector SVG & live GET/POST forms for every control
#   - Loopback stateful binary-fuel HTTP/1.1 server (`--serve <port>`) and
#     one-shot interactive Vim CLI (`--vim <cmd>`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. ServerState & Control-Flow Helpers
# ----------------------------------------------------------------------------

def if_b(-R: Type, cond: Bool, on_t: Unit -> R, on_f: Unit -> R) -> R:
  match cond:
    case True{}: on_t(Unit{})
    case False{}: on_f(Unit{})

type ServerState is Data:
  ServerState{default_origin: String, ws: ST.WorldState}

def init_server_state(+port: U32) -> ServerState:
  ServerState{"http://127.0.0.1:" ++ U32.show(port), ST.initial_world_state()}

def ServerState.default_origin(s: ServerState) -> String:
  ServerState{orig, _} = s
  orig

def ServerState.ws(s: ServerState) -> ST.WorldState:
  ServerState{_, ws} = s
  ws

def ServerState.with_ws(s: ServerState, ws2: ST.WorldState) -> ServerState:
  ServerState{orig, _} = s
  ServerState{orig, ws2}

# ----------------------------------------------------------------------------
# 2. Inline PNG Attachment (`attach_png_to_page`)
# ----------------------------------------------------------------------------

def attach_png_result(
  +path: String,
  +title: String,
  +md: String,
  +controls: List<&2, HT.ControlSpec>,
  mb: Maybe<&2, String>
) -> HT.Page:
  match mb:
    case None{}:
      HT.mk_page(path, title, md, controls)
    case Some{+b64}:
      if_b(HT.Page, HT.is_valid_base64(b64),
        _ => HT.mk_rich_page(path, title, [HT.TextBlock{md}, HT.ImageBlock{"image/png", b64}], controls),
        _ => HT.mk_page(path, title, md, controls))

def attach_png_page(+tag: String, p: HT.Page, +svg: String) -> IO(HT.Page):
  HT.Page{+path, +title, +md, _, +controls} = p
  if_b(IO(HT.Page), String.is_empty(svg),
    _ => IO.pure(HT.Page, HT.mk_page(path, title, md, controls)),
    _ => IO.bind(Maybe<&2, String>, HT.Page, Vis.svg_to_png_b64(tag, svg),
      mb => IO.pure(HT.Page, attach_png_result(path, title, md, controls, mb))))

def attach_png_to_page(+tag: String, bundle: ST.PageBundle) -> IO(HT.Page):
  ST.PageBundle{page, svg} = bundle
  attach_png_page(tag, page, svg)

# ----------------------------------------------------------------------------
# 3. Interactive HTML Form Builder & Renderer (`render_page_html`)
# ----------------------------------------------------------------------------

def nav_active_for(+path: String) -> String:
  if_b(String, String.eq(path, "/"), _ => "/home", _ =>
  if_b(String, String.eq(path, "/module"), _ => "/atlas", _ =>
  if_b(String, Bool.or(String.eq(path, "/spin"),
    Bool.or(String.eq(path, "/spacetime"),
      Bool.or(String.eq(path, "/graph"), String.eq(path, "/category")))),
    _ => "/physics",
    _ => path)))

def render_select_options(evs: List<&2, String>) -> String:
  match evs:
    case Nil{}: ""
    case Con{+v, rest}:
      "<option value=\"" ++ Vis.svg_escape(v) ++ "\">" ++ Vis.svg_escape(v) ++ "</option>"
        ++ render_select_options(rest)

def render_field_select(+name: String, +typ: String, +desc: String, +req: Bool, evs: List<&2, String>) -> String:
  +req_attr = if_b(String, req, _ => " required", _ => "")
  +blank_opt = if_b(String, req, _ => "", _ => "<option value=\"\">" ++ Vis.svg_escape(name) ++ " (any)</option>")
  "<select name=\"" ++ Vis.svg_escape(name) ++ "\" data-type=\"" ++ Vis.svg_escape(typ)
    ++ "\" title=\"" ++ Vis.svg_escape(desc) ++ "\"" ++ req_attr ++ ">"
    ++ blank_opt ++ render_select_options(evs) ++ "</select>\n"

def render_field_input_kind(+name: String, +typ: String, +desc: String, +req: Bool, evs: List<&2, String>) -> String:
  match evs:
    case Con{h, t}:
      render_field_select(name, typ, desc, req, Con{h, t})
    case Nil{}:
      if_b(String, String.eq(typ, "boolean"),
        _ => render_field_select(name, "boolean", desc, req, ["true", "false"]),
        _ =>
          +req_attr = if_b(String, req, _ => " required", _ => "")
          if_b(String, Bool.or(String.eq(name, "source"), String.eq(name, "code")),
            _ => "<textarea name=\"" ++ Vis.svg_escape(name) ++ "\" data-type=\"string\" rows=\"3\" cols=\"34\""
              ++ " style=\"min-height:60px;padding:7px 11px;border-radius:9px;border:1px solid #1e293b;background:#050810;color:#e6edf3;font-family:monospace;font-size:12px;\""
              ++ " placeholder=\"" ++ Vis.svg_escape(name ++ ": " ++ desc) ++ "\" title=\"" ++ Vis.svg_escape(desc) ++ "\"" ++ req_attr ++ "></textarea>\n",
            _ =>
              +itype = if_b(String, Bool.or(String.eq(typ, "integer"), String.eq(typ, "number")), _ => "number", _ => "text")
              +step_attr = if_b(String, String.eq(typ, "number"), _ => " step=\"any\"", _ => "")
              "<input type=\"" ++ itype ++ "\"" ++ step_attr ++ " name=\"" ++ Vis.svg_escape(name)
                ++ "\" data-type=\"" ++ Vis.svg_escape(typ)
                ++ "\" placeholder=\"" ++ Vis.svg_escape(name)
                ++ "\" title=\"" ++ Vis.svg_escape(desc) ++ "\"" ++ req_attr ++ ">\n"))

def render_field_inputs_html(fs: List<&2, HT.FieldSchema>) -> String:
  match fs:
    case Nil{}: ""
    case Con{HT.FieldSchema{name, typ, desc, req, evs}, rest}:
      render_field_input_kind(name, typ, desc, req, evs) ++ render_field_inputs_html(rest)

def render_control_form_html(ctrl: HT.ControlSpec) -> String:
  match ctrl:
    case HT.ControlSpec{+name, HT.KindQuery{}, +desc, +cpath, fields}:
      String.concat([
        "<form class=\"htui-query\" method=\"get\" action=\"", Vis.svg_escape(cpath),
        "\" title=\"", Vis.svg_escape(desc), "\">\n",
        render_field_inputs_html(fields),
        "<button type=\"submit\">:", Vis.svg_escape(name), "</button>\n",
        "</form>\n"
      ])
    case HT.ControlSpec{+name, HT.KindMutation{}, +desc, +cpath, fields}:
      String.concat([
        "<form class=\"htui-mutation\" method=\"post\" action=\"", Vis.svg_escape(cpath),
        "\" title=\"", Vis.svg_escape(desc), "\">\n",
        render_field_inputs_html(fields),
        "<button type=\"submit\">:", Vis.svg_escape(name), "</button>\n",
        "</form>\n"
      ])

def render_controls_html(cs: List<&2, HT.ControlSpec>) -> String:
  match cs:
    case Nil{}: ""
    case Con{c, rest}: render_control_form_html(c) ++ render_controls_html(rest)

def html_controls_script() -> String:
  String.join([
    "<script>",
    "document.querySelectorAll('form.htui-query').forEach(function(f){",
    "  f.addEventListener('submit', function(e){",
    "    e.preventDefault();",
    "    const qs = new URLSearchParams();",
    "    for (const [k, v] of new FormData(f).entries()) { if (v !== '') qs.set(k, v); }",
    "    const s = qs.toString();",
    "    window.location.href = f.getAttribute('action') + (s ? '?' + s : '');",
    "  });",
    "});",
    "document.querySelectorAll('form.htui-mutation').forEach(function(f){",
    "  f.addEventListener('submit', async function(e){",
    "    e.preventDefault();",
    "    const data = {};",
    "    for (const el of f.elements) {",
    "      if (!el.name) continue;",
    "      const v = el.value;",
    "      if (v === '') continue;",
    "      const dt = el.getAttribute('data-type') || 'string';",
    "      if (dt === 'integer') { const n = parseInt(v, 10); if (!Number.isNaN(n)) data[el.name] = n; }",
    "      else if (dt === 'number') { const n = Number(v); if (!Number.isNaN(n)) data[el.name] = n; }",
    "      else if (dt === 'boolean') { data[el.name] = (v === 'true'); }",
    "      else { data[el.name] = v; }",
    "    }",
    "    const r = await fetch(f.getAttribute('action'), {method:'POST', headers:{'Content-Type':'application/json','Accept':'application/vnd.hypertui+json'}, body:JSON.stringify(data)});",
    "    const j = await r.json();",
    "    if (j.redirect) { window.location.href = j.redirect; }",
    "    else if (j.error) { alert('HyperTUI Error: ' + j.error); }",
    "  });",
    "});",
    "</script>"
  ], "\n")

def render_page_html_of(+st: ST.WorldState, page: HT.Page, +svg: String) -> String:
  HT.Page{+path, title, md, _, controls} = page
  +actions_html = render_controls_html(controls) ++ html_controls_script()
  Vis.render_interactive_html(nav_active_for(path), title, svg, md, actions_html, ST.state_summary_json(st, path))

def render_page_html(+st: ST.WorldState, bundle: ST.PageBundle) -> String:
  ST.PageBundle{page, svg} = bundle
  render_page_html_of(st, page, svg)

# ----------------------------------------------------------------------------
# 4. Live 13-World GET Evaluator (Atlas Disk Scan + State Sync)
# ----------------------------------------------------------------------------

def route_png_tag(r: HT.Route) -> String:
  match r:
    case HT.RouteHome{}: "home"
    case HT.RouteFoundation{}: "foundation"
    case HT.RouteScales{}: "scales"
    case HT.RouteAtlas{}: "atlas"
    case HT.RouteModule{}: "module"
    case HT.RouteConnections{}: "connections"
    case HT.RouteProver{}: "prover"
    case HT.RoutePhysics{}: "physics"
    case HT.RouteSpin{}: "spin"
    case HT.RouteSpacetime{}: "spacetime"
    case HT.RouteGraph{}: "graph"
    case HT.RouteCategory{}: "category"
    case HT.RouteLedger{}: "ledger"
    case _: "frame"

def render_home_with_stats(+origin: String, +st: ST.WorldState, stats: Atlas.LayerStats) -> ST.PageBundle:
  Atlas.LayerStats{k_n, s_n, t_n, _, _, _, _, _, _, _} = stats
  ST.render_home_bundle(origin, st, k_n, s_n, t_n)

def apply_atlas_query(+st: ST.WorldState, +qmap: Map<&2, String>) -> ST.WorldState:
  +has_q = HT.map_has_str(qmap, "q")
  +has_l = HT.map_has_str(qmap, "layer")
  if_b(ST.WorldState, Bool.or(has_q, has_l),
    _ =>
      +q = if_b(String, has_q, _ => HT.map_get_str(qmap, "q", ""), _ => ST.WorldState.atlas_query(st))
      +l_raw = String.trim(HT.map_get_str(qmap, "layer", ""))
      +ly = if_b(String, Bool.and(has_l, Bool.not(String.is_empty(l_raw))), _ => l_raw, _ => ST.WorldState.atlas_layer(st))
      ST.ws_set_atlas(st, q, ly, ST.WorldState.selected_module(st), ST.WorldState.only_unbridged(st), ""),
    _ => st)

def apply_module_query(+st: ST.WorldState, +mods: List<&2, Atlas.ModuleInfo>, +qmap: Map<&2, String>) -> ST.WorldState:
  if_b(ST.WorldState, HT.map_has_str(qmap, "path"),
    _ =>
      +raw = String.trim(HT.map_get_str(qmap, "path", ""))
      +sel = HT.when_maybe(Atlas.ModuleInfo, String, Atlas.find_module(mods, raw), _u => raw, m => Atlas.ModuleInfo.path(m))
      ST.ws_set_atlas(st, ST.WorldState.atlas_query(st), ST.WorldState.atlas_layer(st), sel, ST.WorldState.only_unbridged(st), ""),
    _ => st)

def apply_connections_query(+st: ST.WorldState, +mods: List<&2, Atlas.ModuleInfo>, +qmap: Map<&2, String>) -> ST.WorldState:
  +st1 = if_b(ST.WorldState, HT.map_has_str(qmap, "unbridged"),
    _ =>
      +u = Views.parse_bool_str(HT.map_get_str(qmap, "unbridged", ""), ST.WorldState.only_unbridged(st))
      ST.ws_set_atlas(st, ST.WorldState.atlas_query(st), ST.WorldState.atlas_layer(st), ST.WorldState.selected_module(st), u, ""),
    _ => st)
  +st2 = if_b(ST.WorldState, HT.map_has_str(qmap, "a"),
    _ =>
      +raw_a = HT.map_get_str(qmap, "a", "")
      HT.when_maybe(Atlas.ModuleInfo, ST.WorldState, Atlas.find_module(mods, raw_a),
        _u => st1,
        m => ST.ws_pin_a(st1, Atlas.ModuleInfo.path(m), "")),
    _ => st1)
  if_b(ST.WorldState, HT.map_has_str(qmap, "b"),
    _ =>
      +raw_b = HT.map_get_str(qmap, "b", "")
      HT.when_maybe(Atlas.ModuleInfo, ST.WorldState, Atlas.find_module(mods, raw_b),
        _u => st2,
        m => ST.ws_pin_b(st2, Atlas.ModuleInfo.path(m), "")),
    _ => st2)

def eval_get_world(
  +origin: String,
  +st: ST.WorldState,
  route: HT.Route,
  +qmap: Map<&2, String>
) -> IO(ST.WorldState & ST.PageBundle):
  match route:
    case HT.RouteHome{}:
      IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & ST.PageBundle, Views.scan_repo_atlas_live("."),
        mods => IO.pure(ST.WorldState & ST.PageBundle, (st, render_home_with_stats(origin, st, Atlas.layer_counts(mods)))))
    case HT.RouteFoundation{}:
      IO.pure(ST.WorldState & ST.PageBundle, (st, ST.render_foundation_bundle(origin, st)))
    case HT.RouteScales{}:
      IO.pure(ST.WorldState & ST.PageBundle, (st, ST.render_scales_bundle(origin, st)))
    case HT.RouteAtlas{}:
      IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & ST.PageBundle, Views.scan_repo_atlas_live("."),
        mods =>
          +st2 = apply_atlas_query(st, qmap)
          IO.pure(ST.WorldState & ST.PageBundle, (st2, Views.render_atlas_bundle(origin, st2, mods))))
    case HT.RouteModule{}:
      IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & ST.PageBundle, Views.scan_repo_atlas_live("."),
        +mods =>
          +st2 = apply_module_query(st, mods, qmap)
          +qpath = HT.map_get_str(qmap, "path", "")
          IO.pure(ST.WorldState & ST.PageBundle, (st2, Views.render_module_bundle(origin, st2, mods, qpath))))
    case HT.RouteConnections{}:
      IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & ST.PageBundle, Views.scan_repo_atlas_live("."),
        +mods =>
          +st2 = apply_connections_query(st, mods, qmap)
          IO.pure(ST.WorldState & ST.PageBundle, (st2, Views.render_connections_bundle(origin, st2, mods, qmap))))
    case HT.RouteProver{}:
      IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & ST.PageBundle, Views.scan_repo_atlas_live("."),
        mods => IO.pure(ST.WorldState & ST.PageBundle, (st, Views.render_prover_bundle(origin, st, mods))))
    case HT.RoutePhysics{}:
      IO.pure(ST.WorldState & ST.PageBundle, (st, ST.render_physics_bundle(origin, st)))
    case HT.RouteSpin{}:
      IO.pure(ST.WorldState & ST.PageBundle, (st, ST.render_spin_bundle(origin, st)))
    case HT.RouteSpacetime{}:
      IO.pure(ST.WorldState & ST.PageBundle, (st, ST.render_spacetime_bundle(origin, st)))
    case HT.RouteGraph{}:
      IO.pure(ST.WorldState & ST.PageBundle, (st, ST.render_graph_bundle(origin, st)))
    case HT.RouteCategory{}:
      IO.pure(ST.WorldState & ST.PageBundle, (st, ST.render_category_bundle(origin, st)))
    case HT.RouteLedger{}:
      IO.pure(ST.WorldState & ST.PageBundle, (st, ST.render_ledger_bundle(origin, st)))
    case _:
      IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & ST.PageBundle, Views.scan_repo_atlas_live("."),
        mods => IO.pure(ST.WorldState & ST.PageBundle, (st, render_home_with_stats(origin, st, Atlas.layer_counts(mods)))))

# ----------------------------------------------------------------------------
# 5. Exact Same-Origin HTTP/1.1 Request Dispatcher (`handle_http_req`)
# ----------------------------------------------------------------------------

def res_hypertui_status(+status: U32, json: String) -> Http.HttpRes:
  Http.HttpRes{status, Http.status_text_for(status), HT.hypertui_media_type(), json}

def finish_get_response(
  +def_orig: String,
  +origin: String,
  +wants_h: Bool,
  +tag: String,
  out: ST.WorldState & ST.PageBundle
) -> IO(ServerState & Http.HttpRes):
  (+ws2, +bundle) = out
  if_b(IO(ServerState & Http.HttpRes), wants_h,
    _ => IO.pure(ServerState & Http.HttpRes, (ServerState{def_orig, ws2}, Http.res_html(render_page_html(ws2, bundle)))),
    _ => IO.bind(HT.Page, ServerState & Http.HttpRes, attach_png_to_page(tag, bundle),
      rich_page => IO.pure(ServerState & Http.HttpRes, (ServerState{def_orig, ws2}, Http.res_hypertui(HT.encode_page_json(origin, rich_page))))))

def handle_get_world(
  +sst: ServerState,
  +origin: String,
  +wants_h: Bool,
  +route: HT.Route,
  +qmap: Map<&2, String>
) -> IO(ServerState & Http.HttpRes):
  +def_orig = ServerState.default_origin(sst)
  +ws = ServerState.ws(sst)
  +tag = route_png_tag(route)
  IO.bind(ST.WorldState & ST.PageBundle, ServerState & Http.HttpRes,
    eval_get_world(origin, ws, route, qmap),
    out => finish_get_response(def_orig, origin, wants_h, tag, out))

def handle_get_route(
  +sst: ServerState,
  +origin: String,
  +wants_h: Bool,
  +qmap: Map<&2, String>,
  route: HT.Route
) -> IO(ServerState & Http.HttpRes):
  match route:
    case HT.RouteAction{_, _}:
      IO.pure(ServerState & Http.HttpRes, (sst, Http.res_text(405, "Use POST for /action/<world>/<name>")))
    case HT.RouteUnknown{raw}:
      IO.pure(ServerState & Http.HttpRes, (sst, Http.res_not_found("Unknown HyperTUI route: " ++ raw)))
    case HT.RouteCmd{}:
      handle_get_world(sst, origin, wants_h, HT.RouteHome{}, qmap)
    case other:
      handle_get_world(sst, origin, wants_h, other, qmap)

def finish_action_reply(
  +def_orig: String,
  +origin: String,
  ws2: ST.WorldState,
  reply: HT.ActionReply
) -> IO(ServerState & Http.HttpRes):
  match reply:
    case HT.RedirectTo{p}:
      IO.pure(ServerState & Http.HttpRes, (ServerState{def_orig, ws2}, Http.res_hypertui(HT.encode_reply_json(origin, HT.RedirectTo{p}))))
    case HT.ActionError{msg}:
      IO.pure(ServerState & Http.HttpRes, (ServerState{def_orig, ws2}, res_hypertui_status(400, HT.encode_reply_json(origin, HT.ActionError{msg}))))

def finish_action_http(
  +def_orig: String,
  +origin: String,
  out: ST.WorldState & HT.ActionReply
) -> IO(ServerState & Http.HttpRes):
  (ws2, reply) = out
  finish_action_reply(def_orig, origin, ws2, reply)

def handle_post_validated(
  +sst: ServerState,
  +origin: String,
  +world: String,
  +action: String,
  res: Result<&2, &2, String, Map<&2, String>>
) -> IO(ServerState & Http.HttpRes):
  match res:
    case Fail{err}:
      IO.pure(ServerState & Http.HttpRes, (sst, res_hypertui_status(400, HT.encode_error_json(err))))
    case Done{args}:
      +def_orig = ServerState.default_origin(sst)
      IO.bind(ST.WorldState & HT.ActionReply, ServerState & Http.HttpRes,
        Views.exec_atlas_module_conn_prover_action(ServerState.ws(sst), world, action, args),
        out => finish_action_http(def_orig, origin, out))

def handle_post_action_spec(
  +sst: ServerState,
  +origin: String,
  +world: String,
  +action: String,
  +body: String,
  ms: Maybe<&2, HT.ControlSpec>
) -> IO(ServerState & Http.HttpRes):
  match ms:
    case None{}:
      IO.pure(ServerState & Http.HttpRes,
        (sst, res_hypertui_status(404, HT.encode_error_json("Unknown action: /action/" ++ world ++ "/" ++ action))))
    case Some{spec}:
      +norm_body = if_b(String, String.is_empty(String.trim(body)), _ => "{}", _ => body)
      handle_post_validated(sst, origin, world, action, HT.validate_action_args(spec, norm_body))

def handle_post_route(
  +sst: ServerState,
  +origin: String,
  +body: String,
  route: HT.Route
) -> IO(ServerState & Http.HttpRes):
  match route:
    case HT.RouteAction{+world, +action}:
      handle_post_action_spec(sst, origin, world, action, body, Views.lookup_all_control_spec(world, action))
    case _:
      IO.pure(ServerState & Http.HttpRes,
        (sst, res_hypertui_status(404, HT.encode_error_json("POST requires /action/<world>/<name>"))))

def handle_http_req(sst: ServerState, req: Http.HttpReq) -> IO(ServerState & Http.HttpRes):
  +s = sst
  +r = req
  +meth = String.to_upper(Http.req_method(r))
  +path = Http.req_path(r)
  +origin = Http.req_origin(r, ServerState.default_origin(s))
  if_b(IO(ServerState & Http.HttpRes), String.eq(meth, "OPTIONS"),
    _ => IO.pure(ServerState & Http.HttpRes, (s, Http.res_cors_preflight())),
  _ => if_b(IO(ServerState & Http.HttpRes), Bool.or(String.eq(meth, "GET"), String.eq(meth, "HEAD")),
    _ => handle_get_route(s, origin, Http.wants_html(r), Http.query_params_map(Http.req_query(r)), HT.parse_route(path)),
  _ => if_b(IO(ServerState & Http.HttpRes), String.eq(meth, "POST"),
    _ => handle_post_route(s, origin, Http.req_body(r), HT.parse_route(path)),
    _ => IO.pure(ServerState & Http.HttpRes, (s, Http.res_text(405, "Method Not Allowed: " ++ meth))))))

# ----------------------------------------------------------------------------
# 6. Interactive Vim CLI Mode & Loopback Server Entrypoint (`main`)
# ----------------------------------------------------------------------------

def default_vim_origin() -> String:
  "http://127.0.0.1:7777"

def usage_text() -> String:
  String.join([
    "Theory of N — Pure Zero-Postulate Bend 2 HyperTUI Studio",
    "",
    "Usage:",
    "  hypertui --serve <port> [depth]   Start HTTP/1.1 server on 127.0.0.1:<port> (default depth=20 -> 2^20 reqs)",
    "  hypertui --vim <cmd>              Run one Vim command (e.g. ':o /', ':o /atlas?q=forcing', ':o /module?path=scale_reflection', ':audit_kernel')",
    "  hypertui --help                   Show this usage message",
    "  hypertui                          Render live '/' Home page & usage",
    "",
    "Worlds (13):",
    "  / /home  /foundation  /scales  /atlas  /module  /connections  /prover",
    "  /physics  /spin  /spacetime  /graph  /category  /ledger"
  ], "\n")

def list_nth_str(xs: List<&2, String>, idx: Nat) -> String:
  match xs idx:
    case Nil{} _: ""
    case Con{h, _} 0n: h
    case Con{_, t} 1n+p: list_nth_str(t, p)

def set_if_nonempty(+m: Map<&2, String>, +key: String, +val: String) -> Map<&2, String>:
  if_b(Map<&2, String>, String.is_empty(val), _ => m, _ => Map.set(&2, String, m, key, val))

def vim_mutation_world(+name: String) -> Maybe<&2, String>:
  if_b(Maybe<&2, String>, String.eq(name, "reset_session"), _ => Some{"home"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "step_cond"), Bool.or(String.eq(name, "set_formula"), Bool.or(String.eq(name, "set_poset"), String.eq(name, "certify_forcing")))), _ => Some{"foundation"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "set_tower"), Bool.or(String.eq(name, "zoom"), String.eq(name, "challenge"))), _ => Some{"scales"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "plaquette"), String.eq(name, "certify_plaquette")), _ => Some{"physics"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "kick"), String.eq(name, "reset")), _ => Some{"spin"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "probe"), String.eq(name, "certify_4axis")), _ => Some{"spacetime"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "load"), Bool.or(String.eq(name, "couple"), String.eq(name, "certify_birth"))), _ => Some{"graph"}, _ =>
  if_b(Maybe<&2, String>, String.eq(name, "certify_fusion"), _ => Some{"category"}, _ =>
  if_b(Maybe<&2, String>, String.eq(name, "pick"), _ => Some{"atlas"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "pin_a"), Bool.or(String.eq(name, "pin_b"), Bool.or(String.eq(name, "bridge"), Bool.or(String.eq(name, "use_mod"), String.eq(name, "check_this"))))), _ => Some{"module"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "set_pins"), String.eq(name, "send_to_prover")), _ => Some{"connections"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(name, "use_import"), Bool.or(String.eq(name, "add_decl"), Bool.or(String.eq(name, "set_goal"), Bool.or(String.eq(name, "prove"), Bool.or(String.eq(name, "undo"), Bool.or(String.eq(name, "clear_buf"), Bool.or(String.eq(name, "synth_n"), Bool.or(String.eq(name, "check_snippet"), Bool.or(String.eq(name, "check_file"), String.eq(name, "audit_kernel")))))))))), _ => Some{"prover"}, _ =>
  None{}))))))))))))

def vim_bind_positional(+name: String, +flags: Map<&2, String>, +pos: List<&2, String>) -> Map<&2, String>:
  if_b(Map<&2, String>, Bool.or(String.eq(name, "kick"), String.eq(name, "probe")), _ => set_if_nonempty(flags, "shell", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "reset"), _ => set_if_nonempty(set_if_nonempty(set_if_nonempty(flags, "x", list_nth_str(pos, 0n)), "y", list_nth_str(pos, 1n)), "z", list_nth_str(pos, 2n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "load"), _ => set_if_nonempty(flags, "name", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "couple"), _ => set_if_nonempty(set_if_nonempty(flags, "g1", list_nth_str(pos, 0n)), "g2", list_nth_str(pos, 1n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "step_cond"), _ => set_if_nonempty(flags, "cond", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "set_formula"), _ => set_if_nonempty(flags, "formula", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "set_poset"), _ => set_if_nonempty(flags, "poset", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "set_tower"), _ => set_if_nonempty(flags, "tower", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "zoom"), _ => set_if_nonempty(flags, "shift", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "challenge"), _ => set_if_nonempty(flags, "target", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "plaquette"), _ => set_if_nonempty(flags, "pair", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "pick"), _ => set_if_nonempty(flags, "index", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, Bool.or(String.eq(name, "pin_a"), Bool.or(String.eq(name, "pin_b"), Bool.or(String.eq(name, "use_mod"), Bool.or(String.eq(name, "check_this"), Bool.or(String.eq(name, "check_file"), String.eq(name, "open_module")))))),
    _ => set_if_nonempty(flags, "path", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, Bool.or(String.eq(name, "set_pins"), String.eq(name, "compare")),
    _ => set_if_nonempty(set_if_nonempty(flags, "a", list_nth_str(pos, 0n)), "b", list_nth_str(pos, 1n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "search"), _ => set_if_nonempty(flags, "q", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "bridges"), _ => set_if_nonempty(flags, "focus", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "use_import"), _ => set_if_nonempty(flags, "module", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "add_decl"), _ => set_if_nonempty(flags, "decl", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "set_goal"), _ => set_if_nonempty(flags, "goal", list_nth_str(pos, 0n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "synth_n"), _ => set_if_nonempty(set_if_nonempty(flags, "name", list_nth_str(pos, 0n)), "source", list_nth_str(pos, 1n)), _ =>
  if_b(Map<&2, String>, String.eq(name, "check_snippet"), _ => set_if_nonempty(set_if_nonempty(flags, "name", list_nth_str(pos, 0n)), "code", list_nth_str(pos, 1n)),
    _ => flags)))))))))))))))))))))

def print_rendered_bundle(+origin: String, out: ST.WorldState & ST.PageBundle) -> IO(Unit):
  (_st, bundle) = out
  IO.print(HT.render_vim_text(origin, ST.PageBundle.page(bundle)))

def print_vim_open(+origin: String, +st: ST.WorldState, r: HT.Route, +qmap: Map<&2, String>) -> IO(Unit):
  match r:
    case HT.RouteUnknown{raw}:
      IO.print("ERROR: Unknown URI '" ++ raw ++ "'")
    case other:
      IO.bind(ST.WorldState & ST.PageBundle, Unit,
        eval_get_world(origin, st, other, qmap),
        out => print_rendered_bundle(origin, out))

def print_vim_reply_on(+origin: String, st2: ST.WorldState, reply: HT.ActionReply) -> IO(Unit):
  match reply:
    case HT.RedirectTo{+path}:
      print_vim_open(origin, st2, HT.parse_route(path), HT.parse_route_query(path))
    case HT.ActionError{msg}:
      IO.print("ERROR: " ++ msg)

def print_vim_action_reply(+origin: String, out: ST.WorldState & HT.ActionReply) -> IO(Unit):
  (st2, reply) = out
  print_vim_reply_on(origin, st2, reply)

def run_vim_mutation_on(
  +origin: String,
  +st: ST.WorldState,
  +name: String,
  +args: Map<&2, String>,
  mw: Maybe<&2, String>
) -> IO(Unit):
  match mw:
    case None{}:
      IO.print("ERROR: Unknown Vim command ':" ++ name ++ "'")
    case Some{world}:
      IO.bind(ST.WorldState & HT.ActionReply, Unit,
        Views.exec_atlas_module_conn_prover_action(st, world, name, args),
        out => print_vim_action_reply(origin, out))

def run_vim_action(+origin: String, +st: ST.WorldState, +name: String, raw_args: List<&2, String>) -> IO(Unit):
  HT.with_pair(Map<&2, String>, List<&2, String>, IO(Unit), HT.parse_vim_flags(raw_args),
    flags => pos =>
      +args = vim_bind_positional(name, flags, pos)
      if_b(IO(Unit), String.eq(name, "search"), _ => print_vim_open(origin, st, HT.RouteAtlas{}, args), _ =>
      if_b(IO(Unit), String.eq(name, "open_module"), _ => print_vim_open(origin, st, HT.RouteModule{}, args), _ =>
      if_b(IO(Unit), Bool.or(String.eq(name, "compare"), String.eq(name, "bridges")), _ => print_vim_open(origin, st, HT.RouteConnections{}, args),
        _ => run_vim_mutation_on(origin, st, name, args, vim_mutation_world(name))))))

def run_vim_cmd_on(+origin: String, +st: ST.WorldState, cmd: HT.VimCmd) -> IO(Unit):
  match cmd:
    case HT.CmdEmpty{}:
      print_vim_open(origin, st, HT.RouteHome{}, Map.new(&2, String))
    case HT.CmdOpen{+uri}:
      print_vim_open(origin, st, HT.parse_route(uri), HT.parse_route_query(uri))
    case HT.CmdAction{+name, raw_args}:
      run_vim_action(origin, st, name, raw_args)

def run_vim_cmd(+cmd_str: String) -> IO(Unit):
  run_vim_cmd_on(default_vim_origin(), ST.initial_world_state(), HT.parse_vim_cmd(cmd_str))

def join_cli_args(xs: List<String>) -> String:
  match xs:
    case Nil{}: ""
    case Con{h, Nil{}}: h
    case Con{h, t}: h ++ " " ++ join_cli_args(t)

def run_serve_with_port(mport: Maybe<&2, U32>, mdepth: Maybe<&2, Nat>) -> IO(Unit):
  match mport mdepth:
    case Some{+port} Some{+depth}:
      do IO<Unit>:
        IO.print_err("Theory of N HyperTUI Studio listening on http://127.0.0.1:" ++ U32.show(port) ++ " (binary depth=" ++ Nat.show(depth) ++ ")")
        _final : ServerState <- Http.serve_port_state_bin(~ServerState, ~handle_http_req, port, depth, init_server_state(port))
        return Unit{}
    case None{} _:
      IO.die(Unit, 2, "invalid port number for --serve\n\n" ++ usage_text())
    case _ None{}:
      IO.die(Unit, 2, "invalid depth for --serve\n\n" ++ usage_text())

def dispatch_serve(rest: List<String>) -> IO(Unit):
  match rest:
    case Con{port_s, Nil{}}:
      run_serve_with_port(U32.read(port_s), Some{20n})
    case Con{port_s, Con{depth_s, Nil{}}}:
      run_serve_with_port(U32.read(port_s), Nat.read(depth_s))
    case _:
      IO.die(Unit, 2, "expected --serve <port> [depth]\n\n" ++ usage_text())

type CliFlag is Data:
  FlagServe{}
  FlagVim{}
  FlagHelp{}
  FlagOther{raw: String}

def classify_cli_flag(+flag: String) -> CliFlag:
  if_b(CliFlag, String.eq(flag, "--serve"), _ => FlagServe{}, _ =>
  if_b(CliFlag, String.eq(flag, "--vim"), _ => FlagVim{}, _ =>
  if_b(CliFlag, Bool.or(String.eq(flag, "--help"), String.eq(flag, "-h")), _ => FlagHelp{}, _ => FlagOther{flag})))

def dispatch_flag(fl: CliFlag, rest: List<String>) -> IO(Unit):
  match fl:
    case FlagServe{}: dispatch_serve(rest)
    case FlagVim{}: run_vim_cmd(join_cli_args(rest))
    case FlagHelp{}: IO.print(usage_text())
    case FlagOther{raw}: IO.die(Unit, 2, "unknown option '" ++ raw ++ "'\n\n" ++ usage_text())

def print_home_and_usage(out: ST.WorldState & ST.PageBundle) -> IO(Unit):
  (_st, bundle) = out
  IO.print(HT.render_vim_text(default_vim_origin(), ST.PageBundle.page(bundle)) ++ "\n\n" ++ usage_text())

def dispatch_args(args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.bind(ST.WorldState & ST.PageBundle, Unit,
        eval_get_world(default_vim_origin(), ST.initial_world_state(), HT.RouteHome{}, Map.new(&2, String)),
        print_home_and_usage)
    case Con{flag, rest}:
      dispatch_flag(classify_cli_flag(flag), rest)

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), dispatch_args)

# ----------------------------------------------------------------------------
# 7. Zero-Postulate Kernel `{==}` Self-Verification Theorems
# ----------------------------------------------------------------------------

def proof_all_atlas_prover_controls_valid() ->
  B.PAnd<&2, &2, {HT.validate_control_list(Views.atlas_controls()) == True{} : Bool},
  B.PAnd<&2, &2, {HT.validate_control_list(Views.module_controls()) == True{} : Bool},
  B.PAnd<&2, &2, {HT.validate_control_list(Views.connections_controls()) == True{} : Bool},
                 {HT.validate_control_list(Views.prover_controls()) == True{} : Bool}>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def proof_server_origin_and_lookup() ->
  B.PAnd<&2, &2, {ServerState.default_origin(init_server_state(7777)) == "http://127.0.0.1:7777" : String},
  B.PAnd<&2, &2, {Maybe.is_some(&2, HT.ControlSpec, Views.lookup_all_control_spec("prover", "audit_kernel")) == True{} : Bool},
  B.PAnd<&2, &2, {Maybe.is_some(&2, HT.ControlSpec, Views.lookup_all_control_spec("atlas", "pick")) == True{} : Bool},
                 {Maybe.is_some(&2, HT.ControlSpec, Views.lookup_all_control_spec("foundation", "step_cond")) == True{} : Bool}>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}
