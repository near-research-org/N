import Base
import ../kernel/rationals.bend as B
import ./protocol.bend as HT
import ./visuals.bend as Vis
import ./atlas.bend as Atlas
import ./prover.bend as Prover
import ./state.bend as ST

# ============================================================================
# Theory of N (`ToN`) — HyperTUI Atlas, Module Inspector, Cross-Category
# Connection Graph & Stateful Modal Prover Worlds (`hypertui/views.bend`)
#
# Built strictly in pure constructive zero-postulate Bend 2 with mandatory
# structural termination:
#   1. `/atlas`       — Live repo category atlas, layer stats, tiered search
#                       (1..15) with clickable `/module` links & layer-banded SVG
#   2. `/module`      — Module inspector with import snippet, concepts, top 40
#                       declarations, top 5 unbridged peers & ego-graph SVG
#   3. `/connections` — Exact pair comparison (`compare_modules`, composable
#                       `BridgeArrow`s) & global unbridged discovery graph SVG
#   4. `/prover`      — Stateful modal `.n` proof buffer (`use_import`,
#                       `add_decl`, `set_goal`, `prove`, `undo`, `clear_buf`),
#                       matched repo theorem hints, one-shot `.n`/Bend verifiers
#                       & live `kernel/ToN.bend` kernel audit
#   5. Compile-time `{==}` self-checks proving every control list satisfies
#      `HT.validate_control_list == True{}`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Core Control-Flow, String & List Helpers
# ----------------------------------------------------------------------------

def if_b(-R: Type, cond: Bool, on_t: Unit -> R, on_f: Unit -> R) -> R:
  match cond:
    case True{}: on_t(Unit{})
    case False{}: on_f(Unit{})

def trunc_str_go(s: String, rem: Nat, acc: String) -> String:
  match s rem:
    case SNil{} _: String.reverse(acc)
    case SCon{_, _} 0n: String.reverse(acc) ++ "..."
    case SCon{c, rest} 1n+k: trunc_str_go(rest, k, SCon{c, acc})

def trunc_str(s: String, lim: Nat) -> String:
  trunc_str_go(s, lim, SNil{})

def replace_slash_dot(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{+c, rest}:
      +out = if_b(Char, Char.is_eq(c, '/'), _ => '.', _ => c)
      SCon{out, replace_slash_dot(rest)}

def drop_last_str(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: Nil{}
    case Con{_, Nil{}}: Nil{}
    case Con{h, t}: Con{h, drop_last_str(t)}

def append_unique_str(+xs: List<&2, String>, +v: String) -> List<&2, String>:
  if_b(List<&2, String>, Atlas.str_in_list(v, xs),
    _ => xs,
    _ => List.append(&2, String, xs, [v]))

def format_bullet_list(xs: List<&2, String>, +empty_msg: String) -> String:
  match xs:
    case Nil{}: "  " ++ empty_msg
    case Con{h, t}: "  - `" ++ String.join(Con{h, t}, "`\n  - `") ++ "`"

def format_inline_code_list(xs: List<&2, String>, +empty_msg: String) -> String:
  match xs:
    case Nil{}: empty_msg
    case Con{h, t}: "`" ++ String.join(Con{h, t}, "`, `") ++ "`"

def format_numbered_lines_go(xs: List<&2, String>, +idx: U32) -> List<&2, String>:
  match xs:
    case Nil{}: Nil{}
    case Con{h, t}: Con{"  " ++ U32.show(idx) ++ ". `" ++ h ++ "`", format_numbered_lines_go(t, U32.inc(idx))}

def format_numbered_lines(xs: List<&2, String>, +empty_msg: String) -> String:
  match xs:
    case Nil{}: "  " ++ empty_msg
    case Con{h, t}: String.join(format_numbered_lines_go(Con{h, t}, 1), "\n")

def parse_bool_str(+raw: String, +fallback: Bool) -> Bool:
  +lo = String.to_lower(String.trim(raw))
  if_b(Bool, Bool.or(String.eq(lo, "true"), Bool.or(String.eq(lo, "1"), String.eq(lo, "yes"))),
    _ => True{},
    _ => if_b(Bool, Bool.or(String.eq(lo, "false"), Bool.or(String.eq(lo, "0"), String.eq(lo, "no"))),
      _ => False{},
      _ => fallback))

# O(1)-stack direct self-tail-recursive line splitter & `.bend` scanner so
# large 400KB+ repo modules (`stdlib/determinants.bend`, `hypertui/engine.bend`)
# never trigger `Base.String.split` machine-stack overflow on macOS 8MB stacks.
type LineSplitAcc is Data:
  LineSplitAcc{cur: String, lines: List<&2, String>}

def split_lines_step(+c: Char, acc: LineSplitAcc) -> LineSplitAcc:
  LineSplitAcc{+cur, +lines} = acc
  if_b(LineSplitAcc, Char.is_eq(c, '\n'),
    _ => LineSplitAcc{SNil{}, Con{String.reverse(cur), lines}},
    _ => LineSplitAcc{SCon{c, cur}, lines})

def split_lines_fin(acc: LineSplitAcc) -> List<&2, String>:
  LineSplitAcc{cur, lines} = acc
  List.reverse(&2, String, Con{String.reverse(cur), lines})

def split_lines_go(s: String, acc: LineSplitAcc) -> List<&2, String>:
  match s:
    case SNil{}: split_lines_fin(acc)
    case SCon{c, rest}: split_lines_go(rest, split_lines_step(c, acc))

def split_lines_tr(s: String) -> List<&2, String>:
  split_lines_go(s, LineSplitAcc{SNil{}, Nil{}})

type ParseLineAcc is Data:
  ParseLineAcc{line_no: U32, imps: List<&2, String>, decls: List<&2, Atlas.DeclInfo>}

def parse_line_step(+mod_path: String, +raw: String, +rest: List<&2, String>, acc: ParseLineAcc) -> ParseLineAcc:
  ParseLineAcc{+line_no, +imps, +decls} = acc
  +is_trailing_nl = Bool.and(List.is_empty(&2, String, rest),
    Bool.and(String.is_empty(String.trim(raw)), U32.is_gt(line_no, 1)))
  if_b(ParseLineAcc, is_trailing_nl,
    _ => ParseLineAcc{line_no, imps, decls},
    _ =>
      +next_ln = U32.inc(line_no)
      if_b(ParseLineAcc, String.starts_with(raw, "import "),
        _ =>
          +target = Atlas.parse_import_target(mod_path, raw)
          +next_imps = if_b(List<&2, String>, String.is_empty(target), _ => imps, _ => Con{target, imps})
          ParseLineAcc{next_ln, next_imps, decls},
        _ => if_b(ParseLineAcc, String.starts_with(raw, "type "),
          _ =>
            +trimmed = Atlas.strip_inline_comment(raw)
            +name = Atlas.take_decl_name(String.drop(trimmed, 5n))
            +next_decls = if_b(List<&2, Atlas.DeclInfo>, String.is_empty(name),
              _ => decls, _ => Con{Atlas.DeclInfo{Atlas.DeclType{}, name, line_no, trimmed, ""}, decls})
            ParseLineAcc{next_ln, imps, next_decls},
          _ => if_b(ParseLineAcc, String.starts_with(raw, "def "),
            _ =>
              +head = Atlas.strip_inline_comment(raw)
              +name = Atlas.take_decl_name(String.drop(head, 4n))
              +next_decls = if_b(List<&2, Atlas.DeclInfo>, String.is_empty(name),
                _ => decls, _ => Con{Atlas.decl_of_sig_scan(name, line_no, Atlas.collect_def_header(rest, 8n, head)), decls})
              ParseLineAcc{next_ln, imps, next_decls},
            _ => ParseLineAcc{next_ln, imps, decls}))))

def parse_lines_fin(acc: ParseLineAcc) -> Atlas.ParseState:
  ParseLineAcc{line_no, imps, decls} = acc
  Atlas.ParseState{Atlas.u32_sat_dec(line_no), Atlas.str_dedup(List.reverse(&2, String, imps)), List.reverse(&2, Atlas.DeclInfo, decls)}

def parse_lines_loop(+mod_path: String, ls: List<&2, String>, acc: ParseLineAcc) -> Atlas.ParseState:
  match ls:
    case Nil{}: parse_lines_fin(acc)
    case Con{raw, +rest}: parse_lines_loop(mod_path, rest, parse_line_step(mod_path, raw, rest, acc))

def parse_bend_module_tr(+path: String, +src: String) -> Atlas.ModuleInfo:
  +clean = Atlas.strip_dot_slash(String.trim(path))
  if_b(Atlas.ModuleInfo, String.is_empty(src),
    _ => Atlas.ModuleInfo{clean, Atlas.stem_of_path(clean), Atlas.layer_of_path(clean), 0, Nil{}, Nil{}, Nil{}},
    _ => Atlas.module_of_parse_state(clean, parse_lines_loop(clean, split_lines_tr(src), ParseLineAcc{1, Nil{}, Nil{}})))

def parse_maybe_mod_tr(+rel_path: String, mb: Maybe<&2, String>) -> IO(Maybe<&2, Atlas.ModuleInfo>):
  match mb:
    case None{}: IO.pure(Maybe<&2, Atlas.ModuleInfo>, None{})
    case Some{src}: IO.pure(Maybe<&2, Atlas.ModuleInfo>, Some{parse_bend_module_tr(rel_path, src)})

def scan_file_tr(+repo_root: String, +rel_path: String) -> IO(Maybe<&2, Atlas.ModuleInfo>):
  IO.bind(Maybe<&2, String>, Maybe<&2, Atlas.ModuleInfo>,
    Atlas.read_file_opt(Atlas.join_root(repo_root, rel_path)),
    mb => parse_maybe_mod_tr(rel_path, mb))

def scan_paths_tr(+repo_root: String, paths: List<&2, String>, acc: List<&2, Atlas.ModuleInfo>) -> IO(List<&2, Atlas.ModuleInfo>):
  match paths:
    case Nil{}: IO.pure(List<&2, Atlas.ModuleInfo>, List.reverse(&2, Atlas.ModuleInfo, acc))
    case Con{p, rest}:
      IO.bind(Maybe<&2, Atlas.ModuleInfo>, List<&2, Atlas.ModuleInfo>, scan_file_tr(repo_root, p),
        mb => scan_paths_tr(repo_root, rest, Atlas.prepend_maybe_mod(mb, acc)))

def normalize_path_list_tr(+root_pfx: String, stdout: String) -> List<&2, String>:
  Atlas.str_dedup(List.sort(~String, ~String.is_le, Atlas.filter_bend_paths(root_pfx, split_lines_tr(stdout))))

def on_find_tr(+root: String, +pfx: String, res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(List<&2, Atlas.ModuleInfo>):
  match res:
    case Fail{_}: IO.pure(List<&2, Atlas.ModuleInfo>, Nil{})
    case Done{(_, (out_s, _))}: scan_paths_tr(root, normalize_path_list_tr(pfx, out_s), Nil{})

def scan_repo_via_find_tr(+root: String) -> IO(List<&2, Atlas.ModuleInfo>):
  +pfx = if_b(String, String.eq(root, "."), _ => "", _ => root ++ "/")
  IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, List<&2, Atlas.ModuleInfo>,
    Process.run("/usr/bin/find", Atlas.find_args_for(root), "", 65536, 5000),
    res => on_find_tr(root, pfx, res))

def on_git_tr(+root: String, res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(List<&2, Atlas.ModuleInfo>):
  match res:
    case Fail{_}: scan_repo_via_find_tr(root)
    case Done{(code, (out_s, _))}:
      +paths = if_b(List<&2, String>, U32.is_zero(code), _ => normalize_path_list_tr("", out_s), _ => Nil{})
      if_b(IO(List<&2, Atlas.ModuleInfo>), List.is_empty(&2, String, paths),
        _ => scan_repo_via_find_tr(root),
        _ => scan_paths_tr(root, paths, Nil{}))

def scan_repo_atlas_live(repo_root: String) -> IO(List<&2, Atlas.ModuleInfo>):
  +trimmed = Atlas.strip_trailing_slash(String.trim(repo_root))
  +root = if_b(String, String.is_empty(trimmed), _ => ".", _ => trimmed)
  IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, List<&2, Atlas.ModuleInfo>,
    Process.run("/usr/bin/git", Atlas.git_ls_args_for(root), "", 65536, 5000),
    res => on_git_tr(root, res))

# Normalizes a Bend file path or dotted name into a valid `.n` import target.
def bend_path_to_n_module(+raw: String) -> String:
  +clean = Atlas.strip_bend_ext(Atlas.strip_dot_slash(String.trim(raw)))
  +lo = String.to_lower(clean)
  if_b(String, String.eq(lo, "kernel/rationals"), _ => "Kernel.Base", _ =>
  if_b(String, String.eq(lo, "kernel/polynomials"), _ => "Kernel.Ring", _ =>
  if_b(String, String.eq(lo, "kernel/naturals"), _ => "Kernel.Naturals", _ =>
  if_b(String, String.eq(lo, "kernel/scales"), _ => "Kernel.Scales", _ =>
  if_b(String, String.eq(lo, "kernel/rg_fixed_point"), _ => "Kernel.RG", _ =>
  if_b(String, String.eq(lo, "kernel/topos_core"), _ => "Kernel.ToposCore", _ =>
  if_b(String, String.eq(lo, "kernel/full_topos"), _ => "Kernel.Topos", _ =>
  if_b(String, String.eq(lo, "kernel/syntactic_forcing"), _ => "Kernel.Forcing", _ =>
  if_b(String, String.eq(lo, "kernel/russell_boundary"), _ => "Kernel.Russell", _ =>
  if_b(String, String.eq(lo, "kernel/omega_completeness"), _ => "Kernel.OmegaCompleteness", _ =>
  if_b(String, String.eq(lo, "kernel/omega_maximality"), _ => "Kernel.OmegaMax", _ =>
  if_b(String, String.eq(lo, "kernel/hurwitz_omega"), _ => "Kernel.HurwitzOmega", _ =>
  if_b(String, String.eq(lo, "kernel/primes"), _ => "Kernel.Primes", _ =>
  if_b(String, String.eq(lo, "kernel/equidynamics"), _ => "Kernel.EquiCat", _ =>
  if_b(String, String.eq(lo, "kernel/ton"), _ => "Kernel.All", _ =>
  if_b(String, String.eq(lo, "stdlib/product_forcing"), _ => "Stdlib.ProductForcing", _ =>
  if_b(String, String.eq(lo, "stdlib/woodin_omega_logic"), _ => "Stdlib.WoodinOmega", _ =>
  if_b(String, String.eq(lo, "stdlib/shoenfield_absoluteness"), _ => "Stdlib.Shoenfield", _ =>
  if_b(String, String.eq(lo, "stdlib/scale_reflection"), _ => "Stdlib.ScaleReflection", _ =>
  if_b(String, String.eq(lo, "stdlib/entropy"), _ => "Kernel.Entropy", _ =>
  if_b(String, String.eq(lo, "stdlib/wallets"), _ => "Kernel.Wallet", _ =>
  if_b(String, String.eq(lo, "stdlib/gauge"), _ => "Kernel.Gauge", _ =>
  if_b(String, String.eq(lo, "stdlib/time"), _ => "Kernel.Time", _ =>
  if_b(String, String.eq(lo, "stdlib/compass"), _ => "Kernel.Compass", _ =>
    replace_slash_dot(clean)))))))))))))))))))))))))

# ----------------------------------------------------------------------------
# 2. Validated HyperTUI v1 Control Lists (Atlas, Module, Connections, Prover)
# ----------------------------------------------------------------------------

def atlas_controls() -> List<&2, HT.ControlSpec>:
  [
    HT.query_control("search", "Search Theory of N modules and declarations by keyword or layer", "/atlas",
      [HT.field_spec("q", "string", "Search query (symbol, type, or path substring)", False{}),
       HT.field_enum("layer", "string", "Layer filter", False{}, ["all", "kernel", "stdlib", "ToE", "riemann", "hypertui"])]),
    HT.query_control("open_module", "Inspect a module by exact path or stem (e.g. scale_reflection)", "/module",
      [HT.field_spec("path", "string", "Module path or stem (e.g. scale_reflection, kernel/ToN.bend)", True{})]),
    HT.mutation_control("pick", "Select numbered search result #index (1..15) and open /module", "/action/atlas/pick",
      [HT.field_spec("index", "integer", "1-based result index from the current /atlas list", True{})])
  ]

def module_controls() -> List<&2, HT.ControlSpec>:
  [
    HT.mutation_control("pin_a", "Pin module as Connection Slot A (defaults to current module)", "/action/module/pin_a",
      [HT.field_spec("path", "string", "Optional module path or stem", False{})]),
    HT.mutation_control("pin_b", "Pin module as Connection Slot B (defaults to current module)", "/action/module/pin_b",
      [HT.field_spec("path", "string", "Optional module path or stem", False{})]),
    HT.mutation_control("bridge", "Jump to /connections to explore bridges for pinned/selected modules", "/action/module/bridge", Nil{}),
    HT.mutation_control("use_mod", "Add module import to the /prover buffer and switch to /prover", "/action/module/use_mod",
      [HT.field_spec("path", "string", "Optional module path or stem", False{})]),
    HT.mutation_control("check_this", "Run live bend --check-only & purity audit on this module", "/action/module/check_this",
      [HT.field_spec("path", "string", "Optional module path or stem", False{})])
  ]

def connections_controls() -> List<&2, HT.ControlSpec>:
  [
    HT.query_control("compare", "Compare two modules for shared imports, concepts, and composable bridge arrows", "/connections",
      [HT.field_spec("a", "string", "First module path or stem", True{}),
       HT.field_spec("b", "string", "Second module path or stem", True{})]),
    HT.query_control("bridges", "Discover top cross-category bridge pairs (optionally focused on one module)", "/connections",
      [HT.field_spec("focus", "string", "Optional focus module path or stem", False{}),
       HT.field_spec("unbridged", "boolean", "Only show pairs without a direct import edge", False{})]),
    HT.mutation_control("set_pins", "Pin modules A and B in session state for comparison", "/action/connections/set_pins",
      [HT.field_spec("a", "string", "Module A path or stem", True{}),
       HT.field_spec("b", "string", "Module B path or stem", True{})]),
    HT.mutation_control("send_to_prover", "Send pinned modules A & B as imports into /prover buffer", "/action/connections/send_to_prover", Nil{})
  ]

def prover_controls() -> List<&2, HT.ControlSpec>:
  [
    HT.mutation_control("use_import", "Append a module import to the stateful .n proof buffer", "/action/prover/use_import",
      [HT.field_spec("module", "string", "Module name or path (e.g. Kernel.Forcing, scale_reflection)", True{})]),
    HT.mutation_control("add_decl", "Append a declaration line to the stateful .n proof buffer", "/action/prover/add_decl",
      [HT.field_spec("decl", "string", "One .n declaration (e.g. def sq(x : Q) : Q := x * x)", True{})]),
    HT.mutation_control("set_goal", "Set the target goal theorem/proposition in the .n proof buffer", "/action/prover/set_goal",
      [HT.field_spec("goal", "string", "Goal proposition or theorem line", True{})]),
    HT.mutation_control("prove", "Assemble active buffer into .n source, synthesize & verify in Bend 2", "/action/prover/prove", Nil{}),
    HT.mutation_control("undo", "Undo the last modal proof-buffer edit", "/action/prover/undo", Nil{}),
    HT.mutation_control("clear_buf", "Clear active proof buffer imports, decls, goal, and undo stack", "/action/prover/clear_buf", Nil{}),
    HT.mutation_control("synth_n", "One-shot multiline .n proof synthesis and Bend 2 verification", "/action/prover/synth_n",
      [HT.field_spec("name", "string", "Certificate name", True{}),
       HT.field_spec("source", "string", "Complete .n module source", True{})]),
    HT.mutation_control("check_snippet", "Verify a Bend 2 code snippet with purity audit & bend --check-only", "/action/prover/check_snippet",
      [HT.field_spec("name", "string", "Snippet certificate name", True{}),
       HT.field_spec("code", "string", "Bend 2 source code", True{})]),
    HT.mutation_control("check_file", "Verify any existing repository .bend file with purity audit", "/action/prover/check_file",
      [HT.field_spec("path", "string", "Repo .bend path or module stem", True{})]),
    HT.mutation_control("audit_kernel", "Run live zero-postulate verification on kernel/ToN.bend", "/action/prover/audit_kernel", Nil{})
  ]

def controls_for_new_world(+world: String) -> List<&2, HT.ControlSpec>:
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "atlas"), _ => atlas_controls(), _ =>
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "module"), _ => module_controls(), _ =>
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "connections"), _ => connections_controls(), _ =>
  if_b(List<&2, HT.ControlSpec>, String.eq(world, "prover"), _ => prover_controls(), _ => Nil{}))))

def lookup_all_control_spec(+world: String, +name: String) -> Maybe<&2, HT.ControlSpec>:
  HT.when_maybe(HT.ControlSpec, Maybe<&2, HT.ControlSpec>, ST.lookup_control_spec(world, name),
    _u => HT.find_control_in_list(controls_for_new_world(world), name),
    spec => Some{spec})

# ----------------------------------------------------------------------------
# 3. Graph Layout Builders for `Vis.render_connections_svg`
# ----------------------------------------------------------------------------

type PtXY is Data:
  PtXY{x: U32, y: U32}

def lookup_node_xy(nodes: List<&2, Vis.ConnNode>, +id: String) -> Maybe<&2, PtXY>:
  match nodes:
    case Nil{}: None{}
    case Con{Vis.ConnNode{+nid, _, _, +x, +y, _}, rest}:
      if_b(Maybe<&2, PtXY>, String.eq(nid, id), _ => Some{PtXY{x, y}}, _ => lookup_node_xy(rest, id))

def import_edges_for_mod_on(
  p1: Maybe<&2, PtXY>,
  p2: Maybe<&2, PtXY>,
  next_hit: Unit -> List<&2, Vis.ConnEdge>,
  next_miss: Unit -> List<&2, Vis.ConnEdge>
) -> List<&2, Vis.ConnEdge>:
  match p1 p2:
    case Some{PtXY{x1, y1}} Some{PtXY{x2, y2}}:
      Con{Vis.ConnEdge{x1, y1, x2, y2, "import", ""}, next_hit(Unit{})}
    case _ _:
      next_miss(Unit{})

def import_edges_for_mod(+m: Atlas.ModuleInfo, imps: List<&2, String>, +nodes: List<&2, Vis.ConnNode>, rem: Nat) -> List<&2, Vis.ConnEdge>:
  match imps rem:
    case Nil{} _: Nil{}
    case _ 0n: Nil{}
    case Con{+imp, +rest} Succ{+r}:
      +src = Atlas.ModuleInfo.path(m)
      if_b(List<&2, Vis.ConnEdge>, String.eq(src, imp),
        _ => import_edges_for_mod(m, rest, nodes, Succ{r}),
        _ => import_edges_for_mod_on(lookup_node_xy(nodes, src), lookup_node_xy(nodes, imp),
          _u => import_edges_for_mod(m, rest, nodes, r),
          _u => import_edges_for_mod(m, rest, nodes, Succ{r})))

def build_import_edges_between(mods: List<&2, Atlas.ModuleInfo>, +nodes: List<&2, Vis.ConnNode>, rem: Nat) -> List<&2, Vis.ConnEdge>:
  match mods rem:
    case Nil{} _: Nil{}
    case _ 0n: Nil{}
    case Con{+m, +rest} 1n+r:
      +es = import_edges_for_mod(m, Atlas.ModuleInfo.imports(m), nodes, 3n)
      List.append(&2, Vis.ConnEdge, es, build_import_edges_between(rest, nodes, r))

def filter_mods_by_layer(mods: List<&2, Atlas.ModuleInfo>, +layer: String) -> List<&2, Atlas.ModuleInfo>:
  match mods:
    case Nil{}: Nil{}
    case Con{+m, +rest}:
      if_b(List<&2, Atlas.ModuleInfo>, Atlas.layer_filter_ok(Atlas.ModuleInfo.layer(m), layer),
        _ => Con{m, filter_mods_by_layer(rest, layer)},
        _ => filter_mods_by_layer(rest, layer))

def filter_mods_exact_layer(mods: List<&2, Atlas.ModuleInfo>, +layer: String) -> List<&2, Atlas.ModuleInfo>:
  match mods:
    case Nil{}: Nil{}
    case Con{+m, +rest}:
      if_b(List<&2, Atlas.ModuleInfo>, String.eq(Atlas.ModuleInfo.layer(m), layer),
        _ => Con{m, filter_mods_exact_layer(rest, layer)},
        _ => filter_mods_exact_layer(rest, layer))

def hit_paths_of(hits: List<&2, Atlas.SymbolHit>) -> List<&2, String>:
  match hits:
    case Nil{}: Nil{}
    case Con{Atlas.SymbolHit{p, _, _}, rest}: append_unique_str(hit_paths_of(rest), p)

def slot_x_4(+slot: U32) -> U32:
  if_b(U32, U32.is_eq(slot, 0), _ => 148, _ =>
  if_b(U32, U32.is_eq(slot, 1), _ => 368, _ =>
  if_b(U32, U32.is_eq(slot, 2), _ => 588, _ => 808)))

def prioritize_hits_go(mods: List<&2, Atlas.ModuleInfo>, +hi_paths: List<&2, String>, +yes: List<&2, Atlas.ModuleInfo>, +no: List<&2, Atlas.ModuleInfo>) -> List<&2, Atlas.ModuleInfo>:
  match mods:
    case Nil{}: List.append(&2, Atlas.ModuleInfo, List.reverse(&2, Atlas.ModuleInfo, yes), List.reverse(&2, Atlas.ModuleInfo, no))
    case Con{+m, +rest}:
      if_b(List<&2, Atlas.ModuleInfo>, Atlas.str_in_list(Atlas.ModuleInfo.path(m), hi_paths),
        _ => prioritize_hits_go(rest, hi_paths, Con{m, yes}, no),
        _ => prioritize_hits_go(rest, hi_paths, yes, Con{m, no}))

def layout_row_nodes(ms: List<&2, Atlas.ModuleInfo>, +y: U32, +slot: U32, +hi_paths: List<&2, String>) -> List<&2, Vis.ConnNode>:
  match ms:
    case Nil{}: Nil{}
    case Con{+m, +rest}:
      if_b(List<&2, Vis.ConnNode>, U32.is_ge(slot, 4),
        _ => Nil{},
        _ =>
          +p = Atlas.ModuleInfo.path(m)
          +lbl = trunc_str(Atlas.ModuleInfo.stem(m), 15n)
          +hi = Atlas.str_in_list(p, hi_paths)
          Con{Vis.ConnNode{p, lbl, Atlas.ModuleInfo.layer(m), slot_x_4(slot), y, hi},
              layout_row_nodes(rest, y, U32.inc(slot), hi_paths)})

def atlas_layer_nodes(+mods: List<&2, Atlas.ModuleInfo>, +layer_filter: String, +hi_paths: List<&2, String>) -> List<&2, Vis.ConnNode>:
  +k_ms = List.take(&2, Atlas.ModuleInfo, prioritize_hits_go(filter_mods_exact_layer(mods, "kernel"), hi_paths, Nil{}, Nil{}), 4n)
  +s_ms = List.take(&2, Atlas.ModuleInfo, prioritize_hits_go(filter_mods_exact_layer(mods, "stdlib"), hi_paths, Nil{}, Nil{}), 4n)
  +t_ms = List.take(&2, Atlas.ModuleInfo, prioritize_hits_go(filter_mods_exact_layer(mods, "ToE"), hi_paths, Nil{}, Nil{}), 4n)
  +r_ms = List.take(&2, Atlas.ModuleInfo, prioritize_hits_go(filter_mods_exact_layer(mods, "riemann"), hi_paths, Nil{}, Nil{}), 4n)
  +h_ms = List.take(&2, Atlas.ModuleInfo, prioritize_hits_go(filter_mods_exact_layer(mods, "hypertui"), hi_paths, Nil{}, Nil{}), 4n)
  +fl = String.to_lower(String.trim(layer_filter))
  +r0 = if_b(List<&2, Vis.ConnNode>, Atlas.layer_filter_ok("kernel", fl), _ => layout_row_nodes(k_ms, 138, 0, hi_paths), _ => Nil{})
  +r1 = if_b(List<&2, Vis.ConnNode>, Atlas.layer_filter_ok("stdlib", fl), _ => layout_row_nodes(s_ms, 214, 0, hi_paths), _ => Nil{})
  +r2 = if_b(List<&2, Vis.ConnNode>, Atlas.layer_filter_ok("ToE", fl), _ => layout_row_nodes(t_ms, 290, 0, hi_paths), _ => Nil{})
  +r3 = if_b(List<&2, Vis.ConnNode>, Atlas.layer_filter_ok("riemann", fl), _ => layout_row_nodes(r_ms, 366, 0, hi_paths), _ => Nil{})
  +r4 = if_b(List<&2, Vis.ConnNode>, Atlas.layer_filter_ok("hypertui", fl), _ => layout_row_nodes(h_ms, 442, 0, hi_paths), _ => Nil{})
  List.append(&2, Vis.ConnNode, r0,
    List.append(&2, Vis.ConnNode, r1,
      List.append(&2, Vis.ConnNode, r2,
        List.append(&2, Vis.ConnNode, r3, r4))))

# ----------------------------------------------------------------------------
# 4. World 1: Category Atlas (`/atlas`)
# ----------------------------------------------------------------------------

def first_decl_summary(ds: List<&2, Atlas.DeclInfo>) -> String:
  match ds:
    case Nil{}: "(no declarations)"
    case Con{Atlas.DeclInfo{kind, _, ln, +sig, +ret}, _}:
      +rtxt = if_b(String, String.is_empty(ret), _ => "", _ => " -> `" ++ trunc_str(ret, 36n) ++ "`")
      "L" ++ U32.show(ln) ++ " " ++ Atlas.DeclKind.show(kind) ++ " `" ++ trunc_str(sig, 64n) ++ "`" ++ rtxt

def format_atlas_mod_rows(+origin: String, ms: List<&2, Atlas.ModuleInfo>, +idx: U32) -> List<&2, String>:
  match ms:
    case Nil{}: Nil{}
    case Con{Atlas.ModuleInfo{+p, +stem, +ly, +ln, _, +ds, _}, rest}:
      +base = HT.strip_origin_slash(origin)
      +row = U32.show(idx) ++ ". **`" ++ p ++ ":1`** (`" ++ ly ++ "`, " ++ U32.show(ln) ++ "L, "
        ++ Nat.show(List.length(&2, Atlas.DeclInfo, ds)) ++ " decls) — "
        ++ first_decl_summary(ds) ++ " · [Inspect " ++ stem ++ "](" ++ base ++ "/module?path=" ++ p ++ ")"
      Con{row, format_atlas_mod_rows(origin, rest, U32.inc(idx))}

def format_atlas_hit_rows(+origin: String, hits: List<&2, Atlas.SymbolHit>, +idx: U32) -> List<&2, String>:
  match hits:
    case Nil{}: Nil{}
    case Con{Atlas.SymbolHit{+p, +ly, Atlas.DeclInfo{kind, _, +ln, +sig, +ret}}, rest}:
      +base = HT.strip_origin_slash(origin)
      +stem = Atlas.stem_of_path(p)
      +ret_part = if_b(String, String.is_empty(ret), _ => "", _ => " | ret: `" ++ trunc_str(ret, 44n) ++ "`")
      +row = U32.show(idx) ++ ". **`" ++ p ++ ":" ++ U32.show(ln) ++ "`** (`" ++ ly ++ "` " ++ Atlas.DeclKind.show(kind) ++ ") `"
        ++ trunc_str(sig, 76n) ++ "`" ++ ret_part
        ++ " · [Inspect " ++ stem ++ "](" ++ base ++ "/module?path=" ++ p ++ ")"
      Con{row, format_atlas_hit_rows(origin, rest, U32.inc(idx))}

def format_layer_stats_md(stats: Atlas.LayerStats) -> String:
  Atlas.LayerStats{k_n, s_n, t_n, r_n, n_n, h_n, _, tot_m, tot_d, tot_l} = stats
  "- **Corpus Totals:** `" ++ U32.show(tot_m) ++ "` modules · `" ++ U32.show(tot_d) ++ "` declarations · `" ++ U32.show(tot_l) ++ "` lines\n"
    ++ "- **Layers:** `kernel/`=" ++ U32.show(k_n) ++ " · `stdlib/`=" ++ U32.show(s_n) ++ " · `ToE/`=" ++ U32.show(t_n)
    ++ " · `riemann/`=" ++ U32.show(r_n) ++ " · `n/`=" ++ U32.show(n_n) ++ " · `hypertui/`=" ++ U32.show(h_n)

def render_atlas_bundle(+origin: String, +st: ST.WorldState, +mods: List<&2, Atlas.ModuleInfo>) -> ST.PageBundle:
  +q = String.trim(ST.WorldState.atlas_query(st))
  +ly_raw = String.trim(ST.WorldState.atlas_layer(st))
  +ly = if_b(String, String.is_empty(ly_raw), _ => "all", _ => ly_raw)
  +stats_md = format_layer_stats_md(Atlas.layer_counts(mods))
  +hits = if_b(List<&2, Atlas.SymbolHit>, String.is_empty(q), _ => Nil{}, _ => Atlas.search_atlas(mods, q, ly, 15))
  +top_mods = List.take(&2, Atlas.ModuleInfo, filter_mods_by_layer(mods, ly), 15n)
  +hi_paths = if_b(List<&2, String>, String.is_empty(q), _ => [ST.WorldState.selected_module(st)], _ => hit_paths_of(hits))
  +nodes = atlas_layer_nodes(mods, ly, hi_paths)
  +edges = build_import_edges_between(mods, nodes, 24n)
  +svg = Vis.render_connections_svg("Category Atlas", nodes, edges)
  +rows_md = if_b(String, String.is_empty(q),
    _ => if_b(String, List.is_empty(&2, Atlas.ModuleInfo, top_mods),
      _ => "_No modules match layer `" ++ ly ++ "`._",
      _ => String.join(format_atlas_mod_rows(origin, top_mods, 1), "\n")),
    _ => if_b(String, List.is_empty(&2, Atlas.SymbolHit, hits),
      _ => "_No declarations matched `" ++ q ++ "` in layer `" ++ ly ++ "`._",
      _ => String.join(format_atlas_hit_rows(origin, hits, 1), "\n")))
  +mode_hdr = if_b(String, String.is_empty(q),
    _ => "## Top Modules (`layer=" ++ ly ++ "`, showing up to 15 — use `:pick <1..15>`)",
    _ => "## Search Results for `" ++ q ++ "` (`layer=" ++ ly ++ "`, showing up to 15 — use `:pick <1..15>`)")
  +md = String.join([
    ST.nav_links_md(origin), "",
    ST.notice_prefix(ST.WorldState.last_notice(st)) ++ "# Category Atlas — Live Bend 2 Repository Map", "",
    stats_md,
    "- **Active Filter:** query=`" ++ if_b(String, String.is_empty(q), _ => "(none)", _ => q) ++ "` · layer=`" ++ ly ++ "`", "",
    mode_hdr,
    rows_md
  ], "\n")
  ST.PageBundle{HT.mk_page("/atlas", "Category Atlas — Live Repo Map", md, atlas_controls()), svg}

# ----------------------------------------------------------------------------
# 5. World 2: Module Inspector (`/module`)
# ----------------------------------------------------------------------------

def resolve_module_or_default(+mods: List<&2, Atlas.ModuleInfo>, +query: String) -> Maybe<&2, Atlas.ModuleInfo>:
  +q = String.trim(query)
  +first_try = if_b(Maybe<&2, Atlas.ModuleInfo>, String.is_empty(q),
    _ => Atlas.find_module(mods, "stdlib/scale_reflection.bend"),
    _ => Atlas.find_module(mods, q))
  HT.when_maybe(Atlas.ModuleInfo, Maybe<&2, Atlas.ModuleInfo>, first_try,
    _u => Atlas.find_module(mods, "stdlib/scale_reflection.bend"),
    m => Some{m})

def format_decl_rows(ds: List<&2, Atlas.DeclInfo>) -> List<&2, String>:
  match ds:
    case Nil{}: Nil{}
    case Con{Atlas.DeclInfo{kind, _, +ln, +sig, +ret}, rest}:
      +rtxt = if_b(String, String.is_empty(ret), _ => "", _ => "  `=> " ++ trunc_str(ret, 48n) ++ "`")
      Con{"  - `L" ++ U32.show(ln) ++ "` [" ++ Atlas.DeclKind.show(kind) ++ "] `" ++ trunc_str(sig, 88n) ++ "`" ++ rtxt, format_decl_rows(rest)}

def peer_path_of(+self_p: String, ov: Atlas.PairOverlap) -> String:
  Atlas.PairOverlap{+ma, +mb, _, _, _, _, _, _} = ov
  if_b(String, String.eq(ma, self_p), _ => mb, _ => ma)

def first_bridge_tag_go(ab: List<&2, Atlas.BridgeArrow>, ba: List<&2, Atlas.BridgeArrow>, sc: List<&2, String>) -> String:
  match ab ba sc:
    case Con{Atlas.BridgeArrow{_, _, via, _, _}, _} _ _: via
    case Nil{} Con{Atlas.BridgeArrow{_, _, via, _, _}, _} _: via
    case Nil{} Nil{} Con{c, _}: c
    case Nil{} Nil{} Nil{}: "bridge"

def first_bridge_tag(ov: Atlas.PairOverlap) -> String:
  Atlas.PairOverlap{_, _, _, _, sc, ab, ba, _} = ov
  first_bridge_tag_go(ab, ba, sc)

def format_peer_rows(+origin: String, +self_p: String, ovs: List<&2, Atlas.PairOverlap>, +idx: U32) -> List<&2, String>:
  match ovs:
    case Nil{}: Nil{}
    case Con{Atlas.PairOverlap{+ma, +mb, _, _, +sc, +ab, +ba, +score}, rest}:
      +peer = if_b(String, String.eq(ma, self_p), _ => mb, _ => ma)
      +pstem = Atlas.stem_of_path(peer)
      +base = HT.strip_origin_slash(origin)
      +acnt = Nat.add(List.length(&2, Atlas.BridgeArrow, ab), List.length(&2, Atlas.BridgeArrow, ba))
      +row = "  " ++ U32.show(idx) ++ ". **`" ++ peer ++ "`** (score=`" ++ U32.show(score) ++ "`, arrows=`" ++ Nat.show(acnt)
        ++ "`, shared concepts: " ++ format_inline_code_list(List.take(&2, String, sc, 4n), "none")
        ++ ") · [Compare](" ++ base ++ "/connections?a=" ++ self_p ++ "&b=" ++ peer ++ ")"
        ++ " · [Inspect " ++ pstem ++ "](" ++ base ++ "/module?path=" ++ peer ++ ")"
      Con{row, format_peer_rows(origin, self_p, rest, U32.inc(idx))}

def slot_y_4(+slot: U32) -> U32:
  if_b(U32, U32.is_eq(slot, 0), _ => 152, _ =>
  if_b(U32, U32.is_eq(slot, 1), _ => 246, _ =>
  if_b(U32, U32.is_eq(slot, 2), _ => 340, _ => 434)))

def ego_import_nodes(+mods: List<&2, Atlas.ModuleInfo>, imps: List<&2, String>, +slot: U32) -> List<&2, Vis.ConnNode>:
  match imps:
    case Nil{}: Nil{}
    case Con{+imp, +rest}:
      if_b(List<&2, Vis.ConnNode>, U32.is_ge(slot, 4), _ => Nil{},
      _ => if_b(List<&2, Vis.ConnNode>, String.eq(imp, "Base"),
        _ => ego_import_nodes(mods, rest, slot),
        _ =>
          +ly = HT.when_maybe(Atlas.ModuleInfo, String, Atlas.find_module(mods, imp), _u => "other", mm => Atlas.ModuleInfo.layer(mm))
          Con{Vis.ConnNode{imp, trunc_str(Atlas.stem_of_path(imp), 15n), ly, 165, slot_y_4(slot), False{}},
              ego_import_nodes(mods, rest, U32.inc(slot))}))

def ego_import_edges(nodes: List<&2, Vis.ConnNode>) -> List<&2, Vis.ConnEdge>:
  match nodes:
    case Nil{}: Nil{}
    case Con{Vis.ConnNode{_, _, _, x, y, _}, rest}:
      Con{Vis.ConnEdge{480, 293, x, y, "import", ""}, ego_import_edges(rest)}

def ego_peer_nodes(+mods: List<&2, Atlas.ModuleInfo>, +self_p: String, ovs: List<&2, Atlas.PairOverlap>, +slot: U32) -> List<&2, Vis.ConnNode>:
  match ovs:
    case Nil{}: Nil{}
    case Con{+ov, +rest}:
      if_b(List<&2, Vis.ConnNode>, U32.is_ge(slot, 4), _ => Nil{},
      _ =>
        +peer = peer_path_of(self_p, ov)
        +ly = HT.when_maybe(Atlas.ModuleInfo, String, Atlas.find_module(mods, peer), _u => "other", mm => Atlas.ModuleInfo.layer(mm))
        Con{Vis.ConnNode{peer, trunc_str(Atlas.stem_of_path(peer), 15n), ly, 795, slot_y_4(slot), False{}},
            ego_peer_nodes(mods, self_p, rest, U32.inc(slot))})

def ego_peer_edges(+self_p: String, ovs: List<&2, Atlas.PairOverlap>, +slot: U32) -> List<&2, Vis.ConnEdge>:
  match ovs:
    case Nil{}: Nil{}
    case Con{+ov, +rest}:
      if_b(List<&2, Vis.ConnEdge>, U32.is_ge(slot, 4), _ => Nil{},
      _ =>
        +tag = trunc_str(first_bridge_tag(ov), 16n)
        Con{Vis.ConnEdge{480, 293, 795, slot_y_4(slot), "bridge", tag},
            ego_peer_edges(self_p, rest, U32.inc(slot))})

def render_module_found(+origin: String, +st: ST.WorldState, +mods: List<&2, Atlas.ModuleInfo>, +m: Atlas.ModuleInfo) -> ST.PageBundle:
  Atlas.ModuleInfo{+p, +stem, +ly, +ln, +imps, +decls, +concepts} = m
  +peers = Atlas.discover_top_bridges(mods, p, True{}, 5)
  +snip = Atlas.format_import_snippet("stdlib", p)
  +shown_decls = List.take(&2, Atlas.DeclInfo, decls, 40n)
  +tot_decls = List.length(&2, Atlas.DeclInfo, decls)
  +center = {Vis.ConnNode{p, trunc_str(stem, 18n), ly, 480, 293, True{}} : Vis.ConnNode}
  +imp_ns = ego_import_nodes(mods, imps, 0)
  +peer_ns = ego_peer_nodes(mods, p, peers, 0)
  +all_ns = {Con{center, List.append(&2, Vis.ConnNode, imp_ns, peer_ns)} : List<&2, Vis.ConnNode>}
  +all_es = List.append(&2, Vis.ConnEdge, ego_import_edges(imp_ns), ego_peer_edges(p, peers, 0))
  +svg = Vis.render_connections_svg("Module: " ++ stem, all_ns, all_es)
  +pin_a = ST.WorldState.pin_a(st)
  +pin_b = ST.WorldState.pin_b(st)
  +decls_md = if_b(String, List.is_empty(&2, Atlas.DeclInfo, shown_decls),
    _ => "  _(no top-level `type` or `def` declarations parsed)_",
    _ => String.join(format_decl_rows(shown_decls), "\n"))
  +peers_md = if_b(String, List.is_empty(&2, Atlas.PairOverlap, peers),
    _ => "  _(no unbridged cross-category peers found)_",
    _ => String.join(format_peer_rows(origin, p, peers, 1), "\n"))
  +md = String.join([
    ST.nav_links_md(origin), "",
    ST.notice_prefix(ST.WorldState.last_notice(st)) ++ "# Module Inspector — `" ++ p ++ "`", "",
    "- **Layer:** `" ++ ly ++ "` · **Lines:** `" ++ U32.show(ln) ++ "` · **Declarations:** `" ++ Nat.show(tot_decls) ++ "` (showing up to 40)",
    "- **Import Snippet (from `stdlib/`):** `" ++ snip ++ "`",
    "- **`.n` Prover Import:** `import " ++ bend_path_to_n_module(p) ++ "`",
    "- **Connection Pins:** A=`" ++ if_b(String, String.is_empty(pin_a), _ => "(unset)", _ => pin_a)
      ++ "` · B=`" ++ if_b(String, String.is_empty(pin_b), _ => "(unset)", _ => pin_b) ++ "`", "",
    "## Imports",
    format_bullet_list(imps, "_(none)_"), "",
    "## Mathematical Concepts",
    format_inline_code_list(concepts, "_(none detected)_"), "",
    "## Top 5 Unbridged Cross-Category Bridge Peers",
    peers_md, "",
    "## Declarations (`type` & `def`, up to 40)",
    decls_md
  ], "\n")
  ST.PageBundle{HT.mk_page("/module", "Module — " ++ stem, md, module_controls()), svg}

def render_module_bundle(+origin: String, +st: ST.WorldState, +mods: List<&2, Atlas.ModuleInfo>, +query_path: String) -> ST.PageBundle:
  +target = if_b(String, String.is_empty(String.trim(query_path)), _ => ST.WorldState.selected_module(st), _ => query_path)
  HT.when_maybe(Atlas.ModuleInfo, ST.PageBundle, resolve_module_or_default(mods, target),
    _u =>
      +svg = Vis.render_connections_svg("Module Not Found", Nil{}, Nil{})
      +md = String.join([
        ST.nav_links_md(origin), "",
        ST.notice_prefix(ST.WorldState.last_notice(st)) ++ "# Module Inspector — Not Found", "",
        "Could not resolve module `" ++ target ++ "` in the live repository scan."
      ], "\n")
      ST.PageBundle{HT.mk_page("/module", "Module Inspector — Not Found", md, module_controls()), svg},
    m => render_module_found(origin, st, mods, m))

# ----------------------------------------------------------------------------
# 6. World 3: Cross-Category Connection Graph (`/connections`)
# ----------------------------------------------------------------------------

def format_bridge_arrows(xs: List<&2, Atlas.BridgeArrow>) -> List<&2, String>:
  match xs:
    case Nil{}: Nil{}
    case Con{Atlas.BridgeArrow{fm, fd, via, tm, td}, rest}:
      Con{"  - `" ++ Atlas.stem_of_path(fm) ++ "." ++ fd ++ "` -> **`" ++ via ++ "`** -> `" ++ Atlas.stem_of_path(tm) ++ "." ++ td ++ "`", format_bridge_arrows(rest)}

def shared_imp_nodes(+mods: List<&2, Atlas.ModuleInfo>, imps: List<&2, String>, +slot: U32) -> List<&2, Vis.ConnNode>:
  match imps:
    case Nil{}: Nil{}
    case Con{+imp, +rest}:
      if_b(List<&2, Vis.ConnNode>, U32.is_ge(slot, 4), _ => Nil{},
      _ =>
        +ly = HT.when_maybe(Atlas.ModuleInfo, String, Atlas.find_module(mods, imp), _u => "other", mm => Atlas.ModuleInfo.layer(mm))
        +y = U32.add(138, U32.mul(slot, 46))
        Con{Vis.ConnNode{imp, trunc_str(Atlas.stem_of_path(imp), 15n), ly, 480, y, False{}},
            shared_imp_nodes(mods, rest, U32.inc(slot))})

def shared_imp_edges(ns: List<&2, Vis.ConnNode>) -> List<&2, Vis.ConnEdge>:
  match ns:
    case Nil{}: Nil{}
    case Con{Vis.ConnNode{_, _, _, +x, +y, _}, rest}:
      Con{Vis.ConnEdge{185, 340, x, y, "import", ""},
        Con{Vis.ConnEdge{775, 340, x, y, "import", ""}, shared_imp_edges(rest)}}

def first_arrow_edge(xs: List<&2, Atlas.BridgeArrow>, +x1: U32, +y1: U32, +x2: U32, +y2: U32) -> List<&2, Vis.ConnEdge>:
  match xs:
    case Nil{}: Nil{}
    case Con{Atlas.BridgeArrow{_, fd, via, _, td}, _}:
      [Vis.ConnEdge{x1, y1, x2, y2, "bridge", trunc_str(fd ++ " -> " ++ via ++ " -> " ++ td, 24n)}]

def first_concept_edge(sc: List<&2, String>) -> List<&2, Vis.ConnEdge>:
  match sc:
    case Nil{}: Nil{}
    case Con{c, _}: [Vis.ConnEdge{185, 352, 775, 352, "bridge", trunc_str("shared: " ++ c, 22n)}]

def pair_bridge_edges(+ab: List<&2, Atlas.BridgeArrow>, +ba: List<&2, Atlas.BridgeArrow>, +sc: List<&2, String>, +direct: Bool) -> List<&2, Vis.ConnEdge>:
  +e_dir = if_b(List<&2, Vis.ConnEdge>, direct, _ => [Vis.ConnEdge{185, 340, 775, 340, "import", "direct import"}], _ => Nil{})
  +e_ab = first_arrow_edge(ab, 185, 326, 775, 326)
  +e_ba = first_arrow_edge(ba, 775, 358, 185, 358)
  +e_fallback = if_b(List<&2, Vis.ConnEdge>, Bool.and(List.is_empty(&2, Vis.ConnEdge, e_ab), List.is_empty(&2, Vis.ConnEdge, e_ba)),
    _ => first_concept_edge(sc),
    _ => Nil{})
  List.append(&2, Vis.ConnEdge, e_dir,
    List.append(&2, Vis.ConnEdge, e_ab,
      List.append(&2, Vis.ConnEdge, e_ba, e_fallback)))

def render_connections_pair_with(+origin: String, +st: ST.WorldState, +mods: List<&2, Atlas.ModuleInfo>, +ma: Atlas.ModuleInfo, +mb: Atlas.ModuleInfo, ov: Atlas.PairOverlap) -> ST.PageBundle:
  Atlas.PairOverlap{+pa, +pb, +dir, +si, +sc, +ab, +ba, +score} = ov
  +sa = Atlas.ModuleInfo.stem(ma)
  +sb = Atlas.ModuleInfo.stem(mb)
  +base = HT.strip_origin_slash(origin)
  +na = {Vis.ConnNode{pa, trunc_str(sa, 17n), Atlas.ModuleInfo.layer(ma), 185, 340, True{}} : Vis.ConnNode}
  +nb = {Vis.ConnNode{pb, trunc_str(sb, 17n), Atlas.ModuleInfo.layer(mb), 775, 340, True{}} : Vis.ConnNode}
  +imp_ns = shared_imp_nodes(mods, si, 0)
  +all_ns = {Con{na, Con{nb, imp_ns}} : List<&2, Vis.ConnNode>}
  +all_es = List.append(&2, Vis.ConnEdge, shared_imp_edges(imp_ns), pair_bridge_edges(ab, ba, sc, dir))
  +svg = Vis.render_connections_svg(sa ++ " <-> " ++ sb, all_ns, all_es)
  +ab_md = if_b(String, List.is_empty(&2, Atlas.BridgeArrow, ab), _ => "  _(no A -> T -> B arrows detected)_", _ => String.join(format_bridge_arrows(ab), "\n"))
  +ba_md = if_b(String, List.is_empty(&2, Atlas.BridgeArrow, ba), _ => "  _(no B -> T -> A arrows detected)_", _ => String.join(format_bridge_arrows(ba), "\n"))
  +dir_txt = if_b(String, dir, _ => "YES (already directly imported)", _ => "NO (unbridged cross-category opportunity!)")
  +md = String.join([
    ST.nav_links_md(origin), "",
    ST.notice_prefix(ST.WorldState.last_notice(st)) ++ "# Cross-Category Comparison — `" ++ pa ++ "` ↔ `" ++ pb ++ "`", "",
    "- **Module A:** [`" ++ pa ++ "`](" ++ base ++ "/module?path=" ++ pa ++ ") (`" ++ Atlas.ModuleInfo.layer(ma) ++ "`)",
    "- **Module B:** [`" ++ pb ++ "`](" ++ base ++ "/module?path=" ++ pb ++ ") (`" ++ Atlas.ModuleInfo.layer(mb) ++ "`)",
    "- **Direct Import:** " ++ dir_txt ++ " · **Bridge Score:** `" ++ U32.show(score) ++ "`", "",
    "## Shared Imports",
    format_bullet_list(si, "_(none beyond Base)_"), "",
    "## Shared Mathematical Concepts",
    format_inline_code_list(sc, "_(none)_"), "",
    "## Composable Bridge Arrows (`A -> T` meets `T -> B`)",
    ab_md, "",
    "## Composable Bridge Arrows (`B -> T` meets `T -> A`)",
    ba_md
  ], "\n")
  ST.PageBundle{HT.mk_page("/connections", "Connections — " ++ sa ++ " ↔ " ++ sb, md, connections_controls()), svg}

def render_connections_pair(+origin: String, +st: ST.WorldState, +mods: List<&2, Atlas.ModuleInfo>, +ma: Atlas.ModuleInfo, +mb: Atlas.ModuleInfo) -> ST.PageBundle:
  render_connections_pair_with(origin, st, mods, ma, mb, Atlas.compare_modules(ma, mb))

def ring10_pt(+slot: U32) -> U32 & U32:
  +s = U32.mod(slot, 10)
  if_b(U32 & U32, U32.is_eq(s, 0), _ => (480, 140), _ =>
  if_b(U32 & U32, U32.is_eq(s, 1), _ => (715, 175), _ =>
  if_b(U32 & U32, U32.is_eq(s, 2), _ => (825, 255), _ =>
  if_b(U32 & U32, U32.is_eq(s, 3), _ => (825, 355), _ =>
  if_b(U32 & U32, U32.is_eq(s, 4), _ => (715, 435), _ =>
  if_b(U32 & U32, U32.is_eq(s, 5), _ => (480, 462), _ =>
  if_b(U32 & U32, U32.is_eq(s, 6), _ => (245, 435), _ =>
  if_b(U32 & U32, U32.is_eq(s, 7), _ => (135, 355), _ =>
  if_b(U32 & U32, U32.is_eq(s, 8), _ => (135, 255), _ => (245, 175))))))))))

def collect_bridge_paths(ovs: List<&2, Atlas.PairOverlap>, +acc: List<&2, String>) -> List<&2, String>:
  match ovs:
    case Nil{}: acc
    case Con{Atlas.PairOverlap{ma, mb, _, _, _, _, _, _}, rest}:
      collect_bridge_paths(rest, append_unique_str(append_unique_str(acc, ma), mb))

def build_ring_nodes(+mods: List<&2, Atlas.ModuleInfo>, paths: List<&2, String>, +slot: U32, +focus_path: String) -> List<&2, Vis.ConnNode>:
  match paths:
    case Nil{}: Nil{}
    case Con{+p, +rest}:
      if_b(List<&2, Vis.ConnNode>, U32.is_ge(slot, 10), _ => Nil{},
      _ =>
        +ly = HT.when_maybe(Atlas.ModuleInfo, String, Atlas.find_module(mods, p), _u => "other", mm => Atlas.ModuleInfo.layer(mm))
        +hi = Bool.and(Bool.not(String.is_empty(focus_path)), String.eq(p, focus_path))
        HT.with_pair(U32, U32, List<&2, Vis.ConnNode>, ring10_pt(slot),
          x => y => Con{Vis.ConnNode{p, trunc_str(Atlas.stem_of_path(p), 15n), ly, x, y, hi},
                        build_ring_nodes(mods, rest, U32.inc(slot), focus_path)}))

def build_bridge_edges_on(
  +ov: Atlas.PairOverlap,
  p1: Maybe<&2, PtXY>,
  p2: Maybe<&2, PtXY>,
  tail: List<&2, Vis.ConnEdge>
) -> List<&2, Vis.ConnEdge>:
  match p1 p2:
    case Some{PtXY{x1, y1}} Some{PtXY{x2, y2}}:
      Con{Vis.ConnEdge{x1, y1, x2, y2, "bridge", trunc_str(first_bridge_tag(ov), 15n)}, tail}
    case _ _: tail

def build_bridge_edges(ovs: List<&2, Atlas.PairOverlap>, +nodes: List<&2, Vis.ConnNode>) -> List<&2, Vis.ConnEdge>:
  match ovs:
    case Nil{}: Nil{}
    case Con{Atlas.PairOverlap{+ma, +mb, +dir, +si, +sc, +ab, +ba, +score}, +rest}:
      +ov = {Atlas.PairOverlap{ma, mb, dir, si, sc, ab, ba, score} : Atlas.PairOverlap}
      build_bridge_edges_on(ov, lookup_node_xy(nodes, ma), lookup_node_xy(nodes, mb), build_bridge_edges(rest, nodes))

def format_discovery_rows(+origin: String, ovs: List<&2, Atlas.PairOverlap>, +idx: U32) -> List<&2, String>:
  match ovs:
    case Nil{}: Nil{}
    case Con{Atlas.PairOverlap{+ma, +mb, +dir, _, +sc, +ab, +ba, +score}, rest}:
      +base = HT.strip_origin_slash(origin)
      +acnt = Nat.add(List.length(&2, Atlas.BridgeArrow, ab), List.length(&2, Atlas.BridgeArrow, ba))
      +dtag = if_b(String, dir, _ => "direct", _ => "unbridged")
      +row = U32.show(idx) ++ ". **`" ++ ma ++ "`** ↔ **`" ++ mb ++ "`** (score=`" ++ U32.show(score) ++ "`, " ++ dtag
        ++ ", arrows=`" ++ Nat.show(acnt) ++ "`) — concepts: " ++ format_inline_code_list(List.take(&2, String, sc, 4n), "none")
        ++ " · [Compare](" ++ base ++ "/connections?a=" ++ ma ++ "&b=" ++ mb ++ ")"
      Con{row, format_discovery_rows(origin, rest, U32.inc(idx))}

def render_connections_discovery(+origin: String, +st: ST.WorldState, +mods: List<&2, Atlas.ModuleInfo>, +focus: String, +only_unb: Bool) -> ST.PageBundle:
  +ovs = Atlas.discover_top_bridges(mods, focus, only_unb, 10)
  +focus_canon = HT.when_maybe(Atlas.ModuleInfo, String, Atlas.find_module(mods, focus), _u => "", m => Atlas.ModuleInfo.path(m))
  +paths = List.take(&2, String, collect_bridge_paths(ovs, Nil{}), 10n)
  +nodes = build_ring_nodes(mods, paths, 0, focus_canon)
  +imp_es = build_import_edges_between(mods, nodes, 16n)
  +br_es = build_bridge_edges(ovs, nodes)
  +title_tag = if_b(String, String.is_empty(String.trim(focus)),
    _ => if_b(String, only_unb, _ => "Top Unbridged Bridges", _ => "Top Cross-Category Bridges"),
    _ => "Bridges for " ++ Atlas.stem_of_path(focus))
  +svg = Vis.render_connections_svg(title_tag, nodes, List.append(&2, Vis.ConnEdge, imp_es, br_es))
  +rows_md = if_b(String, List.is_empty(&2, Atlas.PairOverlap, ovs),
    _ => "_No cross-category bridge pairs found for the current filter._",
    _ => String.join(format_discovery_rows(origin, ovs, 1), "\n"))
  +pin_a = ST.WorldState.pin_a(st)
  +pin_b = ST.WorldState.pin_b(st)
  +md = String.join([
    ST.nav_links_md(origin), "",
    ST.notice_prefix(ST.WorldState.last_notice(st)) ++ "# Cross-Category Connection Graph — " ++ title_tag, "",
    "- **Mode:** Bridge Discovery (`unbridged_only=" ++ Bool.show(only_unb) ++ "`"
      ++ if_b(String, String.is_empty(String.trim(focus)), _ => "", _ => ", focus=`" ++ focus ++ "`") ++ ")",
    "- **Pinned Slots:** A=`" ++ if_b(String, String.is_empty(pin_a), _ => "(unset)", _ => pin_a)
      ++ "` · B=`" ++ if_b(String, String.is_empty(pin_b), _ => "(unset)", _ => pin_b) ++ "` (use `:compare <a> <b>` or `:set_pins <a> <b>` for deep arrow analysis)", "",
    "## Ranked Cross-Category Bridge Opportunities (Top 10)",
    rows_md
  ], "\n")
  ST.PageBundle{HT.mk_page("/connections", "Connections — " ++ title_tag, md, connections_controls()), svg}

def render_connections_on_pair(
  +origin: String,
  +st: ST.WorldState,
  +mods: List<&2, Atlas.ModuleInfo>,
  +focus_q: String,
  +unb_q: Bool,
  ma_opt: Maybe<&2, Atlas.ModuleInfo>,
  mb_opt: Maybe<&2, Atlas.ModuleInfo>
) -> ST.PageBundle:
  match ma_opt mb_opt:
    case Some{ma} Some{mb}: render_connections_pair(origin, st, mods, ma, mb)
    case _ _: render_connections_discovery(origin, st, mods, focus_q, unb_q)

def render_connections_bundle(
  +origin: String,
  +st: ST.WorldState,
  +mods: List<&2, Atlas.ModuleInfo>,
  +qmap: Map<&2, String>
) -> ST.PageBundle:
  +has_ab = Bool.or(HT.map_has_str(qmap, "a"), HT.map_has_str(qmap, "b"))
  +has_fb = Bool.or(HT.map_has_str(qmap, "focus"), HT.map_has_str(qmap, "unbridged"))
  +explicit_bridges = Bool.and(has_fb, Bool.not(has_ab))
  +a_q = if_b(String, HT.map_has_str(qmap, "a"), _ => HT.map_get_str(qmap, "a", ""), _ => ST.WorldState.pin_a(st))
  +b_q = if_b(String, HT.map_has_str(qmap, "b"), _ => HT.map_get_str(qmap, "b", ""), _ => ST.WorldState.pin_b(st))
  +focus_q = HT.map_get_str(qmap, "focus", "")
  +unb_q = if_b(Bool, HT.map_has_str(qmap, "unbridged"),
    _ => parse_bool_str(HT.map_get_str(qmap, "unbridged", ""), ST.WorldState.only_unbridged(st)),
    _ => ST.WorldState.only_unbridged(st))
  if_b(ST.PageBundle, explicit_bridges,
    _ => render_connections_discovery(origin, st, mods, focus_q, unb_q),
    _ => render_connections_on_pair(origin, st, mods, focus_q, unb_q, Atlas.find_module(mods, a_q), Atlas.find_module(mods, b_q)))

# ----------------------------------------------------------------------------
# 7. World 4: Stateful Modal Prover Workbench (`/prover`)
# ----------------------------------------------------------------------------

def format_n_import_lines(imps: List<&2, String>) -> List<&2, String>:
  match imps:
    case Nil{}: Nil{}
    case Con{+imp, rest}:
      +t = String.trim(imp)
      +line = if_b(String, String.starts_with(t, "import "), _ => t, _ => "import " ++ bend_path_to_n_module(t))
      Con{line, format_n_import_lines(rest)}

def format_n_goal_line(+raw_goal: String) -> String:
  +g = String.trim(raw_goal)
  if_b(String, String.is_empty(g), _ => "",
  _ => if_b(String, Bool.or(String.starts_with(g, "law "),
         Bool.or(String.starts_with(g, "theorem "),
           Bool.or(String.starts_with(g, "claim "),
             Bool.or(String.starts_with(g, "witness "), String.starts_with(g, "def "))))),
    _ => g,
    _ => if_b(String, String.starts_with(g, "("),
      _ => "theorem goal " ++ g,
      _ => "theorem goal : " ++ g)))

def assemble_prover_n_source(+st: ST.WorldState) -> String:
  +imp_lines = format_n_import_lines(ST.WorldState.prover_imports(st))
  +decls = ST.WorldState.prover_decls(st)
  +gline = format_n_goal_line(ST.WorldState.prover_goal(st))
  +goal_list = if_b(List<&2, String>, String.is_empty(gline), _ => Nil{}, _ => [gline])
  +all_lines = List.append(&2, String, imp_lines, List.append(&2, String, decls, goal_list))
  if_b(String, List.is_empty(&2, String, all_lines), _ => "", _ => String.join(all_lines, "\n") ++ "\n")

def is_hint_tok_char(+c: Char) -> Bool:
  Bool.or(Char.is_alpha(c), Bool.or(Char.is_digit(c), Char.is_eq(c, '_')))

def is_hint_stopword(+lo: String) -> Bool:
  Bool.or(String.eq(lo, "forall"), Bool.or(String.eq(lo, "exists"),
  Bool.or(String.eq(lo, "theorem"), Bool.or(String.eq(lo, "claim"),
  Bool.or(String.eq(lo, "goal"), Bool.or(String.eq(lo, "law"),
  Bool.or(String.eq(lo, "def"), String.eq(lo, "import"))))))))

def pick_best_tok(+cand: String, +best: String) -> String:
  +lo = String.to_lower(cand)
  +ok = Bool.and(Nat.is_ge(String.length(cand), 3n), Bool.not(is_hint_stopword(lo)))
  if_b(String, Bool.and(ok, Nat.is_gt(String.length(cand), String.length(best))), _ => cand, _ => best)

def extract_goal_keyword_go(s: String, +cur: String, +best: String) -> String:
  match s:
    case SNil{}: pick_best_tok(String.reverse(cur), best)
    case SCon{+c, +rest}:
      if_b(String, is_hint_tok_char(c),
        _ => extract_goal_keyword_go(rest, SCon{c, cur}, best),
        _ => extract_goal_keyword_go(rest, SNil{}, pick_best_tok(String.reverse(cur), best)))

def extract_goal_keyword(+goal: String) -> String:
  +best = extract_goal_keyword_go(goal, SNil{}, "")
  if_b(String, String.is_empty(best), _ => String.trim(goal), _ => best)

def render_prover_svg(+st: ST.WorldState, +hint_cnt: U32) -> String:
  +imps_n = U32.from_nat(List.length(&2, String, ST.WorldState.prover_imports(st)))
  +decls_n = U32.from_nat(List.length(&2, String, ST.WorldState.prover_decls(st)))
  +undo_n = U32.from_nat(List.length(&2, String, ST.WorldState.prover_undo(st)))
  +goal = String.trim(ST.WorldState.prover_goal(st))
  +goal_lbl = if_b(String, String.is_empty(goal), _ => "(no goal set — invoke :set_goal)", _ => trunc_str(goal, 54n))
  +log_line = ST.first_line_trim(ST.WorldState.last_prover_log(st))
  +log_lbl = if_b(String, String.is_empty(log_line), _ => "Ready — invoke :prove, :synth_n, :check_snippet, :check_file, or :audit_kernel", _ => trunc_str(log_line, 74n))
  +passed = ST.ledger_pass_count(ST.WorldState.ledger(st))
  +total = List.length(&2, Prover.CertResult, ST.WorldState.ledger(st))
  +cert_ok = Bool.and(Nat.is_gt(total, 0n), Nat.is_eq(passed, total))
  +buf_preview = assemble_prover_n_source(st)
  +buf_lines = if_b(List<&2, String>, String.is_empty(buf_preview),
    _ => ["# Buffer empty — add imports/decls/goal or use :synth_n"],
    _ => Vis.wrap_lines(buf_preview, 52, 60))
  +bend_src = ST.WorldState.last_bend_src(st)
  +bend_lines = if_b(List<&2, String>, String.is_empty(bend_src),
    _ => ["# No Bend 2 proof synthesized yet in this session"],
    _ => Vis.wrap_lines(bend_src, 52, 60))
  String.concat([
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 540\">\n",
    "<rect width=\"960\" height=\"540\" rx=\"14\" fill=\"#090d16\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n",
    "<text x=\"28\" y=\"38\" fill=\"#f8fafc\" font-family=\"", Vis.font_sans(), "\" font-size=\"19\" font-weight=\"700\">Theory of N — Stateful Modal Prover &amp; Zero-Postulate Synthesizer</text>\n",
    Vis.svg_mtxt(28, 58, 11, "#94a3b8", False{}, "In-memory .n -> Parser -> Anti-Vacuity -> Engine/Emit -> Purity Audit -> bend --check-only"),
    Vis.render_badge(684, 18, cert_ok, "#1f6feb", "#58a6ff", "IN-MEMORY PROVER"),
    Vis.svg_card(28, 74, 904, 62, 10, "#0f172a", "#263244"),
    Vis.svg_pill(44, 90, 146, 30, "#0c2238", "#38bdf8", "#38bdf8", "1. .n Buffer (" ++ U32.show(imps_n) ++ "i/" ++ U32.show(decls_n) ++ "d)"),
    Vis.svg_pill(204, 90, 142, 30, "#1e1338", "#a78bfa", "#a78bfa", "2. Anti-Vacuity"),
    Vis.svg_pill(360, 90, 170, 30, "#052e16", "#34d399", "#34d399", "3. Engine + Emit"),
    Vis.svg_pill(544, 90, 152, 30, "#2a1b06", "#fbbf24", "#fbbf24", "4. Purity Audit"),
    Vis.svg_pill(710, 90, 206, 30, "#052e16", "#34d399", "#34d399", "5. Ledger " ++ Nat.show(passed) ++ "/" ++ Nat.show(total) ++ " PASS"),
    Vis.svg_card(28, 150, 444, 248, 12, "#0f172a", "#38bdf8"),
    Vis.svg_mtxt(46, 174, 12, "#38bdf8", True{}, "ACTIVE MODAL .n BUFFER (undo=" ++ U32.show(undo_n) ++ ", hints=" ++ U32.show(hint_cnt) ++ ")"),
    Vis.svg_mtxt(46, 196, 10, "#fbbf24", True{}, "GOAL: " ++ goal_lbl),
    Vis.svg_card(46, 208, 408, 174, 8, "#050810", "#1e293b"),
    Vis.render_text_lines(buf_lines, 58, 228, 16, 9n, "#cbd5e1", 10),
    Vis.svg_card(488, 150, 444, 248, 12, "#0f172a", "#34d399"),
    Vis.svg_mtxt(506, 174, 12, "#34d399", True{}, "LAST SYNTHESIZED / VERIFIED BEND 2 SOURCE"),
    Vis.svg_card(506, 190, 408, 192, 8, "#050810", "#1e293b"),
    Vis.render_text_lines(bend_lines, 518, 210, 16, 10n, "#86efac", 10),
    Vis.svg_card(28, 412, 904, 104, 12, "#0f172a", "#263244"),
    Vis.svg_mtxt(46, 436, 11, "#93c5fd", True{}, "LAST VERIFIER OUTPUT"),
    Vis.svg_mtxt(46, 462, 11, "#e2e8f0", False{}, log_lbl),
    Vis.svg_mtxt(46, 492, 10, "#64748b", False{}, "Verifier: " ++ Prover.bend_bin_path() ++ " --check-only  |  Zero disk .n scratch files"),
    "</svg>"
  ])

def render_prover_bundle(+origin: String, +st: ST.WorldState, +mods: List<&2, Atlas.ModuleInfo>) -> ST.PageBundle:
  +imps = ST.WorldState.prover_imports(st)
  +decls = ST.WorldState.prover_decls(st)
  +goal = String.trim(ST.WorldState.prover_goal(st))
  +undo = ST.WorldState.prover_undo(st)
  +buf_n = assemble_prover_n_source(st)
  +hint_kw = if_b(String, String.is_empty(goal), _ => "", _ => extract_goal_keyword(goal))
  +hints = if_b(List<&2, Atlas.SymbolHit>, String.is_empty(hint_kw), _ => Nil{}, _ => Atlas.search_atlas(mods, hint_kw, "all", 8))
  +hint_cnt = U32.from_nat(List.length(&2, Atlas.SymbolHit, hints))
  +svg = render_prover_svg(st, hint_cnt)
  +hints_md = if_b(String, String.is_empty(goal),
    _ => "_Set a goal via `:set_goal <goal>` to search matching repository theorems automatically._",
    _ => if_b(String, List.is_empty(&2, Atlas.SymbolHit, hints),
      _ => "_No repository symbol hints matched `" ++ hint_kw ++ "`._",
      _ => "Matched hints for keyword `" ++ hint_kw ++ "`:\n" ++ String.join(format_atlas_hit_rows(origin, hints, 1), "\n")))
  +last_n = ST.WorldState.last_n_src(st)
  +last_b = ST.WorldState.last_bend_src(st)
  +last_log = ST.WorldState.last_prover_log(st)
  +md = String.join([
    ST.nav_links_md(origin), "",
    ST.notice_prefix(ST.WorldState.last_notice(st)) ++ "# Prover Workbench — Stateful Modal `.n` Proof Synthesizer", "",
    "## Active Modal Proof Buffer (undo stack: `" ++ Nat.show(List.length(&2, String, undo)) ++ "`)",
    "**Imports:**\n" ++ format_numbered_lines(imps, "_(none — invoke `:use_import <module>` or `:use_mod` from `/module`)_"),
    "**Declarations:**\n" ++ format_numbered_lines(decls, "_(none — invoke `:add_decl <decl>`)_"),
    "**Goal:** `" ++ if_b(String, String.is_empty(goal), _ => "(unset — invoke :set_goal <goal>)", _ => goal) ++ "`", "",
    "### Assembled `.n` Buffer Preview",
    "```\n" ++ if_b(String, String.is_empty(buf_n), _ => "# (empty buffer)\n", _ => buf_n) ++ "```", "",
    "## Matched Repo Theorem Hints",
    hints_md, "",
    "## Last Verification Trace",
    "- **Last `.n` Source:** " ++ if_b(String, String.is_empty(last_n), _ => "_(none yet)_", _ => "\n```\n" ++ trunc_str(last_n, 900n) ++ "\n```"),
    "- **Last Synthesized / Checked Bend 2 Proof:** " ++ if_b(String, String.is_empty(last_b), _ => "_(none yet)_", _ => "\n```bend\n" ++ trunc_str(last_b, 1200n) ++ "\n```"),
    "- **Last Check Log:** " ++ if_b(String, String.is_empty(last_log), _ => "_(none yet)_", _ => "\n```\n" ++ trunc_str(last_log, 900n) ++ "\n```")
  ], "\n")
  ST.PageBundle{HT.mk_page("/prover", "Prover — Stateful Modal Proof Synthesizer", md, prover_controls()), svg}

# ----------------------------------------------------------------------------
# 8. Live Actions for Atlas, Module, Connections & Prover Worlds
# ----------------------------------------------------------------------------

def symbol_hit_path(h: Atlas.SymbolHit) -> String:
  Atlas.SymbolHit{p, _, _} = h
  p

def pick_path_from_atlas(+st: ST.WorldState, +mods: List<&2, Atlas.ModuleInfo>, +idx_1: U32) -> Maybe<&2, String>:
  +q = String.trim(ST.WorldState.atlas_query(st))
  +ly_raw = String.trim(ST.WorldState.atlas_layer(st))
  +ly = if_b(String, String.is_empty(ly_raw), _ => "all", _ => ly_raw)
  if_b(Maybe<&2, String>, Bool.or(U32.is_zero(idx_1), U32.is_gt(idx_1, 15)),
    _ => None{},
    _ =>
      +i0 = U32.to_nat(U32.sub(idx_1, 1))
      if_b(Maybe<&2, String>, String.is_empty(q),
        _ => HT.when_maybe(Atlas.ModuleInfo, Maybe<&2, String>,
          List.get(&2, Atlas.ModuleInfo, List.take(&2, Atlas.ModuleInfo, filter_mods_by_layer(mods, ly), 15n), i0),
          _u => None{},
          m => Some{Atlas.ModuleInfo.path(m)}),
        _ => HT.when_maybe(Atlas.SymbolHit, Maybe<&2, String>,
          List.get(&2, Atlas.SymbolHit, Atlas.search_atlas(mods, q, ly, 15), i0),
          _u => None{},
          h => Some{symbol_hit_path(h)})))

def action_atlas_pick(+st: ST.WorldState, +args: Map<&2, String>) -> IO(ST.WorldState & HT.ActionReply):
  +raw = String.trim(HT.map_get_str(args, "index", ""))
  HT.when_maybe(U32, IO(ST.WorldState & HT.ActionReply), U32.read(raw),
    _u => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"Invalid index '" ++ raw ++ "'. Expected integer 1..15."})),
    +idx => IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & HT.ActionReply, scan_repo_atlas_live("."),
      mods => HT.when_maybe(String, IO(ST.WorldState & HT.ActionReply), pick_path_from_atlas(st, mods, idx),
        _u2 => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"Result #" ++ U32.show(idx) ++ " is out of range for the current /atlas listing."})),
        +p => IO.pure(ST.WorldState & HT.ActionReply,
          (ST.ws_set_atlas(st, ST.WorldState.atlas_query(st), ST.WorldState.atlas_layer(st), p, ST.WorldState.only_unbridged(st), "Selected module " ++ p ++ "."),
           HT.RedirectTo{"/module"})))))

def resolve_mod_arg_path(+st: ST.WorldState, +args: Map<&2, String>, +mods: List<&2, Atlas.ModuleInfo>) -> Maybe<&2, String>:
  +raw = String.trim(HT.map_get_str(args, "path", ""))
  +q = if_b(String, String.is_empty(raw), _ => ST.WorldState.selected_module(st), _ => raw)
  HT.when_maybe(Atlas.ModuleInfo, Maybe<&2, String>, resolve_module_or_default(mods, q),
    _u => None{},
    m => Some{Atlas.ModuleInfo.path(m)})

def action_module_pin(+st: ST.WorldState, +args: Map<&2, String>, +is_a: Bool) -> IO(ST.WorldState & HT.ActionReply):
  IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & HT.ActionReply, scan_repo_atlas_live("."),
    mods => HT.when_maybe(String, IO(ST.WorldState & HT.ActionReply), resolve_mod_arg_path(st, args, mods),
      _u => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"Could not resolve module to pin."})),
      +p =>
        +st2 = if_b(ST.WorldState, is_a,
          _ => ST.ws_pin_a(st, p, "Pinned Slot A = " ++ p ++ "."),
          _ => ST.ws_pin_b(st, p, "Pinned Slot B = " ++ p ++ "."))
        IO.pure(ST.WorldState & HT.ActionReply, (st2, HT.RedirectTo{"/module"}))))

def action_module_bridge(+st: ST.WorldState) -> IO(ST.WorldState & HT.ActionReply):
  +sel = ST.WorldState.selected_module(st)
  +pa = ST.WorldState.pin_a(st)
  +st2 = if_b(ST.WorldState, Bool.and(String.is_empty(pa), Bool.not(String.is_empty(sel))),
    _ => ST.ws_pin_a(st, sel, "Opened connections for " ++ sel ++ "."),
    _ => ST.ws_with_notice(st, "Opened /connections workbench."))
  IO.pure(ST.WorldState & HT.ActionReply, (st2, HT.RedirectTo{"/connections"}))

def push_import_to_prover(+st: ST.WorldState, +mod_raw: String, +notice: String) -> ST.WorldState:
  +imps = ST.WorldState.prover_imports(st)
  +decls = ST.WorldState.prover_decls(st)
  +goal = ST.WorldState.prover_goal(st)
  +undo = ST.WorldState.prover_undo(st)
  +norm = bend_path_to_n_module(mod_raw)
  if_b(ST.WorldState, Atlas.str_in_list(norm, imps),
    _ => ST.ws_with_notice(st, notice ++ " (already imported: " ++ norm ++ ")"),
    _ => ST.ws_set_prover_buf(st, List.append(&2, String, imps, [norm]), decls, goal, Con{"import", undo}, notice))

def action_module_use_mod(+st: ST.WorldState, +args: Map<&2, String>) -> IO(ST.WorldState & HT.ActionReply):
  IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & HT.ActionReply, scan_repo_atlas_live("."),
    mods => HT.when_maybe(String, IO(ST.WorldState & HT.ActionReply), resolve_mod_arg_path(st, args, mods),
      _u => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"Could not resolve module to import into /prover."})),
      +p =>
        +nmod = bend_path_to_n_module(p)
        IO.pure(ST.WorldState & HT.ActionReply,
          (push_import_to_prover(st, p, "Added " ++ nmod ++ " (from " ++ p ++ ") to /prover buffer."),
           HT.RedirectTo{"/prover"}))))

def action_module_check_this(+st: ST.WorldState, +args: Map<&2, String>) -> IO(ST.WorldState & HT.ActionReply):
  IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & HT.ActionReply, scan_repo_atlas_live("."),
    mods => HT.when_maybe(String, IO(ST.WorldState & HT.ActionReply), resolve_mod_arg_path(st, args, mods),
      _u => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"Could not resolve module path for bend --check-only."})),
      +p => IO.bind(Prover.CertResult, ST.WorldState & HT.ActionReply, Prover.verify_existing_file(p),
        +cert =>
          +tag = if_b(String, Prover.CertResult.passed(cert), _ => "PASS", _ => "FAIL")
          +msg = "Module check [" ++ tag ++ "] " ++ p ++ ": " ++ ST.first_line_trim(Prover.CertResult.summary(cert))
          IO.pure(ST.WorldState & HT.ActionReply, (ST.ws_record_cert(st, cert, msg), HT.RedirectTo{"/module"})))))

def action_connections_set_pins_on(
  +st: ST.WorldState,
  +a_raw: String,
  +b_raw: String,
  ma_opt: Maybe<&2, Atlas.ModuleInfo>,
  mb_opt: Maybe<&2, Atlas.ModuleInfo>
) -> IO(ST.WorldState & HT.ActionReply):
  match ma_opt mb_opt:
    case Some{ma} Some{mb}:
      +pa = Atlas.ModuleInfo.path(ma)
      +pb = Atlas.ModuleInfo.path(mb)
      +st1 = ST.ws_pin_a(st, pa, "")
      +st2 = ST.ws_pin_b(st1, pb, "Pinned comparison: " ++ pa ++ " <-> " ++ pb ++ ".")
      IO.pure(ST.WorldState & HT.ActionReply, (st2, HT.RedirectTo{"/connections"}))
    case None{} _: IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"Unknown module A: '" ++ a_raw ++ "'."}))
    case _ None{}: IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"Unknown module B: '" ++ b_raw ++ "'."}))

def action_connections_set_pins(+st: ST.WorldState, +args: Map<&2, String>) -> IO(ST.WorldState & HT.ActionReply):
  +a_raw = String.trim(HT.map_get_str(args, "a", ""))
  +b_raw = String.trim(HT.map_get_str(args, "b", ""))
  IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & HT.ActionReply, scan_repo_atlas_live("."),
    +mods => action_connections_set_pins_on(st, a_raw, b_raw, Atlas.find_module(mods, a_raw), Atlas.find_module(mods, b_raw)))

def action_connections_send_to_prover(+st: ST.WorldState) -> IO(ST.WorldState & HT.ActionReply):
  +pa = String.trim(ST.WorldState.pin_a(st))
  +pb = String.trim(ST.WorldState.pin_b(st))
  if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.is_empty(pa), String.is_empty(pb)),
    _ => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"Pin modules A and/or B first (via pin_a/pin_b or set_pins)."})),
    _ =>
      +st1 = if_b(ST.WorldState, String.is_empty(pa), _ => st, _ => push_import_to_prover(st, pa, "Imported " ++ pa))
      +st2 = if_b(ST.WorldState, String.is_empty(pb), _ => st1, _ => push_import_to_prover(st1, pb, "Imported " ++ pb))
      +st3 = ST.ws_with_notice(st2, "Sent pinned modules into /prover imports.")
      IO.pure(ST.WorldState & HT.ActionReply, (st3, HT.RedirectTo{"/prover"})))

def action_prover_use_import(+st: ST.WorldState, +args: Map<&2, String>) -> IO(ST.WorldState & HT.ActionReply):
  +m = String.trim(HT.map_get_str(args, "module", ""))
  if_b(IO(ST.WorldState & HT.ActionReply), String.is_empty(m),
    _ => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"'module' must be non-empty."})),
    _ =>
      +nmod = bend_path_to_n_module(m)
      IO.pure(ST.WorldState & HT.ActionReply, (push_import_to_prover(st, m, "Added import `" ++ nmod ++ "` to prover buffer."), HT.RedirectTo{"/prover"})))

def action_prover_add_decl(+st: ST.WorldState, +args: Map<&2, String>) -> IO(ST.WorldState & HT.ActionReply):
  +d = String.trim(HT.map_get_str(args, "decl", ""))
  if_b(IO(ST.WorldState & HT.ActionReply), String.is_empty(d),
    _ => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"'decl' must be non-empty."})),
    _ =>
      +st2 = ST.ws_set_prover_buf(
        st,
        ST.WorldState.prover_imports(st),
        List.append(&2, String, ST.WorldState.prover_decls(st), [d]),
        ST.WorldState.prover_goal(st),
        Con{"decl", ST.WorldState.prover_undo(st)},
        "Appended declaration to prover buffer.")
      IO.pure(ST.WorldState & HT.ActionReply, (st2, HT.RedirectTo{"/prover"})))

def action_prover_set_goal(+st: ST.WorldState, +args: Map<&2, String>) -> IO(ST.WorldState & HT.ActionReply):
  +g = String.trim(HT.map_get_str(args, "goal", ""))
  if_b(IO(ST.WorldState & HT.ActionReply), String.is_empty(g),
    _ => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"'goal' must be non-empty."})),
    _ =>
      +prev = ST.WorldState.prover_goal(st)
      +st2 = ST.ws_set_prover_buf(
        st,
        ST.WorldState.prover_imports(st),
        ST.WorldState.prover_decls(st),
        g,
        Con{"goal:" ++ prev, ST.WorldState.prover_undo(st)},
        "Updated prover goal.")
      IO.pure(ST.WorldState & HT.ActionReply, (st2, HT.RedirectTo{"/prover"})))

def action_prover_undo_on(+st: ST.WorldState, undo: List<&2, String>) -> IO(ST.WorldState & HT.ActionReply):
  match undo:
    case Nil{}:
      IO.pure(ST.WorldState & HT.ActionReply, (ST.ws_with_notice(st, "Undo stack is already empty."), HT.RedirectTo{"/prover"}))
    case Con{+op, +rest}:
      +imps = ST.WorldState.prover_imports(st)
      +decls = ST.WorldState.prover_decls(st)
      +goal = ST.WorldState.prover_goal(st)
      +st2 = if_b(ST.WorldState, String.eq(op, "import"),
        _ => ST.ws_set_prover_buf(st, drop_last_str(imps), decls, goal, rest, "Undid last import addition."),
        _ => if_b(ST.WorldState, String.eq(op, "decl"),
          _ => ST.ws_set_prover_buf(st, imps, drop_last_str(decls), goal, rest, "Undid last declaration addition."),
          _ => if_b(ST.WorldState, String.starts_with(op, "goal:"),
            _ => ST.ws_set_prover_buf(st, imps, decls, String.drop(op, 5n), rest, "Restored previous prover goal."),
            _ => ST.ws_set_prover_buf(st, imps, decls, goal, rest, "Popped undo entry."))))
      IO.pure(ST.WorldState & HT.ActionReply, (st2, HT.RedirectTo{"/prover"}))

def action_prover_undo(+st: ST.WorldState) -> IO(ST.WorldState & HT.ActionReply):
  action_prover_undo_on(st, ST.WorldState.prover_undo(st))

def action_prover_clear_buf(+st: ST.WorldState) -> IO(ST.WorldState & HT.ActionReply):
  +st2 = ST.ws_set_prover_buf(st, Nil{}, Nil{}, "", Nil{}, "Cleared active prover buffer.")
  IO.pure(ST.WorldState & HT.ActionReply, (st2, HT.RedirectTo{"/prover"}))

def record_synth_reply(+st: ST.WorldState, sr: Prover.SynthResult) -> ST.WorldState & HT.ActionReply:
  Prover.SynthResult{+cert, n_src, bend_src, log} = sr
  +tag = if_b(String, Prover.CertResult.passed(cert), _ => "PASS", _ => "FAIL")
  +msg = "Prover [" ++ tag ++ "] " ++ Prover.CertResult.name(cert) ++ ": " ++ ST.first_line_trim(Prover.CertResult.summary(cert))
  (ST.ws_record_synth(st, n_src, bend_src, log, cert, msg), HT.RedirectTo{"/prover"})

def action_prover_prove(+st: ST.WorldState) -> IO(ST.WorldState & HT.ActionReply):
  +n_src = assemble_prover_n_source(st)
  if_b(IO(ST.WorldState & HT.ActionReply), String.is_empty(String.trim(n_src)),
    _ => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"Prover buffer is empty. Add imports/decls or set_goal before invoking :prove."})),
    _ => IO.bind(Prover.SynthResult, ST.WorldState & HT.ActionReply,
      Prover.synthesize_and_verify_n("buffer_proof", n_src),
      sr => IO.pure(ST.WorldState & HT.ActionReply, record_synth_reply(st, sr))))

def action_prover_synth_n(+st: ST.WorldState, +args: Map<&2, String>) -> IO(ST.WorldState & HT.ActionReply):
  +nm = String.trim(HT.map_get_str(args, "name", ""))
  +src = HT.map_get_str(args, "source", "")
  if_b(IO(ST.WorldState & HT.ActionReply), Bool.or(String.is_empty(nm), String.is_empty(String.trim(src))),
    _ => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"Both 'name' and 'source' must be non-empty."})),
    _ => IO.bind(Prover.SynthResult, ST.WorldState & HT.ActionReply,
      Prover.synthesize_and_verify_n(nm, src),
      sr => IO.pure(ST.WorldState & HT.ActionReply, record_synth_reply(st, sr))))

def action_prover_check_snippet(+st: ST.WorldState, +args: Map<&2, String>) -> IO(ST.WorldState & HT.ActionReply):
  +nm = String.trim(HT.map_get_str(args, "name", ""))
  +code = HT.map_get_str(args, "code", "")
  if_b(IO(ST.WorldState & HT.ActionReply), Bool.or(String.is_empty(nm), String.is_empty(String.trim(code))),
    _ => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"Both 'name' and 'code' must be non-empty."})),
    _ => IO.bind(Prover.CertResult, ST.WorldState & HT.ActionReply, Prover.verify_bend_snippet(nm, code),
      +cert =>
        +tag = if_b(String, Prover.CertResult.passed(cert), _ => "PASS", _ => "FAIL")
        +msg = "Snippet check [" ++ tag ++ "] " ++ nm ++ ": " ++ ST.first_line_trim(Prover.CertResult.summary(cert))
        +st2 = ST.ws_record_synth(st, ST.WorldState.last_n_src(st), Prover.CertResult.source_preview(cert), Prover.CertResult.summary(cert), cert, msg)
        IO.pure(ST.WorldState & HT.ActionReply, (st2, HT.RedirectTo{"/prover"}))))

def verify_file_and_record_prover(+st: ST.WorldState, +path: String, +label: String) -> IO(ST.WorldState & HT.ActionReply):
  IO.bind(Prover.CertResult, ST.WorldState & HT.ActionReply, Prover.verify_existing_file(path),
    +cert =>
      +tag = if_b(String, Prover.CertResult.passed(cert), _ => "PASS", _ => "FAIL")
      +msg = label ++ " [" ++ tag ++ "] " ++ path ++ ": " ++ ST.first_line_trim(Prover.CertResult.summary(cert))
      +st2 = ST.ws_record_synth(st, ST.WorldState.last_n_src(st), Prover.CertResult.source_preview(cert), Prover.CertResult.summary(cert), cert, msg)
      IO.pure(ST.WorldState & HT.ActionReply, (st2, HT.RedirectTo{"/prover"})))

def action_prover_check_file(+st: ST.WorldState, +args: Map<&2, String>) -> IO(ST.WorldState & HT.ActionReply):
  +raw = String.trim(HT.map_get_str(args, "path", ""))
  if_b(IO(ST.WorldState & HT.ActionReply), String.is_empty(raw),
    _ => IO.pure(ST.WorldState & HT.ActionReply, (st, HT.ActionError{"'path' must be non-empty."})),
    _ => IO.bind(List<&2, Atlas.ModuleInfo>, ST.WorldState & HT.ActionReply, scan_repo_atlas_live("."),
      mods =>
        +resolved = HT.when_maybe(Atlas.ModuleInfo, String, Atlas.find_module(mods, raw), _u => raw, m => Atlas.ModuleInfo.path(m))
        verify_file_and_record_prover(st, resolved, "File check")))

def action_prover_audit_kernel(+st: ST.WorldState) -> IO(ST.WorldState & HT.ActionReply):
  verify_file_and_record_prover(st, "kernel/ToN.bend", "Kernel audit")

def exec_atlas_module_conn_prover_action(
  +st: ST.WorldState,
  +world: String,
  +action: String,
  +args: Map<&2, String>
) -> IO(ST.WorldState & HT.ActionReply):
  if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "atlas"), String.eq(action, "pick")), _ => action_atlas_pick(st, args),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "module"), String.eq(action, "pin_a")), _ => action_module_pin(st, args, True{}),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "module"), String.eq(action, "pin_b")), _ => action_module_pin(st, args, False{}),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "module"), String.eq(action, "bridge")), _ => action_module_bridge(st),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "module"), String.eq(action, "use_mod")), _ => action_module_use_mod(st, args),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "module"), String.eq(action, "check_this")), _ => action_module_check_this(st, args),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "connections"), String.eq(action, "set_pins")), _ => action_connections_set_pins(st, args),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "connections"), String.eq(action, "send_to_prover")), _ => action_connections_send_to_prover(st),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "prover"), String.eq(action, "use_import")), _ => action_prover_use_import(st, args),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "prover"), String.eq(action, "add_decl")), _ => action_prover_add_decl(st, args),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "prover"), String.eq(action, "set_goal")), _ => action_prover_set_goal(st, args),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "prover"), String.eq(action, "prove")), _ => action_prover_prove(st),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "prover"), String.eq(action, "undo")), _ => action_prover_undo(st),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "prover"), String.eq(action, "clear_buf")), _ => action_prover_clear_buf(st),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "prover"), String.eq(action, "synth_n")), _ => action_prover_synth_n(st, args),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "prover"), String.eq(action, "check_snippet")), _ => action_prover_check_snippet(st, args),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "prover"), String.eq(action, "check_file")), _ => action_prover_check_file(st, args),
  _ => if_b(IO(ST.WorldState & HT.ActionReply), Bool.and(String.eq(world, "prover"), String.eq(action, "audit_kernel")), _ => action_prover_audit_kernel(st),
    _ => ST.exec_physics_forcing_scale_action(st, world, action, args)))))))))))))))))))

# ----------------------------------------------------------------------------
# 9. Zero-Postulate Kernel `{==}` Self-Verification Theorems
# ----------------------------------------------------------------------------

def proof_atlas_prover_controls_valid() ->
  B.PAnd<&2, &2, {HT.validate_control_list(atlas_controls()) == True{} : Bool},
  B.PAnd<&2, &2, {HT.validate_control_list(module_controls()) == True{} : Bool},
  B.PAnd<&2, &2, {HT.validate_control_list(connections_controls()) == True{} : Bool},
                 {HT.validate_control_list(prover_controls()) == True{} : Bool}>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def proof_n_module_mapping() ->
  B.PAnd<&2, &2, {bend_path_to_n_module("stdlib/scale_reflection.bend") == "Stdlib.ScaleReflection" : String},
  B.PAnd<&2, &2, {bend_path_to_n_module("kernel/syntactic_forcing.bend") == "Kernel.Forcing" : String},
  B.PAnd<&2, &2, {bend_path_to_n_module("kernel/ToN.bend") == "Kernel.All" : String},
                 {Atlas.summarize_parse(parse_bend_module_tr("stdlib/demo_forcing.bend", Atlas.sample_mod_forcing_src()))
                  == "stdlib|demo_forcing|12|3|SF.ForcingFrame|B.Q|True|True" : String}>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}
