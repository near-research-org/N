import Base

# ============================================================================
# Theory of N (`ToN`) — Live Repo Category Atlas, Symbol Searcher &
# Cross-Category Connection Explorer (`hypertui/atlas.bend`)
#
# Built strictly on Bend 2 `Base`:
#   ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, ZERO `propext`,
#   ZERO `sorry`, mandatory structural termination.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Core Data Types & Accessors
# ----------------------------------------------------------------------------

type DeclKind is Data:
  DeclType{}
  DeclDef{}

type DeclInfo is Data:
  DeclInfo{kind: DeclKind, name: String, line: U32, sig: String, ret: String}

type ModuleInfo is Data:
  ModuleInfo{
    path: String, stem: String, layer: String, lines: U32,
    imports: List<&2, String>, decls: List<&2, DeclInfo>, concepts: List<&2, String>
  }

type SymbolHit is Data:
  SymbolHit{path: String, layer: String, decl: DeclInfo}

type BridgeArrow is Data:
  BridgeArrow{from_mod: String, from_decl: String, via_type: String, to_mod: String, to_decl: String}

type PairOverlap is Data:
  PairOverlap{
    mod_a: String, mod_b: String, direct_import: Bool,
    shared_imports: List<&2, String>, shared_concepts: List<&2, String>,
    arrows_ab: List<&2, BridgeArrow>, arrows_ba: List<&2, BridgeArrow>, score: U32
  }

type LayerStats is Data:
  LayerStats{
    kernel: U32, stdlib: U32, toe: U32, riemann: U32, n_lang: U32,
    hypertui: U32, other: U32, total_mods: U32, total_decls: U32, total_lines: U32
  }

def DeclKind.show(k: DeclKind) -> String:
  match k:
    case DeclType{}: "type"
    case DeclDef{}: "def"

def DeclInfo.name(d: DeclInfo) -> String:
  DeclInfo{_, n, _, _, _} = d
  n
def DeclInfo.sig(d: DeclInfo) -> String:
  DeclInfo{_, _, _, s, _} = d
  s
def DeclInfo.ret(d: DeclInfo) -> String:
  DeclInfo{_, _, _, _, r} = d
  r

def ModuleInfo.path(m: ModuleInfo) -> String:
  ModuleInfo{p, _, _, _, _, _, _} = m
  p
def ModuleInfo.stem(m: ModuleInfo) -> String:
  ModuleInfo{_, s, _, _, _, _, _} = m
  s
def ModuleInfo.layer(m: ModuleInfo) -> String:
  ModuleInfo{_, _, l, _, _, _, _} = m
  l
def ModuleInfo.lines(m: ModuleInfo) -> U32:
  ModuleInfo{_, _, _, n, _, _, _} = m
  n
def ModuleInfo.imports(m: ModuleInfo) -> List<&2, String>:
  ModuleInfo{_, _, _, _, imps, _, _} = m
  imps
def ModuleInfo.decls(m: ModuleInfo) -> List<&2, DeclInfo>:
  ModuleInfo{_, _, _, _, _, ds, _} = m
  ds
def ModuleInfo.concepts(m: ModuleInfo) -> List<&2, String>:
  ModuleInfo{_, _, _, _, _, _, cs} = m
  cs

def PairOverlap.score(ov: PairOverlap) -> U32:
  PairOverlap{_, _, _, _, _, _, _, s} = ov
  s

# ----------------------------------------------------------------------------
# 2. Control Flow, String, Path & Relative Import Helpers
# ----------------------------------------------------------------------------

def if_b(-R: Type, cond: Bool, on_t: Unit -> R, on_f: Unit -> R) -> R:
  match cond:
    case True{}: on_t(Unit{})
    case False{}: on_f(Unit{})
def u32_sat_dec(+n: U32) -> U32:
  if_b(U32, U32.is_zero(n), _ => 0, _ => U32.sub(n, 1))
def list_len_u32(-A: Data, xs: List<&2, A>) -> U32:
  U32.from_nat(List.length(&2, A, xs))

def str_in_list(+s: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{h, t}: if_b(Bool, String.eq(s, h), _ => True{}, _ => str_in_list(s, t))
def str_dedup.go(xs: List<&2, String>, +seen: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: List.reverse(&2, String, seen)
    case Con{+h, +t}:
      if_b(List<&2, String>, str_in_list(h, seen), _ => str_dedup.go(t, seen), _ => str_dedup.go(t, Con{h, seen}))
def str_dedup(xs: List<&2, String>) -> List<&2, String>:
  str_dedup.go(xs, Nil{})
def str_intersect.go(xs: List<&2, String>, +ys: List<&2, String>, +acc: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: List.reverse(&2, String, acc)
    case Con{+h, +t}:
      +keep = Bool.and(str_in_list(h, ys), Bool.not(str_in_list(h, acc)))
      if_b(List<&2, String>, keep, _ => str_intersect.go(t, ys, Con{h, acc}), _ => str_intersect.go(t, ys, acc))
def str_intersect(xs: List<&2, String>, +ys: List<&2, String>) -> List<&2, String>:
  str_intersect.go(xs, ys, Nil{})

def strip_dot_slash(+s: String) -> String:
  if_b(String, String.starts_with(s, "./"), _ => String.drop(s, 2n), _ => s)
def strip_trailing_slash.rev(rev: String) -> String:
  match rev:
    case SCon{'/', rest}: strip_trailing_slash.rev(rest)
    case other: String.reverse(other)
def strip_trailing_slash(s: String) -> String:
  strip_trailing_slash.rev(String.reverse(s))
def basename_of.go(s: String, +cur: String) -> String:
  match s:
    case SNil{}: String.reverse(cur)
    case SCon{+c, +rest}:
      if_b(String, Char.is_eq(c, '/'), _ => basename_of.go(rest, SNil{}), _ => basename_of.go(rest, SCon{c, cur}))
def basename_of(s: String) -> String:
  basename_of.go(s, SNil{})
def strip_bend_ext(+s: String) -> String:
  if_b(String, String.ends_with(s, ".bend"), _ => String.reverse(String.drop(String.reverse(s), 5n)), _ => s)
def stem_of_path(+path: String) -> String:
  strip_bend_ext(basename_of(path))

def layer_of_path(+path: String) -> String:
  +p = strip_dot_slash(String.trim(path))
  if_b(String, String.starts_with(p, "kernel/"), _ => "kernel",
    _ => if_b(String, String.starts_with(p, "stdlib/"), _ => "stdlib",
      _ => if_b(String, String.starts_with(p, "ToE/"), _ => "ToE",
        _ => if_b(String, String.starts_with(p, "riemann/"), _ => "riemann",
          _ => if_b(String, String.starts_with(p, "n/"), _ => "n",
            _ => if_b(String, String.starts_with(p, "hypertui/"), _ => "hypertui", _ => "other"))))))

def drop_last_seg(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: Nil{}
    case Con{_, Nil{}}: Nil{}
    case Con{h, t}: Con{h, drop_last_seg(t)}
def pop_str_stack(stack: List<&2, String>) -> List<&2, String>:
  match stack:
    case Nil{}: Nil{}
    case Con{_, parent}: parent
def resolve_segs(segs: List<&2, String>, +stack: List<&2, String>) -> List<&2, String>:
  match segs:
    case Nil{}: List.reverse(&2, String, stack)
    case Con{+seg, +rest}:
      if_b(List<&2, String>, Bool.or(String.is_empty(seg), String.eq(seg, ".")), _ => resolve_segs(rest, stack),
        _ => if_b(List<&2, String>, String.eq(seg, ".."), _ => resolve_segs(rest, pop_str_stack(stack)),
          _ => resolve_segs(rest, Con{seg, stack})))
def resolve_import_path(+mod_path: String, +raw_imp: String) -> String:
  +imp = String.trim(raw_imp)
  if_b(String, Bool.or(String.starts_with(imp, "./"), String.starts_with(imp, "../")),
    _ =>
      +base_dirs = drop_last_seg(String.split(strip_dot_slash(mod_path), '/'))
      String.join(resolve_segs(String.split(imp, '/'), List.reverse(&2, String, base_dirs)), "/"),
    _ => imp)

def take_before_hash.go(s: String, +acc: String) -> String:
  match s:
    case SNil{}: String.reverse(acc)
    case SCon{+c, rest}:
      if_b(String, Char.is_eq(c, '#'), _ => String.reverse(acc), _ => take_before_hash.go(rest, SCon{c, acc}))
def strip_inline_comment(s: String) -> String:
  String.trim(take_before_hash.go(s, SNil{}))
def split_before_as.go(s: String, +acc: String) -> String:
  match s:
    case SNil{}: String.trim(String.reverse(acc))
    case SCon{+c, +rest}:
      if_b(String, String.starts_with(SCon{c, rest}, " as "),
        _ => String.trim(String.reverse(acc)), _ => split_before_as.go(rest, SCon{c, acc}))
def parse_import_target(+mod_path: String, +line: String) -> String:
  resolve_import_path(mod_path, split_before_as.go(strip_inline_comment(String.drop(line, 7n)), SNil{}))

def is_ident_char_u32(+u: U32) -> Bool:
  Bool.or(Bool.and(U32.is_ge(u, 97), U32.is_le(u, 122)),
    Bool.or(Bool.and(U32.is_ge(u, 65), U32.is_le(u, 90)),
      Bool.or(Bool.and(U32.is_ge(u, 48), U32.is_le(u, 57)), Bool.or(U32.is_eq(u, 95), U32.is_eq(u, 46)))))
def take_decl_name.go(s: String, +acc: String) -> String:
  match s:
    case SNil{}: String.reverse(acc)
    case SCon{+c, rest}:
      if_b(String, is_ident_char_u32(Char.to_u32(c)),
        _ => take_decl_name.go(rest, SCon{c, acc}), _ => String.reverse(acc))
def take_decl_name(s: String) -> String:
  take_decl_name.go(String.trim_start(s), SNil{})

def upper_initials(parts: List<&2, String>, acc: String) -> String:
  match parts:
    case Nil{}: String.reverse(acc)
    case Con{p, rest}:
      match p:
        case SNil{}: upper_initials(rest, acc)
        case SCon{c, _}: upper_initials(rest, SCon{Char.to_upper(c), acc})
def capitalize_first(s: String) -> String:
  match s:
    case SNil{}: "M"
    case SCon{c, rest}: SCon{Char.to_upper(c), rest}
def alias_of_stem(+stem: String) -> String:
  if_b(String, String.eq(stem, "rationals"), _ => "B",
    _ => if_b(String, String.eq(stem, "naturals"), _ => "N",
      _ => if_b(String, String.contains(stem, "_"),
        _ => upper_initials(String.split(stem, '_'), SNil{}), _ => capitalize_first(stem))))
def layer_dir_prefix(+fl: String) -> String:
  if_b(String, String.eq(fl, "kernel"), _ => "kernel/",
    _ => if_b(String, String.eq(fl, "stdlib"), _ => "stdlib/",
      _ => if_b(String, String.eq(fl, "riemann"), _ => "riemann/",
        _ => if_b(String, String.eq(fl, "n"), _ => "n/",
          _ => if_b(String, String.eq(fl, "hypertui"), _ => "hypertui/", _ => "")))))

def format_import_snippet(+from_layer: String, +target_path: String) -> String:
  +t = strip_dot_slash(String.trim(target_path))
  if_b(String, String.eq(t, "Base"), _ => "import Base",
    _ =>
      +fl = String.to_lower(String.trim(from_layer))
      +alias = alias_of_stem(stem_of_path(t))
      +rel = if_b(String, Bool.or(String.is_empty(fl), String.eq(fl, "root")), _ => "./" ++ t,
        _ => if_b(String, String.eq(fl, "toe"),
          _ => if_b(String, String.starts_with(t, "ToE/"), _ => "../" ++ String.drop(t, 4n), _ => "../../" ++ t),
          _ =>
            +pfx = layer_dir_prefix(fl)
            if_b(String, Bool.and(Bool.not(String.is_empty(pfx)), String.starts_with(t, pfx)),
              _ => "./" ++ String.drop(t, String.length(pfx)), _ => "../" ++ t)))
      "import " ++ rel ++ " as " ++ alias)

# ----------------------------------------------------------------------------
# 3. Mathematical Concept Dictionary (41 Concepts) & Fast Extraction
# ----------------------------------------------------------------------------

type ConceptSpec is Data:
  CS{tag: String, needle: String, alt: String, ci: Bool}

def concept_dictionary() -> List<&2, ConceptSpec>:
  [
    CS{"ForcingFrame", "ForcingFrame", "", False{}}, CS{"Poset", "poset", "", True{}}, CS{"BForces", "bforces", "", True{}},
    CS{"Forces", "Forces", "", False{}}, CS{"OmegaValid", "OmegaValid", "omega_valid", False{}}, CS{"ScaleTower", "ScaleTower", "", False{}},
    CS{"UniformContinuumGap", "UniformContinuumGap", "uniform_continuum_gap", False{}},
    CS{"IsScaleReflecting", "IsScaleReflecting", "scale_reflecting", False{}},
    CS{"EquiCat", "EquiCat", "", False{}}, CS{"ExtCat", "ExtCat", "", False{}}, CS{"ElementaryTopos", "ElementaryTopos", "", False{}},
    CS{"Yoneda", "yoneda", "", True{}}, CS{"Lawvere", "lawvere", "", True{}}, CS{"PropSetoid", "PropSetoid", "", False{}},
    CS{"Lambek", "lambek", "", True{}}, CS{"Peano", "peano", "", True{}}, CS{"Hurwitz", "hurwitz", "", True{}},
    CS{"Mitosis", "mitosis", "", True{}}, CS{"Graph", "graph", "", True{}}, CS{"Shell", "shell", "", True{}},
    CS{"Matrix", "matrix", "matrices", True{}}, CS{"Polynomial", "polynomial", "", True{}}, CS{"Prime", "prime", "", True{}},
    CS{"Entropy", "entropy", "", True{}}, CS{"Ramanujan", "ramanujan", "", True{}}, CS{"Determinant", "determinant", "", True{}},
    CS{"Padic", "padic", "", True{}}, CS{"Modular", "modular", "", True{}}, CS{"Spacetime", "spacetime", "", True{}},
    CS{"Gauge", "gauge", "", True{}}, CS{"QCD", "qcd", "", True{}}, CS{"QED", "qed", "", True{}},
    CS{"Electroweak", "electroweak", "", True{}}, CS{"Quark", "quark", "", True{}}, CS{"Neutrino", "neutrino", "", True{}},
    CS{"Higgs", "higgs", "", True{}}, CS{"RB.Rep", "RB.Rep", "", False{}}, CS{"N.Le", "N.Le", "N.NatLe", False{}},
    CS{"B.HQ", "B.HQ", "", False{}}, CS{"B.PosQ", "B.PosQ", "", False{}}, CS{"B.Q", "B.Q", "", False{}}
  ]

def list_any_contains(xs: List<&2, String>, +needle: String) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{h, t}: if_b(Bool, String.contains(h, needle), _ => True{}, _ => list_any_contains(t, needle))
def collect_decl_sigs(decls: List<&2, DeclInfo>) -> List<&2, String>:
  match decls:
    case Nil{}: Nil{}
    case Con{DeclInfo{_, _, _, sig, _}, rest}: Con{sig, collect_decl_sigs(rest)}
def lower_list(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: Nil{}
    case Con{h, t}: Con{String.to_lower(h), lower_list(t)}
def concept_matches(+spec: ConceptSpec, +raw_texts: List<&2, String>, +lo_texts: List<&2, String>) -> Bool:
  CS{_, +needle, +alt, ci} = spec
  +pool = if_b(List<&2, String>, ci, _ => lo_texts, _ => raw_texts)
  if_b(Bool, list_any_contains(pool, needle), _ => True{},
    _ => if_b(Bool, String.is_empty(alt), _ => False{}, _ => list_any_contains(pool, alt)))
def extract_concepts.go(specs: List<&2, ConceptSpec>, +raw_texts: List<&2, String>, +lo_texts: List<&2, String>) -> List<&2, String>:
  match specs:
    case Nil{}: Nil{}
    case Con{+sp, +rest}:
      CS{tag, _, _, _} = sp
      if_b(List<&2, String>, concept_matches(sp, raw_texts, lo_texts),
        _ => Con{tag, extract_concepts.go(rest, raw_texts, lo_texts)},
        _ => extract_concepts.go(rest, raw_texts, lo_texts))
def extract_concepts(+path: String, +imports: List<&2, String>, +decls: List<&2, DeclInfo>) -> List<&2, String>:
  +raw_texts = {Con{path, List.append(&2, String, imports, collect_decl_sigs(decls))} : List<&2, String>}
  extract_concepts.go(concept_dictionary(), raw_texts, lower_list(raw_texts))

# ----------------------------------------------------------------------------
# 4. Pure Bend 2 `.bend` File Parser (`parse_bend_module`)
# ----------------------------------------------------------------------------

type SigScan is Data:
  SigScan{sig: String, params: String, ret: String, complete: Bool}

def SigScan.params(sc: SigScan) -> String:
  SigScan{_, p, _, _} = sc
  p
def SigScan.complete(sc: SigScan) -> Bool:
  SigScan{_, _, _, c} = sc
  c
def decl_of_sig_scan(name: String, line_no: U32, sc: SigScan) -> DeclInfo:
  SigScan{sig, _, ret, _} = sc
  DeclInfo{DeclDef{}, name, line_no, sig, ret}

def drop_head_char(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{_, rest}: rest

def scan_def_sig.go(
  s: String, +pdepth: U32, +bdepth: U32, +adepth: U32,
  +prev_dash: Bool, +prev_eq: Bool, +seen_arrow: Bool,
  +sig_acc: String, +params_acc: String, +ret_acc: String
) -> SigScan:
  match s:
    case SNil{}:
      SigScan{String.trim(String.reverse(sig_acc)), String.trim(String.reverse(params_acc)),
        String.trim(String.reverse(ret_acc)), False{}}
    case SCon{+c, rest}:
      +at_top = Bool.and(U32.is_zero(pdepth), Bool.and(U32.is_zero(bdepth), U32.is_zero(adepth)))
      if_b(SigScan, Bool.and(at_top, Char.is_eq(c, ':')),
        _ => SigScan{String.trim(String.reverse(SCon{c, sig_acc})),
          String.trim(String.reverse(params_acc)), String.trim(String.reverse(ret_acc)), True{}},
        _ =>
          +is_gt = Char.is_eq(c, '>')
          +is_arrow = Bool.and(is_gt, prev_dash)
          +is_fat = Bool.and(is_gt, prev_eq)
          +top_arrow = Bool.and(is_arrow, Bool.and(at_top, Bool.not(seen_arrow)))
          +next_p = if_b(U32, Char.is_eq(c, '('), _ => U32.inc(pdepth),
            _ => if_b(U32, Char.is_eq(c, ')'), _ => u32_sat_dec(pdepth), _ => pdepth))
          +next_b = if_b(U32, Char.is_eq(c, '{'), _ => U32.inc(bdepth),
            _ => if_b(U32, Char.is_eq(c, '}'), _ => u32_sat_dec(bdepth), _ => bdepth))
          +next_a = if_b(U32, Char.is_eq(c, '<'), _ => U32.inc(adepth),
            _ => if_b(U32, Bool.and(is_gt, Bool.not(Bool.or(is_arrow, is_fat))),
              _ => u32_sat_dec(adepth), _ => adepth))
          +next_params = if_b(String, top_arrow, _ => drop_head_char(params_acc),
            _ => if_b(String, seen_arrow, _ => params_acc, _ => SCon{c, params_acc}))
          +next_ret = if_b(String, top_arrow, _ => SNil{},
            _ => if_b(String, seen_arrow, _ => SCon{c, ret_acc}, _ => ret_acc))
          scan_def_sig.go(rest, next_p, next_b, next_a, Char.is_eq(c, '-'), Char.is_eq(c, '='),
            Bool.or(seen_arrow, top_arrow), SCon{c, sig_acc}, next_params, next_ret))
def scan_def_sig(s: String) -> SigScan:
  scan_def_sig.go(s, 0, 0, 0, False{}, False{}, False{}, SNil{}, SNil{}, SNil{})

# Extracts only parameter text inside `(...)` before top-level `->`.
def drop_through_lparen(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{+c, +rest}: if_b(String, Char.is_eq(c, '('), _ => rest, _ => drop_through_lparen(rest))
def sig_params_only(sig: String) -> String:
  drop_through_lparen(SigScan.params(scan_def_sig(sig)))

def is_top_boundary(+raw_line: String) -> Bool:
  +t = String.trim(raw_line)
  Bool.or(String.is_empty(t), Bool.or(String.starts_with(raw_line, "def "),
    Bool.or(String.starts_with(raw_line, "type "), Bool.or(String.starts_with(raw_line, "import "),
      Bool.or(String.starts_with(raw_line, "law "), String.starts_with(t, "#"))))))

def collect_def_header(rest_lines: List<&2, String>, fuel: Nat, +acc: String) -> SigScan:
  match rest_lines fuel:
    case _ 0n: scan_def_sig(acc)
    case Nil{} 1n+_: scan_def_sig(acc)
    case Con{+nxt, more} 1n+f:
      +sc = scan_def_sig(acc)
      if_b(SigScan, Bool.or(SigScan.complete(sc), is_top_boundary(nxt)),
        _ => sc, _ => collect_def_header(more, f, acc ++ " " ++ strip_inline_comment(nxt)))

type ParseState is Data:
  ParseState{lines: U32, imports: List<&2, String>, decls: List<&2, DeclInfo>}

def parse_lines.go(
  +mod_path: String, ls: List<&2, String>, +line_no: U32,
  +imps: List<&2, String>, +decls: List<&2, DeclInfo>
) -> ParseState:
  match ls:
    case Nil{}:
      ParseState{u32_sat_dec(line_no), str_dedup(List.reverse(&2, String, imps)), List.reverse(&2, DeclInfo, decls)}
    case Con{+raw, +rest}:
      +is_trailing_nl = Bool.and(List.is_empty(&2, String, rest),
        Bool.and(String.is_empty(String.trim(raw)), U32.is_gt(line_no, 1)))
      if_b(ParseState, is_trailing_nl,
        _ => ParseState{u32_sat_dec(line_no), str_dedup(List.reverse(&2, String, imps)), List.reverse(&2, DeclInfo, decls)},
        _ =>
          +next_ln = U32.inc(line_no)
          if_b(ParseState, String.starts_with(raw, "import "),
            _ =>
              +target = parse_import_target(mod_path, raw)
              +next_imps = if_b(List<&2, String>, String.is_empty(target), _ => imps, _ => Con{target, imps})
              parse_lines.go(mod_path, rest, next_ln, next_imps, decls),
            _ => if_b(ParseState, String.starts_with(raw, "type "),
              _ =>
                +trimmed = strip_inline_comment(raw)
                +name = take_decl_name(String.drop(trimmed, 5n))
                +next_decls = if_b(List<&2, DeclInfo>, String.is_empty(name),
                  _ => decls, _ => Con{DeclInfo{DeclType{}, name, line_no, trimmed, ""}, decls})
                parse_lines.go(mod_path, rest, next_ln, imps, next_decls),
              _ => if_b(ParseState, String.starts_with(raw, "def "),
                _ =>
                  +head = strip_inline_comment(raw)
                  +name = take_decl_name(String.drop(head, 4n))
                  +next_decls = if_b(List<&2, DeclInfo>, String.is_empty(name),
                    _ => decls, _ => Con{decl_of_sig_scan(name, line_no, collect_def_header(rest, 8n, head)), decls})
                  parse_lines.go(mod_path, rest, next_ln, imps, next_decls),
                _ => parse_lines.go(mod_path, rest, next_ln, imps, decls)))))

def module_of_parse_state(+clean_path: String, ps: ParseState) -> ModuleInfo:
  ParseState{ln_cnt, +imps, +decls} = ps
  ModuleInfo{clean_path, stem_of_path(clean_path), layer_of_path(clean_path),
    ln_cnt, imps, decls, extract_concepts(clean_path, imps, decls)}

def parse_bend_module(path: String, src: String) -> ModuleInfo:
  +clean_path = strip_dot_slash(String.trim(path))
  +raw_src = src
  if_b(ModuleInfo, String.is_empty(raw_src),
    _ => ModuleInfo{clean_path, stem_of_path(clean_path), layer_of_path(clean_path), 0, Nil{}, Nil{}, Nil{}},
    _ => module_of_parse_state(clean_path, parse_lines.go(clean_path, String.lines(raw_src), 1, Nil{}, Nil{})))

# ----------------------------------------------------------------------------
# 5. Live Repository Scanner (`scan_file_live`, `scan_repo_atlas`)
# ----------------------------------------------------------------------------

def close_read_opt(pair: File & Result<&1, &1, U32 & String, String>) -> IO(Maybe<&2, String>):
  (f, res) = pair
  match res:
    case Done{txt}: IO.bind(Unit, Maybe<&2, String>, File.close(f), _ => IO.pure(Maybe<&2, String>, Some{txt}))
    case Fail{_}: IO.bind(Unit, Maybe<&2, String>, File.close(f), _ => IO.pure(Maybe<&2, String>, None{}))
def on_open_opt(res: Result<&1, &1, U32 & String, File>) -> IO(Maybe<&2, String>):
  match res:
    case Fail{_}: IO.pure(Maybe<&2, String>, None{})
    case Done{f}: IO.bind(File & Result<&1, &1, U32 & String, String>, Maybe<&2, String>, File.read(f, 524288), close_read_opt)
def read_file_opt(+path: String) -> IO(Maybe<&2, String>):
  IO.bind(Result<&1, &1, U32 & String, File>, Maybe<&2, String>, File.open(path, "r"), on_open_opt)

def join_root(+repo_root: String, +rel_path: String) -> String:
  +r = strip_trailing_slash(String.trim(repo_root))
  if_b(String, Bool.or(String.is_empty(r), String.eq(r, ".")), _ => rel_path, _ => r ++ "/" ++ rel_path)

def parse_maybe_mod(+rel_path: String, mb: Maybe<&2, String>) -> IO(Maybe<&2, ModuleInfo>):
  match mb:
    case None{}: IO.pure(Maybe<&2, ModuleInfo>, None{})
    case Some{src}: IO.pure(Maybe<&2, ModuleInfo>, Some{parse_bend_module(rel_path, src)})
def scan_file_in_root(+repo_root: String, +rel_path: String) -> IO(Maybe<&2, ModuleInfo>):
  IO.bind(Maybe<&2, String>, Maybe<&2, ModuleInfo>, read_file_opt(join_root(repo_root, rel_path)), mb => parse_maybe_mod(rel_path, mb))
def scan_file_live(+path: String) -> IO(Maybe<&2, ModuleInfo>):
  +clean = strip_dot_slash(String.trim(path))
  IO.bind(Maybe<&2, String>, Maybe<&2, ModuleInfo>, read_file_opt(path), mb => parse_maybe_mod(clean, mb))

def strip_root_prefix(+root_pfx: String, +line: String) -> String:
  +t = String.trim(line)
  if_b(String, Bool.and(Bool.not(String.is_empty(root_pfx)), String.starts_with(t, root_pfx)),
    _ => strip_dot_slash(String.drop(t, String.length(root_pfx))), _ => strip_dot_slash(t))

def filter_bend_paths(+root_pfx: String, ls: List<&2, String>) -> List<&2, String>:
  match ls:
    case Nil{}: Nil{}
    case Con{raw, +rest}:
      +p = strip_root_prefix(root_pfx, raw)
      if_b(List<&2, String>, Bool.and(Bool.not(String.is_empty(p)), String.ends_with(p, ".bend")),
        _ => Con{p, filter_bend_paths(root_pfx, rest)}, _ => filter_bend_paths(root_pfx, rest))
def normalize_path_list(+root_pfx: String, stdout: String) -> List<&2, String>:
  str_dedup(List.sort(~String, ~String.is_le, filter_bend_paths(root_pfx, String.lines(stdout))))

def prepend_maybe_mod(mb: Maybe<&2, ModuleInfo>, tail: List<&2, ModuleInfo>) -> List<&2, ModuleInfo>:
  match mb:
    case None{}: tail
    case Some{m}: Con{m, tail}

def scan_paths_loop(+repo_root: String, paths: List<&2, String>) -> IO(List<&2, ModuleInfo>):
  match paths:
    case Nil{}: IO.pure(List<&2, ModuleInfo>, Nil{})
    case Con{p, rest}:
      IO.bind(Maybe<&2, ModuleInfo>, List<&2, ModuleInfo>, scan_file_in_root(repo_root, p),
        mb => IO.bind(List<&2, ModuleInfo>, List<&2, ModuleInfo>, scan_paths_loop(repo_root, rest),
          tail => IO.pure(List<&2, ModuleInfo>, prepend_maybe_mod(mb, tail))))

def find_args_for(+root: String) -> List<String>:
  [join_root(root, "kernel"), join_root(root, "stdlib"), join_root(root, "ToE"),
   join_root(root, "riemann"), join_root(root, "n"), join_root(root, "hypertui"), "-maxdepth", "2", "-name", "*.bend"]
def git_ls_args_for(+root: String) -> List<String>:
  ["-C", root, "ls-files", "--cached", "--others", "--exclude-standard",
   "kernel/*.bend", "stdlib/*.bend", "ToE/*.bend", "riemann/*.bend", "n/*.bend", "hypertui/*.bend"]

def on_find_done(+root: String, +pfx: String, res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(List<&2, ModuleInfo>):
  match res:
    case Fail{_}: IO.pure(List<&2, ModuleInfo>, Nil{})
    case Done{(_, (out_s, _))}: scan_paths_loop(root, normalize_path_list(pfx, out_s))
def scan_repo_via_find(+root: String) -> IO(List<&2, ModuleInfo>):
  +pfx = if_b(String, String.eq(root, "."), _ => "", _ => root ++ "/")
  IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, List<&2, ModuleInfo>,
    Process.run("/usr/bin/find", find_args_for(root), "", 65536, 5000), res => on_find_done(root, pfx, res))

def on_git_done(+root: String, res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(List<&2, ModuleInfo>):
  match res:
    case Fail{_}: scan_repo_via_find(root)
    case Done{(code, (out_s, _))}:
      +paths = if_b(List<&2, String>, U32.is_zero(code), _ => normalize_path_list("", out_s), _ => Nil{})
      if_b(IO(List<&2, ModuleInfo>), List.is_empty(&2, String, paths),
        _ => scan_repo_via_find(root), _ => scan_paths_loop(root, paths))

def scan_repo_atlas(repo_root: String) -> IO(List<&2, ModuleInfo>):
  +trimmed = strip_trailing_slash(String.trim(repo_root))
  +root = if_b(String, String.is_empty(trimmed), _ => ".", _ => trimmed)
  IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, List<&2, ModuleInfo>,
    Process.run("/usr/bin/git", git_ls_args_for(root), "", 65536, 5000), res => on_git_done(root, res))

# ----------------------------------------------------------------------------
# 6. Layer Counts, Module Lookup & Tiered Case-Insensitive Symbol Search
# ----------------------------------------------------------------------------

def layer_counts.go(mods: List<&2, ModuleInfo>, acc: LayerStats) -> LayerStats:
  match mods acc:
    case Nil{} st: st
    case Con{ModuleInfo{_, _, +ly, ln, _, ds, _}, rest} LayerStats{+k, +st, +te, +ri, +nl, +ht, +ot, tm, td, tl}:
      +k1  = if_b(U32, String.eq(ly, "kernel"),   _ => U32.inc(k),  _ => k)
      +st1 = if_b(U32, String.eq(ly, "stdlib"),   _ => U32.inc(st), _ => st)
      +te1 = if_b(U32, String.eq(ly, "ToE"),      _ => U32.inc(te), _ => te)
      +ri1 = if_b(U32, String.eq(ly, "riemann"),  _ => U32.inc(ri), _ => ri)
      +nl1 = if_b(U32, String.eq(ly, "n"),        _ => U32.inc(nl), _ => nl)
      +ht1 = if_b(U32, String.eq(ly, "hypertui"), _ => U32.inc(ht), _ => ht)
      +known = Bool.or(String.eq(ly, "kernel"), Bool.or(String.eq(ly, "stdlib"),
        Bool.or(String.eq(ly, "ToE"), Bool.or(String.eq(ly, "riemann"),
          Bool.or(String.eq(ly, "n"), String.eq(ly, "hypertui"))))))
      +ot1 = if_b(U32, known, _ => ot, _ => U32.inc(ot))
      layer_counts.go(rest, LayerStats{k1, st1, te1, ri1, nl1, ht1, ot1,
        U32.inc(tm), U32.add(td, list_len_u32(DeclInfo, ds)), U32.add(tl, ln)})
def layer_counts(mods: List<&2, ModuleInfo>) -> LayerStats:
  layer_counts.go(mods, LayerStats{0, 0, 0, 0, 0, 0, 0, 0, 0, 0})

def find_exact_path(mods: List<&2, ModuleInfo>, +q_lo: String) -> Maybe<&2, ModuleInfo>:
  match mods:
    case Nil{}: None{}
    case Con{+m, rest}:
      if_b(Maybe<&2, ModuleInfo>, String.eq(String.to_lower(ModuleInfo.path(m)), q_lo),
        _ => Some{m}, _ => find_exact_path(rest, q_lo))
def collect_stem_hits(mods: List<&2, ModuleInfo>, +q_stem: String) -> List<&2, ModuleInfo>:
  match mods:
    case Nil{}: Nil{}
    case Con{+m, +rest}:
      if_b(List<&2, ModuleInfo>, String.eq(String.to_lower(ModuleInfo.stem(m)), q_stem),
        _ => Con{m, collect_stem_hits(rest, q_stem)}, _ => collect_stem_hits(rest, q_stem))
def collect_sub_hits(mods: List<&2, ModuleInfo>, +q_lo: String) -> List<&2, ModuleInfo>:
  match mods:
    case Nil{}: Nil{}
    case Con{+m, +rest}:
      if_b(List<&2, ModuleInfo>, String.contains(String.to_lower(ModuleInfo.path(m)), q_lo),
        _ => Con{m, collect_sub_hits(rest, q_lo)}, _ => collect_sub_hits(rest, q_lo))
def unique_hit(xs: List<&2, ModuleInfo>) -> Maybe<&2, ModuleInfo>:
  match xs:
    case Con{m, Nil{}}: Some{m}
    case _: None{}
def find_module.after_stem(ms: List<&2, ModuleInfo>, +q_lo: String, hits: List<&2, ModuleInfo>) -> Maybe<&2, ModuleInfo>:
  match hits:
    case Con{m, Nil{}}: Some{m}
    case Con{_, Con{_, _}}: None{}
    case Nil{}: unique_hit(collect_sub_hits(ms, q_lo))
def find_module.after_exact(+ms: List<&2, ModuleInfo>, +q_lo: String, exact: Maybe<&2, ModuleInfo>) -> Maybe<&2, ModuleInfo>:
  match exact:
    case Some{m}: Some{m}
    case None{}: find_module.after_stem(ms, q_lo, collect_stem_hits(ms, strip_bend_ext(q_lo)))

def find_module(mods: List<&2, ModuleInfo>, +query: String) -> Maybe<&2, ModuleInfo>:
  +ms = mods
  +q = strip_dot_slash(String.trim(query))
  if_b(Maybe<&2, ModuleInfo>, String.is_empty(q), _ => None{},
    _ =>
      +q_lo = String.to_lower(q)
      find_module.after_exact(ms, q_lo, find_exact_path(ms, q_lo)))

def layer_filter_ok(+mod_layer: String, +filter_lo: String) -> Bool:
  if_b(Bool, Bool.or(String.is_empty(filter_lo), String.eq(filter_lo, "all")),
    _ => True{}, _ => String.eq(String.to_lower(mod_layer), filter_lo))

type SearchBuckets is Data:
  SearchBuckets{t1: List<&2, SymbolHit>, n1: U32, t2: List<&2, SymbolHit>, n2: U32, t3: List<&2, SymbolHit>, n3: U32}

def search_decls_mod(
  +path: String, +layer: String, +path_hit: Bool, +q_lo: String, +limit: U32,
  decls: List<&2, DeclInfo>, acc: SearchBuckets
) -> SearchBuckets:
  match decls acc:
    case Nil{} b: b
    case Con{+d, +rest} SearchBuckets{+t1, +n1, +t2, +n2, +t3, +n3}:
      if_b(SearchBuckets, U32.is_ge(n1, limit),
        _ => SearchBuckets{t1, n1, t2, n2, t3, n3},
        _ =>
          +name_hit = Bool.or(String.is_empty(q_lo), String.contains(String.to_lower(DeclInfo.name(d)), q_lo))
          if_b(SearchBuckets, name_hit,
            _ => search_decls_mod(path, layer, path_hit, q_lo, limit, rest,
              SearchBuckets{Con{SymbolHit{path, layer, d}, t1}, U32.inc(n1), t2, n2, t3, n3}),
            _ =>
              +sig_hit = Bool.and(U32.is_lt(n2, limit),
                Bool.or(String.contains(String.to_lower(DeclInfo.ret(d)), q_lo),
                        String.contains(String.to_lower(DeclInfo.sig(d)), q_lo)))
              if_b(SearchBuckets, sig_hit,
                _ => search_decls_mod(path, layer, path_hit, q_lo, limit, rest,
                  SearchBuckets{t1, n1, Con{SymbolHit{path, layer, d}, t2}, U32.inc(n2), t3, n3}),
                _ => if_b(SearchBuckets, Bool.and(path_hit, U32.is_lt(n3, limit)),
                  _ => search_decls_mod(path, layer, path_hit, q_lo, limit, rest,
                    SearchBuckets{t1, n1, t2, n2, Con{SymbolHit{path, layer, d}, t3}, U32.inc(n3)}),
                  _ => search_decls_mod(path, layer, path_hit, q_lo, limit, rest,
                    SearchBuckets{t1, n1, t2, n2, t3, n3})))))

def search_mods.go(mods: List<&2, ModuleInfo>, +q_lo: String, +fl_lo: String, +limit: U32, acc: SearchBuckets) -> SearchBuckets:
  match mods acc:
    case Nil{} b: b
    case Con{ModuleInfo{+p, _, +ly, _, _, +ds, _}, +rest} SearchBuckets{+t1, +n1, +t2, +n2, +t3, +n3}:
      if_b(SearchBuckets, U32.is_ge(n1, limit),
        _ => SearchBuckets{t1, n1, t2, n2, t3, n3},
        _ => if_b(SearchBuckets, layer_filter_ok(ly, fl_lo),
          _ => search_mods.go(rest, q_lo, fl_lo, limit,
            search_decls_mod(p, ly, String.contains(String.to_lower(p), q_lo), q_lo, limit, ds,
              SearchBuckets{t1, n1, t2, n2, t3, n3})),
          _ => search_mods.go(rest, q_lo, fl_lo, limit, SearchBuckets{t1, n1, t2, n2, t3, n3})))

def merge_search_buckets(b: SearchBuckets, limit: U32) -> List<&2, SymbolHit>:
  SearchBuckets{t1, _, t2, _, t3, _} = b
  List.take(&2, SymbolHit,
    List.append(&2, SymbolHit, List.reverse(&2, SymbolHit, t1),
      List.append(&2, SymbolHit, List.reverse(&2, SymbolHit, t2), List.reverse(&2, SymbolHit, t3))),
    U32.to_nat(limit))

def search_atlas(mods: List<&2, ModuleInfo>, +query: String, +layer: String, +limit: U32) -> List<&2, SymbolHit>:
  if_b(List<&2, SymbolHit>, U32.is_zero(limit), _ => Nil{},
    _ => merge_search_buckets(
      search_mods.go(mods, String.to_lower(String.trim(query)), String.to_lower(String.trim(layer)),
        limit, SearchBuckets{Nil{}, 0, Nil{}, 0, Nil{}, 0}), limit))

# ----------------------------------------------------------------------------
# 7. Cross-Category Connection Explorer (`compare_modules`, `discover_top_bridges`)
# ----------------------------------------------------------------------------

def has_direct_import(+ma: ModuleInfo, +mb: ModuleInfo) -> Bool:
  Bool.or(str_in_list(ModuleInfo.path(mb), ModuleInfo.imports(ma)),
          str_in_list(ModuleInfo.path(ma), ModuleInfo.imports(mb)))
def filter_non_base(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: Nil{}
    case Con{+h, +t}:
      if_b(List<&2, String>, String.eq(h, "Base"), _ => filter_non_base(t), _ => Con{h, filter_non_base(t)})
def shared_mod_imports(+ma: ModuleInfo, +mb: ModuleInfo) -> List<&2, String>:
  filter_non_base(str_intersect(ModuleInfo.imports(ma), ModuleInfo.imports(mb)))
def type_names_of(decls: List<&2, DeclInfo>) -> List<&2, String>:
  match decls:
    case Nil{}: Nil{}
    case Con{DeclInfo{DeclType{}, +nm, _, _, _}, +rest}:
      if_b(List<&2, String>, Nat.is_ge(String.length(nm), 3n), _ => Con{nm, type_names_of(rest)}, _ => type_names_of(rest))
    case Con{DeclInfo{DeclDef{}, _, _, _, _}, rest}: type_names_of(rest)

def take_producers(decls: List<&2, DeclInfo>, +via: String, rem: Nat) -> List<&2, String>:
  match decls rem:
    case Nil{} _: Nil{}
    case _ 0n: Nil{}
    case Con{DeclInfo{DeclDef{}, +nm, _, _, +rt}, +rest} Succ{+r}:
      if_b(List<&2, String>, Bool.and(Bool.not(String.is_empty(rt)), String.contains(rt, via)),
        _ => Con{nm, take_producers(rest, via, r)}, _ => take_producers(rest, via, Succ{r}))
    case Con{DeclInfo{DeclType{}, _, _, _, _}, rest} Succ{r}: take_producers(rest, via, Succ{r})
def take_consumers(decls: List<&2, DeclInfo>, +via: String, rem: Nat) -> List<&2, String>:
  match decls rem:
    case Nil{} _: Nil{}
    case _ 0n: Nil{}
    case Con{DeclInfo{DeclDef{}, +nm, _, sg, _}, +rest} Succ{+r}:
      if_b(List<&2, String>, String.contains(sig_params_only(sg), via),
        _ => Con{nm, take_consumers(rest, via, r)}, _ => take_consumers(rest, via, Succ{r}))
    case Con{DeclInfo{DeclType{}, _, _, _, _}, rest} Succ{r}: take_consumers(rest, via, Succ{r})
def pair_one_prod(+from_mod: String, +to_mod: String, +via: String, +p: String, cons: List<&2, String>, rem: Nat) -> List<&2, BridgeArrow>:
  match cons rem:
    case Nil{} _: Nil{}
    case _ 0n: Nil{}
    case Con{c, cs} 1n+r: Con{BridgeArrow{from_mod, p, via, to_mod, c}, pair_one_prod(from_mod, to_mod, via, p, cs, r)}
def pair_arrows_for_via(+from_mod: String, +to_mod: String, +via: String, prods: List<&2, String>, +cons: List<&2, String>, rem: Nat) -> List<&2, BridgeArrow>:
  match prods rem:
    case Nil{} _: Nil{}
    case _ 0n: Nil{}
    case Con{p, ps} Succ{+r}:
      +batch = pair_one_prod(from_mod, to_mod, via, p, cons, Nat.min(2n, Succ{r}))
      +used = List.length(&2, BridgeArrow, batch)
      List.append(&2, BridgeArrow, batch, pair_arrows_for_via(from_mod, to_mod, via, ps, cons, Nat.sub(Succ{r}, used)))
def find_arrows_dir.go(+ma: ModuleInfo, +mb: ModuleInfo, vias: List<&2, String>, rem: Nat) -> List<&2, BridgeArrow>:
  match vias rem:
    case Nil{} _: Nil{}
    case _ 0n: Nil{}
    case Con{+via, +rest} Succ{+r}:
      if_b(List<&2, BridgeArrow>, String.is_empty(via),
        _ => find_arrows_dir.go(ma, mb, rest, Succ{r}),
        _ =>
          +prods = take_producers(ModuleInfo.decls(ma), via, 3n)
          if_b(List<&2, BridgeArrow>, List.is_empty(&2, String, prods),
            _ => find_arrows_dir.go(ma, mb, rest, Succ{r}),
            _ =>
              +cons = take_consumers(ModuleInfo.decls(mb), via, 3n)
              if_b(List<&2, BridgeArrow>, List.is_empty(&2, String, cons),
                _ => find_arrows_dir.go(ma, mb, rest, Succ{r}),
                _ =>
                  +found = pair_arrows_for_via(ModuleInfo.path(ma), ModuleInfo.path(mb), via, prods, cons, Nat.min(3n, Succ{r}))
                  +used = List.length(&2, BridgeArrow, found)
                  List.append(&2, BridgeArrow, found, find_arrows_dir.go(ma, mb, rest, Nat.sub(Succ{r}, used))))))
def find_arrows_dir(+ma: ModuleInfo, +mb: ModuleInfo, +shared_c: List<&2, String>) -> List<&2, BridgeArrow>:
  find_arrows_dir.go(ma, mb, str_dedup(List.append(&2, String, shared_c, type_names_of(ModuleInfo.decls(ma)))), 12n)

def compare_modules(+ma: ModuleInfo, +mb: ModuleInfo) -> PairOverlap:
  +direct = has_direct_import(ma, mb)
  +shared_i = shared_mod_imports(ma, mb)
  +shared_c = str_intersect(ModuleInfo.concepts(ma), ModuleInfo.concepts(mb))
  +arrows_ab = find_arrows_dir(ma, mb, shared_c)
  +arrows_ba = find_arrows_dir(mb, ma, shared_c)
  +a_cnt = U32.add(list_len_u32(BridgeArrow, arrows_ab), list_len_u32(BridgeArrow, arrows_ba))
  +score = U32.add(U32.mul(list_len_u32(String, shared_c), 4),
    U32.add(U32.mul(list_len_u32(String, shared_i), 2), U32.mul(a_cnt, 3)))
  PairOverlap{ModuleInfo.path(ma), ModuleInfo.path(mb), direct, shared_i, shared_c, arrows_ab, arrows_ba, score}

def overlap_before(a: PairOverlap, b: PairOverlap) -> Bool:
  PairOverlap{+ma1, +mb1, _, _, _, _, _, +s1} = a
  PairOverlap{+ma2, +mb2, _, _, _, _, _, +s2} = b
  if_b(Bool, U32.is_gt(s1, s2), _ => True{},
    _ => if_b(Bool, U32.is_lt(s1, s2), _ => False{},
      _ => if_b(Bool, String.eq(ma1, ma2), _ => String.is_le(mb1, mb2), _ => String.is_le(ma1, ma2))))

def compare_focus_peers(+fm: ModuleInfo, peers: List<&2, ModuleInfo>, +only_unbridged: Bool) -> List<&2, PairOverlap>:
  match peers:
    case Nil{}: Nil{}
    case Con{+m, +rest}:
      if_b(List<&2, PairOverlap>, String.eq(ModuleInfo.path(fm), ModuleInfo.path(m)),
        _ => compare_focus_peers(fm, rest, only_unbridged),
        _ => if_b(List<&2, PairOverlap>, Bool.and(only_unbridged, has_direct_import(fm, m)),
          _ => compare_focus_peers(fm, rest, only_unbridged),
          _ =>
            +ov = compare_modules(fm, m)
            if_b(List<&2, PairOverlap>, U32.is_zero(PairOverlap.score(ov)),
              _ => compare_focus_peers(fm, rest, only_unbridged),
              _ => Con{ov, compare_focus_peers(fm, rest, only_unbridged)})))

type ScoredPair is Data:
  ScoredPair{ma: ModuleInfo, mb: ModuleInfo, cross_layer: Bool, pre: U32}

def scored_pair_before(a: ScoredPair, b: ScoredPair) -> Bool:
  ScoredPair{+ma1, +mb1, +x1, +p1} = a
  ScoredPair{+ma2, +mb2, +x2, +p2} = b
  if_b(Bool, U32.is_gt(p1, p2), _ => True{},
    _ => if_b(Bool, U32.is_lt(p1, p2), _ => False{},
      _ => if_b(Bool, Bool.and(x1, Bool.not(x2)), _ => True{},
        _ => if_b(Bool, Bool.and(x2, Bool.not(x1)), _ => False{},
          _ => if_b(Bool, String.eq(ModuleInfo.path(ma1), ModuleInfo.path(ma2)),
            _ => String.is_le(ModuleInfo.path(mb1), ModuleInfo.path(mb2)),
            _ => String.is_le(ModuleInfo.path(ma1), ModuleInfo.path(ma2)))))))

def collect_pairs_with(+ma: ModuleInfo, others: List<&2, ModuleInfo>, +only_unbridged: Bool, +acc: List<&2, ScoredPair>) -> List<&2, ScoredPair>:
  match others:
    case Nil{}: acc
    case Con{+mb, +rest}:
      if_b(List<&2, ScoredPair>, Bool.and(only_unbridged, has_direct_import(ma, mb)),
        _ => collect_pairs_with(ma, rest, only_unbridged, acc),
        _ =>
          +pre = U32.add(U32.mul(list_len_u32(String, str_intersect(ModuleInfo.concepts(ma), ModuleInfo.concepts(mb))), 4),
                         U32.mul(list_len_u32(String, shared_mod_imports(ma, mb)), 2))
          if_b(List<&2, ScoredPair>, U32.is_zero(pre),
            _ => collect_pairs_with(ma, rest, only_unbridged, acc),
            _ => collect_pairs_with(ma, rest, only_unbridged,
              Con{ScoredPair{ma, mb, Bool.not(String.eq(ModuleInfo.layer(ma), ModuleInfo.layer(mb))), pre}, acc})))

def collect_all_pairs(mods: List<&2, ModuleInfo>, +only_unbridged: Bool, acc: List<&2, ScoredPair>) -> List<&2, ScoredPair>:
  match mods:
    case Nil{}: acc
    case Con{+ma, +rest}: collect_all_pairs(rest, only_unbridged, collect_pairs_with(ma, rest, only_unbridged, acc))

def eval_scored_pairs(ps: List<&2, ScoredPair>) -> List<&2, PairOverlap>:
  match ps:
    case Nil{}: Nil{}
    case Con{ScoredPair{ma, mb, _, _}, rest}: Con{compare_modules(ma, mb), eval_scored_pairs(rest)}

def discover_focus(ms: List<&2, ModuleInfo>, +only_unbridged: Bool, lim_nat: Nat, mb: Maybe<&2, ModuleInfo>) -> List<&2, PairOverlap>:
  match mb:
    case None{}: Nil{}
    case Some{fm}: List.take(&2, PairOverlap, List.sort(~PairOverlap, ~overlap_before, compare_focus_peers(fm, ms, only_unbridged)), lim_nat)

def discover_top_bridges(mods: List<&2, ModuleInfo>, +focus: String, +only_unbridged: Bool, +limit: U32) -> List<&2, PairOverlap>:
  +ms = mods
  if_b(List<&2, PairOverlap>, U32.is_zero(limit), _ => Nil{},
    _ =>
      +f_trim = String.trim(focus)
      +lim_nat = U32.to_nat(limit)
      if_b(List<&2, PairOverlap>, String.is_empty(f_trim),
        _ =>
          +top_cands = List.take(&2, ScoredPair,
            List.sort(~ScoredPair, ~scored_pair_before, collect_all_pairs(ms, only_unbridged, Nil{})),
            Nat.max(Nat.mul(lim_nat, 4n), 48n))
          List.take(&2, PairOverlap, List.sort(~PairOverlap, ~overlap_before, eval_scored_pairs(top_cands)), lim_nat),
        _ => discover_focus(ms, only_unbridged, lim_nat, find_module(ms, f_trim))))

# ----------------------------------------------------------------------------
# 8. Kernel-Checked Zero-Axiom Self-Verification Proofs (`{==}`)
# ----------------------------------------------------------------------------

def sample_mod_forcing_src() -> String:
  "import Base\nimport ../kernel/rationals.bend as B\n" ++
  "import ../kernel/syntactic_forcing.bend as SF\n# comment\n" ++
  "type WitnessTower is Data:\n  MkWT{}\n" ++
  "def mk_frame(\n  x: B.Q,\n  f: Nat -> Nat\n) -> SF.ForcingFrame:\n  body\n" ++
  "def unit_val() -> B.Q: B.Q.one()\n"

def sample_mod_reflect_src() -> String:
  "import Base\nimport ./rationals.bend as B\n" ++
  "type ScaleCert is Data:\n  MkSC{}\n" ++
  "def reflect_frame(F: SF.ForcingFrame, mu: B.PosQ) -> ScaleTower:\n  body\n"

def first_arrow_sig(xs: List<&2, BridgeArrow>) -> String:
  match xs:
    case Nil{}: ""
    case Con{BridgeArrow{_, fd, via, _, td}, _}: fd ++ "->" ++ via ++ "->" ++ td
def first_hit_name(xs: List<&2, SymbolHit>) -> String:
  match xs:
    case Nil{}: ""
    case Con{SymbolHit{_, _, DeclInfo{_, nm, _, _, _}}, _}: nm
def maybe_decl_ret(mb: Maybe<&2, DeclInfo>) -> String:
  match mb:
    case None{}: ""
    case Some{DeclInfo{_, _, _, _, r}}: r
def maybe_mod_path(mb: Maybe<&2, ModuleInfo>) -> String:
  match mb:
    case None{}: ""
    case Some{m}: ModuleInfo.path(m)
def layer_stats_brief(st: LayerStats) -> String:
  LayerStats{k, s, t, _, _, _, _, tm, td, _} = st
  U32.show(k) ++ "," ++ U32.show(s) ++ "," ++ U32.show(t) ++ "," ++ U32.show(tm) ++ "," ++ U32.show(td)

def summarize_parse(m: ModuleInfo) -> String:
  ModuleInfo{_, st, ly, ln, imps, +ds, cs} = m
  ly ++ "|" ++ st ++ "|" ++ U32.show(ln) ++ "|" ++ U32.show(list_len_u32(DeclInfo, ds)) ++ "|" ++
  maybe_decl_ret(List.get(&2, DeclInfo, ds, 1n)) ++ "|" ++ maybe_decl_ret(List.get(&2, DeclInfo, ds, 2n)) ++ "|" ++
  Bool.show(str_in_list("kernel/rationals.bend", imps)) ++ "|" ++ Bool.show(str_in_list("ForcingFrame", cs))

def summarize_overlap(ov: PairOverlap) -> String:
  PairOverlap{_, _, dir, si, sc, ab, _, sc_u32} = ov
  Bool.show(dir) ++ "|" ++ Bool.show(str_in_list("kernel/rationals.bend", si)) ++ "|" ++
  Bool.show(str_in_list("ForcingFrame", sc)) ++ "|" ++ first_arrow_sig(ab) ++ "|" ++ U32.show(sc_u32)

def fixture_atlas() -> List<&2, ModuleInfo>:
  [
    ModuleInfo{"kernel/scales.bend", "scales", "kernel", 40, ["Base", "kernel/rationals.bend"],
      [DeclInfo{DeclType{}, "ScaleTower", 5, "type ScaleTower is Type:", ""},
       DeclInfo{DeclDef{}, "mk_tower", 12, "def mk_tower(x: B.Q) -> ScaleTower:", "ScaleTower"}],
      ["ScaleTower", "B.Q"]},
    ModuleInfo{"stdlib/scale_reflection.bend", "scale_reflection", "stdlib", 80,
      ["Base", "kernel/rationals.bend", "kernel/scales.bend"],
      [DeclInfo{DeclDef{}, "reflect_tower", 20, "def reflect_tower(T: Sc.ScaleTower) -> IsScaleReflecting:", "IsScaleReflecting"}],
      ["ScaleTower", "IsScaleReflecting", "B.Q"]},
    ModuleInfo{"ToE/higgs/higgs.bend", "higgs", "ToE", 60, ["Base", "kernel/rationals.bend"],
      [DeclInfo{DeclDef{}, "higgs_tower", 15, "def higgs_tower(T: ScaleTower, m: B.Q) -> Higgs:", "Higgs"}],
      ["ScaleTower", "Higgs", "B.Q"]}
  ]

def summarize_atlas(+ms: List<&2, ModuleInfo>) -> String:
  first_hit_name(search_atlas(ms, "reflect", "stdlib", 5)) ++ "|" ++
  first_hit_name(search_atlas(ms, "scaletower", "ToE", 5)) ++ "|" ++
  maybe_mod_path(find_module(ms, "scale_reflection")) ++ "|" ++
  U32.show(list_len_u32(PairOverlap, discover_top_bridges(ms, "", True{}, 5))) ++ "|" ++
  U32.show(list_len_u32(PairOverlap, discover_top_bridges(ms, "scale_reflection", True{}, 5))) ++ "|" ++
  layer_stats_brief(layer_counts(ms)) ++ "|" ++
  format_import_snippet("stdlib", "kernel/syntactic_forcing.bend") ++ "|" ++
  format_import_snippet("ToE", "kernel/rationals.bend")

# Self-check 1: `parse_bend_module` (multi-line ret skipping inner `->`, inline-body ret, resolved import, concepts).
def proof_parse_bend_module() ->
  {summarize_parse(parse_bend_module("stdlib/demo_forcing.bend", sample_mod_forcing_src())) ==
    "stdlib|demo_forcing|12|3|SF.ForcingFrame|B.Q|True|True" : String}:
  {==}

# Self-check 2: `compare_modules` (cross-layer shared import, concept, composable bridge arrow, exact score = 9).
def proof_compare_modules() ->
  {summarize_overlap(compare_modules(
    parse_bend_module("stdlib/demo_forcing.bend", sample_mod_forcing_src()),
    parse_bend_module("kernel/demo_reflect.bend", sample_mod_reflect_src()))) ==
    "False|True|True|mk_frame->ForcingFrame->reflect_frame|9" : String}:
  {==}

# Self-check 3: `search_atlas`, `find_module`, `discover_top_bridges` (global + focused unbridged), `layer_counts`, `format_import_snippet`.
def proof_search_and_discovery() ->
  {summarize_atlas(fixture_atlas()) ==
    "reflect_tower|higgs_tower|stdlib/scale_reflection.bend|2|1|1,1,1,3,4|import ../kernel/syntactic_forcing.bend as SF|import ../../kernel/rationals.bend as B" : String}:
  {==}
