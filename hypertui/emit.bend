import Base
import ./ast.bend as Ast
import ./env.bend as Env
import ./engine.bend as Engine

# ============================================================================
# Theory of N — Bend 2 Code Generator (`n/emit.bend`)
#
# 100% pure Bend 2, ALL `is Data` types, ZERO `@unsafe`, ZERO `?TODO`,
# mandatory structural/fuel termination.
#
# Emits verified, zero-axiom Bend 2 source targeting `kernel/rationals.bend` (`B`),
# `kernel/polynomials.bend` (`R`), and imported `.n` modules:
#   - `DAlias`   -> type alias `def`
#   - `DData`    -> `type ... is Data/Type:`
#   - `DStruct`  -> `type Name<...> is Data/Type:` + `MkName{...}` + `Name.field`
#   - `DDef`     -> `def` (`~` on leading Type-kinded structs, `+` on Data)
#   - `DWitness` -> helper proof defs + `def` constructing `MkTarget{...}`
#   - `DLaw`     -> `law name:` + `def name(...): <synthesized proof>`
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Helpers & Formatting Utilities
# ----------------------------------------------------------------------------

def if_b(-R: Type, b: Bool, t: Unit -> R, e: Unit -> R) -> R:
  match b:
    case True{}: t(Unit{})
    case False{}: e(Unit{})

def on_maybe(-A: Data, -R: Type, m: Maybe<&2, A>, on_some: @+x: A -> R, on_none: Unit -> R) -> R:
  match m:
    case Some{+x}: on_some(x)
    case None{}: on_none(Unit{})

def on_result(-E: Data, -A: Data, -R: Type, r: Result<&2, &2, E, A>, on_done: @+x: A -> R, on_fail: @+e: E -> R) -> R:
  match r:
    case Done{+x}: on_done(x)
    case Fail{+e}: on_fail(e)

def is_universe_type(ty: Ast.TypeExpr) -> Bool:
  match ty:
    case Ast.TName{+n}:
      Bool.or(String.eq(n, "Type"), String.eq(n, "Data"))
    case _: False{}

def relative_ring_import(+mod_name: String) -> String:
  +depth = Env.count_char(Env.module_to_rel_stem(mod_name), '/')
  String.repeat("../", 1n+depth) ++ "kernel/polynomials.bend"

def str_in_list(+s: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{h, t}:
      if_b(Bool, String.eq(s, h), _ => True{}, _ => str_in_list(s, t))

def collect_kernel_pillars(
  pillars: List<&2, String>,
  +mod_name: String,
  +seen: List<&2, String>,
  +acc: List<&2, String>
) -> Engine.Pair2<List<&2, String>, List<&2, String>>:
  match pillars:
    case Nil{}: Engine.Pair2{seen, acc}
    case Con{+p, +rest}:
      if_b(Engine.Pair2<List<&2, String>, List<&2, String>>, str_in_list(p, seen),
        _ => collect_kernel_pillars(rest, mod_name, seen, acc),
        _ =>
          +line = "import " ++ Env.relative_kernel_import(mod_name, p) ++ " as " ++ Env.module_to_bend_alias(p)
          collect_kernel_pillars(rest, mod_name, Con{p, seen}, Con{line, acc}))

def collect_import_lines(decls: List<&2, Ast.Decl>, +mod_name: String, +seen: List<&2, String>, +acc: List<&2, String>) -> List<&2, String>:
  match decls:
    case Nil{}: List.reverse(&2, String, acc)
    case Con{Ast.DImport{+imp}, +rest}:
      +canon = Env.normalize_module_name(imp)
      on_maybe(String, List<&2, String>, Env.canonical_kernel_module(canon),
        +ck =>
          +pr = collect_kernel_pillars(Env.kernel_import_pillars(ck), mod_name, seen, acc)
          +seen2 = Engine.Pair2.fst(List<&2, String>, List<&2, String>, pr)
          +acc2 = Engine.Pair2.snd(List<&2, String>, List<&2, String>, pr)
          collect_import_lines(rest, mod_name, seen2, acc2),
        _ =>
          if_b(List<&2, String>, str_in_list(canon, seen),
            _ => collect_import_lines(rest, mod_name, seen, acc),
            _ =>
              +line = "import " ++ Env.relative_bend_import(mod_name, canon) ++ " as " ++ Env.module_to_bend_alias(canon)
              collect_import_lines(rest, mod_name, Con{canon, seen}, Con{line, acc})))
    case Con{_, rest}:
      collect_import_lines(rest, mod_name, seen, acc)

def emit_header(+mod_name: String, decls: List<&2, Ast.Decl>) -> String:
  +base_line = "import " ++ Env.relative_base_import(mod_name) ++ " as B"
  +ring_line = "import " ++ relative_ring_import(mod_name) ++ " as R"
  +nat_line = "import " ++ Env.relative_kernel_import(mod_name, "Kernel.Naturals") ++ " as KN"
  +imp_lines = collect_import_lines(decls, mod_name, Con{"Kernel.Naturals", Nil{}}, Nil{})
  String.join(Con{"import Base", Con{base_line, Con{ring_line, Con{nat_line, imp_lines}}}}, "\n")

def param_names(ps: List<&2, Ast.Param>) -> List<&2, String>:
  match ps:
    case Nil{}: Nil{}
    case Con{Ast.Param{n, _, _}, rest}:
      Con{Engine.sanitize_ident(n), param_names(rest)}

# Emit type-declaration parameters `<...>` for `type Name<params> is ...:`
def emit_type_params_go(ps: List<&2, Ast.Param>, +ctx: Engine.EmitCtx) -> List<&2, String>:
  match ps:
    case Nil{}: Nil{}
    case Con{Ast.Param{+n, +ty, _}, rest}:
      +sn = Engine.sanitize_ident(n)
      +ts = Engine.emit_type(ctx, ty)
      +one = if_b(String, is_universe_type(ty),
               _ => "-" ++ sn ++ ": " ++ ts,
               _ => sn ++ ": " ++ ts)
      +ctx2 = Engine.EmitCtx.add_local(ctx, n, ty)
      Con{one, emit_type_params_go(rest, ctx2)}

def emit_type_params(+ctx: Engine.EmitCtx, ps: List<&2, Ast.Param>) -> String:
  +xs = emit_type_params_go(ps, ctx)
  if_b(String, List.is_empty(&2, String, xs),
    _ => "",
    _ => "<" ++ String.join(xs, ", ") ++ ">")

# Emit function `def` parameters (leading `~` for template-eligible Type-kinded
# structs/categories, `-` for Type/Data universe params, `+` for Data-kinded params)
def emit_def_params_go(
  ps: List<&2, Ast.Param>,
  +env: Env.Env,
  +ntilde: Nat,
  +idx: Nat,
  +ctx: Engine.EmitCtx
) -> Engine.Pair2<List<&2, String>, Engine.EmitCtx>:
  match ps:
    case Nil{}: Engine.Pair2{Nil{}, ctx}
    case Con{Ast.Param{+n, +ty, _}, rest}:
      +sn = Engine.sanitize_ident(n)
      +ts = Engine.emit_type(ctx, ty)
      +pfx = if_b(String, Nat.is_lt(idx, ntilde),
               _ => "~",
               _ => if_b(String, is_universe_type(ty),
                 _ => "-",
                 _ => if_b(String, Engine.is_param_data_kinded(env, ty),
                   _ => "+",
                   _ => "")))
      +one = pfx ++ sn ++ ": " ++ ts
      +ctx2 = Engine.EmitCtx.add_local(ctx, n, ty)
      +tail_pr = emit_def_params_go(rest, env, ntilde, 1n+idx, ctx2)
      +tail_xs = Engine.Pair2.fst(List<&2, String>, Engine.EmitCtx, tail_pr)
      +ctx_end = Engine.Pair2.snd(List<&2, String>, Engine.EmitCtx, tail_pr)
      Engine.Pair2{Con{one, tail_xs}, ctx_end}

# Emit `def` parameters with NO `~` prefix (for struct accessors and law helpers where
# params are matched directly)
def emit_plain_def_params_go(
  ps: List<&2, Ast.Param>,
  +env: Env.Env,
  +ctx: Engine.EmitCtx
) -> Engine.Pair2<List<&2, String>, Engine.EmitCtx>:
  emit_def_params_go(ps, env, 0n, 0n, ctx)

# Emit `law` `for` clauses (`for ~x: T`, `for -A: Data`, `for +x: T`, `for h: T`)
def emit_law_for_lines_go(
  ps: List<&2, Ast.Param>,
  +env: Env.Env,
  +ntilde: Nat,
  +idx: Nat,
  +ctx: Engine.EmitCtx
) -> Engine.Pair2<List<&2, String>, Engine.EmitCtx>:
  match ps:
    case Nil{}: Engine.Pair2{Nil{}, ctx}
    case Con{Ast.Param{+n, +ty, _}, rest}:
      +sn = Engine.sanitize_ident(n)
      +ts = Engine.emit_type(ctx, ty)
      +pfx = if_b(String, Nat.is_lt(idx, ntilde),
               _ => "~",
               _ => if_b(String, is_universe_type(ty),
                 _ => "-",
                 _ => if_b(String, Engine.is_param_data_kinded(env, ty),
                   _ => "+",
                   _ => "")))
      +line = "  for " ++ pfx ++ sn ++ ": " ++ ts
      +ctx2 = Engine.EmitCtx.add_local(ctx, n, ty)
      +tail_pr = emit_law_for_lines_go(rest, env, ntilde, 1n+idx, ctx2)
      +tail_xs = Engine.Pair2.fst(List<&2, String>, Engine.EmitCtx, tail_pr)
      +ctx_end = Engine.Pair2.snd(List<&2, String>, Engine.EmitCtx, tail_pr)
      Engine.Pair2{Con{line, tail_xs}, ctx_end}

# ----------------------------------------------------------------------------
# 1. `DAlias` and `DData` Emission
# ----------------------------------------------------------------------------

def emit_alias(+env: Env.Env, +mod_name: String, +name: String, +params: List<&2, Ast.Param>, +target: Ast.TypeExpr) -> String:
  +ctx0 = {Engine.EmitCtx{env, mod_name, Nil{}, Nil{}} : Engine.EmitCtx}
  +nt = Engine.count_leading_templates(env, params)
  +pr = emit_def_params_go(params, env, nt, 0n, ctx0)
  +ps_s = Engine.Pair2.fst(List<&2, String>, Engine.EmitCtx, pr)
  +ctx1 = Engine.Pair2.snd(List<&2, String>, Engine.EmitCtx, pr)
  +ret_k = if_b(String, Bool.or(is_universe_type(target), Env.Env.is_type_kinded(env, target)), _ => "Type", _ => "Data")
  +tgt_s = Engine.emit_type(ctx1, target)
  "def " ++ Engine.sanitize_ident(name) ++ "(" ++ String.join(ps_s, ", ") ++ ") -> " ++ ret_k ++ ":\n  " ++ tgt_s

def ctor_params_has_type(+env: Env.Env, ps: List<&2, Ast.Param>) -> Bool:
  match ps:
    case Nil{}: False{}
    case Con{Ast.Param{_, ty, _}, rest}:
      Bool.or(Env.Env.is_type_kinded(env, ty), ctor_params_has_type(env, rest))

def ctors_has_type(+env: Env.Env, cs: List<&2, Ast.CtorDecl>) -> Bool:
  match cs:
    case Nil{}: False{}
    case Con{Ast.CtorDecl{_, ps, _}, rest}:
      Bool.or(ctor_params_has_type(env, ps), ctors_has_type(env, rest))

def emit_ctor_fields_go(ps: List<&2, Ast.Param>, +ctx: Engine.EmitCtx) -> List<&2, String>:
  match ps:
    case Nil{}: Nil{}
    case Con{Ast.Param{+n, +ty, _}, rest}:
      +one = Engine.sanitize_ident(n) ++ ": " ++ Engine.emit_type(ctx, ty)
      +ctx2 = Engine.EmitCtx.add_local(ctx, n, ty)
      Con{one, emit_ctor_fields_go(rest, ctx2)}

def emit_ctors_go(cs: List<&2, Ast.CtorDecl>, +ctx: Engine.EmitCtx) -> List<&2, String>:
  match cs:
    case Nil{}: Nil{}
    case Con{Ast.CtorDecl{cn, cps, _}, rest}:
      +fs = emit_ctor_fields_go(cps, ctx)
      +line = "  " ++ Engine.sanitize_ident(cn) ++ "{" ++ String.join(fs, ", ") ++ "}"
      Con{line, emit_ctors_go(rest, ctx)}

def emit_data(+env: Env.Env, +mod_name: String, +name: String, +params: List<&2, Ast.Param>, +ctors: List<&2, Ast.CtorDecl>) -> String:
  +ctx0 = {Engine.EmitCtx{env, mod_name, Nil{}, Nil{}} : Engine.EmitCtx}
  +tp_s = emit_type_params(ctx0, params)
  +ctx1 = {Engine.EmitCtx{env, mod_name, Env.Env.params_to_locals(params), Nil{}} : Engine.EmitCtx}
  +kind_s = if_b(String, ctors_has_type(env, ctors), _ => "Type", _ => "Data")
  +clines = emit_ctors_go(ctors, ctx1)
  "type " ++ Engine.sanitize_ident(name) ++ tp_s ++ " is " ++ kind_s ++ ":\n" ++ String.join(clines, "\n")

# ----------------------------------------------------------------------------
# 2. `DStruct` (`structure` / `category`) + `MkName` + `Name.field` Accessors
# ----------------------------------------------------------------------------

def emit_struct_fields_go(fs: List<&2, Ast.FieldDecl>, +ctx: Engine.EmitCtx) -> List<&2, String>:
  match fs:
    case Nil{}: Nil{}
    case Con{Ast.FieldDecl{+fn, +fty}, rest}:
      +one = "    " ++ Engine.sanitize_ident(fn) ++ ": " ++ Engine.emit_type(ctx, fty)
      +ctx2 = Engine.EmitCtx.add_local(ctx, fn, fty)
      Con{one, emit_struct_fields_go(rest, ctx2)}

def mk_wild_pattern(+total: Nat, +target_idx: Nat, +cur: Nat) -> List<&2, String>:
  match total:
    case 0n: Nil{}
    case 1n+rem:
      +one = if_b(String, Nat.is_eq(cur, target_idx), _ => "_fld", _ => "_")
      Con{one, mk_wild_pattern(rem, target_idx, 1n+cur)}

def build_prior_rewrites(
  fs: List<&2, Ast.FieldDecl>,
  +sname: String,
  +pfx_args_s: String,
  +stop_idx: Nat,
  +cur_idx: Nat
) -> List<&2, Engine.Pair2<String, String>>:
  match fs:
    case Nil{}: Nil{}
    case Con{Ast.FieldDecl{+fn, _}, +rest}:
      if_b(List<&2, Engine.Pair2<String, String>>, Nat.is_lt(cur_idx, stop_idx),
        _ =>
          +rep = sname ++ "." ++ Engine.sanitize_ident(fn) ++ "(" ++ pfx_args_s ++ ")"
          Con{Engine.Pair2{fn, rep}, build_prior_rewrites(rest, sname, pfx_args_s, stop_idx, 1n+cur_idx)},
        _ => Nil{})

def build_prior_locals(
  fs: List<&2, Ast.FieldDecl>,
  +stop_idx: Nat,
  +cur_idx: Nat,
  +acc: List<&2, Env.Pair2<String, Ast.TypeExpr>>
) -> List<&2, Env.Pair2<String, Ast.TypeExpr>>:
  match fs:
    case Nil{}: acc
    case Con{Ast.FieldDecl{fn, fty}, +rest}:
      if_b(List<&2, Env.Pair2<String, Ast.TypeExpr>>, Nat.is_lt(cur_idx, stop_idx),
        _ => build_prior_locals(rest, stop_idx, 1n+cur_idx, Con{Env.Pair2{fn, fty}, acc}),
        _ => acc)

def emit_one_accessor(
  +env: Env.Env,
  +mod_name: String,
  +sname: String,
  +is_tk: Bool,
  +params: List<&2, Ast.Param>,
  +all_fields: List<&2, Ast.FieldDecl>,
  +total_fields: Nat,
  +idx: Nat,
  field: Ast.FieldDecl
) -> String:
  Ast.FieldDecl{+fn, +fty} = field
  +sfn = Engine.sanitize_ident(fn)
  +pnames = param_names(params)
  +self_ty_s = if_b(String, List.is_empty(&2, String, pnames),
                 _ => sname,
                 _ => sname ++ "<" ++ String.join(pnames, ", ") ++ ">")
  +self_param = if_b(String, is_tk,
                  _ => "_self: " ++ self_ty_s,
                  _ => "+_self: " ++ self_ty_s)
  +pfx_args = List.append(&2, String, pnames, Con{"_self", Nil{}})
  +pfx_args_s = String.join(pfx_args, ", ")
  +rewrites = build_prior_rewrites(all_fields, sname, pfx_args_s, idx, 0n)
  +ctx_p = {Engine.EmitCtx{env, mod_name, Nil{}, Nil{}} : Engine.EmitCtx}
  +p_pr = emit_plain_def_params_go(params, env, ctx_p)
  +p_strs = Engine.Pair2.fst(List<&2, String>, Engine.EmitCtx, p_pr)
  +base_locals = build_prior_locals(all_fields, idx, 0n, Env.Env.params_to_locals(params))
  +ctx_f = {Engine.EmitCtx{env, mod_name, base_locals, rewrites} : Engine.EmitCtx}
  +peeled = Engine.peel_leading_binders(fty)
  +fparams = Engine.Pair2.fst(List<&2, Ast.Param>, Ast.TypeExpr, peeled)
  +ret_ty = Engine.Pair2.snd(List<&2, Ast.Param>, Ast.TypeExpr, peeled)
  +fp_pr = emit_plain_def_params_go(fparams, env, ctx_f)
  +fp_strs = Engine.Pair2.fst(List<&2, String>, Engine.EmitCtx, fp_pr)
  +ctx_ret = Engine.Pair2.snd(List<&2, String>, Engine.EmitCtx, fp_pr)
  +ret_s = Engine.emit_type(ctx_ret, ret_ty)
  +all_sig_params = List.append(&2, String, p_strs, Con{self_param, fp_strs})
  +pat_s = "Mk" ++ sname ++ "{" ++ String.join(mk_wild_pattern(total_fields, idx, 0n), ", ") ++ "}"
  +fp_names = param_names(fparams)
  +body_s = if_b(String, List.is_empty(&2, String, fp_names),
              _ => "_fld",
              _ => "_fld(" ++ String.join(fp_names, ", ") ++ ")")
  "def " ++ sname ++ "." ++ sfn ++ "(" ++ String.join(all_sig_params, ", ") ++ ") -> " ++ ret_s ++ ":\n"
  ++ "  match _self:\n"
  ++ "    case " ++ pat_s ++ ":\n"
  ++ "      " ++ body_s

def emit_struct_accessors(
  fs: List<&2, Ast.FieldDecl>,
  +env: Env.Env,
  +mod_name: String,
  +sname: String,
  +is_tk: Bool,
  +params: List<&2, Ast.Param>,
  +all_fields: List<&2, Ast.FieldDecl>,
  +total_fields: Nat,
  +idx: Nat
) -> List<&2, String>:
  match fs:
    case Nil{}: Nil{}
    case Con{f, rest}:
      +one = emit_one_accessor(env, mod_name, sname, is_tk, params, all_fields, total_fields, idx, f)
      Con{one, emit_struct_accessors(rest, env, mod_name, sname, is_tk, params, all_fields, total_fields, 1n+idx)}

def emit_struct(+env: Env.Env, +mod_name: String, +name: String, +params: List<&2, Ast.Param>, +fields: List<&2, Ast.FieldDecl>) -> String:
  +sname = Engine.sanitize_ident(name)
  +is_tk = on_maybe(Env.StructInfo, Bool, Env.Env.find_struct(env, name),
             +si => Env.Env.struct_is_type_kinded(env, si),
             _ => True{})
  +kind_s = if_b(String, is_tk, _ => "Type", _ => "Data")
  +ctx0 = {Engine.EmitCtx{env, mod_name, Nil{}, Nil{}} : Engine.EmitCtx}
  +tp_s = emit_type_params(ctx0, params)
  +ctx1 = {Engine.EmitCtx{env, mod_name, Env.Env.params_to_locals(params), Nil{}} : Engine.EmitCtx}
  +flines = emit_struct_fields_go(fields, ctx1)
  +ctor_blk = if_b(String, List.is_empty(&2, String, flines),
                _ => "  Mk" ++ sname ++ "{}",
                _ => "  Mk" ++ sname ++ "{\n" ++ String.join(flines, ",\n") ++ "\n  }")
  +type_def = "type " ++ sname ++ tp_s ++ " is " ++ kind_s ++ ":\n" ++ ctor_blk
  +total = List.length(&2, Ast.FieldDecl, fields)
  +accs = emit_struct_accessors(fields, env, mod_name, sname, is_tk, params, fields, total, 0n)
  String.join(Con{type_def, accs}, "\n\n")

# ----------------------------------------------------------------------------
# 3. `DDef` Emission
# ----------------------------------------------------------------------------

def emit_def(+env: Env.Env, +mod_name: String, +name: String, +params: List<&2, Ast.Param>, +ret: Ast.TypeExpr, +body: Ast.Expr) -> String:
  +ctx0 = {Engine.EmitCtx{env, mod_name, Nil{}, Nil{}} : Engine.EmitCtx}
  +nt = Engine.count_leading_templates(env, params)
  +pr = emit_def_params_go(params, env, nt, 0n, ctx0)
  +ps_s = Engine.Pair2.fst(List<&2, String>, Engine.EmitCtx, pr)
  +ctx1 = Engine.Pair2.snd(List<&2, String>, Engine.EmitCtx, pr)
  +ret_s = Engine.emit_type(ctx1, ret)
  +hint = Maybe.default(&2, String, Env.Env.type_head_name(env, ret), "")
  +body_s = Engine.emit_expr(ctx1, body, hint)
  "def " ++ Engine.sanitize_ident(name) ++ "(" ++ String.join(ps_s, ", ") ++ ") -> " ++ ret_s ++ ":\n"
  ++ Engine.indent_block(body_s, "  ")

# ----------------------------------------------------------------------------
# 4. `DWitness` Emission (with Auto-Discharged Omitted Law Fields)
# ----------------------------------------------------------------------------

def find_assign(as: List<&2, Ast.FieldAssign>, +fname: String) -> Maybe<&2, Ast.Expr>:
  match as:
    case Nil{}: None{}
    case Con{Ast.FieldAssign{n, val}, rest}:
      if_b(Maybe<&2, Ast.Expr>, String.eq(n, fname), _ => Some{val}, _ => find_assign(rest, fname))

def is_field_in(fs: List<&2, Ast.FieldDecl>, +fname: String) -> Bool:
  match fs:
    case Nil{}: False{}
    case Con{Ast.FieldDecl{n, _}, rest}:
      if_b(Bool, String.eq(n, fname), _ => True{}, _ => is_field_in(rest, fname))

def wrap_lam_params(ps: List<&2, Ast.Param>, +env: Env.Env, +call: String) -> String:
  match ps:
    case Nil{}: call
    case Con{Ast.Param{+n, +ty, _}, rest}:
      +pfx = if_b(String, Engine.is_param_data_kinded(env, ty), _ => "+", _ => "")
      pfx ++ Engine.sanitize_ident(n) ++ " => " ++ wrap_lam_params(rest, env, call)

def emit_witness_fields(
  rem_fields: List<&2, Ast.FieldDecl>,
  +env: Env.Env,
  +mod_name: String,
  +wname: String,
  +wparams: List<&2, Ast.Param>,
  +wnt: Nat,
  +sinfo: Env.StructInfo,
  +target: Ast.TypeExpr,
  +assigns: List<&2, Ast.FieldAssign>,
  +ctx_w: Engine.EmitCtx,
  +helpers_acc: List<&2, String>,
  +fexprs_acc: List<&2, String>
) -> Result<&2, &2, String, Engine.Pair2<List<&2, String>, List<&2, String>>>:
  match rem_fields:
    case Nil{}:
      Done{Engine.Pair2{List.reverse(&2, String, helpers_acc), List.reverse(&2, String, fexprs_acc)}}
    case Con{Ast.FieldDecl{+fn, +fty}, +rest}:
      on_maybe(Ast.Expr, Result<&2, &2, String, Engine.Pair2<List<&2, String>, List<&2, String>>>, find_assign(assigns, fn),
        +val =>
          +hint = Maybe.default(&2, String, Env.Env.type_head_name(env, fty), "")
          +vs = Engine.emit_expr(ctx_w, val, hint)
          emit_witness_fields(rest, env, mod_name, wname, wparams, wnt, sinfo, target, assigns, ctx_w, helpers_acc, Con{vs, fexprs_acc}),
        _ =>
          if_b(Result<&2, &2, String, Engine.Pair2<List<&2, String>, List<&2, String>>>,
            is_field_in(Engine.struct_law_fields(sinfo), fn),
            _ =>
              on_result(String, Engine.Pair2<List<&2, Ast.Param>, Engine.Pair2<Ast.TypeExpr, String>>,
                Result<&2, &2, String, Engine.Pair2<List<&2, String>, List<&2, String>>>,
                Engine.synthesize_witness_field(env, mod_name, wparams, sinfo, target, assigns, Ast.FieldDecl{fn, fty}),
                +syn =>
                  +fparams = Engine.Pair2.fst(List<&2, Ast.Param>, Engine.Pair2<Ast.TypeExpr, String>, syn)
                  +g_pf = Engine.Pair2.snd(List<&2, Ast.Param>, Engine.Pair2<Ast.TypeExpr, String>, syn)
                  +inner_goal = Engine.Pair2.fst(Ast.TypeExpr, String, g_pf)
                  +pf_body = Engine.Pair2.snd(Ast.TypeExpr, String, g_pf)
                  +all_ps = List.append(&2, Ast.Param, wparams, fparams)
                  +hname = Engine.sanitize_ident(wname) ++ "." ++ Engine.sanitize_ident(fn)
                  +ctx_h0 = {Engine.EmitCtx{env, mod_name, Nil{}, Nil{}} : Engine.EmitCtx}
                  +h_pr = emit_def_params_go(all_ps, env, wnt, 0n, ctx_h0)
                  +h_pstrs = Engine.Pair2.fst(List<&2, String>, Engine.EmitCtx, h_pr)
                  +ctx_h1 = Engine.Pair2.snd(List<&2, String>, Engine.EmitCtx, h_pr)
                  +h_ret = Engine.emit_type(ctx_h1, inner_goal)
                  +helper_def = "def " ++ hname ++ "(" ++ String.join(h_pstrs, ", ") ++ ") -> " ++ h_ret ++ ":\n"
                                ++ Engine.indent_block(pf_body, "  ")
                  +w_arg_names = Engine.prepend_tilde_args(wnt, param_names(wparams))
                  +all_arg_names = List.append(&2, String, w_arg_names, param_names(fparams))
                  +call = hname ++ "(" ++ String.join(all_arg_names, ", ") ++ ")"
                  +field_val = if_b(String, List.is_empty(&2, Ast.Param, fparams),
                                 _ => call,
                                 _ => "(" ++ wrap_lam_params(fparams, env, call) ++ ")")
                  emit_witness_fields(rest, env, mod_name, wname, wparams, wnt, sinfo, target, assigns, ctx_w,
                    Con{helper_def, helpers_acc}, Con{field_val, fexprs_acc}),
                +err => Fail{"witness " ++ wname ++ "." ++ fn ++ ": " ++ err}),
            _ => Fail{"witness " ++ wname ++ ": missing required field '" ++ fn ++ "'"}))

def emit_witness(
  +env: Env.Env,
  +mod_name: String,
  +name: String,
  +params: List<&2, Ast.Param>,
  +target: Ast.TypeExpr,
  +assigns: List<&2, Ast.FieldAssign>
) -> Result<&2, &2, String, String>:
  on_maybe(String, Result<&2, &2, String, String>, Env.Env.type_head_name(env, target),
    +sname => on_maybe(Env.StructInfo, Result<&2, &2, String, String>, Env.Env.find_struct(env, sname),
      +sinfo =>
        +ctx0 = {Engine.EmitCtx{env, mod_name, Nil{}, Nil{}} : Engine.EmitCtx}
        +nt = Engine.count_leading_templates(env, params)
        +p_pr = emit_def_params_go(params, env, nt, 0n, ctx0)
        +ps_s = Engine.Pair2.fst(List<&2, String>, Engine.EmitCtx, p_pr)
        +ctx1 = Engine.Pair2.snd(List<&2, String>, Engine.EmitCtx, p_pr)
        +tgt_s = Engine.emit_type(ctx1, target)
        +smod = Engine.struct_mod(sinfo)
        +sn = Env.StructInfo.name(sinfo)
        +ctor_s = if_b(String, Env.is_builtin_mod(smod),
                    _ => if_b(String, String.eq(sn, "HeightLe"),
                           _ => Engine.qual_mod_item(mod_name, smod, "MkHeightLe"),
                           _ => Engine.qual_mod_item(mod_name, smod, sn)),
                    _ => Engine.qual_mod_item(mod_name, smod, "Mk" ++ sn))
        +all_fs = Env.StructInfo.all_fields(sinfo)
        on_result(String, Engine.Pair2<List<&2, String>, List<&2, String>>, Result<&2, &2, String, String>,
          emit_witness_fields(all_fs, env, mod_name, name, params, nt, sinfo, target, assigns, ctx1, Nil{}, Nil{}),
          +pr =>
            +helpers = Engine.Pair2.fst(List<&2, String>, List<&2, String>, pr)
            +fexprs = Engine.Pair2.snd(List<&2, String>, List<&2, String>, pr)
            +ctor_call = if_b(String, List.is_empty(&2, String, fexprs),
                           _ => ctor_s ++ "{}",
                           _ => ctor_s ++ "{\n" ++ Engine.indent_block(String.join(fexprs, ",\n"), "  ") ++ "\n}")
            +wdef = "def " ++ Engine.sanitize_ident(name) ++ "(" ++ String.join(ps_s, ", ") ++ ") -> " ++ tgt_s ++ ":\n"
                    ++ Engine.indent_block(ctor_call, "  ")
            +blocks = List.append(&2, String, helpers, Con{wdef, Nil{}})
            Done{String.join(blocks, "\n\n")},
          +err => Fail{err}),
      _ => Fail{"witness " ++ name ++ ": unknown target structure '" ++ sname ++ "'"}),
    _ => Fail{"witness " ++ name ++ ": cannot resolve target structure type"})

# ----------------------------------------------------------------------------
# 5. `DLaw` Emission (`law name:` + `def name(...): <synthesized proof>`)
# ----------------------------------------------------------------------------

def emit_law(+env: Env.Env, +mod_name: String, +name: String, +params: List<&2, Ast.Param>, +prop: Ast.TypeExpr) -> Result<&2, &2, String, String>:
  +peeled = Engine.peel_leading_binders(prop)
  +peeled_ps = Engine.Pair2.fst(List<&2, Ast.Param>, Ast.TypeExpr, peeled)
  +inner_goal = Engine.Pair2.snd(List<&2, Ast.Param>, Ast.TypeExpr, peeled)
  +all_ps = List.append(&2, Ast.Param, params, peeled_ps)
  on_result(String, String, Result<&2, &2, String, String>,
    Engine.synthesize_proof_in_mod(env, mod_name, all_ps, inner_goal),
    +pf_body =>
      +sn = Engine.sanitize_ident(name)
      +nt = Engine.count_leading_templates(env, all_ps)
      +ctx0 = {Engine.EmitCtx{env, mod_name, Nil{}, Nil{}} : Engine.EmitCtx}
      +for_pr = emit_law_for_lines_go(all_ps, env, nt, 0n, ctx0)
      +for_lines = Engine.Pair2.fst(List<&2, String>, Engine.EmitCtx, for_pr)
      +ctx1 = Engine.Pair2.snd(List<&2, String>, Engine.EmitCtx, for_pr)
      +goal_s = Engine.emit_type(ctx1, inner_goal)
      +law_lines = List.append(&2, String, for_lines, Con{"  " ++ goal_s, Nil{}})
      +law_blk = "law " ++ sn ++ ":\n" ++ String.join(law_lines, "\n")
      +pnames = param_names(all_ps)
      +def_blk = "def " ++ sn ++ "(" ++ String.join(pnames, ", ") ++ "):\n" ++ Engine.indent_block(pf_body, "  ")
      Done{law_blk ++ "\n\n" ++ def_blk},
    +err => Fail{"law " ++ name ++ ": " ++ err})

# ----------------------------------------------------------------------------
# 6. Top-Level Module Emission (`emit_module`)
# ----------------------------------------------------------------------------

def emit_decls(
  decls: List<&2, Ast.Decl>,
  +env: Env.Env,
  +mod_name: String,
  +acc: List<&2, String>
) -> Result<&2, &2, String, String>:
  match decls:
    case Nil{}:
      Done{String.join(List.reverse(&2, String, acc), "\n\n") ++ "\n"}
    case Con{d, rest}:
      match d:
        case Ast.DImport{_}:
          emit_decls(rest, env, mod_name, acc)
        case Ast.DAlias{+n, +ps, +tgt}:
          +env1 = Env.Env.add_decl(env, mod_name, Ast.DAlias{n, ps, tgt})
          +s = emit_alias(env1, mod_name, n, ps, tgt)
          emit_decls(rest, env1, mod_name, Con{s, acc})
        case Ast.DData{+n, +ps, +cs}:
          +env1 = Env.Env.add_decl(env, mod_name, Ast.DData{n, ps, cs})
          +s = emit_data(env1, mod_name, n, ps, cs)
          emit_decls(rest, env1, mod_name, Con{s, acc})
        case Ast.DStruct{+ic, +n, +ps, +fs}:
          +env1 = Env.Env.add_decl(env, mod_name, Ast.DStruct{ic, n, ps, fs})
          +s = emit_struct(env1, mod_name, n, ps, fs)
          emit_decls(rest, env1, mod_name, Con{s, acc})
        case Ast.DDef{+n, +ps, +ret, +body}:
          +env1 = Env.Env.add_decl(env, mod_name, Ast.DDef{n, ps, ret, body})
          +s = emit_def(env1, mod_name, n, ps, ret, body)
          emit_decls(rest, env1, mod_name, Con{s, acc})
        case Ast.DWitness{+n, +ps, +tgt, +as}:
          on_result(String, String, Result<&2, &2, String, String>,
            emit_witness(env, mod_name, n, ps, tgt, as),
            +s =>
              +env1 = Env.Env.add_decl(env, mod_name, Ast.DWitness{n, ps, tgt, as})
              emit_decls(rest, env1, mod_name, Con{s, acc}),
            +err => Fail{err})
        case Ast.DLaw{+n, +ps, +prop}:
          on_result(String, String, Result<&2, &2, String, String>,
            emit_law(env, mod_name, n, ps, prop),
            +s =>
              +env1 = Env.Env.add_decl(env, mod_name, Ast.DLaw{n, ps, prop})
              emit_decls(rest, env1, mod_name, Con{s, acc}),
            +err => Fail{err})

def emit_module(+env: Env.Env, +mod_name: String, m: Ast.Module) -> Result<&2, &2, String, String>:
  Ast.Module{+decls} = m
  +hdr = emit_header(mod_name, decls)
  emit_decls(decls, env, mod_name, Con{hdr, Nil{}})
