import Base
import ./ast.bend as Ast
import ./parser.bend as Parser
import ./vacuity.bend as Vacuity

# ============================================================================
# Theory of N — Multi-Module Symbol Table, Type/Struct/Category Index,
# Kind Classifier, Local Type Inference & Module Path Resolver (`n/env.bend`)
#
# 100% pure Bend 2, ALL `is Data` types, ZERO `@unsafe`, ZERO `?TODO`,
# mandatory structural/fuel termination.
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Data-Kinded Pair & Control-Flow Helpers
# ----------------------------------------------------------------------------

type Pair2<-A: Data, -B: Data> is Data:
  Pair2{fst: A, snd: B}

def Pair2.fst(-A: Data, -B: Data, p: Pair2<A, B>) -> A:
  match p:
    case Pair2{a, _}:
      a

def Pair2.snd(-A: Data, -B: Data, p: Pair2<A, B>) -> B:
  match p:
    case Pair2{_, b}:
      b

def if_b(-R: Type, b: Bool, t: Unit -> R, e: Unit -> R) -> R:
  match b:
    case True{}:
      t(Unit{})
    case False{}:
      e(Unit{})

def on_maybe(-A: Data, -R: Type, m: Maybe<&2, A>, on_some: @+x: A -> R, on_none: Unit -> R) -> R:
  match m:
    case Some{+x}:
      on_some(x)
    case None{}:
      on_none(Unit{})

def on_result(-E: Data, -A: Data, -R: Type, r: Result<&2, &2, E, A>, on_done: @+x: A -> R, on_fail: @+e: E -> R) -> R:
  match r:
    case Done{+x}:
      on_done(x)
    case Fail{+e}:
      on_fail(e)

def on_tname(-R: Type, ty: Ast.TypeExpr, on_name: @+n: String -> R, on_other: Unit -> R) -> R:
  match ty:
    case Ast.TName{+n}:
      on_name(n)
    case _:
      on_other(Unit{})

def str_in_list(+x: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      if_b(Bool, String.eq(x, h), _ => True{}, _ => str_in_list(x, t))

def str_has_char(s: String, +c: Char) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{h, t}:
      if_b(Bool, Char.is_eq(h, c), _ => True{}, _ => str_has_char(t, c))

def str_after_last_dot.go(s: String, cur: String) -> String:
  match s:
    case SNil{}:
      String.reverse(cur)
    case SCon{+h, +t}:
      if_b(String, Char.is_eq(h, '.'),
        _ => str_after_last_dot.go(t, SNil{}),
        _ => str_after_last_dot.go(t, SCon{h, cur}))

def str_after_last_dot(s: String) -> String:
  str_after_last_dot.go(s, SNil{})

# ----------------------------------------------------------------------------
# 1. Symbol Table & Module Index Types (ALL `is Data`)
# ----------------------------------------------------------------------------

type StructInfo is Data:
  StructInfo{
    is_cat: Bool,
    name: String,
    module: String,
    params: List<&2, Ast.Param>,
    data_fields: List<&2, Ast.FieldDecl>,
    law_fields: List<&2, Ast.FieldDecl>,
    all_fields: List<&2, Ast.FieldDecl>
  }

type DataInfo is Data:
  DataInfo{
    name: String,
    module: String,
    params: List<&2, Ast.Param>,
    ctors: List<&2, Ast.CtorDecl>
  }

type AliasInfo is Data:
  AliasInfo{
    name: String,
    module: String,
    params: List<&2, Ast.Param>,
    target: Ast.TypeExpr
  }

type DefInfo is Data:
  DefInfo{
    name: String,
    module: String,
    params: List<&2, Ast.Param>,
    ret: Ast.TypeExpr,
    body: Ast.Expr
  }

type LawInfo is Data:
  LawInfo{
    name: String,
    module: String,
    params: List<&2, Ast.Param>,
    prop: Ast.TypeExpr
  }

type Env is Data:
  Env{
    structs: List<&2, StructInfo>,
    datas: List<&2, DataInfo>,
    aliases: List<&2, AliasInfo>,
    defs: List<&2, DefInfo>,
    laws: List<&2, LawInfo>
  }

type ImportSpec is Data:
  ImportSpec{
    module_name: String,
    source_path: String,
    build_path: String,
    bend_alias: String
  }

def Env.empty() -> Env:
  Env{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}}

def Env.structs(env: Env) -> List<&2, StructInfo>:
  match env:
    case Env{ss, _, _, _, _}:
      ss

def Env.datas(env: Env) -> List<&2, DataInfo>:
  match env:
    case Env{_, ds, _, _, _}:
      ds

def Env.aliases(env: Env) -> List<&2, AliasInfo>:
  match env:
    case Env{_, _, as, _, _}:
      as

def Env.defs(env: Env) -> List<&2, DefInfo>:
  match env:
    case Env{_, _, _, dfs, _}:
      dfs

def Env.laws(env: Env) -> List<&2, LawInfo>:
  match env:
    case Env{_, _, _, _, ls}:
      ls

def StructInfo.name(s: StructInfo) -> String:
  match s:
    case StructInfo{_, n, _, _, _, _, _}:
      n

def StructInfo.params(s: StructInfo) -> List<&2, Ast.Param>:
  match s:
    case StructInfo{_, _, _, ps, _, _, _}:
      ps

def StructInfo.all_fields(s: StructInfo) -> List<&2, Ast.FieldDecl>:
  match s:
    case StructInfo{_, _, _, _, _, _, fs}:
      fs

def DataInfo.params(d: DataInfo) -> List<&2, Ast.Param>:
  match d:
    case DataInfo{_, _, ps, _}:
      ps

def DataInfo.ctors(d: DataInfo) -> List<&2, Ast.CtorDecl>:
  match d:
    case DataInfo{_, _, _, cs}:
      cs

def AliasInfo.params(a: AliasInfo) -> List<&2, Ast.Param>:
  match a:
    case AliasInfo{_, _, ps, _}:
      ps

def AliasInfo.target(a: AliasInfo) -> Ast.TypeExpr:
  match a:
    case AliasInfo{_, _, _, target}:
      target

def DefInfo.params(d: DefInfo) -> List<&2, Ast.Param>:
  match d:
    case DefInfo{_, _, ps, _, _}:
      ps

def DefInfo.ret(d: DefInfo) -> Ast.TypeExpr:
  match d:
    case DefInfo{_, _, _, ret, _}:
      ret

def ctor_params(c: Ast.CtorDecl) -> List<&2, Ast.Param>:
  match c:
    case Ast.CtorDecl{_, ps, _}:
      ps

def ctor_ret(c: Ast.CtorDecl) -> Ast.TypeExpr:
  match c:
    case Ast.CtorDecl{_, _, ret}:
      ret

# ----------------------------------------------------------------------------
# 2. Symbol Lookup Helpers
# ----------------------------------------------------------------------------

def name_matches(+query: String, +mod_name: String, +item_name: String) -> Bool:
  if_b(Bool, String.eq(query, item_name),
    _ => True{},
    _ => if_b(Bool, String.is_empty(mod_name),
      _ => False{},
      _ => String.eq(query, mod_name ++ "." ++ item_name)))

def find_struct_in(xs: List<&2, StructInfo>, +name: String) -> Maybe<&2, StructInfo>:
  match xs:
    case Nil{}:
      None{}
    case Con{+info, rest}:
      StructInfo{_, +n, +m, _, _, _, _} = info
      if_b(Maybe<&2, StructInfo>, name_matches(name, m, n),
        _ => Some{info},
        _ => find_struct_in(rest, name))

def find_data_in(xs: List<&2, DataInfo>, +name: String) -> Maybe<&2, DataInfo>:
  match xs:
    case Nil{}:
      None{}
    case Con{+info, rest}:
      DataInfo{+n, +m, _, _} = info
      if_b(Maybe<&2, DataInfo>, name_matches(name, m, n),
        _ => Some{info},
        _ => find_data_in(rest, name))

def find_alias_in(xs: List<&2, AliasInfo>, +name: String) -> Maybe<&2, AliasInfo>:
  match xs:
    case Nil{}:
      None{}
    case Con{+info, rest}:
      AliasInfo{+n, +m, _, _} = info
      if_b(Maybe<&2, AliasInfo>, name_matches(name, m, n),
        _ => Some{info},
        _ => find_alias_in(rest, name))

def find_def_in(xs: List<&2, DefInfo>, +name: String) -> Maybe<&2, DefInfo>:
  match xs:
    case Nil{}:
      None{}
    case Con{+info, rest}:
      DefInfo{+n, +m, _, _, _} = info
      if_b(Maybe<&2, DefInfo>, name_matches(name, m, n),
        _ => Some{info},
        _ => find_def_in(rest, name))

def find_law_in(xs: List<&2, LawInfo>, +name: String) -> Maybe<&2, LawInfo>:
  match xs:
    case Nil{}:
      None{}
    case Con{+info, rest}:
      LawInfo{+n, +m, _, _} = info
      if_b(Maybe<&2, LawInfo>, name_matches(name, m, n),
        _ => Some{info},
        _ => find_law_in(rest, name))

def Env.find_struct(env: Env, +name: String) -> Maybe<&2, StructInfo>:
  Env{structs, _, _, _, _} = env
  find_struct_in(structs, name)

def Env.find_data(env: Env, +name: String) -> Maybe<&2, DataInfo>:
  Env{_, datas, _, _, _} = env
  find_data_in(datas, name)

def Env.find_alias(env: Env, +name: String) -> Maybe<&2, AliasInfo>:
  Env{_, _, aliases, _, _} = env
  find_alias_in(aliases, name)

def Env.find_def(env: Env, +name: String) -> Maybe<&2, DefInfo>:
  Env{_, _, _, defs, _} = env
  find_def_in(defs, name)

def Env.find_law(env: Env, +name: String) -> Maybe<&2, LawInfo>:
  Env{_, _, _, _, laws} = env
  find_law_in(laws, name)

def find_field_in(fs: List<&2, Ast.FieldDecl>, +fname: String) -> Maybe<&2, Ast.TypeExpr>:
  match fs:
    case Nil{}:
      None{}
    case Con{Ast.FieldDecl{n, ty}, rest}:
      if_b(Maybe<&2, Ast.TypeExpr>, String.eq(n, fname),
        _ => Some{ty},
        _ => find_field_in(rest, fname))

def resolve_alias_name_go(fuel: Nat, +env: Env, +name: String) -> String:
  match fuel:
    case 0n:
      name
    case 1n+f:
      on_maybe(AliasInfo, String, Env.find_alias(env, name),
        +info =>
          on_tname(String, AliasInfo.target(info),
            +tn => resolve_alias_name_go(f, env, tn),
            _ => name),
        _ => name)

def Env.resolve_alias_name(+env: Env, +name: String) -> String:
  resolve_alias_name_go(16n, env, name)

def resolve_alias_go(fuel: Nat, +env: Env, ty: Ast.TypeExpr) -> Ast.TypeExpr:
  match fuel:
    case 0n:
      ty
    case 1n+f:
      match ty:
        case Ast.TName{+n}:
          on_maybe(AliasInfo, Ast.TypeExpr, Env.find_alias(env, n),
            +info => resolve_alias_go(f, env, AliasInfo.target(info)),
            _ => Ast.TName{n})
        case other:
          other

def Env.resolve_alias(+env: Env, ty: Ast.TypeExpr) -> Ast.TypeExpr:
  resolve_alias_go(16n, env, ty)

def Env.find_field_type(+env: Env, +struct_name: String, +field_name: String) -> Maybe<&2, Ast.TypeExpr>:
  +resolved = Env.resolve_alias_name(env, struct_name)
  on_maybe(StructInfo, Maybe<&2, Ast.TypeExpr>, Env.find_struct(env, resolved),
    +info => find_field_in(StructInfo.all_fields(info), field_name),
    _ => None{})

# ----------------------------------------------------------------------------
# 3. Law vs. Data Field Classification
# ----------------------------------------------------------------------------

def is_type_universe_name(+s: String) -> Bool:
  Bool.or(String.eq(s, "Type"), String.eq(s, "Data"))

def is_type_family_decl(ty: Ast.TypeExpr) -> Bool:
  match ty:
    case Ast.TName{n}:
      is_type_universe_name(n)
    case Ast.TArrow{_, _, cod}:
      is_type_family_decl(cod)
    case _:
      False{}

def collect_type_family_fields(fs: List<&2, Ast.FieldDecl>) -> List<&2, String>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Ast.FieldDecl{+n, ty}, +rest}:
      if_b(List<&2, String>, is_type_family_decl(ty),
        _ => Con{n, collect_type_family_fields(rest)},
        _ => collect_type_family_fields(rest))

# Pure syntactic law-type predicate: equations, inequalities, logical props,
# predicates, or arrows returning one.
def is_law_type(ty: Ast.TypeExpr) -> Bool:
  match ty:
    case Ast.TEq{_, _}:
      True{}
    case Ast.TPEq{_, _}:
      True{}
    case Ast.TLe{_, _}:
      True{}
    case Ast.TLt{_, _}:
      True{}
    case Ast.TAnd{_, _}:
      True{}
    case Ast.TOr{_, _}:
      True{}
    case Ast.TNot{_}:
      True{}
    case Ast.TExists{_, _, _}:
      True{}
    case Ast.TForall{_, _, _}:
      True{}
    case Ast.TTop{}:
      True{}
    case Ast.TBot{}:
      True{}
    case Ast.TPred{_, _}:
      True{}
    case Ast.TArrow{_, _, cod}:
      is_law_type(cod)
    case _:
      False{}

def is_builtin_container_name(+s: String) -> Bool:
  Bool.or(String.eq(s, "List"),
  Bool.or(String.eq(s, "PList"),
  Bool.or(String.eq(s, "Maybe"),
  Bool.or(String.eq(s, "Option"),
  Bool.or(String.eq(s, "Result"),
  Bool.or(String.eq(s, "Either"),
  Bool.or(String.eq(s, "Array"),
  Bool.or(String.eq(s, "Map"),
  Bool.or(String.eq(s, "Pair"),
  Bool.or(String.eq(s, "Pair2"),
  Bool.or(String.eq(s, "Sigma"),
  Bool.or(String.eq(s, "IO"),
  Bool.or(String.eq(s, "Chan"),
          String.eq(s, "App"))))))))))))))

def any_struct_has_type_field(ss: List<&2, StructInfo>, +fname: String) -> Bool:
  match ss:
    case Nil{}:
      False{}
    case Con{StructInfo{_, _, _, _, _, _, all_fs}, +rest}:
      on_maybe(Ast.TypeExpr, Bool, find_field_in(all_fs, fname),
        +ty =>
          if_b(Bool, is_type_family_decl(ty),
            _ => True{},
            _ => any_struct_has_type_field(rest, fname)),
        _ => any_struct_has_type_field(rest, fname))

def is_dotted_type_field_in_env(+env: Env, +name: String) -> Bool:
  if_b(Bool, str_has_char(name, '.'),
    _ => any_struct_has_type_field(Env.structs(env), str_after_last_dot(name)),
    _ => False{})

def is_non_law_pred_head(+env: Env, +type_fields: List<&2, String>, +name: String) -> Bool:
  if_b(Bool, is_builtin_container_name(name),
    _ => True{},
    _ => if_b(Bool, str_in_list(name, type_fields),
      _ => True{},
      _ => if_b(Bool, Maybe.is_some(&2, StructInfo, Env.find_struct(env, name)),
        _ => True{},
        _ => if_b(Bool, Maybe.is_some(&2, DataInfo, Env.find_data(env, name)),
          _ => True{},
          _ =>
            on_maybe(AliasInfo, Bool, Env.find_alias(env, name),
              +info => Bool.not(is_law_type(AliasInfo.target(info))),
              _ => is_dotted_type_field_in_env(env, name))))))

# Env-aware field law classifier: distinguishes real law fields from carrier/
# container/structure-applied fields that the parser parsed as `TPred`.
def is_law_field_type(+env: Env, +type_fields: List<&2, String>, ty: Ast.TypeExpr) -> Bool:
  match ty:
    case Ast.TEq{_, _}:
      True{}
    case Ast.TPEq{_, _}:
      True{}
    case Ast.TLe{_, _}:
      True{}
    case Ast.TLt{_, _}:
      True{}
    case Ast.TAnd{_, _}:
      True{}
    case Ast.TOr{_, _}:
      True{}
    case Ast.TNot{_}:
      True{}
    case Ast.TExists{_, _, _}:
      True{}
    case Ast.TForall{_, _, _}:
      True{}
    case Ast.TTop{}:
      True{}
    case Ast.TBot{}:
      True{}
    case Ast.TPred{name, _}:
      Bool.not(is_non_law_pred_head(env, type_fields, name))
    case Ast.TArrow{_, _, cod}:
      is_law_field_type(env, type_fields, cod)
    case _:
      False{}

def split_fields.go(
  +env: Env,
  +type_fields: List<&2, String>,
  fs: List<&2, Ast.FieldDecl>,
  +data_acc: List<&2, Ast.FieldDecl>,
  +law_acc: List<&2, Ast.FieldDecl>
) -> Pair2<List<&2, Ast.FieldDecl>, List<&2, Ast.FieldDecl>>:
  match fs:
    case Nil{}:
      Pair2{List.reverse(&2, Ast.FieldDecl, data_acc), List.reverse(&2, Ast.FieldDecl, law_acc)}
    case Con{+f, +rest}:
      Ast.FieldDecl{_, ty} = f
      if_b(Pair2<List<&2, Ast.FieldDecl>, List<&2, Ast.FieldDecl>>,
        is_law_field_type(env, type_fields, ty),
        _ => split_fields.go(env, type_fields, rest, data_acc, Con{f, law_acc}),
        _ => split_fields.go(env, type_fields, rest, Con{f, data_acc}, law_acc))

def split_fields(+env: Env, +fs: List<&2, Ast.FieldDecl>) -> Pair2<List<&2, Ast.FieldDecl>, List<&2, Ast.FieldDecl>>:
  +tfs = collect_type_family_fields(fs)
  split_fields.go(env, tfs, fs, Nil{}, Nil{})

def mk_struct_info(
  +env: Env,
  is_cat: Bool,
  name: String,
  mod_name: String,
  params: List<&2, Ast.Param>,
  +all_fields: List<&2, Ast.FieldDecl>
) -> StructInfo:
  +sp = split_fields(env, all_fields)
  StructInfo{
    is_cat,
    name,
    mod_name,
    params,
    Pair2.fst(List<&2, Ast.FieldDecl>, List<&2, Ast.FieldDecl>, sp),
    Pair2.snd(List<&2, Ast.FieldDecl>, List<&2, Ast.FieldDecl>, sp),
    all_fields
  }

# ----------------------------------------------------------------------------
# 4. Module Indexing (`Env.add_module`, `Env.add_checked_module`, `Env.load_source`)
# ----------------------------------------------------------------------------

def Env.add_decl(+env: Env, +mod_name: String, d: Ast.Decl) -> Env:
  Env{+ss, +ds, +as, +dfs, +ls} = env
  match d:
    case Ast.DImport{_}:
      env
    case Ast.DAlias{name, params, target}:
      Env{ss, ds, Con{AliasInfo{name, mod_name, params, target}, as}, dfs, ls}
    case Ast.DData{name, params, ctors}:
      Env{ss, Con{DataInfo{name, mod_name, params, ctors}, ds}, as, dfs, ls}
    case Ast.DStruct{is_cat, name, params, fields}:
      +info = mk_struct_info(env, is_cat, name, mod_name, params, fields)
      Env{Con{info, ss}, ds, as, dfs, ls}
    case Ast.DDef{name, params, ret, body}:
      Env{ss, ds, as, Con{DefInfo{name, mod_name, params, ret, body}, dfs}, ls}
    case Ast.DWitness{+name, params, target, _}:
      Env{ss, ds, as, Con{DefInfo{name, mod_name, params, target, Ast.EVar{name}}, dfs}, ls}
    case Ast.DLaw{name, params, prop}:
      Env{ss, ds, as, dfs, Con{LawInfo{name, mod_name, params, prop}, ls}}

def Env.add_decls(decls: List<&2, Ast.Decl>, +mod_name: String, env: Env) -> Env:
  match decls:
    case Nil{}:
      env
    case Con{d, rest}:
      Env.add_decls(rest, mod_name, Env.add_decl(env, mod_name, d))

def Env.add_module(env: Env, +mod_name: String, m: Ast.Module) -> Env:
  Ast.Module{decls} = m
  Env.add_decls(decls, mod_name, env)

def Env.add_checked_module(+env: Env, +mod_name: String, +m: Ast.Module) -> Result<&2, &2, String, Env>:
  on_result(String, Unit, Result<&2, &2, String, Env>, Vacuity.check_module(m),
    +_ => Done{Env.add_module(env, mod_name, m)},
    +err => Fail{err})

def Env.load_source(+env: Env, +mod_name: String, +src: String) -> Result<&2, &2, String, Env>:
  on_result(String, Ast.Module, Result<&2, &2, String, Env>, Parser.parse_module(src),
    +m => Env.add_checked_module(env, mod_name, m),
    +err => Fail{err})

def module_imports.go(ds: List<&2, Ast.Decl>, acc: List<&2, String>) -> List<&2, String>:
  match ds:
    case Nil{}:
      List.reverse(&2, String, acc)
    case Con{Ast.DImport{m}, rest}:
      module_imports.go(rest, Con{m, acc})
    case Con{_, rest}:
      module_imports.go(rest, acc)

def Env.module_imports(m: Ast.Module) -> List<&2, String>:
  Ast.Module{ds} = m
  module_imports.go(ds, Nil{})

# ----------------------------------------------------------------------------
# 5. Preloaded Built-in Kernel Signatures (`Env.with_kernel`)
# ----------------------------------------------------------------------------

def k_tn(n: String) -> Ast.TypeExpr:
  Ast.TName{n}

def k_ev(n: String) -> Ast.Expr:
  Ast.EVar{n}

def k_arr(dom: Ast.TypeExpr, cod: Ast.TypeExpr) -> Ast.TypeExpr:
  Ast.TArrow{"", dom, cod}

def k_darr(b: String, dom: Ast.TypeExpr, cod: Ast.TypeExpr) -> Ast.TypeExpr:
  Ast.TArrow{b, dom, cod}

def k_app(h: String, a: Ast.TypeExpr) -> Ast.TypeExpr:
  Ast.TApp{Ast.TName{h}, a}

def k_app2(h: String, a: Ast.TypeExpr, b: Ast.TypeExpr) -> Ast.TypeExpr:
  Ast.TApp{Ast.TApp{Ast.TName{h}, a}, b}

def k_pred1(n: String, a: Ast.Expr) -> Ast.TypeExpr:
  Ast.TPred{n, Con{a, Nil{}}}

def k_param(n: String, ty: Ast.TypeExpr) -> Ast.Param:
  Ast.Param{n, ty, False{}}

def k_iparam(n: String, ty: Ast.TypeExpr) -> Ast.Param:
  Ast.Param{n, ty, True{}}

def k_fld(n: String, ty: Ast.TypeExpr) -> Ast.FieldDecl:
  Ast.FieldDecl{n, ty}

def k_def0(m: String, +n: String, ret: String) -> DefInfo:
  DefInfo{n, m, Nil{}, k_tn(ret), k_ev(n)}

def k_def1(m: String, +n: String, p1: String, t1: String, ret: String) -> DefInfo:
  DefInfo{n, m, [k_param(p1, k_tn(t1))], k_tn(ret), k_ev(n)}

def k_def2(m: String, +n: String, p1: String, t1: String, p2: String, t2: String, ret: String) -> DefInfo:
  DefInfo{n, m, [k_param(p1, k_tn(t1)), k_param(p2, k_tn(t2))], k_tn(ret), k_ev(n)}

def k_def3(m: String, +n: String, p1: String, t1: String, p2: String, t2: String, p3: String, t3: String, ret: String) -> DefInfo:
  DefInfo{n, m, [k_param(p1, k_tn(t1)), k_param(p2, k_tn(t2)), k_param(p3, k_tn(t3))], k_tn(ret), k_ev(n)}

def k_def4(m: String, +n: String, p1: String, t1: String, p2: String, t2: String, p3: String, t3: String, p4: String, t4: String, ret: String) -> DefInfo:
  DefInfo{n, m, [k_param(p1, k_tn(t1)), k_param(p2, k_tn(t2)), k_param(p3, k_tn(t3)), k_param(p4, k_tn(t4))], k_tn(ret), k_ev(n)}

def k_def5(m: String, +n: String, p1: String, t1: String, p2: String, t2: String, p3: String, t3: String, p4: String, t4: String, p5: String, t5: String, ret: String) -> DefInfo:
  DefInfo{n, m, [k_param(p1, k_tn(t1)), k_param(p2, k_tn(t2)), k_param(p3, k_tn(t3)), k_param(p4, k_tn(t4)), k_param(p5, k_tn(t5))], k_tn(ret), k_ev(n)}

def kernel_datas() -> List<&2, DataInfo>:
  [
    # Nat (Base Data)
    DataInfo{"Nat", "Base", Nil{}, [
      Ast.CtorDecl{"Zero", Nil{}, k_tn("Nat")},
      Ast.CtorDecl{"Succ", [k_param("pred", k_tn("Nat"))], k_tn("Nat")}
    ]},
    # Pos (kernel/rationals.bend Data)
    DataInfo{"Pos", "Kernel.Base", Nil{}, [
      Ast.CtorDecl{"P1", Nil{}, k_tn("Pos")},
      Ast.CtorDecl{"P0", [k_param("p", k_tn("Pos"))], k_tn("Pos")},
      Ast.CtorDecl{"PI", [k_param("p", k_tn("Pos"))], k_tn("Pos")}
    ]},
    # BNat (kernel/rationals.bend Data)
    DataInfo{"BNat", "Kernel.Base", Nil{}, [
      Ast.CtorDecl{"BZ", Nil{}, k_tn("BNat")},
      Ast.CtorDecl{"BP", [k_param("v", k_tn("Pos"))], k_tn("BNat")}
    ]},
    # OneObj (kernel/equidynamics.bend Data)
    DataInfo{"OneObj", "Kernel.EquiCat", Nil{}, [
      Ast.CtorDecl{"Star", Nil{}, k_tn("OneObj")}
    ]},
    # GaugePath (stdlib/gauge.bend Data)
    DataInfo{"GaugePath", "Kernel.Gauge", [k_param("x", k_tn("SpinFrame")), k_param("y", k_tn("SpinFrame"))], [
      Ast.CtorDecl{"GPNil", [k_param("eq", Ast.TPEq{k_ev("x"), k_ev("y")})], k_app2("GaugePath", k_tn("x"), k_tn("y"))},
      Ast.CtorDecl{"GPCons", [
        k_param("mid", k_tn("SpinFrame")),
        k_param("edge", k_app2("GaugeEdge", k_tn("x"), k_tn("mid"))),
        k_param("rest", k_app2("GaugePath", k_tn("mid"), k_tn("y")))
      ], k_app2("GaugePath", k_tn("x"), k_tn("y"))}
    ]},
    # SpinMorph (stdlib/spin_exchange.bend Data)
    DataInfo{"SpinMorph", "Kernel.Category", Nil{}, [
      Ast.CtorDecl{"SMId", Nil{}, k_tn("SpinMorph")},
      Ast.CtorDecl{"SMRot", [k_param("u", k_tn("SpinFrame"))], k_tn("SpinMorph")},
      Ast.CtorDecl{"SMHecke", [k_param("c", k_tn("SpinContraction"))], k_tn("SpinMorph")},
      Ast.CtorDecl{"SMComp", [k_param("g", k_tn("SpinMorph")), k_param("f", k_tn("SpinMorph"))], k_tn("SpinMorph")}
    ]},
    # TwoSpinMorph (stdlib/spin_exchange.bend Data)
    DataInfo{"TwoSpinMorph", "Kernel.Category", Nil{}, [
      Ast.CtorDecl{"TSMId", Nil{}, k_tn("TwoSpinMorph")},
      Ast.CtorDecl{"TSMPar", [k_param("f", k_tn("SpinMorph")), k_param("g", k_tn("SpinMorph"))], k_tn("TwoSpinMorph")},
      Ast.CtorDecl{"TSMTrade", [k_param("w", k_tn("TradeWeight"))], k_tn("TwoSpinMorph")},
      Ast.CtorDecl{"TSMComp", [k_param("g", k_tn("TwoSpinMorph")), k_param("f", k_tn("TwoSpinMorph"))], k_tn("TwoSpinMorph")}
    ]},
    # LoopHom (stdlib/compass.bend Data)
    DataInfo{"LoopHom", "Kernel.Compass", Nil{}, [
      Ast.CtorDecl{"LId", Nil{}, k_tn("LoopHom")},
      Ast.CtorDecl{"LFlip", Nil{}, k_tn("LoopHom")}
    ]},
    # BoolFormula (stdlib/compass.bend Type)
    DataInfo{"BoolFormula", "Kernel.Compass", Nil{}, [
      Ast.CtorDecl{"BAtom", [k_param("b", k_tn("Bool"))], k_tn("BoolFormula")},
      Ast.CtorDecl{"BNot", [k_param("f", k_tn("BoolFormula"))], k_tn("BoolFormula")},
      Ast.CtorDecl{"BAnd", [k_param("a", k_tn("BoolFormula")), k_param("b", k_tn("BoolFormula"))], k_tn("BoolFormula")}
    ]},
    # ArithStep (stdlib/compass.bend Type)
    DataInfo{"ArithStep", "Kernel.Compass", [k_param("F", k_tn("Type"))], [
      Ast.CtorDecl{"ALift", [k_param("f", k_tn("F"))], k_app("ArithStep", k_tn("F"))},
      Ast.CtorDecl{"ANot", [k_param("f", k_app("ArithStep", k_tn("F")))], k_app("ArithStep", k_tn("F"))},
      Ast.CtorDecl{"AAnd", [k_param("a", k_app("ArithStep", k_tn("F"))), k_param("b", k_app("ArithStep", k_tn("F")))], k_app("ArithStep", k_tn("F"))},
      Ast.CtorDecl{"AAll", [k_param("p", k_arr(k_tn("Nat"), k_tn("F")))], k_app("ArithStep", k_tn("F"))}
    ]},
    # Bool (Base Data)
    DataInfo{"Bool", "Base", Nil{}, [
      Ast.CtorDecl{"False", Nil{}, k_tn("Bool")},
      Ast.CtorDecl{"True", Nil{}, k_tn("Bool")}
    ]},
    # Unit / Empty (Base Data)
    DataInfo{"Unit", "Base", Nil{}, [
      Ast.CtorDecl{"Unit", Nil{}, k_tn("Unit")}
    ]},
    DataInfo{"Empty", "Base", Nil{}, Nil{}},
    # FProp (kernel/syntactic_forcing.bend Data)
    DataInfo{"FProp", "Kernel.Forcing", Nil{}, [
      Ast.CtorDecl{"FAtom", [k_param("idx", k_tn("Nat"))], k_tn("FProp")},
      Ast.CtorDecl{"FBot", Nil{}, k_tn("FProp")},
      Ast.CtorDecl{"FAnd", [k_param("lhs", k_tn("FProp")), k_param("rhs", k_tn("FProp"))], k_tn("FProp")},
      Ast.CtorDecl{"FOr", [k_param("lhs", k_tn("FProp")), k_param("rhs", k_tn("FProp"))], k_tn("FProp")},
      Ast.CtorDecl{"FImp", [k_param("lhs", k_tn("FProp")), k_param("rhs", k_tn("FProp"))], k_tn("FProp")}
    ]},
    # SplitCond (kernel/syntactic_forcing.bend Data)
    DataInfo{"SplitCond", "Kernel.Forcing", Nil{}, [
      Ast.CtorDecl{"Root", Nil{}, k_tn("SplitCond")},
      Ast.CtorDecl{"Left", Nil{}, k_tn("SplitCond")},
      Ast.CtorDecl{"Right", Nil{}, k_tn("SplitCond")}
    ]},
    # ReflectBranch (stdlib/scale_reflection.bend Data)
    DataInfo{"ReflectBranch", "Stdlib.ScaleReflection", Nil{}, [
      Ast.CtorDecl{"PastTail", [k_param("n", k_tn("Nat"))], k_tn("ReflectBranch")},
      Ast.CtorDecl{"AtTarget", Nil{}, k_tn("ReflectBranch")},
      Ast.CtorDecl{"UpToTarget", [k_param("k", k_tn("Nat"))], k_tn("ReflectBranch")}
    ]},
    # ArithTerm & NNFForm (kernel/omega_completeness.bend Data)
    DataInfo{"ArithTerm", "Kernel.OmegaCompleteness", Nil{}, [
      Ast.CtorDecl{"TZero", Nil{}, k_tn("ArithTerm")},
      Ast.CtorDecl{"TSucc", [k_param("t", k_tn("ArithTerm"))], k_tn("ArithTerm")},
      Ast.CtorDecl{"TVar", [k_param("idx", k_tn("Nat"))], k_tn("ArithTerm")},
      Ast.CtorDecl{"TAdd", [k_param("a", k_tn("ArithTerm")), k_param("b", k_tn("ArithTerm"))], k_tn("ArithTerm")},
      Ast.CtorDecl{"TMul", [k_param("a", k_tn("ArithTerm")), k_param("b", k_tn("ArithTerm"))], k_tn("ArithTerm")}
    ]},
    DataInfo{"NNFForm", "Kernel.OmegaCompleteness", Nil{}, [
      Ast.CtorDecl{"FEq", [k_param("a", k_tn("ArithTerm")), k_param("b", k_tn("ArithTerm"))], k_tn("NNFForm")},
      Ast.CtorDecl{"FNeq", [k_param("a", k_tn("ArithTerm")), k_param("b", k_tn("ArithTerm"))], k_tn("NNFForm")},
      Ast.CtorDecl{"FLe", [k_param("a", k_tn("ArithTerm")), k_param("b", k_tn("ArithTerm"))], k_tn("NNFForm")},
      Ast.CtorDecl{"FGt", [k_param("a", k_tn("ArithTerm")), k_param("b", k_tn("ArithTerm"))], k_tn("NNFForm")},
      Ast.CtorDecl{"FAll", [k_param("body", k_tn("NNFForm"))], k_tn("NNFForm")},
      Ast.CtorDecl{"FEx", [k_param("body", k_tn("NNFForm"))], k_tn("NNFForm")}
    ]},
    # List (Base container)
    DataInfo{"List", "Base", [k_param("A", k_tn("Type"))], [
      Ast.CtorDecl{"nil", Nil{}, k_app("List", k_tn("A"))},
      Ast.CtorDecl{"cons", [k_param("head", k_tn("A")), k_param("tail", k_app("List", k_tn("A")))], k_app("List", k_tn("A"))}
    ]}
  ]

def kernel_aliases() -> List<&2, AliasInfo>:
  [
    AliasInfo{"N", "Base", Nil{}, k_tn("Nat")},
    AliasInfo{"Spin", "Kernel.Time", Nil{}, k_tn("SpinState")},
    AliasInfo{"Exchange", "Kernel.EquiCat", Nil{}, k_tn("EquiCat")},
    AliasInfo{"Wallet", "Kernel.Wallet", Nil{}, k_tn("WalletSystem")},
    AliasInfo{"PList", "Base", [k_param("A", k_tn("Type"))], k_app("List", k_tn("A"))},
    AliasInfo{"ℚ", "Kernel.Base", Nil{}, k_tn("Q")},
    AliasInfo{"ℚ₊", "Kernel.Base", Nil{}, k_tn("PosQ")},
    AliasInfo{"ℍ", "Kernel.Base", Nil{}, k_tn("HQ")},
    AliasInfo{"ℤ", "Kernel.Base", Nil{}, k_tn("Z")},
    AliasInfo{"ℕ", "Base", Nil{}, k_tn("Nat")},
    AliasInfo{"ℂ", "Kernel.Base", Nil{}, k_tn("CQ")},
    AliasInfo{"ℂℚ", "Kernel.Base", Nil{}, k_tn("CQ")}
  ]

def kernel_structs_data() -> List<&2, StructInfo>:
  [
    # Z (kernel/rationals.bend Data)
    StructInfo{False{}, "Z", "Kernel.Base", Nil{},
      [k_fld("p", k_tn("BNat")), k_fld("n", k_tn("BNat"))],
      Nil{},
      [k_fld("p", k_tn("BNat")), k_fld("n", k_tn("BNat"))]},
    # Q (kernel/rationals.bend Data)
    StructInfo{False{}, "Q", "Kernel.Base", Nil{},
      [k_fld("num", k_tn("Z")), k_fld("den", k_tn("Pos"))],
      Nil{},
      [k_fld("num", k_tn("Z")), k_fld("den", k_tn("Pos"))]},
    # PosQ (kernel/rationals.bend Data)
    StructInfo{False{}, "PosQ", "Kernel.Base", Nil{},
      [k_fld("num", k_tn("Pos")), k_fld("den", k_tn("Pos"))],
      Nil{},
      [k_fld("num", k_tn("Pos")), k_fld("den", k_tn("Pos"))]},
    # CQ (kernel/rationals.bend Data)
    StructInfo{False{}, "CQ", "Kernel.Base", Nil{},
      [k_fld("re", k_tn("Q")), k_fld("im", k_tn("Q"))],
      Nil{},
      [k_fld("re", k_tn("Q")), k_fld("im", k_tn("Q"))]},
    # HQ (kernel/rationals.bend Data)
    StructInfo{False{}, "HQ", "Kernel.Base", Nil{},
      [k_fld("w", k_tn("Q")), k_fld("x", k_tn("Q")), k_fld("y", k_tn("Q")), k_fld("z", k_tn("Q"))],
      Nil{},
      [k_fld("w", k_tn("Q")), k_fld("x", k_tn("Q")), k_fld("y", k_tn("Q")), k_fld("z", k_tn("Q"))]},
    # DualQ (kernel/primes.bend Data)
    StructInfo{False{}, "DualQ", "Kernel.Primes", Nil{},
      [k_fld("val", k_tn("Q")), k_fld("d", k_tn("Q"))],
      Nil{},
      [k_fld("val", k_tn("Q")), k_fld("d", k_tn("Q"))]},
    # DualHQ (kernel/primes.bend Data)
    StructInfo{False{}, "DualHQ", "Kernel.Primes", Nil{},
      [k_fld("val", k_tn("HQ")), k_fld("d", k_tn("HQ"))],
      Nil{},
      [k_fld("val", k_tn("HQ")), k_fld("d", k_tn("HQ"))]},
    # PrimeWave (kernel/primes.bend Data)
    StructInfo{False{}, "PrimeWave", "Kernel.Primes", Nil{},
      [k_fld("pi", k_tn("HQ")), k_fld("normP", k_tn("PosQ"))],
      [k_fld("norm_eq", Ast.TEq{Ast.EUn{"normSq", k_ev("pi")}, Ast.EApp{k_ev("qOfPos"), [k_ev("normP")]}})],
      [k_fld("pi", k_tn("HQ")), k_fld("normP", k_tn("PosQ")),
       k_fld("norm_eq", Ast.TEq{Ast.EUn{"normSq", k_ev("pi")}, Ast.EApp{k_ev("qOfPos"), [k_ev("normP")]}})]},
    # PairWeight (stdlib/entropy.bend Data)
    StructInfo{False{}, "PairWeight", "Kernel.Entropy", Nil{},
      [k_fld("p", k_tn("PosQ")), k_fld("q", k_tn("PosQ"))],
      Nil{},
      [k_fld("p", k_tn("PosQ")), k_fld("q", k_tn("PosQ"))]},
    # EnergySlot (stdlib/entropy.bend Data)
    StructInfo{False{}, "EnergySlot", "Kernel.Entropy", Nil{},
      [k_fld("p", k_tn("PosQ")), k_fld("boltz", k_tn("PosQ")), k_fld("betaE", k_tn("Q"))],
      Nil{},
      [k_fld("p", k_tn("PosQ")), k_fld("boltz", k_tn("PosQ")), k_fld("betaE", k_tn("Q"))]},
    # GovernedHom (kernel/equidynamics.bend Data)
    StructInfo{False{}, "GovernedHom", "Kernel.EquiCat",
      [k_param("A", k_tn("Data")), k_param("G", k_app("Governed", k_tn("A"))), k_param("a", k_tn("A")), k_param("b", k_tn("A"))],
      Nil{},
      [k_fld("valid", k_pred1("qNonneg", Ast.EBin{"-", Ast.EApp{Ast.EField{k_ev("G"), "phi"}, [k_ev("a")]}, Ast.EApp{Ast.EField{k_ev("G"), "phi"}, [k_ev("b")]}}))],
      [k_fld("valid", k_pred1("qNonneg", Ast.EBin{"-", Ast.EApp{Ast.EField{k_ev("G"), "phi"}, [k_ev("a")]}, Ast.EApp{Ast.EField{k_ev("G"), "phi"}, [k_ev("b")]}}))]},
    # FactorEntry (stdlib/wallets.bend Data)
    StructInfo{False{}, "FactorEntry", "Kernel.Wallet", Nil{},
      [k_fld("baseM1", k_tn("Nat")), k_fld("posExp", k_tn("Nat")), k_fld("negExp", k_tn("Nat"))],
      Nil{},
      [k_fld("baseM1", k_tn("Nat")), k_fld("posExp", k_tn("Nat")), k_fld("negExp", k_tn("Nat"))]},
    # SpinState (stdlib/time.bend Data)
    StructInfo{False{}, "SpinState", "Kernel.Time", Nil{},
      [k_fld("axis", k_tn("HQ")), k_fld("r", k_tn("Q")), k_fld("pPlus", k_tn("PosQ")), k_fld("pMinus", k_tn("PosQ"))],
      [
        k_fld("axis_pure", k_pred1("IsPureSpin", k_ev("axis"))),
        k_fld("axis_unit", k_pred1("IsUnitSpin", k_ev("axis"))),
        k_fld("r_nonneg", k_pred1("qNonneg", k_ev("r"))),
        k_fld("pPlus_eq", Ast.TEq{Ast.EApp{k_ev("qOfPos"), [k_ev("pPlus")]}, Ast.EBin{"*", k_ev("qHalf"), Ast.EBin{"+", k_ev("qOne"), k_ev("r")}}}),
        k_fld("pMinus_eq", Ast.TEq{Ast.EApp{k_ev("qOfPos"), [k_ev("pMinus")]}, Ast.EBin{"*", k_ev("qHalf"), Ast.EBin{"-", k_ev("qOne"), k_ev("r")}}})
      ],
      [
        k_fld("axis", k_tn("HQ")),
        k_fld("axis_pure", k_pred1("IsPureSpin", k_ev("axis"))),
        k_fld("axis_unit", k_pred1("IsUnitSpin", k_ev("axis"))),
        k_fld("r", k_tn("Q")),
        k_fld("r_nonneg", k_pred1("qNonneg", k_ev("r"))),
        k_fld("pPlus", k_tn("PosQ")),
        k_fld("pMinus", k_tn("PosQ")),
        k_fld("pPlus_eq", Ast.TEq{Ast.EApp{k_ev("qOfPos"), [k_ev("pPlus")]}, Ast.EBin{"*", k_ev("qHalf"), Ast.EBin{"+", k_ev("qOne"), k_ev("r")}}}),
        k_fld("pMinus_eq", Ast.TEq{Ast.EApp{k_ev("qOfPos"), [k_ev("pMinus")]}, Ast.EBin{"*", k_ev("qHalf"), Ast.EBin{"-", k_ev("qOne"), k_ev("r")}}})
      ]},
    # SpinFrame (stdlib/gauge.bend Data)
    StructInfo{False{}, "SpinFrame", "Kernel.Gauge", Nil{},
      [k_fld("g", k_tn("HQ"))],
      [k_fld("unit", k_pred1("IsUnitSpin", k_ev("g")))],
      [k_fld("g", k_tn("HQ")), k_fld("unit", k_pred1("IsUnitSpin", k_ev("g")))]},
    # GaugeEdge (stdlib/gauge.bend Data)
    StructInfo{False{}, "GaugeEdge", "Kernel.Gauge", [k_param("x", k_tn("SpinFrame")), k_param("y", k_tn("SpinFrame"))],
      [k_fld("U", k_tn("HQ")), k_fld("U_prime", k_tn("HQ"))],
      [k_fld("naturality", Ast.TEq{Ast.EBin{"*", k_ev("U_prime"), Ast.EField{k_ev("x"), "g"}}, Ast.EBin{"*", Ast.EField{k_ev("y"), "g"}, k_ev("U")}})],
      [k_fld("U", k_tn("HQ")), k_fld("U_prime", k_tn("HQ")),
       k_fld("naturality", Ast.TEq{Ast.EBin{"*", k_ev("U_prime"), Ast.EField{k_ev("x"), "g"}}, Ast.EBin{"*", Ast.EField{k_ev("y"), "g"}, k_ev("U")}})]},
    # SpinContraction (stdlib/spin_exchange.bend Data)
    StructInfo{False{}, "SpinContraction", "Kernel.Category", Nil{},
      [k_fld("wPlus", k_tn("PosQ")), k_fld("wMinus", k_tn("PosQ")), k_fld("c", k_tn("Q"))],
      [
        k_fld("wSum_one", Ast.TEq{Ast.EBin{"+", Ast.EApp{k_ev("qOfPos"), [k_ev("wPlus")]}, Ast.EApp{k_ev("qOfPos"), [k_ev("wMinus")]}}, k_ev("qOne")}),
        k_fld("c_eq", Ast.TEq{k_ev("c"), Ast.EBin{"-", Ast.EApp{k_ev("qOfPos"), [k_ev("wPlus")]}, Ast.EApp{k_ev("qOfPos"), [k_ev("wMinus")]}}}),
        k_fld("c_nonneg", k_pred1("qNonneg", k_ev("c")))
      ],
      [
        k_fld("wPlus", k_tn("PosQ")),
        k_fld("wMinus", k_tn("PosQ")),
        k_fld("wSum_one", Ast.TEq{Ast.EBin{"+", Ast.EApp{k_ev("qOfPos"), [k_ev("wPlus")]}, Ast.EApp{k_ev("qOfPos"), [k_ev("wMinus")]}}, k_ev("qOne")}),
        k_fld("c", k_tn("Q")),
        k_fld("c_eq", Ast.TEq{k_ev("c"), Ast.EBin{"-", Ast.EApp{k_ev("qOfPos"), [k_ev("wPlus")]}, Ast.EApp{k_ev("qOfPos"), [k_ev("wMinus")]}}}),
        k_fld("c_nonneg", k_pred1("qNonneg", k_ev("c")))
      ]},
    # TwoSpin (stdlib/spin_exchange.bend Data)
    StructInfo{False{}, "TwoSpin", "Kernel.Category", Nil{},
      [k_fld("s1", k_tn("SpinState")), k_fld("s2", k_tn("SpinState"))],
      Nil{},
      [k_fld("s1", k_tn("SpinState")), k_fld("s2", k_tn("SpinState"))]},
    # TradeWeight (stdlib/spin_exchange.bend Data)
    StructInfo{False{}, "TradeWeight", "Kernel.Category", Nil{},
      [k_fld("w1", k_tn("PosQ")), k_fld("w2", k_tn("PosQ"))],
      [k_fld("sum_one", Ast.TEq{Ast.EBin{"+", Ast.EApp{k_ev("qOfPos"), [k_ev("w1")]}, Ast.EApp{k_ev("qOfPos"), [k_ev("w2")]}}, k_ev("qOne")})],
      [k_fld("w1", k_tn("PosQ")), k_fld("w2", k_tn("PosQ")),
       k_fld("sum_one", Ast.TEq{Ast.EBin{"+", Ast.EApp{k_ev("qOfPos"), [k_ev("w1")]}, Ast.EApp{k_ev("qOfPos"), [k_ev("w2")]}}, k_ev("qOne")})]},
    # PlaceSpin (stdlib/spin_exchange.bend Data)
    StructInfo{False{}, "PlaceSpin", "Kernel.Category", Nil{},
      [k_fld("state", k_tn("SpinState")), k_fld("gamma", k_tn("Q"))],
      Nil{},
      [k_fld("state", k_tn("SpinState")), k_fld("gamma", k_tn("Q"))]},
    # Hurw (kernel/hurwitz_omega.bend Data)
    StructInfo{False{}, "Hurw", "Kernel.HurwitzOmega", Nil{},
      [k_fld("k0", k_tn("Z")), k_fld("k1", k_tn("Z")), k_fld("k2", k_tn("Z")), k_fld("k3", k_tn("Z"))],
      Nil{},
      [k_fld("k0", k_tn("Z")), k_fld("k1", k_tn("Z")), k_fld("k2", k_tn("Z")), k_fld("k3", k_tn("Z"))]},
    # ProdCond (stdlib/product_forcing.bend Data)
    StructInfo{False{}, "ProdCond", "Stdlib.ProductForcing",
      [k_param("C1", k_tn("Data")), k_param("C2", k_tn("Data"))],
      [k_fld("fst", k_tn("C1")), k_fld("snd", k_tn("C2"))],
      Nil{},
      [k_fld("fst", k_tn("C1")), k_fld("snd", k_tn("C2"))]},
    # EndoFixpoint (stdlib/scale_reflection.bend Data)
    StructInfo{False{}, "EndoFixpoint", "Stdlib.ScaleReflection",
      [k_param("C", k_tn("ExtCat")), k_param("F", k_app("EndoFunctor", k_tn("C")))],
      Nil{}, Nil{}, Nil{}}
  ]

def kernel_structs_type() -> List<&2, StructInfo>:
  [
    # BracketLimit (stdlib/entropy.bend Type)
    StructInfo{False{}, "BracketLimit", "Kernel.Entropy", Nil{},
      [k_fld("lo", k_arr(k_tn("Nat"), k_tn("Q"))), k_fld("hi", k_arr(k_tn("Nat"), k_tn("Q")))],
      [
        k_fld("bracket_le", k_darr("k", k_tn("Nat"), Ast.TLe{Ast.EApp{k_ev("lo"), [k_ev("k")]}, Ast.EApp{k_ev("hi"), [k_ev("k")]}})),
        k_fld("squeeze", k_darr("eps", k_tn("PosQ"), Ast.TExists{"k", k_tn("Nat"),
          Ast.TLt{Ast.EBin{"-", Ast.EApp{k_ev("hi"), [k_ev("k")]}, Ast.EApp{k_ev("lo"), [k_ev("k")]}}, Ast.EApp{k_ev("qOfPos"), [k_ev("eps")]}}}))
      ],
      [
        k_fld("lo", k_arr(k_tn("Nat"), k_tn("Q"))),
        k_fld("hi", k_arr(k_tn("Nat"), k_tn("Q"))),
        k_fld("bracket_le", k_darr("k", k_tn("Nat"), Ast.TLe{Ast.EApp{k_ev("lo"), [k_ev("k")]}, Ast.EApp{k_ev("hi"), [k_ev("k")]}})),
        k_fld("squeeze", k_darr("eps", k_tn("PosQ"), Ast.TExists{"k", k_tn("Nat"),
          Ast.TLt{Ast.EBin{"-", Ast.EApp{k_ev("hi"), [k_ev("k")]}, Ast.EApp{k_ev("lo"), [k_ev("k")]}}, Ast.EApp{k_ev("qOfPos"), [k_ev("eps")]}}}))
      ]},
    # LogSystem (stdlib/entropy.bend Type)
    StructInfo{True{}, "LogSystem", "Kernel.Entropy", Nil{},
      [k_fld("ln", k_arr(k_tn("PosQ"), k_tn("Q")))],
      [
        k_fld("ln_congr", k_darr("x", k_tn("PosQ"), k_darr("y", k_tn("PosQ"), k_arr(Ast.TEq{k_ev("x"), k_ev("y")}, Ast.TEq{Ast.EApp{k_ev("ln"), [k_ev("x")]}, Ast.EApp{k_ev("ln"), [k_ev("y")]}})))),
        k_fld("ln_one", Ast.TEq{Ast.EApp{k_ev("ln"), [k_ev("posOne")]}, k_ev("qZero")}),
        k_fld("ln_mul", k_darr("x", k_tn("PosQ"), k_darr("y", k_tn("PosQ"), Ast.TEq{Ast.EApp{k_ev("ln"), [Ast.EBin{"*", k_ev("x"), k_ev("y")}]}, Ast.EBin{"+", Ast.EApp{k_ev("ln"), [k_ev("x")]}, Ast.EApp{k_ev("ln"), [k_ev("y")]}}}))),
        k_fld("ln_inv", k_darr("x", k_tn("PosQ"), Ast.TEq{Ast.EApp{k_ev("ln"), [Ast.EUn{"inv", k_ev("x")}]}, Ast.EUn{"neg", Ast.EApp{k_ev("ln"), [k_ev("x")]}}})),
        k_fld("ln_le_sub_one", k_darr("u", k_tn("PosQ"), Ast.TLe{Ast.EApp{k_ev("ln"), [k_ev("u")]}, Ast.EBin{"-", Ast.EApp{k_ev("qOfPos"), [k_ev("u")]}, k_ev("qOne")}})),
        k_fld("ln_eq_sub_one_imp_one", k_darr("u", k_tn("PosQ"), k_arr(Ast.TEq{Ast.EApp{k_ev("ln"), [k_ev("u")]}, Ast.EBin{"-", Ast.EApp{k_ev("qOfPos"), [k_ev("u")]}, k_ev("qOne")}}, Ast.TEq{k_ev("u"), k_ev("posOne")})))
      ],
      [
        k_fld("ln", k_arr(k_tn("PosQ"), k_tn("Q"))),
        k_fld("ln_congr", k_darr("x", k_tn("PosQ"), k_darr("y", k_tn("PosQ"), k_arr(Ast.TEq{k_ev("x"), k_ev("y")}, Ast.TEq{Ast.EApp{k_ev("ln"), [k_ev("x")]}, Ast.EApp{k_ev("ln"), [k_ev("y")]}})))),
        k_fld("ln_one", Ast.TEq{Ast.EApp{k_ev("ln"), [k_ev("posOne")]}, k_ev("qZero")}),
        k_fld("ln_mul", k_darr("x", k_tn("PosQ"), k_darr("y", k_tn("PosQ"), Ast.TEq{Ast.EApp{k_ev("ln"), [Ast.EBin{"*", k_ev("x"), k_ev("y")}]}, Ast.EBin{"+", Ast.EApp{k_ev("ln"), [k_ev("x")]}, Ast.EApp{k_ev("ln"), [k_ev("y")]}}}))),
        k_fld("ln_inv", k_darr("x", k_tn("PosQ"), Ast.TEq{Ast.EApp{k_ev("ln"), [Ast.EUn{"inv", k_ev("x")}]}, Ast.EUn{"neg", Ast.EApp{k_ev("ln"), [k_ev("x")]}}})),
        k_fld("ln_le_sub_one", k_darr("u", k_tn("PosQ"), Ast.TLe{Ast.EApp{k_ev("ln"), [k_ev("u")]}, Ast.EBin{"-", Ast.EApp{k_ev("qOfPos"), [k_ev("u")]}, k_ev("qOne")}})),
        k_fld("ln_eq_sub_one_imp_one", k_darr("u", k_tn("PosQ"), k_arr(Ast.TEq{Ast.EApp{k_ev("ln"), [k_ev("u")]}, Ast.EBin{"-", Ast.EApp{k_ev("qOfPos"), [k_ev("u")]}, k_ev("qOne")}}, Ast.TEq{k_ev("u"), k_ev("posOne")})))
      ]},
    # EquiCalculus (stdlib/entropy.bend Type)
    StructInfo{True{}, "EquiCalculus", "Kernel.Entropy", Nil{},
      [k_fld("intInv", k_arr(k_tn("PosQ"), k_tn("Q")))],
      [
        k_fld("intInv_congr", k_darr("x", k_tn("PosQ"), k_darr("y", k_tn("PosQ"), k_arr(Ast.TEq{k_ev("x"), k_ev("y")}, Ast.TEq{Ast.EApp{k_ev("intInv"), [k_ev("x")]}, Ast.EApp{k_ev("intInv"), [k_ev("y")]}})))),
        k_fld("intInv_one", Ast.TEq{Ast.EApp{k_ev("intInv"), [k_ev("posOne")]}, k_ev("qZero")}),
        k_fld("intInv_mul", k_darr("x", k_tn("PosQ"), k_darr("y", k_tn("PosQ"), Ast.TEq{Ast.EApp{k_ev("intInv"), [Ast.EBin{"*", k_ev("x"), k_ev("y")}]}, Ast.EBin{"+", Ast.EApp{k_ev("intInv"), [k_ev("x")]}, Ast.EApp{k_ev("intInv"), [k_ev("y")]}}}))),
        k_fld("intInv_inv", k_darr("x", k_tn("PosQ"), Ast.TEq{Ast.EApp{k_ev("intInv"), [Ast.EUn{"inv", k_ev("x")}]}, Ast.EUn{"neg", Ast.EApp{k_ev("intInv"), [k_ev("x")]}}})),
        k_fld("intInv_lt_sub_one", k_darr("u", k_tn("PosQ"), k_arr(Ast.TLt{k_ev("qOne"), Ast.EApp{k_ev("qOfPos"), [k_ev("u")]}}, Ast.TLt{Ast.EApp{k_ev("intInv"), [k_ev("u")]}, Ast.EBin{"-", Ast.EApp{k_ev("qOfPos"), [k_ev("u")]}, k_ev("qOne")}}))),
        k_fld("intInv_gt_one_sub_inv", k_darr("u", k_tn("PosQ"), k_arr(Ast.TLt{k_ev("qOne"), Ast.EApp{k_ev("qOfPos"), [k_ev("u")]}}, Ast.TLt{Ast.EBin{"-", k_ev("qOne"), Ast.EApp{k_ev("qInvPos"), [k_ev("u")]}}, Ast.EApp{k_ev("intInv"), [k_ev("u")]}})))
      ],
      [
        k_fld("intInv", k_arr(k_tn("PosQ"), k_tn("Q"))),
        k_fld("intInv_congr", k_darr("x", k_tn("PosQ"), k_darr("y", k_tn("PosQ"), k_arr(Ast.TEq{k_ev("x"), k_ev("y")}, Ast.TEq{Ast.EApp{k_ev("intInv"), [k_ev("x")]}, Ast.EApp{k_ev("intInv"), [k_ev("y")]}})))),
        k_fld("intInv_one", Ast.TEq{Ast.EApp{k_ev("intInv"), [k_ev("posOne")]}, k_ev("qZero")}),
        k_fld("intInv_mul", k_darr("x", k_tn("PosQ"), k_darr("y", k_tn("PosQ"), Ast.TEq{Ast.EApp{k_ev("intInv"), [Ast.EBin{"*", k_ev("x"), k_ev("y")}]}, Ast.EBin{"+", Ast.EApp{k_ev("intInv"), [k_ev("x")]}, Ast.EApp{k_ev("intInv"), [k_ev("y")]}}}))),
        k_fld("intInv_inv", k_darr("x", k_tn("PosQ"), Ast.TEq{Ast.EApp{k_ev("intInv"), [Ast.EUn{"inv", k_ev("x")}]}, Ast.EUn{"neg", Ast.EApp{k_ev("intInv"), [k_ev("x")]}}})),
        k_fld("intInv_lt_sub_one", k_darr("u", k_tn("PosQ"), k_arr(Ast.TLt{k_ev("qOne"), Ast.EApp{k_ev("qOfPos"), [k_ev("u")]}}, Ast.TLt{Ast.EApp{k_ev("intInv"), [k_ev("u")]}, Ast.EBin{"-", Ast.EApp{k_ev("qOfPos"), [k_ev("u")]}, k_ev("qOne")}}))),
        k_fld("intInv_gt_one_sub_inv", k_darr("u", k_tn("PosQ"), k_arr(Ast.TLt{k_ev("qOne"), Ast.EApp{k_ev("qOfPos"), [k_ev("u")]}}, Ast.TLt{Ast.EBin{"-", k_ev("qOne"), Ast.EApp{k_ev("qInvPos"), [k_ev("u")]}}, Ast.EApp{k_ev("intInv"), [k_ev("u")]}})))
      ]},
    # EntropyFlowSystem (stdlib/entropy.bend Type)
    StructInfo{True{}, "EntropyFlowSystem", "Kernel.Entropy", Nil{},
      [
        k_fld("Dist", k_tn("Type")),
        k_fld("step", k_arr(k_tn("Dist"), k_tn("Dist"))),
        k_fld("klToEq", k_arr(k_tn("Dist"), k_tn("Q"))),
        k_fld("eta", k_tn("PosQ"))
      ],
      [
        k_fld("kl_nonneg", k_darr("p", k_tn("Dist"), k_pred1("qNonneg", Ast.EApp{k_ev("klToEq"), [k_ev("p")]}))),
        k_fld("erasure_rate", k_darr("p", k_tn("Dist"), Ast.TLe{Ast.EApp{k_ev("klToEq"), [Ast.EApp{k_ev("step"), [k_ev("p")]}]}, Ast.EBin{"*", Ast.EApp{k_ev("qOfPos"), [k_ev("eta")]}, Ast.EApp{k_ev("klToEq"), [k_ev("p")]}}}))
      ],
      [
        k_fld("Dist", k_tn("Type")),
        k_fld("step", k_arr(k_tn("Dist"), k_tn("Dist"))),
        k_fld("klToEq", k_arr(k_tn("Dist"), k_tn("Q"))),
        k_fld("kl_nonneg", k_darr("p", k_tn("Dist"), k_pred1("qNonneg", Ast.EApp{k_ev("klToEq"), [k_ev("p")]}))),
        k_fld("eta", k_tn("PosQ")),
        k_fld("erasure_rate", k_darr("p", k_tn("Dist"), Ast.TLe{Ast.EApp{k_ev("klToEq"), [Ast.EApp{k_ev("step"), [k_ev("p")]}]}, Ast.EBin{"*", Ast.EApp{k_ev("qOfPos"), [k_ev("eta")]}, Ast.EApp{k_ev("klToEq"), [k_ev("p")]}}}))
      ]},
    # EquiCat (kernel/equidynamics.bend Type — explicit object indices matching Bend 2)
    StructInfo{True{}, "EquiCat", "Kernel.EquiCat", Nil{},
      [
        k_fld("Obj", k_tn("Type")),
        k_fld("State", k_arr(k_tn("Obj"), k_tn("Type"))),
        k_fld("phi", k_darr("A", k_tn("Obj"), k_arr(k_app("State", k_tn("A")), k_tn("Q")))),
        k_fld("Hom", k_arr(k_tn("Obj"), k_arr(k_tn("Obj"), k_tn("Type")))),
        k_fld("apply", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_arr(k_app2("Hom", k_tn("A"), k_tn("B")), k_arr(k_app("State", k_tn("A")), k_app("State", k_tn("B"))))))),
        k_fld("id", k_darr("A", k_tn("Obj"), k_app2("Hom", k_tn("A"), k_tn("A")))),
        k_fld("comp", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_darr("D", k_tn("Obj"), k_arr(k_app2("Hom", k_tn("B"), k_tn("D")), k_arr(k_app2("Hom", k_tn("A"), k_tn("B")), k_app2("Hom", k_tn("A"), k_tn("D"))))))))
      ],
      [
        k_fld("phi_nonneg", k_darr("A", k_tn("Obj"), k_darr("s", k_app("State", k_tn("A")), k_pred1("qNonneg", Ast.EApp{k_ev("phi"), [k_ev("A"), k_ev("s")]})))),
        k_fld("id_apply", k_darr("A", k_tn("Obj"), k_darr("s", k_app("State", k_tn("A")), Ast.TPEq{Ast.EApp{k_ev("apply"), [k_ev("A"), k_ev("A"), Ast.EApp{k_ev("id"), [k_ev("A")]}, k_ev("s")]}, k_ev("s")}))),
        k_fld("comp_apply", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_darr("D", k_tn("Obj"), k_darr("g", k_app2("Hom", k_tn("B"), k_tn("D")), k_darr("f", k_app2("Hom", k_tn("A"), k_tn("B")), k_darr("s", k_app("State", k_tn("A")),
          Ast.TPEq{Ast.EApp{k_ev("apply"), [k_ev("A"), k_ev("D"), Ast.EApp{k_ev("comp"), [k_ev("A"), k_ev("B"), k_ev("D"), k_ev("g"), k_ev("f")]}, k_ev("s")]}, Ast.EApp{k_ev("apply"), [k_ev("B"), k_ev("D"), k_ev("g"), Ast.EApp{k_ev("apply"), [k_ev("A"), k_ev("B"), k_ev("f"), k_ev("s")]}]}}))))))),
        k_fld("no_free_lunch", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_darr("f", k_app2("Hom", k_tn("A"), k_tn("B")), k_darr("s", k_app("State", k_tn("A")),
          Ast.TLe{Ast.EApp{k_ev("phi"), [k_ev("B"), Ast.EApp{k_ev("apply"), [k_ev("A"), k_ev("B"), k_ev("f"), k_ev("s")]}]}, Ast.EApp{k_ev("phi"), [k_ev("A"), k_ev("s")]}})))))
      ],
      [
        k_fld("Obj", k_tn("Type")),
        k_fld("State", k_arr(k_tn("Obj"), k_tn("Type"))),
        k_fld("phi", k_darr("A", k_tn("Obj"), k_arr(k_app("State", k_tn("A")), k_tn("Q")))),
        k_fld("phi_nonneg", k_darr("A", k_tn("Obj"), k_darr("s", k_app("State", k_tn("A")), k_pred1("qNonneg", Ast.EApp{k_ev("phi"), [k_ev("A"), k_ev("s")]})))),
        k_fld("Hom", k_arr(k_tn("Obj"), k_arr(k_tn("Obj"), k_tn("Type")))),
        k_fld("apply", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_arr(k_app2("Hom", k_tn("A"), k_tn("B")), k_arr(k_app("State", k_tn("A")), k_app("State", k_tn("B"))))))),
        k_fld("id", k_darr("A", k_tn("Obj"), k_app2("Hom", k_tn("A"), k_tn("A")))),
        k_fld("comp", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_darr("D", k_tn("Obj"), k_arr(k_app2("Hom", k_tn("B"), k_tn("D")), k_arr(k_app2("Hom", k_tn("A"), k_tn("B")), k_app2("Hom", k_tn("A"), k_tn("D")))))))),
        k_fld("id_apply", k_darr("A", k_tn("Obj"), k_darr("s", k_app("State", k_tn("A")), Ast.TPEq{Ast.EApp{k_ev("apply"), [k_ev("A"), k_ev("A"), Ast.EApp{k_ev("id"), [k_ev("A")]}, k_ev("s")]}, k_ev("s")}))),
        k_fld("comp_apply", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_darr("D", k_tn("Obj"), k_darr("g", k_app2("Hom", k_tn("B"), k_tn("D")), k_darr("f", k_app2("Hom", k_tn("A"), k_tn("B")), k_darr("s", k_app("State", k_tn("A")),
          Ast.TPEq{Ast.EApp{k_ev("apply"), [k_ev("A"), k_ev("D"), Ast.EApp{k_ev("comp"), [k_ev("A"), k_ev("B"), k_ev("D"), k_ev("g"), k_ev("f")]}, k_ev("s")]}, Ast.EApp{k_ev("apply"), [k_ev("B"), k_ev("D"), k_ev("g"), Ast.EApp{k_ev("apply"), [k_ev("A"), k_ev("B"), k_ev("f"), k_ev("s")]}]}}))))))),
        k_fld("no_free_lunch", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_darr("f", k_app2("Hom", k_tn("A"), k_tn("B")), k_darr("s", k_app("State", k_tn("A")),
          Ast.TLe{Ast.EApp{k_ev("phi"), [k_ev("B"), Ast.EApp{k_ev("apply"), [k_ev("A"), k_ev("B"), k_ev("f"), k_ev("s")]}]}, Ast.EApp{k_ev("phi"), [k_ev("A"), k_ev("s")]}})))))
      ]},
    # EquiIso (kernel/equidynamics.bend Type)
    StructInfo{False{}, "EquiIso", "Kernel.EquiCat",
      [k_param("C", k_tn("EquiCat")), k_param("A", k_tn("C.Obj")), k_param("B", k_tn("C.Obj"))],
      [k_fld("fwd", k_app2("C.Hom", k_tn("A"), k_tn("B"))), k_fld("bwd", k_app2("C.Hom", k_tn("B"), k_tn("A")))],
      [
        k_fld("bwd_fwd", k_darr("s", k_app("C.State", k_tn("A")), Ast.TPEq{Ast.EApp{Ast.EField{k_ev("C"), "apply"}, [k_ev("B"), k_ev("A"), k_ev("bwd"), Ast.EApp{Ast.EField{k_ev("C"), "apply"}, [k_ev("A"), k_ev("B"), k_ev("fwd"), k_ev("s")]}]}, k_ev("s")})),
        k_fld("fwd_bwd", k_darr("t", k_app("C.State", k_tn("B")), Ast.TPEq{Ast.EApp{Ast.EField{k_ev("C"), "apply"}, [k_ev("A"), k_ev("B"), k_ev("fwd"), Ast.EApp{Ast.EField{k_ev("C"), "apply"}, [k_ev("B"), k_ev("A"), k_ev("bwd"), k_ev("t")]}]}, k_ev("t")}))
      ],
      [
        k_fld("fwd", k_app2("C.Hom", k_tn("A"), k_tn("B"))),
        k_fld("bwd", k_app2("C.Hom", k_tn("B"), k_tn("A"))),
        k_fld("bwd_fwd", k_darr("s", k_app("C.State", k_tn("A")), Ast.TPEq{Ast.EApp{Ast.EField{k_ev("C"), "apply"}, [k_ev("B"), k_ev("A"), k_ev("bwd"), Ast.EApp{Ast.EField{k_ev("C"), "apply"}, [k_ev("A"), k_ev("B"), k_ev("fwd"), k_ev("s")]}]}, k_ev("s")})),
        k_fld("fwd_bwd", k_darr("t", k_app("C.State", k_tn("B")), Ast.TPEq{Ast.EApp{Ast.EField{k_ev("C"), "apply"}, [k_ev("A"), k_ev("B"), k_ev("fwd"), Ast.EApp{Ast.EField{k_ev("C"), "apply"}, [k_ev("B"), k_ev("A"), k_ev("bwd"), k_ev("t")]}]}, k_ev("t")}))
      ]},
    # EquiFunctor (kernel/equidynamics.bend Type)
    StructInfo{True{}, "EquiFunctor", "Kernel.EquiCat",
      [k_param("C", k_tn("EquiCat")), k_param("D", k_tn("EquiCat"))],
      [
        k_fld("mapObj", k_arr(k_tn("C.Obj"), k_tn("D.Obj"))),
        k_fld("mapState", k_darr("A", k_tn("C.Obj"), k_arr(k_app("C.State", k_tn("A")), k_app("D.State", k_tn("B"))))),
        k_fld("mapHom", k_darr("A", k_tn("C.Obj"), k_darr("B", k_tn("C.Obj"), k_arr(k_app2("C.Hom", k_tn("A"), k_tn("B")), k_app2("D.Hom", k_tn("A'"), k_tn("B'"))))))
      ],
      [
        k_fld("map_id", k_darr("A", k_tn("C.Obj"), k_darr("s", k_app("C.State", k_tn("A")),
          Ast.TPEq{Ast.EApp{Ast.EField{k_ev("D"), "apply"}, [Ast.EApp{k_ev("mapObj"), [k_ev("A")]}, Ast.EApp{k_ev("mapObj"), [k_ev("A")]}, Ast.EApp{k_ev("mapHom"), [k_ev("A"), k_ev("A"), Ast.EApp{Ast.EField{k_ev("C"), "id"}, [k_ev("A")]}]}, Ast.EApp{k_ev("mapState"), [k_ev("A"), k_ev("s")]}]}, Ast.EApp{k_ev("mapState"), [k_ev("A"), k_ev("s")]}}))),
        k_fld("map_apply", k_darr("A", k_tn("C.Obj"), k_darr("B", k_tn("C.Obj"), k_darr("f", k_app2("C.Hom", k_tn("A"), k_tn("B")), k_darr("s", k_app("C.State", k_tn("A")),
          Ast.TPEq{Ast.EApp{Ast.EField{k_ev("D"), "apply"}, [Ast.EApp{k_ev("mapObj"), [k_ev("A")]}, Ast.EApp{k_ev("mapObj"), [k_ev("B")]}, Ast.EApp{k_ev("mapHom"), [k_ev("A"), k_ev("B"), k_ev("f")]}, Ast.EApp{k_ev("mapState"), [k_ev("A"), k_ev("s")]}]}, Ast.EApp{k_ev("mapState"), [k_ev("B"), Ast.EApp{Ast.EField{k_ev("C"), "apply"}, [k_ev("A"), k_ev("B"), k_ev("f"), k_ev("s")]}]}}))))),
        k_fld("coarse_le", k_darr("A", k_tn("C.Obj"), k_darr("s", k_app("C.State", k_tn("A")),
          Ast.TLe{Ast.EApp{Ast.EField{k_ev("D"), "phi"}, [Ast.EApp{k_ev("mapObj"), [k_ev("A")]}, Ast.EApp{k_ev("mapState"), [k_ev("A"), k_ev("s")]}]}, Ast.EApp{Ast.EField{k_ev("C"), "phi"}, [k_ev("A"), k_ev("s")]}})))
      ],
      [
        k_fld("mapObj", k_arr(k_tn("C.Obj"), k_tn("D.Obj"))),
        k_fld("mapState", k_darr("A", k_tn("C.Obj"), k_arr(k_app("C.State", k_tn("A")), k_app("D.State", k_tn("B"))))),
        k_fld("mapHom", k_darr("A", k_tn("C.Obj"), k_darr("B", k_tn("C.Obj"), k_arr(k_app2("C.Hom", k_tn("A"), k_tn("B")), k_app2("D.Hom", k_tn("A'"), k_tn("B'")))))),
        k_fld("map_id", k_darr("A", k_tn("C.Obj"), k_darr("s", k_app("C.State", k_tn("A")),
          Ast.TPEq{Ast.EApp{Ast.EField{k_ev("D"), "apply"}, [Ast.EApp{k_ev("mapObj"), [k_ev("A")]}, Ast.EApp{k_ev("mapObj"), [k_ev("A")]}, Ast.EApp{k_ev("mapHom"), [k_ev("A"), k_ev("A"), Ast.EApp{Ast.EField{k_ev("C"), "id"}, [k_ev("A")]}]}, Ast.EApp{k_ev("mapState"), [k_ev("A"), k_ev("s")]}]}, Ast.EApp{k_ev("mapState"), [k_ev("A"), k_ev("s")]}}))),
        k_fld("map_apply", k_darr("A", k_tn("C.Obj"), k_darr("B", k_tn("C.Obj"), k_darr("f", k_app2("C.Hom", k_tn("A"), k_tn("B")), k_darr("s", k_app("C.State", k_tn("A")),
          Ast.TPEq{Ast.EApp{Ast.EField{k_ev("D"), "apply"}, [Ast.EApp{k_ev("mapObj"), [k_ev("A")]}, Ast.EApp{k_ev("mapObj"), [k_ev("B")]}, Ast.EApp{k_ev("mapHom"), [k_ev("A"), k_ev("B"), k_ev("f")]}, Ast.EApp{k_ev("mapState"), [k_ev("A"), k_ev("s")]}]}, Ast.EApp{k_ev("mapState"), [k_ev("B"), Ast.EApp{Ast.EField{k_ev("C"), "apply"}, [k_ev("A"), k_ev("B"), k_ev("f"), k_ev("s")]}]}}))))),
        k_fld("coarse_le", k_darr("A", k_tn("C.Obj"), k_darr("s", k_app("C.State", k_tn("A")),
          Ast.TLe{Ast.EApp{Ast.EField{k_ev("D"), "phi"}, [Ast.EApp{k_ev("mapObj"), [k_ev("A")]}, Ast.EApp{k_ev("mapState"), [k_ev("A"), k_ev("s")]}]}, Ast.EApp{Ast.EField{k_ev("C"), "phi"}, [k_ev("A"), k_ev("s")]}})))
      ]},
    # Governed (kernel/rationals.bend Type)
    StructInfo{True{}, "Governed", "Kernel.Base", [k_param("A", k_tn("Data"))],
      [k_fld("phi", k_arr(k_tn("A"), k_tn("Q"))), k_fld("eq", k_arr(k_tn("A"), k_arr(k_tn("A"), k_tn("Data"))))],
      [
        k_fld("phi_nonneg", k_darr("a", k_tn("A"), k_pred1("qNonneg", Ast.EApp{k_ev("phi"), [k_ev("a")]}))),
        k_fld("eq_of_id", k_darr("a", k_tn("A"), k_darr("b", k_tn("A"), k_arr(Ast.TPEq{k_ev("a"), k_ev("b")}, Ast.TPred{"eq", [k_ev("a"), k_ev("b")]})))),
        k_fld("eq_sym", k_darr("a", k_tn("A"), k_darr("b", k_tn("A"), k_arr(Ast.TPred{"eq", [k_ev("a"), k_ev("b")]}, Ast.TPred{"eq", [k_ev("b"), k_ev("a")]})))),
        k_fld("eq_trans", k_darr("a", k_tn("A"), k_darr("b", k_tn("A"), k_darr("c", k_tn("A"), k_arr(Ast.TPred{"eq", [k_ev("a"), k_ev("b")]}, k_arr(Ast.TPred{"eq", [k_ev("b"), k_ev("c")]}, Ast.TPred{"eq", [k_ev("a"), k_ev("c")]})))))),
        k_fld("eq_imp_phi", k_darr("a", k_tn("A"), k_darr("b", k_tn("A"), k_arr(Ast.TPred{"eq", [k_ev("a"), k_ev("b")]}, Ast.TEq{Ast.EApp{k_ev("phi"), [k_ev("a")]}, Ast.EApp{k_ev("phi"), [k_ev("b")]}}))))
      ],
      [
        k_fld("phi", k_arr(k_tn("A"), k_tn("Q"))),
        k_fld("phi_nonneg", k_darr("a", k_tn("A"), k_pred1("qNonneg", Ast.EApp{k_ev("phi"), [k_ev("a")]}))),
        k_fld("eq", k_arr(k_tn("A"), k_arr(k_tn("A"), k_tn("Data")))),
        k_fld("eq_of_id", k_darr("a", k_tn("A"), k_darr("b", k_tn("A"), k_arr(Ast.TPEq{k_ev("a"), k_ev("b")}, Ast.TPred{"eq", [k_ev("a"), k_ev("b")]})))),
        k_fld("eq_sym", k_darr("a", k_tn("A"), k_darr("b", k_tn("A"), k_arr(Ast.TPred{"eq", [k_ev("a"), k_ev("b")]}, Ast.TPred{"eq", [k_ev("b"), k_ev("a")]})))),
        k_fld("eq_trans", k_darr("a", k_tn("A"), k_darr("b", k_tn("A"), k_darr("c", k_tn("A"), k_arr(Ast.TPred{"eq", [k_ev("a"), k_ev("b")]}, k_arr(Ast.TPred{"eq", [k_ev("b"), k_ev("c")]}, Ast.TPred{"eq", [k_ev("a"), k_ev("c")]})))))),
        k_fld("eq_imp_phi", k_darr("a", k_tn("A"), k_darr("b", k_tn("A"), k_arr(Ast.TPred{"eq", [k_ev("a"), k_ev("b")]}, Ast.TEq{Ast.EApp{k_ev("phi"), [k_ev("a")]}, Ast.EApp{k_ev("phi"), [k_ev("b")]}}))))
      ]},
    # WalletSystem (stdlib/wallets.bend Type)
    StructInfo{True{}, "WalletSystem", "Kernel.Wallet", Nil{},
      [
        k_fld("Coin", k_tn("Type")),
        k_fld("Place", k_tn("Type")),
        k_fld("oneC", k_tn("Coin")),
        k_fld("mulC", k_arr(k_tn("Coin"), k_arr(k_tn("Coin"), k_tn("Coin")))),
        k_fld("archNorm", k_arr(k_tn("Coin"), k_tn("PosQ"))),
        k_fld("localNorm", k_arr(k_tn("Place"), k_arr(k_tn("Coin"), k_tn("PosQ")))),
        k_fld("support", k_arr(k_tn("Coin"), k_app("List", k_tn("Place"))))
      ],
      [
        k_fld("arch_one", Ast.TEq{Ast.EApp{k_ev("archNorm"), [k_ev("oneC")]}, k_ev("posOne")}),
        k_fld("local_one", k_darr("p", k_tn("Place"), Ast.TEq{Ast.EApp{k_ev("localNorm"), [k_ev("p"), k_ev("oneC")]}, k_ev("posOne")})),
        k_fld("arch_mul", k_darr("x", k_tn("Coin"), k_darr("y", k_tn("Coin"), Ast.TEq{Ast.EApp{k_ev("archNorm"), [Ast.EApp{k_ev("mulC"), [k_ev("x"), k_ev("y")]}]}, Ast.EBin{"*", Ast.EApp{k_ev("archNorm"), [k_ev("x")]}, Ast.EApp{k_ev("archNorm"), [k_ev("y")]}}}))),
        k_fld("local_mul", k_darr("p", k_tn("Place"), k_darr("x", k_tn("Coin"), k_darr("y", k_tn("Coin"), Ast.TEq{Ast.EApp{k_ev("localNorm"), [k_ev("p"), Ast.EApp{k_ev("mulC"), [k_ev("x"), k_ev("y")]}]}, Ast.EBin{"*", Ast.EApp{k_ev("localNorm"), [k_ev("p"), k_ev("x")]}, Ast.EApp{k_ev("localNorm"), [k_ev("p"), k_ev("y")]}}})))),
        k_fld("product_formula", k_darr("g", k_tn("Coin"), Ast.TEq{Ast.EBin{"*", Ast.EApp{k_ev("archNorm"), [k_ev("g")]}, Ast.EApp{k_ev("prodPosQ"), [Ast.EApp{k_ev("support"), [k_ev("g")]}]}}, k_ev("posOne")}))
      ],
      [
        k_fld("Coin", k_tn("Type")),
        k_fld("Place", k_tn("Type")),
        k_fld("oneC", k_tn("Coin")),
        k_fld("mulC", k_arr(k_tn("Coin"), k_arr(k_tn("Coin"), k_tn("Coin")))),
        k_fld("archNorm", k_arr(k_tn("Coin"), k_tn("PosQ"))),
        k_fld("localNorm", k_arr(k_tn("Place"), k_arr(k_tn("Coin"), k_tn("PosQ")))),
        k_fld("arch_one", Ast.TEq{Ast.EApp{k_ev("archNorm"), [k_ev("oneC")]}, k_ev("posOne")}),
        k_fld("local_one", k_darr("p", k_tn("Place"), Ast.TEq{Ast.EApp{k_ev("localNorm"), [k_ev("p"), k_ev("oneC")]}, k_ev("posOne")})),
        k_fld("arch_mul", k_darr("x", k_tn("Coin"), k_darr("y", k_tn("Coin"), Ast.TEq{Ast.EApp{k_ev("archNorm"), [Ast.EApp{k_ev("mulC"), [k_ev("x"), k_ev("y")]}]}, Ast.EBin{"*", Ast.EApp{k_ev("archNorm"), [k_ev("x")]}, Ast.EApp{k_ev("archNorm"), [k_ev("y")]}}}))),
        k_fld("local_mul", k_darr("p", k_tn("Place"), k_darr("x", k_tn("Coin"), k_darr("y", k_tn("Coin"), Ast.TEq{Ast.EApp{k_ev("localNorm"), [k_ev("p"), Ast.EApp{k_ev("mulC"), [k_ev("x"), k_ev("y")]}]}, Ast.EBin{"*", Ast.EApp{k_ev("localNorm"), [k_ev("p"), k_ev("x")]}, Ast.EApp{k_ev("localNorm"), [k_ev("p"), k_ev("y")]}}})))),
        k_fld("support", k_arr(k_tn("Coin"), k_app("List", k_tn("Place")))),
        k_fld("product_formula", k_darr("g", k_tn("Coin"), Ast.TEq{Ast.EBin{"*", Ast.EApp{k_ev("archNorm"), [k_ev("g")]}, Ast.EApp{k_ev("prodPosQ"), [Ast.EApp{k_ev("support"), [k_ev("g")]}]}}, k_ev("posOne")}))
      ]},
    # HeightLe (stdlib/wallets.bend Type)
    StructInfo{False{}, "HeightLe", "Kernel.Wallet",
      [k_param("W", k_tn("WalletSystem")), k_param("C", k_tn("PosQ")), k_param("y", k_arr(k_tn("W.Place"), k_tn("W.Coin")))],
      [k_fld("H", k_tn("W.Coin")), k_fld("A", k_tn("PosQ")), k_fld("E", k_arr(k_tn("W.Place"), k_tn("PosQ")))],
      Nil{},
      [k_fld("H", k_tn("W.Coin")), k_fld("A", k_tn("PosQ")), k_fld("E", k_arr(k_tn("W.Place"), k_tn("PosQ")))]},
    # ProofEconomy (stdlib/compass.bend Type)
    StructInfo{True{}, "ProofEconomy", "Kernel.Compass", Nil{},
      [
        k_fld("searchCost", k_arr(k_tn("Nat"), k_tn("Nat"))),
        k_fld("catCost", k_arr(k_tn("Nat"), k_tn("Nat"))),
        k_fld("budget", k_arr(k_tn("Nat"), k_tn("Nat")))
      ],
      [
        k_fld("strong_hardness", k_darr("m", k_tn("Nat"), Ast.TPred{"Nat.le", [Ast.EApp{k_ev("Nat.pow4"), [k_ev("m")]}, Ast.EApp{k_ev("searchCost"), [k_ev("m")]}]})),
        k_fld("functor_compression", k_darr("m", k_tn("Nat"), Ast.TPred{"Nat.le", [Ast.EApp{k_ev("catCost"), [k_ev("m")]}, Ast.EApp{k_ev("cat_depth"), [k_ev("m")]}]})),
        k_fld("budget_eq", k_darr("m", k_tn("Nat"), Ast.TPEq{Ast.EApp{k_ev("budget"), [k_ev("m")]}, Ast.EApp{k_ev("linear_budget"), [k_ev("m")]}}))
      ],
      [
        k_fld("searchCost", k_arr(k_tn("Nat"), k_tn("Nat"))),
        k_fld("catCost", k_arr(k_tn("Nat"), k_tn("Nat"))),
        k_fld("budget", k_arr(k_tn("Nat"), k_tn("Nat"))),
        k_fld("strong_hardness", k_darr("m", k_tn("Nat"), Ast.TPred{"Nat.le", [Ast.EApp{k_ev("Nat.pow4"), [k_ev("m")]}, Ast.EApp{k_ev("searchCost"), [k_ev("m")]}]})),
        k_fld("functor_compression", k_darr("m", k_tn("Nat"), Ast.TPred{"Nat.le", [Ast.EApp{k_ev("catCost"), [k_ev("m")]}, Ast.EApp{k_ev("cat_depth"), [k_ev("m")]}]})),
        k_fld("budget_eq", k_darr("m", k_tn("Nat"), Ast.TPEq{Ast.EApp{k_ev("budget"), [k_ev("m")]}, Ast.EApp{k_ev("linear_budget"), [k_ev("m")]}}))
      ]},
    # KernelSmokeCert (kernel/ToN.bend Type)
    StructInfo{False{}, "KernelSmokeCert", "Kernel.Kernel",
      [k_param("L", k_tn("LogSystem")), k_param("fe", k_tn("FactorEntry")), k_param("omega", k_tn("HQ")), k_param("v", k_tn("HQ")), k_param("Tw", k_tn("TradeWeight")), k_param("p", k_tn("TwoSpin")), k_param("PE", k_tn("ProofEconomy")), k_param("k", k_tn("Nat"))],
      Nil{}, Nil{}, Nil{}},
    # ScaleTower (kernel/scales.bend Type)
    StructInfo{True{}, "ScaleTower", "Kernel.Scales", Nil{},
      [k_fld("gap", k_arr(k_tn("Nat"), k_tn("Q")))],
      [
        k_fld("gap_nonneg", k_darr("k", k_tn("Nat"), k_pred1("qNonneg", Ast.EApp{k_ev("gap"), [k_ev("k")]}))),
        k_fld("coarse_noninc", k_darr("k", k_tn("Nat"), Ast.TLe{Ast.EApp{k_ev("gap"), [Ast.EApp{k_ev("Succ"), [k_ev("k")]}]}, Ast.EApp{k_ev("gap"), [k_ev("k")]}}))
      ],
      [
        k_fld("gap", k_arr(k_tn("Nat"), k_tn("Q"))),
        k_fld("gap_nonneg", k_darr("k", k_tn("Nat"), k_pred1("qNonneg", Ast.EApp{k_ev("gap"), [k_ev("k")]}))),
        k_fld("coarse_noninc", k_darr("k", k_tn("Nat"), Ast.TLe{Ast.EApp{k_ev("gap"), [Ast.EApp{k_ev("Succ"), [k_ev("k")]}]}, Ast.EApp{k_ev("gap"), [k_ev("k")]}}))
      ]},
    # ScaleReflectingTower (stdlib/scale_reflection.bend Type)
    StructInfo{False{}, "ScaleReflectingTower", "Stdlib.ScaleReflection", Nil{},
      [k_fld("tower", k_tn("ScaleTower"))],
      [k_fld("reflecting", k_pred1("IsScaleReflecting", k_ev("tower")))],
      [k_fld("tower", k_tn("ScaleTower")), k_fld("reflecting", k_pred1("IsScaleReflecting", k_ev("tower")))]},
    # ForcingPoset (kernel/syntactic_forcing.bend Type)
    StructInfo{True{}, "ForcingPoset", "Kernel.Forcing", Nil{},
      [
        k_fld("Cond", k_tn("Data")),
        k_fld("le", k_arr(k_tn("Cond"), k_arr(k_tn("Cond"), k_tn("Data"))))
      ],
      [
        k_fld("le_refl", k_darr("p", k_tn("Cond"), Ast.TPred{"le", [k_ev("p"), k_ev("p")]})),
        k_fld("le_trans", k_darr("r", k_tn("Cond"), k_darr("q", k_tn("Cond"), k_darr("p", k_tn("Cond"),
          k_arr(Ast.TPred{"le", [k_ev("r"), k_ev("q")]}, k_arr(Ast.TPred{"le", [k_ev("q"), k_ev("p")]}, Ast.TPred{"le", [k_ev("r"), k_ev("p")]}))))))
      ],
      [
        k_fld("Cond", k_tn("Data")),
        k_fld("le", k_arr(k_tn("Cond"), k_arr(k_tn("Cond"), k_tn("Data")))),
        k_fld("le_refl", k_darr("p", k_tn("Cond"), Ast.TPred{"le", [k_ev("p"), k_ev("p")]})),
        k_fld("le_trans", k_darr("r", k_tn("Cond"), k_darr("q", k_tn("Cond"), k_darr("p", k_tn("Cond"),
          k_arr(Ast.TPred{"le", [k_ev("r"), k_ev("q")]}, k_arr(Ast.TPred{"le", [k_ev("q"), k_ev("p")]}, Ast.TPred{"le", [k_ev("r"), k_ev("p")]}))))))
      ]},
    # ForcingFrame (kernel/syntactic_forcing.bend Type)
    StructInfo{True{}, "ForcingFrame", "Kernel.Forcing", Nil{},
      [
        k_fld("poset", k_tn("ForcingPoset")),
        k_fld("val", k_arr(k_tn("ForcingPoset.Cond"), k_arr(k_tn("Nat"), k_tn("Data"))))
      ],
      Nil{},
      [
        k_fld("poset", k_tn("ForcingPoset")),
        k_fld("val", k_arr(k_tn("ForcingPoset.Cond"), k_arr(k_tn("Nat"), k_tn("Data"))))
      ]},
    # RuleSystem (kernel/syntactic_forcing.bend Type)
    StructInfo{True{}, "RuleSystem", "Kernel.Forcing", Nil{},
      [
        k_fld("Form", k_tn("Data")),
        k_fld("Derives", k_arr(k_tn("Form"), k_arr(k_tn("Form"), k_tn("Data")))),
        k_fld("top", k_tn("Form"))
      ],
      Nil{},
      [
        k_fld("Form", k_tn("Data")),
        k_fld("Derives", k_arr(k_tn("Form"), k_arr(k_tn("Form"), k_tn("Data")))),
        k_fld("top", k_tn("Form"))
      ]},
    # ExtCat (kernel/topos_core.bend Type)
    StructInfo{True{}, "ExtCat", "Kernel.ToposCore", Nil{},
      [
        k_fld("Obj", k_tn("Data")),
        k_fld("Hom", k_arr(k_tn("Obj"), k_arr(k_tn("Obj"), k_tn("Data")))),
        k_fld("heq", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_arr(k_app2("Hom", k_tn("A"), k_tn("B")), k_arr(k_app2("Hom", k_tn("A"), k_tn("B")), k_tn("Data")))))),
        k_fld("id", k_darr("A", k_tn("Obj"), k_app2("Hom", k_tn("A"), k_tn("A")))),
        k_fld("comp", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_darr("D", k_tn("Obj"), k_arr(k_app2("Hom", k_tn("B"), k_tn("D")), k_arr(k_app2("Hom", k_tn("A"), k_tn("B")), k_app2("Hom", k_tn("A"), k_tn("D"))))))))
      ],
      Nil{},
      [
        k_fld("Obj", k_tn("Data")),
        k_fld("Hom", k_arr(k_tn("Obj"), k_arr(k_tn("Obj"), k_tn("Data")))),
        k_fld("heq", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_arr(k_app2("Hom", k_tn("A"), k_tn("B")), k_arr(k_app2("Hom", k_tn("A"), k_tn("B")), k_tn("Data")))))),
        k_fld("id", k_darr("A", k_tn("Obj"), k_app2("Hom", k_tn("A"), k_tn("A")))),
        k_fld("comp", k_darr("A", k_tn("Obj"), k_darr("B", k_tn("Obj"), k_darr("D", k_tn("Obj"), k_arr(k_app2("Hom", k_tn("B"), k_tn("D")), k_arr(k_app2("Hom", k_tn("A"), k_tn("B")), k_app2("Hom", k_tn("A"), k_tn("D"))))))))
      ]},
    # Iff (kernel/full_topos.bend Type)
    StructInfo{False{}, "Iff", "Kernel.Topos",
      [k_param("P", k_tn("Type")), k_param("Q", k_tn("Type"))],
      [k_fld("to", k_arr(k_tn("P"), k_tn("Q"))), k_fld("fro", k_arr(k_tn("Q"), k_tn("P")))],
      Nil{},
      [k_fld("to", k_arr(k_tn("P"), k_tn("Q"))), k_fld("fro", k_arr(k_tn("Q"), k_tn("P")))]},
    # GenSetoid (kernel/full_topos.bend Type)
    StructInfo{True{}, "GenSetoid", "Kernel.Topos", Nil{},
      [k_fld("Carrier", k_tn("Data")), k_fld("eq", k_arr(k_tn("Carrier"), k_arr(k_tn("Carrier"), k_tn("Data"))))],
      Nil{},
      [k_fld("Carrier", k_tn("Data")), k_fld("eq", k_arr(k_tn("Carrier"), k_arr(k_tn("Carrier"), k_tn("Data")))) ]},
    # SmallCat (kernel/full_topos.bend Type)
    StructInfo{True{}, "SmallCat", "Kernel.Topos", Nil{}, Nil{}, Nil{}, Nil{}},
    # NaiveComprehensionUniverse & DiagonalTruthSystem (kernel/russell_boundary.bend Type)
    StructInfo{False{}, "NaiveComprehensionUniverse", "Kernel.Russell", Nil{}, Nil{}, Nil{}, Nil{}},
    StructInfo{False{}, "DiagonalTruthSystem", "Kernel.Russell", Nil{}, Nil{}, Nil{}, Nil{}},
    # SoundOmegaTheory (kernel/omega_maximality.bend Type)
    StructInfo{False{}, "SoundOmegaTheory", "Kernel.OmegaMax",
      [k_param("T", k_arr(k_tn("NNFForm"), k_tn("Type")))], Nil{}, Nil{}, Nil{}},
    # PosetMorphism & ForcingProjection (stdlib/product_forcing.bend Type)
    StructInfo{False{}, "PosetMorphism", "Stdlib.ProductForcing",
      [k_param("P", k_tn("ForcingPoset")), k_param("Q", k_tn("ForcingPoset"))], Nil{}, Nil{}, Nil{}},
    StructInfo{False{}, "ForcingProjection", "Stdlib.ProductForcing",
      [k_param("P", k_tn("ForcingPoset")), k_param("Q", k_tn("ForcingPoset"))], Nil{}, Nil{}, Nil{}},
    # EndoFunctor & InitialAlg (stdlib/scale_reflection.bend Type)
    StructInfo{False{}, "EndoFunctor", "Stdlib.ScaleReflection",
      [k_param("C", k_tn("ExtCat"))], Nil{}, Nil{}, Nil{}},
    StructInfo{False{}, "InitialAlg", "Stdlib.ScaleReflection",
      [k_param("C", k_tn("ExtCat")), k_param("F", k_app("EndoFunctor", k_tn("C")))], Nil{}, Nil{}, Nil{}}
  ]

def kernel_defs_q() -> List<&2, DefInfo>:
  [
    # Q constants & arithmetic (kernel/rationals.bend)
    k_def0("Kernel.Base", "qZero", "Q"), k_def0("Kernel.Base", "qOne", "Q"), k_def0("Kernel.Base", "qNegOne", "Q"),
    k_def0("Kernel.Base", "qTwo", "Q"), k_def0("Kernel.Base", "qThree", "Q"), k_def0("Kernel.Base", "qFour", "Q"), k_def0("Kernel.Base", "qFive", "Q"),
    k_def0("Kernel.Base", "qHalf", "Q"), k_def0("Kernel.Base", "qThird", "Q"), k_def0("Kernel.Base", "qQuarter", "Q"), k_def0("Kernel.Base", "qFifteenth", "Q"),
    k_def0("Kernel.Base", "Q.zero", "Q"), k_def0("Kernel.Base", "Q.one", "Q"), k_def0("Kernel.Base", "Q.half", "Q"),
    k_def0("Kernel.Base", "Q.two", "Q"), k_def0("Kernel.Base", "Q.three", "Q"), k_def0("Kernel.Base", "Q.four", "Q"), k_def0("Kernel.Base", "Q.five", "Q"),
    k_def1("Kernel.Base", "qOfPos", "p", "PosQ", "Q"), k_def1("Kernel.Base", "Q.of_posq", "p", "PosQ", "Q"),
    k_def1("Kernel.Base", "qInvPos", "p", "PosQ", "Q"), k_def1("Kernel.Base", "Q.inv_posq", "p", "PosQ", "Q"),
    k_def1("Kernel.Base", "qOfNat", "n", "Nat", "Q"), k_def1("Kernel.Base", "Q.of_nat", "n", "Nat", "Q"),
    k_def1("Kernel.Base", "qOfZ", "z", "Z", "Q"), k_def1("Kernel.Base", "Q.of_z", "z", "Z", "Q"),
    k_def1("Kernel.Base", "qNeg", "a", "Q", "Q"), k_def1("Kernel.Base", "Q.neg", "a", "Q", "Q"),
    k_def1("Kernel.Base", "qSq", "a", "Q", "Q"), k_def1("Kernel.Base", "Q.sq", "a", "Q", "Q"),
    k_def2("Kernel.Base", "qAdd", "a", "Q", "b", "Q", "Q"), k_def2("Kernel.Base", "Q.add", "a", "Q", "b", "Q", "Q"),
    k_def2("Kernel.Base", "qSub", "a", "Q", "b", "Q", "Q"), k_def2("Kernel.Base", "Q.sub", "a", "Q", "b", "Q", "Q"),
    k_def2("Kernel.Base", "qMul", "a", "Q", "b", "Q", "Q"), k_def2("Kernel.Base", "Q.mul", "a", "Q", "b", "Q", "Q"),
    k_def2("Kernel.Base", "qDivPos", "a", "Q", "d", "PosQ", "Q"), k_def2("Kernel.Base", "Q.div_posq", "a", "Q", "d", "PosQ", "Q"),
    # Pillar Q constants (gauge & compass)
    k_def0("Kernel.Gauge", "qNegThird", "Q"), k_def0("Kernel.Gauge", "qTwelfth", "Q"),
    k_def0("Kernel.Gauge", "qNegFifteenth", "Q"), k_def0("Kernel.Gauge", "qThirtieth", "Q"),
    k_def0("Kernel.Gauge", "qFortyFifth", "Q"),
    k_def0("Kernel.Compass", "qFiftySixth", "Q"), k_def0("Kernel.Compass", "qTwentyFour", "Q"),
    k_def0("Kernel.Compass", "qFiftySix", "Q"), k_def0("Kernel.Compass", "qThreeSevenths", "Q"),
    k_def0("Kernel.Compass", "qNegSeventh", "Q"), k_def0("Kernel.Compass", "qNegThirtyFifth", "Q"),
    k_def1("Kernel.Compass", "nat_to_q", "n", "Nat", "Q"),
    k_def1("Kernel.Compass", "harmonic_bound", "k", "Pos", "Q"),
    k_def1("Kernel.Compass", "cq_norm_sq", "z", "CQ", "Q"),
    # HQ/CQ projections & functionals returning Q (kernel/rationals.bend)
    k_def1("Kernel.Base", "CQ.re", "s", "CQ", "Q"), k_def1("Kernel.Base", "CQ.im", "s", "CQ", "Q"),
    k_def1("Kernel.Base", "HQ.w", "q", "HQ", "Q"), k_def1("Kernel.Base", "HQ.x", "q", "HQ", "Q"),
    k_def1("Kernel.Base", "HQ.y", "q", "HQ", "Q"), k_def1("Kernel.Base", "HQ.z", "q", "HQ", "Q"),
    k_def1("Kernel.Base", "hNormSq", "q", "HQ", "Q"), k_def1("Kernel.Base", "HQ.norm_sq", "q", "HQ", "Q"),
    k_def2("Kernel.Base", "hDot3", "a", "HQ", "b", "HQ", "Q"), k_def2("Kernel.Base", "HQ.dot3", "a", "HQ", "b", "HQ", "Q"),
    k_def1("Kernel.Base", "wilsonAction", "q", "HQ", "Q"), k_def1("Kernel.Base", "HQ.wilson", "q", "HQ", "Q"),
    k_def2("Kernel.Base", "erased", "before", "A", "after", "A", "Q"),
    k_def1("Kernel.Base", "Governed.phi", "a", "A", "Q"),
    # EquiCat, Entropy, Time, Category Q-valued functionals
    k_def5("Kernel.EquiCat", "catErased", "C", "EquiCat", "A", "C.Obj", "B", "C.Obj", "f", "Hom", "s", "State", "Q"),
    k_def3("Kernel.Entropy", "klTerm", "L", "LogSystem", "p", "PosQ", "q", "PosQ", "Q"),
    k_def3("Kernel.Entropy", "klGap", "L", "LogSystem", "p", "PosQ", "q", "PosQ", "Q"),
    k_def2("Kernel.Entropy", "klDiv", "L", "LogSystem", "ws", "List", "Q"),
    k_def2("Kernel.Entropy", "totalGap", "L", "LogSystem", "ws", "List", "Q"),
    k_def1("Kernel.Entropy", "sumP", "ws", "List", "Q"), k_def1("Kernel.Entropy", "sumQ", "ws", "List", "Q"),
    k_def5("Kernel.Entropy", "erasedInfo", "L", "LogSystem", "p1", "PosQ", "q1", "PosQ", "p2", "PosQ", "q2", "PosQ", "Q"),
    k_def2("Kernel.Entropy", "betaFreeEnergy", "L", "LogSystem", "es", "List", "Q"),
    k_def2("Kernel.Entropy", "sumLnPos", "L", "LogSystem", "xs", "List", "Q"),
    k_def2("Kernel.Time", "spinNegentropy", "L", "LogSystem", "s", "SpinState", "Q"),
    k_def2("Kernel.Time", "modularSpeed", "L", "LogSystem", "s", "SpinState", "Q"),
    k_def2("Kernel.Time", "spinGeometricExcess", "L", "LogSystem", "s", "SpinState", "Q"),
    k_def2("Kernel.Time", "alignPhi", "u", "HQ", "v", "HQ", "Q"),
    k_def3("Kernel.Category", "contractionErased", "L", "LogSystem", "C", "SpinContraction", "s", "SpinState", "Q"),
    k_def2("Kernel.Category", "twoPhi", "L", "LogSystem", "p", "TwoSpin", "Q"),
    k_def3("Kernel.Category", "tradeErased", "L", "LogSystem", "W", "TradeWeight", "p", "TwoSpin", "Q"),
    k_def2("Kernel.Category", "adelicNegentropy", "L", "LogSystem", "ws", "List", "Q"),
    k_def1("Kernel.Category", "adelicRadiusSqSum", "ws", "List", "Q"),
    k_def2("Kernel.Category", "adelicDissipation", "L", "LogSystem", "ws", "List", "Q"),
    # Modernized closure Q-valued functionals (Naturals, Scales, RG)
    k_def1("Kernel.Naturals", "q_of_nat", "n", "Nat", "Q"),
    k_def1("Kernel.Scales", "unit_frac", "k", "Nat", "Q"),
    k_def2("Kernel.RG", "rg_gap", "r", "Q", "k", "Nat", "Q"),
    k_def2("Kernel.RG", "rg_degree", "r", "Q", "k", "Nat", "Q"),
    k_def1("Kernel.RG", "beta_crit", "r", "Q", "Q")
  ]

def kernel_defs_other() -> List<&2, DefInfo>:
  [
    # PosQ constants & arithmetic (kernel/rationals.bend + stdlib/gauge.bend)
    k_def0("Kernel.Base", "posOne", "PosQ"), k_def0("Kernel.Base", "posTwo", "PosQ"), k_def0("Kernel.Base", "posThree", "PosQ"),
    k_def0("Kernel.Base", "posFour", "PosQ"), k_def0("Kernel.Base", "posFive", "PosQ"), k_def0("Kernel.Base", "posSeven", "PosQ"),
    k_def0("Kernel.Base", "posEight", "PosQ"), k_def0("Kernel.Base", "posFifteen", "PosQ"), k_def0("Kernel.Base", "posHalf", "PosQ"),
    k_def0("Kernel.Base", "posThird", "PosQ"), k_def0("Kernel.Base", "posTwoThirds", "PosQ"), k_def0("Kernel.Base", "posQuarter", "PosQ"),
    k_def0("Kernel.Base", "posOneQuarter", "PosQ"), k_def0("Kernel.Base", "posThreeQuarters", "PosQ"),
    k_def0("Kernel.Gauge", "posTwelfth", "PosQ"), k_def0("Kernel.Gauge", "posFifteenth", "PosQ"),
    k_def0("Kernel.Gauge", "posThirtieth", "PosQ"), k_def0("Kernel.Gauge", "posFortyFifth", "PosQ"),
    k_def0("Kernel.Gauge", "posEightFifteenths", "PosQ"), k_def0("Kernel.Gauge", "posSevenFifteenths", "PosQ"),
    k_def0("Kernel.Base", "PosQ.one", "PosQ"), k_def0("Kernel.Base", "PosQ.half", "PosQ"),
    k_def1("Kernel.Base", "posOfN", "n", "Nat", "PosQ"), k_def1("Kernel.Base", "posInv", "x", "PosQ", "PosQ"),
    k_def1("Kernel.Base", "PosQ.inv", "x", "PosQ", "PosQ"),
    k_def2("Kernel.Base", "posAdd", "a", "PosQ", "b", "PosQ", "PosQ"), k_def2("Kernel.Base", "PosQ.add", "a", "PosQ", "b", "PosQ", "PosQ"),
    k_def2("Kernel.Base", "posMul", "a", "PosQ", "b", "PosQ", "PosQ"), k_def2("Kernel.Base", "PosQ.mul", "a", "PosQ", "b", "PosQ", "PosQ"),
    k_def2("Kernel.Base", "posDiv", "a", "PosQ", "b", "PosQ", "PosQ"), k_def2("Kernel.Base", "PosQ.div", "a", "PosQ", "b", "PosQ", "PosQ"),
    k_def2("Kernel.Base", "posPow", "a", "PosQ", "k", "Nat", "PosQ"), k_def2("Kernel.Base", "PosQ.pow", "a", "PosQ", "k", "Nat", "PosQ"),
    k_def1("Kernel.Base", "prodPosQ", "xs", "List", "PosQ"), k_def1("Kernel.Base", "PosQ.prod", "xs", "List", "PosQ"),
    # Wallet PosQ operations (stdlib/wallets.bend)
    k_def2("Kernel.Wallet", "powPosQ", "baseM1", "Nat", "e", "Nat", "PosQ"),
    k_def1("Kernel.Wallet", "entryArch", "fe", "FactorEntry", "PosQ"),
    k_def1("Kernel.Wallet", "entryPadic", "fe", "FactorEntry", "PosQ"),
    k_def1("Kernel.Wallet", "factoredArch", "fs", "List", "PosQ"),
    k_def1("Kernel.Wallet", "factoredPadicProd", "fs", "List", "PosQ"),
    k_def3("Kernel.Wallet", "prodLocal", "W", "WalletSystem", "g", "W.Coin", "L", "List", "PosQ"),
    k_def1("Kernel.Wallet", "unitFamily", "W", "WalletSystem", "Type"),
    k_def3("Kernel.Wallet", "powCoin", "W", "WalletSystem", "c", "W.Coin", "n", "Nat", "W.Coin"),
    # Spin PosQ operations (stdlib/time.bend)
    k_def1("Kernel.Time", "spinDet4", "s", "SpinState", "PosQ"),
    # HQ constants & operations (kernel/rationals.bend + kernel/primes.bend + gauge + time + compass)
    k_def0("Kernel.Base", "hZero", "HQ"), k_def0("Kernel.Base", "hOne", "HQ"), k_def0("Kernel.Base", "hI", "HQ"), k_def0("Kernel.Base", "hJ", "HQ"), k_def0("Kernel.Base", "hK", "HQ"),
    k_def0("Kernel.Primes", "hUnitSum", "HQ"),
    k_def0("Kernel.Primes", "hurwitzHalf", "HQ"),
    k_def0("Kernel.Primes", "alpha1", "HQ"), k_def0("Kernel.Primes", "alpha2", "HQ"), k_def0("Kernel.Primes", "alpha3", "HQ"), k_def0("Kernel.Primes", "alpha4", "HQ"),
    k_def0("Kernel.Primes", "beta1", "HQ"), k_def0("Kernel.Primes", "beta2", "HQ"), k_def0("Kernel.Primes", "beta3", "HQ"),
    k_def0("Kernel.Primes", "beta4", "HQ"), k_def0("Kernel.Primes", "beta5", "HQ"), k_def0("Kernel.Primes", "beta6", "HQ"),
    k_def0("Kernel.Base", "HQ.zero", "HQ"), k_def0("Kernel.Base", "HQ.one", "HQ"), k_def0("Kernel.Base", "HQ.i", "HQ"), k_def0("Kernel.Base", "HQ.j", "HQ"), k_def0("Kernel.Base", "HQ.k", "HQ"),
    k_def1("Kernel.Base", "hNeg", "q", "HQ", "HQ"), k_def1("Kernel.Base", "HQ.neg", "q", "HQ", "HQ"),
    k_def1("Kernel.Base", "hConj", "q", "HQ", "HQ"), k_def1("Kernel.Base", "HQ.conj", "q", "HQ", "HQ"),
    k_def2("Kernel.Base", "hAdd", "a", "HQ", "b", "HQ", "HQ"), k_def2("Kernel.Base", "HQ.add", "a", "HQ", "b", "HQ", "HQ"),
    k_def2("Kernel.Base", "hSub", "a", "HQ", "b", "HQ", "HQ"), k_def2("Kernel.Base", "HQ.sub", "a", "HQ", "b", "HQ", "HQ"),
    k_def2("Kernel.Base", "hScale", "s", "Q", "q", "HQ", "HQ"), k_def2("Kernel.Base", "HQ.scale", "s", "Q", "q", "HQ", "HQ"),
    k_def2("Kernel.Base", "hMul", "a", "HQ", "b", "HQ", "HQ"), k_def2("Kernel.Base", "HQ.mul", "a", "HQ", "b", "HQ", "HQ"),
    k_def2("Kernel.Base", "hComm", "a", "HQ", "b", "HQ", "HQ"), k_def2("Kernel.Base", "HQ.comm", "a", "HQ", "b", "HQ", "HQ"),
    k_def2("Kernel.Primes", "primeWave_act", "w", "PrimeWave", "v", "HQ", "HQ"),
    k_def2("Kernel.Time", "modularGenerator", "L", "LogSystem", "s", "SpinState", "HQ"),
    k_def2("Kernel.Time", "rotateSpinAxis", "g", "HQ", "u", "HQ", "HQ"),
    k_def2("Kernel.Time", "alignTorque", "u", "HQ", "v", "HQ", "HQ"),
    k_def2("Kernel.Gauge", "spinFrame_act", "u", "SpinFrame", "X", "HQ", "HQ"),
    k_def2("Kernel.Gauge", "conjBy", "p", "HQ", "v", "HQ", "HQ"),
    k_def1("Kernel.Gauge", "pureBasisDecomp", "v", "HQ", "HQ"),
    k_def3("Kernel.Gauge", "pathProdOrig", "x", "SpinFrame", "y", "SpinFrame", "P", "GaugePath", "HQ"),
    k_def3("Kernel.Gauge", "pathProdTrans", "x", "SpinFrame", "y", "SpinFrame", "P", "GaugePath", "HQ"),
    k_def1("Kernel.Gauge", "hecke3", "v", "HQ", "HQ"),
    k_def1("Kernel.Gauge", "hecke3Sum", "v", "HQ", "HQ"),
    k_def1("Kernel.Gauge", "hecke5", "v", "HQ", "HQ"),
    k_def1("Kernel.Gauge", "hecke5Sum", "v", "HQ", "HQ"),
    k_def1("Kernel.Compass", "hecke7", "v", "HQ", "HQ"),
    k_def1("Kernel.Compass", "hecke7Sum", "v", "HQ", "HQ"),
    k_def1("Kernel.Compass", "hecke7Half1", "v", "HQ", "HQ"),
    k_def1("Kernel.Compass", "hecke7Half2", "v", "HQ", "HQ"),
    k_def1("Kernel.Compass", "hurwitz_breaker", "m", "Nat", "HQ"),
    k_def4("Kernel.Compass", "lipschitz", "a", "Z", "b", "Z", "c", "Z", "d", "Z", "HQ"),
    # CQ / DualQ / DualHQ
    k_def1("Kernel.Base", "CQ.one_sub", "s", "CQ", "CQ"),
    k_def0("Kernel.Compass", "cq_zero", "CQ"),
    k_def2("Kernel.Compass", "cq_mul", "z", "CQ", "w", "CQ", "CQ"),
    k_def1("Kernel.Compass", "cq_conj", "z", "CQ", "CQ"),
    k_def2("Kernel.Compass", "cq_sub", "z", "CQ", "w", "CQ", "CQ"),
    k_def2("Kernel.Compass", "cq_scale", "s", "Q", "z", "CQ", "CQ"),
    k_def2("Kernel.Primes", "dualQ_add", "a", "DualQ", "b", "DualQ", "DualQ"),
    k_def2("Kernel.Primes", "dualQ_mul", "a", "DualQ", "b", "DualQ", "DualQ"),
    k_def3("Kernel.Time", "dualQ_ln", "L", "LogSystem", "x", "PosQ", "v", "Q", "DualQ"),
    k_def4("Kernel.Time", "dualQ_klTerm", "L", "LogSystem", "p", "PosQ", "dp", "Q", "q", "PosQ", "DualQ"),
    k_def3("Kernel.Time", "dualSpinNegentropy", "L", "LogSystem", "s", "SpinState", "rDot", "Q", "DualQ"),
    k_def0("Kernel.Primes", "dualH_one", "DualHQ"),
    k_def1("Kernel.Primes", "dualH_const", "a", "HQ", "DualHQ"),
    k_def1("Kernel.Primes", "dualH_conj", "X", "DualHQ", "DualHQ"),
    k_def2("Kernel.Primes", "dualH_mul", "X", "DualHQ", "Y", "DualHQ", "DualHQ"),
    k_def1("Kernel.Time", "spinTurn", "omega", "HQ", "DualHQ"),
    k_def2("Kernel.Time", "spinEvolve", "omega", "HQ", "A", "HQ", "DualHQ"),
    k_def2("Kernel.Gauge", "spinFrame_tangent", "u", "SpinFrame", "X", "DualHQ", "DualHQ"),
    # Higher Kernel objects & functions
    k_def0("Kernel.Gauge", "spinFrame_id", "SpinFrame"),
    k_def1("Kernel.Gauge", "spinFrame_dag", "u", "SpinFrame", "SpinFrame"),
    k_def2("Kernel.Gauge", "spinFrame_comp", "v", "SpinFrame", "u", "SpinFrame", "SpinFrame"),
    k_def2("Kernel.Primes", "primeWave_comp", "w2", "PrimeWave", "w1", "PrimeWave", "PrimeWave"),
    k_def0("Kernel.Category", "testOrderedSpin", "SpinState"),
    k_def0("Kernel.Category", "heatDeathSpin", "SpinState"),
    k_def3("Kernel.Time", "rotateSpinState", "g", "HQ", "hg", "Unit", "s", "SpinState", "SpinState"),
    k_def2("Kernel.Category", "applyContraction", "C", "SpinContraction", "s", "SpinState", "SpinState"),
    k_def3("Kernel.Category", "mixTwoSpins", "W", "TradeWeight", "a", "SpinState", "b", "SpinState", "SpinState"),
    k_def0("Kernel.Category", "hecke3Contraction", "SpinContraction"),
    k_def0("Kernel.Category", "hecke5Contraction", "SpinContraction"),
    k_def1("Kernel.Category", "tradeFlip", "W", "TradeWeight", "TradeWeight"),
    k_def2("Kernel.Category", "runBilateralTrade", "W", "TradeWeight", "p", "TwoSpin", "TwoSpin"),
    k_def1("Kernel.Entropy", "logSystem_of_calculus", "C", "EquiCalculus", "LogSystem"),
    k_def3("Kernel.Entropy", "iterFlow", "S", "EntropyFlowSystem", "k", "Nat", "p", "S.Dist", "S.Dist"),
    k_def1("Kernel.Category", "spinExchCat", "L", "LogSystem", "EquiCat"),
    k_def1("Kernel.Category", "twoSpinExchCat", "L", "LogSystem", "EquiCat"),
    k_def2("Kernel.EquiCat", "governedToEquiCat", "A", "Data", "G", "Governed", "EquiCat"),
    k_def1("Kernel.EquiCat", "equiFunctor_id", "C", "EquiCat", "EquiFunctor"),
    k_def5("Kernel.EquiCat", "equiFunctor_comp", "C", "EquiCat", "D", "EquiCat", "E", "EquiCat", "G", "EquiFunctor", "F", "EquiFunctor", "EquiFunctor"),
    k_def1("Kernel.Category", "spinRotMorph", "u", "SpinFrame", "SpinMorph"),
    k_def1("Kernel.Category", "heckeMorph", "C", "SpinContraction", "SpinMorph"),
    k_def2("Kernel.Category", "SpinMorph.run", "m", "SpinMorph", "s", "SpinState", "SpinState"),
    k_def2("Kernel.Category", "parTensor", "f", "SpinMorph", "g", "SpinMorph", "TwoSpinMorph"),
    k_def1("Kernel.Category", "bilateralTradeMorph", "W", "TradeWeight", "TwoSpinMorph"),
    k_def2("Kernel.Category", "TwoSpinMorph.run", "m", "TwoSpinMorph", "p", "TwoSpin", "TwoSpin"),
    # Compass logic / complexity / anti-boredom defs
    k_def0("Kernel.Compass", "deadRockCat", "EquiCat"),
    k_def0("Kernel.Compass", "cyclicLoopCat", "EquiCat"),
    k_def0("Kernel.Compass", "cyclicLoop_flip_is_iso", "EquiIso"),
    k_def2("Kernel.Compass", "loop_apply", "f", "LoopHom", "b", "Bool", "Bool"),
    k_def2("Kernel.Compass", "loop_comp", "g", "LoopHom", "f", "LoopHom", "LoopHom"),
    k_def1("Kernel.Compass", "linear_budget", "m", "Nat", "Nat"),
    k_def1("Kernel.Compass", "cat_depth", "m", "Nat", "Nat"),
    k_def1("Kernel.Compass", "bag_period", "ps", "List", "Nat"),
    k_def1("Kernel.Compass", "ShellFormula", "n", "Nat", "Type"),
    k_def2("Kernel.Compass", "Holds", "n", "Nat", "f", "Type", "Type"),
    k_def2("Kernel.Compass", "Derives", "n", "Nat", "f", "Type", "Type"),
    k_def1("Kernel.Compass", "Pi1", "P", "Type", "Type"),
    k_def1("Kernel.Compass", "LPO_at", "P", "Type", "Type"),
    k_def1("Kernel.Compass", "Markov_at", "P", "Type", "Type"),
    k_def1("Kernel.Compass", "EventuallyPeriodic", "f", "Type", "Type"),
    k_def1("Kernel.Compass", "Halts", "f", "Type", "Type"),
    k_def1("Kernel.Compass", "AntiBored", "f", "Type", "Type"),
    # List-returning defs
    DefInfo{"spinDistPairs", "Kernel.Time", [k_param("s", k_tn("SpinState"))], k_app("List", k_tn("PairWeight")), k_ev("spinDistPairs")},
    DefInfo{"toPairWeights", "Kernel.Entropy", [k_param("es", k_app("List", k_tn("EnergySlot")))], k_app("List", k_tn("PairWeight")), k_ev("toPairWeights")},
    # Kernel.Naturals (kernel/naturals.bend)
    k_def2("Kernel.Naturals", "nat_mul", "a", "Nat", "b", "Nat", "Nat"),
    k_def2("Kernel.Naturals", "nat_sub", "a", "Nat", "b", "Nat", "Nat"),
    k_def1("Kernel.Naturals", "nat_pred", "n", "Nat", "Nat"),
    k_def1("Kernel.Naturals", "nat_half", "n", "Nat", "Nat"),
    k_def1("Kernel.Naturals", "nat_pow2", "n", "Nat", "Nat"),
    k_def2("Kernel.Naturals", "nat_eq_bool", "a", "Nat", "b", "Nat", "Bool"),
    k_def2("Kernel.Naturals", "nat_le_bool", "a", "Nat", "b", "Nat", "Bool"),
    k_def1("Kernel.Naturals", "is_prime_bool", "n", "Nat", "Bool"),
    k_def2("Kernel.Naturals", "NatLe", "a", "Nat", "b", "Nat", "Data"),
    k_def2("Kernel.Naturals", "NatLt", "a", "Nat", "b", "Nat", "Data"),
    k_def2("Kernel.Naturals", "Divides", "d", "Nat", "m", "Nat", "Data"),
    k_def1("Kernel.Naturals", "IsPrime", "p", "Nat", "Data"),
    # Kernel.Scales (kernel/scales.bend)
    k_def0("Kernel.Scales", "vanishingGapTower", "ScaleTower"),
    k_def1("Kernel.Scales", "constantGapTower", "mu0", "PosQ", "ScaleTower"),
    k_def2("Kernel.Scales", "scale_shift_tower", "T", "ScaleTower", "offset", "Nat", "ScaleTower"),
    DefInfo{"HasAllFiniteGaps", "Kernel.Scales", [k_iparam("T", k_tn("ScaleTower"))], k_tn("Type"), k_ev("HasAllFiniteGaps")},
    DefInfo{"HasUniformContinuumGap", "Kernel.Scales", [k_iparam("T", k_tn("ScaleTower"))], k_tn("Type"), k_ev("HasUniformContinuumGap")},
    # Kernel.RG (kernel/rg_fixed_point.bend)
    DefInfo{"k4_rg_tower", "Kernel.RG",
      [k_param("r", k_tn("Q")), k_param("hr", Ast.TLt{Ast.ENum{"0"}, k_ev("r")})],
      k_tn("ScaleTower"), k_ev("k4_rg_tower")},
    DefInfo{"k4_additive_tower", "Kernel.RG",
      [k_param("c", k_tn("Q")), k_param("hc", Ast.TLt{Ast.ENum{"0"}, k_ev("c")})],
      k_tn("ScaleTower"), k_ev("k4_additive_tower")},
    # Kernel.Forcing (kernel/syntactic_forcing.bend)
    k_def1("Kernel.Forcing", "FNeg", "a", "FProp", "FProp"),
    k_def0("Kernel.Forcing", "SplitPoset", "ForcingPoset"),
    k_def0("Kernel.Forcing", "SplitFrame", "ForcingFrame"),
    k_def0("Kernel.Forcing", "G_prop", "FProp"),
    DefInfo{"Forces", "Kernel.Forcing",
      [k_iparam("F", k_tn("ForcingFrame")), k_param("p", k_tn("ForcingPoset.Cond")), k_param("phi", k_tn("FProp"))],
      k_tn("Type"), k_ev("Forces")},
    DefInfo{"BForces", "Kernel.Forcing",
      [k_iparam("F", k_tn("ForcingFrame")), k_param("p", k_tn("ForcingPoset.Cond")), k_param("phi", k_tn("FProp"))],
      k_tn("Type"), k_ev("BForces")},
    # Kernel.Russell (kernel/russell_boundary.bend)
    k_def1("Kernel.Russell", "Rep", "A", "Type", "Type"),
    k_def2("Kernel.Russell", "Copies", "A", "Type", "n", "Nat", "Type"),
    # Kernel.OmegaCompleteness & Kernel.OmegaMax
    k_def0("Kernel.OmegaCompleteness", "FTrue", "NNFForm"),
    k_def0("Kernel.OmegaCompleteness", "FFalse", "NNFForm"),
    k_def1("Kernel.OmegaCompleteness", "SentenceHolds", "phi", "NNFForm", "Type"),
    k_def1("Kernel.OmegaCompleteness", "SentenceProof", "phi", "NNFForm", "Type"),
    k_def1("Kernel.OmegaMax", "OmegaTheory", "f", "NNFForm", "Type"),
    k_def1("Kernel.OmegaMax", "TruthTheory", "f", "NNFForm", "Type"),
    # Kernel.HurwitzOmega (kernel/hurwitz_omega.bend)
    k_def0("Kernel.HurwitzOmega", "hurw_zero", "Hurw"),
    k_def0("Kernel.HurwitzOmega", "hurw_one", "Hurw"),
    k_def0("Kernel.HurwitzOmega", "hurw_i", "Hurw"),
    k_def0("Kernel.HurwitzOmega", "hurw_j", "Hurw"),
    k_def0("Kernel.HurwitzOmega", "hurw_k", "Hurw"),
    k_def0("Kernel.HurwitzOmega", "hurw_half", "Hurw"),
    k_def1("Kernel.HurwitzOmega", "hurw_neg", "a", "Hurw", "Hurw"),
    k_def1("Kernel.HurwitzOmega", "hurw_conj", "a", "Hurw", "Hurw"),
    k_def2("Kernel.HurwitzOmega", "hurw_add", "a", "Hurw", "b", "Hurw", "Hurw"),
    k_def2("Kernel.HurwitzOmega", "hurw_sub", "a", "Hurw", "b", "Hurw", "Hurw"),
    k_def2("Kernel.HurwitzOmega", "hurw_mul", "p", "Hurw", "q", "Hurw", "Hurw"),
    k_def1("Kernel.HurwitzOmega", "hurw_norm", "q", "Hurw", "Nat"),
    k_def2("Kernel.HurwitzOmega", "hurw_eq", "a", "Hurw", "b", "Hurw", "Data"),
    k_def1("Kernel.HurwitzOmega", "hurw_to_hq", "q", "Hurw", "HQ"),
    k_def0("Kernel.HurwitzOmega", "FormHurwNonComm", "FProp"),
    k_def0("Kernel.HurwitzOmega", "FormHurwHalfUnit", "FProp"),
    k_def0("Kernel.HurwitzOmega", "FormHurwNormMul", "FProp"),
    k_def0("Kernel.HurwitzOmega", "FormHurwRightDiv", "FProp"),
    k_def0("Kernel.HurwitzOmega", "FormHurwLeftDiv", "FProp"),
    # Stdlib.ProductForcing (stdlib/product_forcing.bend)
    k_def0("Stdlib.ProductForcing", "TrivialPoset", "ForcingPoset"),
    k_def2("Stdlib.ProductForcing", "ProdPoset", "P1", "ForcingPoset", "P2", "ForcingPoset", "ForcingPoset"),
    k_def2("Stdlib.ProductForcing", "lift_frame_prod", "F1", "ForcingFrame", "P2", "ForcingPoset", "ForcingFrame"),
    # Stdlib.WoodinOmega (stdlib/woodin_omega_logic.bend)
    k_def2("Stdlib.WoodinOmega", "OmegaValidOver", "F", "ForcingFrame", "phi", "FProp", "Type"),
    k_def1("Stdlib.WoodinOmega", "UniversalOmegaValid", "phi", "FProp", "Type"),
    k_def2("Stdlib.WoodinOmega", "OmegaProofOver", "F", "ForcingFrame", "phi", "FProp", "Type"),
    k_def1("Stdlib.WoodinOmega", "UniversalOmegaProof", "phi", "FProp", "Type"),
    # Stdlib.Shoenfield (stdlib/shoenfield_absoluteness.bend)
    k_def1("Stdlib.Shoenfield", "HurwitzOmegaValid", "phi", "FProp", "Type"),
    k_def0("Stdlib.Shoenfield", "ton_woodin_omega_logic", "WoodinOmegaLogicCert"),
    # Stdlib.ScaleReflection (stdlib/scale_reflection.bend)
    DefInfo{"IsScaleReflecting", "Stdlib.ScaleReflection", [k_iparam("T", k_tn("ScaleTower"))], k_tn("Type"), k_ev("IsScaleReflecting")},
    DefInfo{"ReflectsPast", "Stdlib.ScaleReflection",
      [k_iparam("T", k_tn("ScaleTower")), k_param("mu0", k_tn("PosQ")), k_param("f", k_arr(k_tn("Nat"), k_tn("Nat")))],
      k_tn("Type"), k_ev("ReflectsPast")},
    k_def2("Stdlib.ScaleReflection", "zoom_tower", "T", "ScaleTower", "s", "Nat", "ScaleTower"),
    k_def0("Stdlib.ScaleReflection", "const_degree_q163_tower", "ScaleTower"),
    k_def2("Stdlib.ScaleReflection", "k4_rg_reflecting_tower", "r", "Q", "hr", "Unit", "ScaleReflectingTower"),
    k_def0("Stdlib.ScaleReflection", "const_degree_q163_reflecting_tower", "ScaleReflectingTower"),
    k_def0("Stdlib.ScaleReflection", "ton_scale_reflection", "ScaleReflectionCert")
  ]

def kernel_laws() -> List<&2, LawInfo>:
  [
    # Time pillar
    LawInfo{"spin_negentropy_nonneg", "Kernel.Time",
      [k_param("L", k_tn("LogSystem")), k_param("s", k_tn("SpinState"))],
      Ast.TLe{Ast.ENum{"0"}, Ast.EApp{k_ev("spinNegentropy"), [k_ev("L"), k_ev("s")]}}},
    # EquiCat pillar
    LawInfo{"catErased_nonneg", "Kernel.EquiCat",
      [k_param("C", k_tn("EquiCat")), k_param("A", k_tn("C.Obj")), k_param("B", k_tn("C.Obj")),
       k_param("f", k_app2("C.Hom", k_tn("A"), k_tn("B"))), k_param("s", k_app("C.State", k_tn("A")))],
      Ast.TLe{Ast.ENum{"0"}, Ast.EApp{k_ev("catErased"), [k_ev("C"), k_ev("A"), k_ev("B"), k_ev("f"), k_ev("s")]}}},
    LawInfo{"catErased_id_zero", "Kernel.EquiCat",
      [k_param("C", k_tn("EquiCat")), k_param("A", k_tn("C.Obj")), k_param("s", k_app("C.State", k_tn("A")))],
      Ast.TEq{Ast.EApp{k_ev("catErased"), [k_ev("C"), k_ev("A"), k_ev("A"), Ast.EApp{Ast.EField{k_ev("C"), "id"}, [k_ev("A")]}, k_ev("s")]}, Ast.ENum{"0"}}},
    # Entropy pillar
    LawInfo{"erasedInfo_nonneg", "Kernel.Entropy",
      [k_param("L", k_tn("LogSystem")), k_param("p1", k_tn("PosQ")), k_param("q1", k_tn("PosQ")),
       k_param("p2", k_tn("PosQ")), k_param("q2", k_tn("PosQ"))],
      Ast.TLe{Ast.ENum{"0"}, Ast.EApp{k_ev("erasedInfo"), [k_ev("L"), k_ev("p1"), k_ev("q1"), k_ev("p2"), k_ev("q2")]}}},
    # Wallet pillar
    LawInfo{"entry_product_formula", "Kernel.Wallet",
      [k_param("fe", k_tn("FactorEntry"))],
      Ast.TEq{Ast.EBin{"*", Ast.EApp{k_ev("entryArch"), [k_ev("fe")]}, Ast.EApp{k_ev("entryPadic"), [k_ev("fe")]}}, k_ev("posOne")}},
    # Gauge pillar (Hecke T3 & T5)
    LawInfo{"hecke3_preserves_scalar", "Kernel.Gauge", Nil{},
      Ast.TEq{Ast.EApp{k_ev("hecke3"), [k_ev("hOne")]}, k_ev("hOne")}},
    LawInfo{"hecke5_preserves_scalar", "Kernel.Gauge", Nil{},
      Ast.TEq{Ast.EApp{k_ev("hecke5"), [k_ev("hOne")]}, k_ev("hOne")}},
    LawInfo{"hecke3_contracts_pure_spin", "Kernel.Gauge",
      [k_param("v", k_tn("HQ")), k_param("hPure", k_pred1("IsPureSpin", k_ev("v")))],
      Ast.TEq{Ast.EApp{k_ev("hecke3"), [k_ev("v")]}, Ast.EApp{k_ev("hScale"), [k_ev("qNegThird"), k_ev("v")]}}},
    LawInfo{"hecke5_contracts_pure_spin", "Kernel.Gauge",
      [k_param("v", k_tn("HQ")), k_param("hPure", k_pred1("IsPureSpin", k_ev("v")))],
      Ast.TEq{Ast.EApp{k_ev("hecke5"), [k_ev("v")]}, Ast.EApp{k_ev("hScale"), [k_ev("qNegFifteenth"), k_ev("v")]}}},
    # Compass pillar (Hecke T7 & H_omega consistency)
    LawInfo{"hecke7_preserves_scalar", "Kernel.Compass", Nil{},
      Ast.TEq{Ast.EApp{k_ev("hecke7"), [k_ev("hOne")]}, k_ev("hOne")}},
    LawInfo{"hecke7_contracts_pure_spin", "Kernel.Compass",
      [k_param("v", k_tn("HQ")), k_param("hPure", k_pred1("IsPureSpin", k_ev("v")))],
      Ast.TEq{Ast.EApp{k_ev("hecke7"), [k_ev("v")]}, Ast.EApp{k_ev("hScale"), [k_ev("qThreeSevenths"), k_ev("v")]}}},
    # Primes pillar
    LawInfo{"hurwitz_half_spin_is_unit", "Kernel.Primes", Nil{},
      k_pred1("IsUnitSpin", k_ev("hurwitzHalf"))},
    # Category pillar
    LawInfo{"bilateral_trade_conserves_total_spin", "Kernel.Category",
      [k_param("Tw", k_tn("TradeWeight")), k_param("p", k_tn("TwoSpin"))],
      Ast.TEq{
        Ast.EBin{"+", Ast.EField{Ast.EField{Ast.EApp{k_ev("runBilateralTrade"), [k_ev("Tw"), k_ev("p")]}, "s1"}, "r"},
                      Ast.EField{Ast.EField{Ast.EApp{k_ev("runBilateralTrade"), [k_ev("Tw"), k_ev("p")]}, "s2"}, "r"}},
        Ast.EBin{"+", Ast.EField{Ast.EField{k_ev("p"), "s1"}, "r"},
                      Ast.EField{Ast.EField{k_ev("p"), "s2"}, "r"}}}},
    # Naturals pillar (kernel/naturals.bend)
    LawInfo{"nat_le_refl", "Kernel.Naturals",
      [k_param("a", k_tn("Nat"))],
      Ast.TPred{"NatLe", [k_ev("a"), k_ev("a")]}},
    LawInfo{"nat_le_trans", "Kernel.Naturals",
      [k_param("a", k_tn("Nat")), k_param("b", k_tn("Nat")), k_param("c", k_tn("Nat")),
       k_param("h1", Ast.TPred{"NatLe", [k_ev("a"), k_ev("b")]}),
       k_param("h2", Ast.TPred{"NatLe", [k_ev("b"), k_ev("c")]})],
      Ast.TPred{"NatLe", [k_ev("a"), k_ev("c")]}},
    LawInfo{"nat_le_of_lt", "Kernel.Naturals",
      [k_param("a", k_tn("Nat")), k_param("b", k_tn("Nat")),
       k_param("h", Ast.TPred{"NatLt", [k_ev("a"), k_ev("b")]})],
      Ast.TPred{"NatLe", [k_ev("a"), k_ev("b")]}},
    LawInfo{"nat_le_antisym", "Kernel.Naturals",
      [k_param("a", k_tn("Nat")), k_param("b", k_tn("Nat")),
       k_param("h1", Ast.TPred{"NatLe", [k_ev("a"), k_ev("b")]}),
       k_param("h2", Ast.TPred{"NatLe", [k_ev("b"), k_ev("a")]})],
      Ast.TPEq{k_ev("a"), k_ev("b")}},
    LawInfo{"nat_le_total", "Kernel.Naturals",
      [k_param("a", k_tn("Nat")), k_param("b", k_tn("Nat"))],
      Ast.TOr{Ast.TPred{"NatLe", [k_ev("a"), k_ev("b")]}, Ast.TPred{"NatLe", [k_ev("b"), k_ev("a")]}}},
    LawInfo{"nat_add_zero_r", "Kernel.Naturals",
      [k_param("a", k_tn("Nat"))],
      Ast.TPEq{Ast.EBin{"+", k_ev("a"), Ast.ENum{"0"}}, k_ev("a")}},
    LawInfo{"nat_add_comm", "Kernel.Naturals",
      [k_param("a", k_tn("Nat")), k_param("b", k_tn("Nat"))],
      Ast.TPEq{Ast.EBin{"+", k_ev("a"), k_ev("b")}, Ast.EBin{"+", k_ev("b"), k_ev("a")}}},
    LawInfo{"nat_add_assoc", "Kernel.Naturals",
      [k_param("a", k_tn("Nat")), k_param("b", k_tn("Nat")), k_param("c", k_tn("Nat"))],
      Ast.TPEq{Ast.EBin{"+", Ast.EBin{"+", k_ev("a"), k_ev("b")}, k_ev("c")},
               Ast.EBin{"+", k_ev("a"), Ast.EBin{"+", k_ev("b"), k_ev("c")}}}},
    LawInfo{"div_refl", "Kernel.Naturals",
      [k_param("a", k_tn("Nat"))],
      Ast.TPred{"Divides", [k_ev("a"), k_ev("a")]}},
    LawInfo{"div_one", "Kernel.Naturals",
      [k_param("a", k_tn("Nat"))],
      Ast.TPred{"Divides", [Ast.ENum{"1"}, k_ev("a")]}},
    LawInfo{"div_zero", "Kernel.Naturals",
      [k_param("a", k_tn("Nat"))],
      Ast.TPred{"Divides", [k_ev("a"), Ast.ENum{"0"}]}},
    LawInfo{"div_trans", "Kernel.Naturals",
      [k_param("a", k_tn("Nat")), k_param("b", k_tn("Nat")), k_param("c", k_tn("Nat")),
       k_param("h1", Ast.TPred{"Divides", [k_ev("a"), k_ev("b")]}),
       k_param("h2", Ast.TPred{"Divides", [k_ev("b"), k_ev("c")]})],
      Ast.TPred{"Divides", [k_ev("a"), k_ev("c")]}},
    LawInfo{"prime_ge2", "Kernel.Naturals",
      [k_param("p", k_tn("Nat")), k_param("hp", Ast.TPred{"IsPrime", [k_ev("p")]})],
      Ast.TPred{"NatLe", [Ast.ENum{"2"}, k_ev("p")]}},
    LawInfo{"q_of_nat_nonneg", "Kernel.Naturals",
      [k_param("n", k_tn("Nat"))],
      Ast.TLe{Ast.ENum{"0"}, Ast.EApp{k_ev("q_of_nat"), [k_ev("n")]}}},
    # Scales pillar (kernel/scales.bend)
    LawInfo{"uniform_continuum_gap_implies_all_finite_gaps", "Kernel.Scales",
      [k_param("T", k_tn("ScaleTower")), k_param("h", k_pred1("HasUniformContinuumGap", k_ev("T")))],
      k_pred1("HasAllFiniteGaps", k_ev("T"))},
    LawInfo{"vanishingGapTower_has_all_finite_gaps", "Kernel.Scales", Nil{},
      k_pred1("HasAllFiniteGaps", k_ev("vanishingGapTower"))},
    LawInfo{"vanishingGapTower_no_continuum_gap", "Kernel.Scales", Nil{},
      Ast.TNot{k_pred1("HasUniformContinuumGap", k_ev("vanishingGapTower"))}},
    LawInfo{"constantGapTower_has_continuum_gap", "Kernel.Scales",
      [k_param("mu0", k_tn("PosQ"))],
      k_pred1("HasUniformContinuumGap", Ast.EApp{k_ev("constantGapTower"), [k_ev("mu0")]})},
    LawInfo{"constantGapTower_has_all_finite_gaps", "Kernel.Scales",
      [k_param("mu0", k_tn("PosQ"))],
      k_pred1("HasAllFiniteGaps", Ast.EApp{k_ev("constantGapTower"), [k_ev("mu0")]})},
    LawInfo{"unit_frac_pos", "Kernel.Scales",
      [k_param("k", k_tn("Nat"))],
      Ast.TLt{Ast.ENum{"0"}, Ast.EApp{k_ev("unit_frac"), [k_ev("k")]}}},
    LawInfo{"unit_frac_nonneg", "Kernel.Scales",
      [k_param("k", k_tn("Nat"))],
      Ast.TLe{Ast.ENum{"0"}, Ast.EApp{k_ev("unit_frac"), [k_ev("k")]}}},
    # RG fixed point pillar (kernel/rg_fixed_point.bend)
    LawInfo{"rg_gap_pos", "Kernel.RG",
      [k_param("r", k_tn("Q")), k_param("hr", Ast.TLt{Ast.ENum{"0"}, k_ev("r")}), k_param("k", k_tn("Nat"))],
      Ast.TLt{Ast.ENum{"0"}, Ast.EApp{k_ev("rg_gap"), [k_ev("r"), k_ev("k")]}}},
    LawInfo{"rg_gap_nonneg", "Kernel.RG",
      [k_param("r", k_tn("Q")), k_param("hr", Ast.TLt{Ast.ENum{"0"}, k_ev("r")}), k_param("k", k_tn("Nat"))],
      Ast.TLe{Ast.ENum{"0"}, Ast.EApp{k_ev("rg_gap"), [k_ev("r"), k_ev("k")]}}},
    LawInfo{"k4_rg_has_uniform_gap", "Kernel.RG",
      [k_param("r", k_tn("Q")), k_param("hr", Ast.TLt{Ast.ENum{"0"}, k_ev("r")})],
      k_pred1("HasUniformContinuumGap", Ast.EApp{k_ev("k4_rg_tower"), [k_ev("r"), k_ev("hr")]})},
    LawInfo{"k4_rg_has_all_finite_gaps", "Kernel.RG",
      [k_param("r", k_tn("Q")), k_param("hr", Ast.TLt{Ast.ENum{"0"}, k_ev("r")})],
      k_pred1("HasAllFiniteGaps", Ast.EApp{k_ev("k4_rg_tower"), [k_ev("r"), k_ev("hr")]})},
    # Syntactic Forcing pillar (kernel/syntactic_forcing.bend)
    LawInfo{"forces_to_bforces", "Kernel.Forcing",
      [k_param("F", k_tn("ForcingFrame")), k_param("p", k_tn("ForcingPoset.Cond")), k_param("phi", k_tn("FProp")),
       k_param("hp", Ast.TPred{"Forces", [k_ev("F"), k_ev("p"), k_ev("phi")]})],
      Ast.TPred{"BForces", [k_ev("F"), k_ev("p"), k_ev("phi")]}},
    LawInfo{"forces_imp_refl", "Kernel.Forcing",
      [k_param("F", k_tn("ForcingFrame")), k_param("p", k_tn("ForcingPoset.Cond")), k_param("a", k_tn("FProp"))],
      Ast.TPred{"Forces", [k_ev("F"), k_ev("p"), Ast.EApp{k_ev("FImp"), [k_ev("a"), k_ev("a")]}]}},
    LawInfo{"forces_efq", "Kernel.Forcing",
      [k_param("F", k_tn("ForcingFrame")), k_param("p", k_tn("ForcingPoset.Cond")), k_param("a", k_tn("FProp"))],
      Ast.TPred{"Forces", [k_ev("F"), k_ev("p"), Ast.EApp{k_ev("FImp"), [k_ev("FBot"), k_ev("a")]}]}},
    LawInfo{"bforces_lem", "Kernel.Forcing",
      [k_param("F", k_tn("ForcingFrame")), k_param("p", k_tn("ForcingPoset.Cond")), k_param("phi", k_tn("FProp"))],
      Ast.TPred{"BForces", [k_ev("F"), k_ev("p"), Ast.EApp{k_ev("FOr"), [k_ev("phi"), Ast.EApp{k_ev("FNeg"), [k_ev("phi")]}]}]}},
    LawInfo{"bforces_bot_false", "Kernel.Forcing",
      [k_param("F", k_tn("ForcingFrame")), k_param("p", k_tn("ForcingPoset.Cond")),
       k_param("hb", Ast.TPred{"BForces", [k_ev("F"), k_ev("p"), k_ev("FBot")]})],
      Ast.TBot{}},
    # Hurwitz Omega pillar (kernel/hurwitz_omega.bend)
    LawInfo{"hurw_eq_refl", "Kernel.HurwitzOmega",
      [k_param("a", k_tn("Hurw"))],
      Ast.TPred{"hurw_eq", [k_ev("a"), k_ev("a")]}},
    LawInfo{"hurw_eq_sym", "Kernel.HurwitzOmega",
      [k_param("a", k_tn("Hurw")), k_param("b", k_tn("Hurw")),
       k_param("h", Ast.TPred{"hurw_eq", [k_ev("a"), k_ev("b")]})],
      Ast.TPred{"hurw_eq", [k_ev("b"), k_ev("a")]}},
    LawInfo{"hurw_eq_trans", "Kernel.HurwitzOmega",
      [k_param("a", k_tn("Hurw")), k_param("b", k_tn("Hurw")), k_param("c", k_tn("Hurw")),
       k_param("h1", Ast.TPred{"hurw_eq", [k_ev("a"), k_ev("b")]}),
       k_param("h2", Ast.TPred{"hurw_eq", [k_ev("b"), k_ev("c")]})],
      Ast.TPred{"hurw_eq", [k_ev("a"), k_ev("c")]}},
    LawInfo{"hurw_norm_conj", "Kernel.HurwitzOmega",
      [k_param("q", k_tn("Hurw"))],
      Ast.TPEq{Ast.EApp{k_ev("hurw_norm"), [Ast.EApp{k_ev("hurw_conj"), [k_ev("q")]}]},
               Ast.EApp{k_ev("hurw_norm"), [k_ev("q")]}}},
    LawInfo{"hurw_ij_eq_k", "Kernel.HurwitzOmega", Nil{},
      Ast.TPred{"hurw_eq", [Ast.EApp{k_ev("hurw_mul"), [k_ev("hurw_i"), k_ev("hurw_j")]}, k_ev("hurw_k")]}},
    # Woodin Omega-Logic pillar (stdlib/woodin_omega_logic.bend)
    LawInfo{"universal_imp_refl_omega_valid", "Stdlib.WoodinOmega",
      [k_param("phi", k_tn("FProp"))],
      k_pred1("UniversalOmegaValid", Ast.EApp{k_ev("FImp"), [k_ev("phi"), k_ev("phi")]})},
    LawInfo{"universal_lem_omega_valid", "Stdlib.WoodinOmega",
      [k_param("phi", k_tn("FProp"))],
      k_pred1("UniversalOmegaValid", Ast.EApp{k_ev("FOr"), [k_ev("phi"), Ast.EApp{k_ev("FNeg"), [k_ev("phi")]}]})},
    LawInfo{"split_lem_G_is_omega_valid", "Stdlib.WoodinOmega", Nil{},
      Ast.TPred{"OmegaValidOver", [k_ev("SplitFrame"), Ast.EApp{k_ev("FOr"), [k_ev("G_prop"), Ast.EApp{k_ev("FNeg"), [k_ev("G_prop")]}]}]}},
    LawInfo{"universal_to_omega_valid", "Stdlib.WoodinOmega",
      [k_param("F", k_tn("ForcingFrame")), k_param("phi", k_tn("FProp")),
       k_param("hu", k_pred1("UniversalOmegaValid", k_ev("phi")))],
      Ast.TPred{"OmegaValidOver", [k_ev("F"), k_ev("phi")]}},
    LawInfo{"woodin_omega_generic_absoluteness_to", "Stdlib.WoodinOmega",
      [k_param("F", k_tn("ForcingFrame")), k_param("Q", k_tn("ForcingPoset")), k_param("phi", k_tn("FProp")),
       k_param("hv", Ast.TPred{"OmegaValidOver", [k_ev("F"), k_ev("phi")]})],
      Ast.TPred{"OmegaValidOver", [Ast.EApp{k_ev("lift_frame_prod"), [k_ev("F"), k_ev("Q")]}, k_ev("phi")]}},
    LawInfo{"woodin_omega_sound", "Stdlib.WoodinOmega",
      [k_param("F", k_tn("ForcingFrame")), k_param("phi", k_tn("FProp")),
       k_param("d", Ast.TPred{"OmegaProofOver", [k_ev("F"), k_ev("phi")]})],
      Ast.TPred{"OmegaValidOver", [k_ev("F"), k_ev("phi")]}},
    LawInfo{"woodin_omega_complete", "Stdlib.WoodinOmega",
      [k_param("F", k_tn("ForcingFrame")), k_param("phi", k_tn("FProp")),
       k_param("hv", Ast.TPred{"OmegaValidOver", [k_ev("F"), k_ev("phi")]})],
      Ast.TPred{"OmegaProofOver", [k_ev("F"), k_ev("phi")]}},
    LawInfo{"universal_woodin_omega_sound", "Stdlib.WoodinOmega",
      [k_param("phi", k_tn("FProp")), k_param("d", k_pred1("UniversalOmegaProof", k_ev("phi")))],
      k_pred1("UniversalOmegaValid", k_ev("phi"))},
    LawInfo{"universal_woodin_omega_complete", "Stdlib.WoodinOmega",
      [k_param("phi", k_tn("FProp")), k_param("hv", k_pred1("UniversalOmegaValid", k_ev("phi")))],
      k_pred1("UniversalOmegaProof", k_ev("phi"))},
    LawInfo{"split_G_not_omega_valid", "Stdlib.WoodinOmega",
      [k_param("hv", Ast.TPred{"OmegaValidOver", [k_ev("SplitFrame"), k_ev("G_prop")]})],
      Ast.TBot{}},
    LawInfo{"split_notG_not_omega_valid", "Stdlib.WoodinOmega",
      [k_param("hv", Ast.TPred{"OmegaValidOver", [k_ev("SplitFrame"), Ast.EApp{k_ev("FNeg"), [k_ev("G_prop")]}]})],
      Ast.TBot{}},
    # Shoenfield Absoluteness pillar (stdlib/shoenfield_absoluteness.bend)
    LawInfo{"hurwitz_non_comm_omega_absolute", "Stdlib.Shoenfield", Nil{},
      k_pred1("HurwitzOmegaValid", k_ev("FormHurwNonComm"))},
    LawInfo{"hurwitz_half_unit_omega_absolute", "Stdlib.Shoenfield", Nil{},
      k_pred1("HurwitzOmegaValid", k_ev("FormHurwHalfUnit"))},
    LawInfo{"hurwitz_norm_mul_omega_absolute", "Stdlib.Shoenfield", Nil{},
      k_pred1("HurwitzOmegaValid", k_ev("FormHurwNormMul"))},
    LawInfo{"hurwitz_right_div_omega_absolute", "Stdlib.Shoenfield", Nil{},
      k_pred1("HurwitzOmegaValid", k_ev("FormHurwRightDiv"))},
    LawInfo{"hurwitz_left_div_omega_absolute", "Stdlib.Shoenfield", Nil{},
      k_pred1("HurwitzOmegaValid", k_ev("FormHurwLeftDiv"))},
    # Scale Reflection pillar (stdlib/scale_reflection.bend)
    LawInfo{"k4_rg_is_scale_reflecting", "Stdlib.ScaleReflection",
      [k_param("r", k_tn("Q")), k_param("hr", Ast.TLt{Ast.ENum{"0"}, k_ev("r")})],
      k_pred1("IsScaleReflecting", Ast.EApp{k_ev("k4_rg_tower"), [k_ev("r"), k_ev("hr")]})},
    LawInfo{"const_degree_q163_is_scale_reflecting", "Stdlib.ScaleReflection", Nil{},
      k_pred1("IsScaleReflecting", k_ev("const_degree_q163_tower"))},
    LawInfo{"scale_reflecting_implies_all_finite_gaps", "Stdlib.ScaleReflection",
      [k_param("T", k_tn("ScaleTower")), k_param("h", k_pred1("IsScaleReflecting", k_ev("T")))],
      k_pred1("HasAllFiniteGaps", k_ev("T"))},
    LawInfo{"scale_reflecting_to_continuum_gap", "Stdlib.ScaleReflection",
      [k_iparam("T", k_tn("ScaleTower")), k_param("h", k_pred1("IsScaleReflecting", k_ev("T")))],
      k_pred1("HasUniformContinuumGap", k_ev("T"))},
    LawInfo{"continuum_gap_to_scale_reflecting", "Stdlib.ScaleReflection",
      [k_iparam("T", k_tn("ScaleTower")), k_param("h", k_pred1("HasUniformContinuumGap", k_ev("T")))],
      k_pred1("IsScaleReflecting", k_ev("T"))},
    LawInfo{"vanishing_tower_not_scale_reflecting", "Stdlib.ScaleReflection", Nil{},
      Ast.TNot{k_pred1("IsScaleReflecting", k_ev("vanishingGapTower"))}}
  ]

def Env.with_kernel() -> Env:
  Env{
    List.append(&2, StructInfo, kernel_structs_data(), kernel_structs_type()),
    kernel_datas(),
    kernel_aliases(),
    List.append(&2, DefInfo, kernel_defs_q(), kernel_defs_other()),
    kernel_laws()
  }

# ----------------------------------------------------------------------------
# 6. `Type`-Kinded vs `Data`-Kinded Classification (`Env.is_type_kinded`)
# ----------------------------------------------------------------------------

def is_builtin_data_name(+s: String) -> Bool:
  Bool.or(String.eq(s, "Nat"),
  Bool.or(String.eq(s, "N"),
  Bool.or(String.eq(s, "BNat"),
  Bool.or(String.eq(s, "Pos"),
  Bool.or(String.eq(s, "Z"),
  Bool.or(String.eq(s, "Q"),
  Bool.or(String.eq(s, "PosQ"),
  Bool.or(String.eq(s, "CQ"),
  Bool.or(String.eq(s, "HQ"),
  Bool.or(String.eq(s, "Bool"),
  Bool.or(String.eq(s, "U32"),
  Bool.or(String.eq(s, "F32"),
  Bool.or(String.eq(s, "Char"),
  Bool.or(String.eq(s, "String"),
  Bool.or(String.eq(s, "Unit"),
  Bool.or(String.eq(s, "Empty"),
  Bool.or(String.eq(s, "Cmp"),
  Bool.or(String.eq(s, "OneObj"),
  Bool.or(String.eq(s, "DualQ"),
  Bool.or(String.eq(s, "DualHQ"),
  Bool.or(String.eq(s, "PairWeight"),
  Bool.or(String.eq(s, "EnergySlot"),
  Bool.or(String.eq(s, "FactorEntry"),
  Bool.or(String.eq(s, "SpinState"),
  Bool.or(String.eq(s, "SpinFrame"),
  Bool.or(String.eq(s, "PrimeWave"),
  Bool.or(String.eq(s, "GaugeEdge"),
  Bool.or(String.eq(s, "GaugePath"),
  Bool.or(String.eq(s, "SpinContraction"),
  Bool.or(String.eq(s, "SpinMorph"),
  Bool.or(String.eq(s, "TwoSpin"),
  Bool.or(String.eq(s, "TradeWeight"),
  Bool.or(String.eq(s, "TwoSpinMorph"),
  Bool.or(String.eq(s, "PlaceSpin"),
  Bool.or(String.eq(s, "GovernedHom"),
  Bool.or(String.eq(s, "LoopHom"),
  Bool.or(String.eq(s, "ℚ"),
  Bool.or(String.eq(s, "ℚ₊"),
  Bool.or(String.eq(s, "ℍ"),
  Bool.or(String.eq(s, "ℤ"),
  Bool.or(String.eq(s, "ℕ"),
  Bool.or(String.eq(s, "ℂ"),
  Bool.or(String.eq(s, "ℂℚ"),
  Bool.or(String.eq(s, "NatLe"),
  Bool.or(String.eq(s, "NatLt"),
  Bool.or(String.eq(s, "Divides"),
  Bool.or(String.eq(s, "IsPrime"),
  Bool.or(String.eq(s, "DivRem"),
  Bool.or(String.eq(s, "BezoutGcd"),
  Bool.or(String.eq(s, "Form"),
  Bool.or(String.eq(s, "FProp"),
  Bool.or(String.eq(s, "SplitCond"),
  Bool.or(String.eq(s, "ProdCond"),
  Bool.or(String.eq(s, "ReflectBranch"),
  Bool.or(String.eq(s, "EndoFixpoint"),
  Bool.or(String.eq(s, "Hurw"),
  Bool.or(String.eq(s, "HurwTerm"),
  Bool.or(String.eq(s, "HurwRel"),
  Bool.or(String.eq(s, "EquiRel"),
  Bool.or(String.eq(s, "NatRel"),
  Bool.or(String.eq(s, "ArithTerm"),
  Bool.or(String.eq(s, "NNFForm"),
  Bool.or(String.eq(s, "ArithForm"),
  Bool.or(String.eq(s, "ExtIso"),
          String.eq(s, "AxiomAsZeroPremiseRule")))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def is_builtin_type_name(+s: String) -> Bool:
  Bool.or(String.eq(s, "Type"),
  Bool.or(String.eq(s, "Data"),
  Bool.or(String.eq(s, "Prop"),
  Bool.or(String.eq(s, "Array"),
  Bool.or(String.eq(s, "IO"),
  Bool.or(String.eq(s, "File"),
  Bool.or(String.eq(s, "Socket"),
  Bool.or(String.eq(s, "Listener"),
  Bool.or(String.eq(s, "Window"),
  Bool.or(String.eq(s, "Audio"),
  Bool.or(String.eq(s, "App"),
  Bool.or(String.eq(s, "Pair"),
  Bool.or(String.eq(s, "LogSystem"),
  Bool.or(String.eq(s, "EquiCalculus"),
  Bool.or(String.eq(s, "BracketLimit"),
  Bool.or(String.eq(s, "EntropyFlowSystem"),
  Bool.or(String.eq(s, "EquiCat"),
  Bool.or(String.eq(s, "EquiIso"),
  Bool.or(String.eq(s, "EquiFunctor"),
  Bool.or(String.eq(s, "Governed"),
  Bool.or(String.eq(s, "WalletSystem"),
  Bool.or(String.eq(s, "ProofEconomy"),
  Bool.or(String.eq(s, "BoolFormula"),
  Bool.or(String.eq(s, "ArithStep"),
  Bool.or(String.eq(s, "DerivesBool"),
  Bool.or(String.eq(s, "DerivesStep"),
  Bool.or(String.eq(s, "KernelSmokeCert"),
  Bool.or(String.eq(s, "NoFlow"),
  Bool.or(String.eq(s, "NoOppFlow"),
  Bool.or(String.eq(s, "Apart"),
  Bool.or(String.eq(s, "HeightLe"),
  Bool.or(String.eq(s, "Poset"),
  Bool.or(String.eq(s, "ForcingPoset"),
  Bool.or(String.eq(s, "ForcingFrame"),
  Bool.or(String.eq(s, "Forces"),
  Bool.or(String.eq(s, "BForces"),
  Bool.or(String.eq(s, "ExistsExt"),
  Bool.or(String.eq(s, "RuleSystem"),
  Bool.or(String.eq(s, "RuleTranslation"),
  Bool.or(String.eq(s, "IntIff"),
  Bool.or(String.eq(s, "ScaleTower"),
  Bool.or(String.eq(s, "HasAllFiniteGaps"),
  Bool.or(String.eq(s, "HasUniformContinuumGap"),
  Bool.or(String.eq(s, "LadderBridge"),
  Bool.or(String.eq(s, "IsScaleReflecting"),
  Bool.or(String.eq(s, "ReflectsPast"),
  Bool.or(String.eq(s, "ReflectsPastData"),
  Bool.or(String.eq(s, "ScaleReflectingTower"),
  Bool.or(String.eq(s, "EndoFunctor"),
  Bool.or(String.eq(s, "InitialAlg"),
  Bool.or(String.eq(s, "InitialAlgUniqueIso"),
  Bool.or(String.eq(s, "ScaleReflectionCert"),
  Bool.or(String.eq(s, "ExtCat"),
  Bool.or(String.eq(s, "HasTerminal"),
  Bool.or(String.eq(s, "HasProducts"),
  Bool.or(String.eq(s, "HasEqualizers"),
  Bool.or(String.eq(s, "HasExponentials"),
  Bool.or(String.eq(s, "Pullback"),
  Bool.or(String.eq(s, "DecMono"),
  Bool.or(String.eq(s, "GenSetoid"),
  Bool.or(String.eq(s, "TypeSetoid"),
  Bool.or(String.eq(s, "GenHom"),
  Bool.or(String.eq(s, "GenIso"),
  Bool.or(String.eq(s, "Iff"),
  Bool.or(String.eq(s, "SmallCat"),
  Bool.or(String.eq(s, "Presheaf"),
  Bool.or(String.eq(s, "NatTrans"),
  Bool.or(String.eq(s, "YonedaEmbeddingCert"),
  Bool.or(String.eq(s, "FullToposUniversalityCert"),
  Bool.or(String.eq(s, "Rep"),
  Bool.or(String.eq(s, "Copies"),
  Bool.or(String.eq(s, "NaiveComprehensionUniverse"),
  Bool.or(String.eq(s, "NaiveBoolUniverse"),
  Bool.or(String.eq(s, "DiagonalTruthSystem"),
  Bool.or(String.eq(s, "DiagonalLanguage"),
  Bool.or(String.eq(s, "StructuralBoundaryCert"),
  Bool.or(String.eq(s, "OmegaProof"),
  Bool.or(String.eq(s, "HoldsInN"),
  Bool.or(String.eq(s, "SentenceHolds"),
  Bool.or(String.eq(s, "SentenceProof"),
  Bool.or(String.eq(s, "SoundOmegaTheory"),
  Bool.or(String.eq(s, "TheorySound"),
  Bool.or(String.eq(s, "TheoryOmegaComplete"),
  Bool.or(String.eq(s, "OmegaMaximalityCert"),
  Bool.or(String.eq(s, "PolySig"),
  Bool.or(String.eq(s, "PolyOmegaProof"),
  Bool.or(String.eq(s, "HurwitzOmegaFactorization"),
  Bool.or(String.eq(s, "HurwitzOmegaCert"),
  Bool.or(String.eq(s, "PosetMorphism"),
  Bool.or(String.eq(s, "ForcingProjection"),
  Bool.or(String.eq(s, "OmegaValidOver"),
  Bool.or(String.eq(s, "UniversalOmegaValid"),
  Bool.or(String.eq(s, "OmegaProofOver"),
  Bool.or(String.eq(s, "UniversalOmegaProof"),
  Bool.or(String.eq(s, "OmegaProofOverAt"),
  Bool.or(String.eq(s, "UniversalOmegaProofAt"),
  Bool.or(String.eq(s, "HurwitzOmegaValid"),
  Bool.or(String.eq(s, "HurwitzOmegaAbsoluteFactorization"),
  Bool.or(String.eq(s, "WoodinOmegaLogicCert"),
  Bool.or(String.eq(s, "NonEquivWorldsCert"),
  Bool.or(String.eq(s, "CoexistingForcingWorldsCert"),
          String.eq(s, "SyntacticForcingCert"))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def is_builtin_data_container(+s: String) -> Bool:
  Bool.or(String.eq(s, "List"),
  Bool.or(String.eq(s, "PList"),
  Bool.or(String.eq(s, "Maybe"),
  Bool.or(String.eq(s, "Option"),
  Bool.or(String.eq(s, "Result"),
  Bool.or(String.eq(s, "Either"),
  Bool.or(String.eq(s, "Map"),
  Bool.or(String.eq(s, "Pair2"),
  Bool.or(String.eq(s, "PAnd"),
  Bool.or(String.eq(s, "POr"),
          String.eq(s, "PEx")))))))))))

def is_builtin_data_pred(+s: String) -> Bool:
  Bool.or(String.eq(s, "IsUnitSpin"),
  Bool.or(String.eq(s, "IsPureSpin"),
  Bool.or(String.eq(s, "qNonneg"),
  Bool.or(String.eq(s, "qPos"),
  Bool.or(String.eq(s, "Q.nonneg"),
  Bool.or(String.eq(s, "Q.pos"),
  Bool.or(String.eq(s, "Q.eq"),
  Bool.or(String.eq(s, "Q.le"),
  Bool.or(String.eq(s, "Q.lt"),
  Bool.or(String.eq(s, "PosQ.eq"),
  Bool.or(String.eq(s, "PosQ.le"),
  Bool.or(String.eq(s, "HQ.eq"),
  Bool.or(String.eq(s, "HQ.is_unit"),
  Bool.or(String.eq(s, "HQ.is_pure"),
  Bool.or(String.eq(s, "DualHQ.eq"),
  Bool.or(String.eq(s, "dualH_eq"),
  Bool.or(String.eq(s, "DualQ.eq"),
  Bool.or(String.eq(s, "CQ.eq"),
  Bool.or(String.eq(s, "NatLe"),
  Bool.or(String.eq(s, "NatLt"),
  Bool.or(String.eq(s, "Nat.le"),
  Bool.or(String.eq(s, "Nat.lt"),
  Bool.or(String.eq(s, "Divides"),
  Bool.or(String.eq(s, "IsPrime"),
  Bool.or(String.eq(s, "hurw_eq"),
  Bool.or(String.eq(s, "Equilibrium"),
  Bool.or(String.eq(s, "Flow"),
  Bool.or(String.eq(s, "OppFlow"),
  Bool.or(String.eq(s, "StrictFlow"),
  Bool.or(String.eq(s, "StrictOppFlow"),
  Bool.or(String.eq(s, "AllSlotsEqual"),
  Bool.or(String.eq(s, "AllBoltzmann"),
  Bool.or(String.eq(s, "AllPlacesHeatDeath"),
          String.eq(s, "AllGammaGe"))))))))))))))))))))))))))))))))))

def lookup_type_binding(bs: List<&2, Pair2<String, Ast.TypeExpr>>, +name: String) -> Maybe<&2, Ast.TypeExpr>:
  match bs:
    case Nil{}:
      None{}
    case Con{Pair2{n, ty}, rest}:
      if_b(Maybe<&2, Ast.TypeExpr>, String.eq(n, name),
        _ => Some{ty},
        _ => lookup_type_binding(rest, name))

def tapp_spine(ty: Ast.TypeExpr, acc: List<&2, Ast.TypeExpr>) -> Pair2<Ast.TypeExpr, List<&2, Ast.TypeExpr>>:
  match ty:
    case Ast.TApp{head, arg}:
      tapp_spine(head, Con{arg, acc})
    case other:
      Pair2{other, acc}

def bind_type_params(
  ps: List<&2, Ast.Param>,
  args: List<&2, Ast.TypeExpr>,
  +acc: List<&2, Pair2<String, Ast.TypeExpr>>
) -> List<&2, Pair2<String, Ast.TypeExpr>>:
  match ps args:
    case Nil{} _:
      acc
    case _ Nil{}:
      acc
    case Con{Ast.Param{n, pty, _}, +pt} Con{a, +at}:
      if_b(List<&2, Pair2<String, Ast.TypeExpr>>, is_type_family_decl(pty),
        _ => bind_type_params(pt, at, Con{Pair2{n, a}, acc}),
        _ => bind_type_params(pt, at, acc))

def exprs_to_type_args(es: List<&2, Ast.Expr>) -> List<&2, Ast.TypeExpr>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Ast.EVar{n}, rest}:
      Con{Ast.TName{n}, exprs_to_type_args(rest)}
    case Con{_, rest}:
      exprs_to_type_args(rest)

type KindItem is Data:
  KType{ty: Ast.TypeExpr, subst: List<&2, Pair2<String, Ast.TypeExpr>>}
  KFields{fs: List<&2, Ast.FieldDecl>, subst: List<&2, Pair2<String, Ast.TypeExpr>>}
  KCtors{cs: List<&2, Ast.CtorDecl>, subst: List<&2, Pair2<String, Ast.TypeExpr>>}
  KParams{ps: List<&2, Ast.Param>, subst: List<&2, Pair2<String, Ast.TypeExpr>>}

def push_ktypes(
  tys: List<&2, Ast.TypeExpr>,
  +subst: List<&2, Pair2<String, Ast.TypeExpr>>,
  acc: List<&2, KindItem>
) -> List<&2, KindItem>:
  match tys:
    case Nil{}:
      acc
    case Con{t, rest}:
      push_ktypes(rest, subst, Con{KType{t, subst}, acc})

def on_tapp_spine(
  -R: Type,
  p: Pair2<Ast.TypeExpr, List<&2, Ast.TypeExpr>>,
  on_name: @+hn: String -> @+args: List<&2, Ast.TypeExpr> -> R,
  on_other: @+h: Ast.TypeExpr -> @+args: List<&2, Ast.TypeExpr> -> R
) -> R:
  match p:
    case Pair2{Ast.TName{+hn}, +args}:
      on_name(hn, args)
    case Pair2{+other, +args}:
      on_other(other, args)

def kind_work(
  +fuel: Nat,
  +env: Env,
  +visited: List<&2, String>,
  work: List<&2, KindItem>
) -> Bool:
  match fuel work:
    case _ Nil{}:
      False{}
    case 0n _:
      True{}
    case 1n+f Con{item, +rest}:
      match item:
        case KFields{Nil{}, _}:
          kind_work(f, env, visited, rest)
        case KFields{Con{Ast.FieldDecl{_, fty}, fs}, +sub}:
          kind_work(f, env, visited, Con{KType{fty, sub}, Con{KFields{fs, sub}, rest}})
        case KCtors{Nil{}, _}:
          kind_work(f, env, visited, rest)
        case KCtors{Con{Ast.CtorDecl{_, cps, _}, cs}, +sub}:
          kind_work(f, env, visited, Con{KParams{cps, sub}, Con{KCtors{cs, sub}, rest}})
        case KParams{Nil{}, _}:
          kind_work(f, env, visited, rest)
        case KParams{Con{Ast.Param{_, pty, imp}, +ps}, +sub}:
          if_b(Bool, imp,
            _ => kind_work(f, env, visited, Con{KParams{ps, sub}, rest}),
            _ => kind_work(f, env, visited, Con{KType{pty, sub}, Con{KParams{ps, sub}, rest}}))
        case KType{ty, +sub}:
          match ty:
            case Ast.TArrow{_, _, _}:
              True{}
            case Ast.TForall{_, _, _}:
              True{}
            case Ast.TNot{_}:
              True{}
            case Ast.TEq{_, _}:
              kind_work(f, env, visited, rest)
            case Ast.TPEq{_, _}:
              kind_work(f, env, visited, rest)
            case Ast.TLe{_, _}:
              kind_work(f, env, visited, rest)
            case Ast.TLt{_, _}:
              kind_work(f, env, visited, rest)
            case Ast.TTop{}:
              kind_work(f, env, visited, rest)
            case Ast.TBot{}:
              kind_work(f, env, visited, rest)
            case Ast.TAnd{a, b}:
              kind_work(f, env, visited, Con{KType{a, sub}, Con{KType{b, sub}, rest}})
            case Ast.TOr{a, b}:
              kind_work(f, env, visited, Con{KType{a, sub}, Con{KType{b, sub}, rest}})
            case Ast.TExists{_, t, b}:
              kind_work(f, env, visited, Con{KType{t, sub}, Con{KType{b, sub}, rest}})
            case Ast.TName{+n}:
              on_maybe(Ast.TypeExpr, Bool, lookup_type_binding(sub, n),
                +bound_ty => kind_work(f, env, visited, Con{KType{bound_ty, Nil{}}, rest}),
                _ =>
                  if_b(Bool, is_builtin_data_name(n),
                    _ => kind_work(f, env, visited, rest),
                    _ => if_b(Bool, is_builtin_type_name(n),
                      _ => True{},
                      _ => if_b(Bool, str_in_list(n, visited),
                        _ => kind_work(f, env, visited, rest),
                        _ =>
                          on_maybe(AliasInfo, Bool, Env.find_alias(env, n),
                            +ai => kind_work(f, env, Con{n, visited}, Con{KType{AliasInfo.target(ai), Nil{}}, rest}),
                            _ => on_maybe(StructInfo, Bool, Env.find_struct(env, n),
                              +si => kind_work(f, env, Con{n, visited}, Con{KFields{StructInfo.all_fields(si), Nil{}}, rest}),
                              _ => on_maybe(DataInfo, Bool, Env.find_data(env, n),
                                +di => kind_work(f, env, Con{n, visited}, Con{KCtors{DataInfo.ctors(di), Nil{}}, rest}),
                                _ => True{})))))))
            case Ast.TApp{h0, a0}:
              on_tapp_spine(Bool, tapp_spine(Ast.TApp{h0, a0}, Nil{}),
                +hn => +args =>
                  if_b(Bool, is_builtin_data_container(hn),
                    _ => kind_work(f, env, visited, push_ktypes(args, sub, rest)),
                    _ => if_b(Bool, is_builtin_type_name(hn),
                      _ => True{},
                      _ => if_b(Bool, is_builtin_data_name(hn),
                        _ => kind_work(f, env, visited, rest),
                        _ => if_b(Bool, str_in_list(hn, visited),
                          _ => kind_work(f, env, visited, rest),
                          _ =>
                            on_maybe(AliasInfo, Bool, Env.find_alias(env, hn),
                              +ai => kind_work(f, env, Con{hn, visited}, Con{KType{AliasInfo.target(ai), bind_type_params(AliasInfo.params(ai), args, Nil{})}, rest}),
                              _ => on_maybe(StructInfo, Bool, Env.find_struct(env, hn),
                                +si => kind_work(f, env, Con{hn, visited}, Con{KFields{StructInfo.all_fields(si), bind_type_params(StructInfo.params(si), args, Nil{})}, rest}),
                                _ => on_maybe(DataInfo, Bool, Env.find_data(env, hn),
                                  +di => kind_work(f, env, Con{hn, visited}, Con{KCtors{DataInfo.ctors(di), bind_type_params(DataInfo.params(di), args, Nil{})}, rest}),
                                  _ => True{}))))))),
                +other_head => +args =>
                  kind_work(f, env, visited, Con{KType{other_head, sub}, push_ktypes(args, sub, rest)}))
            case Ast.TPred{+pn, +pargs}:
              if_b(Bool, is_builtin_data_pred(pn),
                _ => kind_work(f, env, visited, rest),
                _ => if_b(Bool, is_builtin_type_name(pn),
                  _ => True{},
                  _ => if_b(Bool, is_builtin_data_name(pn),
                    _ => kind_work(f, env, visited, rest),
                    _ => if_b(Bool, is_builtin_data_container(pn),
                      _ => kind_work(f, env, visited, push_ktypes(exprs_to_type_args(pargs), sub, rest)),
                      _ => if_b(Bool, str_in_list(pn, visited),
                        _ => kind_work(f, env, visited, rest),
                        _ =>
                          +targs = exprs_to_type_args(pargs)
                          on_maybe(AliasInfo, Bool, Env.find_alias(env, pn),
                            +ai => kind_work(f, env, Con{pn, visited}, Con{KType{AliasInfo.target(ai), bind_type_params(AliasInfo.params(ai), targs, Nil{})}, rest}),
                            _ => on_maybe(StructInfo, Bool, Env.find_struct(env, pn),
                              +si => kind_work(f, env, Con{pn, visited}, Con{KFields{StructInfo.all_fields(si), bind_type_params(StructInfo.params(si), targs, Nil{})}, rest}),
                              _ => on_maybe(DataInfo, Bool, Env.find_data(env, pn),
                                +di => kind_work(f, env, Con{pn, visited}, Con{KCtors{DataInfo.ctors(di), bind_type_params(DataInfo.params(di), targs, Nil{})}, rest}),
                                _ => True{}))))))))

def Env.is_type_kinded(+env: Env, ty: Ast.TypeExpr) -> Bool:
  kind_work(512n, env, Nil{}, Con{KType{ty, Nil{}}, Nil{}})

def Env.is_data_kinded(+env: Env, ty: Ast.TypeExpr) -> Bool:
  Bool.not(Env.is_type_kinded(env, ty))

def Env.struct_is_type_kinded(+env: Env, s: StructInfo) -> Bool:
  StructInfo{_, n, _, _, _, _, all_fs} = s
  kind_work(512n, env, Con{n, Nil{}}, Con{KFields{all_fs, Nil{}}, Nil{}})

# ----------------------------------------------------------------------------
# 7. Lightweight Local Type Inference (`Env.infer_expr_type`, `Env.infer_eq_type`)
# ----------------------------------------------------------------------------

def Env.params_to_locals(ps: List<&2, Ast.Param>) -> List<&2, Pair2<String, Ast.TypeExpr>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Ast.Param{n, ty, _}, rest}:
      Con{Pair2{n, ty}, Env.params_to_locals(rest)}

def type_head_name_resolved(+env: Env, resolved: Ast.TypeExpr) -> Maybe<&2, String>:
  match resolved:
    case Ast.TName{n}:
      Some{Env.resolve_alias_name(env, n)}
    case Ast.TApp{h, a}:
      on_tapp_spine(Maybe<&2, String>, tapp_spine(Ast.TApp{h, a}, Nil{}),
        +hn => +_ => Some{Env.resolve_alias_name(env, hn)},
        +_ => +_ => None{})
    case Ast.TPred{n, _}:
      Some{Env.resolve_alias_name(env, n)}
    case _:
      None{}

def Env.type_head_name(+env: Env, ty: Ast.TypeExpr) -> Maybe<&2, String>:
  type_head_name_resolved(env, Env.resolve_alias(env, ty))

def params_to_arrow(ps: List<&2, Ast.Param>, +ret: Ast.TypeExpr) -> Ast.TypeExpr:
  match ps:
    case Nil{}:
      ret
    case Con{Ast.Param{n, ty, imp}, +rest}:
      if_b(Ast.TypeExpr, imp,
        _ => params_to_arrow(rest, ret),
        _ => Ast.TArrow{n, ty, params_to_arrow(rest, ret)})

def on_arrow(
  -R: Type,
  ty: Ast.TypeExpr,
  on_arr: @+cod: Ast.TypeExpr -> R,
  on_other: @+t: Ast.TypeExpr -> R
) -> R:
  match ty:
    case Ast.TArrow{_, _, +cod}:
      on_arr(cod)
    case +other:
      on_other(other)

def peel_arrows(+env: Env, n: Nat, ty: Ast.TypeExpr) -> Ast.TypeExpr:
  match n:
    case 0n:
      ty
    case 1n+p:
      on_arrow(Ast.TypeExpr, Env.resolve_alias(env, ty),
        +cod => peel_arrows(env, p, cod),
        +other => other)

def apply_def_params(+env: Env, ps: List<&2, Ast.Param>, ret: Ast.TypeExpr, arg_count: Nat) -> Ast.TypeExpr:
  peel_arrows(env, arg_count, params_to_arrow(ps, ret))

def find_ctor_in_list(cs: List<&2, Ast.CtorDecl>, +mod_name: String, +data_name: String, +query: String) -> Maybe<&2, Ast.CtorDecl>:
  match cs:
    case Nil{}:
      None{}
    case Con{+c, rest}:
      Ast.CtorDecl{+cn, _, _} = c
      +matches = Bool.or(name_matches(query, mod_name, cn),
                 Bool.or(String.eq(query, data_name ++ "." ++ cn),
                         String.eq(query, "." ++ cn)))
      if_b(Maybe<&2, Ast.CtorDecl>, matches,
        _ => Some{c},
        _ => find_ctor_in_list(rest, mod_name, data_name, query))

def find_ctor_in_datas(ds: List<&2, DataInfo>, +query: String) -> Maybe<&2, Ast.CtorDecl>:
  match ds:
    case Nil{}:
      None{}
    case Con{DataInfo{+dn, +dm, _, cs}, rest}:
      on_maybe(Ast.CtorDecl, Maybe<&2, Ast.CtorDecl>, find_ctor_in_list(cs, dm, dn, query),
        +c => Some{c},
        _ => find_ctor_in_datas(rest, query))

def expr_to_dotted_name(e: Ast.Expr) -> Maybe<&2, String>:
  match e:
    case Ast.EVar{n}:
      Some{n}
    case Ast.EField{obj, +fld}:
      on_maybe(String, Maybe<&2, String>, expr_to_dotted_name(obj),
        +prefix => Some{prefix ++ "." ++ fld},
        _ => None{})
    case _:
      None{}

def is_num_lit(e: Ast.Expr) -> Bool:
  match e:
    case Ast.ENum{_}:
      True{}
    case _:
      False{}

def head_is(mh: Maybe<&2, String>, +target: String) -> Bool:
  match mh:
    case Some{h}:
      String.eq(h, target)
    case None{}:
      False{}

def combine_arith_types(
  +env: Env,
  +op: String,
  +lhs: Ast.Expr,
  +rhs: Ast.Expr,
  +tl: Maybe<&2, Ast.TypeExpr>,
  +tr: Maybe<&2, Ast.TypeExpr>
) -> Maybe<&2, Ast.TypeExpr>:
  +hl = Maybe.bind(&2, Ast.TypeExpr, String, tl, t => Env.type_head_name(env, t))
  +hr = Maybe.bind(&2, Ast.TypeExpr, String, tr, t => Env.type_head_name(env, t))
  if_b(Maybe<&2, Ast.TypeExpr>, Bool.or(head_is(hl, "DualHQ"), head_is(hr, "DualHQ")),
    _ => Some{k_tn("DualHQ")},
    _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.or(head_is(hl, "HQ"), head_is(hr, "HQ")),
      _ => Some{k_tn("HQ")},
      _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.or(head_is(hl, "DualQ"), head_is(hr, "DualQ")),
        _ => Some{k_tn("DualQ")},
        _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.or(head_is(hl, "CQ"), head_is(hr, "CQ")),
          _ => Some{k_tn("CQ")},
          _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.and(String.eq(op, "-"), Bool.or(head_is(hl, "PosQ"), head_is(hr, "PosQ"))),
            _ => Some{k_tn("Q")},
            _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.and(head_is(hl, "PosQ"), head_is(hr, "PosQ")),
              _ => Some{k_tn("PosQ")},
              _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.and(head_is(hl, "PosQ"), is_num_lit(rhs)),
                _ => Some{k_tn("PosQ")},
                _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.and(is_num_lit(lhs), head_is(hr, "PosQ")),
                  _ => Some{k_tn("PosQ")},
                  _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.or(Bool.and(head_is(hl, "Nat"), head_is(hr, "Nat")),
                                                     Bool.or(Bool.and(head_is(hl, "Nat"), is_num_lit(rhs)),
                                                             Bool.and(is_num_lit(lhs), head_is(hr, "Nat")))),
                    _ => Some{k_tn("Nat")},
                    _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.or(Bool.and(head_is(hl, "Z"), head_is(hr, "Z")),
                                                       Bool.or(Bool.and(head_is(hl, "Z"), is_num_lit(rhs)),
                                                               Bool.and(is_num_lit(lhs), head_is(hr, "Z")))),
                      _ => Some{k_tn("Z")},
                      _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.or(head_is(hl, "Q"), head_is(hr, "Q")),
                        _ => Some{k_tn("Q")},
                        _ => Maybe.or(&2, Ast.TypeExpr, tl, tr))))))))))))

def bind_ctor_binders(
  ps: List<&2, Ast.Param>,
  bs: List<&2, String>,
  +locals: List<&2, Pair2<String, Ast.TypeExpr>>
) -> List<&2, Pair2<String, Ast.TypeExpr>>:
  match ps bs:
    case Nil{} _:
      locals
    case _ Nil{}:
      locals
    case Con{Ast.Param{_, pty, imp}, +pt} Con{+b, +bt}:
      if_b(List<&2, Pair2<String, Ast.TypeExpr>>, imp,
        _ => bind_ctor_binders(pt, Con{b, bt}, locals),
        _ => bind_ctor_binders(pt, bt, Con{Pair2{b, pty}, locals}))

def bind_arm_locals(
  +env: Env,
  +scrut_ty: Maybe<&2, Ast.TypeExpr>,
  +ctor: String,
  +binders: List<&2, String>,
  +locals: List<&2, Pair2<String, Ast.TypeExpr>>
) -> List<&2, Pair2<String, Ast.TypeExpr>>:
  match scrut_ty binders:
    case Some{Ast.TApp{Ast.TName{+cn}, elem_ty}} Con{h, Con{t, Nil{}}}:
      if_b(List<&2, Pair2<String, Ast.TypeExpr>>,
        Bool.and(Bool.or(String.eq(cn, "List"), String.eq(cn, "PList")),
                 Bool.or(String.eq(ctor, ".cons"), String.eq(ctor, "cons"))),
        _ => Con{Pair2{h, elem_ty}, Con{Pair2{t, Ast.TApp{Ast.TName{cn}, elem_ty}}, locals}},
        _ => locals)
    case _ _:
      on_maybe(Ast.CtorDecl, List<&2, Pair2<String, Ast.TypeExpr>>, find_ctor_in_datas(Env.datas(env), ctor),
        +c => bind_ctor_binders(ctor_params(c), binders, locals),
        _ => locals)

def is_arrow_type(+env: Env, ty: Ast.TypeExpr) -> Bool:
  on_arrow(Bool, Env.resolve_alias(env, ty),
    +_ => True{},
    +_ => False{})

def field_is_callable(+env: Env, +locals: List<&2, Pair2<String, Ast.TypeExpr>>, obj: Ast.Expr, +fld: String) -> Bool:
  match obj:
    case Ast.EVar{+v}:
      on_maybe(Ast.TypeExpr, Bool, lookup_type_binding(locals, v),
        +ot => on_maybe(String, Bool, Env.type_head_name(env, ot),
          +sname => on_maybe(Ast.TypeExpr, Bool, Env.find_field_type(env, sname, fld),
            +ft => is_arrow_type(env, ft),
            _ => False{}),
          _ => False{}),
        _ => False{})
    case _:
      False{}

def is_callable_head(+env: Env, +locals: List<&2, Pair2<String, Ast.TypeExpr>>, e: Ast.Expr) -> Bool:
  match e:
    case Ast.EVar{+n}:
      on_maybe(Ast.TypeExpr, Bool, lookup_type_binding(locals, n),
        +lt => is_arrow_type(env, lt),
        _ => on_maybe(DefInfo, Bool, Env.find_def(env, n),
          +di => is_arrow_type(env, params_to_arrow(DefInfo.params(di), DefInfo.ret(di))),
          _ => on_maybe(Ast.CtorDecl, Bool, find_ctor_in_datas(Env.datas(env), n),
            +c => is_arrow_type(env, params_to_arrow(ctor_params(c), ctor_ret(c))),
            _ => True{})))
    case Ast.EField{+obj, +fld}:
      on_maybe(String, Bool, expr_to_dotted_name(Ast.EField{obj, fld}),
        +qname => on_maybe(DefInfo, Bool, Env.find_def(env, qname),
          +di => is_arrow_type(env, params_to_arrow(DefInfo.params(di), DefInfo.ret(di))),
          _ => on_maybe(Ast.CtorDecl, Bool, find_ctor_in_datas(Env.datas(env), qname),
            +c => is_arrow_type(env, params_to_arrow(ctor_params(c), ctor_ret(c))),
            _ => field_is_callable(env, locals, obj, fld))),
        _ => field_is_callable(env, locals, obj, fld))
    case Ast.EApp{_, _}:
      True{}
    case Ast.ELam{_, _, _}:
      True{}
    case _:
      False{}

def effective_arg_count(
  +fuel: Nat,
  +env: Env,
  +locals: List<&2, Pair2<String, Ast.TypeExpr>>,
  args: List<&2, Ast.Expr>
) -> Nat:
  match fuel args:
    case _ Nil{}:
      0n
    case 0n +as:
      List.length(&2, Ast.Expr, as)
    case 1n+f Con{Ast.EApp{inner_fn, +inner_args}, +rest}:
      if_b(Nat, is_callable_head(env, locals, inner_fn),
        _ => 1n+effective_arg_count(f, env, locals, rest),
        _ => Nat.add(1n+effective_arg_count(f, env, locals, inner_args), effective_arg_count(f, env, locals, rest)))
    case 1n+f Con{_, rest}:
      1n+effective_arg_count(f, env, locals, rest)

type InferMode is Data:
  IMExpr{e: Ast.Expr}
  IMArms{scrut_ty: Maybe<&2, Ast.TypeExpr>, arms: List<&2, Ast.MatchArm>}

def infer_go(
  +fuel: Nat,
  +env: Env,
  +locals: List<&2, Pair2<String, Ast.TypeExpr>>,
  mode: InferMode
) -> Maybe<&2, Ast.TypeExpr>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match mode:
        case IMArms{_, Nil{}}:
          None{}
        case IMArms{+sty, Con{Ast.MatchArm{ctor, binders, body}, rest}}:
          +arm_locals = bind_arm_locals(env, sty, ctor, binders, locals)
          on_maybe(Ast.TypeExpr, Maybe<&2, Ast.TypeExpr>, infer_go(f, env, arm_locals, IMExpr{body}),
            +t => Some{t},
            _ => infer_go(f, env, locals, IMArms{sty, rest}))
        case IMExpr{e}:
          match e:
            case Ast.EVar{+name}:
              on_maybe(Ast.TypeExpr, Maybe<&2, Ast.TypeExpr>, lookup_type_binding(locals, name),
                +t => Some{t},
                _ => on_maybe(DefInfo, Maybe<&2, Ast.TypeExpr>, Env.find_def(env, name),
                  +di => Some{params_to_arrow(DefInfo.params(di), DefInfo.ret(di))},
                  _ => on_maybe(Ast.CtorDecl, Maybe<&2, Ast.TypeExpr>, find_ctor_in_datas(Env.datas(env), name),
                    +c => Some{params_to_arrow(ctor_params(c), ctor_ret(c))},
                    _ =>
                      if_b(Maybe<&2, Ast.TypeExpr>, String.starts_with(name, "\""),
                        _ => Some{k_tn("String")},
                        _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.or(String.eq(name, "True"), String.eq(name, "False")),
                          _ => Some{k_tn("Bool")},
                          _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.or(String.eq(name, "tt"), String.eq(name, "unit")),
                            _ => Some{k_tn("Unit")},
                            _ => None{}))))))
            case Ast.ENum{_}:
              Some{k_tn("Q")}
            case Ast.EFrac{_, _}:
              Some{k_tn("Q")}
            case Ast.EUn{+op, arg}:
              if_b(Maybe<&2, Ast.TypeExpr>, Bool.or(String.eq(op, "normSq"), String.eq(op, "wilson")),
                _ => Some{k_tn("Q")},
                _ =>
                  +ta = infer_go(f, env, locals, IMExpr{arg})
                  if_b(Maybe<&2, Ast.TypeExpr>, String.eq(op, "dag"),
                    _ => Maybe.or(&2, Ast.TypeExpr, ta, Some{k_tn("HQ")}),
                    _ => if_b(Maybe<&2, Ast.TypeExpr>, String.eq(op, "inv"),
                      _ => Maybe.or(&2, Ast.TypeExpr, ta, Some{k_tn("PosQ")}),
                      _ => if_b(Maybe<&2, Ast.TypeExpr>, String.eq(op, "neg"),
                        _ =>
                          +ha = Maybe.bind(&2, Ast.TypeExpr, String, ta, t => Env.type_head_name(env, t))
                          if_b(Maybe<&2, Ast.TypeExpr>, head_is(ha, "PosQ"),
                            _ => Some{k_tn("Q")},
                            _ => Maybe.or(&2, Ast.TypeExpr, ta, Some{k_tn("Q")})),
                        _ => Maybe.or(&2, Ast.TypeExpr, ta, Some{k_tn("Q")})))))
            case Ast.EBin{+op, +lhs, +rhs}:
              if_b(Maybe<&2, Ast.TypeExpr>, String.eq(op, "comm"),
                _ => Some{k_tn("HQ")},
                _ => if_b(Maybe<&2, Ast.TypeExpr>, String.eq(op, "dot"),
                  _ => Some{k_tn("Q")},
                  _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.or(String.eq(op, "scale"), String.eq(op, "act")),
                    _ => Maybe.or(&2, Ast.TypeExpr, infer_go(f, env, locals, IMExpr{rhs}), Some{k_tn("HQ")}),
                    _ => if_b(Maybe<&2, Ast.TypeExpr>, String.eq(op, "comp"),
                      _ => Maybe.or(&2, Ast.TypeExpr, infer_go(f, env, locals, IMExpr{lhs}), infer_go(f, env, locals, IMExpr{rhs})),
                      _ => if_b(Maybe<&2, Ast.TypeExpr>, String.eq(op, "^"),
                        _ => infer_go(f, env, locals, IMExpr{lhs}),
                        _ =>
                          +tl = infer_go(f, env, locals, IMExpr{lhs})
                          +tr = infer_go(f, env, locals, IMExpr{rhs})
                          combine_arith_types(env, op, lhs, rhs, tl, tr))))))
            case Ast.EField{+obj, +fld}:
              on_maybe(Ast.TypeExpr, Maybe<&2, Ast.TypeExpr>, infer_go(f, env, locals, IMExpr{obj}),
                +ot => on_maybe(String, Maybe<&2, Ast.TypeExpr>, Env.type_head_name(env, ot),
                  +sname => Env.find_field_type(env, sname, fld),
                  _ => None{}),
                _ => on_maybe(String, Maybe<&2, Ast.TypeExpr>, expr_to_dotted_name(Ast.EField{obj, fld}),
                  +qname => on_maybe(DefInfo, Maybe<&2, Ast.TypeExpr>, Env.find_def(env, qname),
                    +di => Some{params_to_arrow(DefInfo.params(di), DefInfo.ret(di))},
                    _ => on_maybe(Ast.CtorDecl, Maybe<&2, Ast.TypeExpr>, find_ctor_in_datas(Env.datas(env), qname),
                      +c => Some{params_to_arrow(ctor_params(c), ctor_ret(c))},
                      _ => None{})),
                  _ => None{}))
            case Ast.EApp{+fn, +args}:
              +nargs = effective_arg_count(64n, env, locals, args)
              on_maybe(String, Maybe<&2, Ast.TypeExpr>, expr_to_dotted_name(fn),
                +fname => on_maybe(Ast.TypeExpr, Maybe<&2, Ast.TypeExpr>, lookup_type_binding(locals, fname),
                  +lt => Some{peel_arrows(env, nargs, lt)},
                  _ => on_maybe(DefInfo, Maybe<&2, Ast.TypeExpr>, Env.find_def(env, fname),
                    +di => Some{apply_def_params(env, DefInfo.params(di), DefInfo.ret(di), nargs)},
                    _ => on_maybe(Ast.CtorDecl, Maybe<&2, Ast.TypeExpr>, find_ctor_in_datas(Env.datas(env), fname),
                      +c => Some{apply_def_params(env, ctor_params(c), ctor_ret(c), nargs)},
                      _ => on_maybe(StructInfo, Maybe<&2, Ast.TypeExpr>, Env.find_struct(env, fname),
                        +si => Some{k_tn(StructInfo.name(si))},
                        _ => on_maybe(Ast.TypeExpr, Maybe<&2, Ast.TypeExpr>, infer_go(f, env, locals, IMExpr{fn}),
                          +ft => Some{peel_arrows(env, nargs, ft)},
                          _ => None{}))))),
                _ => on_maybe(Ast.TypeExpr, Maybe<&2, Ast.TypeExpr>, infer_go(f, env, locals, IMExpr{fn}),
                  +ft => Some{peel_arrows(env, nargs, ft)},
                  _ => None{}))
            case Ast.ETuple{elems}:
              match elems:
                case Con{a, Con{b, Nil{}}}:
                  +ha = Maybe.bind(&2, Ast.TypeExpr, String, infer_go(f, env, locals, IMExpr{a}), t => Env.type_head_name(env, t))
                  +hb = Maybe.bind(&2, Ast.TypeExpr, String, infer_go(f, env, locals, IMExpr{b}), t => Env.type_head_name(env, t))
                  if_b(Maybe<&2, Ast.TypeExpr>, Bool.and(head_is(ha, "HQ"), head_is(hb, "HQ")),
                    _ => Some{k_tn("DualHQ")},
                    _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.and(head_is(ha, "SpinState"), head_is(hb, "SpinState")),
                      _ => Some{k_tn("TwoSpin")},
                      _ => None{}))
                case Con{a, Con{_, Con{_, Con{_, Nil{}}}}}:
                  +ha = Maybe.bind(&2, Ast.TypeExpr, String, infer_go(f, env, locals, IMExpr{a}), t => Env.type_head_name(env, t))
                  if_b(Maybe<&2, Ast.TypeExpr>, head_is(ha, "Q"),
                    _ => Some{k_tn("HQ")},
                    _ => None{})
                case _:
                  None{}
            case Ast.EList{elems}:
              match elems:
                case Con{h, _}:
                  Maybe.map(&2, Ast.TypeExpr, Ast.TypeExpr, t => k_app("List", t), infer_go(f, env, locals, IMExpr{h}))
                case Nil{}:
                  None{}
            case Ast.ELam{+v, mty, body}:
              match mty:
                case Some{+dom}:
                  Maybe.map(&2, Ast.TypeExpr, Ast.TypeExpr, cod => Ast.TArrow{v, dom, cod},
                    infer_go(f, env, Con{Pair2{v, dom}, locals}, IMExpr{body}))
                case None{}:
                  Maybe.map(&2, Ast.TypeExpr, Ast.TypeExpr, cod => Ast.TArrow{v, k_tn("_"), cod},
                    infer_go(f, env, locals, IMExpr{body}))
            case Ast.ELet{+v, val, +body}:
              on_maybe(Ast.TypeExpr, Maybe<&2, Ast.TypeExpr>, infer_go(f, env, locals, IMExpr{val}),
                +vt => infer_go(f, env, Con{Pair2{v, vt}, locals}, IMExpr{body}),
                _ => infer_go(f, env, locals, IMExpr{body}))
            case Ast.EMatch{scrut, arms}:
              +sty = infer_go(f, env, locals, IMExpr{scrut})
              infer_go(f, env, locals, IMArms{sty, arms})

def Env.infer_expr_type(
  +env: Env,
  +locals: List<&2, Pair2<String, Ast.TypeExpr>>,
  e: Ast.Expr
) -> Maybe<&2, Ast.TypeExpr>:
  infer_go(256n, env, locals, IMExpr{e})

def Env.infer_eq_type(
  +env: Env,
  +locals: List<&2, Pair2<String, Ast.TypeExpr>>,
  +lhs: Ast.Expr,
  +rhs: Ast.Expr
) -> Maybe<&2, Ast.TypeExpr>:
  +tl = Env.infer_expr_type(env, locals, lhs)
  +tr = Env.infer_expr_type(env, locals, rhs)
  +hl = Maybe.bind(&2, Ast.TypeExpr, String, tl, t => Env.type_head_name(env, t))
  +hr = Maybe.bind(&2, Ast.TypeExpr, String, tr, t => Env.type_head_name(env, t))
  if_b(Maybe<&2, Ast.TypeExpr>, is_num_lit(lhs),
    _ => Maybe.or(&2, Ast.TypeExpr, tr, tl),
    _ => if_b(Maybe<&2, Ast.TypeExpr>, is_num_lit(rhs),
      _ => Maybe.or(&2, Ast.TypeExpr, tl, tr),
      _ => if_b(Maybe<&2, Ast.TypeExpr>, Bool.and(Maybe.is_none(&2, String, hl), Maybe.is_some(&2, String, hr)),
        _ => tr,
        _ => Maybe.or(&2, Ast.TypeExpr, tl, tr))))

# ----------------------------------------------------------------------------
# 8. Module Path Resolver (`resolve_import_path` & Bend Path Helpers)
# ----------------------------------------------------------------------------

def strip_leading_slash(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+h, +t}:
      if_b(String, Char.is_eq(h, '/'),
        _ => strip_leading_slash(t),
        _ => SCon{h, t})

def strip_trailing_slash(s: String) -> String:
  String.reverse(strip_leading_slash(String.reverse(s)))

def strip_n_ext(+s: String) -> String:
  if_b(String, String.ends_with(s, ".n"),
    _ => String.reverse(String.drop(String.reverse(s), 2n)),
    _ => s)

def replace_char(s: String, +from: Char, +to: Char) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+h, +t}:
      if_b(String, Char.is_eq(h, from),
        _ => SCon{to, replace_char(t, from, to)},
        _ => SCon{h, replace_char(t, from, to)})

def sanitize_ident_chars(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+h, +t}:
      +is_sep = Bool.or(Char.is_eq(h, '.'), Bool.or(Char.is_eq(h, '/'), Char.is_eq(h, '-')))
      if_b(String, is_sep,
        _ => SCon{'_', sanitize_ident_chars(t)},
        _ => SCon{h, sanitize_ident_chars(t)})

def normalize_module_name(+raw: String) -> String:
  replace_char(strip_n_ext(String.trim(raw)), '/', '.')

def module_to_rel_stem(+import_name: String) -> String:
  replace_char(normalize_module_name(import_name), '.', '/')

def module_to_rel_source_path(+import_name: String) -> String:
  module_to_rel_stem(import_name) ++ ".n"

def str_eq_any(+s: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{h, t}:
      if_b(Bool, String.eq(s, h), _ => True{}, _ => str_eq_any(s, t))

# Canonicalize any built-in Bend 2 Kernel/Stdlib module name (`ToN.Kernel`, `Kernel`,
# `kernel`, `ToN.Kernel.<Pillar>`, `Kernel.<Pillar>`, `Stdlib.<Pillar>`, etc.)
def canonical_kernel_module(+raw: String) -> Maybe<&2, String>:
  +c = normalize_module_name(raw)
  if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel", "Kernel", "kernel", "ToN.Kernel.Kernel", "Kernel.Kernel", "kernel.kernel", "ToN.kernel", "ton.kernel", "Kernel.All"]),
    _ => Some{"Kernel.All"},
    _ => if_b(Maybe<&2, String>, str_eq_any(c, ["n.base", "Kernel.Base", "ToN.Kernel.Base", "kernel.base"]),
      _ => Some{"Kernel.Base"},
      _ => if_b(Maybe<&2, String>, str_eq_any(c, ["n.ring", "Kernel.Ring", "ToN.Kernel.Ring", "kernel.ring"]),
        _ => Some{"Kernel.Ring"},
        _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Naturals", "Kernel.Naturals", "kernel.naturals", "ToN.Kernel.naturals", "Kernel.naturals", "kernel.Naturals", "n.naturals"]),
          _ => Some{"Kernel.Naturals"},
          _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Scales", "Kernel.Scales", "kernel.scales", "ToN.Kernel.scales", "Kernel.scales", "kernel.Scales"]),
            _ => Some{"Kernel.Scales"},
            _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.RG", "Kernel.RG", "kernel.rg", "kernel.rg_fixed_point", "Kernel.rg_fixed_point", "ToN.Kernel.rg_fixed_point", "Kernel.RGFixedPoint"]),
              _ => Some{"Kernel.RG"},
              _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.ToposCore", "Kernel.ToposCore", "kernel.topos_core", "Kernel.topos_core"]),
                _ => Some{"Kernel.ToposCore"},
                _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Topos", "Kernel.Topos", "kernel.topos", "kernel.full_topos", "Kernel.FullTopos", "ToN.Kernel.FullTopos", "Kernel.full_topos"]),
                  _ => Some{"Kernel.Topos"},
                  _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Forcing", "Kernel.Forcing", "kernel.forcing", "kernel.syntactic_forcing", "Kernel.SyntacticForcing", "ToN.Kernel.SyntacticForcing"]),
                    _ => Some{"Kernel.Forcing"},
                    _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Russell", "Kernel.Russell", "kernel.russell", "kernel.russell_boundary", "Kernel.RussellBoundary", "ToN.Kernel.RussellBoundary"]),
                      _ => Some{"Kernel.Russell"},
                      _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.OmegaCompleteness", "Kernel.OmegaCompleteness", "kernel.omega_completeness", "Kernel.omega_completeness"]),
                        _ => Some{"Kernel.OmegaCompleteness"},
                        _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.OmegaMax", "Kernel.OmegaMax", "kernel.omegamax", "kernel.omega_maximality", "Kernel.OmegaMaximality", "ToN.Kernel.OmegaMaximality"]),
                          _ => Some{"Kernel.OmegaMax"},
                          _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.HurwitzOmega", "Kernel.HurwitzOmega", "kernel.hurwitz_omega", "Kernel.hurwitz_omega", "ToN.Kernel.hurwitz_omega"]),
                            _ => Some{"Kernel.HurwitzOmega"},
                            _ => if_b(Maybe<&2, String>, str_eq_any(c, ["Stdlib.ProductForcing", "stdlib.product_forcing", "ToN.Stdlib.ProductForcing", "Kernel.ProductForcing", "ProductForcing"]),
                              _ => Some{"Stdlib.ProductForcing"},
                              _ => if_b(Maybe<&2, String>, str_eq_any(c, ["Stdlib.WoodinOmega", "stdlib.woodin_omega_logic", "ToN.Stdlib.WoodinOmega", "Kernel.WoodinOmega", "WoodinOmega"]),
                                _ => Some{"Stdlib.WoodinOmega"},
                                _ => if_b(Maybe<&2, String>, str_eq_any(c, ["Stdlib.Shoenfield", "stdlib.shoenfield_absoluteness", "ToN.Stdlib.Shoenfield", "Kernel.Shoenfield", "Shoenfield"]),
                                  _ => Some{"Stdlib.Shoenfield"},
                                  _ => if_b(Maybe<&2, String>, str_eq_any(c, ["Stdlib.ScaleReflection", "stdlib.scale_reflection", "ToN.Stdlib.ScaleReflection", "Kernel.ScaleReflection", "ScaleReflection"]),
                                    _ => Some{"Stdlib.ScaleReflection"},
                                    _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Primes", "Kernel.Primes", "kernel.primes", "ToN.Kernel.primes", "Kernel.primes", "kernel.Primes"]),
                                      _ => Some{"Kernel.Primes"},
                                      _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Entropy", "Kernel.Entropy", "kernel.entropy", "ToN.Kernel.entropy", "Kernel.entropy", "kernel.Entropy"]),
                                        _ => Some{"Kernel.Entropy"},
                                        _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.EquiCat", "Kernel.EquiCat", "kernel.equicat", "ToN.Kernel.equicat", "Kernel.equicat", "kernel.EquiCat"]),
                                          _ => Some{"Kernel.EquiCat"},
                                          _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Wallet", "Kernel.Wallet", "kernel.wallet", "ToN.Kernel.wallet", "Kernel.wallet", "kernel.Wallet"]),
                                            _ => Some{"Kernel.Wallet"},
                                            _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Gauge", "Kernel.Gauge", "kernel.gauge", "ToN.Kernel.gauge", "Kernel.gauge", "kernel.Gauge"]),
                                              _ => Some{"Kernel.Gauge"},
                                              _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Time", "Kernel.Time", "kernel.time", "ToN.Kernel.time", "Kernel.time", "kernel.Time"]),
                                                _ => Some{"Kernel.Time"},
                                                _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Category", "Kernel.Category", "kernel.category", "ToN.Kernel.category", "Kernel.category", "kernel.Category"]),
                                                  _ => Some{"Kernel.Category"},
                                                  _ => if_b(Maybe<&2, String>, str_eq_any(c, ["ToN.Kernel.Compass", "Kernel.Compass", "kernel.compass", "ToN.Kernel.compass", "Kernel.compass", "kernel.Compass"]),
                                                    _ => Some{"Kernel.Compass"},
                                                    _ => None{})))))))))))))))))))))))))

def is_builtin_kernel_module(+raw: String) -> Bool:
  Maybe.is_some(&2, String, canonical_kernel_module(raw))

def is_builtin_mod(+mod_name: String) -> Bool:
  Bool.or(String.eq(mod_name, "Base"), is_builtin_kernel_module(mod_name))

# Expand a canonical built-in kernel/stdlib module into the ordered Bend 2 pillar
# modules to import directly (since Bend 2 does not re-export transitive imports).
def kernel_import_pillars(+canon_kern: String) -> List<&2, String>:
  if_b(List<&2, String>, Bool.or(String.eq(canon_kern, "Kernel.Base"), String.eq(canon_kern, "Kernel.Ring")),
    _ => Nil{},
    _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Naturals"),
      _ => ["Kernel.Naturals"],
      _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Scales"),
        _ => ["Kernel.Naturals", "Kernel.Scales"],
        _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.RG"),
          _ => ["Kernel.Naturals", "Kernel.Scales", "Kernel.RG"],
          _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.ToposCore"),
            _ => ["Kernel.Naturals", "Kernel.EquiCat", "Kernel.ToposCore"],
            _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Topos"),
              _ => ["Kernel.Naturals", "Kernel.EquiCat", "Kernel.ToposCore", "Kernel.Topos"],
              _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Russell"),
                _ => ["Kernel.Russell"],
                _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Forcing"),
                  _ => ["Kernel.Topos", "Kernel.Russell", "Kernel.Forcing"],
                  _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.OmegaCompleteness"),
                    _ => ["Kernel.Naturals", "Kernel.OmegaCompleteness"],
                    _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.OmegaMax"),
                      _ => ["Kernel.Naturals", "Kernel.OmegaCompleteness", "Kernel.OmegaMax"],
                      _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.HurwitzOmega"),
                        _ => ["Kernel.Naturals", "Kernel.EquiCat", "Kernel.OmegaCompleteness", "Kernel.HurwitzOmega"],
                        _ => if_b(List<&2, String>, String.eq(canon_kern, "Stdlib.ProductForcing"),
                          _ => ["Kernel.Topos", "Kernel.Russell", "Kernel.Forcing", "Stdlib.ProductForcing"],
                          _ => if_b(List<&2, String>, String.eq(canon_kern, "Stdlib.WoodinOmega"),
                            _ => ["Kernel.Naturals", "Kernel.Topos", "Kernel.Russell", "Kernel.Forcing", "Stdlib.ProductForcing", "Stdlib.WoodinOmega"],
                            _ => if_b(List<&2, String>, String.eq(canon_kern, "Stdlib.Shoenfield"),
                              _ => ["Kernel.Naturals", "Kernel.Topos", "Kernel.Russell", "Kernel.Forcing", "Stdlib.ProductForcing", "Stdlib.WoodinOmega", "Kernel.HurwitzOmega", "Stdlib.Shoenfield"],
                              _ => if_b(List<&2, String>, String.eq(canon_kern, "Stdlib.ScaleReflection"),
                                _ => ["Kernel.Naturals", "Kernel.Scales", "Kernel.EquiCat", "Kernel.ToposCore", "Kernel.Topos", "Kernel.RG", "Stdlib.ScaleReflection"],
                                _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Primes"),
                                  _ => ["Kernel.Primes"],
                                  _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Entropy"),
                                    _ => ["Kernel.Entropy"],
                                    _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.EquiCat"),
                                      _ => ["Kernel.EquiCat"],
                                      _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Wallet"),
                                        _ => ["Kernel.Wallet"],
                                        _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Gauge"),
                                          _ => ["Kernel.Primes", "Kernel.Gauge"],
                                          _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Time"),
                                            _ => ["Kernel.Primes", "Kernel.Entropy", "Kernel.Time"],
                                            _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Category"),
                                              _ => ["Kernel.Primes", "Kernel.Entropy", "Kernel.EquiCat", "Kernel.Wallet", "Kernel.Gauge", "Kernel.Time", "Kernel.Category"],
                                              _ => if_b(List<&2, String>, String.eq(canon_kern, "Kernel.Compass"),
                                                _ => ["Kernel.Primes", "Kernel.EquiCat", "Kernel.Gauge", "Kernel.Compass"],
                                                _ => ["Kernel.Primes", "Kernel.Entropy", "Kernel.EquiCat", "Kernel.Wallet", "Kernel.Gauge", "Kernel.Time", "Kernel.Category", "Kernel.Compass", "Kernel.Kernel"])))))))))))))))))))))))

def kernel_pillar_alias(+pillar: String) -> Maybe<&2, String>:
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Base"), _ => Some{"B"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Ring"), _ => Some{"R"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Naturals"), _ => Some{"KN"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Scales"), _ => Some{"KSc"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.RG"), _ => Some{"KRG"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.ToposCore"), _ => Some{"KTC"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Topos"), _ => Some{"KFT"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Forcing"), _ => Some{"KSF"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Russell"), _ => Some{"KRB"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.OmegaCompleteness"), _ => Some{"KOC"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.OmegaMax"), _ => Some{"KOM"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.HurwitzOmega"), _ => Some{"KHO"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Stdlib.ProductForcing"), _ => Some{"SPF"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Stdlib.WoodinOmega"), _ => Some{"SWO"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Stdlib.Shoenfield"), _ => Some{"SSA"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Stdlib.ScaleReflection"), _ => Some{"SSR"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Primes"), _ => Some{"KP"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Entropy"), _ => Some{"KE"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.EquiCat"), _ => Some{"KEC"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Wallet"), _ => Some{"KW"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Gauge"), _ => Some{"KG"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Time"), _ => Some{"KT"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Category"), _ => Some{"KC"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Compass"), _ => Some{"KComp"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(pillar, "Kernel.Kernel"), String.eq(pillar, "Kernel.All")), _ => Some{"K"}, _ =>
  None{})))))))))))))))))))))))))

def kernel_pillar_rel_file(+pillar: String) -> Maybe<&2, String>:
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Base"), _ => Some{"kernel/rationals.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Ring"), _ => Some{"kernel/polynomials.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Naturals"), _ => Some{"kernel/naturals.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Scales"), _ => Some{"kernel/scales.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.RG"), _ => Some{"kernel/rg_fixed_point.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.ToposCore"), _ => Some{"kernel/topos_core.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Topos"), _ => Some{"kernel/full_topos.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Forcing"), _ => Some{"kernel/syntactic_forcing.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Russell"), _ => Some{"kernel/russell_boundary.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.OmegaCompleteness"), _ => Some{"kernel/omega_completeness.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.OmegaMax"), _ => Some{"kernel/omega_maximality.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.HurwitzOmega"), _ => Some{"kernel/hurwitz_omega.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Stdlib.ProductForcing"), _ => Some{"stdlib/product_forcing.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Stdlib.WoodinOmega"), _ => Some{"stdlib/woodin_omega_logic.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Stdlib.Shoenfield"), _ => Some{"stdlib/shoenfield_absoluteness.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Stdlib.ScaleReflection"), _ => Some{"stdlib/scale_reflection.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Primes"), _ => Some{"kernel/primes.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Entropy"), _ => Some{"stdlib/entropy.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.EquiCat"), _ => Some{"kernel/equidynamics.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Wallet"), _ => Some{"stdlib/wallets.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Gauge"), _ => Some{"stdlib/gauge.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Time"), _ => Some{"stdlib/time.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Category"), _ => Some{"kernel/ToN.bend"}, _ =>
  if_b(Maybe<&2, String>, String.eq(pillar, "Kernel.Compass"), _ => Some{"stdlib/compass.bend"}, _ =>
  if_b(Maybe<&2, String>, Bool.or(String.eq(pillar, "Kernel.Kernel"), String.eq(pillar, "Kernel.All")), _ => Some{"kernel/ToN.bend"}, _ =>
  None{})))))))))))))))))))))))))

def module_to_bend_alias(+import_name: String) -> String:
  +c = normalize_module_name(import_name)
  on_maybe(String, String, kernel_pillar_alias(c),
    +a => a,
    _ => on_maybe(String, String, canonical_kernel_module(c),
      +ck => Maybe.default(&2, String, kernel_pillar_alias(ck), "K"),
      _ => "M_" ++ sanitize_ident_chars(c)))

def join_root(+root: String, +rel: String) -> String:
  +clean = strip_trailing_slash(String.trim(root))
  if_b(String, Bool.or(String.is_empty(clean), String.eq(clean, ".")),
    _ => rel,
    _ => clean ++ "/" ++ rel)

def module_to_source_path(+root: String, +import_name: String) -> String:
  join_root(root, module_to_rel_source_path(import_name))

def module_to_build_path(+root: String, +import_name: String) -> String:
  join_root(root, ".n-build/" ++ module_to_rel_stem(import_name) ++ ".bend")

def resolve_import_path(+root: String, +import_name: String) -> ImportSpec:
  +canon = normalize_module_name(import_name)
  ImportSpec{
    canon,
    module_to_source_path(root, canon),
    module_to_build_path(root, canon),
    module_to_bend_alias(canon)
  }

def count_char(s: String, +c: Char) -> Nat:
  match s:
    case SNil{}:
      0n
    case SCon{h, +t}:
      if_b(Nat, Char.is_eq(h, c),
        _ => 1n+count_char(t, c),
        _ => count_char(t, c))

def relative_kernel_import(+from_module: String, +pillar: String) -> String:
  +depth = count_char(module_to_rel_stem(from_module), '/')
  +rel = Maybe.default(&2, String, kernel_pillar_rel_file(pillar), "kernel/ToN.bend")
  String.repeat("../", 1n+depth) ++ rel

def relative_bend_import.with_depth(depth: Nat, target: String) -> String:
  match depth:
    case 0n:
      "./" ++ target
    case 1n+p:
      String.repeat("../", 1n+p) ++ target

def relative_bend_import(+from_module: String, +to_module: String) -> String:
  +c = normalize_module_name(to_module)
  on_maybe(String, String, kernel_pillar_rel_file(c),
    +_ => relative_kernel_import(from_module, c),
    _ => on_maybe(String, String, canonical_kernel_module(c),
      +ck => relative_kernel_import(from_module, ck),
      _ =>
        +depth = count_char(module_to_rel_stem(from_module), '/')
        +target = module_to_rel_stem(c) ++ ".bend"
        relative_bend_import.with_depth(depth, target)))

def relative_base_import(+from_module: String) -> String:
  +depth = count_char(module_to_rel_stem(from_module), '/')
  String.repeat("../", 1n+depth) ++ "kernel/rationals.bend"
