# N/lang/EmitLean.bend — Pure total Lean 4 code emitter for N v0.1 (zero @unsafe)
import Base
import ./AST.bend as A

type EmitRes is Data:
  EErr{line: U32, msg: String}
  EOk{code: String, thm_count: U32, eval_count: U32}

type EmitTarget is Data:
  ETExpr{e: A.Expr}
  ETArgs{args: List<&2, A.Expr>}

type StrRes is Data:
  SErr{line: U32, msg: String}
  SOk{text: String}

def if_else(-R: Type, c: Bool, t: Unit -> R, f: Unit -> R) -> R:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      f(Unit{})

def map_type(+ty: String) -> String:
  if_else(String, Bool.or(String.eq(ty, "Time"), Bool.or(String.eq(ty, "Number"), String.eq(ty, "Rat"))),
    _ => "Time",
    _ => if_else(String, Bool.or(String.eq(ty, "Spin"),
                         Bool.or(String.eq(ty, "Quat"),
                         Bool.or(String.eq(ty, "Vec3"),
                         Bool.or(String.eq(ty, "UnitSpin"), String.eq(ty, "UnitVec3"))))),
      _ => "Spin",
      _ => if_else(String, String.eq(ty, "Dual"),
        _ => "Dual",
        _ => if_else(String, String.eq(ty, "BiQuat"),
          _ => "BiQuat",
          _ => if_else(String, String.eq(ty, "Aff"),
            _ => "Aff",
            _ => if_else(String, String.eq(ty, "Nat"),
              _ => "Nat",
              _ => ty))))))

def emit_law_param(p: A.Param) -> String:
  match p:
    case A.Param{+name, +ty}:
      if_else(String, String.eq(ty, "Vec3"),
        _ => "(" ++ name ++ " : Spin) (h_" ++ name ++ "_pure : Pure3D " ++ name ++ ")",
        _ => if_else(String, String.eq(ty, "UnitSpin"),
          _ => "(" ++ name ++ " : Spin) (h_" ++ name ++ "_unit : energy " ++ name ++ " = 1)",
          _ => if_else(String, String.eq(ty, "UnitVec3"),
            _ => "(" ++ name ++ " : Spin) (h_" ++ name ++ "_pure : Pure3D " ++ name ++ ") (h_" ++ name ++ "_unit : energy " ++ name ++ " = 1)",
            _ => "(" ++ name ++ " : " ++ map_type(ty) ++ ")")))

def emit_law_params(ps: List<&2, A.Param>) -> String:
  match ps:
    case Nil{}:
      ""
    case Con{p, t}:
      " " ++ emit_law_param(p) ++ emit_law_params(t)

def emit_def_param(p: A.Param) -> String:
  match p:
    case A.Param{name, ty}:
      "(" ++ name ++ " : " ++ map_type(ty) ++ ")"

def emit_def_params(ps: List<&2, A.Param>) -> String:
  match ps:
    case Nil{}:
      ""
    case Con{p, t}:
      " " ++ emit_def_param(p) ++ emit_def_params(t)

def emit_e(+fuel: Nat, target: EmitTarget) -> String:
  match fuel:
    case 0n:
      "sorry"
    case 1n+p:
      match target:
        case ETExpr{e}:
          match e:
            case A.ENum{val}:
              val
            case A.EVar{name}:
              name
            case A.EUn{+op, +arg}:
              if_else(String, String.eq(op, "-"),
                _ => "(-" ++ emit_e(p, ETExpr{arg}) ++ ")",
                _ => "(" ++ op ++ emit_e(p, ETExpr{arg}) ++ ")")
            case A.EBin{+op, +lhs, +rhs}:
              if_else(String, String.eq(op, "="),
                _ => "(" ++ emit_e(p, ETExpr{lhs}) ++ " = " ++ emit_e(p, ETExpr{rhs}) ++ ")",
                _ => if_else(String, String.eq(op, "!="),
                  _ => "(" ++ emit_e(p, ETExpr{lhs}) ++ " ≠ " ++ emit_e(p, ETExpr{rhs}) ++ ")",
                  _ => if_else(String, String.eq(op, "/"),
                    _ => "(((" ++ emit_e(p, ETExpr{lhs}) ++ ") : Time) / ((" ++ emit_e(p, ETExpr{rhs}) ++ ") : Time))",
                    _ => if_else(String, String.eq(op, "^"),
                      _ => "(" ++ emit_e(p, ETExpr{lhs}) ++ " ^ (" ++ emit_e(p, ETExpr{rhs}) ++ " : Nat))",
                      _ => "(" ++ emit_e(p, ETExpr{lhs}) ++ " " ++ op ++ " " ++ emit_e(p, ETExpr{rhs}) ++ ")"))))
            case A.ECall{+fn, args}:
              match args:
                case Nil{}:
                  fn
                case Con{h, t}:
                  "(" ++ fn ++ " " ++ emit_e(p, ETArgs{Con{h, t}}) ++ ")"
        case ETArgs{args}:
          match args:
            case Nil{}:
              ""
            case Con{h, t}:
              match t:
                case Nil{}:
                  emit_e(p, ETExpr{h})
                case Con{h2, t2}:
                  emit_e(p, ETExpr{h}) ++ " " ++ emit_e(p, ETArgs{Con{h2, t2}})

def emit_expr(e: A.Expr) -> String:
  emit_e(U32.to_nat(1024), ETExpr{e})

def match_str_res(-R: Type, r: StrRes,
    on_err: U32 -> String -> R,
    on_ok: String -> R) -> R:
  match r:
    case SErr{l, m}:
      on_err(l, m)
    case SOk{s}:
      on_ok(s)

def emit_law_type(+law_line: U32, +law_name: String, body: List<&2, A.BodyStmt>) -> StrRes:
  match body:
    case Nil{}:
      SErr{law_line, "law '" ++ law_name ++ "' is missing a final claim"}
    case Con{st, rest}:
      match st:
        case A.SLet{+vname, +vty, +val}:
          match_str_res(StrRes, emit_law_type(law_line, law_name, rest),
            l => m => SErr{l, m},
            +tail_ty => if_else(StrRes, String.is_empty(vty),
              _ => SOk{"let " ++ vname ++ " := " ++ emit_expr(val) ++ ";\n  " ++ tail_ty},
              _ => SOk{"let " ++ vname ++ " : " ++ map_type(vty) ++ " := " ++ emit_expr(val) ++ ";\n  " ++ tail_ty}))
        case A.SReq{cond}:
          match_str_res(StrRes, emit_law_type(law_line, law_name, rest),
            l => m => SErr{l, m},
            tail_ty => SOk{"(" ++ emit_expr(cond) ++ ") →\n  " ++ tail_ty})
        case A.SHint{_}:
          emit_law_type(law_line, law_name, rest)
        case A.SClaim{cl}:
          match rest:
            case Nil{}:
              SOk{emit_expr(cl)}
            case Con{_, _}:
              SErr{law_line, "claim must be the final statement in law '" ++ law_name ++ "' (use 'hint' or 'require' for intermediate steps)"}

def emit_law_intros(body: List<&2, A.BodyStmt>, +req_idx: U32) -> String:
  match body:
    case Nil{}:
      ""
    case Con{st, rest}:
      match st:
        case A.SLet{vname, _, _}:
          "  intro " ++ vname ++ "\n" ++ emit_law_intros(rest, req_idx)
        case A.SReq{_}:
          "  intro h_req_" ++ U32.show(req_idx) ++ "\n" ++ emit_law_intros(rest, (req_idx + 1 : U32))
        case A.SHint{_}:
          emit_law_intros(rest, req_idx)
        case A.SClaim{_}:
          emit_law_intros(rest, req_idx)

def emit_law_hints(body: List<&2, A.BodyStmt>, +hint_idx: U32) -> String:
  match body:
    case Nil{}:
      ""
    case Con{st, rest}:
      match st:
        case A.SLet{_, _, _}:
          emit_law_hints(rest, hint_idx)
        case A.SReq{_}:
          emit_law_hints(rest, hint_idx)
        case A.SHint{cl}:
          "  have h_hint_" ++ U32.show(hint_idx) ++ " : " ++ emit_expr(cl) ++ " := by ftn_auto\n" ++ emit_law_hints(rest, (hint_idx + 1 : U32))
        case A.SClaim{_}:
          emit_law_hints(rest, hint_idx)

def emit_stmts(stmts: List<&2, A.TopStmt>, acc: String, +thms: U32, +evals: U32) -> EmitRes:
  match stmts:
    case Nil{}:
      EOk{acc, thms, evals}
    case Con{st, rest}:
      match st:
        case A.TClaim{+line, cl}:
          +tname = "claim_line_" ++ U32.show(line)
          chunk = "theorem " ++ tname ++ " : " ++ emit_expr(cl) ++ " := by\n  ftn_auto\n#print axioms " ++ tname ++ "\n\n"
          emit_stmts(rest, acc ++ chunk, (thms + 1 : U32), evals)
        case A.TEval{line, expr}:
          chunk = "#eval IO.println s!\"[eval line " ++ U32.show(line) ++ "] {" ++ emit_expr(expr) ++ "}\"\n\n"
          emit_stmts(rest, acc ++ chunk, thms, (evals + 1 : U32))
        case A.TLet{_, +vname, +vty, +val}:
          chunk = if_else(String, String.is_empty(vty),
            _ => "abbrev " ++ vname ++ " := " ++ emit_expr(val) ++ "\n\n",
            _ => "abbrev " ++ vname ++ " : " ++ map_type(vty) ++ " := " ++ emit_expr(val) ++ "\n\n")
          emit_stmts(rest, acc ++ chunk, thms, evals)
        case A.TDef{_, fname, params, +ret, body}:
          ret_s = if_else(String, String.is_empty(ret),
            _ => "",
            _ => " : " ++ map_type(ret))
          chunk = "abbrev " ++ fname ++ emit_def_params(params) ++ ret_s ++ " := " ++ emit_expr(body) ++ "\n\n"
          emit_stmts(rest, acc ++ chunk, thms, evals)
        case A.TLaw{+line, +lname, params, +body}:
          match_str_res(EmitRes, emit_law_type(line, lname, body),
            l => m => EErr{l, m},
            ty_str =>
              chunk = "theorem " ++ lname ++ emit_law_params(params) ++ " :\n  "
                ++ ty_str ++ " := by\n"
                ++ emit_law_intros(body, 1)
                ++ emit_law_hints(body, 1)
                ++ "  ftn_auto\n#print axioms " ++ lname ++ "\n\n"
              emit_stmts(rest, acc ++ chunk, (thms + 1 : U32), evals))

def emit_header() -> String:
  "-- Generated by N v0.1 compiler (Bend 2 -> Lean 4)\nimport NCore\nset_option autoImplicit false\nset_option linter.unusedVariables false\nopen NCore\n\n"

def emit_program(stmts: List<&2, A.TopStmt>) -> EmitRes:
  emit_stmts(stmts, emit_header(), 0, 0)
