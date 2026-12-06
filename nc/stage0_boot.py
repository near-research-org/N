#!/usr/bin/env python3
"""
Stage-0 Bootstrap Compiler for the Self-Hosted N Language (`nc/stage0_boot.py`).

Compiles `.n` source files (`enum`, `fn`, `let`, `while`, `if`, `match`) to C17
targeting `nc/runtime/n_rt.h`. Once `bin/nc_stage1` is built from `nc/src/*.n`,
`bin/nc_stage1` compiles its own `.n` source to `stage2.c` (`bin/nc`) with ZERO
dependency on Python!
"""

import sys
import os

BUILTINS = {
    "rt_begin_temp_allocations": "rt_begin_temp_allocations",
    "rt_end_temp_allocations": "rt_end_temp_allocations",
    "rt_persist": "rt_persist",
    "vec_new": "vec_new",
    "vec_push": "vec_push",
    "vec_len": "vec_len",
    "vec_get": "vec_get",
    "vec_set": "vec_set",
    "vec_pop": "vec_pop",
    "vec_clone": "vec_clone",
    "map_new": "map_new",
    "map_set": "map_set",
    "map_has": "map_has",
    "map_get": "map_get",
    "map_keys": "map_keys",
    "bi_from_int": "bi_from_int",
    "bi_from_str": "bi_from_str",
    "bi_to_str": "bi_to_str",
    "bi_add": "bi_add",
    "bi_sub": "bi_sub",
    "bi_mul": "bi_mul",
    "bi_div": "bi_div",
    "bi_mod": "bi_mod",
    "bi_gcd": "bi_gcd",
    "bi_cmp": "bi_cmp",
    "bi_sign": "bi_sign",
    "bi_abs": "bi_abs",
    "bi_neg": "bi_neg",
    "bi_to_float": "bi_to_float",
    "str_len": "str_len",
    "str_byte_at": "str_byte_at",
    "str_slice": "str_slice",
    "str_from_byte": "str_from_byte",
    "int_to_str": "int_to_str",
    "float_to_str": "float_to_str",
    "str_to_int": "str_to_int",
    "str_to_float": "str_to_float",
    "fl_from_int": "fl_from_int",
    "fl_sqrt": "fl_sqrt",
    "fl_sin": "fl_sin",
    "fl_cos": "fl_cos",
    "fl_abs": "fl_abs",
    "print": "n_print",
    "eprint": "n_eprint",
    "read_file": "read_file",
    "write_file": "write_file",
    "is_nil": "is_nil",
    "exit_code": "exit_code",
    "cli_args": "cli_args",
    "rt_is_darwin_arm64": "rt_is_darwin_arm64",
    "rt_mkdir": "rt_mkdir",
    "rt_process_id": "rt_process_id",
    "rt_remove_dir": "rt_remove_dir",
    "rt_unlink": "rt_unlink",
    "rt_rename": "rt_rename",
    "rt_chmod_executable": "rt_chmod_executable",
    "rt_run_process": "rt_run_process",
    "u64_band": "u64_band",
    "u64_bxor": "u64_bxor",
    "u64_bor": "u64_bor",
    "u64_shl": "u64_shl",
    "u64_shr": "u64_shr",
    "u64_mul": "u64_mul",
    "u64_from_str": "u64_from_str",
}

KEYWORDS = {
    "enum", "fn", "let", "if", "else", "while", "return", "match",
    "break", "continue", "true", "false", "nil",
}

TWO_CHAR_OPS = {"==", "!=", "<=", ">=", "&&", "||", "=>"}
ONE_CHAR_TOK = set("(){}[],;+-*/%<>!=")


def tokenize(src: str):
    tokens = []
    i = 0
    n = len(src)
    line = 1
    while i < n:
        c = src[i]
        if c in " \t\r":
            i += 1
            continue
        if c == "\n":
            line += 1
            i += 1
            continue
        if c == "#" or (c == "/" and i + 1 < n and src[i + 1] == "/"):
            while i < n and src[i] != "\n":
                i += 1
            continue
        if i + 1 < n and src[i : i + 2] in TWO_CHAR_OPS:
            tokens.append(("OP", src[i : i + 2], line))
            i += 2
            continue
        if c == '"':
            i += 1
            buf = []
            while i < n and src[i] != '"':
                if src[i] == "\\":
                    i += 1
                    esc = src[i]
                    if esc == "n": buf.append("\n")
                    elif esc == "t": buf.append("\t")
                    elif esc == "r": buf.append("\r")
                    elif esc == '"': buf.append('"')
                    elif esc == "\\": buf.append("\\")
                    else: buf.append(esc)
                    i += 1
                else:
                    buf.append(src[i])
                    i += 1
            if i >= n:
                raise SyntaxError(f"Unterminated string at line {line}")
            i += 1
            tokens.append(("STR", "".join(buf), line))
            continue
        if c.isdigit():
            j = i
            is_flt = False
            while j < n and src[j].isdigit():
                j += 1
            if j + 1 < n and src[j] == "." and src[j + 1].isdigit():
                is_flt = True
                j += 1
                while j < n and src[j].isdigit():
                    j += 1
            tokens.append(("FLOAT" if is_flt else "INT", src[i:j], line))
            i = j
            continue
        if c.isalpha() or c == "_":
            j = i
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            w = src[i:j]
            tokens.append(("KW" if w in KEYWORDS else "IDENT", w, line))
            i = j
            continue
        if c in ONE_CHAR_TOK:
            tokens.append(("OP", c, line))
            i += 1
            continue
        raise SyntaxError(f"Unexpected char {c!r} at line {line}")
    tokens.append(("EOF", "", line))
    return tokens


class Parser:
    def __init__(self, tokens):
        self.toks = tokens
        self.pos = 0

    def cur(self):
        return self.toks[self.pos]

    def eat(self, kind=None, val=None):
        t = self.toks[self.pos]
        if kind and t[0] != kind:
            raise SyntaxError(f"Expected {kind} {val or ''}, got {t} at line {t[2]}")
        if val is not None and t[1] != val:
            raise SyntaxError(f"Expected {val!r}, got {t} at line {t[2]}")
        self.pos += 1
        return t

    def match_tok(self, kind=None, val=None):
        t = self.toks[self.pos]
        if kind and t[0] != kind:
            return False
        if val is not None and t[1] != val:
            return False
        self.pos += 1
        return True

    def parse_program(self):
        enums = []
        fns = []
        while self.cur()[0] != "EOF":
            if self.cur()[:2] == ("KW", "enum"):
                enums.append(self.parse_enum())
            elif self.cur()[:2] == ("KW", "fn"):
                fns.append(self.parse_fn())
            else:
                raise SyntaxError(f"Unexpected top-level token {self.cur()}")
        return enums, fns

    def parse_enum(self):
        self.eat("KW", "enum")
        name = self.eat("IDENT")[1]
        self.eat("OP", "{")
        variants = []
        while not self.match_tok("OP", "}"):
            vname = self.eat("IDENT")[1]
            fields = []
            if self.match_tok("OP", "("):
                if not self.match_tok("OP", ")"):
                    fields.append(self.eat("IDENT")[1])
                    while self.match_tok("OP", ","):
                        if self.cur()[:2] == ("OP", ")"):
                            break
                        fields.append(self.eat("IDENT")[1])
                    self.eat("OP", ")")
            self.match_tok("OP", ",")
            variants.append((vname, len(fields)))
        return (name, variants)

    def parse_fn(self):
        self.eat("KW", "fn")
        name = self.eat("IDENT")[1]
        self.eat("OP", "(")
        params = []
        if not self.match_tok("OP", ")"):
            params.append(self.eat("IDENT")[1])
            while self.match_tok("OP", ","):
                if self.cur()[:2] == ("OP", ")"):
                    break
                params.append(self.eat("IDENT")[1])
            self.eat("OP", ")")
        body = self.parse_block()
        return (name, params, body)

    def parse_block(self):
        self.eat("OP", "{")
        stmts = []
        while not self.match_tok("OP", "}"):
            stmts.append(self.parse_stmt())
        return stmts

    def parse_stmt(self):
        t = self.cur()
        if t[:2] == ("KW", "let"):
            self.eat()
            name = self.eat("IDENT")[1]
            self.eat("OP", "=")
            expr = self.parse_expr()
            self.eat("OP", ";")
            return ("LET", name, expr)
        if t[:2] == ("KW", "return"):
            self.eat()
            if self.match_tok("OP", ";"):
                return ("RET", ("NIL",))
            expr = self.parse_expr()
            self.eat("OP", ";")
            return ("RET", expr)
        if t[:2] == ("KW", "break"):
            self.eat()
            self.eat("OP", ";")
            return ("BREAK",)
        if t[:2] == ("KW", "continue"):
            self.eat()
            self.eat("OP", ";")
            return ("CONT",)
        if t[:2] == ("KW", "while"):
            self.eat()
            self.eat("OP", "(")
            cond = self.parse_expr()
            self.eat("OP", ")")
            body = self.parse_block()
            return ("WHILE", cond, body)
        if t[:2] == ("KW", "if"):
            return self.parse_if()
        if t[:2] == ("KW", "match"):
            self.eat()
            self.eat("OP", "(")
            scrut = self.parse_expr()
            self.eat("OP", ")")
            self.eat("OP", "{")
            arms = []
            while not self.match_tok("OP", "}"):
                pat = self.eat("IDENT")[1]
                binders = []
                if pat != "_" and self.match_tok("OP", "("):
                    if not self.match_tok("OP", ")"):
                        binders.append(self.eat("IDENT")[1])
                        while self.match_tok("OP", ","):
                            if self.cur()[:2] == ("OP", ")"):
                                break
                            binders.append(self.eat("IDENT")[1])
                        self.eat("OP", ")")
                self.eat("OP", "=>")
                arm_body = self.parse_block()
                self.match_tok("OP", ",")
                arms.append((pat, binders, arm_body))
            return ("MATCH", scrut, arms)
        if t[0] == "IDENT" and self.toks[self.pos + 1][:2] == ("OP", "="):
            name = self.eat("IDENT")[1]
            self.eat("OP", "=")
            expr = self.parse_expr()
            self.eat("OP", ";")
            return ("ASSIGN", name, expr)
        expr = self.parse_expr()
        self.eat("OP", ";")
        return ("EXPR", expr)

    def parse_if(self):
        self.eat("KW", "if")
        self.eat("OP", "(")
        cond = self.parse_expr()
        self.eat("OP", ")")
        then_b = self.parse_block()
        else_b = None
        if self.match_tok("KW", "else"):
            if self.cur()[:2] == ("KW", "if"):
                else_b = [self.parse_if()]
            else:
                else_b = self.parse_block()
        return ("IF", cond, then_b, else_b)

    def parse_expr(self):
        return self.parse_or()

    def parse_or(self):
        lhs = self.parse_and()
        while self.match_tok("OP", "||"):
            lhs = ("BIN", "||", lhs, self.parse_and())
        return lhs

    def parse_and(self):
        lhs = self.parse_eq()
        while self.match_tok("OP", "&&"):
            lhs = ("BIN", "&&", lhs, self.parse_eq())
        return lhs

    def parse_eq(self):
        lhs = self.parse_rel()
        while self.cur()[0] == "OP" and self.cur()[1] in ("==", "!="):
            op = self.eat()[1]
            lhs = ("BIN", op, lhs, self.parse_rel())
        return lhs

    def parse_rel(self):
        lhs = self.parse_add()
        while self.cur()[0] == "OP" and self.cur()[1] in ("<", "<=", ">", ">="):
            op = self.eat()[1]
            lhs = ("BIN", op, lhs, self.parse_add())
        return lhs

    def parse_add(self):
        lhs = self.parse_mul()
        while self.cur()[0] == "OP" and self.cur()[1] in ("+", "-"):
            op = self.eat()[1]
            lhs = ("BIN", op, lhs, self.parse_mul())
        return lhs

    def parse_mul(self):
        lhs = self.parse_unary()
        while self.cur()[0] == "OP" and self.cur()[1] in ("*", "/", "%"):
            op = self.eat()[1]
            lhs = ("BIN", op, lhs, self.parse_unary())
        return lhs

    def parse_unary(self):
        if self.match_tok("OP", "-"):
            return ("UN", "-", self.parse_unary())
        if self.match_tok("OP", "!"):
            return ("UN", "!", self.parse_unary())
        return self.parse_primary()

    def parse_primary(self):
        t = self.cur()
        if t[0] == "INT":
            self.eat()
            return ("INT", t[1])
        if t[0] == "FLOAT":
            self.eat()
            return ("FLOAT", t[1])
        if t[0] == "STR":
            self.eat()
            return ("STR", t[1])
        if t[:2] == ("KW", "true"):
            self.eat()
            return ("BOOL", True)
        if t[:2] == ("KW", "false"):
            self.eat()
            return ("BOOL", False)
        if t[:2] == ("KW", "nil"):
            self.eat()
            return ("NIL",)
        if self.match_tok("OP", "("):
            e = self.parse_expr()
            self.eat("OP", ")")
            return e
        if self.match_tok("OP", "["):
            elems = []
            if not self.match_tok("OP", "]"):
                elems.append(self.parse_expr())
                while self.match_tok("OP", ","):
                    if self.cur()[:2] == ("OP", "]"):
                        break
                    elems.append(self.parse_expr())
                self.eat("OP", "]")
            return ("ARR", elems)
        if t[0] == "IDENT":
            name = self.eat()[1]
            if self.match_tok("OP", "("):
                args = []
                if not self.match_tok("OP", ")"):
                    args.append(self.parse_expr())
                    while self.match_tok("OP", ","):
                        if self.cur()[:2] == ("OP", ")"):
                            break
                        args.append(self.parse_expr())
                    self.eat("OP", ")")
                return ("CALL", name, args)
            return ("VAR", name)
        raise SyntaxError(f"Unexpected primary token {t} at line {t[2]}")


def c_escape_str(s: str) -> str:
    out = ['"']
    for ch in s:
        o = ord(ch)
        if ch == "\\": out.append("\\\\")
        elif ch == '"': out.append('\\"')
        elif ch == "\n": out.append("\\n")
        elif ch == "\t": out.append("\\t")
        elif ch == "\r": out.append("\\r")
        elif 32 <= o <= 126: out.append(ch)
        else: out.append(f"\\x{o:02x}")
    out.append('"')
    return "".join(out)


class CEmitter:
    def __init__(self, enums, fns, rt_header_rel):
        self.enums = enums
        self.fns = fns
        self.rt_header_rel = rt_header_rel
        self.ctors = {}  # vname -> (ctor_id, arity)
        cid = 0
        for _ename, variants in enums:
            for vname, arity in variants:
                self.ctors[vname] = (cid, arity)
                cid += 1
        self.match_counter = 0

    def emit(self) -> str:
        lines = [
            f'#include "{self.rt_header_rel}"',
            "",
            "/* Generated by N Compiler */",
            "",
        ]
        # Emit ADT constructors
        for _ename, variants in self.enums:
            for vname, arity in variants:
                cid, _ = self.ctors[vname]
                if arity == 0:
                    lines.append(f"static inline NVal ctor_{vname}(void) {{ return n_adt_make({cid}, 0, NULL); }}")
                else:
                    ps = ", ".join(f"NVal a{i}" for i in range(arity))
                    fs = ", ".join(f"a{i}" for i in range(arity))
                    lines.append(f"static inline NVal ctor_{vname}({ps}) {{ NVal _f[{arity}] = {{{fs}}}; return n_adt_make({cid}, {arity}, _f); }}")
        lines.append("")
        # Emit forward function declarations
        for fname, params, _body in self.fns:
            ps = ", ".join(f"NVal v_{p}" for p in params) if params else "void"
            lines.append(f"static NVal fn_{fname}({ps});")
        lines.append("")
        # Emit function bodies
        for fname, params, body in self.fns:
            self.match_counter = 0
            ps = ", ".join(f"NVal v_{p}" for p in params) if params else "void"
            lines.append(f"static NVal fn_{fname}({ps}) {{")
            for st in body:
                self.emit_stmt(st, lines, "    ")
            lines.append("    return n_nil();")
            lines.append("}")
            lines.append("")
        lines.append("int main(int argc, char **argv) {")
        lines.append("    g_n_argc = argc;")
        lines.append("    g_n_argv = argv;")
        lines.append("    fn_main();")
        lines.append("    return 0;")
        lines.append("}")
        lines.append("")
        return "\n".join(lines)

    def emit_stmt(self, st, lines, ind):
        k = st[0]
        if k == "LET":
            _, name, expr = st
            lines.append(f"{ind}NVal v_{name} = {self.emit_expr(expr)};")
        elif k == "ASSIGN":
            _, name, expr = st
            lines.append(f"{ind}v_{name} = {self.emit_expr(expr)};")
        elif k == "RET":
            _, expr = st
            lines.append(f"{ind}return {self.emit_expr(expr)};")
        elif k == "BREAK":
            lines.append(f"{ind}break;")
        elif k == "CONT":
            lines.append(f"{ind}continue;")
        elif k == "EXPR":
            _, expr = st
            lines.append(f"{ind}(void){self.emit_expr(expr)};")
        elif k == "WHILE":
            _, cond, body = st
            lines.append(f"{ind}while (n_truthy({self.emit_expr(cond)})) {{")
            for s in body:
                self.emit_stmt(s, lines, ind + "    ")
            lines.append(f"{ind}}}")
        elif k == "IF":
            _, cond, then_b, else_b = st
            lines.append(f"{ind}if (n_truthy({self.emit_expr(cond)})) {{")
            for s in then_b:
                self.emit_stmt(s, lines, ind + "    ")
            if else_b is not None:
                lines.append(f"{ind}}} else {{")
                for s in else_b:
                    self.emit_stmt(s, lines, ind + "    ")
            lines.append(f"{ind}}}")
        elif k == "MATCH":
            _, scrut, arms = st
            mid = self.match_counter
            self.match_counter += 1
            lines.append(f"{ind}{{")
            lines.append(f"{ind}    NVal _m{mid} = {self.emit_expr(scrut)};")
            lines.append(f"{ind}    int32_t _t{mid} = n_adt_ctor(_m{mid});")
            first = True
            for pat, binders, arm_body in arms:
                kw = "if" if first else "else if"
                first = False
                if pat == "_":
                    if kw == "if":
                        lines.append(f"{ind}    if (1) {{")
                    else:
                        lines.append(f"{ind}    else {{")
                    for s in arm_body:
                        self.emit_stmt(s, lines, ind + "        ")
                    lines.append(f"{ind}    }}")
                else:
                    cid, _arity = self.ctors[pat]
                    lines.append(f"{ind}    {kw} (_t{mid} == {cid}) {{")
                    for idx, bname in enumerate(binders):
                        if bname != "_":
                            lines.append(f"{ind}        NVal v_{bname} = n_adt_field(_m{mid}, {idx});")
                    for s in arm_body:
                        self.emit_stmt(s, lines, ind + "        ")
                    lines.append(f"{ind}    }}")
            lines.append(f"{ind}}}")

    def emit_expr(self, e) -> str:
        k = e[0]
        if k == "INT":
            return f"n_int({e[1]}LL)"
        if k == "FLOAT":
            return f"n_float({e[1]})"
        if k == "STR":
            return f"n_str_lit({c_escape_str(e[1])})"
        if k == "BOOL":
            return "n_bool(true)" if e[1] else "n_bool(false)"
        if k == "NIL":
            return "n_nil()"
        if k == "VAR":
            name = e[1]
            if name in self.ctors and self.ctors[name][1] == 0:
                return f"ctor_{name}()"
            return f"v_{name}"
        if k == "ARR":
            acc = "vec_new()"
            for el in e[1]:
                acc = f"vec_push({acc}, {self.emit_expr(el)})"
            return acc
        if k == "UN":
            _, op, sub = e
            if op == "-": return f"n_neg({self.emit_expr(sub)})"
            if op == "!": return f"n_not({self.emit_expr(sub)})"
        if k == "BIN":
            _, op, a, b = e
            sa, sb = self.emit_expr(a), self.emit_expr(b)
            if op == "&&": return f"n_bool(n_truthy({sa}) && n_truthy({sb}))"
            if op == "||": return f"n_bool(n_truthy({sa}) || n_truthy({sb}))"
            m = {
                "+": "n_add", "-": "n_sub", "*": "n_mul", "/": "n_div", "%": "n_mod",
                "==": "n_eq", "!=": "n_neq", "<": "n_lt", "<=": "n_le", ">": "n_gt", ">=": "n_ge",
            }
            return f"{m[op]}({sa}, {sb})"
        if k == "CALL":
            _, name, args = e
            sargs = ", ".join(self.emit_expr(a) for a in args)
            if name in self.ctors:
                return f"ctor_{name}({sargs})"
            if name in BUILTINS:
                return f"{BUILTINS[name]}({sargs})"
            return f"fn_{name}({sargs})"
        raise ValueError(f"Unknown expr {e}")


def main():
    if len(sys.argv) < 4 or "-o" not in sys.argv:
        print("Usage: stage0_boot.py <in1.n> [in2.n ...] -o <out.c>", file=sys.stderr)
        sys.exit(1)
    idx = sys.argv.index("-o")
    in_files = sys.argv[1:idx]
    out_file = sys.argv[idx + 1]
    full_src = []
    for p in in_files:
        with open(p, "r", encoding="utf-8") as fh:
            full_src.append(fh.read())
    tokens = tokenize("\n".join(full_src))
    enums, fns = Parser(tokens).parse_program()
    rt_abs = os.path.abspath(os.path.join(os.path.dirname(__file__), "runtime", "n_rt.h"))
    c_code = CEmitter(enums, fns, rt_abs).emit()
    os.makedirs(os.path.dirname(os.path.abspath(out_file)), exist_ok=True)
    with open(out_file, "w", encoding="utf-8") as fh:
        fh.write(c_code)


if __name__ == "__main__":
    main()
