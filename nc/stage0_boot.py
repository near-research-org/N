#!/usr/bin/env python3
"""
Stage-0 Bootstrap Compiler for the Self-Hosted N Language (`nc/stage0_boot.py`).

Compiles N equations, pattern matches and IO pipelines to C17
targeting `nc/runtime/n_rt.h`. Once `bin/nc_stage1` is built from `nc/src/*.n`,
`bin/nc_stage1` compiles its own `.n` source to `stage2.c` (`bin/nc`) with ZERO
dependency on Python!
"""

import sys
import os

BUILTINS = {
    "__raw": "n_raw",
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
    "rt_run_process_logged": "rt_run_process_logged",
    "u64_add": "u64_add",
    "u64_sub": "u64_sub",
    "u64_div": "u64_div",
    "u64_mod": "u64_mod",
    "u64_pow": "u64_pow",
    "u64_lt": "u64_lt",
    "u64_le": "u64_le",
    "u64_gt": "u64_gt",
    "u64_ge": "u64_ge",
    "uio_load8": "uio_load8",
    "uio_store8": "uio_store8",
    "uio_load64": "uio_load64",
    "uio_store64": "uio_store64",
    "uio_sys_in": "uio_sys_in",
    "uio_sys_out": "uio_sys_out",
    "uio_sys_out_str": "uio_sys_out_str",
    "uio_clock_ns": "uio_clock_ns",
    "uio_disk_read": "uio_disk_read",
    "uio_disk_write": "uio_disk_write",
    "uio_disk_fsync": "uio_disk_fsync",
    "uio_disk_commit": "uio_disk_commit",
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

EFFECTS = {"Ram": 1, "Sys": 2, "Disk": 4, "In": 8, "Out": 16, "Clock": 32}

PRIMITIVE_EFFECTS = {
    **dict.fromkeys((
        "__f_abs __f_add __f_div __f_eq __f_from_i __f_le __f_lt __f_mul __f_neg "
        "__f_sqrt __f_sub __f_to_i __i_add __i_and __i_div __i_eq __i_le __i_lt "
        "__i_mod __i_mul __i_or __i_shl __i_shr __i_sub __i_udiv __i_ule __i_ult "
        "__i_umod __i_ushr __i_xor __pack __raw __tag fl_abs fl_from_int fl_sqrt "
        "is_nil u64_add u64_band u64_bor u64_bxor u64_div u64_ge u64_gt u64_le u64_lt "
        "u64_mod u64_mul u64_pow u64_shl u64_shr u64_sub "
    ).split(), 0),
    **dict.fromkeys((
        "__globals __ld64 __ld8 __ld_val __st64 __st8 __st_val bi_cmp bi_sign "
        "bi_to_float map_get map_has str_byte_at str_len str_to_int u64_from_str "
        "vec_len vec_pop "
    ).split(), 1),
    **dict.fromkeys((
        "__fork __svc exit_code rt_is_darwin_arm64 rt_process_id "
    ).split(), 2),
    **dict.fromkeys((
        "__alloc bi_abs bi_add bi_from_int bi_from_str bi_mul bi_neg bi_sub int_to_str "
        "map_keys map_new map_set rt_alloc_in rt_begin_temp_allocations "
        "rt_end_temp_allocations str_from_byte str_slice vec_clone vec_new vec_push "
    ).split(), 3),
    **dict.fromkeys((
        "uio_disk_commit uio_disk_fsync uio_disk_read uio_disk_write "
    ).split(), 4),
    **dict.fromkeys((
        "file_exists rt_chmod_executable rt_mkdir rt_remove_dir rt_rename rt_unlink "
    ).split(), 6),
    **dict.fromkeys((
        "dir_list read_file write_file "
    ).split(), 7),
    **dict.fromkeys((
        "cli_args "
    ).split(), 11),
    **dict.fromkeys((
        "bi_div bi_gcd bi_mod bi_to_str eprint fl_cos fl_sin float_to_str print "
        "rt_persist rt_run_process rt_run_process_logged str_to_float uio_load64 uio_load8 uio_store64 "
        "uio_store8 uio_sys_out uio_sys_out_str vec_get vec_set write_stdout_raw "
    ).split(), 19),
    **dict.fromkeys((
        "uio_sys_in "
    ).split(), 27),
    **dict.fromkeys((
        "uio_clock_ns "
    ).split(), 32),
}
GLYPHS = {"·": "*", "−": "-", "÷": "/", "≠": "!=", "≤": "<=", "≥": ">=",
          "∧": "&&", "∨": "||", "¬": "!", "↦": "=>", "⇒": "=>", "→": "->", "▷": "|>"}

TWO_CHAR_OPS = {"==", "!=", "<=", ">=", "&&", "||", "=>", "->", ":=", "|>"}
ONE_CHAR_TOK = set("(){}[],;+-*/%<>!=:@")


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
        if c in GLYPHS:
            tokens.append(("OP", GLYPHS[c], line))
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
            w = src[i:j].translate(str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789"))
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
        self.pure_roots = []
        self.calls = {}
        self.expr_depth = 0
        self.newline_sensitive = False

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
        in_category = False
        while self.cur()[0] != "EOF":
            if self.match_tok("OP", "}"):
                if not in_category:
                    raise SyntaxError("Unexpected category terminator")
                in_category = False
                continue
            if self.cur()[:2] == ("IDENT", "category") and self.toks[self.pos + 1][0] == "IDENT":
                if in_category:
                    raise SyntaxError("Nested category")
                self.eat()
                self.eat("IDENT")
                self.eat("OP", "@")
                self.eat("IDENT", "U0")
                if self.match_tok("OP", "("):
                    self.eat("IDENT", "stage")
                    self.eat("INT")
                    self.eat("OP", ")")
                self.eat("OP", "{")
                in_category = True
                continue
            if self.cur()[:2] == ("KW", "enum"):
                enums.append(self.parse_enum())
            elif self.cur()[:2] == ("KW", "fn") or self.cur()[0] == "IDENT":
                fns.append(self.parse_fn())
            else:
                raise SyntaxError(f"Unexpected top-level token {self.cur()}")
        if in_category:
            raise SyntaxError("Unclosed category")
        self.check_effects(enums)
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

    def check_effects(self, enums):
        constructors = set()
        for _, variants in enums:
            for name, _ in variants:
                if name in constructors:
                    raise SyntaxError(f"duplicate constructor {name}")
                if name in self.calls or name in PRIMITIVE_EFFECTS:
                    raise SyntaxError(f"Conflicting constructor {name}")
                constructors.add(name)

        # A root inherits the effects of every reachable callee, including cycles.
        for root in self.pure_roots:
            pending = [root]
            seen = set()
            while pending:
                name = pending.pop()
                if name in seen:
                    continue
                seen.add(name)
                mask = PRIMITIVE_EFFECTS.get(name)
                if mask is None:
                    mask = 0 if name in self.calls or name in constructors else 64
                if mask:
                    effects = ", ".join(label for label, bit in EFFECTS.items() if mask & bit)
                    raise SyntaxError(f"Effect violation in {root}: {name} requires {effects or 'unknown effects'} outside @ U₀")
                pending.extend(sorted(self.calls.get(name, ())))

    def param(self):
        name = self.eat("IDENT")[1]
        if self.match_tok("OP", ":"):
            self.eat("IDENT", "u64")
        return name

    def parse_fn(self):
        legacy = self.match_tok("KW", "fn")
        name = self.eat("IDENT")[1]
        self.eat("OP", "(")
        params = []
        if not self.match_tok("OP", ")"):
            params.append(self.param())
            while self.match_tok("OP", ","):
                if self.cur()[:2] == ("OP", ")"):
                    break
                params.append(self.param())
            self.eat("OP", ")")
        if name in self.calls:
            raise SyntaxError(f"Duplicate function {name}")
        if self.match_tok("OP", "@"):
            self.eat("IDENT", "U0")
            self.pure_roots.append(name)
        self.newline_sensitive = not legacy
        self.callees = self.calls[name] = set()
        if self.match_tok("OP", "->"):
            self.eat("IDENT", "u64")
        if not legacy:
            self.eat("OP", ":=")
        if self.cur()[:2] == ("OP", "{"):
            body = self.parse_block()
            if not legacy:
                self.lower_tails(body, True)
        else:
            body = [("RET", self.parse_expr())]
            self.end_stmt()
        return name, params, body

    def lower_tails(self, body, tail):
        for i, stmt in enumerate(body):
            last = tail and i == len(body) - 1
            if stmt[0] == "TAIL":
                body[i] = ("RET" if last else "EXPR", stmt[1])
            elif stmt[0] == "IF":
                self.lower_tails(stmt[2], last)
                self.lower_tails(stmt[3] or [], last)
            elif stmt[0] == "MATCH":
                for _, _, arm in stmt[2]:
                    self.lower_tails(arm, last)
            elif stmt[0] == "WHILE":
                self.lower_tails(stmt[2], False)

    def end_stmt(self):
        if self.match_tok("OP", ";"):
            return True
        if not self.newline_sensitive:
            raise SyntaxError(f"Expected semicolon before {self.cur()}")
        if (self.cur()[:2] != ("OP", "}") and self.cur()[0] != "EOF"
                and self.cur()[2] == self.toks[self.pos - 1][2]):
            raise SyntaxError(f"Expected end of statement before {self.cur()}")
        return False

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
            self.end_stmt()
            return ("LET", name, expr)
        if t[:2] == ("KW", "return"):
            self.eat()
            if self.match_tok("OP", ";"):
                return ("RET", ("NIL",))
            expr = self.parse_expr()
            self.end_stmt()
            return ("RET", expr)
        if t[:2] == ("KW", "break"):
            self.eat()
            self.end_stmt()
            return ("BREAK",)
        if t[:2] == ("KW", "continue"):
            self.eat()
            self.end_stmt()
            return ("CONT",)
        if t[:2] == ("KW", "while"):
            self.eat()
            cond = self.parse_expr()
            body = self.parse_block()
            return ("WHILE", cond, body)
        if t[:2] == ("KW", "if"):
            return self.parse_if()
        if t[:2] == ("KW", "match"):
            start = self.pos
            self.eat()
            scrut = self.parse_expr()
            arms = self.parse_arms(False)
            kind, op, _ = self.cur()
            infix = {"|>", "+", "*", "/", "%", "==", "!=", "<", ">", "<=", ">=", "&&", "||"}
            if kind == "OP" and (op in infix or op == "-" and self.continues_expr()):
                self.pos = start
                expr = self.parse_expr()
                return ("EXPR" if self.end_stmt() else "TAIL", expr)
            return ("MATCH", scrut, arms)
        if t[0] == "IDENT" and self.toks[self.pos + 1][:2] in (("OP", "="), ("OP", ":=")):
            name = self.eat("IDENT")[1]
            op = self.eat()[1]
            expr = self.parse_expr()
            self.end_stmt()
            return ("LET" if op == ":=" else "ASSIGN", name, expr)
        expr = self.parse_expr()
        terminated = self.end_stmt()
        return ("EXPR" if terminated else "TAIL", expr)

    def parse_arms(self, expression):
        self.eat("OP", "{")
        arms = []
        while not self.match_tok("OP", "}"):
            kind, value, _ = self.cur()
            if kind == "INT" or (kind == "KW" and value in ("true", "false")):
                pat = self.eat()[1]
            elif self.match_tok("OP", "-"):
                pat = "-" + self.eat("INT")[1]
            else:
                pat = self.eat("IDENT")[1]
            binders = []
            if kind == "IDENT" and pat != "_" and self.match_tok("OP", "("):
                if not self.match_tok("OP", ")"):
                    binders.append(self.eat("IDENT")[1])
                    while self.match_tok("OP", ","):
                        if self.cur()[:2] == ("OP", ")"):
                            break
                        binders.append(self.eat("IDENT")[1])
                    self.eat("OP", ")")
            self.eat("OP", "=>")
            if not expression and self.cur()[:2] == ("OP", "{"):
                arm_body = self.parse_block()
            else:
                arm_body = [("TAIL", self.parse_expr())]
            self.match_tok("OP", ",")
            arms.append((pat, binders, arm_body))
        return arms

    def parse_if(self):
        self.eat("KW", "if")
        cond = self.parse_expr()
        if self.match_tok("IDENT", "then"):
            yes = self.parse_expr()
            self.eat("KW", "else")
            expr = ("SELECT", cond, yes, self.parse_expr())
            return ("EXPR" if self.end_stmt() else "TAIL", expr)
        then_b = self.parse_block()
        else_b = None
        if self.match_tok("KW", "else"):
            if self.cur()[:2] == ("KW", "if"):
                else_b = [self.parse_if()]
            else:
                else_b = self.parse_block()
        return ("IF", cond, then_b, else_b)

    def parse_expr(self):
        self.expr_depth += 1
        expr = self.parse_or()
        while self.match_tok("OP", "|>"):
            name = self.eat("IDENT")[1]
            self.callees.add(name)
            args = [expr]
            if self.match_tok("OP", "("):
                args.extend(self.call_args())
            expr = ("CALL", name, args)
        self.expr_depth -= 1
        return expr

    def continues_expr(self):
        if (self.cur()[:2] == ("OP", "-") and self.toks[self.pos + 1][0] == "INT"
                and self.toks[self.pos + 2][:2] == ("OP", "=>")):
            return False
        return (not self.newline_sensitive or self.expr_depth > 1
                or self.cur()[2] == self.toks[self.pos - 1][2])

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
        while self.cur()[:2] == ("OP", "+") or (self.cur()[:2] == ("OP", "-") and self.continues_expr()):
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
        if self.match_tok("KW", "if"):
            cond = self.parse_expr()
            self.eat("IDENT", "then")
            yes = self.parse_expr()
            self.eat("KW", "else")
            return ("SELECT", cond, yes, self.parse_expr())
        if self.match_tok("KW", "match"):
            return ("CASES", self.parse_expr(), self.parse_arms(True))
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
            self.callees.add("vec_new")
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
            if self.continues_expr() and self.match_tok("OP", "("):
                self.callees.add(name)
                return ("CALL", name, self.call_args())
            return ("VAR", name)
        raise SyntaxError(f"Unexpected primary token {t} at line {t[2]}")

    def call_args(self):
        args = []
        if not self.match_tok("OP", ")"):
            args.append(self.parse_expr())
            while self.match_tok("OP", ","):
                if self.cur()[:2] == ("OP", ")"):
                    break
                args.append(self.parse_expr())
            self.eat("OP", ")")
        return args


def c_escape_str(s: str) -> str:
    out = ['"']
    for ch in s:
        if ch == "\\": out.append("\\\\")
        elif ch == '"': out.append('\\"')
        elif ch == "\n": out.append("\\n")
        elif ch == "\t": out.append("\\t")
        elif ch == "\r": out.append("\\r")
        else: out.append(ch)
    out.append('"')
    return "".join(out)


class CEmitter:
    def __init__(self, enums, fns, rt_header_rel):
        self.enums = enums
        self.fns = fns
        self.arities = {name: len(params) for name, params, _ in fns}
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
            self.fields = {param: f"v_{param}" for param in params}
            self.case_count = 0
            self.function = fname
            self.has_backedge = False
            decl = len(lines)
            for st in body:
                self.emit_stmt(st, lines, "    ")
            locals_ = []
            if self.case_count:
                locals_.append("    NVal " + ", ".join(f"_case{i}" for i in range(self.case_count)) + ";")
            if self.has_backedge:
                if params:
                    locals_.append(f"    NVal _next[{len(params)}];")
                locals_.append("_body: ;")
            lines[decl:decl] = locals_
            lines.append("    return n_nil();")
            if self.has_backedge:
                lines.append("_recur:")
                for i, param in enumerate(params):
                    lines.append(f"    v_{param} = _next[{i}];")
                lines.append("    goto _body;")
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

    def emit_block(self, body, lines, ind, binders=()):
        outer = self.fields
        self.fields = outer.copy()
        self.fields.update({name: f"v_{name}" for name in binders if name != "_"})
        for stmt in body:
            self.emit_stmt(stmt, lines, ind)
        self.fields = outer

    def pattern_test(self, pat, slot):
        if pat == "_":
            return "1"
        if pat in ("true", "false"):
            return f"({slot}.tag == NTAG_BOOL && {slot}.u.i == {pat})"
        if pat.lstrip("-").isdigit():
            value = int(pat)
            literal = "INT64_MIN" if value == -(1 << 63) else f"{value}LL"
            return f"({slot}.tag == NTAG_INT && {slot}.u.i == {literal})"
        return f"n_adt_ctor({slot}) == {self.ctors[pat][0]}"

    def emit_stmt(self, st, lines, ind):
        k = st[0]
        if k == "LET":
            _, name, expr = st
            lines.append(f"{ind}NVal v_{name} = {self.emit_expr(expr)};")
            self.fields[name] = f"v_{name}"
        elif k == "ASSIGN":
            _, name, expr = st
            lines.append(f"{ind}v_{name} = {self.emit_expr(expr)};")
        elif k == "RET":
            _, expr = st
            self.emit_tail(expr, lines, ind)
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
            self.emit_block(body, lines, ind + "    ")
            lines.append(f"{ind}}}")
        elif k == "IF":
            _, cond, then_b, else_b = st
            lines.append(f"{ind}if (n_truthy({self.emit_expr(cond)})) {{")
            self.emit_block(then_b, lines, ind + "    ")
            if else_b is not None:
                lines.append(f"{ind}}} else {{")
                self.emit_block(else_b, lines, ind + "    ")
            lines.append(f"{ind}}}")
        elif k == "MATCH":
            _, scrut, arms = st
            mid = self.match_counter
            self.match_counter += 1
            lines.append(f"{ind}{{")
            lines.append(f"{ind}    NVal _m{mid} = {self.emit_expr(scrut)};")
            for index, (pat, binders, arm_body) in enumerate(arms):
                kw = "if" if index == 0 else "else if"
                test = self.pattern_test(pat, f"_m{mid}")
                lines.append(f"{ind}    {kw} ({test}) {{")
                for idx, bname in enumerate(binders):
                    if bname != "_":
                        lines.append(f"{ind}        NVal v_{bname} = n_adt_field(_m{mid}, {idx});")
                self.emit_block(arm_body, lines, ind + "        ", binders)
                lines.append(f"{ind}    }}")
            lines.append(f"{ind}}}")

    def self_tail(self, e):
        if e[0] == "CALL":
            return e[1] == self.function
        if e[0] == "SELECT":
            return self.self_tail(e[2]) or self.self_tail(e[3])
        if e[0] == "CASES":
            return any(self.self_tail(body[0][1]) for _, _, body in e[2])
        return False

    def emit_tail(self, e, lines, ind):
        if not self.self_tail(e):
            lines.append(f"{ind}return {self.emit_expr(e)};")
        elif e[0] == "SELECT":
            self.emit_stmt(("IF", e[1], [("RET", e[2])], [("RET", e[3])]), lines, ind)
        elif e[0] == "CASES":
            arms = [(pat, names, [("RET", body[0][1])]) for pat, names, body in e[2]]
            self.emit_stmt(("MATCH", e[1], arms), lines, ind)
            lines.append(f"{ind}return n_nil();")
        else:
            if len(e[2]) != self.arities[self.function]:
                raise SyntaxError(f"Wrong argument count for {self.function}")
            self.has_backedge = True
            for i, arg in enumerate(e[2]):
                lines.append(f"{ind}_next[{i}] = {self.emit_expr(arg)};")
            lines.append(f"{ind}goto _recur;")

    def emit_expr(self, e) -> str:
        k = e[0]
        if k == "SELECT":
            return f"(n_truthy({self.emit_expr(e[1])}) ? {self.emit_expr(e[2])} : {self.emit_expr(e[3])})"
        if k == "CASES":
            slot = f"_case{self.case_count}"
            self.case_count += 1
            prefix = f"({slot} = {self.emit_expr(e[1])}, "
            for pat, binders, body in e[2]:
                saved = self.fields
                self.fields = dict(saved)
                for i, name in enumerate(binders):
                    if name != "_":
                        self.fields[name] = f"n_adt_field({slot}, {i})"
                value = self.emit_expr(body[0][1])
                self.fields = saved
                if pat == "_":
                    return prefix + value + ")"
                prefix += f"{self.pattern_test(pat, slot)} ? {value} : "
            return prefix + "n_nil())"
        if k == "INT":
            digits = e[1].lstrip("0") or "0"
            return f"n_int({digits}LL)"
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
            if name in self.fields:
                return self.fields[name]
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
