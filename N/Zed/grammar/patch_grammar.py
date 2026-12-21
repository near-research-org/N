#!/usr/bin/env python3
"""Patch upstream tree-sitter-lean with N's Kernel/Sugar.lean syntax.

Updates:
1. Renames the grammar from `lean` to `lean_n` (and its external scanner symbol
   prefix from `tree_sitter_lean_` to `tree_sitter_lean_n_`) so it never
   collides with the marketplace `lean4` extension's `lean` grammar.
2. Extends the `def` declaration rule with `DEF_SUGAR_KEYWORDS` (`type`,
   `function`) so custom declaration keywords parse cleanly with zero
   `(ERROR)` nodes while leaving those identifiers valid as ordinary variable
   and parameter names in terms.
3. Uses explicit connectors for rivers (whose columns vary) and the layout scanner
   (`_indent` / `_newline` / `_dedent`):
   - Explicit axis and trace loops with barred header aliases
   - Colon-less enumerate/structure rivers and vertical dynamize rows (one with, optionally followed by steps)
   - `enumerate <Name> [as <Alias>]:` (`<Word>+ as <Sym>` or `<Sym>`)
   - `structure <Name> [as <Alias>]:` (`<Word>+ as <TypeSym|ValueGlyph>` or `<TypeSym>`)
   - `recurse <Name> [as <Alias>]:` (`A ⇄ B`, `A ⇅ B`, `A ↔ B`, `A ↕ B`, or `A`)
   - `dynamize <Type> [as <Alias>]` with signed words and neutral bars on reversible rows
   - `dynamize <Type> with <v1> and <v2> [, [and with] <v3> and <v4>]*:` + step rows
"""

from __future__ import annotations

import pathlib
import sys

# Add new `def`-like declaration keywords from Kernel/Sugar.lean here.
# Also mirror them in `languages/lean4/highlights.scm` and `outline.scm`.
DEF_SUGAR_KEYWORDS: list[str] = [
    "type",
    "function",
]


def patch_grammar_js(repo_dir: pathlib.Path) -> None:
    path = repo_dir / "grammar.js"
    src = path.read_text(encoding="utf-8")

    old_name = "  name: 'lean',"
    new_name = "  name: 'lean_n',"
    if old_name not in src:
        raise RuntimeError(f"Expected `{old_name}` in {path}")
    src = src.replace(old_name, new_name, 1)
    src = src.replace("    $._scanned_ident,", "    $._scanned_ident,\n    $._sugar_identity,", 1)

    # Inline structure fields overlap native Lean result types until "and".
    src = src.replace("  conflicts: $ => [", """  conflicts: $ => [
    [$.sugar_enum_entry, $.sugar_dyn_atom],
    [$.sugar_name, $.sugar_dyn_atom],
    [$.sugar_name, $._term_atom],""", 1)

    old_decl_choice = "      choice(\n        $.def,"
    new_decl_choice = (
        "      choice(\n"
        "        $.encode_block,\n"
        "        $.enumerate_block,\n"
        "        $.structure_block,\n"
        "        $.recurse_block,\n"
        "        $.dynamize_block,\n"
        "        $.def,"
    )
    if old_decl_choice not in src:
        raise RuntimeError(f"Expected `declaration` choice block in {path}")
    src = src.replace(old_decl_choice, new_decl_choice, 1)

    # Bare selectors also occur in terms. Preserve upstream coercion prefixes
    # when ↑ or ↓ has an operand, and the existing empty-set token for ∅.
    src = src.replace("      $.empty_const,", "      $.empty_const,\n      $.sugar_axis_term,", 1)
    old_def = "    def: $ => prec.right(seq(\n      'def',"
    choices = ", ".join(repr(kw) for kw in ["def", *DEF_SUGAR_KEYWORDS])
    sugar_block_rules = (
        "    /* N custom indented blocks (`Kernel/Sugar.lean`). */\n"
        "    sugar_axis_term: _ => prec(-1, choice('↑', '↓', '─', '↻', '↺')),\n"
        "    sugar_variant: _ => choice('↑', '─', '↓', '↻', '∅', '↺', '→', '←'),\n"
        "    sugar_coupling_op: _ => choice('⇄', '⇅', '↔', '↕'),\n"
        "    sugar_name: $ => seq($.identifier, repeat(seq(optional('-'), $.identifier))),\n"
        # Keep reserved symbols local to axis positions. Lean diagnoses invalid ranks.
        "    _sugar_axis: $ => choice($.identifier, alias(/[λ∫]̄?/, $.identifier),\n"
        "      alias(/[∇Σ][₀-₉⁰¹²³⁴-⁹]*̄?/, $.identifier)),\n"
        "    sugar_enum_entry: $ => choice(\n"
        "      seq(field('variant_name', $.sugar_name), 'as', field('symbol', choice($.sugar_variant, $.identifier))),\n"
        "      field('symbol', $.sugar_variant),\n"
        "    ),\n"
        "    sugar_struct_field: $ => choice(\n"
        "      seq(field('field_name', $.sugar_name), 'as', choice(field('field_type', $._sugar_axis), field('pin', $.sugar_variant))),\n"
        "      field('field_type', $._sugar_axis),\n"
        "    ),\n"
        "    sugar_coupling: $ => seq(\n"
        "      field('left', $.identifier),\n"
        "      optional(seq(\n"
        "        field('op', $.sugar_coupling_op),\n"
        "        field('right', $.identifier),\n"
        "      )),\n"
        "    ),\n"
        "    sugar_signed_word: _ => token(/[↑↓][A-Za-z_][A-Za-z0-9_'!?.]*/),\n"
        "    sugar_bars: _ => token(/──+/),\n"
        "    sugar_dyn_atom: $ => choice('␣', $.sugar_signed_word, $.sugar_bars, $.sugar_variant,\n"
        "      field('state', choice($.identifier, alias($._sugar_identity, $.identifier)))),\n"
        "    sugar_dyn_init_tuple: $ => sep1($.sugar_dyn_atom, 'and'),\n"
        "    sugar_dyn_step_tuple: $ => seq($.sugar_dyn_atom, repeat(seq(optional('and'), $.sugar_dyn_atom))),\n"
        "    sugar_dyn_step_row: $ => seq(\n"
        "      sep1($.sugar_dyn_step_tuple, ','),\n"
        "      optional(seq('as', field('output', $.sugar_dyn_step_tuple))),\n"
        "    ),\n"
        "\n"
        # The right-aligned connectors have different indentation. Let them
        # delimit entries directly instead of pushing a new layout scope.
        "    sugar_bit: _ => choice('↑', '↓'),\n"
        "    sugar_byte: $ => seq(field('key', choice($.identifier, '␣')), 'as',\n"
        "      ...Array(8).fill($.sugar_bit)),\n"
        "    encode_block: $ => seq('encode', field('name', $.identifier),\n"
        "      'as', field('alias', $.identifier), 'with', $.sugar_byte,\n"
        "      repeat(seq('or', $.sugar_byte)), 'and', $.sugar_byte),\n"
        "    enumerate_block: $ => seq(\n"
        "      'enumerate', field('name', $.identifier),\n"
        "      optional(seq('as', field('alias', $._sugar_axis))),\n"
        "      choice(\n"
        "        seq(':', $._indent, sep1($.sugar_enum_entry, $._newline), $._dedent),\n"
        "        seq('with', $.sugar_enum_entry, repeat1(seq('or', $.sugar_enum_entry))),\n"
        "      ),\n"
        "    ),\n"
        "    structure_block: $ => prec.dynamic(2, seq(\n"
        "      'structure', field('name', $.identifier),\n"
        "      optional(seq('as', field('alias', $._sugar_axis))),\n"
        "      choice(\n"
        "        seq(':', $._indent, $.sugar_struct_field,\n"
        "            repeat(seq(choice('and', seq($._newline, optional('and'))), $.sugar_struct_field)),\n"
        "            $._dedent),\n"
        "        seq(':', $.sugar_struct_field, repeat1(seq('and', $.sugar_struct_field))),\n"
        "        seq('with', $.sugar_struct_field, repeat(seq('and', $.sugar_struct_field))),\n"
        "      ),\n"
        "    )),\n"
        "    recurse_block: $ => seq(\n"
        "      'recurse',\n"
        "      field('name', $.identifier),\n"
        "      optional(seq('as', field('alias', $.identifier))),\n"
        "      ':',\n"
        "      $._indent,\n"
        "      sep1($.sugar_coupling, $._newline),\n"
        "      $._dedent,\n"
        "    ),\n"
        "\n"
        "    dynamize_block: $ => seq(\n"
        "      'dynamize',\n"
        "      field('target', $.identifier),\n"
        "      choice(\n"
        "        seq('with', $.sugar_dyn_init_tuple,\n"
        "            repeat(seq(',', optional(seq('and', 'with')), $.sugar_dyn_init_tuple)),\n"
        "            optional(seq('as', $.sugar_dyn_atom)),\n"
        "            ':', optional(seq($._indent, sep1($.sugar_dyn_step_row, $._newline), $._dedent))),\n"
        "        seq(optional(seq('as', field('alias', $._sugar_axis))), optional(':'),\n"
        "            $._indent, 'loop', choice(\n"
        "              seq($.sugar_enum_entry, repeat(seq($._newline, 'then', $.sugar_enum_entry)),\n"
        "                  $._newline, 'loop', $.sugar_enum_entry),\n"
        "              seq($.sugar_dyn_step_row, repeat(seq($._newline, 'then', $.sugar_dyn_step_row)),\n"
        "                  $._newline, 'loop', $.sugar_dyn_step_row)), $._dedent),\n"
        "        seq(optional(seq('as', field('alias', $._sugar_axis))), optional(':'),\n"
        "            $._indent, 'with', $.sugar_dyn_step_row,\n"
        "            optional(choice(repeat1(seq($._newline, 'with', $.sugar_dyn_step_row)),\n"
        "                   seq(repeat(seq($._newline, 'then', $.sugar_dyn_step_row)),\n"
        # A right-aligned "and" starts one column farther in than "then".
        # Require a line break so it cannot be mistaken for a tuple conjunction.
        "                       choice($._newline, token(prec(1, /\\r?\\n[ \\t]+/))),\n"
        "                       'and', $.sugar_dyn_step_row))), $._dedent),\n"
        "      ),\n"
        "    ),\n"
        "\n"
    )
    new_def = f"{sugar_block_rules}    def: $ => prec.right(seq(\n      choice({choices}),"
    if old_def not in src:
        raise RuntimeError(f"Expected `def` rule header in {path}")
    src = src.replace(old_def, new_def, 1)

    path.write_text(src, encoding="utf-8")


def patch_scanner_c(repo_dir: pathlib.Path) -> None:
    path = repo_dir / "src" / "scanner.c"
    src = path.read_text(encoding="utf-8")
    old_prefix = "tree_sitter_lean_external_scanner_"
    new_prefix = "tree_sitter_lean_n_external_scanner_"
    count = src.count(old_prefix)
    if count < 5:
        raise RuntimeError(
            f"Expected at least 5 `{old_prefix}` occurrences in {path}, found {count}"
        )
    # Keep macrons and superscript digits inside identifiers, including
    # qualified references like ℤ².mk. Neither can start an identifier.
    rest = "|| is_letter_like(c) || is_subscript_alnum(c);"
    if src.count(rest) != 1:
        raise RuntimeError(f"Expected identifier continuation rule in {path}")
    src = src.replace(rest, """|| c == 0x0304
      || c == 0x00b9 || c == 0x00b2 || c == 0x00b3
      || c == 0x2070 || (0x2074 <= c && c <= 0x2079)
      """ + rest)
    # A step tuple allows adjacent atoms. Never split 10 into two identities.
    src = src.replace("  SCANNED_IDENT,", "  SCANNED_IDENT,\n  SUGAR_IDENTITY,", 1)
    dispatch = "  if (valid_symbols[SCANNED_IDENT]\n"
    src = src.replace(dispatch, """  if (valid_symbols[SUGAR_IDENTITY] &&
      (lexer->lookahead == '0' || lexer->lookahead == '1')) {
    bool unit = lexer->lookahead == '1';
    advance(lexer);
    if (unit && lexer->lookahead == 0x0304) advance(lexer);
    if (is_id_rest(lexer->lookahead)) return false;
    lexer->mark_end(lexer);
    lexer->result_symbol = SUGAR_IDENTITY;
    return true;
  }

""" + dispatch, 1)
    src = src.replace(old_prefix, new_prefix)
    path.write_text(src, encoding="utf-8")


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit("Usage: patch_grammar.py <tree-sitter-lean-repo-dir>")
    repo_dir = pathlib.Path(sys.argv[1]).resolve()
    patch_grammar_js(repo_dir)
    patch_scanner_c(repo_dir)
    print(
        f"Patched {repo_dir} for grammar `lean_n` with encode/enumerate/structure/recurse/dynamize + "
        f"def-like keywords: {', '.join(DEF_SUGAR_KEYWORDS)}"
    )


if __name__ == "__main__":
    main()
