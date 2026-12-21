; Tree-sitter highlighting used before (or without) Lean LSP semantic tokens.
; Keep generic captures before specific ones: for identical ranges, Zed gives
; later captures precedence.

; Comments.
(line_comment) @comment
(block_comment) @comment
(doc_comment) @comment.doc
(module_doc_comment) @comment.doc

; Literals.
(num_lit) @number
(scientific_lit) @number.float
(char_lit) @string @character
(str_lit) @string
(raw_string) @string.special
(interpolated_str) @string
(escape_sequence) @string.escape

; The grammar groups propositions and Boolean constructors in the same nodes.
([(true_const) (false_const)] @boolean
  (#any-of? @boolean "true" "false"))
([(true_const) (false_const)] @type.builtin
  (#any-of? @type.builtin "True" "False"))
[(type_const) (sort_const) (prop_const)] @type.builtin
[(top_const) (bot_const) (empty_const)] @constant.builtin
(sorry) @keyword

; Default identifier styling. More specific captures below override this.
(identifier) @variable

; Name literals contain identifiers, which need a more specific capture.
(name_lit name: (identifier) @string.special.symbol)

; Holes and metavariables.
[(hole) (synth_hole) (goal_const) (cdot)] @variable.special
(named_hole (identifier) @variable.special)

; Binder names.
(binders (identifier) @variable.parameter)
(tuple_binder (identifier) @variable.parameter)
(anon_ctor_binder (identifier) @variable.parameter)
(explicit_binder name: (identifier) @variable.parameter)
(implicit_binder name: (identifier) @variable.parameter)
(strict_implicit_binder name: (identifier) @variable.parameter)
(instance_binder name: (identifier) @variable.parameter)
(paren arg_name: (identifier) @variable.parameter)
(tactic_case arg: (identifier) @variable.parameter)

; Definition styles fall back to variable in themes without a separate style.
(let name: (identifier) @variable.definition)
(have name: (identifier) @variable.definition)
(suffices name: (identifier) @variable.definition)
(by_cases name: (identifier) @variable.definition)
(if_then_else hyp: (identifier) @variable.definition)

; Declaration names.
(def name: (identifier) @function)
(def "type" name: (identifier) @type)
(encode_block name: (identifier) @type)
(enumerate_block name: (identifier) @type)
(sugar_name) @function
(sugar_name (identifier) @function)
(structure_block name: (identifier) @type)
(sugar_struct_field field_type: (identifier) @type)
(recurse_block name: (identifier) @type)
(sugar_coupling left: (identifier) @type)
(sugar_coupling right: (identifier) @type)
(dynamize_block target: (identifier) @type)
(theorem name: (identifier) @function)
(abbrev name: (identifier) @function)
(opaque name: (identifier) @function)
(constant name: (identifier) @function)
(axiom name: (identifier) @function)
(instance name: (identifier) @function)
(where_aux_def name: (identifier) @function)
(initialize name: (identifier) @function)
(alias_cmd name: (identifier) @function)

(structure name: (identifier) @type)
(inductive name: (identifier) @type)

(ctor name: (identifier) @constructor)
(ctor_alt name: (identifier) @constructor)
(field name: (identifier) @property)

; Namespaces and modules use optional theme-specific captures with standard
; fallbacks, resolved from right to left by Zed.
(namespace name: (identifier) @type @namespace)
(section name: (identifier) @type @namespace)
(end name: (identifier) @type @namespace)
(universe name: (identifier) @type.parameter)

(import name: (identifier) @type @module)
(open namespace: (identifier) @type @module)
(open only: (identifier) @function)
(open scoped: (identifier) @type @module)
(export namespace: (identifier) @type @module)
(export only: (identifier) @function)

; Attributes, projections, and calls.
(attributes name: (identifier) @attribute)
(proj field: (identifier) @property)
(app fn: (identifier) @function.call)

; A bare tactic is an invocation even when it has no arguments.
(by (identifier) @function.call)
(tactic_case body: (identifier) @function.call)
(tactic_case name: (identifier) @label)

; These do statements are identifiers in the static grammar. Restrict the
; textual fallback to statement positions, leaving ordinary names untouched.
((do_block (identifier) @keyword)
  (#any-of? @keyword "return" "break" "continue"))
((do_block (app fn: (identifier) @keyword))
  (#eq? @keyword "return"))

; Module system.
[
  (moduleTk)
  (prelude)
  (public)
  (meta)
  (all)
  (public_section)
  "import"
] @keyword.import

; Declarations and namespace commands.
[
  "namespace" "section" "end"
  "def" "theorem" "lemma" "example" "abbrev" "instance" "axiom"
  "opaque" "constant" "structure" "inductive" "class"
  "variable" "universe" "universes" "open" "export" "extends"
  "deriving" "where" "initialize" "builtin_initialize" "alias"
] @keyword

; N custom declaration sugar (`Kernel/Sugar.lean`).
; Add new `def`-like declaration keywords here, in `outline.scm`, and in
; `Kernel/Zed/grammar/patch_grammar.py` (then re-run `scripts/build-grammar-repo.sh`).
[
  "encode"
  "enumerate"
  "recurse"
  "dynamize"
  "type"
  "function"
] @keyword
(encode_block "as" @keyword)
(enumerate_block "as" @keyword)
(sugar_enum_entry "as" @keyword)
(structure_block "as" @keyword)
(sugar_struct_field "as" @keyword)
(recurse_block "as" @keyword)
(dynamize_block "as" @keyword)
(sugar_dyn_init_tuple "and" @keyword)
(sugar_dyn_step_tuple "and" @keyword)
(sugar_dyn_step_row "as" @keyword)

; Declaration modifiers.
[
  "noncomputable" "partial" "nonrec" "private" "protected" "unsafe"
  "mut" "scoped" "local" "rec"
] @keyword.modifier

; Commands and directives.
[
  "#check" "#check_failure" "#eval" "#exit" "#print"
  "#print_axioms" "#reduce" "#synth" "#version"
  "syntax" "macro" "macro_rules" "elab_rules" "declare_syntax_cat"
  "notation" "prefix" "postfix" "infix" "infixl" "infixr"
  "attribute" "set_option" "register_option" "register_builtin_option"
  "register_error_explanation"
] @keyword.directive

; Term and tactic keywords.
[
  "fun" "λ"
] @keyword.function

[
  "let" "letI" "have" "haveI" "show" "from" "suffices" "obtain"
  "by" "do" "for" "in"
  "case" "cases" "induction" "generalizing" "using" "by_cases"
] @keyword

[
  "if" "then" "else" "match" "with"
] @keyword.conditional
(encode_block ["with" "or" "and"] @keyword)
(enumerate_block ["with" "or" "and"] @keyword)
(structure_block ["with" "and"] @keyword)
(dynamize_block ["with" "loop" "then" "and"] @keyword)

[
  "forall" "exists" "∀" "∃" "Π" "Σ" "Σ'"
] @keyword.operator

; Operators. Capturing the grammar's op fields covers the complete operator
; vocabulary, including Mathlib operators, without duplicating that list here.
(binary_op op: _ @operator)
(unary_op op: _ @operator)
(postfix_op op: _ @operator)

; Operators used outside binary/unary/postfix expression nodes.
[
  ":=" ":" "=>" "↦" "←" "<-" "@"
] @operator

; Keep N symbolic variant constructors, shorthand symbols, and coupling operators
; after `@operator` and `@type` so later captures win in Zed:
; - Variant glyphs all render identically in `@constant`
;   (warm gold `#dfc184` in Zed One Dark — overriding `@operator` on `←`).
; - Shorthand symbols (`θ`, `ε`, `ℙ`, `γ₂²`, `𝕌` and header aliases) render consistently
;   in `@property` (red `#d07277` in Zed One Dark), both in headers and in bodies/terms.
; - Coupling operators (`⇄`, `⇅`, `↔`, `↕`) render in `@operator` (cyan `#6eb4bf`).
[(sugar_variant) (sugar_axis_term) (empty_const)] @constant
(sugar_variant "←" @constant)
(sugar_enum_entry symbol: (identifier) @constant)
(sugar_coupling_op
  ["⇄" "⇅" "↔" "↕"] @operator)
(encode_block alias: (identifier) @property)
(enumerate_block alias: (identifier) @property)
(structure_block alias: (identifier) @property)
(recurse_block alias: (identifier) @property)
(dynamize_block alias: (identifier) @property)
((identifier) @property
  (#any-of? @property "θ" "ε" "μ" "λ" "ℛ" "σ" "ℙ" "ℰ" "ℬ" "𝔼" "𝔹" "𝕌"))

; Keep ranked references the same color as their declarations.
((identifier) @property
  (#match? @property "([₁-₉][₀-₉]*|[¹²³⁴-⁹][⁰¹²³⁴-⁹]*)$"))

; Both a row alias and a reference to it are state values.
(sugar_dyn_atom state: (identifier) @constant)

; Punctuation and delimiters.
[
  "," ";" "|" "."
] @punctuation.delimiter

[
  "(" ")" "{" "}" "[" "]"
  "⟨" "⟩" "⦃" "⦄" "{{" "}}" "⟪" "⟫"
  "⌈" "⌉" "⌊" "⌋" "⟦" "⟧" "‹" "›"
] @punctuation.bracket

"@[" @attribute
"#[" @punctuation.bracket
"..." @punctuation.special

; Quotation and interpolation introducers that are anonymous grammar tokens.
[
  "`" "``" "'" "''" "\"" "s!\"" "m!\""
] @string

(sugar_byte "as" @keyword)
(sugar_byte key: (_) @constant)
(sugar_byte "␣" @constant)
(sugar_bit) @constant
(sugar_dyn_atom "␣" @constant)
[(sugar_signed_word) (sugar_bars)] @constant
(sugar_dyn_step_tuple "and" @keyword)
(sugar_dyn_init_tuple "and" @keyword)
