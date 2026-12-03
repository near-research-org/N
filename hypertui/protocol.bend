import Base
import ../kernel/rationals.bend as B
import ezjson@1.4.0.0/main.bend as Json
import ezjson@1.4.0.0/src/value.bend as JVal
import bend-net-url@0.4.0.0/url.bend as Url

# ============================================================================
# Theory of N — HyperTUI One-Tool v1 Wire Protocol & Modernized Router
# (`hypertui/protocol.bend`)
#
# Built directly on Bend 2 (`Base`), exact rationals (`../kernel/rationals.bend`),
# `ezjson@1.4.0.0`, and `bend-net-url@0.4.0.0`:
#   ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, mandatory
#   termination.
#
# Conforms 100% to the live `hypertui-mcp/main.swift` one-tool v1 wire protocol:
#   1. Page JSON (`application/vnd.hypertui+json`):
#        {"version": 1, "markdown": "...", "content": [...], "controls": [...]}
#      - `content` contains ONLY `{"type":"text","text":...}` and
#        `{"type":"image","mimeType":"image/png"|"image/jpeg"|"image/webp","data":"<base64>"}`
#        (NEVER `image/svg+xml`).
#      - `controls` has at most 32 entries; every control has a unique
#        1..40 ASCII `[A-Za-z0-9_]` name (NEVER `"go"`), `kind` in
#        `"query" | "mutation"`, `description`, full same-origin `href`
#        (`origin ++ path`), and flat `inputSchema` with ONLY
#        `type: "object"`, `properties` (`string|number|integer|boolean|null`,
#        `description`, optional nonempty `enum`), `required`, and
#        `additionalProperties: false`.
#   2. Mutation POST replies: `{"redirect": "<origin><path>"}` (same origin).
#   3. Fail-closed argument validation (`validate_action_args` for JSON POST
#      bodies, `validate_query_args` for decoded query-string maps, and
#      `validate_control_args` dispatching by `ControlKind`).
#   4. Expanded 16-route ADT covering all modernized Theory of N worlds
#      (`/`, `/home`, `/foundation`, `/scales`, `/atlas`, `/module`,
#      `/connections`, `/prover`, `/physics`, `/spin`, `/spacetime`, `/graph`,
#      `/category`, `/ledger`, `/action/<world>/<name>`, `/cmd`, unknown).
#   5. Vim CLI/MCP command & flag parsers (`parse_vim_cmd`, `parse_vim_flags`),
#      Vim text renderer (`render_vim_text`), and live one-tool MCP descriptor.
#   6. Kernel-verified zero-axiom proofs covering wire JSON, identifier &
#      `"go"` rejection, `<= 32` control bound, SVG rejection, arg validation,
#      and all routes.
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Strict-Language Lazy Control Combinators
# ----------------------------------------------------------------------------

def when_bool(-A: Type, cond: Bool, on_true: Unit -> A, on_false: Unit -> A) -> A:
  match cond:
    case True{}:
      on_true(Unit{})
    case False{}:
      on_false(Unit{})

def when_maybe(-A: Data, -B: Type, mb: Maybe<&2, A>, on_none: Unit -> B, on_some: A -> B) -> B:
  match mb:
    case None{}:
      on_none(Unit{})
    case Some{x}:
      on_some(x)

def when_result(-E: Data, -A: Data, -B: Type, r: Result<&2, &2, E, A>, on_fail: E -> B, on_done: A -> B) -> B:
  match r:
    case Fail{e}:
      on_fail(e)
    case Done{x}:
      on_done(x)

def with_pair(-A: Type, -B: Type, -C: Type, pr: A & B, f: A -> B -> C) -> C:
  (x, y) = pr
  f(x, y)

# ----------------------------------------------------------------------------
# 1. HyperTUI v1 Protocol Constants & Core Data Types
# ----------------------------------------------------------------------------

def hypertui_media_type() -> String:
  "application/vnd.hypertui+json"

def hypertui_protocol_version() -> U32:
  1

def hypertui_max_controls() -> Nat:
  32n

type ControlKind is Data:
  KindQuery{}
  KindMutation{}

def control_kind_str(k: ControlKind) -> String:
  match k:
    case KindQuery{}:
      "query"
    case KindMutation{}:
      "mutation"

type ContentBlock is Data:
  TextBlock{text: String}
  ImageBlock{mime: String, data_b64: String}

type FieldSchema is Data:
  FieldSchema{
    name: String,
    typ: String,
    desc: String,
    required: Bool,
    enum_vals: List<&2, String>
  }

def field_spec(name: String, typ: String, desc: String, required: Bool) -> FieldSchema:
  FieldSchema{name, typ, desc, required, Nil{}}

def field_enum(
  name: String,
  typ: String,
  desc: String,
  required: Bool,
  enum_vals: List<&2, String>
) -> FieldSchema:
  FieldSchema{name, typ, desc, required, enum_vals}

type ControlSpec is Data:
  ControlSpec{
    name: String,
    kind: ControlKind,
    desc: String,
    path: String,
    fields: List<&2, FieldSchema>
  }

def query_control(
  name: String,
  desc: String,
  path: String,
  fields: List<&2, FieldSchema>
) -> ControlSpec:
  ControlSpec{name, KindQuery{}, desc, path, fields}

def mutation_control(
  name: String,
  desc: String,
  path: String,
  fields: List<&2, FieldSchema>
) -> ControlSpec:
  ControlSpec{name, KindMutation{}, desc, path, fields}

type Page is Data:
  Page{
    path: String,
    title: String,
    markdown: String,
    content: List<&2, ContentBlock>,
    controls: List<&2, ControlSpec>
  }

def blocks_to_markdown.go(bs: List<&2, ContentBlock>, +acc: String) -> String:
  match bs:
    case Nil{}:
      acc
    case Con{TextBlock{+t}, rest}:
      +next = when_bool(String, String.is_empty(acc), _u => t, _u => acc ++ "\n\n" ++ t)
      blocks_to_markdown.go(rest, next)
    case Con{ImageBlock{_, _}, rest}:
      blocks_to_markdown.go(rest, acc)

def blocks_to_markdown(bs: List<&2, ContentBlock>) -> String:
  blocks_to_markdown.go(bs, "")

def page_effective_markdown(p: Page) -> String:
  Page{_, _, +markdown, content, _} = p
  when_bool(String, String.is_empty(markdown),
    _u => blocks_to_markdown(content),
    _u => markdown)

def page_effective_content.go(markdown: String, content: List<&2, ContentBlock>) -> List<&2, ContentBlock>:
  match content:
    case Nil{}:
      [TextBlock{markdown}]
    case Con{h, t}:
      Con{h, t}

def page_effective_content(p: Page) -> List<&2, ContentBlock>:
  Page{_, _, markdown, content, _} = p
  page_effective_content.go(markdown, content)

def mk_page(
  path: String,
  title: String,
  +markdown: String,
  controls: List<&2, ControlSpec>
) -> Page:
  Page{path, title, markdown, [TextBlock{markdown}], controls}

def mk_rich_page(
  path: String,
  title: String,
  +content: List<&2, ContentBlock>,
  controls: List<&2, ControlSpec>
) -> Page:
  Page{path, title, blocks_to_markdown(content), content, controls}

type ActionReply is Data:
  RedirectTo{path: String}
  ActionError{message: String}

type Route is Data:
  RouteHome{}
  RouteFoundation{}
  RouteScales{}
  RouteAtlas{}
  RouteModule{}
  RouteConnections{}
  RouteProver{}
  RoutePhysics{}
  RouteSpin{}
  RouteSpacetime{}
  RouteGraph{}
  RouteCategory{}
  RouteLedger{}
  RouteAction{world: String, action: String}
  RouteCmd{}
  RouteUnknown{raw: String}

type VimCmd is Data:
  CmdOpen{uri: String}
  CmdAction{name: String, args: List<&2, String>}
  CmdEmpty{}

# ----------------------------------------------------------------------------
# 2. Protocol Predicates (Identifiers, Scalar Types, Base64, MIME, Same-Origin)
# ----------------------------------------------------------------------------

def is_ident_char(+c: U32) -> Bool:
  Bool.or(
    Bool.and(U32.is_ge(c, 97), U32.is_le(c, 122)),
    Bool.or(
      Bool.and(U32.is_ge(c, 65), U32.is_le(c, 90)),
      Bool.or(
        Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57)),
        U32.is_eq(c, 95))))

def is_ident_chars(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, +rest}:
      when_bool(Bool, is_ident_char(c), _u => is_ident_chars(rest), _u => False{})

# Matches `hypertui-mcp/main.swift` `validIdentifier`: 1..40 ASCII `[A-Za-z0-9_]`.
def valid_identifier(+s: String) -> Bool:
  Bool.and(
    Bool.not(String.is_empty(s)),
    Bool.and(Nat.is_le(String.length(s), 40n), is_ident_chars(s)))

def is_identifier(+s: String) -> Bool:
  valid_identifier(s)

# Matches `hypertui-mcp/main.swift`: valid identifier AND strictly NOT `"go"`.
def valid_control_name(+s: String) -> Bool:
  Bool.and(valid_identifier(s), Bool.not(String.eq(s, "go")))

def is_control_kind(+s: String) -> Bool:
  Bool.or(String.eq(s, "query"), String.eq(s, "mutation"))

# HyperTUI v1 flat-object scalar types (matches `main.swift` `scalarTypes`).
def is_scalar_type(+name: String) -> Bool:
  Bool.or(String.eq(name, "string"),
    Bool.or(String.eq(name, "number"),
      Bool.or(String.eq(name, "integer"),
        Bool.or(String.eq(name, "boolean"), String.eq(name, "null")))))

# Matches `hypertui-mcp/main.swift`: ONLY PNG, JPEG, WebP (NEVER `image/svg+xml`).
def is_allowed_image_mime(+mime: String) -> Bool:
  Bool.or(String.eq(mime, "image/png"),
    Bool.or(String.eq(mime, "image/jpeg"), String.eq(mime, "image/webp")))

def is_b64_data_char(+c: U32) -> Bool:
  Bool.or(
    Bool.and(U32.is_ge(c, 65), U32.is_le(c, 90)),
    Bool.or(
      Bool.and(U32.is_ge(c, 97), U32.is_le(c, 122)),
      Bool.or(
        Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57)),
        Bool.or(U32.is_eq(c, 43), U32.is_eq(c, 47)))))

type B64St is Data:
  B64Body{}
  B64Pad1{}
  B64Pad2{}
  B64Bad{}

def b64_step.go(st: B64St, +c: U32, +rem: U32) -> B64St:
  match st:
    case B64Body{}:
      when_bool(B64St, is_b64_data_char(c),
        _u => B64Body{},
        _u => when_bool(B64St, Bool.and(U32.is_eq(c, 61), Bool.or(U32.is_eq(rem, 2), U32.is_eq(rem, 3))),
          _u2 => B64Pad1{},
          _u2 => B64Bad{}))
    case B64Pad1{}:
      when_bool(B64St, Bool.and(U32.is_eq(c, 61), U32.is_eq(rem, 3)),
        _u => B64Pad2{},
        _u => B64Bad{})
    case B64Pad2{}:
      B64Bad{}
    case B64Bad{}:
      B64Bad{}

def b64_step(st: B64St, +c: U32, +idx: U32) -> B64St:
  b64_step.go(st, c, U32.mod(idx, 4))

def b64_finish(st: B64St, +len: U32) -> Bool:
  match st:
    case B64Bad{}:
      False{}
    case _:
      Bool.and(U32.is_gt(len, 0), U32.is_eq(U32.mod(len, 4), 0))

def is_valid_base64.go(s: String, st: B64St, +len: U32) -> Bool:
  match s:
    case SNil{}:
      b64_finish(st, len)
    case SCon{Chr{c}, rest}:
      is_valid_base64.go(rest, b64_step(st, c, len), U32.add(len, 1))

def is_valid_base64(s: String) -> Bool:
  is_valid_base64.go(s, B64Body{}, 0)

def is_ascii_digit(+c: U32) -> Bool:
  Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57))

def is_digits_nonempty.go(s: String, has_digit: Bool) -> Bool:
  match s:
    case SNil{}:
      has_digit
    case SCon{Chr{c}, +rest}:
      when_bool(Bool, is_ascii_digit(c), _u => is_digits_nonempty.go(rest, True{}), _u => False{})

# Matches exact base-10 integer lexemes (optional `-` + 1+ ASCII digits).
def is_int_lexeme(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{+c}, +rest}:
      when_bool(Bool, U32.is_eq(c, 45),
        _u => is_digits_nonempty.go(rest, False{}),
        _u => when_bool(Bool, is_ascii_digit(c),
          _u2 => is_digits_nonempty.go(rest, True{}),
          _u2 => False{}))

def is_json_number_str(s: String) -> Bool:
  when_maybe(JVal.Json, Bool, Json.parse(s),
    _u => False{},
    v => when_maybe(String, Bool, Json.as_num(v), _u2 => False{}, _n => True{}))

def is_clean_url_char(+c: U32) -> Bool:
  Bool.and(
    U32.is_ge(c, 33),
    Bool.and(
      Bool.not(U32.is_eq(c, 92)),
      Bool.and(
        Bool.not(U32.is_eq(c, 35)),
        Bool.not(U32.is_eq(c, 127)))))

def is_clean_url(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, +rest}:
      when_bool(Bool, is_clean_url_char(c), _u => is_clean_url(rest), _u => False{})

def is_control_path(+path: String) -> Bool:
  Bool.and(
    String.starts_with(path, "/"),
    Bool.and(Bool.not(String.starts_with(path, "//")), is_clean_url(path)))

def strip_origin_slash(+origin: String) -> String:
  when_bool(
    String,
    String.ends_with(origin, "/"),
    _u => String.reverse(String.drop(String.reverse(origin), 1n)),
    _u => origin)

def join_origin_path(+origin: String, +path: String) -> String:
  +base = strip_origin_slash(origin)
  when_bool(
    String,
    String.is_empty(path),
    _u => base ++ "/",
    _u => when_bool(
      String,
      String.starts_with(path, "/"),
      _u2 => base ++ path,
      _u2 => when_bool(
        String,
        Bool.or(String.starts_with(path, "http://"), String.starts_with(path, "https://")),
        _u3 => path,
        _u3 => base ++ "/" ++ path)))

def is_valid_port_str(+ps: String) -> Bool:
  when_maybe(U32, Bool, U32.read(ps),
    _u => False{},
    +p => Bool.and(U32.is_ge(p, 1), U32.is_le(p, 65535)))

def is_valid_abs_origin(a: Url.Abs) -> Bool:
  Url.Abs{+scheme, +host, +port, target} = a
  +port_ok = Bool.and(U32.is_ge(port, 1), U32.is_le(port, 65535))
  +path_ok = String.eq(target, "/")
  when_bool(Bool, Bool.and(port_ok, path_ok),
    _u => when_bool(Bool, String.eq(scheme, "https"),
      _u2 => Bool.not(String.is_empty(host)),
      _u2 => Bool.and(String.eq(scheme, "http"), String.eq(host, "127.0.0.1"))),
    _u => False{})

# Matches `hypertui-mcp/main.swift` `OriginPolicy`:
#   - `https://<host>[:<port>]` (no path/query/fragment/credentials)
#   - explicit loopback `http://127.0.0.1:<port>` (port 1..65535 required)
#   - loopback `http://[::1]` or `http://[::1]:<port>`
def is_valid_origin(+origin: String) -> Bool:
  +base = strip_origin_slash(origin)
  +low = String.to_lower(base)
  when_bool(Bool, Bool.and(Bool.not(String.is_empty(low)), is_clean_url(low)),
    _u => when_bool(Bool, String.eq(low, "http://[::1]"),
      _u2 => True{},
      _u2 => when_bool(Bool, String.starts_with(low, "http://[::1]:"),
        _u3 => is_valid_port_str(String.drop(low, 13n)),
        _u3 => when_bool(Bool, String.starts_with(low, "http://127.0.0.1:"),
          _u4 => is_valid_port_str(String.drop(low, 17n)),
          _u4 => when_bool(Bool, String.starts_with(low, "https://"),
            _u5 => when_maybe(Url.Abs, Bool, Url.absolute(low), _u6 => False{}, a => is_valid_abs_origin(a)),
            _u5 => False{})))),
    _u => False{})

def is_same_origin_suffix(+suffix: String) -> Bool:
  Bool.or(
    String.is_empty(suffix),
    Bool.or(
      Bool.and(String.starts_with(suffix, "/"), Bool.not(String.starts_with(suffix, "//"))),
      String.starts_with(suffix, "?")))

# Verifies `href` is a clean full URL sharing the exact same origin as `origin`
# (prevents cross-origin ports, `origin.evil.com`, or `origin@evil.com`).
def is_same_origin_url(+origin: String, +href: String) -> Bool:
  +base = strip_origin_slash(origin)
  when_bool(
    Bool,
    Bool.and(is_valid_origin(base), Bool.and(is_clean_url(href), String.starts_with(href, base))),
    _u => is_same_origin_suffix(String.drop(href, String.length(base))),
    _u => False{})

# ----------------------------------------------------------------------------
# 3. HyperTUI One-Tool v1 Wire JSON Encoding (`ezjson@1.4.0.0`)
# ----------------------------------------------------------------------------

def encode_content_block_json(blk: ContentBlock) -> JVal.Json:
  match blk:
    case TextBlock{text}:
      Json.obj([("type", Json.str("text")), ("text", Json.str(text))])
    case ImageBlock{mime, data_b64}:
      Json.obj([
        ("type", Json.str("image")),
        ("mimeType", Json.str(mime)),
        ("data", Json.str(data_b64))
      ])

def encode_content_blocks_json(bs: List<&2, ContentBlock>) -> List<&2, JVal.Json>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{encode_content_block_json(b), encode_content_blocks_json(rest)}

def encode_enum_val_json(+typ: String, +v: String) -> JVal.Json:
  when_bool(JVal.Json, String.eq(typ, "string"),
    _u => Json.str(v),
    _u => when_bool(JVal.Json, Bool.or(String.eq(typ, "number"), String.eq(typ, "integer")),
      _u2 => Json.num(v),
      _u2 => when_bool(JVal.Json, String.eq(typ, "boolean"),
        _u3 => Json.bool(String.eq(v, "true")),
        _u3 => when_bool(JVal.Json, String.eq(typ, "null"),
          _u4 => Json.null(),
          _u4 => Json.str(v)))))

def encode_enum_vals_json(+typ: String, vs: List<&2, String>) -> List<&2, JVal.Json>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      Con{encode_enum_val_json(typ, v), encode_enum_vals_json(typ, rest)}

def encode_field_schema_json.go(+typ: String, desc: String, enum_vals: List<&2, String>) -> JVal.Json:
  match enum_vals:
    case Nil{}:
      Json.obj([("type", Json.str(typ)), ("description", Json.str(desc))])
    case Con{h, t}:
      Json.obj([
        ("type", Json.str(typ)),
        ("description", Json.str(desc)),
        ("enum", Json.arr(encode_enum_vals_json(typ, Con{h, t})))
      ])

def encode_field_schema_json(f: FieldSchema) -> JVal.Json:
  FieldSchema{_, typ, desc, _, enum_vals} = f
  encode_field_schema_json.go(typ, desc, enum_vals)

def encode_field_props_json(fs: List<&2, FieldSchema>) -> List<&1, String & JVal.Json>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{FieldSchema{+name, typ, desc, req, evs}, rest}:
      Con{(name, encode_field_schema_json(FieldSchema{name, typ, desc, req, evs})), encode_field_props_json(rest)}

def encode_required_fields_json(fs: List<&2, FieldSchema>) -> List<&2, JVal.Json>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{FieldSchema{name, _, _, True{}, _}, rest}:
      Con{Json.str(name), encode_required_fields_json(rest)}
    case Con{FieldSchema{_, _, _, False{}, _}, rest}:
      encode_required_fields_json(rest)

def encode_input_schema_json(+fields: List<&2, FieldSchema>) -> JVal.Json:
  Json.obj([
    ("type", Json.str("object")),
    ("properties", Json.obj(encode_field_props_json(fields))),
    ("required", Json.arr(encode_required_fields_json(fields))),
    ("additionalProperties", Json.bool(False{}))
  ])

def encode_control_spec_json(+origin: String, ctrl: ControlSpec) -> JVal.Json:
  ControlSpec{name, kind, desc, path, fields} = ctrl
  Json.obj([
    ("name", Json.str(name)),
    ("kind", Json.str(control_kind_str(kind))),
    ("description", Json.str(desc)),
    ("href", Json.str(join_origin_path(origin, path))),
    ("inputSchema", encode_input_schema_json(fields))
  ])

def encode_controls_json(+origin: String, ctrls: List<&2, ControlSpec>) -> List<&2, JVal.Json>:
  match ctrls:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Con{encode_control_spec_json(origin, c), encode_controls_json(origin, rest)}

def page_to_json(+origin: String, +p: Page) -> JVal.Json:
  Page{_, _, _, _, controls} = p
  Json.obj([
    ("version", Json.num("1")),
    ("markdown", Json.str(page_effective_markdown(p))),
    ("content", Json.arr(encode_content_blocks_json(page_effective_content(p)))),
    ("controls", Json.arr(encode_controls_json(origin, controls)))
  ])

# Serializes a `Page` to exact `hypertui-mcp/main.swift` v1 wire JSON
# (`application/vnd.hypertui+json`) with full same-origin control `href`s.
def encode_page_json(+origin: String, p: Page) -> String:
  Json.print(page_to_json(origin, p))

# Serializes a mutation redirect reply to `{"redirect":"<origin><path>"}`.
def encode_redirect_json(+origin: String, +path: String) -> String:
  Json.print(Json.obj([("redirect", Json.str(join_origin_path(origin, path)))]))

# Serializes an error reply to `{"error":"..."}`.
def encode_error_json(msg: String) -> String:
  Json.print(Json.obj([("error", Json.str(msg))]))

# Serializes an `ActionReply` to its wire JSON string.
def encode_reply_json(+origin: String, reply: ActionReply) -> String:
  match reply:
    case RedirectTo{path}:
      encode_redirect_json(origin, path)
    case ActionError{message}:
      encode_error_json(message)

# ----------------------------------------------------------------------------
# 4. Fail-Closed Argument Validation (JSON POST Bodies & Query-String Maps)
# ----------------------------------------------------------------------------

def map_has_str(m: Map<&2, String>, key: String) -> Bool:
  with_pair(Map<&2, String>, Bool, Bool, Map.has(&2, String, m, key), _m => hit => hit)

def map_get_str(m: Map<&2, String>, key: String, fallback: String) -> String:
  with_pair(Map<&2, String>, String, String, Map.get(String, fallback, m, key), _m => v => v)

def str_in_list(xs: List<&2, String>, +target: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, +rest}:
      when_bool(Bool, String.eq(h, target), _u => True{}, _u => str_in_list(rest, target))

def valid_enum_entry(+typ: String, +v: String) -> Bool:
  when_bool(Bool, String.eq(typ, "string"),
    _u => True{},
    _u => when_bool(Bool, String.eq(typ, "integer"),
      _u2 => is_int_lexeme(v),
      _u2 => when_bool(Bool, String.eq(typ, "number"),
        _u3 => is_json_number_str(v),
        _u3 => when_bool(Bool, String.eq(typ, "boolean"),
          _u4 => Bool.or(String.eq(v, "true"), String.eq(v, "false")),
          _u4 => when_bool(Bool, String.eq(typ, "null"),
            _u5 => String.eq(v, "null"),
            _u5 => False{})))))

def valid_enum_entries(+typ: String, vs: List<&2, String>) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case Con{v, +rest}:
      when_bool(Bool, valid_enum_entry(typ, v), _u => valid_enum_entries(typ, rest), _u => False{})

def find_field_schema(fs: List<&2, FieldSchema>, +key: String) -> Maybe<&2, FieldSchema>:
  match fs:
    case Nil{}:
      None{}
    case Con{FieldSchema{+name, +typ, +desc, +req, +evs}, +rest}:
      when_bool(
        Maybe<&2, FieldSchema>,
        String.eq(name, key),
        _u => Some{FieldSchema{name, typ, desc, req, evs}},
        _u => find_field_schema(rest, key))

# Fail-closed check of `ControlSpec.fields`: every field must have a valid
# unique identifier name, a supported HyperTUI v1 scalar type, and valid enum entries.
def check_spec_fields(fs: List<&2, FieldSchema>, +seen: Map<&2, String>) -> Result<&2, &2, String, Unit>:
  match fs:
    case Nil{}:
      Done{Unit{}}
    case Con{FieldSchema{+name, +typ, _, _, +evs}, +rest}:
      when_bool(
        Result<&2, &2, String, Unit>,
        Bool.not(valid_identifier(name)),
        _u => Fail{"invalid schema field name: " ++ name},
        _u => when_bool(
          Result<&2, &2, String, Unit>,
          map_has_str(seen, name),
          _u2 => Fail{"duplicate schema field: " ++ name},
          _u2 => when_bool(
            Result<&2, &2, String, Unit>,
            is_scalar_type(typ),
            _u3 => when_bool(
              Result<&2, &2, String, Unit>,
              valid_enum_entries(typ, evs),
              _u4 => check_spec_fields(rest, Map.set(&2, String, seen, name, typ)),
              _u4 => Fail{"invalid enum value for field '" ++ name ++ "'"}),
            _u3 => Fail{"unsupported schema type '" ++ typ ++ "' for field '" ++ name ++ "'"})))

def check_enum_membership(+key: String, evs: List<&2, String>, +sv: String) -> Result<&2, &2, String, String>:
  match evs:
    case Nil{}:
      Done{sv}
    case Con{h, t}:
      when_bool(
        Result<&2, &2, String, String>,
        str_in_list(Con{h, t}, sv),
        _u => Done{sv},
        _u => Fail{"field '" ++ key ++ "' is not in its enum"})

def coerce_scalar_str(+key: String, mb: Maybe<&2, String>) -> Result<&2, &2, String, String>:
  match mb:
    case Some{s}:
      Done{s}
    case None{}:
      Fail{"field '" ++ key ++ "' must be a string"}

def coerce_scalar_num(+key: String, mb: Maybe<&2, String>) -> Result<&2, &2, String, String>:
  match mb:
    case Some{raw}:
      Done{raw}
    case None{}:
      Fail{"field '" ++ key ++ "' must be a number"}

def coerce_scalar_int(+key: String, mb: Maybe<&2, String>) -> Result<&2, &2, String, String>:
  match mb:
    case Some{+raw}:
      when_bool(Result<&2, &2, String, String>, is_int_lexeme(raw),
        _u => Done{raw},
        _u => Fail{"field '" ++ key ++ "' must be an integer"})
    case None{}:
      Fail{"field '" ++ key ++ "' must be an integer"}

def coerce_scalar_bool(+key: String, mb: Maybe<&2, Bool>) -> Result<&2, &2, String, String>:
  match mb:
    case Some{True{}}:
      Done{"true"}
    case Some{False{}}:
      Done{"false"}
    case None{}:
      Fail{"field '" ++ key ++ "' must be a boolean"}

def coerce_scalar_null(+key: String, val: JVal.Json) -> Result<&2, &2, String, String>:
  match val:
    case JVal.JNull{}:
      Done{"null"}
    case _:
      Fail{"field '" ++ key ++ "' must be null"}

def validate_scalar_value(+key: String, +typ: String, +val: JVal.Json) -> Result<&2, &2, String, String>:
  when_bool(
    Result<&2, &2, String, String>,
    String.eq(typ, "string"),
    _u => coerce_scalar_str(key, Json.as_str(val)),
    _u => when_bool(
      Result<&2, &2, String, String>,
      String.eq(typ, "number"),
      _u2 => coerce_scalar_num(key, Json.as_num(val)),
      _u2 => when_bool(
        Result<&2, &2, String, String>,
        String.eq(typ, "integer"),
        _u3 => coerce_scalar_int(key, Json.as_num(val)),
        _u3 => when_bool(
          Result<&2, &2, String, String>,
          String.eq(typ, "boolean"),
          _u4 => coerce_scalar_bool(key, Json.as_bool(val)),
          _u4 => when_bool(
            Result<&2, &2, String, String>,
            String.eq(typ, "null"),
            _u5 => coerce_scalar_null(key, val),
            _u5 => Fail{"unsupported schema type '" ++ typ ++ "' for field '" ++ key ++ "'"})))))

def validate_query_scalar(+key: String, +typ: String, +raw: String) -> Result<&2, &2, String, String>:
  when_bool(
    Result<&2, &2, String, String>,
    String.eq(typ, "string"),
    _u => Done{raw},
    _u => when_bool(
      Result<&2, &2, String, String>,
      String.eq(typ, "integer"),
      _u2 => when_bool(Result<&2, &2, String, String>, is_int_lexeme(raw),
        _u3 => Done{raw},
        _u3 => Fail{"field '" ++ key ++ "' must be an integer"}),
      _u2 => when_bool(
        Result<&2, &2, String, String>,
        String.eq(typ, "number"),
        _u3 => when_bool(Result<&2, &2, String, String>, is_json_number_str(raw),
          _u4 => Done{raw},
          _u4 => Fail{"field '" ++ key ++ "' must be a number"}),
        _u3 => when_bool(
          Result<&2, &2, String, String>,
          String.eq(typ, "boolean"),
          _u4 => when_bool(Result<&2, &2, String, String>, Bool.or(String.eq(raw, "true"), String.eq(raw, "false")),
            _u5 => Done{raw},
            _u5 => Fail{"field '" ++ key ++ "' must be a boolean"}),
          _u4 => when_bool(
            Result<&2, &2, String, String>,
            String.eq(typ, "null"),
            _u5 => when_bool(Result<&2, &2, String, String>, String.eq(raw, "null"),
              _u6 => Done{"null"},
              _u6 => Fail{"field '" ++ key ++ "' must be null"}),
            _u5 => Fail{"unsupported schema type '" ++ typ ++ "' for field '" ++ key ++ "'"})))))

def validate_field_json_val(+key: String, f: FieldSchema, +val: JVal.Json) -> Result<&2, &2, String, String>:
  FieldSchema{_, typ, _, _, evs} = f
  when_result(
    String, String, Result<&2, &2, String, String>,
    validate_scalar_value(key, typ, val),
    err => Fail{err},
    sv => check_enum_membership(key, evs, sv))

def validate_field_query_val(+key: String, f: FieldSchema, +raw: String) -> Result<&2, &2, String, String>:
  FieldSchema{_, typ, _, _, evs} = f
  when_result(
    String, String, Result<&2, &2, String, String>,
    validate_query_scalar(key, typ, raw),
    err => Fail{err},
    sv => check_enum_membership(key, evs, sv))

def insert_validated_pair(
  +fields: List<&2, FieldSchema>,
  +key: String,
  +val: JVal.Json,
  +acc: Map<&2, String>
) -> Result<&2, &2, String, Map<&2, String>>:
  when_bool(
    Result<&2, &2, String, Map<&2, String>>,
    map_has_str(acc, key),
    _u => Fail{"duplicate field: " ++ key},
    _u => when_maybe(
      FieldSchema,
      Result<&2, &2, String, Map<&2, String>>,
      find_field_schema(fields, key),
      _u2 => Fail{"unknown field: " ++ key},
      f => when_result(
        String, String, Result<&2, &2, String, Map<&2, String>>,
        validate_field_json_val(key, f, val),
        err => Fail{err},
        sv => Done{Map.set(&2, String, acc, key, sv)})))

# Walks `ezjson` object pair chains (handling both `JPair` and zero-copy `JBind`).
def validate_obj_pairs(
  pairs: JVal.Json,
  +fields: List<&2, FieldSchema>,
  +acc: Map<&2, String>
) -> Result<&2, &2, String, Map<&2, String>>:
  match pairs:
    case JVal.JNil{}:
      Done{acc}
    case JVal.JPair{k, v, +rest}:
      when_result(
        String, Map<&2, String>, Result<&2, &2, String, Map<&2, String>>,
        insert_validated_pair(fields, k, v, acc),
        err => Fail{err},
        next => validate_obj_pairs(rest, fields, next))
    case JVal.JBind{src, +n, v, +rest}:
      k = JVal.span.str(src, n, U32.is_zero(n))
      when_result(
        String, Map<&2, String>, Result<&2, &2, String, Map<&2, String>>,
        insert_validated_pair(fields, k, v, acc),
        err => Fail{err},
        next => validate_obj_pairs(rest, fields, next))
    case _:
      Fail{"malformed JSON object representation"}

def insert_validated_query_pair(
  +fields: List<&2, FieldSchema>,
  +key: String,
  +raw: String,
  +acc: Map<&2, String>
) -> Result<&2, &2, String, Map<&2, String>>:
  when_maybe(
    FieldSchema,
    Result<&2, &2, String, Map<&2, String>>,
    find_field_schema(fields, key),
    _u => Fail{"unknown field: " ++ key},
    f => when_result(
      String, String, Result<&2, &2, String, Map<&2, String>>,
      validate_field_query_val(key, f, raw),
      err => Fail{err},
      sv => Done{Map.set(&2, String, acc, key, sv)}))

def validate_query_pairs(
  pairs: List<&2, Sigma<&2, &2, String, _ => String>>,
  +fields: List<&2, FieldSchema>,
  +acc: Map<&2, String>
) -> Result<&2, &2, String, Map<&2, String>>:
  match pairs:
    case Nil{}:
      Done{acc}
    case Con{(k, v), +rest}:
      when_result(
        String, Map<&2, String>, Result<&2, &2, String, Map<&2, String>>,
        insert_validated_query_pair(fields, k, v, acc),
        err => Fail{err},
        next => validate_query_pairs(rest, fields, next))

def check_required_present(
  fs: List<&2, FieldSchema>,
  +acc: Map<&2, String>
) -> Result<&2, &2, String, Map<&2, String>>:
  match fs:
    case Nil{}:
      Done{acc}
    case Con{FieldSchema{+name, _, _, True{}, _}, +rest}:
      when_bool(
        Result<&2, &2, String, Map<&2, String>>,
        map_has_str(acc, name),
        _u => check_required_present(rest, acc),
        _u => Fail{"missing required field: " ++ name})
    case Con{FieldSchema{_, _, _, False{}, _}, rest}:
      check_required_present(rest, acc)

def validate_parsed_body(
  +fields: List<&2, FieldSchema>,
  parsed: Maybe<&2, JVal.Json>
) -> Result<&2, &2, String, Map<&2, String>>:
  match parsed:
    case None{}:
      Fail{"invalid JSON body"}
    case Some{JVal.JObj{pairs}}:
      when_result(
        String, Map<&2, String>, Result<&2, &2, String, Map<&2, String>>,
        validate_obj_pairs(pairs, fields, Map.new(&2, String)),
        err => Fail{err},
        acc => check_required_present(fields, acc))
    case Some{_}:
      Fail{"action body must be a JSON object"}

# Fail-closed JSON POST argument validator: parses `body_json` via `Json.parse`,
# rejects malformed JSON, non-objects, duplicate keys, unknown additional
# properties, wrong scalar types (including `integer`), enum mismatches, and
# missing required fields.
def validate_action_args(
  spec: ControlSpec,
  +body_json: String
) -> Result<&2, &2, String, Map<&2, String>>:
  ControlSpec{_, _, _, _, +fields} = spec
  when_result(
    String, Unit, Result<&2, &2, String, Map<&2, String>>,
    check_spec_fields(fields, Map.new(&2, String)),
    err => Fail{err},
    _u => validate_parsed_body(fields, Json.parse(body_json)))

# Fail-closed query-string map argument validator: validates decoded
# `Map<&2, String>` (from `Http.query_params_map` or `parse_route_query`)
# against `spec.fields`.
def validate_query_args(
  spec: ControlSpec,
  qmap: Map<&2, String>
) -> Result<&2, &2, String, Map<&2, String>>:
  ControlSpec{_, _, _, _, +fields} = spec
  +pairs = Map.to_list(&2, String, qmap)
  when_result(
    String, Unit, Result<&2, &2, String, Map<&2, String>>,
    check_spec_fields(fields, Map.new(&2, String)),
    err => Fail{err},
    _u => when_result(
      String, Map<&2, String>, Result<&2, &2, String, Map<&2, String>>,
      validate_query_pairs(pairs, fields, Map.new(&2, String)),
      err2 => Fail{err2},
      acc => check_required_present(fields, acc)))

def validate_control_args.go(
  kind: ControlKind,
  spec: ControlSpec,
  +body_json: String,
  qmap: Map<&2, String>
) -> Result<&2, &2, String, Map<&2, String>>:
  match kind:
    case KindQuery{}:
      validate_query_args(spec, qmap)
    case KindMutation{}:
      validate_action_args(spec, body_json)

# Unified control argument validator dispatching by `ControlKind`:
#   - `KindQuery{}`    -> validates `qmap`
#   - `KindMutation{}` -> validates `body_json`
def validate_control_args(
  +spec: ControlSpec,
  +body_json: String,
  qmap: Map<&2, String>
) -> Result<&2, &2, String, Map<&2, String>>:
  ControlSpec{_, kind, _, _, _} = spec
  validate_control_args.go(kind, spec, body_json, qmap)

# ----------------------------------------------------------------------------
# 5. HyperTUI One-Tool v1 Control, Page & Wire JSON Validators (Fail-Closed)
# ----------------------------------------------------------------------------

def validate_content_block(blk: ContentBlock) -> Bool:
  match blk:
    case TextBlock{_}:
      True{}
    case ImageBlock{mime, data_b64}:
      Bool.and(is_allowed_image_mime(mime), is_valid_base64(data_b64))

def validate_content_blocks(bs: List<&2, ContentBlock>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, +rest}:
      when_bool(Bool, validate_content_block(b), _u => validate_content_blocks(rest), _u => False{})

def validate_field_list(fs: List<&2, FieldSchema>, +seen: Map<&2, String>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{FieldSchema{+name, +typ, _, _, evs}, +rest}:
      ok = Bool.and(
        valid_identifier(name),
        Bool.and(
          is_scalar_type(typ),
          Bool.and(
            valid_enum_entries(typ, evs),
            Bool.not(map_has_str(seen, name)))))
      when_bool(Bool, ok, _u => validate_field_list(rest, Map.set(&2, String, seen, name, "1")), _u => False{})

def validate_control_spec(ctrl: ControlSpec) -> Bool:
  ControlSpec{name, _, _, path, fields} = ctrl
  Bool.and(
    valid_control_name(name),
    Bool.and(is_control_path(path), validate_field_list(fields, Map.new(&2, String))))

def validate_control_list.go(cs: List<&2, ControlSpec>, +seen: Map<&2, String>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{ControlSpec{+name, kind, desc, path, fields}, +rest}:
      ok = Bool.and(
        Bool.not(map_has_str(seen, name)),
        validate_control_spec(ControlSpec{name, kind, desc, path, fields}))
      when_bool(Bool, ok, _u => validate_control_list.go(rest, Map.set(&2, String, seen, name, "1")), _u => False{})

# Enforces ALL `hypertui-mcp/main.swift` control-list invariants:
#   - at most 32 controls
#   - every control name is 1..40 `[A-Za-z0-9_]`, unique, and NOT `"go"`
#   - valid origin-form path and flat scalar field schemas
def validate_control_list(+cs: List<&2, ControlSpec>) -> Bool:
  Bool.and(
    Nat.is_le(List.length(&2, ControlSpec, cs), hypertui_max_controls()),
    validate_control_list.go(cs, Map.new(&2, String)))

def validate_page(+p: Page) -> Bool:
  Page{path, _, _, _, controls} = p
  Bool.and(
    is_control_path(path),
    Bool.and(
      validate_content_blocks(page_effective_content(p)),
      validate_control_list(controls)))

def json_is_str(v: JVal.Json) -> Bool:
  when_maybe(String, Bool, Json.as_str(v), _u => False{}, _s => True{})

def json_str_or(v: JVal.Json, fallback: String) -> String:
  Maybe.default(&2, String, Json.as_str(v), fallback)

def is_false_bool(b: Bool) -> Bool:
  match b:
    case False{}:
      True{}
    case True{}:
      False{}

def validate_wire_block(+item: JVal.Json) -> Bool:
  +kind = json_str_or(Json.get(item, "type"), "")
  when_bool(
    Bool,
    String.eq(kind, "text"),
    _u => json_is_str(Json.get(item, "text")),
    _u => when_bool(
      Bool,
      String.eq(kind, "image"),
      _u2 => Bool.and(
        is_allowed_image_mime(json_str_or(Json.get(item, "mimeType"), "")),
        when_maybe(String, Bool, Json.as_str(Json.get(item, "data")), _u3 => False{}, d => is_valid_base64(d))),
      _u2 => False{}))

def validate_wire_blocks(xs: List<&2, JVal.Json>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, +rest}:
      when_bool(Bool, validate_wire_block(x), _u => validate_wire_blocks(rest), _u => False{})

def wire_allowed_obj_keys(pairs: JVal.Json, +allowed: String) -> Bool:
  match pairs:
    case JVal.JNil{}:
      True{}
    case JVal.JPair{k, _, +rest}:
      when_bool(Bool, String.contains(allowed, "|" ++ k ++ "|"), _u => wire_allowed_obj_keys(rest, allowed), _u => False{})
    case JVal.JBind{src, +n, _, +rest}:
      k = JVal.span.str(src, n, U32.is_zero(n))
      when_bool(Bool, String.contains(allowed, "|" ++ k ++ "|"), _u => wire_allowed_obj_keys(rest, allowed), _u => False{})
    case _:
      False{}

def wire_allowed_fields(val: JVal.Json, +allowed: String) -> Bool:
  match val:
    case JVal.JObj{pairs}:
      wire_allowed_obj_keys(pairs, allowed)
    case _:
      False{}

def wire_all_scalar_items(xs: List<&2, JVal.Json>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, +rest}:
      ok = Bool.not(Bool.or(Json.is_obj(x), Json.is_arr(x)))
      when_bool(Bool, ok, _u => wire_all_scalar_items(rest), _u => False{})

def wire_enum_items(items: List<&2, JVal.Json>) -> Bool:
  match items:
    case Nil{}:
      False{}
    case Con{h, t}:
      wire_all_scalar_items(Con{h, t})

def wire_enum_nonempty_scalars(+ev: JVal.Json) -> Bool:
  when_bool(Bool, Json.is_arr(ev),
    _u => wire_enum_items(Json.items(ev)),
    _u => False{})

def wire_annotations(+sch: JVal.Json) -> Bool:
  Bool.and(
    Bool.or(Bool.not(Json.has(sch, "description")), json_is_str(Json.get(sch, "description"))),
    Bool.and(
      Bool.or(Bool.not(Json.has(sch, "title")), json_is_str(Json.get(sch, "title"))),
      Bool.or(Bool.not(Json.has(sch, "enum")), wire_enum_nonempty_scalars(Json.get(sch, "enum")))))

def validate_wire_scalar_schema(+sch: JVal.Json) -> Bool:
  Bool.and(
    Json.is_obj(sch),
    Bool.and(
      wire_annotations(sch),
      Bool.and(
        is_scalar_type(json_str_or(Json.get(sch, "type"), "")),
        wire_allowed_fields(sch, "|type||description||title||enum||default|"))))

def validate_wire_prop_pairs(pairs: JVal.Json) -> Bool:
  match pairs:
    case JVal.JNil{}:
      True{}
    case JVal.JPair{k, v, +rest}:
      ok = Bool.and(valid_identifier(k), validate_wire_scalar_schema(v))
      when_bool(Bool, ok, _u => validate_wire_prop_pairs(rest), _u => False{})
    case JVal.JBind{src, +n, v, +rest}:
      k = JVal.span.str(src, n, U32.is_zero(n))
      ok = Bool.and(valid_identifier(k), validate_wire_scalar_schema(v))
      when_bool(Bool, ok, _u => validate_wire_prop_pairs(rest), _u => False{})
    case _:
      False{}

def validate_wire_props(props: JVal.Json) -> Bool:
  match props:
    case JVal.JObj{pairs}:
      validate_wire_prop_pairs(pairs)
    case _:
      False{}

def validate_wire_required(xs: List<&2, JVal.Json>, +props: JVal.Json, +seen: Map<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{item, +rest}:
      when_maybe(
        String, Bool, Json.as_str(item),
        _u => False{},
        +name =>
          ok = Bool.and(Json.has(props, name), Bool.not(map_has_str(seen, name)))
          when_bool(Bool, ok, _u2 => validate_wire_required(rest, props, Map.set(&2, String, seen, name, "1")), _u2 => False{}))

def validate_wire_schema(+sch: JVal.Json) -> Bool:
  +props = Json.get(sch, "properties")
  +req_ok = when_bool(
    Bool,
    Json.has(sch, "required"),
    _u =>
      +req_val = Json.get(sch, "required")
      Bool.and(Json.is_arr(req_val), validate_wire_required(Json.items(req_val), props, Map.new(&2, String))),
    _u => True{})
  Bool.and(
    Json.is_obj(sch),
    Bool.and(
      wire_annotations(sch),
      Bool.and(
        String.eq(json_str_or(Json.get(sch, "type"), ""), "object"),
        Bool.and(
          validate_wire_props(props),
          Bool.and(
            when_maybe(Bool, Bool, Json.as_bool(Json.get(sch, "additionalProperties")), _u => False{}, b => is_false_bool(b)),
            Bool.and(
              wire_allowed_fields(sch, "|type||properties||required||additionalProperties||description||title||enum|"),
              req_ok))))))

def validate_wire_controls(+origin: String, xs: List<&2, JVal.Json>, +seen: Map<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+item, +rest}:
      +name = json_str_or(Json.get(item, "name"), "")
      ok = Bool.and(
        Json.is_obj(item),
        Bool.and(
          valid_control_name(name),
          Bool.and(
            Bool.not(map_has_str(seen, name)),
            Bool.and(
              is_control_kind(json_str_or(Json.get(item, "kind"), "")),
              Bool.and(
                json_is_str(Json.get(item, "description")),
                Bool.and(
                  is_same_origin_url(origin, json_str_or(Json.get(item, "href"), "")),
                  validate_wire_schema(Json.get(item, "inputSchema"))))))))
      when_bool(Bool, ok, _u => validate_wire_controls(origin, rest, Map.set(&2, String, seen, name, "1")), _u => False{})

def validate_wire_page_val(+origin: String, +val: JVal.Json) -> Bool:
  +ver_ok = when_maybe(String, Bool, Json.as_num(Json.get(val, "version")), _u => False{}, n => String.eq(n, "1"))
  +md_ok = json_is_str(Json.get(val, "markdown"))
  +content_ok = when_bool(Bool, Json.has(val, "content"),
    _u =>
      +cval = Json.get(val, "content")
      Bool.and(Json.is_arr(cval), validate_wire_blocks(Json.items(cval))),
    _u => True{})
  +controls_val = Json.get(val, "controls")
  +ctrls = Json.items(controls_val)
  Bool.and(
    Json.is_obj(val),
    Bool.and(
      ver_ok,
      Bool.and(
        md_ok,
        Bool.and(
          content_ok,
          Bool.and(
            Json.is_arr(controls_val),
            Bool.and(
              Nat.is_le(List.length(&2, JVal.Json, ctrls), hypertui_max_controls()),
              validate_wire_controls(origin, ctrls, Map.new(&2, String))))))))

# Fail-closed wire validator mirroring `hypertui-mcp/main.swift` `parsePage`.
def validate_page_json(+origin: String, raw: String) -> Bool:
  when_maybe(JVal.Json, Bool, Json.parse(raw), _u => False{}, v => validate_wire_page_val(origin, v))

# ----------------------------------------------------------------------------
# 6. Modernized Theory of N Router (`Route`, `parse_route`, `route_to_uri`)
# ----------------------------------------------------------------------------

def strip_trailing_slash(+path: String) -> String:
  when_bool(
    String,
    Bool.and(Nat.is_gt(String.length(path), 1n), String.ends_with(path, "/")),
    _u => String.reverse(String.drop(String.reverse(path), 1n)),
    _u => path)

def is_safe_segment(+seg: String) -> Bool:
  Bool.and(
    Bool.not(String.is_empty(seg)),
    Bool.and(Bool.not(String.eq(seg, ".")), Bool.not(String.eq(seg, ".."))))

def route_world_seg(+seg: String, raw: String) -> Route:
  Bool.pick(Route, Bool.or(String.is_empty(seg), String.eq(seg, "home")), RouteHome{},
  Bool.pick(Route, String.eq(seg, "foundation"), RouteFoundation{},
  Bool.pick(Route, String.eq(seg, "scales"), RouteScales{},
  Bool.pick(Route, String.eq(seg, "atlas"), RouteAtlas{},
  Bool.pick(Route, String.eq(seg, "module"), RouteModule{},
  Bool.pick(Route, String.eq(seg, "connections"), RouteConnections{},
  Bool.pick(Route, String.eq(seg, "prover"), RouteProver{},
  Bool.pick(Route, String.eq(seg, "physics"), RoutePhysics{},
  Bool.pick(Route, String.eq(seg, "spin"), RouteSpin{},
  Bool.pick(Route, String.eq(seg, "spacetime"), RouteSpacetime{},
  Bool.pick(Route, String.eq(seg, "graph"), RouteGraph{},
  Bool.pick(Route, String.eq(seg, "category"), RouteCategory{},
  Bool.pick(Route, String.eq(seg, "ledger"), RouteLedger{},
  Bool.pick(Route, String.eq(seg, "cmd"), RouteCmd{},
    RouteUnknown{raw}))))))))))))))

def match_route_tail(segs: List<&2, String>, +raw: String) -> Route:
  match segs:
    case Con{seg, Nil{}}:
      route_world_seg(seg, raw)
    case Con{head, Con{+world, Con{+act, Nil{}}}}:
      ok = Bool.and(String.eq(head, "action"), Bool.and(is_safe_segment(world), is_safe_segment(act)))
      when_bool(Route, ok, _u => RouteAction{world, act}, _u => RouteUnknown{raw})
    case _:
      RouteUnknown{raw}

def match_route_segments(segs: List<&2, String>, +raw: String) -> Route:
  match segs:
    case Con{lead, +rest}:
      when_bool(Route, String.is_empty(lead), _u => match_route_tail(rest, raw), _u => RouteUnknown{raw})
    case Nil{}:
      RouteUnknown{raw}

def abs_target(a: Url.Abs) -> String:
  Url.Abs{_, _, _, target} = a
  target

def url_path(u: Url.Url) -> String:
  Url.Url{p, _} = u
  p

# Normalizes `n://...`, `http(s)://...`, or origin-form `/...` into an
# origin-form path+query target suitable for `Url.parse`.
def normalize_route_target(+raw: String) -> Maybe<&2, String>:
  when_bool(
    Maybe<&2, String>,
    is_clean_url(raw),
    _u =>
      +low = String.to_lower(raw)
      when_bool(
        Maybe<&2, String>,
        String.starts_with(low, "n://"),
        _u2 =>
          +tail = String.drop(raw, 4n)
          when_bool(Maybe<&2, String>, String.starts_with(tail, "/"), _u3 => Some{tail}, _u3 => Some{"/" ++ tail}),
        _u2 => when_bool(
          Maybe<&2, String>,
          Bool.or(String.starts_with(low, "http://"), String.starts_with(low, "https://")),
          _u3 => when_maybe(
            Url.Abs, Maybe<&2, String>, Url.absolute(raw),
            _u4 => None{},
            a => Some{abs_target(a)}),
          _u3 => when_bool(
            Maybe<&2, String>,
            Bool.and(String.starts_with(raw, "/"), Bool.not(String.starts_with(raw, "//"))),
            _u4 => Some{raw},
            _u4 => None{}))),
    _u => None{})

# Parses origin-form HTTP paths, full `http(s)://...` URLs, and legacy `n://...`
# URIs across all 16 Theory of N routes via `bend-net-url@0.4.0.0`.
def parse_route(+raw: String) -> Route:
  when_maybe(
    String, Route, normalize_route_target(raw),
    _u => RouteUnknown{raw},
    target => when_maybe(
      Url.Url, Route, Url.parse(target),
      _u2 => RouteUnknown{raw},
      u =>
        +norm = strip_trailing_slash(url_path(u))
        match_route_segments(String.split(norm, '/'), raw)))

# Decodes `+` -> space and `%XX` hex bytes for `parse_route_query`.
def q_plus_to_space(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{+c}, t}:
      +out = Bool.pick(U32, U32.is_eq(c, 43), 32, c)
      SCon{Chr{out}, q_plus_to_space(t)}

def q_decode_atom(+s: String) -> String:
  Maybe.default(&2, String, Url.pct.decode(q_plus_to_space(s)), s)

def q_put_decoded(+entry: String, +acc: Map<&2, String>) -> Map<&2, String>:
  when_bool(Map<&2, String>, String.is_empty(entry),
    _u => acc,
    _u => when_bool(Map<&2, String>, Url.has(entry, 61),
      _u2 => with_pair(String, String, Map<&2, String>, Url.take_to(entry, 61),
        k => v =>
          +dk = q_decode_atom(k)
          when_bool(Map<&2, String>, String.is_empty(dk),
            _u3 => acc,
            _u3 => Map.set(&2, String, acc, dk, q_decode_atom(v)))),
      _u2 =>
        +dk = q_decode_atom(entry)
        when_bool(Map<&2, String>, String.is_empty(dk),
          _u3 => acc,
          _u3 => Map.set(&2, String, acc, dk, ""))))

def q_fold_decoded(xs: List<&2, String>, acc: Map<&2, String>) -> Map<&2, String>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      q_fold_decoded(t, q_put_decoded(h, acc))

def parse_query_str(+q: String) -> Map<&2, String>:
  when_bool(Map<&2, String>, String.is_empty(q),
    _u => Map.new(&2, String),
    _u => q_fold_decoded(String.split(q, '&'), Map.new(&2, String)))

# Extracts decoded query parameters (`+` and `%XX`) from an HTTP path,
# full `http(s)://...` URL, or `n://...` URI.
def parse_route_query(raw: String) -> Map<&2, String>:
  when_maybe(
    String, Map<&2, String>, normalize_route_target(raw),
    _u => Map.new(&2, String),
    +target => when_bool(
      Map<&2, String>,
      Url.has(target, 63),
      _u2 => with_pair(String, String, Map<&2, String>, Url.take_to(target, 63), _p => q => parse_query_str(q)),
      _u2 => Map.new(&2, String)))

def route_to_path(r: Route) -> String:
  match r:
    case RouteHome{}:
      "/"
    case RouteFoundation{}:
      "/foundation"
    case RouteScales{}:
      "/scales"
    case RouteAtlas{}:
      "/atlas"
    case RouteModule{}:
      "/module"
    case RouteConnections{}:
      "/connections"
    case RouteProver{}:
      "/prover"
    case RoutePhysics{}:
      "/physics"
    case RouteSpin{}:
      "/spin"
    case RouteSpacetime{}:
      "/spacetime"
    case RouteGraph{}:
      "/graph"
    case RouteCategory{}:
      "/category"
    case RouteLedger{}:
      "/ledger"
    case RouteAction{world, action}:
      "/action/" ++ world ++ "/" ++ action
    case RouteCmd{}:
      "/cmd"
    case RouteUnknown{raw}:
      raw

def route_to_uri(+origin: String, r: Route) -> String:
  match r:
    case RouteUnknown{raw}:
      raw
    case other:
      join_origin_path(origin, route_to_path(other))

# ----------------------------------------------------------------------------
# 7. Interactive Vim CLI/MCP Command Parser (`VimCmd`, `parse_vim_cmd`)
# ----------------------------------------------------------------------------

type VimTokState is Data:
  VTIdle{}
  VTWord{acc: String}
  VTDouble{acc: String}
  VTDoubleEsc{acc: String}
  VTSingle{acc: String}

def vim_unescape_char(+c: Char) -> Char:
  +u = Char.to_u32(c)
  Bool.pick(Char, U32.is_eq(u, 110), Char.from_u32(10),
  Bool.pick(Char, U32.is_eq(u, 116), Char.from_u32(9),
  Bool.pick(Char, U32.is_eq(u, 114), Char.from_u32(13), c)))

def vim_tok_step.go(st: VimTokState, +c: Char, +u: U32, +tokens: List<&2, String>) -> VimTokState & List<&2, String>:
  match st:
    case VTIdle{}:
      when_bool(
        VimTokState & List<&2, String>, Char.is_space(c),
        _u => (VTIdle{}, tokens),
        _u => when_bool(
          VimTokState & List<&2, String>, U32.is_eq(u, 34),
          _u2 => (VTDouble{""}, tokens),
          _u2 => when_bool(
            VimTokState & List<&2, String>, U32.is_eq(u, 39),
            _u3 => (VTSingle{""}, tokens),
            _u3 => (VTWord{SCon{c, SNil{}}}, tokens))))
    case VTWord{+acc}:
      when_bool(
        VimTokState & List<&2, String>, Char.is_space(c),
        _u => (VTIdle{}, Con{String.reverse(acc), tokens}),
        _u => when_bool(
          VimTokState & List<&2, String>, U32.is_eq(u, 34),
          _u2 => (VTDouble{acc}, tokens),
          _u2 => when_bool(
            VimTokState & List<&2, String>, U32.is_eq(u, 39),
            _u3 => (VTSingle{acc}, tokens),
            _u3 => (VTWord{SCon{c, acc}}, tokens))))
    case VTDouble{+acc}:
      when_bool(
        VimTokState & List<&2, String>, U32.is_eq(u, 34),
        _u => (VTWord{acc}, tokens),
        _u => when_bool(
          VimTokState & List<&2, String>, U32.is_eq(u, 92),
          _u2 => (VTDoubleEsc{acc}, tokens),
          _u2 => (VTDouble{SCon{c, acc}}, tokens)))
    case VTDoubleEsc{acc}:
      (VTDouble{SCon{vim_unescape_char(c), acc}}, tokens)
    case VTSingle{+acc}:
      when_bool(
        VimTokState & List<&2, String>, U32.is_eq(u, 39),
        _u => (VTWord{acc}, tokens),
        _u => (VTSingle{SCon{c, acc}}, tokens))

def vim_tok_step(st: VimTokState, +c: Char, tokens: List<&2, String>) -> VimTokState & List<&2, String>:
  vim_tok_step.go(st, c, Char.to_u32(c), tokens)

def vim_tok_finish(st: VimTokState, tokens: List<&2, String>) -> List<&2, String>:
  match st:
    case VTIdle{}:
      List.reverse(&2, String, tokens)
    case VTWord{acc}:
      List.reverse(&2, String, Con{String.reverse(acc), tokens})
    case VTDouble{acc}:
      List.reverse(&2, String, Con{String.reverse(acc), tokens})
    case VTDoubleEsc{acc}:
      List.reverse(&2, String, Con{String.reverse(acc), tokens})
    case VTSingle{acc}:
      List.reverse(&2, String, Con{String.reverse(acc), tokens})

def vim_lex_go(s: String, st: VimTokState, tokens: List<&2, String>) -> List<&2, String>:
  match s:
    case SNil{}:
      vim_tok_finish(st, tokens)
    case SCon{c, t}:
      with_pair(
        VimTokState, List<&2, String>, List<&2, String>,
        vim_tok_step(st, c, tokens),
        st2 => toks2 => vim_lex_go(t, st2, toks2))

def tokenize_vim_line(line: String) -> List<&2, String>:
  vim_lex_go(line, VTIdle{}, Nil{})

def strip_leading_colon(+cmd: String) -> String:
  when_bool(String, String.starts_with(cmd, ":"), _u => String.drop(cmd, 1n), _u => cmd)

def is_open_verb(+verb: String) -> Bool:
  Bool.or(String.eq(verb, "o"),
    Bool.or(String.eq(verb, "o!"), String.eq(verb, "open")))

def is_bare_uri(+head: String) -> Bool:
  +low = String.to_lower(head)
  Bool.or(String.starts_with(low, "n://"),
    Bool.or(String.starts_with(low, "http://"),
      Bool.or(String.starts_with(low, "https://"), String.starts_with(head, "/"))))

def cmd_open_from_rest(rest: List<&2, String>) -> VimCmd:
  match rest:
    case Nil{}:
      CmdOpen{""}
    case Con{uri, _}:
      CmdOpen{uri}

def parse_vim_tokens(toks: List<&2, String>) -> VimCmd:
  match toks:
    case Nil{}:
      CmdEmpty{}
    case Con{+head, +rest}:
      when_bool(
        VimCmd,
        String.eq(head, ":"),
        _u => parse_vim_tokens(rest),
        _u =>
          +verb = strip_leading_colon(head)
          when_bool(
            VimCmd,
            String.is_empty(verb),
            _u2 => CmdEmpty{},
            _u2 => when_bool(
              VimCmd,
              is_open_verb(verb),
              _u3 => cmd_open_from_rest(rest),
              _u3 => when_bool(
                VimCmd,
                is_bare_uri(head),
                _u4 => CmdOpen{head},
                _u4 => CmdAction{verb, rest}))))

# Parses interactive CLI/MCP Vim commands (`:o <uri>`, `:o! <uri>`,
# `:<cmd> <args...>`, or empty/whitespace lines).
def parse_vim_cmd(line: String) -> VimCmd:
  parse_vim_tokens(tokenize_vim_line(String.trim(line)))

# Splits `--key=value` flags from positional arguments (for CLI action dispatch).
def split_flag_kv(+arg: String) -> Maybe<&2, Sigma<&2, &2, String, _ => String>>:
  when_bool(
    Maybe<&2, Sigma<&2, &2, String, _ => String>>,
    String.starts_with(arg, "--"),
    _u =>
      +body = String.drop(arg, 2n)
      when_bool(
        Maybe<&2, Sigma<&2, &2, String, _ => String>>,
        Url.has(body, 61),
        _u2 => with_pair(
          String, String, Maybe<&2, Sigma<&2, &2, String, _ => String>>,
          Url.take_to(body, 61),
          +k => +v => when_bool(
            Maybe<&2, Sigma<&2, &2, String, _ => String>>,
            String.is_empty(k),
            _u3 => None{},
            _u3 => Some{(k, v)})),
        _u2 => None{}),
    _u => None{})

def with_str_pair(-C: Type, pr: Sigma<&2, &2, String, _ => String>, f: String -> String -> C) -> C:
  (k, v) = pr
  f(k, v)

def parse_vim_flags_go(
  args: List<&2, String>,
  +flags: Map<&2, String>,
  +pos: List<&2, String>
) -> Map<&2, String> & List<&2, String>:
  match args:
    case Nil{}:
      (flags, List.reverse(&2, String, pos))
    case Con{+a, +rest}:
      when_maybe(
        Sigma<&2, &2, String, _ => String>,
        Map<&2, String> & List<&2, String>,
        split_flag_kv(a),
        _u => parse_vim_flags_go(rest, flags, Con{a, pos}),
        kv => with_str_pair(
          Map<&2, String> & List<&2, String>, kv,
          k => v => parse_vim_flags_go(rest, Map.set(&2, String, flags, k, v), pos)))

def parse_vim_flags(args: List<&2, String>) -> Map<&2, String> & List<&2, String>:
  parse_vim_flags_go(args, Map.new(&2, String), Nil{})

# ----------------------------------------------------------------------------
# 8. Control Lookup, Vim Text Renderer & Live One-Tool MCP Descriptor
# ----------------------------------------------------------------------------

def find_control_in_list(cs: List<&2, ControlSpec>, +name: String) -> Maybe<&2, ControlSpec>:
  match cs:
    case Nil{}:
      None{}
    case Con{ControlSpec{+cname, +kind, +desc, +path, +fields}, +rest}:
      when_bool(
        Maybe<&2, ControlSpec>,
        String.eq(cname, name),
        _u => Some{ControlSpec{cname, kind, desc, path, fields}},
        _u => find_control_in_list(rest, name))

def find_control(p: Page, name: String) -> Maybe<&2, ControlSpec>:
  Page{_, _, _, _, controls} = p
  find_control_in_list(controls, name)

def join_pipe(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{h, Nil{}}:
      h
    case Con{h, Con{h2, t}}:
      h ++ "|" ++ join_pipe(Con{h2, t})

def render_field_hint(f: FieldSchema) -> String:
  match f:
    case FieldSchema{name, _, _, True{}, Nil{}}:
      "<" ++ name ++ ">"
    case FieldSchema{name, _, _, True{}, Con{h, t}}:
      "<" ++ name ++ ":" ++ join_pipe(Con{h, t}) ++ ">"
    case FieldSchema{name, _, _, False{}, Nil{}}:
      "[--" ++ name ++ "=<val>]"
    case FieldSchema{name, _, _, False{}, Con{h, t}}:
      "[--" ++ name ++ "=" ++ join_pipe(Con{h, t}) ++ "]"

def render_field_hints(fs: List<&2, FieldSchema>) -> String:
  match fs:
    case Nil{}:
      ""
    case Con{f, rest}:
      " " ++ render_field_hint(f) ++ render_field_hints(rest)

def render_vim_blocks(bs: List<&2, ContentBlock>) -> String:
  match bs:
    case Nil{}:
      ""
    case Con{TextBlock{text}, rest}:
      "\n" ++ text ++ render_vim_blocks(rest)
    case Con{ImageBlock{mime, _}, rest}:
      "\n[IMAGE " ++ mime ++ "]" ++ render_vim_blocks(rest)

def render_vim_controls(cs: List<&2, ControlSpec>) -> String:
  match cs:
    case Nil{}:
      ""
    case Con{ControlSpec{name, kind, desc, _, fields}, rest}:
      "\n  :" ++ name ++ " [" ++ control_kind_str(kind) ++ "]"
        ++ render_field_hints(fields) ++ "  " ++ desc
        ++ render_vim_controls(rest)

def render_vim_text(+origin: String, +p: Page) -> String:
  Page{path, title, _, _, controls} = p
  "URI: " ++ join_origin_path(origin, path)
    ++ "\n\n# " ++ title
    ++ render_vim_blocks(page_effective_content(p))
    ++ "\n\nCOMMANDS:\n  :o <uri>  open a page (:o! sends the whole page)"
    ++ render_vim_controls(controls)

# Live one-tool `hyperTUI` MCP descriptor matching `hypertui-mcp/main.swift`.
def mcp_hypertui_tool_json() -> String:
  Json.print(Json.obj([
    ("name", Json.str("hyperTUI")),
    ("description", Json.str("HyperTUI terminal. Type one command line in keys. `:o <uri>` opens a page; `:o! <uri>` requests its full markup. Run only advertised commands.")),
    ("inputSchema", Json.obj([
      ("type", Json.str("object")),
      ("properties", Json.obj([
        ("keys", Json.obj([
          ("type", Json.str("string")),
          ("description", Json.str("One command line using the current hypermedia controls."))
        ]))
      ])),
      ("required", Json.arr([Json.str("keys")])),
      ("additionalProperties", Json.bool(False{}))
    ]))
  ]))

# ----------------------------------------------------------------------------
# 9. Zero-Axiom Kernel Self-Verification Theorems
# ----------------------------------------------------------------------------

def test_origin() -> String:
  "http://127.0.0.1:7777"

def sample_kick_ctrl() -> ControlSpec:
  mutation_control(
    "kick",
    "Apply a 12-term A_4 Hurwitz compass shell kick",
    "/action/spin/kick",
    [
      field_enum("shell", "string", "Shell name", True{}, ["T3", "T5", "T7"]),
      field_spec("steps", "integer", "Iteration count", False{}),
      field_spec("dry_run", "boolean", "Preview without mutating", False{})
    ]
  )

def sample_filter_ctrl() -> ControlSpec:
  query_control(
    "filter_atlas",
    "Filter Theory of N modules by layer",
    "/atlas",
    [
      field_enum("layer", "string", "Module layer", True{}, ["kernel", "stdlib", "ToE"]),
      field_spec("limit", "integer", "Max rows", False{})
    ]
  )

def sample_spin_page() -> Page:
  mk_rich_page(
    "/spin",
    "Spin World",
    [
      TextBlock{"Bloch=(0,0,1)"},
      ImageBlock{"image/png", "iVBORw0KGgo="}
    ],
    [sample_filter_ctrl(), sample_kick_ctrl()]
  )

def proof_redirect_wire() ->
  {encode_redirect_json(test_origin(), "/spin")
   == "{\"redirect\":\"http://127.0.0.1:7777/spin\"}" : String}:
  {==}

def proof_error_wire() ->
  {encode_error_json("bad request") == "{\"error\":\"bad request\"}" : String}:
  {==}

def proof_page_wire_exact() ->
  {encode_page_json(test_origin(), sample_spin_page()) ==
    "{\"version\":1,\"markdown\":\"Bloch=(0,0,1)\",\"content\":[{\"type\":\"text\",\"text\":\"Bloch=(0,0,1)\"},{\"type\":\"image\",\"mimeType\":\"image/png\",\"data\":\"iVBORw0KGgo=\"}],\"controls\":[{\"name\":\"filter_atlas\",\"kind\":\"query\",\"description\":\"Filter Theory of N modules by layer\",\"href\":\"http://127.0.0.1:7777/atlas\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"layer\":{\"type\":\"string\",\"description\":\"Module layer\",\"enum\":[\"kernel\",\"stdlib\",\"ToE\"]},\"limit\":{\"type\":\"integer\",\"description\":\"Max rows\"}},\"required\":[\"layer\"],\"additionalProperties\":false}},{\"name\":\"kick\",\"kind\":\"mutation\",\"description\":\"Apply a 12-term A_4 Hurwitz compass shell kick\",\"href\":\"http://127.0.0.1:7777/action/spin/kick\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"shell\":{\"type\":\"string\",\"description\":\"Shell name\",\"enum\":[\"T3\",\"T5\",\"T7\"]},\"steps\":{\"type\":\"integer\",\"description\":\"Iteration count\"},\"dry_run\":{\"type\":\"boolean\",\"description\":\"Preview without mutating\"}},\"required\":[\"shell\"],\"additionalProperties\":false}}]}"
    : String}:
  {==}

def proof_sample_page_valid() ->
  B.PAnd<&2, &2,
    {validate_page(sample_spin_page()) == True{} : Bool},
    {validate_page_json(test_origin(), encode_page_json(test_origin(), sample_spin_page())) == True{} : Bool}>:
  B.AndIntro{{==}, {==}}

def proof_svg_and_bad_b64_rejected() ->
  B.PAnd<&2, &2,
    {validate_content_block(ImageBlock{"image/svg+xml", "PHN2Zz48L3N2Zz4="}) == False{} : Bool},
    B.PAnd<&2, &2,
      {validate_content_block(ImageBlock{"image/png", "not-base64!"}) == False{} : Bool},
      {validate_page_json(
        test_origin(),
        "{\"version\":1,\"markdown\":\"x\",\"content\":[{\"type\":\"image\",\"mimeType\":\"image/svg+xml\",\"data\":\"PHN2Zz48L3N2Zz4=\"}],\"controls\":[]}")
       == False{} : Bool}>>:
  B.AndIntro{{==}, B.AndIntro{{==}, {==}}}

def proof_identifier_and_go_rejection() ->
  B.PAnd<&2, &2,
    {valid_identifier("valid_id_123") == True{} : Bool},
    B.PAnd<&2, &2,
      {valid_identifier("") == False{} : Bool},
      B.PAnd<&2, &2,
        {valid_identifier("bad-dash") == False{} : Bool},
        B.PAnd<&2, &2,
          {valid_identifier("a123456789012345678901234567890123456789") == True{} : Bool},
          B.PAnd<&2, &2,
            {valid_identifier("a1234567890123456789012345678901234567890") == False{} : Bool},
            B.PAnd<&2, &2,
              {valid_control_name("go") == False{} : Bool},
              B.PAnd<&2, &2,
                {valid_control_name("go_home") == True{} : Bool},
                B.PAnd<&2, &2,
                  {validate_control_list([query_control("go", "reserved", "/home", Nil{})]) == False{} : Bool},
                  B.PAnd<&2, &2,
                    {validate_control_list([
                      query_control("dup", "a", "/atlas", Nil{}),
                      query_control("dup", "b", "/scales", Nil{})
                    ]) == False{} : Bool},
                    {validate_page_json(
                      test_origin(),
                      "{\"version\":1,\"markdown\":\"x\",\"controls\":[{\"name\":\"bad_origin\",\"kind\":\"query\",\"description\":\"d\",\"href\":\"http://127.0.0.1:7777.evil.com/atlas\",\"inputSchema\":{\"type\":\"object\",\"properties\":{},\"required\":[],\"additionalProperties\":false}}]}")
                     == False{} : Bool}>>>>>>>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}}}}}}

def mk_n_controls(+n: Nat) -> List<&2, ControlSpec>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      Con{query_control("ctrl_" ++ Nat.show(k), "d", "/atlas", Nil{}), mk_n_controls(k)}

def proof_control_limit_32() ->
  B.PAnd<&2, &2,
    {validate_control_list(mk_n_controls(32n)) == True{} : Bool},
    {validate_control_list(mk_n_controls(33n)) == False{} : Bool}>:
  B.AndIntro{{==}, {==}}

def validated_field_or(res: Result<&2, &2, String, Map<&2, String>>, key: String) -> String:
  match res:
    case Fail{_}:
      ""
    case Done{m}:
      map_get_str(m, key, "")

def proof_validate_args_json_matrix() ->
  B.PAnd<&2, &2,
    {validated_field_or(validate_action_args(sample_kick_ctrl(), "{\"shell\":\"T3\",\"steps\":2,\"dry_run\":true}"), "shell") == "T3" : String},
    B.PAnd<&2, &2,
      {validated_field_or(validate_action_args(sample_kick_ctrl(), "{\"shell\":\"T3\",\"steps\":2,\"dry_run\":true}"), "steps") == "2" : String},
      B.PAnd<&2, &2,
        {validated_field_or(validate_action_args(sample_kick_ctrl(), "{\"shell\":\"T3\",\"steps\":2,\"dry_run\":true}"), "dry_run") == "true" : String},
        B.PAnd<&2, &2,
          {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_ctrl(), "{}")) == True{} : Bool},
          B.PAnd<&2, &2,
            {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_ctrl(), "{\"shell\":\"T99\"}")) == True{} : Bool},
            B.PAnd<&2, &2,
              {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_ctrl(), "{\"shell\":\"T3\",\"steps\":3.5}")) == True{} : Bool},
              B.PAnd<&2, &2,
                {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_ctrl(), "{\"shell\":\"T3\",\"extra\":true}")) == True{} : Bool},
                B.PAnd<&2, &2,
                  {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_ctrl(), "{\"shell\":\"T3\",\"shell\":\"T5\"}")) == True{} : Bool},
                  B.PAnd<&2, &2,
                    {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_ctrl(), "[1,2,3]")) == True{} : Bool},
                    {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_ctrl(), "{not-json")) == True{} : Bool}>>>>>>>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}}}}}}

def sample_query_map_ok() -> Map<&2, String>:
  Map.set(&2, String, Map.set(&2, String, Map.new(&2, String), "layer", "kernel"), "limit", "10")

def sample_query_map_bad_int() -> Map<&2, String>:
  Map.set(&2, String, Map.set(&2, String, Map.new(&2, String), "layer", "kernel"), "limit", "3.5")

def sample_query_map_bad_enum() -> Map<&2, String>:
  Map.set(&2, String, Map.new(&2, String), "layer", "unknown")

def sample_query_map_extra() -> Map<&2, String>:
  Map.set(&2, String, Map.set(&2, String, Map.new(&2, String), "layer", "kernel"), "bogus", "1")

def proof_validate_args_query_matrix() ->
  B.PAnd<&2, &2,
    {validated_field_or(validate_control_args(sample_filter_ctrl(), "", sample_query_map_ok()), "layer") == "kernel" : String},
    B.PAnd<&2, &2,
      {validated_field_or(validate_query_args(sample_filter_ctrl(), sample_query_map_ok()), "limit") == "10" : String},
      B.PAnd<&2, &2,
        {Result.is_fail(&2, &2, String, Map<&2, String>, validate_query_args(sample_filter_ctrl(), sample_query_map_bad_int())) == True{} : Bool},
        B.PAnd<&2, &2,
          {Result.is_fail(&2, &2, String, Map<&2, String>, validate_query_args(sample_filter_ctrl(), sample_query_map_bad_enum())) == True{} : Bool},
          B.PAnd<&2, &2,
            {Result.is_fail(&2, &2, String, Map<&2, String>, validate_query_args(sample_filter_ctrl(), sample_query_map_extra())) == True{} : Bool},
            {Result.is_fail(&2, &2, String, Map<&2, String>, validate_query_args(sample_filter_ctrl(), Map.new(&2, String))) == True{} : Bool}>>>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}}

def proof_routes_modernized() ->
  B.PAnd<&2, &2,
    {parse_route("/") == RouteHome{} : Route},
    B.PAnd<&2, &2,
      {parse_route("/home") == RouteHome{} : Route},
      B.PAnd<&2, &2,
        {parse_route(route_to_uri(test_origin(), RouteFoundation{})) == RouteFoundation{} : Route},
        B.PAnd<&2, &2,
          {parse_route(route_to_uri(test_origin(), RouteScales{})) == RouteScales{} : Route},
          B.PAnd<&2, &2,
            {parse_route(route_to_uri(test_origin(), RouteAtlas{})) == RouteAtlas{} : Route},
            B.PAnd<&2, &2,
              {parse_route("/module?name=ToN") == RouteModule{} : Route},
              B.PAnd<&2, &2,
                {map_get_str(parse_route_query("/module?name=ToN&expr=a%2Bb+c"), "expr", "") == "a+b c" : String},
                B.PAnd<&2, &2,
                  {parse_route(route_to_uri(test_origin(), RouteConnections{})) == RouteConnections{} : Route},
                  B.PAnd<&2, &2,
                    {parse_route(route_to_uri(test_origin(), RouteProver{})) == RouteProver{} : Route},
                    B.PAnd<&2, &2,
                      {parse_route(route_to_uri(test_origin(), RoutePhysics{})) == RoutePhysics{} : Route},
                      B.PAnd<&2, &2,
                        {parse_route(route_to_uri(test_origin(), RouteSpin{})) == RouteSpin{} : Route},
                        B.PAnd<&2, &2,
                          {parse_route(route_to_uri(test_origin(), RouteSpacetime{})) == RouteSpacetime{} : Route},
                          B.PAnd<&2, &2,
                            {parse_route(route_to_uri(test_origin(), RouteGraph{})) == RouteGraph{} : Route},
                            B.PAnd<&2, &2,
                              {parse_route(route_to_uri(test_origin(), RouteCategory{})) == RouteCategory{} : Route},
                              B.PAnd<&2, &2,
                                {parse_route(route_to_uri(test_origin(), RouteLedger{})) == RouteLedger{} : Route},
                                B.PAnd<&2, &2,
                                  {parse_route(route_to_uri(test_origin(), RouteAction{"spin", "kick"})) == RouteAction{"spin", "kick"} : Route},
                                  B.PAnd<&2, &2,
                                    {parse_route(route_to_uri(test_origin(), RouteCmd{})) == RouteCmd{} : Route},
                                    {parse_route("//evil.test/spin") == RouteUnknown{"//evil.test/spin"} : Route}>>>>>>>>>>>>>>>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}}}}}}}}}}}}}}

def proof_vim_cmds() ->
  B.PAnd<&2, &2,
    {parse_vim_cmd(":o http://127.0.0.1:7777/atlas") == CmdOpen{"http://127.0.0.1:7777/atlas"} : VimCmd},
    B.PAnd<&2, &2,
      {parse_vim_cmd(":kick T3 \"two words\" --steps=2") == CmdAction{"kick", ["T3", "two words", "--steps=2"]} : VimCmd},
      {parse_vim_cmd("   ") == CmdEmpty{} : VimCmd}>>:
  B.AndIntro{{==}, B.AndIntro{{==}, {==}}}
