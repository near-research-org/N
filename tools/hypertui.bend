import Base
import ../kernel/rationals.bend as B
import ezjson@1.4.0.0/main.bend as Json
import ezjson@1.4.0.0/src/value.bend as JVal
import bend-net-url@0.4.0.0/url.bend as Url

# ============================================================================
# Theory of N — HyperTUI 0.2 Wire Protocol & `n://` URI Router
# (`tools/hypertui.bend`)
#
# Built directly on Bend 2 (`Base`), exact rationals (`../kernel/rationals.bend`),
# `ezjson@1.4.0.0`, and `bend-net-url@0.4.0.0`:
#   ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, mandatory
#   termination.
#
# Implements:
#   1. Exact HyperTUI 0.2 wire types (`ContentBlock`, `FieldSchema`,
#      `ActionSpec`, `Page`, `ActionReply`) for `application/vnd.hypertui+json`
#   2. Strict JSON wire serialization (`encode_page_json`,
#      `encode_redirect_json`, `encode_error_json`, `encode_reply_json`)
#      conforming to HyperTUI v1 schema (`additionalProperties: false`)
#   3. Fail-closed schema & argument validation (`validate_action_args`,
#      `validate_page`, `validate_page_json`) using `Json.parse`
#   4. Dual HTTP-path & `n://` URI router (`Route`, `parse_route`,
#      `parse_route_query`, `route_to_uri`, `route_to_path`) via `Url`
#   5. Interactive CLI/MCP Vim command parser (`VimCmd`, `parse_vim_cmd`,
#      `parse_vim_flags`, `render_vim_text`) for `:o <uri>` and `:<cmd> <args>`
#   6. Stable HyperTUI 0.2 two-tool MCP descriptors (`hyperTUI`,
#      `hyperTUI_action`)
#   7. Kernel-checked zero-axiom protocol & router self-verification proofs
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
# 1. HyperTUI 0.2 Protocol Constants & Core Data Types
# ----------------------------------------------------------------------------

def hypertui_media_type() -> String:
  "application/vnd.hypertui+json"

def hypertui_protocol_version() -> U32:
  1

def hypertui_max_actions() -> Nat:
  32n

type ContentBlock is Data:
  TextBlock{text: String}
  ImageBlock{mime: String, data_b64: String}

type FieldSchema is Data:
  FieldSchema{name: String, typ: String, desc: String, required: Bool}

type ActionSpec is Data:
  ActionSpec{name: String, desc: String, href: String, fields: List<&2, FieldSchema>}

type Page is Data:
  Page{uri: String, title: String, content: List<&2, ContentBlock>, actions: List<&2, ActionSpec>}

type ActionReply is Data:
  RedirectTo{uri: String}
  ActionError{message: String}

type Route is Data:
  RouteHome{}
  RouteSpin{}
  RouteSpacetime{}
  RouteGraph{}
  RouteCategory{}
  RouteLedger{}
  RouteAction{world: String, action: String}
  RouteUnknown{raw: String}

type VimCmd is Data:
  CmdOpen{uri: String}
  CmdAction{name: String, args: List<&2, String>}
  CmdEmpty{}

# ----------------------------------------------------------------------------
# 2. Protocol Predicates (Identifier, Scalar Types, Clean URLs, MIME)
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

def is_identifier(+s: String) -> Bool:
  Bool.and(
    Bool.not(String.is_empty(s)),
    Bool.and(Nat.is_le(String.length(s), 40n), is_ident_chars(s)))

# HyperTUI v1 flat-object scalar types (fail-closed on unsupported types).
def is_scalar_type(+name: String) -> Bool:
  Bool.or(String.eq(name, "string"),
    Bool.or(String.eq(name, "number"),
      Bool.or(String.eq(name, "boolean"), String.eq(name, "null"))))

def is_allowed_image_mime(+mime: String) -> Bool:
  Bool.or(String.eq(mime, "image/svg+xml"),
    Bool.or(String.eq(mime, "image/png"),
      Bool.or(String.eq(mime, "image/jpeg"), String.eq(mime, "image/webp"))))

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

def is_action_path(+path: String) -> Bool:
  Bool.and(
    String.starts_with(path, "/"),
    Bool.and(Bool.not(String.starts_with(path, "//")), is_clean_url(path)))

# ----------------------------------------------------------------------------
# 3. HyperTUI v1 Wire JSON Encoding (`ezjson@1.4.0.0`)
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

def encode_field_schema_json(f: FieldSchema) -> JVal.Json:
  FieldSchema{_, typ, desc, _} = f
  Json.obj([("type", Json.str(typ)), ("description", Json.str(desc))])

def encode_field_props_json(fs: List<&2, FieldSchema>) -> List<&1, String & JVal.Json>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{FieldSchema{+name, typ, desc, req}, rest}:
      Con{(name, encode_field_schema_json(FieldSchema{name, typ, desc, req})), encode_field_props_json(rest)}

def encode_required_fields_json(fs: List<&2, FieldSchema>) -> List<&2, JVal.Json>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{FieldSchema{name, _, _, True{}}, rest}:
      Con{Json.str(name), encode_required_fields_json(rest)}
    case Con{FieldSchema{_, _, _, False{}}, rest}:
      encode_required_fields_json(rest)

def encode_input_schema_json(+fields: List<&2, FieldSchema>) -> JVal.Json:
  Json.obj([
    ("type", Json.str("object")),
    ("properties", Json.obj(encode_field_props_json(fields))),
    ("required", Json.arr(encode_required_fields_json(fields))),
    ("additionalProperties", Json.bool(False{}))
  ])

def encode_action_spec_json(act: ActionSpec) -> JVal.Json:
  ActionSpec{name, desc, href, fields} = act
  Json.obj([
    ("name", Json.str(name)),
    ("description", Json.str(desc)),
    ("href", Json.str(href)),
    ("inputSchema", encode_input_schema_json(fields))
  ])

def encode_actions_json(acts: List<&2, ActionSpec>) -> List<&2, JVal.Json>:
  match acts:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{encode_action_spec_json(a), encode_actions_json(rest)}

def page_to_json(p: Page) -> JVal.Json:
  Page{_, _, content, actions} = p
  Json.obj([
    ("version", Json.num("1")),
    ("content", Json.arr(encode_content_blocks_json(content))),
    ("actions", Json.arr(encode_actions_json(actions)))
  ])

# Serializes a `Page` to exact HyperTUI v1 wire JSON (`application/vnd.hypertui+json`).
def encode_page_json(p: Page) -> String:
  Json.print(page_to_json(p))

# Serializes a mutation redirect reply to `{"redirect":"..."}`.
def encode_redirect_json(uri: String) -> String:
  Json.print(Json.obj([("redirect", Json.str(uri))]))

# Serializes an error reply to `{"error":"..."}`.
def encode_error_json(msg: String) -> String:
  Json.print(Json.obj([("error", Json.str(msg))]))

# Serializes an `ActionReply` to its wire JSON string.
def encode_reply_json(reply: ActionReply) -> String:
  match reply:
    case RedirectTo{uri}:
      encode_redirect_json(uri)
    case ActionError{message}:
      encode_error_json(message)

# ----------------------------------------------------------------------------
# 4. Fail-Closed Action Argument Validation (`validate_action_args`)
# ----------------------------------------------------------------------------

def map_has_str(m: Map<&2, String>, key: String) -> Bool:
  with_pair(Map<&2, String>, Bool, Bool, Map.has(&2, String, m, key), _m => hit => hit)

def map_get_str(m: Map<&2, String>, key: String, fallback: String) -> String:
  with_pair(Map<&2, String>, String, String, Map.get(String, fallback, m, key), _m => v => v)

def find_field_schema(fs: List<&2, FieldSchema>, +key: String) -> Maybe<&2, FieldSchema>:
  match fs:
    case Nil{}:
      None{}
    case Con{FieldSchema{+name, +typ, +desc, +req}, +rest}:
      when_bool(
        Maybe<&2, FieldSchema>,
        String.eq(name, key),
        _u => Some{FieldSchema{name, typ, desc, req}},
        _u => find_field_schema(rest, key))

# Fail-closed check of `ActionSpec.fields`: every field must have a non-empty
# unique name and a supported HyperTUI v1 scalar type.
def check_spec_fields(fs: List<&2, FieldSchema>, +seen: Map<&2, String>) -> Result<&2, &2, String, Unit>:
  match fs:
    case Nil{}:
      Done{Unit{}}
    case Con{FieldSchema{+name, +typ, _, _}, +rest}:
      when_bool(
        Result<&2, &2, String, Unit>,
        String.is_empty(name),
        _u => Fail{"schema field name must not be empty"},
        _u => when_bool(
          Result<&2, &2, String, Unit>,
          map_has_str(seen, name),
          _u2 => Fail{"duplicate schema field: " ++ name},
          _u2 => when_bool(
            Result<&2, &2, String, Unit>,
            is_scalar_type(typ),
            _u3 => check_spec_fields(rest, Map.set(&2, String, seen, name, typ)),
            _u3 => Fail{"unsupported schema type '" ++ typ ++ "' for field '" ++ name ++ "'"})))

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
        String.eq(typ, "boolean"),
        _u3 => coerce_scalar_bool(key, Json.as_bool(val)),
        _u3 => when_bool(
          Result<&2, &2, String, String>,
          String.eq(typ, "null"),
          _u4 => coerce_scalar_null(key, val),
          _u4 => Fail{"unsupported schema type '" ++ typ ++ "' for field '" ++ key ++ "'"}))))

def field_typ(f: FieldSchema) -> String:
  FieldSchema{_, typ, _, _} = f
  typ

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
        validate_scalar_value(key, field_typ(f), val),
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

def check_required_present(
  fs: List<&2, FieldSchema>,
  +acc: Map<&2, String>
) -> Result<&2, &2, String, Map<&2, String>>:
  match fs:
    case Nil{}:
      Done{acc}
    case Con{FieldSchema{+name, _, _, True{}}, +rest}:
      when_bool(
        Result<&2, &2, String, Map<&2, String>>,
        map_has_str(acc, name),
        _u => check_required_present(rest, acc),
        _u => Fail{"missing required field: " ++ name})
    case Con{FieldSchema{_, _, _, False{}}, rest}:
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

# Fail-closed action argument validator: parses `body_json` via `Json.parse`,
# rejects malformed JSON, non-objects, duplicate keys, unknown additional
# properties, non-scalar or mismatched types, and missing required fields.
def validate_action_args(spec: ActionSpec, +body_json: String) -> Result<&2, &2, String, Map<&2, String>>:
  ActionSpec{_, _, _, +fields} = spec
  when_result(
    String, Unit, Result<&2, &2, String, Map<&2, String>>,
    check_spec_fields(fields, Map.new(&2, String)),
    err => Fail{err},
    _u => validate_parsed_body(fields, Json.parse(body_json)))

# ----------------------------------------------------------------------------
# 5. HyperTUI 0.2 Page & Schema Validators (Fail-Closed)
# ----------------------------------------------------------------------------

def validate_content_block(blk: ContentBlock) -> Bool:
  match blk:
    case TextBlock{_}:
      True{}
    case ImageBlock{mime, _}:
      is_allowed_image_mime(mime)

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
    case Con{FieldSchema{+name, typ, _, _}, +rest}:
      ok = Bool.and(is_identifier(name), Bool.and(is_scalar_type(typ), Bool.not(map_has_str(seen, name))))
      when_bool(Bool, ok, _u => validate_field_list(rest, Map.set(&2, String, seen, name, "1")), _u => False{})

def validate_action_spec(act: ActionSpec) -> Bool:
  ActionSpec{name, _, href, fields} = act
  Bool.and(
    is_identifier(name),
    Bool.and(is_action_path(href), validate_field_list(fields, Map.new(&2, String))))

def validate_action_list(acts: List<&2, ActionSpec>, +seen: Map<&2, String>) -> Bool:
  match acts:
    case Nil{}:
      True{}
    case Con{ActionSpec{+name, desc, href, fields}, +rest}:
      ok = Bool.and(
        Bool.not(map_has_str(seen, name)),
        validate_action_spec(ActionSpec{name, desc, href, fields}))
      when_bool(Bool, ok, _u => validate_action_list(rest, Map.set(&2, String, seen, name, "1")), _u => False{})

def validate_page(p: Page) -> Bool:
  Page{_, _, content, +actions} = p
  Bool.and(
    validate_content_blocks(content),
    Bool.and(
      Nat.is_le(List.length(&2, ActionSpec, actions), hypertui_max_actions()),
      validate_action_list(actions, Map.new(&2, String))))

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
        json_is_str(Json.get(item, "data"))),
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

def wire_annotations(+sch: JVal.Json) -> Bool:
  Bool.and(
    Bool.or(Bool.not(Json.has(sch, "description")), json_is_str(Json.get(sch, "description"))),
    Bool.or(Bool.not(Json.has(sch, "title")), json_is_str(Json.get(sch, "title"))))

def validate_wire_scalar_schema(+sch: JVal.Json) -> Bool:
  Bool.and(
    Json.is_obj(sch),
    Bool.and(
      wire_annotations(sch),
      Bool.and(
        is_scalar_type(json_str_or(Json.get(sch, "type"), "")),
        wire_allowed_fields(sch, "|type||description||title||enum|"))))

def validate_wire_prop_pairs(pairs: JVal.Json) -> Bool:
  match pairs:
    case JVal.JNil{}:
      True{}
    case JVal.JPair{k, v, +rest}:
      ok = Bool.and(is_identifier(k), validate_wire_scalar_schema(v))
      when_bool(Bool, ok, _u => validate_wire_prop_pairs(rest), _u => False{})
    case JVal.JBind{src, +n, v, +rest}:
      k = JVal.span.str(src, n, U32.is_zero(n))
      ok = Bool.and(is_identifier(k), validate_wire_scalar_schema(v))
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
              wire_allowed_fields(sch, "|type||properties||required||additionalProperties||description||title|"),
              req_ok))))))

def validate_wire_actions(xs: List<&2, JVal.Json>, +seen: Map<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+item, +rest}:
      +name = json_str_or(Json.get(item, "name"), "")
      ok = Bool.and(
        Json.is_obj(item),
        Bool.and(
          is_identifier(name),
          Bool.and(
            Bool.not(map_has_str(seen, name)),
            Bool.and(
              json_is_str(Json.get(item, "description")),
              Bool.and(
                is_action_path(json_str_or(Json.get(item, "href"), "")),
                validate_wire_schema(Json.get(item, "inputSchema")))))))
      when_bool(Bool, ok, _u => validate_wire_actions(rest, Map.set(&2, String, seen, name, "1")), _u => False{})

def validate_wire_page_val(+val: JVal.Json) -> Bool:
  +ver_ok = when_maybe(String, Bool, Json.as_num(Json.get(val, "version")), _u => False{}, n => String.eq(n, "1"))
  +content_val = Json.get(val, "content")
  +actions_val = Json.get(val, "actions")
  +acts = Json.items(actions_val)
  Bool.and(
    Json.is_obj(val),
    Bool.and(
      ver_ok,
      Bool.and(
        Json.is_arr(content_val),
        Bool.and(
          validate_wire_blocks(Json.items(content_val)),
          Bool.and(
            Json.is_arr(actions_val),
            Bool.and(
              Nat.is_le(List.length(&2, JVal.Json, acts), hypertui_max_actions()),
              validate_wire_actions(acts, Map.new(&2, String))))))))

def validate_page_json(raw: String) -> Bool:
  when_maybe(JVal.Json, Bool, Json.parse(raw), _u => False{}, v => validate_wire_page_val(v))

# ----------------------------------------------------------------------------
# 6. `n://` URI & HTTP Path Router (`Route`, `parse_route`)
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
  Bool.pick(Route, String.eq(seg, "spin"), RouteSpin{},
  Bool.pick(Route, String.eq(seg, "spacetime"), RouteSpacetime{},
  Bool.pick(Route, String.eq(seg, "graph"), RouteGraph{},
  Bool.pick(Route, String.eq(seg, "category"), RouteCategory{},
  Bool.pick(Route, String.eq(seg, "ledger"), RouteLedger{},
    RouteUnknown{raw}))))))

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

def url_query(u: Url.Url) -> Map<&2, String>:
  Url.Url{_, q} = u
  q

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

# Parses both origin-form HTTP paths (`/home`, `/spin`, `/spacetime`,
# `/graph`, `/category`, `/ledger`, `/action/<world>/<name>`) and `n://...`
# (or `http(s)://...`) URIs via `bend-net-url@0.4.0.0`.
def parse_route(+path: String) -> Route:
  when_maybe(
    String, Route, normalize_route_target(path),
    _u => RouteUnknown{path},
    target => when_maybe(
      Url.Url, Route, Url.parse(target),
      _u2 => RouteUnknown{path},
      u =>
        +norm = strip_trailing_slash(url_path(u))
        match_route_segments(String.split(norm, '/'), path)))

# Extracts decoded query parameters from either an HTTP path or `n://...` URI.
def parse_route_query(path: String) -> Map<&2, String>:
  when_maybe(
    String, Map<&2, String>, normalize_route_target(path),
    _u => Map.new(&2, String),
    target => when_maybe(
      Url.Url, Map<&2, String>, Url.parse(target),
      _u2 => Map.new(&2, String),
      u => url_query(u)))

def route_to_uri(r: Route) -> String:
  match r:
    case RouteHome{}:
      "n://home"
    case RouteSpin{}:
      "n://spin"
    case RouteSpacetime{}:
      "n://spacetime"
    case RouteGraph{}:
      "n://graph"
    case RouteCategory{}:
      "n://category"
    case RouteLedger{}:
      "n://ledger"
    case RouteAction{world, action}:
      "n://action/" ++ world ++ "/" ++ action
    case RouteUnknown{raw}:
      raw

def route_to_path(r: Route) -> String:
  match r:
    case RouteHome{}:
      "/home"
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
    case RouteUnknown{raw}:
      raw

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
# 8. Page Lookup, Vim Text Renderer & Stable HyperTUI 0.2 MCP Descriptors
# ----------------------------------------------------------------------------

def find_action_in_list(acts: List<&2, ActionSpec>, +name: String) -> Maybe<&2, ActionSpec>:
  match acts:
    case Nil{}:
      None{}
    case Con{ActionSpec{+aname, +desc, +href, +fields}, +rest}:
      when_bool(
        Maybe<&2, ActionSpec>,
        String.eq(aname, name),
        _u => Some{ActionSpec{aname, desc, href, fields}},
        _u => find_action_in_list(rest, name))

def find_action(p: Page, name: String) -> Maybe<&2, ActionSpec>:
  Page{_, _, _, actions} = p
  find_action_in_list(actions, name)

def render_field_hint(f: FieldSchema) -> String:
  match f:
    case FieldSchema{name, _, _, True{}}:
      "<" ++ name ++ ">"
    case FieldSchema{name, _, _, False{}}:
      "[--" ++ name ++ "=<val>]"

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

def render_vim_actions(acts: List<&2, ActionSpec>) -> String:
  match acts:
    case Nil{}:
      ""
    case Con{ActionSpec{name, _, _, fields}, rest}:
      "\n  :" ++ name ++ render_field_hints(fields) ++ render_vim_actions(rest)

def render_vim_text(p: Page) -> String:
  Page{uri, title, content, actions} = p
  "URI: " ++ uri ++ "\n\n# " ++ title ++ render_vim_blocks(content) ++ "\n\nCOMMANDS:" ++ render_vim_actions(actions)

# Stable HyperTUI 0.2 navigation MCP tool (`hyperTUI`).
def mcp_navigation_tool_json() -> String:
  Json.print(Json.obj([
    ("name", Json.str("hyperTUI")),
    ("description", Json.str("Open a HyperTUI page by URI. Its content blocks are data; its page-scoped action schemas declare the valid next commands.")),
    ("inputSchema", Json.obj([
      ("type", Json.str("object")),
      ("properties", Json.obj([("uri", Json.obj([("type", Json.str("string"))]))])),
      ("required", Json.arr([Json.str("uri")])),
      ("additionalProperties", Json.bool(False{}))
    ]))
  ]))

# Stable HyperTUI 0.2 action-invocation MCP tool (`hyperTUI_action`).
def mcp_invocation_tool_json() -> String:
  Json.print(Json.obj([
    ("name", Json.str("hyperTUI_action")),
    ("description", Json.str("Invoke one typed action from the currently open HyperTUI page. Arguments must match its inputSchema; a successful write returns a redirect URI.")),
    ("inputSchema", Json.obj([
      ("type", Json.str("object")),
      ("properties", Json.obj([
        ("uri", Json.obj([("type", Json.str("string"))])),
        ("name", Json.obj([("type", Json.str("string"))])),
        ("arguments", Json.obj([("type", Json.str("object"))]))
      ])),
      ("required", Json.arr([Json.str("uri"), Json.str("name"), Json.str("arguments")])),
      ("additionalProperties", Json.bool(False{}))
    ]))
  ]))

# ----------------------------------------------------------------------------
# 9. Zero-Axiom Kernel Self-Verification Theorems
# ----------------------------------------------------------------------------

def sample_kick_spec() -> ActionSpec:
  ActionSpec{
    "kick",
    "Apply a 12-term A_4 Hurwitz compass shell kick",
    "/action/spin/kick",
    [
      FieldSchema{"shell", "string", "Shell name (T3, T5, T7)", True{}},
      FieldSchema{"steps", "number", "Iteration count", False{}},
      FieldSchema{"dry_run", "boolean", "Preview without mutating", False{}}
    ]
  }

def sample_spin_page() -> Page:
  Page{
    "n://spin",
    "Spin World",
    [
      TextBlock{"Bloch=(0,0,1)"},
      ImageBlock{"image/svg+xml", "PHN2Zz48L3N2Zz4="}
    ],
    [sample_kick_spec()]
  }

def proof_redirect_wire() ->
  {encode_redirect_json("n://spin") == "{\"redirect\":\"n://spin\"}" : String}:
  {==}

def proof_error_wire() ->
  {encode_error_json("bad request") == "{\"error\":\"bad request\"}" : String}:
  {==}

def proof_page_wire_exact() ->
  {encode_page_json(sample_spin_page()) ==
    "{\"version\":1,\"content\":[{\"type\":\"text\",\"text\":\"Bloch=(0,0,1)\"},{\"type\":\"image\",\"mimeType\":\"image/svg+xml\",\"data\":\"PHN2Zz48L3N2Zz4=\"}],\"actions\":[{\"name\":\"kick\",\"description\":\"Apply a 12-term A_4 Hurwitz compass shell kick\",\"href\":\"/action/spin/kick\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"shell\":{\"type\":\"string\",\"description\":\"Shell name (T3, T5, T7)\"},\"steps\":{\"type\":\"number\",\"description\":\"Iteration count\"},\"dry_run\":{\"type\":\"boolean\",\"description\":\"Preview without mutating\"}},\"required\":[\"shell\"],\"additionalProperties\":false}}]}"
    : String}:
  {==}

def proof_sample_page_valid() ->
  B.PAnd<&2, &2,
    {validate_page(sample_spin_page()) == True{} : Bool},
    {validate_page_json(encode_page_json(sample_spin_page())) == True{} : Bool}>:
  B.AndIntro{{==}, {==}}

def validated_field_or(res: Result<&2, &2, String, Map<&2, String>>, key: String) -> String:
  match res:
    case Fail{_}:
      ""
    case Done{m}:
      map_get_str(m, key, "")

def proof_validate_args_matrix() ->
  B.PAnd<&2, &2,
    {validated_field_or(validate_action_args(sample_kick_spec(), "{\"shell\":\"T3\",\"steps\":2,\"dry_run\":true}"), "shell") == "T3" : String},
    B.PAnd<&2, &2,
      {validated_field_or(validate_action_args(sample_kick_spec(), "{\"shell\":\"T3\",\"steps\":2,\"dry_run\":true}"), "dry_run") == "true" : String},
      B.PAnd<&2, &2,
        {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_spec(), "{}")) == True{} : Bool},
        B.PAnd<&2, &2,
          {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_spec(), "{\"shell\":42}")) == True{} : Bool},
          B.PAnd<&2, &2,
            {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_spec(), "{\"shell\":\"T3\",\"extra\":true}")) == True{} : Bool},
            B.PAnd<&2, &2,
              {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_spec(), "{\"shell\":\"T3\",\"shell\":\"T5\"}")) == True{} : Bool},
              B.PAnd<&2, &2,
                {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_spec(), "[1,2,3]")) == True{} : Bool},
                {Result.is_fail(&2, &2, String, Map<&2, String>, validate_action_args(sample_kick_spec(), "{not-json")) == True{} : Bool}>>>>>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}}}}

def proof_routes_dual() ->
  B.PAnd<&2, &2,
    {parse_route("/home") == RouteHome{} : Route},
    B.PAnd<&2, &2,
      {parse_route("n://home") == RouteHome{} : Route},
      B.PAnd<&2, &2,
        {parse_route("n://spin") == RouteSpin{} : Route},
        B.PAnd<&2, &2,
          {parse_route("/spacetime") == RouteSpacetime{} : Route},
          B.PAnd<&2, &2,
            {parse_route("n://graph?mode=degree") == RouteGraph{} : Route},
            B.PAnd<&2, &2,
              {map_get_str(parse_route_query("n://graph?mode=degree"), "mode", "") == "degree" : String},
              B.PAnd<&2, &2,
                {parse_route("/category") == RouteCategory{} : Route},
                B.PAnd<&2, &2,
                  {parse_route("n://ledger") == RouteLedger{} : Route},
                  B.PAnd<&2, &2,
                    {parse_route("/action/spin/kick") == RouteAction{"spin", "kick"} : Route},
                    B.PAnd<&2, &2,
                      {parse_route("n://action/graph/load") == RouteAction{"graph", "load"} : Route},
                      {parse_route("//evil.test/spin") == RouteUnknown{"//evil.test/spin"} : Route}>>>>>>>>>>:
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}}}}}}}

def proof_vim_cmds() ->
  B.PAnd<&2, &2,
    {parse_vim_cmd(":o n://spin") == CmdOpen{"n://spin"} : VimCmd},
    B.PAnd<&2, &2,
      {parse_vim_cmd(":kick T3 \"two words\" --steps=2") == CmdAction{"kick", ["T3", "two words", "--steps=2"]} : VimCmd},
      {parse_vim_cmd("   ") == CmdEmpty{} : VimCmd}>>:
  B.AndIntro{{==}, B.AndIntro{{==}, {==}}}
