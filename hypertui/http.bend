import Base

# ============================================================================
# Theory of N (`ToN`) - Pure HTTP/1.1 Loopback Server (`hypertui/http.bend`)
#
# 100% pure, zero-axiom, total Bend 2 HTTP/1.1 request parser, content
# negotiation, response formatter, query-parameter map decoder, and bounded
# TCP server built directly on Bend 2 `Base` TCP sockets (`TCP.listen`,
# `TCP.accept`, `TCP.recv`, `TCP.poll`, `TCP.send`, `Socket.close`,
# `Listener.close`).
#
# Upgrades over `tools/http.bend`:
#   - `HttpReq` carries `host: String` extracted from the `Host:` header
#     (defaulting to `""`) plus `req_host(req)` and `req_origin(req, fallback)`
#     so same-origin HyperTUI URLs always match the live request origin.
#   - Binary-tree fuel server loops (`serve_loop_state_bin`,
#     `serve_port_state_bin`, and stateless `serve_loop_bin`, `serve_port_bin`)
#     where `depth = 0n` serves 1 request and `depth = 1n+d` runs two
#     sequential `d`-depth subloops (`depth = 20n` serves 2^20 = 1,048,576
#     requests with only 20 recursion frames and zero `Nat` memory bloat;
#     `listener` is closed cleanly only at the outermost wrapper).
#   - Full query percent-decoding (`+` -> space, `%20` -> space, `%2B` -> `+`,
#     `%2F` -> `/`, `%3A` -> `:`, `%3D` -> `=`, `%26` -> `&`, general `%XX`)
#     and `query_params_map(query: String) -> Map<&2, String>`.
#
# Bend 2 affine/termination notes:
#   - `Listener` and `Socket` are linear handles (`Type`), so `serve_once`
#     returns `IO(Listener & Bool)` and `serve_loop_state_bin` returns
#     `IO(Listener & S)` to thread `Listener` linearly without premature close.
#   - Closures are affine (`Kind(&1)`), so multi-request loops take their
#     handler as a leading template parameter `~handler` and structurally
#     recurse on `Nat` (`max_reqs` or binary `depth`) for mandatory
#     termination checking.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Core HTTP/1.1 Data Types & Accessors
# ----------------------------------------------------------------------------

type HttpReq is Data:
  HttpReq{
    method: String,
    path: String,
    query: String,
    host: String,
    accept: String,
    body: String
  }

type HttpRes is Data:
  HttpRes{status: U32, status_text: String, content_type: String, body: String}

def req_method(req: HttpReq) -> String:
  HttpReq{method, path, query, host, accept, body} = req
  method

def req_path(req: HttpReq) -> String:
  HttpReq{method, path, query, host, accept, body} = req
  path

def req_query(req: HttpReq) -> String:
  HttpReq{method, path, query, host, accept, body} = req
  query

def req_host(req: HttpReq) -> String:
  HttpReq{method, path, query, host, accept, body} = req
  host

def req_accept(req: HttpReq) -> String:
  HttpReq{method, path, query, host, accept, body} = req
  accept

def req_body(req: HttpReq) -> String:
  HttpReq{method, path, query, host, accept, body} = req
  body

def when_bool(-A: Type, cond: Bool, on_true: Unit -> A, on_false: Unit -> A) -> A:
  match cond:
    case True{}:
      on_true(Unit{})
    case False{}:
      on_false(Unit{})

def origin_has_scheme(+s: String) -> Bool:
  +low = String.to_lower(s)
  Bool.or(String.starts_with(low, "http://"), String.starts_with(low, "https://"))

def origin_default_scheme(+fallback_origin: String) -> String:
  +low = String.to_lower(fallback_origin)
  Bool.pick(String, String.starts_with(low, "https://"), "https://", "http://")

# Derives the normalized request origin (e.g. "http://127.0.0.1:7777") from
# `req.host`, falling back to `fallback_origin` when `Host:` is absent.
def req_origin(req: HttpReq, +fallback_origin: String) -> String:
  +h = String.to_lower(String.trim(req_host(req)))
  when_bool(String, String.is_empty(h),
    _u => fallback_origin,
    _u => when_bool(String, origin_has_scheme(h),
      _u2 => h,
      _u2 => origin_default_scheme(fallback_origin) ++ h))

# ----------------------------------------------------------------------------
# 2. UTF-8 Wire Byte Length & Pure String Splitting Primitives
# ----------------------------------------------------------------------------

# Exact UTF-8 byte count matching Bend 2's `io_utf8` wire encoder in `TCP.send`.
def char_utf8_len(c: Char) -> U32:
  match c:
    case Chr{+x}:
      Bool.pick(U32, U32.is_lt(x, 128), 1,
        Bool.pick(U32, U32.is_lt(x, 2048), 2,
          Bool.pick(U32, U32.is_lt(x, 65536), 3, 4)))

def utf8_byte_len.go(s: String, acc: U32) -> U32:
  match s:
    case SNil{}:
      acc
    case SCon{c, t}:
      utf8_byte_len.go(t, U32.add(acc, char_utf8_len(c)))

def utf8_byte_len(s: String) -> U32:
  utf8_byte_len.go(s, 0)

# Splits a string at the FIRST occurrence of character code `stop`.
# Returns `Some{(before, after)}` if found, `None{}` otherwise.
def split_first_char.go(s: String, +stop: U32, acc: String, hit: Bool) ->
  Maybe<&1, String & String>:
  match s:
    case SNil{}:
      match hit:
        case True{}:
          Some{(String.reverse(String.drop(acc, 1n)), SNil{})}
        case False{}:
          None{}
    case SCon{Chr{+c}, t}:
      match hit:
        case True{}:
          Some{(String.reverse(String.drop(acc, 1n)), SCon{Chr{c}, t})}
        case False{}:
          split_first_char.go(t, stop, SCon{Chr{c}, acc}, U32.is_eq(c, stop))

def split_first_char(s: String, stop: U32) -> Maybe<&1, String & String>:
  split_first_char.go(s, stop, SNil{}, False{})

# 5-state DFA matching "\r\n\r\n" in O(n) with a single structural recursion.
type Sep4 is Data:
  Sep4_0{}
  Sep4_1{}
  Sep4_2{}
  Sep4_3{}
  Sep4_Hit{}

def sep4_step(st: Sep4, +c: U32) -> Sep4:
  match st:
    case Sep4_0{}:
      Bool.pick(Sep4, U32.is_eq(c, 13), Sep4_1{}, Sep4_0{})
    case Sep4_1{}:
      Bool.pick(Sep4, U32.is_eq(c, 10), Sep4_2{},
        Bool.pick(Sep4, U32.is_eq(c, 13), Sep4_1{}, Sep4_0{}))
    case Sep4_2{}:
      Bool.pick(Sep4, U32.is_eq(c, 13), Sep4_3{}, Sep4_0{})
    case Sep4_3{}:
      Bool.pick(Sep4, U32.is_eq(c, 10), Sep4_Hit{},
        Bool.pick(Sep4, U32.is_eq(c, 13), Sep4_1{}, Sep4_0{}))
    case Sep4_Hit{}:
      Sep4_Hit{}

def split_crlf2.go(s: String, st: Sep4, acc: String) ->
  Maybe<&1, String & String>:
  match s:
    case SNil{}:
      match st:
        case Sep4_Hit{}:
          Some{(String.reverse(String.drop(acc, 4n)), SNil{})}
        case _:
          None{}
    case SCon{Chr{+c}, t}:
      match st:
        case Sep4_Hit{}:
          Some{(String.reverse(String.drop(acc, 4n)), SCon{Chr{c}, t})}
        case other:
          split_crlf2.go(t, sep4_step(other, c), SCon{Chr{c}, acc})

def split_crlf2(s: String) -> Maybe<&1, String & String>:
  split_crlf2.go(s, Sep4_0{}, SNil{})

# 3-state DFA matching "\n\n" fallback for LF-only requests.
type Sep2 is Data:
  Sep2_0{}
  Sep2_1{}
  Sep2_Hit{}

def sep2_step(st: Sep2, +c: U32) -> Sep2:
  match st:
    case Sep2_0{}:
      Bool.pick(Sep2, U32.is_eq(c, 10), Sep2_1{}, Sep2_0{})
    case Sep2_1{}:
      Bool.pick(Sep2, U32.is_eq(c, 10), Sep2_Hit{}, Sep2_0{})
    case Sep2_Hit{}:
      Sep2_Hit{}

def split_lf2.go(s: String, st: Sep2, acc: String) ->
  Maybe<&1, String & String>:
  match s:
    case SNil{}:
      match st:
        case Sep2_Hit{}:
          Some{(String.reverse(String.drop(acc, 2n)), SNil{})}
        case _:
          None{}
    case SCon{Chr{+c}, t}:
      match st:
        case Sep2_Hit{}:
          Some{(String.reverse(String.drop(acc, 2n)), SCon{Chr{c}, t})}
        case other:
          split_lf2.go(t, sep2_step(other, c), SCon{Chr{c}, acc})

def split_lf2(s: String) -> Maybe<&1, String & String>:
  split_lf2.go(s, Sep2_0{}, SNil{})

def split_header_body_maybe.alt(+raw: String, m: Maybe<&1, String & String>) ->
  Maybe<&1, String & String>:
  match m:
    case Some{hb}:
      Some{hb}
    case None{}:
      split_lf2(raw)

def split_header_body_maybe(raw: String) -> Maybe<&1, String & String>:
  +r = raw
  split_header_body_maybe.alt(r, split_crlf2(r))

def split_header_body.unpack(+raw: String, m: Maybe<&1, String & String>) ->
  String & String:
  match m:
    case Some{hb}:
      hb
    case None{}:
      (raw, "")

def split_header_body(raw: String) -> String & String:
  +r = raw
  split_header_body.unpack(r, split_header_body_maybe(r))

# ----------------------------------------------------------------------------
# 3. Pure HTTP/1.1 Request Parser & Query Parameter Utilities
# ----------------------------------------------------------------------------

def split_target.go(+t: String, m: Maybe<&1, String & String>) ->
  String & String:
  match m:
    case Some{pq}:
      pq
    case None{}:
      (t, "")

def split_target(+target: String) -> String & String:
  split_target.go(target, split_first_char(target, 63))

def pair_with_method(method: String, pq: String & String) ->
  String & String & String:
  (path, query) = pq
  (method, path, query)

def parse_request_target.go(
  method: String, +trimmed: String, m: Maybe<&1, String & String>
) -> String & String & String:
  match m:
    case Some{(target, ver)}:
      pair_with_method(method, split_target(target))
    case None{}:
      pair_with_method(method, split_target(trimmed))

def parse_request_target(method: String, rest: String) ->
  String & String & String:
  +trimmed = String.trim_start(rest)
  parse_request_target.go(method, trimmed, split_first_char(trimmed, 32))

def parse_request_line.go(
  +trimmed: String, m: Maybe<&1, String & String>
) -> String & String & String:
  match m:
    case Some{(method, rest)}:
      parse_request_target(method, rest)
    case None{}:
      (trimmed, "", "")

def parse_request_line(line: String) -> String & String & String:
  +trimmed = String.trim(line)
  parse_request_line.go(trimmed, split_first_char(trimmed, 32))

def join_header_val(acc: String, +val: String) -> String:
  +a = acc
  Bool.pick(String, String.is_empty(a), val, a ++ ", " ++ val)

def match_header_line.go(
  +target_lower: String, m: Maybe<&1, String & String>
) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{(k, v)}:
      Bool.pick(Maybe<&2, String>,
        String.eq(String.to_lower(String.trim(k)), target_lower),
        Some{String.trim(v)},
        None{})

def match_header_line(line: String, +target_lower: String) ->
  Maybe<&2, String>:
  match_header_line.go(target_lower, split_first_char(line, 58))

def find_header_joined.add(acc: String, m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      acc
    case Some{v}:
      join_header_val(acc, v)

def find_header_joined.go(
  lines: List<&2, String>, +target_lower: String, acc: String
) -> String:
  match lines:
    case Nil{}:
      acc
    case h <> t:
      find_header_joined.go(t, target_lower,
        find_header_joined.add(acc, match_header_line(h, target_lower)))

def find_header_joined(lines: List<&2, String>, +target_lower: String) ->
  String:
  find_header_joined.go(lines, target_lower, "")

def find_header_first(lines: List<&2, String>, +target_lower: String) ->
  Maybe<&2, String>:
  match lines:
    case Nil{}:
      None{}
    case h <> t:
      Maybe.or(&2, String,
        match_header_line(h, target_lower),
        find_header_first(t, target_lower))

def build_http_req(
  mpq: String & String & String, host: String, accept: String, body: String
) -> HttpReq:
  (method, path, query) = mpq
  HttpReq{method, path, query, host, accept, body}

def parse_http_lines(lines: List<&2, String>, body: String) -> HttpReq:
  match lines:
    case Nil{}:
      HttpReq{"", "", "", "", "", body}
    case req_line <> +hdr_lines:
      build_http_req(
        parse_request_line(req_line),
        Maybe.default(&2, String, find_header_first(hdr_lines, "host"), ""),
        find_header_joined(hdr_lines, "accept"),
        body)

def parse_http_request.go(hb: String & String) -> HttpReq:
  (head, body) = hb
  parse_http_lines(String.lines(head), body)

def parse_http_request(raw: String) -> HttpReq:
  parse_http_request.go(split_header_body(raw))

def parse_u32_default(m: Maybe<&2, String>) -> U32:
  match m:
    case None{}:
      0
    case Some{s}:
      Maybe.default(&2, U32, U32.read(String.trim(s)), 0)

def parse_content_length_lines(lines: List<&2, String>) -> U32:
  match lines:
    case Nil{}:
      0
    case _req_line <> hdr_lines:
      parse_u32_default(find_header_first(hdr_lines, "content-length"))

def parse_content_length(head: String) -> U32:
  parse_content_length_lines(String.lines(head))

# Percent-decoding for query strings (`+` -> space, `%XX` -> byte, matching
# `hypertui-mcp/main.swift`'s `%20`, `%2B`, `%2F`, `%3A`, `%3D`, `%26`, `%XX`
# query encoding as well as standard form `+` encoding).
def hex_val(+c: U32) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>,
    Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57)),
    Some{U32.sub(c, 48)},
    Bool.pick(Maybe<&2, U32>,
      Bool.and(U32.is_ge(c, 97), U32.is_le(c, 102)),
      Some{U32.sub(c, 87)},
      Bool.pick(Maybe<&2, U32>,
        Bool.and(U32.is_ge(c, 65), U32.is_le(c, 70)),
        Some{U32.sub(c, 55)},
        None{})))

type PctSt is Data:
  PctLit{}
  PctHi{}
  PctLo{hi_char: Char, hi_val: U32}

def url_decode.lit(+c: U32, acc: String, is_pct: Bool, is_plus: Bool) ->
  PctSt & String:
  match is_pct:
    case True{}:
      (PctHi{}, acc)
    case False{}:
      match is_plus:
        case True{}:
          (PctLit{}, SCon{Chr{32}, acc})
        case False{}:
          (PctLit{}, SCon{Chr{c}, acc})

def url_decode.hi(+c: U32, m: Maybe<&2, U32>, acc: String) ->
  PctSt & String:
  match m:
    case Some{h}:
      (PctLo{Chr{c}, h}, acc)
    case None{}:
      url_decode.lit(c, SCon{Chr{37}, acc}, U32.is_eq(c, 37), U32.is_eq(c, 43))

def url_decode.lo(
  hi_char: Char, +hi_val: U32, +c: U32, m: Maybe<&2, U32>, acc: String
) -> PctSt & String:
  match m:
    case Some{lo}:
      (PctLit{}, SCon{Chr{U32.add(U32.mul(hi_val, 16), lo)}, acc})
    case None{}:
      url_decode.lit(c, SCon{hi_char, SCon{Chr{37}, acc}}, U32.is_eq(c, 37), U32.is_eq(c, 43))

def url_decode.step(st: PctSt, +c: U32, acc: String) -> PctSt & String:
  match st:
    case PctLit{}:
      url_decode.lit(c, acc, U32.is_eq(c, 37), U32.is_eq(c, 43))
    case PctHi{}:
      url_decode.hi(c, hex_val(c), acc)
    case PctLo{hi_char, hi_val}:
      url_decode.lo(hi_char, hi_val, c, hex_val(c), acc)

def url_decode.flush(st: PctSt, acc: String) -> String:
  match st:
    case PctLit{}:
      String.reverse(acc)
    case PctHi{}:
      String.reverse(SCon{Chr{37}, acc})
    case PctLo{hi_char, _hi_val}:
      String.reverse(SCon{hi_char, SCon{Chr{37}, acc}})

def url_decode.step.of(sa: PctSt & String, +c: U32) -> PctSt & String:
  (st, acc) = sa
  url_decode.step(st, c, acc)

def url_decode.flush.of(sa: PctSt & String) -> String:
  (st, acc) = sa
  url_decode.flush(st, acc)

def url_decode.go(s: String, sa: PctSt & String) -> String:
  match s:
    case SNil{}:
      url_decode.flush.of(sa)
    case SCon{Chr{c}, t}:
      url_decode.go(t, url_decode.step.of(sa, c))

def url_decode(s: String) -> String:
  url_decode.go(s, (PctLit{}, SNil{}))

def match_query_entry.go(
  +entry: String, +key: String, m: Maybe<&1, String & String>
) -> Maybe<&2, String>:
  match m:
    case Some{(k, v)}:
      Bool.pick(Maybe<&2, String>,
        String.eq(url_decode(k), key),
        Some{url_decode(v)},
        None{})
    case None{}:
      Bool.pick(Maybe<&2, String>,
        String.eq(url_decode(entry), key),
        Some{""},
        None{})

def match_query_entry(+entry: String, +key: String) -> Maybe<&2, String>:
  when_bool(Maybe<&2, String>, String.is_empty(entry),
    _u => None{},
    _u => match_query_entry.go(entry, key, split_first_char(entry, 61)))

def query_param.go(entries: List<&2, String>, +key: String) ->
  Maybe<&2, String>:
  match entries:
    case Nil{}:
      None{}
    case h <> t:
      Maybe.or(&2, String,
        match_query_entry(h, key),
        query_param.go(t, key))

def query_param(query: String, key: String) -> Maybe<&2, String>:
  +q = query
  +k = key
  when_bool(Maybe<&2, String>, String.is_empty(q),
    _u => None{},
    _u => query_param.go(String.split(q, '&'), k))

def insert_query_kv(+dk: String, dv: String, +acc: Map<&2, String>) -> Map<&2, String>:
  when_bool(Map<&2, String>, String.is_empty(dk),
    _u => acc,
    _u => Map.set(&2, String, acc, dk, dv))

def insert_query_entry.go(
  +entry: String, m: Maybe<&1, String & String>, acc: Map<&2, String>
) -> Map<&2, String>:
  match m:
    case Some{(k, v)}:
      insert_query_kv(url_decode(k), url_decode(v), acc)
    case None{}:
      insert_query_kv(url_decode(entry), "", acc)

def insert_query_entry(+entry: String, +acc: Map<&2, String>) -> Map<&2, String>:
  when_bool(Map<&2, String>, String.is_empty(entry),
    _u => acc,
    _u => insert_query_entry.go(entry, split_first_char(entry, 61), acc))

def query_params_map.go(
  entries: List<&2, String>, acc: Map<&2, String>
) -> Map<&2, String>:
  match entries:
    case Nil{}:
      acc
    case h <> t:
      query_params_map.go(t, insert_query_entry(h, acc))

# Parses all `k=v&k2=v2` query pairs into a decoded `Map<&2, String>`.
def query_params_map(query: String) -> Map<&2, String>:
  +q = query
  when_bool(Map<&2, String>, String.is_empty(q),
    _u => Map.new(&2, String),
    _u => query_params_map.go(String.split(q, '&'), Map.new(&2, String)))

# ----------------------------------------------------------------------------
# 4. Content Negotiation (`wants_html`)
# ----------------------------------------------------------------------------

# Parses up to 3 fractional digits into a weight 0..999 (`"5"` -> 500, `"05"` -> 50).
def parse_q_frac(s: String, +place: U32, +acc: U32) -> U32:
  match s:
    case SNil{}:
      acc
    case SCon{+c, t}:
      Bool.pick(U32,
        Bool.and(Char.is_digit(c), U32.is_gt(place, 0)),
        parse_q_frac(t, U32.div(place, 10),
          U32.add(acc, U32.mul(U32.sub(Char.to_u32(c), 48), place))),
        acc)

def parse_q_after_zero(rest: String) -> U32:
  match rest:
    case SNil{}:
      0
    case SCon{Chr{46}, frac}:
      parse_q_frac(frac, 100, 0)
    case _:
      0

def parse_q_value.go(s: String) -> U32:
  match s:
    case SNil{}:
      1000
    case SCon{Chr{49}, rest}:
      1000
    case SCon{Chr{48}, rest}:
      parse_q_after_zero(rest)
    case SCon{Chr{46}, frac}:
      parse_q_frac(frac, 100, 0)
    case _:
      1000

def parse_q_value(s: String) -> U32:
  parse_q_value.go(String.trim(s))

def match_q_param.go(m: Maybe<&1, String & String>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{(k, v)}:
      Bool.pick(Maybe<&2, U32>,
        String.eq(String.trim(k), "q"),
        Some{parse_q_value(v)},
        None{})

def match_q_param(param: String) -> Maybe<&2, U32>:
  match_q_param.go(split_first_char(param, 61))

def media_range_q(params: List<&2, String>) -> U32:
  match params:
    case Nil{}:
      1000
    case h <> t:
      Maybe.default(&2, U32,
        match_q_param(h),
        media_range_q(t))

def accept_entry_weights(
  parts: List<&2, String>, +html_q: U32, +htui_q: U32
) -> U32 & U32:
  match parts:
    case Nil{}:
      (html_q, htui_q)
    case media_raw <> params:
      +media = String.trim(media_raw)
      +q = media_range_q(params)
      +next_html = Bool.pick(U32,
        String.eq(media, "text/html"), U32.max(html_q, q), html_q)
      +next_htui = Bool.pick(U32,
        String.eq(media, "application/vnd.hypertui+json"), U32.max(htui_q, q), htui_q)
      (next_html, next_htui)

def accept_entry_weights.of(
  parts: List<&2, String>, hw: U32 & U32
) -> U32 & U32:
  (html_q, htui_q) = hw
  accept_entry_weights(parts, html_q, htui_q)

def accept_weights(ranges: List<&2, String>, hw: U32 & U32) -> U32 & U32:
  match ranges:
    case Nil{}:
      hw
    case h <> t:
      accept_weights(t, accept_entry_weights.of(String.split(h, ';'), hw))

def wants_html.cmp(hw: U32 & U32) -> Bool:
  (+html_q, htui_q) = hw
  Bool.and(U32.is_gt(html_q, 0), U32.is_gt(html_q, htui_q))

# Returns `True{}` iff `Accept` explicitly accepts `text/html` (q > 0) with a
# strictly higher quality weight than `application/vnd.hypertui+json` (so ties
# and `hypertui-mcp` requests select HyperTUI JSON, while browsers get HTML).
def wants_html(req: HttpReq) -> Bool:
  HttpReq{method, path, query, host, accept, body} = req
  wants_html.cmp(accept_weights(String.split(String.to_lower(accept), ','), (0, 0)))

# ----------------------------------------------------------------------------
# 5. Pure HTTP/1.1 Response Formatter & Convenience Constructors
# ----------------------------------------------------------------------------

def status_text_for(status: U32) -> String:
  +s = status
  Bool.pick(String, U32.is_eq(s, 200), "OK",
    Bool.pick(String, U32.is_eq(s, 201), "Created",
      Bool.pick(String, U32.is_eq(s, 204), "No Content",
        Bool.pick(String, U32.is_eq(s, 400), "Bad Request",
          Bool.pick(String, U32.is_eq(s, 403), "Forbidden",
            Bool.pick(String, U32.is_eq(s, 404), "Not Found",
              Bool.pick(String, U32.is_eq(s, 405), "Method Not Allowed",
                Bool.pick(String, U32.is_eq(s, 500), "Internal Server Error",
                  Bool.pick(String, U32.is_eq(s, 503), "Service Unavailable",
                    Bool.pick(String, U32.is_lt(s, 300), "OK",
                      Bool.pick(String, U32.is_lt(s, 500), "Bad Request",
                        "Internal Server Error")))))))))))

def format_http_response(res: HttpRes) -> String:
  HttpRes{status, status_text, content_type, +body} = res
  "HTTP/1.1 " ++ U32.show(status) ++ " " ++ status_text ++ "\r\n"
    ++ "Content-Type: " ++ content_type ++ "\r\n"
    ++ "Content-Length: " ++ U32.show(utf8_byte_len(body)) ++ "\r\n"
    ++ "Connection: close\r\n"
    ++ "Access-Control-Allow-Origin: *\r\n"
    ++ "\r\n"
    ++ body

def res_hypertui(json: String) -> HttpRes:
  HttpRes{200, "OK", "application/vnd.hypertui+json", json}

def res_html(html: String) -> HttpRes:
  HttpRes{200, "OK", "text/html; charset=utf-8", html}

def res_json(status: U32, json: String) -> HttpRes:
  +s = status
  HttpRes{s, status_text_for(s), "application/json", json}

def res_not_found(msg: String) -> HttpRes:
  HttpRes{404, "Not Found", "text/plain; charset=utf-8", msg}

def res_text(status: U32, text: String) -> HttpRes:
  +s = status
  HttpRes{s, status_text_for(s), "text/plain; charset=utf-8", text}

def res_cors_preflight() -> HttpRes:
  HttpRes{204, "No Content", "text/plain", ""}

# ----------------------------------------------------------------------------
# 6. Bounded, Total Loopback TCP HTTP/1.1 Server (`Base` Sockets)
# ----------------------------------------------------------------------------

def http_request_complete.check(m: Maybe<&1, String & String>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{(head, body)}:
      U32.is_ge(utf8_byte_len(body), parse_content_length(head))

def http_request_complete(buf: String) -> Bool:
  http_request_complete.check(split_header_body_maybe(buf))

def recv_http_chunk(
  empty: Bool,
  sock: Socket,
  buf: String,
  more: String,
  rest: Socket -> String -> IO(Socket & Maybe<&2, String>)
) -> IO(Socket & Maybe<&2, String>):
  match empty:
    case True{}:
      IO.pure(Socket & Maybe<&2, String>, (sock, Some{buf}))
    case False{}:
      rest(sock, buf ++ more)

def recv_http_polled(
  polled: Socket & Result<&1, &1, U32 & String, Maybe<&1, String>>,
  buf: String,
  rest: Socket -> String -> IO(Socket & Maybe<&2, String>)
) -> IO(Socket & Maybe<&2, String>):
  (sock, r) = polled
  match r:
    case Fail{(code, msg)}:
      IO.pure(Socket & Maybe<&2, String>, (sock, Some{buf}))
    case Done{maybe_chunk}:
      match maybe_chunk:
        case None{}:
          IO.pure(Socket & Maybe<&2, String>, (sock, Some{buf}))
        case Some{+chunk}:
          recv_http_chunk(String.is_empty(chunk), sock, buf, chunk, rest)

def recv_http_step.if(
  done: Bool,
  sock: Socket,
  buf: String,
  rest: Socket -> String -> IO(Socket & Maybe<&2, String>)
) -> IO(Socket & Maybe<&2, String>):
  match done:
    case True{}:
      IO.pure(Socket & Maybe<&2, String>, (sock, Some{buf}))
    case False{}:
      do IO<Socket & Maybe<&2, String>>:
        polled : Socket & Result<&1, &1, U32 & String, Maybe<&1, String>> <- TCP.poll(sock, 65536, 2000)
        recv_http_polled(polled, buf, rest)

def recv_http_step(
  sock: Socket,
  +buf: String,
  rest: Socket -> String -> IO(Socket & Maybe<&2, String>)
) -> IO(Socket & Maybe<&2, String>):
  recv_http_step.if(http_request_complete(buf), sock, buf, rest)

def recv_http_more(fuel: Nat, sock: Socket, buf: String) ->
  IO(Socket & Maybe<&2, String>):
  match fuel:
    case 0n:
      IO.pure(Socket & Maybe<&2, String>, (sock, Some{buf}))
    case 1n+f:
      recv_http_step(sock, buf, s => b => recv_http_more(f, s, b))

def recv_http_first_nonempty(empty: Bool, sock: Socket, first: String) ->
  IO(Socket & Maybe<&2, String>):
  match empty:
    case True{}:
      IO.pure(Socket & Maybe<&2, String>, (sock, None{}))
    case False{}:
      recv_http_more(32n, sock, first)

def recv_http_first(
  got: Socket & Result<&1, &1, U32 & String, String>
) -> IO(Socket & Maybe<&2, String>):
  (sock, r) = got
  match r:
    case Fail{(code, msg)}:
      IO.pure(Socket & Maybe<&2, String>, (sock, None{}))
    case Done{+first}:
      recv_http_first_nonempty(String.is_empty(first), sock, first)

def recv_http(sock: Socket) -> IO(Socket & Maybe<&2, String>):
  do IO<Socket & Maybe<&2, String>>:
    got : Socket & Result<&1, &1, U32 & String, String> <- TCP.recv(sock, 65536)
    recv_http_first(got)

def finish_send(
  sent: Socket & Result<&1, &1, U32 & String, Unit>
) -> IO(Bool):
  (sock, r) = sent
  do IO<Bool>:
    Socket.close(sock)
    return Result.is_done(&1, &1, U32 & String, Unit, r)

def handle_client.got(
  got: Socket & Maybe<&2, String>,
  handler: HttpReq -> IO(HttpRes)
) -> IO(Bool):
  (sock, maybe_raw) = got
  match maybe_raw:
    case None{}:
      do IO<Bool>:
        Socket.close(sock)
        return False{}
    case Some{raw}:
      do IO<Bool>:
        res : HttpRes <- handler(parse_http_request(raw))
        sent : Socket & Result<&1, &1, U32 & String, Unit> <- TCP.send(sock, format_http_response(res))
        finish_send(sent)

def handle_client(sock: Socket, handler: HttpReq -> IO(HttpRes)) -> IO(Bool):
  do IO<Bool>:
    got : Socket & Maybe<&2, String> <- recv_http(sock)
    handle_client.got(got, handler)

def serve_accepted(
  accepted: Listener & Result<&1, &1, U32 & String, Socket>,
  handler: HttpReq -> IO(HttpRes)
) -> IO(Listener & Bool):
  (listener, res) = accepted
  match res:
    case Fail{(code, msg)}:
      IO.pure(Listener & Bool, (listener, False{}))
    case Done{sock}:
      do IO<Listener & Bool>:
        ok : Bool <- handle_client(sock, handler)
        return (listener, ok)

# Accepts and serves a single HTTP/1.1 connection, closing the client socket
# and returning `(listener, ok)` so the caller retains ownership of `listener`.
def serve_once(listener: Listener, handler: HttpReq -> IO(HttpRes)) ->
  IO(Listener & Bool):
  do IO<Listener & Bool>:
    accepted : Listener & Result<&1, &1, U32 & String, Socket> <- TCP.accept(listener)
    serve_accepted(accepted, handler)

def serve_step.next(
  step: Listener & Bool,
  rest: Listener -> IO(Unit)
) -> IO(Unit):
  (listener2, ok) = step
  rest(listener2)

def serve_step(
  listener: Listener,
  handler: HttpReq -> IO(HttpRes),
  rest: Listener -> IO(Unit)
) -> IO(Unit):
  do IO<Unit>:
    step : Listener & Bool <- serve_once(listener, handler)
    serve_step.next(step, rest)

# Serves up to `max_reqs` HTTP/1.1 requests on `listener`, then closes it.
def serve_loop(
  ~handler: HttpReq -> IO(HttpRes),
  max_reqs: Nat,
  listener: Listener
) -> IO(Unit):
  match max_reqs:
    case 0n:
      Listener.close(listener)
    case 1n+rem:
      serve_step(listener, handler, l => serve_loop(~handler, rem, l))

# Listens on `port`, serves up to `max_reqs` HTTP/1.1 requests, then closes.
def serve_port(
  ~handler: HttpReq -> IO(HttpRes),
  port: U32,
  max_reqs: Nat
) -> IO(Unit):
  do IO<Unit>:
    listener : Listener <- IO.try(Listener, TCP.listen(port))
    serve_loop(~handler, max_reqs, listener)

# Binary-tree fuel stateless server loop: `depth = 0n` serves 1 request,
# `depth = 1n+d` runs two sequential `d`-depth subloops (2^depth requests).
def serve_once_l.drop(step: Listener & Bool) -> IO(Listener):
  (listener2, _ok) = step
  IO.pure(Listener, listener2)

def serve_once_l(
  listener: Listener,
  handler: HttpReq -> IO(HttpRes)
) -> IO(Listener):
  do IO<Listener>:
    step : Listener & Bool <- serve_once(listener, handler)
    serve_once_l.drop(step)

def serve_loop_bin(
  ~handler: HttpReq -> IO(HttpRes),
  +depth: Nat,
  listener: Listener
) -> IO(Listener):
  match depth:
    case 0n:
      serve_once_l(listener, handler)
    case 1n+d:
      do IO<Listener>:
        l1 : Listener <- serve_loop_bin(~handler, d, listener)
        serve_loop_bin(~handler, d, l1)

def serve_port_bin(
  ~handler: HttpReq -> IO(HttpRes),
  port: U32,
  +depth: Nat
) -> IO(Unit):
  do IO<Unit>:
    listener : Listener <- IO.try(Listener, TCP.listen(port))
    l_end : Listener <- serve_loop_bin(~handler, depth, listener)
    Listener.close(l_end)

# ----------------------------------------------------------------------------
# 7. Stateful Server Variants (Linear Fuel & Binary-Tree Fuel `2^depth`)
# ----------------------------------------------------------------------------

def handle_client_state.send(
  -S: Type,
  sock: Socket,
  out: S & HttpRes
) -> IO(S & Bool):
  (state2, res) = out
  do IO<S & Bool>:
    sent : Socket & Result<&1, &1, U32 & String, Unit> <- TCP.send(sock, format_http_response(res))
    ok : Bool <- finish_send(sent)
    return (state2, ok)

def handle_client_state.got(
  -S: Type,
  got: Socket & Maybe<&2, String>,
  state: S,
  handler: S -> HttpReq -> IO(S & HttpRes)
) -> IO(S & Bool):
  (sock, maybe_raw) = got
  match maybe_raw:
    case None{}:
      do IO<S & Bool>:
        Socket.close(sock)
        return (state, False{})
    case Some{raw}:
      do IO<S & Bool>:
        out : S & HttpRes <- handler(state, parse_http_request(raw))
        handle_client_state.send(S, sock, out)

def handle_client_state(
  -S: Type,
  sock: Socket,
  state: S,
  handler: S -> HttpReq -> IO(S & HttpRes)
) -> IO(S & Bool):
  do IO<S & Bool>:
    got : Socket & Maybe<&2, String> <- recv_http(sock)
    handle_client_state.got(S, got, state, handler)

def serve_accepted_state.pack(
  -S: Type,
  listener: Listener,
  out: S & Bool
) -> IO(Listener & S & Bool):
  (state2, ok) = out
  IO.pure(Listener & S & Bool, (listener, state2, ok))

def serve_accepted_state(
  -S: Type,
  accepted: Listener & Result<&1, &1, U32 & String, Socket>,
  state: S,
  handler: S -> HttpReq -> IO(S & HttpRes)
) -> IO(Listener & S & Bool):
  (listener, res) = accepted
  match res:
    case Fail{(code, msg)}:
      IO.pure(Listener & S & Bool, (listener, state, False{}))
    case Done{sock}:
      do IO<Listener & S & Bool>:
        out : S & Bool <- handle_client_state(S, sock, state, handler)
        serve_accepted_state.pack(S, listener, out)

def serve_once_state(
  -S: Type,
  listener: Listener,
  state: S,
  handler: S -> HttpReq -> IO(S & HttpRes)
) -> IO(Listener & S & Bool):
  do IO<Listener & S & Bool>:
    accepted : Listener & Result<&1, &1, U32 & String, Socket> <- TCP.accept(listener)
    serve_accepted_state(S, accepted, state, handler)

def serve_step_state.next(
  -S: Type,
  step: Listener & S & Bool,
  rest: Listener -> S -> IO(S)
) -> IO(S):
  (listener2, state2, ok) = step
  rest(listener2, state2)

def serve_step_state(
  -S: Type,
  listener: Listener,
  state: S,
  handler: S -> HttpReq -> IO(S & HttpRes),
  rest: Listener -> S -> IO(S)
) -> IO(S):
  do IO<S>:
    step : Listener & S & Bool <- serve_once_state(S, listener, state, handler)
    serve_step_state.next(S, step, rest)

def serve_loop_state(
  ~S: Type,
  ~handler: S -> HttpReq -> IO(S & HttpRes),
  max_reqs: Nat,
  listener: Listener,
  state: S
) -> IO(S):
  match max_reqs:
    case 0n:
      do IO<S>:
        Listener.close(listener)
        return state
    case 1n+rem:
      serve_step_state(S, listener, state, handler,
        l => s => serve_loop_state(~S, ~handler, rem, l, s))

def serve_port_state(
  ~S: Type,
  ~handler: S -> HttpReq -> IO(S & HttpRes),
  port: U32,
  max_reqs: Nat,
  state: S
) -> IO(S):
  do IO<S>:
    listener : Listener <- IO.try(Listener, TCP.listen(port))
    serve_loop_state(~S, ~handler, max_reqs, listener, state)

# Binary-tree fuel stateful server loop:
#   - `depth = 0n` serves exactly 1 request and returns `(listener, state')`.
#   - `depth = 1n+d` runs two sequential `d`-depth subloops, serving 2^depth
#     requests in `depth` stack frames (`depth = 20n` => 1,048,576 requests
#     with zero `Nat` memory bloat).
#   - Does NOT close `listener`; `serve_port_state_bin` closes it cleanly once
#     at the outermost boundary.
def serve_once_state_ls.drop(
  -S: Type,
  step: Listener & S & Bool
) -> IO(Listener & S):
  (listener2, state2, _ok) = step
  IO.pure(Listener & S, (listener2, state2))

def serve_once_state_ls(
  -S: Type,
  listener: Listener,
  state: S,
  handler: S -> HttpReq -> IO(S & HttpRes)
) -> IO(Listener & S):
  do IO<Listener & S>:
    step : Listener & S & Bool <- serve_once_state(S, listener, state, handler)
    serve_once_state_ls.drop(S, step)

def serve_bin_then(
  -S: Type,
  mid: Listener & S,
  rest: Listener -> S -> IO(Listener & S)
) -> IO(Listener & S):
  (listener2, state2) = mid
  rest(listener2, state2)

def serve_loop_state_bin(
  ~S: Type,
  ~handler: S -> HttpReq -> IO(S & HttpRes),
  +depth: Nat,
  listener: Listener,
  state: S
) -> IO(Listener & S):
  match depth:
    case 0n:
      serve_once_state_ls(S, listener, state, handler)
    case 1n+d:
      do IO<Listener & S>:
        mid : Listener & S <- serve_loop_state_bin(~S, ~handler, d, listener, state)
        serve_bin_then(S, mid, l => s => serve_loop_state_bin(~S, ~handler, d, l, s))

def finish_serve_bin(
  -S: Type,
  out: Listener & S
) -> IO(S):
  (listener, state) = out
  do IO<S>:
    Listener.close(listener)
    return state

def serve_port_state_bin(
  ~S: Type,
  ~handler: S -> HttpReq -> IO(S & HttpRes),
  port: U32,
  +depth: Nat,
  state: S
) -> IO(S):
  do IO<S>:
    listener : Listener <- IO.try(Listener, TCP.listen(port))
    out : Listener & S <- serve_loop_state_bin(~S, ~handler, depth, listener, state)
    finish_serve_bin(S, out)

# ----------------------------------------------------------------------------
# 8. Kernel-Verified Zero-Axiom Self-Checks (Parser, Negotiation, Formatting)
# ----------------------------------------------------------------------------

def check_parse_get() ->
  {parse_http_request("GET /spin?shell=T3 HTTP/1.1\r\nHost: 127.0.0.1\r\nAcCePt: text/html\r\n\r\n")
   == HttpReq{"GET", "/spin", "shell=T3", "127.0.0.1", "text/html", ""} : HttpReq}:
  {==}

def check_parse_host_origin() ->
  {req_origin(
    parse_http_request("GET /atlas HTTP/1.1\r\nHost: 127.0.0.1:7777\r\nAccept: application/vnd.hypertui+json\r\n\r\n"),
    "http://127.0.0.1:8080")
   == "http://127.0.0.1:7777" : String}:
  {==}

def check_parse_origin_fallback() ->
  {req_origin(
    parse_http_request("GET / HTTP/1.1\r\nAccept: application/vnd.hypertui+json\r\n\r\n"),
    "http://127.0.0.1:7777")
   == "http://127.0.0.1:7777" : String}:
  {==}

def check_parse_post_body() ->
  {parse_http_request("POST /cmd HTTP/1.1\r\nAccept: application/vnd.hypertui+json\r\nContent-Length: 9\r\n\r\n{\"a\":123}")
   == HttpReq{"POST", "/cmd", "", "", "application/vnd.hypertui+json", "{\"a\":123}"} : HttpReq}:
  {==}

def check_wants_html_browser() ->
  {wants_html(HttpReq{"GET", "/", "", "127.0.0.1:7777", "text/html,application/xhtml+xml,*/*;q=0.8", ""})
   == True{} : Bool}:
  {==}

def check_wants_html_hypertui() ->
  {wants_html(HttpReq{"GET", "/", "", "127.0.0.1:7777", "application/vnd.hypertui+json, text/html;q=0.5", ""})
   == False{} : Bool}:
  {==}

def check_wants_html_tie_prefers_hypertui() ->
  {wants_html(HttpReq{"GET", "/", "", "127.0.0.1:7777", "text/html, application/vnd.hypertui+json", ""})
   == False{} : Bool}:
  {==}

def check_wants_html_explicit_html_wins() ->
  {wants_html(HttpReq{"GET", "/", "", "127.0.0.1:7777", "text/html;q=1.0, application/vnd.hypertui+json;q=0.5", ""})
   == True{} : Bool}:
  {==}

def check_wants_html_wildcard() ->
  {wants_html(HttpReq{"GET", "/", "", "127.0.0.1:7777", "*/*", ""})
   == False{} : Bool}:
  {==}

def check_format_hypertui() ->
  {format_http_response(res_hypertui("{\"ok\":true}"))
   == "HTTP/1.1 200 OK\r\nContent-Type: application/vnd.hypertui+json\r\nContent-Length: 11\r\nConnection: close\r\nAccess-Control-Allow-Origin: *\r\n\r\n{\"ok\":true}"
   : String}:
  {==}

def check_format_utf8_len() ->
  {utf8_byte_len("β=9/4") == 6 : U32}:
  {==}

def check_format_not_found() ->
  {format_http_response(res_not_found("missing"))
   == "HTTP/1.1 404 Not Found\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 7\r\nConnection: close\r\nAccess-Control-Allow-Origin: *\r\n\r\nmissing"
   : String}:
  {==}

def check_request_complete_partial_post() ->
  {http_request_complete("POST /x HTTP/1.1\r\nContent-Length: 5\r\n\r\nhi") == False{} : Bool}:
  {==}

def check_request_complete_full_post() ->
  {http_request_complete("POST /x HTTP/1.1\r\nContent-Length: 5\r\n\r\nhello") == True{} : Bool}:
  {==}

def check_query_param_decode() ->
  {query_param("a=1&cmd=%3Ao+n%3A%2F%2Fspin", "cmd") == Some{":o n://spin"} : Maybe<&2, String>}:
  {==}

def check_url_decode_hypertui_escapes() ->
  {url_decode("a+b%20c%2Bd%2Fe%3Af%3Dg%26h%7E") == "a b c+d/e:f=g&h~" : String}:
  {==}

def check_url_decode_lowercase_hex() ->
  {url_decode("%2b%2f%3a%3d%26%20+") == "+/:=&  " : String}:
  {==}

def check_map_get.snd(pr: Map<&2, String> & String) -> String:
  (_m, v) = pr
  v

def check_map_get(m: Map<&2, String>, k: String) -> String:
  check_map_get.snd(Map.get(String, "", m, k))

def check_map_has.snd(pr: Map<&2, String> & Bool) -> Bool:
  (_m, b) = pr
  b

def check_map_has(m: Map<&2, String>, k: String) -> Bool:
  check_map_has.snd(Map.has(&2, String, m, k))

def check_query_params_map_a() ->
  {check_map_get(query_params_map("q=hello+world&expr=1%2B2%3D3%264%2F5%3A6&sp=%20ok"), "q")
   == "hello world" : String}:
  {==}

def check_query_params_map_expr() ->
  {check_map_get(query_params_map("q=hello+world&expr=1%2B2%3D3%264%2F5%3A6&sp=%20ok"), "expr")
   == "1+2=3&4/5:6" : String}:
  {==}

def check_query_params_map_sp() ->
  {check_map_get(query_params_map("q=hello+world&expr=1%2B2%3D3%264%2F5%3A6&sp=%20ok"), "sp")
   == " ok" : String}:
  {==}

def check_query_params_map_bare_and_empty() ->
  {check_map_has(query_params_map("flag&&k=v&"), "flag") == True{} : Bool}:
  {==}

# Instantiation checks ensuring template loops (linear & binary-tree fuel) type-check cleanly.
def ping_handler(req: HttpReq) -> IO(HttpRes):
  +r = req
  Bool.pick(IO(HttpRes),
    wants_html(r),
    IO.pure(HttpRes, res_html("<h1>ToN: " ++ req_path(r) ++ "</h1>")),
    IO.pure(HttpRes, res_hypertui("{\"uri\":\"" ++ req_origin(r, "http://127.0.0.1:7777") ++ req_path(r) ++ "\"}")))

def ping_state_handler(n: U32, req: HttpReq) -> IO(U32 & HttpRes):
  +next = U32.add(n, 1)
  IO.pure(U32 & HttpRes, (next, res_json(200, "{\"count\":" ++ U32.show(next) ++ "}")))

def check_serve_port_inst(port: U32) -> IO(Unit):
  serve_port(~ping_handler, port, 1n)

def check_serve_port_bin_inst(port: U32) -> IO(Unit):
  serve_port_bin(~ping_handler, port, 20n)

def check_serve_port_state_inst(port: U32) -> IO(U32):
  serve_port_state(~U32, ~ping_state_handler, port, 1n, 0)

def check_serve_port_state_bin_inst(port: U32) -> IO(U32):
  serve_port_state_bin(~U32, ~ping_state_handler, port, 20n, 0)
