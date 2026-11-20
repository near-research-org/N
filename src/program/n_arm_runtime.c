/* Export the native runtime to N programs whose LLVM IR calls the C ABI. */
#include "n_program.h"

NText nrt_read(NText path) { return rt_read(path); }
bool nrt_write(NText path, NText text) { return rt_write(path, text); }
bool nrt_is_blob(NText path) { return rt_is_blob(path); }
NTree nrt_read_blob(NText path) { return rt_read_blob(path); }
bool nrt_write_blob(NText path, NTree value) { return rt_write_blob(path, value); }
bool nrt_same_file(NText first, NText second) { return rt_same_file(first, second); }

NInt nrt_len(NText text) { return rt_len(text); }
NInt nrt_byte(NText text, NInt index) { return rt_byte(text, index); }
NText nrt_slice(NText text, NInt start, NInt end) { return rt_slice(text, start, end); }
NText nrt_join(NText left, NText right) { return rt_join(left, right); }
NText nrt_quote(NText text) { return rt_quote(text); }
bool nrt_same(NText left, NText right) { return rt_same(left, right); }
NText nrt_decimal(NInt value) { return rt_decimal(value); }
NInt nrt_integer(NText text) { return rt_integer(text); }
NText nrt_char(NInt byte) { return rt_char(byte); }
NInt nrt_next(NText text, NInt start) { return rt_next(text, start); }
bool nrt_letter(NText glyph) { return rt_letter(glyph); }
NInt nrt_print(NText message) { return rt_print(message); }

NTree nrt_form(void) { return rt_form(); }
NTree nrt_atom(NText text) { return rt_atom(text); }
NTree nrt_string(NText text) { return rt_string(text); }
NTree nrt_append(NTree form, NTree item) { return rt_append(form, item); }
NInt nrt_kind(NTree node) { return rt_kind(node); }
NInt nrt_size(NTree node) { return rt_size(node); }
NTree nrt_at(NTree node, NInt index) { return rt_at(node, index); }
NText nrt_text(NTree node) { return rt_text(node); }
NText nrt_concat(NTree form) { return rt_concat(form); }

NInt nrt_add(NInt left, NInt right) { return rt_add(left, right); }
NInt nrt_sub(NInt left, NInt right) { return rt_sub(left, right); }
NInt nrt_mul(NInt left, NInt right) { return rt_mul(left, right); }

_Noreturn NInt nrt_fail(NText message) { rt_fail(message); }
