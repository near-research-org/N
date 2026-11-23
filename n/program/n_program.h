#ifndef N_PROGRAM_H
#define N_PROGRAM_H

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/stat.h>

typedef int64_t NInt;
typedef const char *NText;
typedef struct NNode *NTree;

struct NNode {
    NInt kind;
    NText text;
    NTree *items;
    size_t count;
    size_t capacity;
};

static inline _Noreturn NInt rt_fail(NText message) {
    fprintf(stderr, "%s\n", message);
    exit(2);
}

static inline NInt rt_print(NText message) {
    return puts(message) < 0 ? 2 : 0;
}

static inline void *rt_allocate(size_t size) {
    void *result = malloc(size);
    if (!result) rt_fail("Out of memory.");
    return result;
}

static inline NInt rt_len(NText text) {
    size_t length = strlen(text);
    if (length > INT64_MAX) rt_fail("Text is too long.");
    return (NInt)length;
}

static inline NInt rt_byte(NText text, NInt index) {
    if (index < 0 || index >= rt_len(text)) return -1;
    return (unsigned char)text[index];
}

static inline NText rt_slice(NText text, NInt start, NInt end) {
    if (start < 0 || end < start || end > rt_len(text))
        rt_fail("String slice out of range.");
    size_t length = (size_t)(end - start);
    char *result = rt_allocate(length + 1);
    memcpy(result, text + start, length);
    result[length] = '\0';
    return result;
}

static inline NText rt_join(NText left, NText right) {
    size_t a = strlen(left), b = strlen(right);
    if (a > SIZE_MAX - b - 1) rt_fail("Text is too long.");
    char *result = rt_allocate(a + b + 1);
    memcpy(result, left, a);
    memcpy(result + a, right, b + 1);
    return result;
}

static inline NText rt_quote(NText text) {
    size_t length = strlen(text);
    if (length > (SIZE_MAX - 3) / 4) rt_fail("Text is too long to quote.");
    char *quoted = rt_allocate(4 * length + 3);
    char *out = quoted;
    *out++ = '"';
    for (size_t i = 0; i < length; ++i) {
        unsigned char ch = (unsigned char)text[i];
        *out++ = '\\';
        *out++ = (char)('0' + (ch >> 6));
        *out++ = (char)('0' + ((ch >> 3) & 7));
        *out++ = (char)('0' + (ch & 7));
    }
    *out++ = '"';
    *out = '\0';
    return quoted;
}

static inline bool rt_same(NText left, NText right) {
    return strcmp(left, right) == 0;
}

static inline NText rt_decimal(NInt value) {
    char digits[sizeof("-9223372036854775808")];
    int length = snprintf(digits, sizeof(digits), "%" PRId64, value);
    return rt_slice(digits, 0, length);
}

static inline NInt rt_integer(NText text) {
    const char *digits = text + (text[0] == '-');
    if (!*digits) rt_fail("Expected a base-ten integer.");
    for (const char *p = digits; *p; ++p)
        if (*p < '0' || *p > '9') rt_fail("Expected a base-ten integer.");
    errno = 0;
    intmax_t value = strtoimax(text, NULL, 10);
    if (errno == ERANGE || value < INT64_MIN || value > INT64_MAX)
        rt_fail("Integer outside the signed 64-bit range.");
    return (NInt)value;
}

static inline NText rt_char(NInt byte) {
    if (byte < 1 || byte > 255) rt_fail("Expected a nonzero byte.");
    unsigned char *result = rt_allocate(2);
    result[0] = (unsigned char)byte;
    result[1] = 0;
    return (NText)result;
}

static inline NInt rt_add(NInt left, NInt right) {
    if ((right > 0 && left > INT64_MAX - right) ||
        (right < 0 && left < INT64_MIN - right))
        rt_fail("Integer outside the signed 64-bit range.");
    return left + right;
}

static inline NInt rt_sub(NInt left, NInt right) {
    if ((right > 0 && left < INT64_MIN + right) ||
        (right < 0 && left > INT64_MAX + right))
        rt_fail("Integer outside the signed 64-bit range.");
    return left - right;
}

static inline NInt rt_mul(NInt left, NInt right) {
    if ((left > 0 && (right > INT64_MAX / left || right < INT64_MIN / left)) ||
        (left < 0 && right > 0 && left < INT64_MIN / right) ||
        (left < 0 && right < 0 && left < INT64_MAX / right))
        rt_fail("Integer outside the signed 64-bit range.");
    return left * right;
}

static inline NTree rt_node(NInt kind, NText text) {
    NTree node = rt_allocate(sizeof(*node));
    *node = (struct NNode){.kind = kind, .text = text};
    return node;
}

static inline NTree rt_form(void) {
    return rt_node(2, NULL);
}

static inline NTree rt_atom(NText text) {
    return rt_node(0, text);
}

static inline NTree rt_string(NText text) {
    return rt_node(1, text);
}

static inline NInt rt_kind(NTree node) {
    return node->kind;
}

static inline NInt rt_size(NTree node) {
    if (node->kind != 2) rt_fail("Expected an AST form.");
    return (NInt)node->count;
}

static inline NTree rt_append(NTree form, NTree item) {
    if (form->kind != 2) rt_fail("Expected an AST form.");
    if (form->count == form->capacity) {
        if (form->capacity > SIZE_MAX / sizeof(*form->items) / 2)
            rt_fail("AST form is too large.");
        size_t capacity = form->capacity ? form->capacity * 2 : 8;
        NTree *items = realloc(form->items, capacity * sizeof(*items));
        if (!items) rt_fail("Out of memory.");
        form->items = items;
        form->capacity = capacity;
    }
    form->items[form->count++] = item;
    return form;
}

static inline NTree rt_at(NTree node, NInt index) {
    if (node->kind != 2 || index < 0 || index >= rt_size(node))
        rt_fail("AST index out of range.");
    return node->items[index];
}

static inline NText rt_text(NTree node) {
    if (node->kind == 2) rt_fail("Expected an AST atom or string.");
    return node->text;
}

static inline NTree rt_args(int argc, char **argv) {
    NTree args = rt_form();
    for (int i = 1; i < argc; ++i)
        rt_append(args, rt_string(argv[i]));
    return args;
}

/* Byte operations accept slices. Source files must contain complete UTF-8. */
static inline bool rt_source_utf8(const unsigned char *text, size_t size) {
    for (size_t i = 0; i < size;) {
        unsigned char first = text[i++];
        if (first == 0) return false;
        if (first < 0x80) continue;
        if (first < 0xC2 || first > 0xF4) return false;
        size_t tail = first < 0xE0 ? 1 : first < 0xF0 ? 2 : 3;
        if (tail > size - i) return false;
        unsigned char second = text[i];
        if ((first == 0xE0 && second < 0xA0) || (first == 0xED && second >= 0xA0) ||
            (first == 0xF0 && second < 0x90) || (first == 0xF4 && second >= 0x90))
            return false;
        for (size_t j = 0; j < tail; ++j)
            if ((text[i++] & 0xC0) != 0x80) return false;
    }
    return true;
}

static inline NInt rt_next(NText text, NInt start) {
    if (rt_byte(text, start) < 0) return start;
    NInt i = start + 1;
    while ((rt_byte(text, i) & 0xC0) == 0x80) ++i;
    return i;
}

static inline bool rt_letter(NText glyph) {
    static const uint32_t ranges[][2] = {
#include "n_letters.inc"
    };
    const unsigned char *bytes = (const unsigned char *)glyph;
    size_t length = strlen(glyph);
    if (length == 0 || length > 4 || !rt_source_utf8(bytes, length) ||
        rt_next(glyph, 0) != (NInt)length) return false;
    uint32_t value = bytes[0] & (length == 1 ? 0x7F : (0x7F >> length));
    for (size_t i = 1; i < length; ++i) value = (value << 6) | (bytes[i] & 0x3F);
    size_t low = 0, high = sizeof(ranges) / sizeof(*ranges);
    while (low < high) {
        size_t mid = low + (high - low) / 2;
        if (value < ranges[mid][0]) high = mid;
        else if (value > ranges[mid][1]) low = mid + 1;
        else return true;
    }
    return false;
}

static inline NText rt_concat(NTree form) {
    size_t count = (size_t)rt_size(form), length = 0;
    for (size_t i = 0; i < count; ++i) {
        size_t bytes = strlen(rt_text(form->items[i]));
        if (bytes >= SIZE_MAX - length) rt_fail("Text is too long.");
        length += bytes;
    }
    char *result = rt_allocate(length + 1), *out = result;
    for (size_t i = 0; i < count; ++i) {
        NText text = rt_text(form->items[i]);
        size_t bytes = strlen(text);
        memcpy(out, text, bytes);
        out += bytes;
    }
    *out = 0;
    return result;
}

static inline bool rt_same_file(NText first, NText second) {
    struct stat one, two;
    return rt_same(first, second) ||
        (stat(first, &one) == 0 && stat(second, &two) == 0 &&
         one.st_dev == two.st_dev && one.st_ino == two.st_ino);
}

static inline NText rt_read(NText path) {
    enum { SOURCE_LIMIT = 1024 * 1024 };
    FILE *input = fopen(path, "rb");
    if (!input) rt_fail(rt_join("Cannot open source: ", path));
    char *text = rt_allocate(SOURCE_LIMIT + 2);
    size_t size = fread(text, 1, SOURCE_LIMIT + 1, input);
    int failed = ferror(input);
    if (fclose(input) != 0 || failed)
        rt_fail(rt_join("Cannot read source: ", path));
    if (size > SOURCE_LIMIT || !rt_source_utf8((const unsigned char *)text, size))
        rt_fail("Expected a UTF-8 source file of at most 1 MiB without NUL bytes.");
    text[size] = '\0';
    return text;
}

static inline bool rt_write(NText path, NText text) {
    char *temporary = (char *)rt_join(path, ".tmp.XXXXXX");
    int descriptor = mkstemp(temporary);
    if (descriptor < 0) {
        free(temporary);
        return false;
    }
    FILE *out = fdopen(descriptor, "wb");
    bool complete = false;
    if (out) {
        size_t size = strlen(text);
        bool written = fwrite(text, 1, size, out) == size;
        complete = fclose(out) == 0 && written;
    } else {
        close(descriptor);
    }
    if (complete) complete = rename(temporary, path) == 0;
    if (!complete) unlink(temporary);
    free(temporary);
    return complete;
}

#include "n_blob.h"

#endif
