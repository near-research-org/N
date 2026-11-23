#ifndef N_BLOB_H
#define N_BLOB_H

#include <fcntl.h>

enum { RT_BLOB_LIMIT = 4 * 1024 * 1024, RT_BLOB_DEPTH = 256, RT_BLOB_RECORD = 5 };
static const unsigned char rt_blob_magic[] = {'N', 'O', 'B', 'J', 0, '\r', '\n', 1};

/* The header is followed by one tree in preorder. Each record contains a
   one-byte kind and a little-endian u32 byte length or child count. */
typedef struct {
    const unsigned char *next;
    size_t remaining;
} NBlobReader;

static inline FILE *rt_blob_open(NText path, off_t *size) {
    int descriptor = open(path, O_RDONLY | O_NONBLOCK);
    if (descriptor < 0) return NULL;
    struct stat info;
    if (fstat(descriptor, &info) == 0 && S_ISREG(info.st_mode)) {
        FILE *input = fdopen(descriptor, "rb");
        if (input) {
            *size = info.st_size;
            return input;
        }
    }
    close(descriptor);
    return NULL;
}

static inline bool rt_is_blob(NText path) {
    off_t size;
    FILE *input = rt_blob_open(path, &size);
    if (!input) return false;
    /* The NUL distinguishes this family from source, even with a bad version. */
    unsigned char prefix[5];
    bool matches = size >= (off_t)sizeof(prefix) &&
        fread(prefix, 1, sizeof(prefix), input) == sizeof(prefix) &&
        memcmp(prefix, rt_blob_magic, sizeof(prefix)) == 0;
    fclose(input);
    return matches;
}

static inline NTree rt_blob_decode(NBlobReader *reader, unsigned depth) {
    if (depth > RT_BLOB_DEPTH) rt_fail("N object nesting exceeds 256 levels.");
    if (reader->remaining < RT_BLOB_RECORD) rt_fail("Truncated N object record.");
    const unsigned char *bytes = reader->next;
    unsigned kind = bytes[0];
    uint32_t extent = (uint32_t)bytes[1] | ((uint32_t)bytes[2] << 8) |
        ((uint32_t)bytes[3] << 16) | ((uint32_t)bytes[4] << 24);
    reader->next += RT_BLOB_RECORD;
    reader->remaining -= RT_BLOB_RECORD;

    if (kind == 2) {
        if (extent > reader->remaining / RT_BLOB_RECORD)
            rt_fail("Truncated N object form.");
        NTree form = rt_form();
        for (uint32_t i = 0; i < extent; ++i)
            rt_append(form, rt_blob_decode(reader, depth + 1));
        return form;
    }
    if (kind > 1) rt_fail("Unknown N object node kind.");
    if (extent > reader->remaining) rt_fail("Truncated N object text.");
    if (!rt_source_utf8(reader->next, extent)) rt_fail("Invalid UTF-8 in N object.");
    char *value = rt_allocate((size_t)extent + 1);
    memcpy(value, reader->next, extent);
    value[extent] = '\0';
    reader->next += extent;
    reader->remaining -= extent;
    return rt_node(kind, value);
}

static inline NTree rt_read_blob(NText path) {
    off_t size;
    FILE *input = rt_blob_open(path, &size);
    if (!input) rt_fail(rt_join("Cannot open N object: ", path));
    if (size > RT_BLOB_LIMIT) rt_fail("N object exceeds the 4 MiB size limit.");
    if (size < (off_t)sizeof(rt_blob_magic)) rt_fail("Invalid N object header.");
    size_t length = (size_t)size;
    unsigned char *bytes = rt_allocate(length + 1);
    size_t read = fread(bytes, 1, length + 1, input);
    bool failed = ferror(input);
    if (fclose(input) != 0 || failed || read != length)
        rt_fail(rt_join("Cannot read a consistent N object: ", path));
    size_t prefix_size = sizeof(rt_blob_magic) - 1;
    if (memcmp(bytes, rt_blob_magic, prefix_size) != 0)
        rt_fail("Invalid N object header.");
    if (bytes[prefix_size] != rt_blob_magic[prefix_size])
        rt_fail("Unsupported N object format version.");
    NBlobReader reader = {bytes + sizeof(rt_blob_magic), length - sizeof(rt_blob_magic)};
    NTree value = rt_blob_decode(&reader, 0);
    if (reader.remaining) rt_fail("Trailing bytes in N object.");
    free(bytes);
    return value;
}

static inline bool rt_blob_encode(FILE *out, NTree value, size_t *remaining, unsigned depth) {
    if (!value || depth > RT_BLOB_DEPTH || *remaining < RT_BLOB_RECORD ||
        value->kind < 0 || value->kind > 2) return false;
    bool form = value->kind == 2;
    if (form ? (value->count && !value->items) : !value->text) return false;
    size_t extent = form ? value->count : strlen(value->text);
    *remaining -= RT_BLOB_RECORD;
    if (extent > (form ? *remaining / RT_BLOB_RECORD : *remaining)) return false;
    const unsigned char record[] = {
        (unsigned char)value->kind, (unsigned char)extent, (unsigned char)(extent >> 8),
        (unsigned char)(extent >> 16), (unsigned char)(extent >> 24),
    };
    if (fwrite(record, 1, sizeof(record), out) != sizeof(record)) return false;
    if (form) {
        for (size_t i = 0; i < extent; ++i)
            if (!rt_blob_encode(out, value->items[i], remaining, depth + 1)) return false;
        return true;
    }
    *remaining -= extent;
    return rt_source_utf8((const unsigned char *)value->text, extent) &&
        fwrite(value->text, 1, extent, out) == extent;
}

static inline bool rt_write_blob(NText path, NTree value) {
    char *temporary = (char *)rt_join(path, ".tmp.XXXXXX");
    int descriptor = mkstemp(temporary);
    if (descriptor < 0) {
        free(temporary);
        return false;
    }
    FILE *out = fdopen(descriptor, "wb");
    bool complete = false;
    if (out) {
        size_t remaining = RT_BLOB_LIMIT - sizeof(rt_blob_magic);
        bool written = fwrite(rt_blob_magic, 1, sizeof(rt_blob_magic), out) == sizeof(rt_blob_magic) &&
            rt_blob_encode(out, value, &remaining, 0);
        complete = fclose(out) == 0 && written;
    } else {
        close(descriptor);
    }
    if (complete) complete = rename(temporary, path) == 0;
    if (!complete) unlink(temporary);
    free(temporary);
    return complete;
}

#endif
