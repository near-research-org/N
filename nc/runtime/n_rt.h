#ifndef N_RT_H
#define N_RT_H

#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <unistd.h>
#include <fcntl.h>
#include <time.h>
#include <errno.h>
#include <sys/stat.h>
#include <sys/wait.h>

/* ============================================================================
 * N Self-Hosted Continuous Prover Runtime (`nc/runtime/n_rt.h`)
 *
 * Compact C17 runtime for compiled `.n` programs (both Stage-1 and Stage-2+):
 *   - Tagged `NVal` values (`NIL`, `BOOL`, `INT`, `FLOAT`, `STR`, `BIG`,
 *     `VEC`, `MAP`, `ADT`)
 *   - Exact arbitrary-precision `BigInt` (base 10^9 limbs: `add`, `sub`,
 *     `mul`, `div`, `mod`, `gcd`, `cmp`, `to_str`, `to_float`)
 *   - Dynamic `Vec` arrays and open-addressed FNV-1a `Map` string dictionaries
 *   - Algebraic data type constructors (`n_adt`, `n_adt_tag`, `n_adt_get`)
 *   - File IO, CLI args, and math primitives for 4D S^3 Riemannian CAD search
 * ============================================================================ */

typedef enum {
    NTAG_NIL   = 0,
    NTAG_BOOL  = 1,
    NTAG_INT   = 2,
    NTAG_FLOAT = 3,
    NTAG_STR   = 4,
    NTAG_BIG   = 5,
    NTAG_VEC   = 6,
    NTAG_MAP   = 7,
    NTAG_ADT   = 8
} NTag;

typedef struct NStr NStr;
typedef struct NBig NBig;
typedef struct NVec NVec;
typedef struct NMap NMap;
typedef struct NAdt NAdt;

typedef struct {
    int32_t tag;
    int32_t aux;
    union {
        int64_t i;
        double  f;
        void   *p;
    } u;
} NVal;

struct NStr {
    size_t len;
    uint64_t hash;
    char data[];
};

#define NBIG_BASE 1000000000ULL
struct NBig {
    int sign;     /* 0 for zero, +1 or -1 */
    size_t len;   /* number of base-10^9 limbs, little-endian */
    uint32_t d[];
};

struct NVec {
    size_t len;
    size_t cap;
    NVal *items;
};

typedef struct {
    NStr *key;
    NVal  val;
    bool  used;
} NMapEntry;

struct NMap {
    size_t len;
    size_t cap;
    NMapEntry *entries;
    NVec *order; /* deterministic insertion-order keys! */
};

struct NAdt {
    int32_t ctor_id;
    int32_t arity;
    NVal fields[];
};

/* Every payload carries its owner, including collection backing arrays.
 * calloc keeps fresh arena slices zero-filled. Released blocks are never
 * reused without clearing (maps depend on empty buckets being zero). */
typedef struct NArena NArena;
typedef struct NBlock {
    struct NBlock *next;
    size_t used, capacity;
    unsigned char data[];
} NBlock;
struct NArena { NArena *parent; NBlock *blocks; };
typedef struct {
    NArena *owner;
    uint64_t generation;
    void *copy;
} NAllocation;
static NArena *n_arena;
static uint64_t n_copy_generation;

static inline void *n_calloc(size_t size) {
    void *p = calloc(1, size);
    if (!p) { fprintf(stderr, "n_rt: out of memory (%zu bytes)\n", size); exit(1); }
    return p;
}

static inline void *n_alloc_in(NArena *owner, size_t sz) {
    if (sz > SIZE_MAX - sizeof(NAllocation) - 7 - sizeof(NBlock)) exit(70);
    size_t size = (sz + sizeof(NAllocation) + 7) & ~(size_t)7;
    NAllocation *header;
    if (owner) {
        NBlock *b = owner->blocks;
        if (!b || b->capacity - b->used < size) {
            size_t capacity = size > 65536 ? size : 65536;
            b = n_calloc(sizeof(NBlock) + capacity);
            b->capacity = capacity;
            b->next = owner->blocks;
            owner->blocks = b;
        }
        header = (NAllocation *)(b->data + b->used);
        b->used += size;
    } else {
        header = n_calloc(size);
    }
    header->owner = owner;
    return header + 1;
}

static inline void *n_alloc(size_t size) { return n_alloc_in(n_arena, size); }
static inline NAllocation *n_header(void *p) { return (NAllocation *)p - 1; }
static inline void n_free(void *p) {
    if (p && !n_header(p)->owner) free(n_header(p));
}

static inline NVal rt_begin_temp_allocations(void) {
    NArena *a = n_calloc(sizeof(NArena));
    a->parent = n_arena;
    n_arena = a;
    return (NVal){0};
}

static inline NVal rt_end_temp_allocations(void) {
    NArena *a = n_arena;
    if (!a) exit(70);
    n_arena = a->parent;
    while (a->blocks) {
        NBlock *b = a->blocks;
        a->blocks = b->next;
        free(b);
    }
    free(a);
    return (NVal){0};
}

static inline uint64_t n_hash_bytes(const char *s, size_t len) {
    uint64_t h = 1469598103934665603ULL;
    for (size_t i = 0; i < len; i++) {
        h ^= (uint8_t)s[i];
        h *= 1099511628211ULL;
    }
    return h ? h : 1ULL;
}

static inline NVal n_nil(void) { NVal v = {NTAG_NIL, 0, {.i = 0}}; return v; }
static inline NVal n_bool(bool b) { NVal v = {NTAG_BOOL, 0, {.i = b ? 1 : 0}}; return v; }
static inline NVal n_int(int64_t x) { NVal v = {NTAG_INT, 0, {.i = x}}; return v; }
static inline NVal n_float(double x) { NVal v = {NTAG_FLOAT, 0, {.f = x}}; return v; }

static inline NVal n_raw(NVal v) {
    int64_t bits;
    memcpy(&bits, &v.u, sizeof(bits));
    return n_int(bits);
}

static inline NStr *n_str_raw(const char *s, size_t len) {
    NStr *st = (NStr *)n_alloc(sizeof(NStr) + len + 1);
    st->len = len;
    if (len > 0) memcpy(st->data, s, len);
    st->data[len] = '\0';
    st->hash = n_hash_bytes(st->data, len);
    return st;
}

static inline NVal n_str_lit(const char *s) {
    NVal v = {NTAG_STR, 0, {.p = n_str_raw(s, strlen(s))}};
    return v;
}

static inline NVal n_str_n(const char *s, size_t len) {
    NVal v = {NTAG_STR, 0, {.p = n_str_raw(s, len)}};
    return v;
}

static inline bool n_truthy(NVal v) {
    if (v.tag == NTAG_BOOL) return v.u.i != 0;
    if (v.tag == NTAG_NIL)  return false;
    if (v.tag == NTAG_INT)  return v.u.i != 0;
    return true;
}

/* --- Equality & Arithmetic --- */
static inline bool n_eq_raw(NVal a, NVal b) {
    if (a.tag != b.tag) return false;
    switch (a.tag) {
        case NTAG_NIL:   return true;
        case NTAG_BOOL:
        case NTAG_INT:   return a.u.i == b.u.i;
        case NTAG_FLOAT: return a.u.f == b.u.f;
        case NTAG_STR: {
            NStr *sa = (NStr *)a.u.p, *sb = (NStr *)b.u.p;
            if (sa == sb) return true;
            if (sa->len != sb->len || sa->hash != sb->hash) return false;
            return memcmp(sa->data, sb->data, sa->len) == 0;
        }
        default: return a.u.p == b.u.p;
    }
}

static inline NVal n_eq(NVal a, NVal b)  { return n_bool(n_eq_raw(a, b)); }
static inline NVal n_neq(NVal a, NVal b) { return n_bool(!n_eq_raw(a, b)); }

static inline NVal n_str_concat(NVal a, NVal b) {
    NStr *sa = (NStr *)a.u.p, *sb = (NStr *)b.u.p;
    size_t n = sa->len + sb->len;
    NStr *st = (NStr *)n_alloc(sizeof(NStr) + n + 1);
    st->len = n;
    memcpy(st->data, sa->data, sa->len);
    memcpy(st->data + sa->len, sb->data, sb->len);
    st->data[n] = '\0';
    st->hash = n_hash_bytes(st->data, n);
    NVal v = {NTAG_STR, 0, {.p = st}};
    return v;
}

static inline NVal n_add(NVal a, NVal b) {
    if (a.tag == NTAG_STR && b.tag == NTAG_STR) return n_str_concat(a, b);
    if (a.tag == NTAG_FLOAT || b.tag == NTAG_FLOAT) {
        double fa = (a.tag == NTAG_FLOAT) ? a.u.f : (double)a.u.i;
        double fb = (b.tag == NTAG_FLOAT) ? b.u.f : (double)b.u.i;
        return n_float(fa + fb);
    }
    return n_int(a.u.i + b.u.i);
}

static inline NVal n_sub(NVal a, NVal b) {
    if (a.tag == NTAG_FLOAT || b.tag == NTAG_FLOAT) {
        double fa = (a.tag == NTAG_FLOAT) ? a.u.f : (double)a.u.i;
        double fb = (b.tag == NTAG_FLOAT) ? b.u.f : (double)b.u.i;
        return n_float(fa - fb);
    }
    return n_int(a.u.i - b.u.i);
}

static inline NVal n_mul(NVal a, NVal b) {
    if (a.tag == NTAG_FLOAT || b.tag == NTAG_FLOAT) {
        double fa = (a.tag == NTAG_FLOAT) ? a.u.f : (double)a.u.i;
        double fb = (b.tag == NTAG_FLOAT) ? b.u.f : (double)b.u.i;
        return n_float(fa * fb);
    }
    return n_int(a.u.i * b.u.i);
}

static inline NVal n_div(NVal a, NVal b) {
    if (a.tag == NTAG_FLOAT || b.tag == NTAG_FLOAT) {
        double fa = (a.tag == NTAG_FLOAT) ? a.u.f : (double)a.u.i;
        double fb = (b.tag == NTAG_FLOAT) ? b.u.f : (double)b.u.i;
        return n_float(fa / fb);
    }
    return n_int(a.u.i / b.u.i);
}

static inline NVal n_mod(NVal a, NVal b) { return n_int(a.u.i % b.u.i); }

static inline NVal n_neg(NVal a) {
    if (a.tag == NTAG_FLOAT) return n_float(-a.u.f);
    return n_int(-a.u.i);
}

static inline NVal n_not(NVal a) { return n_bool(!n_truthy(a)); }

static inline int n_num_cmp(NVal a, NVal b) {
    if (a.tag == NTAG_STR && b.tag == NTAG_STR) {
        NStr *sa = (NStr *)a.u.p, *sb = (NStr *)b.u.p;
        int c = strcmp(sa->data, sb->data);
        return c < 0 ? -1 : (c > 0 ? 1 : 0);
    }
    if (a.tag == NTAG_FLOAT || b.tag == NTAG_FLOAT) {
        double fa = (a.tag == NTAG_FLOAT) ? a.u.f : (double)a.u.i;
        double fb = (b.tag == NTAG_FLOAT) ? b.u.f : (double)b.u.i;
        return fa < fb ? -1 : (fa > fb ? 1 : 0);
    }
    return a.u.i < b.u.i ? -1 : (a.u.i > b.u.i ? 1 : 0);
}

static inline NVal n_lt(NVal a, NVal b) { return n_bool(n_num_cmp(a, b) <  0); }
static inline NVal n_le(NVal a, NVal b) { return n_bool(n_num_cmp(a, b) <= 0); }
static inline NVal n_gt(NVal a, NVal b) { return n_bool(n_num_cmp(a, b) >  0); }
static inline NVal n_ge(NVal a, NVal b) { return n_bool(n_num_cmp(a, b) >= 0); }

/* --- Vec Primitives --- */
static inline NVal vec_new(void) {
    NVec *v = (NVec *)n_alloc(sizeof(NVec));
    v->len = 0; v->cap = 8;
    v->items = (NVal *)n_alloc(sizeof(NVal) * v->cap);
    NVal r = {NTAG_VEC, 0, {.p = v}};
    return r;
}

static inline NVal vec_push(NVal rv, NVal x) {
    NVec *v = (NVec *)rv.u.p;
    if (v->len >= v->cap) {
        v->cap *= 2;
        NVal *items = n_alloc_in(n_header(v)->owner, sizeof(NVal) * v->cap);
        memcpy(items, v->items, sizeof(NVal) * v->len);
        n_free(v->items);
        v->items = items;
    }
    v->items[v->len++] = x;
    return rv;
}

static inline NVal vec_len(NVal rv) { return n_int((int64_t)((NVec *)rv.u.p)->len); }
static inline NVal vec_get(NVal rv, NVal idx) {
    NVec *v = (NVec *)rv.u.p;
    int64_t i = idx.u.i;
    if (i < 0 || (size_t)i >= v->len) {
        fprintf(stderr, "n_rt: vec_get index %lld out of bounds (len %zu)\n", (long long)i, v->len);
        exit(1);
    }
    return v->items[i];
}
static inline NVal vec_set(NVal rv, NVal idx, NVal x) {
    NVec *v = (NVec *)rv.u.p;
    int64_t i = idx.u.i;
    if (i < 0 || (size_t)i >= v->len) {
        fprintf(stderr, "n_rt: vec_set index %lld out of bounds (len %zu)\n", (long long)i, v->len);
        exit(1);
    }
    v->items[i] = x;
    return x;
}
static inline NVal vec_pop(NVal rv) {
    NVec *v = (NVec *)rv.u.p;
    if (v->len == 0) return n_nil();
    return v->items[--v->len];
}
static inline NVal vec_clone(NVal rv) {
    NVec *v = (NVec *)rv.u.p;
    NVec *nv = (NVec *)n_alloc(sizeof(NVec));
    nv->len = v->len;
    nv->cap = v->len > 8 ? v->len : 8;
    nv->items = (NVal *)n_alloc(sizeof(NVal) * nv->cap);
    if (v->len > 0) memcpy(nv->items, v->items, sizeof(NVal) * v->len);
    NVal r = {NTAG_VEC, 0, {.p = nv}};
    return r;
}

/* --- Deterministic Insertion-Order String Map --- */
static inline NVal map_new(void) {
    NMap *m = (NMap *)n_alloc(sizeof(NMap));
    m->len = 0; m->cap = 16;
    m->entries = (NMapEntry *)n_alloc(sizeof(NMapEntry) * m->cap);
    NVal ord = vec_new();
    m->order = (NVec *)ord.u.p;
    NVal r = {NTAG_MAP, 0, {.p = m}};
    return r;
}

static inline void n_map_grow(NMap *m) {
    size_t old_cap = m->cap;
    NMapEntry *old = m->entries;
    m->cap *= 2;
    m->entries = (NMapEntry *)n_alloc_in(n_header(m)->owner, sizeof(NMapEntry) * m->cap);
    size_t mask = m->cap - 1;
    for (size_t i = 0; i < old_cap; i++) {
        if (old[i].used) {
            size_t slot = (size_t)(old[i].key->hash & mask);
            while (m->entries[slot].used) slot = (slot + 1) & mask;
            m->entries[slot] = old[i];
        }
    }
    n_free(old);
}

static inline NVal map_set(NVal rm, NVal k, NVal val) {
    NMap *m = (NMap *)rm.u.p;
    NStr *ks = (NStr *)k.u.p;
    if ((m->len + 1) * 10 >= m->cap * 7) n_map_grow(m);
    size_t mask = m->cap - 1;
    size_t slot = (size_t)(ks->hash & mask);
    while (m->entries[slot].used) {
        NStr *ek = m->entries[slot].key;
        if (ek == ks || (ek->len == ks->len && ek->hash == ks->hash && memcmp(ek->data, ks->data, ks->len) == 0)) {
            m->entries[slot].val = val;
            return val;
        }
        slot = (slot + 1) & mask;
    }
    m->entries[slot].used = true;
    m->entries[slot].key = ks;
    m->entries[slot].val = val;
    m->len++;
    NVal ord_v = {NTAG_VEC, 0, {.p = m->order}};
    vec_push(ord_v, k);
    return val;
}

static inline NVal map_has(NVal rm, NVal k) {
    NMap *m = (NMap *)rm.u.p;
    NStr *ks = (NStr *)k.u.p;
    size_t mask = m->cap - 1;
    size_t slot = (size_t)(ks->hash & mask);
    while (m->entries[slot].used) {
        NStr *ek = m->entries[slot].key;
        if (ek == ks || (ek->len == ks->len && ek->hash == ks->hash && memcmp(ek->data, ks->data, ks->len) == 0))
            return n_bool(true);
        slot = (slot + 1) & mask;
    }
    return n_bool(false);
}

static inline NVal map_get(NVal rm, NVal k) {
    NMap *m = (NMap *)rm.u.p;
    NStr *ks = (NStr *)k.u.p;
    size_t mask = m->cap - 1;
    size_t slot = (size_t)(ks->hash & mask);
    while (m->entries[slot].used) {
        NStr *ek = m->entries[slot].key;
        if (ek == ks || (ek->len == ks->len && ek->hash == ks->hash && memcmp(ek->data, ks->data, ks->len) == 0))
            return m->entries[slot].val;
        slot = (slot + 1) & mask;
    }
    return n_nil();
}

static inline NVal map_keys(NVal rm) {
    NMap *m = (NMap *)rm.u.p;
    NVal ord_v = {NTAG_VEC, 0, {.p = m->order}};
    return vec_clone(ord_v);
}

/* --- Algebraic Data Types --- */
static inline NVal n_adt_make(int32_t ctor_id, int32_t arity, const NVal *fields) {
    NAdt *a = (NAdt *)n_alloc(sizeof(NAdt) + sizeof(NVal) * (size_t)(arity > 0 ? arity : 1));
    a->ctor_id = ctor_id;
    a->arity = arity;
    for (int32_t i = 0; i < arity; i++) a->fields[i] = fields[i];
    NVal r = {NTAG_ADT, ctor_id, {.p = a}};
    return r;
}

static inline int32_t n_adt_ctor(NVal v) {
    if (v.tag != NTAG_ADT) return -1;
    return ((NAdt *)v.u.p)->ctor_id;
}

static inline NVal n_adt_field(NVal v, int32_t idx) {
    return ((NAdt *)v.u.p)->fields[idx];
}

/* --- Arbitrary-Precision Signed BigInt (`NBig`, base 10^9) --- */
static inline NBig *nbig_alloc(size_t limbs) {
    NBig *b = (NBig *)n_alloc(sizeof(NBig) + sizeof(uint32_t) * (limbs ? limbs : 1));
    b->len = limbs;
    b->sign = 0;
    return b;
}

static inline NBig *nbig_trim(NBig *b) {
    while (b->len > 0 && b->d[b->len - 1] == 0) b->len--;
    if (b->len == 0) b->sign = 0;
    return b;
}

static inline NVal n_big_wrap(NBig *b) {
    nbig_trim(b);
    NVal v = {NTAG_BIG, 0, {.p = b}};
    return v;
}

static inline NBig *nbig_from_i64_raw(int64_t x) {
    if (x == 0) return nbig_alloc(0);
    int sign = x < 0 ? -1 : 1;
    uint64_t u = x < 0 ? (uint64_t)(-(x + 1)) + 1ULL : (uint64_t)x;
    uint32_t tmp[3];
    size_t n = 0;
    while (u > 0) {
        tmp[n++] = (uint32_t)(u % NBIG_BASE);
        u /= NBIG_BASE;
    }
    NBig *b = nbig_alloc(n);
    b->sign = sign;
    for (size_t i = 0; i < n; i++) b->d[i] = tmp[i];
    return b;
}

static inline NVal bi_from_int(NVal x) { return n_big_wrap(nbig_from_i64_raw(x.u.i)); }

static inline int nbig_cmp_abs(const NBig *a, const NBig *b) {
    if (a->len != b->len) return a->len < b->len ? -1 : 1;
    for (size_t i = a->len; i > 0; i--) {
        if (a->d[i-1] != b->d[i-1]) return a->d[i-1] < b->d[i-1] ? -1 : 1;
    }
    return 0;
}

static inline int nbig_cmp_raw(const NBig *a, const NBig *b) {
    if (a->sign != b->sign) return a->sign < b->sign ? -1 : 1;
    if (a->sign == 0) return 0;
    int c = nbig_cmp_abs(a, b);
    return a->sign > 0 ? c : -c;
}

static inline NBig *nbig_add_abs(const NBig *a, const NBig *b) {
    size_t m = a->len > b->len ? a->len : b->len;
    NBig *r = nbig_alloc(m + 1);
    uint64_t carry = 0;
    for (size_t i = 0; i < m; i++) {
        uint64_t s = carry + (i < a->len ? a->d[i] : 0) + (i < b->len ? b->d[i] : 0);
        r->d[i] = (uint32_t)(s % NBIG_BASE);
        carry = s / NBIG_BASE;
    }
    r->d[m] = (uint32_t)carry;
    r->sign = 1;
    return nbig_trim(r);
}

/* assumes |a| >= |b| */
static inline NBig *nbig_sub_abs(const NBig *a, const NBig *b) {
    NBig *r = nbig_alloc(a->len);
    int64_t borrow = 0;
    for (size_t i = 0; i < a->len; i++) {
        int64_t s = (int64_t)a->d[i] - (i < b->len ? (int64_t)b->d[i] : 0) - borrow;
        if (s < 0) { s += (int64_t)NBIG_BASE; borrow = 1; } else borrow = 0;
        r->d[i] = (uint32_t)s;
    }
    r->sign = 1;
    return nbig_trim(r);
}

static inline NBig *nbig_add_raw(const NBig *a, const NBig *b) {
    if (a->sign == 0) {
        NBig *r = nbig_alloc(b->len);
        r->sign = b->sign;
        if (b->len) memcpy(r->d, b->d, sizeof(uint32_t) * b->len);
        return r;
    }
    if (b->sign == 0) {
        NBig *r = nbig_alloc(a->len);
        r->sign = a->sign;
        if (a->len) memcpy(r->d, a->d, sizeof(uint32_t) * a->len);
        return r;
    }
    if (a->sign == b->sign) {
        NBig *r = nbig_add_abs(a, b);
        if (r->sign != 0) r->sign = a->sign;
        return r;
    }
    int c = nbig_cmp_abs(a, b);
    if (c == 0) return nbig_alloc(0);
    if (c > 0) {
        NBig *r = nbig_sub_abs(a, b);
        if (r->sign != 0) r->sign = a->sign;
        return r;
    } else {
        NBig *r = nbig_sub_abs(b, a);
        if (r->sign != 0) r->sign = b->sign;
        return r;
    }
}

static inline NBig *nbig_neg_raw(const NBig *a) {
    NBig *r = nbig_alloc(a->len);
    r->sign = -a->sign;
    if (a->len) memcpy(r->d, a->d, sizeof(uint32_t) * a->len);
    return r;
}

static inline NBig *nbig_mul_raw(const NBig *a, const NBig *b) {
    if (a->sign == 0 || b->sign == 0) return nbig_alloc(0);
    NBig *r = nbig_alloc(a->len + b->len);
    for (size_t i = 0; i < a->len; i++) {
        uint64_t carry = 0;
        uint64_t ai = a->d[i];
        for (size_t j = 0; j < b->len; j++) {
            uint64_t cur = r->d[i + j] + ai * (uint64_t)b->d[j] + carry;
            r->d[i + j] = (uint32_t)(cur % NBIG_BASE);
            carry = cur / NBIG_BASE;
        }
        r->d[i + b->len] += (uint32_t)carry;
    }
    r->sign = a->sign * b->sign;
    return nbig_trim(r);
}

/* Snapshot a graph into the permanent heap. Forward references preserve
 * sharing and cycles within this snapshot. Permanent nodes are borrowed. */
static NVal n_persist_copy(NVal v, uint64_t generation) {
    if (v.tag < NTAG_STR) return v;
    NAllocation *h = n_header(v.u.p);
    if (!h->owner) return v;
    if (h->generation == generation) { v.u.p = h->copy; return v; }
    NVal copy = v;
    switch (v.tag) {
    case NTAG_STR: {
        NStr *s = v.u.p;
        copy = n_str_n(s->data, s->len);
        break;
    }
    case NTAG_BIG: {
        NBig *b = v.u.p;
        size_t size = sizeof(NBig) + sizeof(uint32_t) * b->len;
        copy.u.p = n_alloc(size);
        memcpy(copy.u.p, b, size);
        break;
    }
    case NTAG_VEC: copy = vec_new(); break;
    case NTAG_MAP: copy = map_new(); break;
    case NTAG_ADT: {
        NAdt *a = v.u.p;
        copy = n_adt_make(a->ctor_id, a->arity, a->fields);
        break;
    }
    default: exit(70);
    }
    h->copy = copy.u.p;
    h->generation = generation;
    if (v.tag == NTAG_VEC) {
        NVec *a = v.u.p;
        for (size_t i = 0; i < a->len; ++i)
            vec_push(copy, n_persist_copy(a->items[i], generation));
    } else if (v.tag == NTAG_MAP) {
        NMap *m = v.u.p;
        for (size_t i = 0; i < m->order->len; ++i) {
            NVal key = m->order->items[i];
            map_set(copy, n_persist_copy(key, generation),
                    n_persist_copy(map_get(v, key), generation));
        }
    } else if (v.tag == NTAG_ADT) {
        NAdt *a = v.u.p, *dest = copy.u.p;
        for (int i = 0; i < a->arity; ++i)
            dest->fields[i] = n_persist_copy(a->fields[i], generation);
    }
    return copy;
}

static inline NVal rt_persist(NVal v) {
    NArena *saved = n_arena;
    if (!saved) return v;
    n_arena = NULL;
    if (!++n_copy_generation) exit(70);
    NVal result = n_persist_copy(v, n_copy_generation);
    n_arena = saved;
    return result;
}

/* Unsigned division/remainder |a| = q * |b| + rem via binary / Knuth D */
static inline void nbig_divmod_abs(const NBig *a, const NBig *b, NBig **q_out, NBig **r_out) {
    if (b->sign == 0) { fprintf(stderr, "n_rt: BigInt division by zero\n"); exit(1); }
    int cmp = nbig_cmp_abs(a, b);
    if (cmp < 0) {
        if (q_out) *q_out = nbig_alloc(0);
        if (r_out) {
            NBig *rem = nbig_alloc(a->len);
            rem->sign = a->sign ? 1 : 0;
            if (a->len) memcpy(rem->d, a->d, sizeof(uint32_t) * a->len);
            *r_out = rem;
        }
        return;
    }
    if (b->len == 1) {
        uint64_t div = b->d[0];
        NBig *q = nbig_alloc(a->len);
        uint64_t rem = 0;
        for (size_t i = a->len; i > 0; i--) {
            uint64_t cur = rem * NBIG_BASE + a->d[i - 1];
            q->d[i - 1] = (uint32_t)(cur / div);
            rem = cur % div;
        }
        q->sign = 1;
        nbig_trim(q);
        if (q_out) *q_out = q; else n_free(q);
        if (r_out) *r_out = nbig_from_i64_raw((int64_t)rem);
        return;
    }
    /* Multi-limb long division in base 10^9 using double-estimated trial quotient + adjustment */
    NBig *rem = nbig_alloc(a->len + 1);
    rem->len = 0; rem->sign = 0;
    NBig *q = nbig_alloc(a->len);
    for (size_t idx = a->len; idx > 0; idx--) {
        uint32_t digit = a->d[idx - 1];
        /* rem = rem * BASE + digit */
        if (rem->sign != 0 || digit != 0) {
            NBig *grown = nbig_alloc(rem->len + 1);
            grown->d[0] = digit;
            if (rem->len > 0) memcpy(grown->d + 1, rem->d, sizeof(uint32_t) * rem->len);
            grown->sign = 1;
            nbig_trim(grown);
            n_free(rem);
            rem = grown;
        }
        if (nbig_cmp_abs(rem, b) < 0) {
            q->d[idx - 1] = 0;
            continue;
        }
        /* Estimate quotient digit in [1, BASE - 1] via binary search (30 steps max, rock-solid!) */
        uint32_t lo = 1, hi = (uint32_t)(NBIG_BASE - 1), best = 1;
        while (lo <= hi) {
            uint32_t mid = lo + (hi - lo) / 2;
            NBig *mval = nbig_from_i64_raw((int64_t)mid);
            NBig *prod = nbig_mul_raw(b, mval);
            prod->sign = 1;
            int c = nbig_cmp_abs(prod, rem);
            n_free(mval); n_free(prod);
            if (c <= 0) { best = mid; lo = mid + 1; }
            else { hi = mid - 1; }
        }
        q->d[idx - 1] = best;
        NBig *bval = nbig_from_i64_raw((int64_t)best);
        NBig *prod = nbig_mul_raw(b, bval);
        prod->sign = 1;
        NBig *nrem = nbig_sub_abs(rem, prod);
        n_free(bval); n_free(prod); n_free(rem);
        rem = nrem;
    }
    q->sign = 1;
    nbig_trim(q);
    if (q_out) *q_out = q; else n_free(q);
    if (r_out) *r_out = rem; else n_free(rem);
}

static inline NBig *nbig_gcd_raw(const NBig *a, const NBig *b) {
    NBig *x = nbig_alloc(a->len);
    x->sign = a->sign ? 1 : 0;
    if (a->len) memcpy(x->d, a->d, sizeof(uint32_t) * a->len);
    NBig *y = nbig_alloc(b->len);
    y->sign = b->sign ? 1 : 0;
    if (b->len) memcpy(y->d, b->d, sizeof(uint32_t) * b->len);
    while (y->sign != 0) {
        NBig *rem = NULL;
        nbig_divmod_abs(x, y, NULL, &rem);
        n_free(x);
        x = y;
        y = rem;
    }
    n_free(y);
    return x;
}

static inline NVal bi_from_str(NVal sv) {
    NStr *s = (NStr *)sv.u.p;
    size_t i = 0;
    int sign = 1;
    while (i < s->len && (s->data[i] == ' ' || s->data[i] == '+')) {
        if (s->data[i] == '+') { i++; break; }
        i++;
    }
    if (i < s->len && s->data[i] == '-') { sign = -1; i++; }
    NBig *acc = nbig_alloc(0);
    NBig *ten = nbig_from_i64_raw(10);
    for (; i < s->len; i++) {
        char c = s->data[i];
        if (c < '0' || c > '9') break;
        NBig *p = nbig_mul_raw(acc, ten);
        NBig *d = nbig_from_i64_raw((int64_t)(c - '0'));
        NBig *nx = nbig_add_raw(p, d);
        n_free(acc); n_free(p); n_free(d);
        acc = nx;
    }
    n_free(ten);
    if (acc->sign != 0) acc->sign = sign;
    return n_big_wrap(acc);
}

static inline NVal bi_to_str(NVal bv) {
    NBig *b = (NBig *)bv.u.p;
    if (b->sign == 0 || b->len == 0) return n_str_lit("0");
    size_t cap = b->len * 10 + 4;
    char *buf = (char *)n_alloc(cap);
    size_t pos = 0;
    if (b->sign < 0) buf[pos++] = '-';
    pos += (size_t)snprintf(buf + pos, cap - pos, "%u", b->d[b->len - 1]);
    for (size_t i = b->len - 1; i > 0; i--) {
        pos += (size_t)snprintf(buf + pos, cap - pos, "%09u", b->d[i - 1]);
    }
    NVal res = n_str_n(buf, pos);
    n_free(buf);
    return res;
}

static inline NVal bi_add(NVal a, NVal b) { return n_big_wrap(nbig_add_raw((NBig *)a.u.p, (NBig *)b.u.p)); }
static inline NVal bi_neg(NVal a) { return n_big_wrap(nbig_neg_raw((NBig *)a.u.p)); }
static inline NVal bi_sub(NVal a, NVal b) {
    NBig *nb = nbig_neg_raw((NBig *)b.u.p);
    NBig *r = nbig_add_raw((NBig *)a.u.p, nb);
    n_free(nb);
    return n_big_wrap(r);
}
static inline NVal bi_mul(NVal a, NVal b) { return n_big_wrap(nbig_mul_raw((NBig *)a.u.p, (NBig *)b.u.p)); }
static inline NVal bi_div(NVal a, NVal b) {
    NBig *ba = (NBig *)a.u.p, *bb = (NBig *)b.u.p;
    NBig *q = NULL;
    nbig_divmod_abs(ba, bb, &q, NULL);
    if (q->sign != 0) q->sign = ba->sign * bb->sign;
    return n_big_wrap(q);
}
static inline NVal bi_mod(NVal a, NVal b) {
    NBig *ba = (NBig *)a.u.p, *bb = (NBig *)b.u.p;
    NBig *rem = NULL;
    nbig_divmod_abs(ba, bb, NULL, &rem);
    if (rem->sign != 0) rem->sign = ba->sign;
    return n_big_wrap(rem);
}
static inline NVal bi_gcd(NVal a, NVal b) { return n_big_wrap(nbig_gcd_raw((NBig *)a.u.p, (NBig *)b.u.p)); }
static inline NVal bi_cmp(NVal a, NVal b) { return n_int((int64_t)nbig_cmp_raw((NBig *)a.u.p, (NBig *)b.u.p)); }
static inline NVal bi_sign(NVal a) { return n_int((int64_t)((NBig *)a.u.p)->sign); }
static inline NVal bi_abs(NVal a) {
    NBig *ba = (NBig *)a.u.p;
    NBig *r = nbig_alloc(ba->len);
    r->sign = ba->sign ? 1 : 0;
    if (ba->len) memcpy(r->d, ba->d, sizeof(uint32_t) * ba->len);
    return n_big_wrap(r);
}
static inline NVal bi_to_float(NVal a) {
    NBig *ba = (NBig *)a.u.p;
    if (ba->sign == 0) return n_float(0.0);
    double v = 0.0;
    for (size_t i = ba->len; i > 0; i--) {
        v = v * (double)NBIG_BASE + (double)ba->d[i - 1];
    }
    return n_float(ba->sign < 0 ? -v : v);
}

/* --- String, Math & System Helpers --- */
static inline NVal str_len(NVal s) { return n_int((int64_t)((NStr *)s.u.p)->len); }
static inline NVal str_byte_at(NVal s, NVal i) {
    NStr *st = (NStr *)s.u.p;
    int64_t idx = i.u.i;
    if (idx < 0 || (size_t)idx >= st->len) return n_int(-1);
    return n_int((int64_t)(uint8_t)st->data[idx]);
}
static inline NVal str_slice(NVal s, NVal start, NVal end) {
    NStr *st = (NStr *)s.u.p;
    int64_t a = start.u.i < 0 ? 0 : start.u.i;
    int64_t b = end.u.i > (int64_t)st->len ? (int64_t)st->len : end.u.i;
    if (b <= a) return n_str_lit("");
    return n_str_n(st->data + a, (size_t)(b - a));
}
static inline NVal str_from_byte(NVal b) {
    char c = (char)(uint8_t)b.u.i;
    return n_str_n(&c, 1);
}
static inline NVal int_to_str(NVal x) {
    char buf[64];
    int n = snprintf(buf, sizeof(buf), "%lld", (long long)x.u.i);
    return n_str_n(buf, (size_t)n);
}
static inline NVal float_to_str(NVal x) {
    double f = (x.tag == NTAG_FLOAT) ? x.u.f : (double)x.u.i;
    char buf[64];
    int n = snprintf(buf, sizeof(buf), "%.6g", f);
    return n_str_n(buf, (size_t)n);
}
static inline NVal str_to_int(NVal s) { return n_int(strtoll(((NStr *)s.u.p)->data, NULL, 10)); }
static inline NVal str_to_float(NVal s) { return n_float(strtod(((NStr *)s.u.p)->data, NULL)); }

static inline NVal fl_from_int(NVal x) { return n_float((double)x.u.i); }
static inline NVal fl_sqrt(NVal x) { double f = x.tag == NTAG_FLOAT ? x.u.f : (double)x.u.i; return n_float(sqrt(f < 0.0 ? 0.0 : f)); }
static inline NVal fl_sin(NVal x)  { double f = x.tag == NTAG_FLOAT ? x.u.f : (double)x.u.i; return n_float(sin(f)); }
static inline NVal fl_cos(NVal x)  { double f = x.tag == NTAG_FLOAT ? x.u.f : (double)x.u.i; return n_float(cos(f)); }
static inline NVal fl_abs(NVal x)  { double f = x.tag == NTAG_FLOAT ? x.u.f : (double)x.u.i; return n_float(fabs(f)); }

static inline NVal n_print(NVal s) {
    if (s.tag == NTAG_STR) printf("%s\n", ((NStr *)s.u.p)->data);
    else if (s.tag == NTAG_INT) printf("%lld\n", (long long)s.u.i);
    else if (s.tag == NTAG_FLOAT) printf("%g\n", s.u.f);
    else if (s.tag == NTAG_BOOL) printf("%s\n", s.u.i ? "true" : "false");
    else printf("<val:%d>\n", s.tag);
    fflush(stdout);
    return n_nil();
}

static inline NVal n_eprint(NVal s) {
    if (s.tag == NTAG_STR) fprintf(stderr, "%s\n", ((NStr *)s.u.p)->data);
    fflush(stderr);
    return n_nil();
}

static inline NVal read_file(NVal path_v) {
    const char *path = ((NStr *)path_v.u.p)->data;
    FILE *f = fopen(path, "rb");
    if (!f) return n_nil();
    size_t len = 0, cap = 16384;
    char *buf = (char *)n_calloc(cap);
    while (true) {
        len += fread(buf + len, 1, cap - len, f);
        if (len < cap || cap > SIZE_MAX / 2) break;
        cap *= 2;
        char *larger = (char *)realloc(buf, cap);
        if (!larger) { free(buf); fclose(f); return n_nil(); }
        buf = larger;
    }
    NVal res = feof(f) && !ferror(f) ? n_str_n(buf, len) : n_nil();
    fclose(f);
    free(buf);
    return res;
}

static inline NVal write_file(NVal path_v, NVal content_v) {
    const char *path = ((NStr *)path_v.u.p)->data;
    NStr *st = (NStr *)content_v.u.p;
    FILE *f = fopen(path, "wb");
    if (!f) return n_bool(false);
    bool ok = fwrite(st->data, 1, st->len, f) == st->len;
    return n_bool(fclose(f) == 0 && ok);
}

static inline NVal is_nil(NVal v) { return n_bool(v.tag == NTAG_NIL); }
static inline NVal exit_code(NVal c) { exit((int)c.u.i); return n_nil(); }

static int g_n_argc = 0;
static char **g_n_argv = NULL;

static inline NVal cli_args(void) {
    NVal v = vec_new();
    for (int i = 0; i < g_n_argc; i++) vec_push(v, n_str_lit(g_n_argv[i]));
    return v;
}

static inline NVal rt_is_darwin_arm64(void) {
#if defined(__APPLE__) && defined(__aarch64__)
    return n_bool(true);
#else
    return n_bool(false);
#endif
}

/* Return 0 on success, 1 if the path exists, or -1 on other errors. */
static inline NVal rt_mkdir(NVal path, NVal mode) {
    if (mkdir(((NStr *)path.u.p)->data, (mode_t)mode.u.i) == 0) return n_int(0);
    return n_int(errno == EEXIST ? 1 : -1);
}

static inline NVal rt_process_id(void) { return n_int(getpid()); }

static inline NVal rt_remove_dir(NVal path) {
    return n_bool(rmdir(((NStr *)path.u.p)->data) == 0);
}

static inline NVal rt_unlink(NVal path) {
    return n_bool(unlink(((NStr *)path.u.p)->data) == 0);
}

static inline NVal rt_rename(NVal from, NVal to) {
    return n_bool(rename(((NStr *)from.u.p)->data, ((NStr *)to.u.p)->data) == 0);
}

static inline NVal rt_chmod_executable(NVal path) {
    return n_bool(chmod(((NStr *)path.u.p)->data, 0755) == 0);
}

/* argv[0] is an explicit executable path. Inherit the current environment. */
static inline NVal rt_run_process_impl(NVal args, const char *log) {
    extern char **environ;
    NVec *vec = (NVec *)args.u.p;
    size_t len = vec->len;
    if (len == 0) return n_int(-1);
    char **argv = (char **)n_alloc((len + 1) * sizeof(*argv));
    for (size_t i = 0; i < len; i++) {
        argv[i] = ((NStr *)vec->items[i].u.p)->data;
    }
    argv[len] = NULL;
    pid_t pid = fork();
    if (pid == 0) {
        if (log) {
            int fd = open(log, O_WRONLY | O_CREAT | O_TRUNC, 0600);
            if (fd < 0 || dup2(fd, STDOUT_FILENO) < 0 || dup2(fd, STDERR_FILENO) < 0) _exit(126);
            if (fd > STDERR_FILENO) close(fd);
        }
        execve(argv[0], argv, environ);
        _exit(127);
    }
    n_free(argv);
    if (pid < 0) return n_int(-1);
    int status;
    pid_t waited;
    do { waited = waitpid(pid, &status, 0); } while (waited < 0 && errno == EINTR);
    if (waited < 0) return n_int(-1);
    if (WIFEXITED(status)) return n_int(WEXITSTATUS(status));
    return n_int(128 + WTERMSIG(status));
}

static inline NVal rt_run_process(NVal args) { return rt_run_process_impl(args, NULL); }

static inline NVal rt_run_process_logged(NVal args, NVal log) {
    return rt_run_process_impl(args, ((NStr *)log.u.p)->data);
}

/* --- Native Universal IO Runtime (`[Ram, Disk, Sys, In, Out, Clock]`) --- */
static uint8_t g_uio_ram[65536];
static uint8_t g_uio_staged_data[16][4096];
static uint64_t g_uio_staged_blk[16];
static int g_uio_staged_cnt = 0;
static int g_uio_write_cnt = 0;

static inline NVal u64_add(NVal a, NVal b) { return n_int((int64_t)((uint64_t)a.u.i + (uint64_t)b.u.i)); }
static inline NVal u64_sub(NVal a, NVal b) { return n_int((int64_t)((uint64_t)a.u.i - (uint64_t)b.u.i)); }
static inline NVal u64_mul(NVal a, NVal b) { return n_int((int64_t)((uint64_t)a.u.i * (uint64_t)b.u.i)); }
static inline NVal u64_div(NVal a, NVal b) { uint64_t d = (uint64_t)b.u.i; return n_int(d ? (int64_t)((uint64_t)a.u.i / d) : 0); }
static inline NVal u64_mod(NVal a, NVal b) { uint64_t d = (uint64_t)b.u.i; return n_int(d ? (int64_t)((uint64_t)a.u.i % d) : 0); }
static inline NVal u64_band(NVal a, NVal b) { return n_int((int64_t)((uint64_t)a.u.i & (uint64_t)b.u.i)); }
static inline NVal u64_bor(NVal a, NVal b)  { return n_int((int64_t)((uint64_t)a.u.i | (uint64_t)b.u.i)); }
static inline NVal u64_bxor(NVal a, NVal b) { return n_int((int64_t)((uint64_t)a.u.i ^ (uint64_t)b.u.i)); }
static inline NVal u64_shl(NVal a, NVal b)  { return n_int((int64_t)((uint64_t)a.u.i << ((uint64_t)b.u.i & 63ULL))); }
static inline NVal u64_shr(NVal a, NVal b)  { return n_int((int64_t)((uint64_t)a.u.i >> ((uint64_t)b.u.i & 63ULL))); }
static inline NVal u64_pow(NVal a, NVal b)  {
    uint64_t base = (uint64_t)a.u.i, exp = (uint64_t)b.u.i, res = 1ULL;
    while (exp > 0ULL) { if (exp & 1ULL) res *= base; base *= base; exp >>= 1ULL; }
    return n_int((int64_t)res);
}
static inline NVal u64_lt(NVal a, NVal b)  { return n_bool((uint64_t)a.u.i <  (uint64_t)b.u.i); }
static inline NVal u64_le(NVal a, NVal b)  { return n_bool((uint64_t)a.u.i <= (uint64_t)b.u.i); }
static inline NVal u64_gt(NVal a, NVal b)  { return n_bool((uint64_t)a.u.i >  (uint64_t)b.u.i); }
static inline NVal u64_ge(NVal a, NVal b)  { return n_bool((uint64_t)a.u.i >= (uint64_t)b.u.i); }
static inline NVal u64_from_str(NVal s)    { return n_int((int64_t)strtoull(((NStr *)s.u.p)->data, NULL, 0)); }

static inline NVal uio_load8(NVal addr) {
    uint64_t a = (uint64_t)addr.u.i;
    if (a >= sizeof(g_uio_ram)) { fprintf(stderr, "RAM OOB load8\n"); exit(2); }
    return n_int((int64_t)g_uio_ram[a]);
}
static inline NVal uio_store8(NVal addr, NVal val) {
    uint64_t a = (uint64_t)addr.u.i;
    if (a >= sizeof(g_uio_ram)) { fprintf(stderr, "RAM OOB store8\n"); exit(2); }
    g_uio_ram[a] = (uint8_t)((uint64_t)val.u.i & 0xFFULL);
    return n_int(0);
}
static inline NVal uio_load64(NVal addr) {
    uint64_t a = (uint64_t)addr.u.i;
    if (a + 8 > sizeof(g_uio_ram)) { fprintf(stderr, "RAM OOB load64\n"); exit(2); }
    uint64_t v = 0;
    memcpy(&v, g_uio_ram + a, 8);
    return n_int((int64_t)v);
}
static inline NVal uio_store64(NVal addr, NVal val) {
    uint64_t a = (uint64_t)addr.u.i;
    if (a + 8 > sizeof(g_uio_ram)) { fprintf(stderr, "RAM OOB store64\n"); exit(2); }
    uint64_t v = (uint64_t)val.u.i;
    memcpy(g_uio_ram + a, &v, 8);
    return n_int(0);
}

static inline NVal uio_sys_in(NVal addr, NVal max_len) {
    uint64_t a = (uint64_t)addr.u.i;
    size_t want = (size_t)(uint64_t)max_len.u.i;
    const char *cs = getenv("N1_CHUNK_SIZE");
    if (cs && atoi(cs) > 0 && (size_t)atoi(cs) < want) want = (size_t)atoi(cs);
    if (a + want > sizeof(g_uio_ram)) want = sizeof(g_uio_ram) - (size_t)a;
    ssize_t n = read(STDIN_FILENO, g_uio_ram + a, want);
    return n_int(n > 0 ? (int64_t)n : 0);
}
static inline NVal uio_sys_out(NVal addr, NVal len) {
    uint64_t a = (uint64_t)addr.u.i;
    size_t n = (size_t)(uint64_t)len.u.i;
    if (a + n > sizeof(g_uio_ram)) n = sizeof(g_uio_ram) - (size_t)a;
    size_t off = 0;
    while (off < n) {
        ssize_t w = write(STDOUT_FILENO, g_uio_ram + a + off, n - off);
        if (w <= 0) break;
        off += (size_t)w;
    }
    return n_int((int64_t)off);
}
static inline NVal uio_sys_out_str(NVal s) {
    NStr *st = (NStr *)s.u.p;
    size_t off = 0;
    while (off < st->len) {
        ssize_t w = write(STDOUT_FILENO, st->data + off, st->len - off);
        if (w <= 0) break;
        off += (size_t)w;
    }
    return n_int((int64_t)off);
}

static inline int uio_open_disk(void) {
    const char *p = getenv("N1_DISK_FILE");
    if (!p || !*p) return -1;
    return open(p, O_RDWR | O_CREAT, 0600);
}
static inline NVal uio_disk_read(NVal blk_v, NVal addr_v) {
    uint64_t blk = (uint64_t)blk_v.u.i;
    uint64_t a = (uint64_t)addr_v.u.i;
    if (a + 4096 > sizeof(g_uio_ram)) { fprintf(stderr, "DISK OOB read\n"); exit(2); }
    memset(g_uio_ram + a, 0, 4096);
    int fd = uio_open_disk();
    if (fd >= 0) {
        (void)pread(fd, g_uio_ram + a, 4096, (off_t)(blk * 4096ULL));
        close(fd);
    }
    return n_int(0);
}
static inline NVal uio_disk_write(NVal blk_v, NVal addr_v) {
    uint64_t blk = (uint64_t)blk_v.u.i;
    uint64_t a = (uint64_t)addr_v.u.i;
    if (a + 4096 > sizeof(g_uio_ram)) { fprintf(stderr, "DISK OOB write\n"); exit(2); }
    if (g_uio_staged_cnt < 16) {
        g_uio_staged_blk[g_uio_staged_cnt] = blk;
        memcpy(g_uio_staged_data[g_uio_staged_cnt], g_uio_ram + a, 4096);
        g_uio_staged_cnt++;
    }
    g_uio_write_cnt++;
    const char *crash_env = getenv("N1_CRASH_AFTER_WRITES");
    if (crash_env && atoi(crash_env) > 0 && g_uio_write_cnt >= atoi(crash_env)) {
        fprintf(stderr, "POWER_LOSS_AFTER_WRITE_%d\n", g_uio_write_cnt);
        _exit(99);
    }
    return n_int(0);
}
static inline NVal uio_disk_fsync(void) {
    int fd = uio_open_disk();
    if (fd >= 0) {
        for (int i = 0; i < g_uio_staged_cnt; i++) {
            (void)pwrite(fd, g_uio_staged_data[i], 4096, (off_t)(g_uio_staged_blk[i] * 4096ULL));
        }
        (void)fsync(fd);
        close(fd);
    }
    g_uio_staged_cnt = 0;
    return n_int(0);
}
static inline NVal uio_disk_commit(NVal blk_v, NVal addr_v) {
    uint64_t blk = (uint64_t)blk_v.u.i;
    uint64_t a = (uint64_t)addr_v.u.i;
    if (a + 4096 > sizeof(g_uio_ram)) { fprintf(stderr, "DISK OOB commit\n"); exit(2); }
    int fd = uio_open_disk();
    if (fd >= 0) {
        (void)pwrite(fd, g_uio_ram + a, 4096, (off_t)(blk * 4096ULL));
        (void)fsync(fd);
        close(fd);
    }
    return n_int(0);
}
static inline NVal uio_clock_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return n_int((int64_t)((uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec));
}

#endif /* N_RT_H */
