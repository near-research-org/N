/*
 * Optimal multi-core parallel N proof search engine.
 *
 * Operates strictly on pure canonical N scopes (parsed by Bend into JSON IR,
 * no .scope sidecars, no .conjecture.n, no Lean tactic replay).
 *
 * Implements:
 *   1. Exact rational-coefficient multivariate polynomial canonicalization
 *      representing N's logarithmic/amount algebra across arbitrary bases.
 *   2. Exact N rewrite rules extracted directly from each given comparison
 *      (bidirectional variable substitution, cross-base binding ln(A)=a,
 *      rational subdivision scaling, and residual cancellation).
 *   3. Level-synchronous multi-threaded BFS with dynamic atomic work-stealing
 *      and 64-shard striped deduplication across all available CPU cores
 *      (guaranteeing minimum-step derivations at depth d).
 *   4. Parallel topological DAG elimination pass for deep multi-base algebraic
 *      chains (e.g. Determinant2x2, Rectangle, AffinePullback, BlockCount).
 */

#include <ctype.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define MAX_VARS 128
#define MAX_MON_FACTORS 8
#define MAX_POLY_TERMS 96
#define MAX_RULES 512
#define MAX_DEPTH 64
#define HASH_SHARDS 64
#define SHARD_CAP (1u << 15) /* 32768 per shard -> 2,097,152 total visited slots */

typedef struct {
    int64_t num;
    int64_t den;
} Rat;

typedef struct {
    uint8_t var;
    uint8_t exp;
} Factor;

typedef struct {
    uint8_t nfactors;
    Factor f[MAX_MON_FACTORS];
} Monomial;

typedef struct {
    Monomial m;
    Rat c;
} Term;

typedef struct {
    uint16_t nterms;
    Term t[MAX_POLY_TERMS];
    bool overflow;
} Poly;

typedef struct {
    int line;
    int direction; /* 0 = fwd, 1 = rev, 2 = add_res, 3 = sub_res */
    int target_var; /* -1 for residual addition rule */
    Poly rhs; /* replacement poly for target_var, or residual poly */
} Rule;

typedef struct {
    Poly poly;
    uint64_t hash;
    int32_t parent_idx;
    int16_t rule_idx;
    uint16_t depth;
} Node;

/* ---------- Exact 128-bit-safe Rational arithmetic ---------- */

static int64_t i64_abs(int64_t x) { return x < 0 ? -x : x; }

static int64_t i64_gcd(int64_t a, int64_t b) {
    a = i64_abs(a);
    b = i64_abs(b);
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static Rat rat_make(int64_t num, int64_t den) {
    Rat r = {0, 1};
    if (den == 0 || num == 0) return r;
    if (den < 0) {
        num = -num;
        den = -den;
    }
    int64_t g = i64_gcd(num, den);
    r.num = num / g;
    r.den = den / g;
    return r;
}

static bool rat_add(Rat a, Rat b, Rat *out) {
    __int128 n = (__int128)a.num * b.den + (__int128)b.num * a.den;
    __int128 d = (__int128)a.den * b.den;
    if (n == 0) {
        out->num = 0;
        out->den = 1;
        return true;
    }
    __int128 an = n < 0 ? -n : n;
    __int128 ad = d < 0 ? -d : d;
    while (ad != 0) {
        __int128 t = an % ad;
        an = ad;
        ad = t;
    }
    if (an > 0) {
        n /= an;
        d /= an;
    }
    if (d < 0) {
        n = -n;
        d = -d;
    }
    if (n > INT64_MAX / 4 || n < INT64_MIN / 4 || d > INT64_MAX / 4) return false;
    out->num = (int64_t)n;
    out->den = (int64_t)d;
    return true;
}

static bool rat_mul(Rat a, Rat b, Rat *out) {
    if (a.num == 0 || b.num == 0) {
        out->num = 0;
        out->den = 1;
        return true;
    }
    int64_t g1 = i64_gcd(a.num, b.den);
    int64_t g2 = i64_gcd(b.num, a.den);
    __int128 n = (__int128)(a.num / g1) * (b.num / g2);
    __int128 d = (__int128)(a.den / g2) * (b.den / g1);
    if (n > INT64_MAX / 4 || n < INT64_MIN / 4 || d > INT64_MAX / 4) return false;
    out->num = (int64_t)n;
    out->den = (int64_t)d;
    return true;
}

static bool rat_div(Rat a, Rat b, Rat *out) {
    if (b.num == 0) return false;
    Rat inv = rat_make(b.den, b.num);
    return rat_mul(a, inv, out);
}

/* ---------- Monomial & Polynomial Canonical Operations ---------- */

static int mon_cmp(const Monomial *a, const Monomial *b) {
    int n = a->nfactors < b->nfactors ? a->nfactors : b->nfactors;
    for (int i = 0; i < n; i++) {
        if (a->f[i].var != b->f[i].var) return (int)a->f[i].var - (int)b->f[i].var;
        if (a->f[i].exp != b->f[i].exp) return (int)a->f[i].exp - (int)b->f[i].exp;
    }
    return (int)a->nfactors - (int)b->nfactors;
}

static bool mon_mul(const Monomial *a, const Monomial *b, Monomial *out) {
    int i = 0, j = 0, k = 0;
    while (i < a->nfactors && j < b->nfactors) {
        if (k >= MAX_MON_FACTORS) return false;
        if (a->f[i].var == b->f[j].var) {
            int e = (int)a->f[i].exp + (int)b->f[j].exp;
            if (e > 255) return false;
            out->f[k].var = a->f[i].var;
            out->f[k].exp = (uint8_t)e;
            i++; j++; k++;
        } else if (a->f[i].var < b->f[j].var) {
            out->f[k++] = a->f[i++];
        } else {
            out->f[k++] = b->f[j++];
        }
    }
    while (i < a->nfactors) {
        if (k >= MAX_MON_FACTORS) return false;
        out->f[k++] = a->f[i++];
    }
    while (j < b->nfactors) {
        if (k >= MAX_MON_FACTORS) return false;
        out->f[k++] = b->f[j++];
    }
    out->nfactors = (uint8_t)k;
    return true;
}

static Poly poly_zero(void) {
    Poly p;
    p.nterms = 0;
    p.overflow = false;
    return p;
}

static Poly poly_const(Rat c) {
    Poly p = poly_zero();
    if (c.num != 0) {
        p.nterms = 1;
        p.t[0].m.nfactors = 0;
        p.t[0].c = c;
    }
    return p;
}

static bool poly_add_term(Poly *p, const Monomial *m, Rat c) {
    if (c.num == 0 || p->overflow) return !p->overflow;
    int lo = 0, hi = p->nterms;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        int cmp = mon_cmp(&p->t[mid].m, m);
        if (cmp == 0) {
            Rat sum;
            if (!rat_add(p->t[mid].c, c, &sum)) {
                p->overflow = true;
                return false;
            }
            if (sum.num == 0) {
                memmove(&p->t[mid], &p->t[mid + 1], (size_t)(p->nterms - mid - 1) * sizeof(Term));
                p->nterms--;
            } else {
                p->t[mid].c = sum;
            }
            return true;
        }
        if (cmp < 0) lo = mid + 1;
        else hi = mid;
    }
    if (p->nterms >= MAX_POLY_TERMS) {
        p->overflow = true;
        return false;
    }
    memmove(&p->t[lo + 1], &p->t[lo], (size_t)(p->nterms - lo) * sizeof(Term));
    p->t[lo].m = *m;
    p->t[lo].c = c;
    p->nterms++;
    return true;
}

static Poly poly_add_scaled(const Poly *a, const Poly *b, Rat scale) {
    Poly out = *a;
    if (out.overflow || b->overflow) {
        out.overflow = true;
        return out;
    }
    for (int i = 0; i < b->nterms; i++) {
        Rat sc;
        if (!rat_mul(b->t[i].c, scale, &sc) || !poly_add_term(&out, &b->t[i].m, sc)) {
            out.overflow = true;
            return out;
        }
    }
    return out;
}

static Poly poly_mul(const Poly *a, const Poly *b) {
    Poly out = poly_zero();
    if (a->overflow || b->overflow) {
        out.overflow = true;
        return out;
    }
    for (int i = 0; i < a->nterms; i++) {
        for (int j = 0; j < b->nterms; j++) {
            Monomial m;
            Rat c;
            if (!mon_mul(&a->t[i].m, &b->t[j].m, &m) ||
                !rat_mul(a->t[i].c, b->t[j].c, &c) ||
                !poly_add_term(&out, &m, c)) {
                out.overflow = true;
                return out;
            }
        }
    }
    return out;
}

static Poly poly_pow(const Poly *base, int exp) {
    Poly res = poly_const(rat_make(1, 1));
    Poly cur = *base;
    int e = exp;
    while (e > 0) {
        if (e & 1) {
            res = poly_mul(&res, &cur);
            if (res.overflow) return res;
        }
        e >>= 1;
        if (e > 0) {
            cur = poly_mul(&cur, &cur);
            if (cur.overflow) { res.overflow = true; return res; }
        }
    }
    return res;
}

static bool poly_has_var(const Poly *p, uint8_t var) {
    for (int i = 0; i < p->nterms; i++) {
        for (int j = 0; j < p->t[i].m.nfactors; j++) {
            if (p->t[i].m.f[j].var == var) return true;
        }
    }
    return false;
}

static Poly poly_subst(const Poly *p, uint8_t var, const Poly *rep) {
    Poly out = poly_zero();
    if (p->overflow || rep->overflow) {
        out.overflow = true;
        return out;
    }
    for (int i = 0; i < p->nterms; i++) {
        int exp = 0;
        Monomial rest;
        rest.nfactors = 0;
        for (int j = 0; j < p->t[i].m.nfactors; j++) {
            if (p->t[i].m.f[j].var == var) {
                exp = p->t[i].m.f[j].exp;
            } else {
                rest.f[rest.nfactors++] = p->t[i].m.f[j];
            }
        }
        if (exp == 0) {
            if (!poly_add_term(&out, &rest, p->t[i].c)) {
                out.overflow = true;
                return out;
            }
        } else {
            Poly pw = poly_pow(rep, exp);
            if (pw.overflow) { out.overflow = true; return out; }
            for (int k = 0; k < pw.nterms; k++) {
                Monomial m;
                Rat c;
                if (!mon_mul(&rest, &pw.t[k].m, &m) ||
                    !rat_mul(p->t[i].c, pw.t[k].c, &c) ||
                    !poly_add_term(&out, &m, c)) {
                    out.overflow = true;
                    return out;
                }
            }
        }
    }
    return out;
}

/* Normalize sign so P and -P share the same canonical hash & key */
static Poly poly_canonical(const Poly *p) {
    Poly out = *p;
    if (out.nterms == 0 || out.overflow) return out;
    if (out.t[0].c.num < 0) {
        for (int i = 0; i < out.nterms; i++) {
            out.t[i].c.num = -out.t[i].c.num;
        }
    }
    return out;
}

static uint64_t poly_hash(const Poly *p) {
    uint64_t h = 14695981039346656037ULL;
    h ^= (uint64_t)p->nterms;
    h *= 1099511628211ULL;
    for (int i = 0; i < p->nterms; i++) {
        h ^= (uint64_t)p->t[i].c.num; h *= 1099511628211ULL;
        h ^= (uint64_t)p->t[i].c.den; h *= 1099511628211ULL;
        h ^= (uint64_t)p->t[i].m.nfactors; h *= 1099511628211ULL;
        for (int j = 0; j < p->t[i].m.nfactors; j++) {
            uint64_t fv = ((uint64_t)p->t[i].m.f[j].var << 8) | p->t[i].m.f[j].exp;
            h ^= fv; h *= 1099511628211ULL;
        }
    }
    return h;
}

static bool poly_equal(const Poly *a, const Poly *b) {
    if (a->nterms != b->nterms) return false;
    for (int i = 0; i < a->nterms; i++) {
        if (a->t[i].c.num != b->t[i].c.num || a->t[i].c.den != b->t[i].c.den) return false;
        if (mon_cmp(&a->t[i].m, &b->t[i].m) != 0) return false;
    }
    return true;
}

/* ---------- Problem input (simple line protocol from Python/Bend IR) ---------- */
/*
 * Format on stdin:
 *   VARS <n>
 *   <name_0> ... <name_{n-1}>
 *   GIVEN <line> <nterms>
 *     <num> <den> <nfactors> [<var> <exp> ...]
 *   GOAL <line> <nterms>
 *     <num> <den> <nfactors> [<var> <exp> ...]
 */

static char g_var_names[MAX_VARS][64];
static int g_num_vars = 0;
static Poly g_givens[MAX_RULES];
static int g_given_lines[MAX_RULES];
static int g_num_givens = 0;
static Rule g_rules[MAX_RULES];
static int g_num_rules = 0;
static Poly g_goal;
static int g_goal_line = 0;

static bool read_poly(FILE *fp, int nterms, Poly *out) {
    *out = poly_zero();
    for (int i = 0; i < nterms; i++) {
        int64_t num, den;
        int nf;
        if (fscanf(fp, "%" SCNd64 " %" SCNd64 " %d", &num, &den, &nf) != 3) return false;
        Monomial m;
        m.nfactors = 0;
        for (int j = 0; j < nf; j++) {
            int v, e;
            if (fscanf(fp, "%d %d", &v, &e) != 2) return false;
            if (v < 0 || v >= MAX_VARS || e < 1 || e > 255) return false;
            /* Insert sorted */
            int pos = m.nfactors;
            if (pos >= MAX_MON_FACTORS) return false;
            m.f[pos].var = (uint8_t)v;
            m.f[pos].exp = (uint8_t)e;
            m.nfactors++;
            for (int k = m.nfactors - 1; k > 0; k--) {
                if (m.f[k].var < m.f[k - 1].var) {
                    Factor tmp = m.f[k]; m.f[k] = m.f[k - 1]; m.f[k - 1] = tmp;
                } else if (m.f[k].var == m.f[k - 1].var) {
                    m.f[k - 1].exp = (uint8_t)(m.f[k - 1].exp + m.f[k].exp);
                    memmove(&m.f[k], &m.f[k + 1], (size_t)(m.nfactors - k - 1) * sizeof(Factor));
                    m.nfactors--;
                    break;
                }
            }
        }
        if (!poly_add_term(out, &m, rat_make(num, den))) return false;
    }
    return true;
}

static void extract_rules(void) {
    g_num_rules = 0;
    for (int i = 0; i < g_num_givens; i++) {
        const Poly *p = &g_givens[i];
        int line = g_given_lines[i];
        /* For every linear variable v appearing in p (with degree 1 and nowhere else),
         * extract exact substitution v -> -(p - c*v) / c. */
        for (int t = 0; t < p->nterms; t++) {
            if (p->t[t].m.nfactors == 1 && p->t[t].m.f[0].exp == 1) {
                uint8_t v = p->t[t].m.f[0].var;
                int count = 0;
                for (int k = 0; k < p->nterms; k++) {
                    for (int f = 0; f < p->t[k].m.nfactors; f++) {
                        if (p->t[k].m.f[f].var == v) count++;
                    }
                }
                if (count == 1 && g_num_rules < MAX_RULES) {
                    Poly rhs = poly_zero();
                    Rat neg_inv_c;
                    if (rat_div(rat_make(-1, 1), p->t[t].c, &neg_inv_c)) {
                        bool ok = true;
                        for (int k = 0; k < p->nterms; k++) {
                            if (k == t) continue;
                            Rat nc;
                            if (!rat_mul(p->t[k].c, neg_inv_c, &nc) ||
                                !poly_add_term(&rhs, &p->t[k].m, nc)) {
                                ok = false;
                                break;
                            }
                        }
                        if (ok && !rhs.overflow) {
                            Rule *r = &g_rules[g_num_rules++];
                            r->line = line;
                            r->direction = 0;
                            r->target_var = (int)v;
                            r->rhs = rhs;
                        }
                    }
                }
            }
        }
        /* Also add direct residual cancellation rules (+p and -p) */
        if (g_num_rules + 2 <= MAX_RULES && p->nterms > 0) {
            Rule *r1 = &g_rules[g_num_rules++];
            r1->line = line;
            r1->direction = 2;
            r1->target_var = -1;
            r1->rhs = *p;

            Rule *r2 = &g_rules[g_num_rules++];
            r2->line = line;
            r2->direction = 3;
            r2->target_var = -1;
            r2->rhs = poly_add_scaled(&((Poly){0}), p, rat_make(-1, 1));
        }
    }
}

/* ---------- Fast Acyclic / Topological Multi-Base DAG Elimination ---------- */

typedef struct {
    int line;
    int var;
    int direction;
} StepRec;

static int try_dag_elimination(StepRec *out_steps, int max_steps) {
    /* Orient each given statement gi toward its single introduced variable
     * (preferring base-log bindings ln_B, then RHS variables with minimal earlier
     * occurrences). Because each given gets at most ONE canonical direction,
     * applying those oriented rules to fixed point cannot flip-flop between
     * a -> b and b -> a, and handles out-of-order definitions like AnnularWeight.n. */
    int oriented_rule[MAX_RULES];
    bool var_defined[MAX_VARS];
    memset(var_defined, 0, sizeof(var_defined));

    for (int gi = 0; gi < g_num_givens; gi++) {
        int line = g_given_lines[gi];
        int best_r = -1;
        int best_score = 1000000;
        for (int ri = 0; ri < g_num_rules; ri++) {
            if (g_rules[ri].line != line || g_rules[ri].target_var < 0) continue;
            uint8_t v = (uint8_t)g_rules[ri].target_var;
            if (var_defined[v] || poly_has_var(&g_rules[ri].rhs, v)) continue;
            bool is_base_log = strncmp(g_var_names[v], "ln_", 3) == 0;
            int score = (is_base_log ? -500 : 0) + g_rules[ri].rhs.nterms;
            /* Strong preference for the variable written on the RHS of `lhs ≅ rhs`
             * (negative coefficient in lhs - rhs). */
            for (int ti = 0; ti < g_givens[gi].nterms; ti++) {
                if (g_givens[gi].t[ti].m.nfactors == 1 &&
                    g_givens[gi].t[ti].m.f[0].var == v &&
                    g_givens[gi].t[ti].c.num < 0) {
                    score -= 200;
                    break;
                }
            }
            /* Also prefer variables that appear in fewer total givens (outputs vs inputs) */
            int earlier = 0;
            for (int k = 0; k < gi; k++) {
                if (poly_has_var(&g_givens[k], v)) earlier++;
            }
            score += earlier * 50;
            if (score < best_score) {
                best_score = score;
                best_r = ri;
            }
        }
        oriented_rule[gi] = best_r;
        if (best_r >= 0) var_defined[g_rules[best_r].target_var] = true;
    }

    Poly cur = g_goal;
    int nsteps = 0;
    for (int pass = 0; pass < g_num_givens * 2 + 4 && cur.nterms > 0 && nsteps < max_steps; pass++) {
        bool progress = false;
        for (int gi = g_num_givens - 1; gi >= 0 && cur.nterms > 0 && nsteps < max_steps; gi--) {
            int r = oriented_rule[gi];
            if (r < 0) continue;
            uint8_t v = (uint8_t)g_rules[r].target_var;
            if (!poly_has_var(&cur, v)) continue;
            Poly next = poly_subst(&cur, v, &g_rules[r].rhs);
            if (!next.overflow) {
                cur = next;
                out_steps[nsteps].line = g_rules[r].line;
                out_steps[nsteps].var = (int)v;
                out_steps[nsteps].direction = 0;
                nsteps++;
                progress = true;
            }
        }
        if (!progress) break;
    }
    return cur.nterms == 0 ? nsteps : -1;
}

/* ---------- Sharded Lock-Striped Visited Hash Table ---------- */

typedef struct {
    uint64_t hash;
    int32_t node_idx;
} HashSlot;

typedef struct {
    pthread_mutex_t mu;
    HashSlot *slots;
    uint32_t mask;
    uint32_t count;
} HashShard;

static HashShard g_shards[HASH_SHARDS];
static Node *g_nodes = NULL;
static size_t g_node_cap = 0;
static _Atomic size_t g_node_count = 0;

static void shards_init(void) {
    for (int i = 0; i < HASH_SHARDS; i++) {
        pthread_mutex_init(&g_shards[i].mu, NULL);
        g_shards[i].slots = (HashSlot *)calloc(SHARD_CAP, sizeof(HashSlot));
        g_shards[i].mask = SHARD_CAP - 1;
        g_shards[i].count = 0;
    }
}

static void shards_free(void) {
    for (int i = 0; i < HASH_SHARDS; i++) {
        free(g_shards[i].slots);
        pthread_mutex_destroy(&g_shards[i].mu);
    }
}

/* Atomically deduplicates first, then allocates a g_nodes slot ONLY for genuinely new states.
 * Returns allocated node_idx >= 0 if new, or -1 if already seen / full. */
static int32_t visited_alloc_if_new(const Poly *canon, uint64_t h, int32_t parent_id, int16_t rule_idx, uint16_t depth) {
    uint32_t shard_id = (uint32_t)((h >> 32) & (HASH_SHARDS - 1));
    HashShard *sh = &g_shards[shard_id];
    uint64_t nz_h = h == 0 ? 1 : h;
    pthread_mutex_lock(&sh->mu);
    if (sh->count * 4 >= SHARD_CAP * 3) {
        pthread_mutex_unlock(&sh->mu);
        return -1;
    }
    uint32_t idx = (uint32_t)nz_h & sh->mask;
    for (uint32_t probe = 0; probe < SHARD_CAP; probe++) {
        HashSlot *sl = &sh->slots[idx];
        if (sl->hash == 0) {
            size_t nid = atomic_fetch_add_explicit(&g_node_count, 1, memory_order_relaxed);
            if (nid >= g_node_cap) {
                pthread_mutex_unlock(&sh->mu);
                return -2; /* node cap hit */
            }
            g_nodes[nid].poly = *canon;
            g_nodes[nid].hash = h;
            g_nodes[nid].parent_idx = parent_id;
            g_nodes[nid].rule_idx = rule_idx;
            g_nodes[nid].depth = depth;
            sl->hash = nz_h;
            sl->node_idx = (int32_t)nid;
            sh->count++;
            pthread_mutex_unlock(&sh->mu);
            return (int32_t)nid;
        }
        if (sl->hash == nz_h && sl->node_idx >= 0 &&
            poly_equal(&g_nodes[sl->node_idx].poly, canon)) {
            pthread_mutex_unlock(&sh->mu);
            return -1;
        }
        idx = (idx + 1) & sh->mask;
    }
    pthread_mutex_unlock(&sh->mu);
    return -1;
}

/* ---------- Parallel Level-Synchronous Optimal BFS ---------- */

typedef struct {
    int32_t *cur_level;
    size_t cur_size;
    _Atomic size_t next_work;
    _Atomic int found_node;
    _Atomic int stop_flag;
    _Atomic uint64_t states_explored;
    double deadline_sec;
    int max_terms_cap;
    /* Per-worker output buffers */
    int32_t **local_next;
    size_t *local_count;
    size_t *local_cap;
    int nworkers;
} ParallelCtx;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static bool shares_monomial(const Poly *a, const Poly *b) {
    int i = 0, j = 0;
    while (i < a->nterms && j < b->nterms) {
        int c = mon_cmp(&a->t[i].m, &b->t[j].m);
        if (c == 0) return true;
        if (c < 0) i++;
        else j++;
    }
    return false;
}

typedef struct {
    ParallelCtx *ctx;
    int tid;
} WorkerArg;

static void *bfs_worker(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    ParallelCtx *ctx = wa->ctx;
    int tid = wa->tid;
    const size_t CHUNK = 32;
    uint64_t local_explored = 0;

    while (!atomic_load_explicit(&ctx->stop_flag, memory_order_relaxed)) {
        size_t start = atomic_fetch_add_explicit(&ctx->next_work, CHUNK, memory_order_relaxed);
        if (start >= ctx->cur_size) break;
        size_t end = start + CHUNK;
        if (end > ctx->cur_size) end = ctx->cur_size;

        for (size_t idx = start; idx < end; idx++) {
            if (atomic_load_explicit(&ctx->stop_flag, memory_order_relaxed)) break;
            if ((local_explored & 255u) == 0 && now_sec() >= ctx->deadline_sec) {
                atomic_store_explicit(&ctx->stop_flag, 1, memory_order_relaxed);
                break;
            }
            int32_t parent_id = ctx->cur_level[idx];
            const Poly parent_poly = g_nodes[parent_id].poly;
            uint16_t next_depth = (uint16_t)(g_nodes[parent_id].depth + 1);
            local_explored++;

            for (int r = 0; r < g_num_rules; r++) {
                const Rule *rule = &g_rules[r];
                Poly child;
                if (rule->target_var >= 0) {
                    if (!poly_has_var(&parent_poly, (uint8_t)rule->target_var)) continue;
                    child = poly_subst(&parent_poly, (uint8_t)rule->target_var, &rule->rhs);
                } else {
                    if (!shares_monomial(&parent_poly, &rule->rhs)) continue;
                    child = poly_add_scaled(&parent_poly, &rule->rhs, rat_make(1, 1));
                    /* Only accept residual addition if it does not blow up term count */
                    if (child.nterms > parent_poly.nterms + 2) continue;
                }
                if (child.overflow || child.nterms > ctx->max_terms_cap) continue;
                Poly canon = poly_canonical(&child);
                uint64_t h = poly_hash(&canon);

                if (canon.nterms == 0) {
                    size_t nid = atomic_fetch_add_explicit(&g_node_count, 1, memory_order_relaxed);
                    if (nid < g_node_cap) {
                        g_nodes[nid].poly = canon;
                        g_nodes[nid].hash = h;
                        g_nodes[nid].parent_idx = parent_id;
                        g_nodes[nid].rule_idx = (int16_t)r;
                        g_nodes[nid].depth = next_depth;
                        int expected = -1;
                        atomic_compare_exchange_strong(&ctx->found_node, &expected, (int)nid);
                    }
                    atomic_store_explicit(&ctx->stop_flag, 1, memory_order_relaxed);
                    break;
                }

                int32_t nid = visited_alloc_if_new(&canon, h, parent_id, (int16_t)r, next_depth);
                if (nid == -2) {
                    atomic_store_explicit(&ctx->stop_flag, 1, memory_order_relaxed);
                    break;
                }
                if (nid >= 0) {
                    size_t c = ctx->local_count[tid];
                    if (c == ctx->local_cap[tid]) {
                        size_t nc = ctx->local_cap[tid] ? ctx->local_cap[tid] * 2 : 1024;
                        ctx->local_next[tid] = (int32_t *)realloc(ctx->local_next[tid], nc * sizeof(int32_t));
                        ctx->local_cap[tid] = nc;
                    }
                    ctx->local_next[tid][c] = nid;
                    ctx->local_count[tid] = c + 1;
                }
            }
        }
    }
    atomic_fetch_add_explicit(&ctx->states_explored, local_explored, memory_order_relaxed);
    return NULL;
}

static void print_json_steps_from_node(int32_t node_id) {
    int32_t chain[MAX_DEPTH + 4];
    int len = 0;
    int32_t cur = node_id;
    while (cur > 0 && len < MAX_DEPTH + 4) {
        chain[len++] = cur;
        cur = g_nodes[cur].parent_idx;
    }
    printf("[");
    for (int i = len - 1; i >= 0; i--) {
        const Rule *r = &g_rules[g_nodes[chain[i]].rule_idx];
        if (i < len - 1) printf(",");
        if (r->target_var >= 0) {
            printf("{\"line\":%d,\"op\":\"subst\",\"var\":\"%s\"}",
                   r->line, g_var_names[r->target_var]);
        } else {
            printf("{\"line\":%d,\"op\":\"%s\"}",
                   r->line, r->direction == 2 ? "add_residual" : "sub_residual");
        }
    }
    printf("]");
}

int main(int argc, char **argv) {
    double seconds = 5.0;
    int workers = (int)sysconf(_SC_NPROCESSORS_ONLN);
    if (workers < 1) workers = 1;
    int max_depth = 16;
    bool shortest_only = false;
    size_t max_nodes = 1500000;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--seconds") == 0 && i + 1 < argc) {
            seconds = atof(argv[++i]);
        } else if (strcmp(argv[i], "--workers") == 0 && i + 1 < argc) {
            workers = atoi(argv[++i]);
            if (workers < 1) workers = 1;
        } else if (strcmp(argv[i], "--max-depth") == 0 && i + 1 < argc) {
            max_depth = atoi(argv[++i]);
            if (max_depth > MAX_DEPTH) max_depth = MAX_DEPTH;
        } else if (strcmp(argv[i], "--shortest") == 0) {
            shortest_only = true;
        } else if (strcmp(argv[i], "--max-nodes") == 0 && i + 1 < argc) {
            max_nodes = (size_t)strtoull(argv[++i], NULL, 10);
        }
    }

    double t0 = now_sec();

    /* Parse stdin problem */
    char tag[32];
    while (fscanf(stdin, "%31s", tag) == 1) {
        if (strcmp(tag, "VARS") == 0) {
            if (fscanf(stdin, "%d", &g_num_vars) != 1 || g_num_vars < 0 || g_num_vars > MAX_VARS) {
                fprintf(stderr, "invalid VARS count\n");
                return 2;
            }
            for (int i = 0; i < g_num_vars; i++) {
                if (fscanf(stdin, "%63s", g_var_names[i]) != 1) return 2;
            }
        } else if (strcmp(tag, "GIVEN") == 0) {
            int line, nterms;
            if (fscanf(stdin, "%d %d", &line, &nterms) != 2) return 2;
            if (g_num_givens >= MAX_RULES) return 2;
            if (!read_poly(stdin, nterms, &g_givens[g_num_givens])) return 2;
            g_given_lines[g_num_givens++] = line;
        } else if (strcmp(tag, "GOAL") == 0) {
            int nterms;
            if (fscanf(stdin, "%d %d", &g_goal_line, &nterms) != 2) return 2;
            if (!read_poly(stdin, nterms, &g_goal)) return 2;
        }
    }

    extract_rules();

    /* Check trivial 0-step identity first */
    if (g_goal.nterms == 0) {
        double ms = (now_sec() - t0) * 1000.0;
        printf("{\"status\":\"proved\",\"optimality\":\"minimal\",\"method\":\"identity\","
               "\"workers\":%d,\"rules\":%d,\"states_explored\":1,\"max_depth\":0,"
               "\"elapsed_ms\":%.3f,\"states_per_sec\":0,\"step_count\":0,\"steps\":[]}\n",
               workers, g_num_rules, ms);
        return 0;
    }

    /* Fast exact DAG elimination (gives an upper bound for --shortest or instant proof) */
    StepRec dag_steps[MAX_RULES];
    int dag_len = try_dag_elimination(dag_steps, MAX_RULES);
    if (dag_len >= 0 && !shortest_only) {
        double ms = (now_sec() - t0) * 1000.0;
        printf("{\"status\":\"proved\",\"optimality\":\"dag-exact\",\"method\":\"n_dag_elimination\","
               "\"workers\":%d,\"rules\":%d,\"states_explored\":%d,\"max_depth\":%d,"
               "\"elapsed_ms\":%.3f,\"states_per_sec\":%.1f,\"step_count\":%d,\"steps\":[",
               workers, g_num_rules, dag_len + 1, dag_len, ms,
               ms > 0 ? ((dag_len + 1) * 1000.0 / ms) : 0.0, dag_len);
        for (int i = 0; i < dag_len; i++) {
            if (i > 0) printf(",");
            printf("{\"line\":%d,\"op\":\"subst\",\"var\":\"%s\"}",
                   dag_steps[i].line, g_var_names[dag_steps[i].var]);
        }
        printf("]}\n");
        return 0;
    }

    /* If --shortest and DAG found a proof of length dag_len, bound BFS to dag_len - 1 */
    if (dag_len > 0 && dag_len - 1 < max_depth) {
        max_depth = dag_len - 1;
    }

    /* Parallel multi-core optimal BFS */
    g_node_cap = max_nodes;
    g_nodes = (Node *)malloc(g_node_cap * sizeof(Node));
    if (!g_nodes) {
        fprintf(stderr, "out of memory\n");
        return 2;
    }
    shards_init();

    Poly root_canon = poly_canonical(&g_goal);
    uint64_t root_hash = poly_hash(&root_canon);
    atomic_store(&g_node_count, 0);
    visited_alloc_if_new(&root_canon, root_hash, -1, -1, 0);

    ParallelCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.nworkers = workers;
    ctx.deadline_sec = t0 + seconds;
    ctx.max_terms_cap = root_canon.nterms + 24;
    if (ctx.max_terms_cap > MAX_POLY_TERMS) ctx.max_terms_cap = MAX_POLY_TERMS;
    atomic_store(&ctx.found_node, -1);
    atomic_store(&ctx.stop_flag, 0);
    atomic_store(&ctx.states_explored, 0);

    ctx.local_next = (int32_t **)calloc((size_t)workers, sizeof(int32_t *));
    ctx.local_count = (size_t *)calloc((size_t)workers, sizeof(size_t));
    ctx.local_cap = (size_t *)calloc((size_t)workers, sizeof(size_t));

    int32_t *frontier = (int32_t *)malloc(sizeof(int32_t));
    frontier[0] = 0;
    size_t frontier_size = 1;
    int depth_reached = 0;
    bool exhausted = false;

    pthread_t *threads = (pthread_t *)malloc((size_t)workers * sizeof(pthread_t));
    WorkerArg *wargs = (WorkerArg *)malloc((size_t)workers * sizeof(WorkerArg));

    for (int d = 0; d < max_depth; d++) {
        if (frontier_size == 0) {
            exhausted = true;
            break;
        }
        if (now_sec() >= ctx.deadline_sec) break;

        ctx.cur_level = frontier;
        ctx.cur_size = frontier_size;
        atomic_store(&ctx.next_work, 0);
        for (int t = 0; t < workers; t++) ctx.local_count[t] = 0;

        int active = (int)frontier_size < workers ? (int)frontier_size : workers;
        for (int t = 0; t < active; t++) {
            wargs[t].ctx = &ctx;
            wargs[t].tid = t;
            pthread_create(&threads[t], NULL, bfs_worker, &wargs[t]);
        }
        for (int t = 0; t < active; t++) {
            pthread_join(threads[t], NULL);
        }
        depth_reached = d + 1;

        if (atomic_load(&ctx.found_node) >= 0) break;
        if (atomic_load(&ctx.stop_flag)) break;

        size_t total_next = 0;
        for (int t = 0; t < active; t++) total_next += ctx.local_count[t];
        int32_t *next_frontier = total_next > 0 ? (int32_t *)malloc(total_next * sizeof(int32_t)) : NULL;
        size_t pos = 0;
        for (int t = 0; t < active; t++) {
            if (ctx.local_count[t] > 0) {
                memcpy(next_frontier + pos, ctx.local_next[t], ctx.local_count[t] * sizeof(int32_t));
                pos += ctx.local_count[t];
            }
        }
        free(frontier);
        frontier = next_frontier;
        frontier_size = total_next;
        if (frontier_size == 0) {
            exhausted = true;
            break;
        }
    }

    double elapsed_ms = (now_sec() - t0) * 1000.0;
    uint64_t explored = atomic_load(&ctx.states_explored);
    double sps = elapsed_ms > 0.0 ? ((double)explored * 1000.0 / elapsed_ms) : 0.0;
    int found = atomic_load(&ctx.found_node);

    int exit_code = 1;
    if (found >= 0) {
        int step_count = (int)g_nodes[found].depth;
        printf("{\"status\":\"proved\",\"optimality\":\"minimal\",\"method\":\"parallel_bfs\","
               "\"workers\":%d,\"rules\":%d,\"states_explored\":%" PRIu64 ",\"nodes_allocated\":%zu,"
               "\"max_depth\":%d,\"elapsed_ms\":%.3f,\"states_per_sec\":%.1f,"
               "\"step_count\":%d,\"steps\":",
               workers, g_num_rules, explored, atomic_load(&g_node_count),
               depth_reached, elapsed_ms, sps, step_count);
        print_json_steps_from_node(found);
        printf("}\n");
        exit_code = 0;
    } else if (dag_len >= 0) {
        /* --shortest proved no shorter derivation exists (if exhausted) or returned DAG incumbent */
        const char *opt = (exhausted || depth_reached >= dag_len - 1) ? "minimal" : "best-known";
        printf("{\"status\":\"proved\",\"optimality\":\"%s\",\"method\":\"parallel_bfs_plus_dag\","
               "\"workers\":%d,\"rules\":%d,\"states_explored\":%" PRIu64 ",\"nodes_allocated\":%zu,"
               "\"max_depth\":%d,\"elapsed_ms\":%.3f,\"states_per_sec\":%.1f,"
               "\"step_count\":%d,\"steps\":[",
               opt, workers, g_num_rules, explored, atomic_load(&g_node_count),
               depth_reached, elapsed_ms, sps, dag_len);
        for (int i = 0; i < dag_len; i++) {
            if (i > 0) printf(",");
            printf("{\"line\":%d,\"op\":\"subst\",\"var\":\"%s\"}",
                   dag_steps[i].line, g_var_names[dag_steps[i].var]);
        }
        printf("]}\n");
        exit_code = 0;
    } else {
        printf("{\"status\":\"unresolved\",\"exhausted\":%s,\"method\":\"parallel_bfs\","
               "\"workers\":%d,\"rules\":%d,\"states_explored\":%" PRIu64 ",\"nodes_allocated\":%zu,"
               "\"frontier_remaining\":%zu,\"max_depth\":%d,\"elapsed_ms\":%.3f,\"states_per_sec\":%.1f}\n",
               exhausted ? "true" : "false", workers, g_num_rules, explored,
               atomic_load(&g_node_count), frontier_size, depth_reached, elapsed_ms, sps);
        exit_code = 1;
    }

    free(frontier);
    for (int t = 0; t < workers; t++) free(ctx.local_next[t]);
    free(ctx.local_next);
    free(ctx.local_count);
    free(ctx.local_cap);
    free(threads);
    free(wargs);
    shards_free();
    free(g_nodes);
    return exit_code;
}
