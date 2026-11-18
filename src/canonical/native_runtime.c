/* Runtime used by N's native emitter. Source expressions are compiled to C. */
#include <errno.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { POSITIVE = 1, NONNEGATIVE = 2, NEGATIVE = 4, NONPOSITIVE = 8,
       NONZERO = 16, NATURAL = 32, PRIME = 64 };
enum reading { REAL, AMOUNT, CIRCLE };

typedef struct {
    unsigned scope;
    const char *name;
    unsigned domains;
    const char *fixed;
    int bound;
    double value;
} Binding;

typedef struct {
    unsigned scope, line;
    int comparison;
    double real, imaginary;
} Result;

static const double n_e = 0x1.5bf0a8b145769p+1;
static const double n_pi = 0x1.921fb54442d18p+1;

static int number(const char *text, double *value) {
    if (!strcmp(text, "e")) { *value = n_e; return 1; }
    if (!strcmp(text, "pi")) { *value = n_pi; return 1; }
    char *end;
    errno = 0;
    double x = strtod(text, &end);
    if (end == text || errno == ERANGE || !isfinite(x)) return 0;
    if (*end == '/') {
        const char *denominator = end + 1;
        errno = 0;
        double d = strtod(denominator, &end);
        if (end == denominator || errno == ERANGE || !isfinite(d) || d == 0) return 0;
        double quotient = x / d;
        if (quotient == 0 && x != 0) return 0;
        x = quotient;
    }
    if (*end || !isfinite(x)) return 0;
    *value = x;
    return 1;
}

static int prime(uint64_t x) {
    if (x < 2 || x % 2 == 0) return x == 2;
    for (uint64_t d = 3; d <= x / d; d += 2)
        if (x % d == 0) return 0;
    return 1;
}

static int accepts(unsigned domains, double x) {
    if ((domains & POSITIVE) && x <= 0) return 0;
    if ((domains & NONNEGATIVE) && x < 0) return 0;
    if ((domains & NEGATIVE) && x >= 0) return 0;
    if ((domains & NONPOSITIVE) && x > 0) return 0;
    if ((domains & NONZERO) && x == 0) return 0;
    if (domains & (NATURAL | PRIME)) {
        if (x < 0 || x > 9007199254740991.0 || trunc(x) != x) return 0;
        if ((domains & PRIME) && !prime((uint64_t)x)) return 0;
    }
    return 1;
}

static int bind(int argc, char **argv, Binding *bindings, size_t count) {
    if (argc == 2 && !strcmp(argv[1], "--help")) {
        printf("Usage: %s [[SCOPE:]SYMBOL=VALUE ...]\n", argv[0]);
        for (size_t i = 0; i < count; ++i)
            printf("  %u:%s%s\n", bindings[i].scope, bindings[i].name,
                   bindings[i].fixed ? " (fixed at build time)" : "");
        return 0;
    }
    for (size_t i = 0; i < count; ++i) {
        Binding *b = &bindings[i];
        if (!b->fixed) continue;
        if (!number(b->fixed, &b->value)) {
            fprintf(stderr, "Invalid fixed assignment: %u:%s\n", b->scope, b->name);
            return 2;
        }
        b->bound = 1;
    }
    for (int i = 1; i < argc; ++i) {
        const char *name = argv[i];
        const char *equal = strchr(name, '=');
        double value;
        if (!equal || !number(equal + 1, &value)) {
            fprintf(stderr, "Expected [SCOPE:]SYMBOL=VALUE with a finite number: %s\n", argv[i]);
            return 2;
        }
        unsigned long scope = 0;
        const char *colon = strchr(name, ':');
        if (colon && colon < equal) {
            char *end;
            errno = 0;
            scope = strtoul(name, &end, 10);
            if (name[0] < '0' || name[0] > '9' || end != colon || scope == 0 || errno == ERANGE) {
                fprintf(stderr, "Invalid scope in assignment: %s\n", argv[i]);
                return 2;
            }
            name = colon + 1;
        }
        size_t size = (size_t)(equal - name);
        int found = 0;
        for (size_t k = 0; k < count; ++k) {
            Binding *b = &bindings[k];
            if (scope && scope != b->scope) continue;
            if (strlen(b->name) != size || memcmp(b->name, name, size)) continue;
            found = 1;
            if (b->bound) {
                fprintf(stderr, "Duplicate or fixed assignment: %u:%s\n", b->scope, b->name);
                return 2;
            }
            b->bound = 1;
            b->value = value;
        }
        if (!found) {
            fprintf(stderr, "Unknown input: %s\n", argv[i]);
            return 2;
        }
    }
    for (size_t i = 0; i < count; ++i) {
        Binding *b = &bindings[i];
        if (!b->bound) {
            fprintf(stderr, "Missing assignment: %u:%s (see --help)\n", b->scope, b->name);
            return 2;
        }
        if (!accepts(b->domains, b->value)) {
            fprintf(stderr, "Assignment outside the declared domain: %u:%s\n", b->scope, b->name);
            return 2;
        }
    }
    return 1;
}

/* Keep small residuals when large contributions cancel. */
static void accumulate(double *sum, double *correction, double value) {
    double next = *sum + value;
    if (fabs(*sum) >= fabs(value))
        *correction += (*sum - next) + value;
    else
        *correction += (value - next) + *sum;
    *sum = next;
}

static int record(Result *row, enum reading mode, double x) {
    if (row->comparison) {
        row->real = x;
    } else if (mode == CIRCLE) {
        row->real = cos(2 * n_pi * x);
        row->imaginary = sin(2 * n_pi * x);
    } else {
        row->real = mode == REAL ? exp(x) : x;
    }
    if (!isfinite(x) || !isfinite(row->real) || !isfinite(row->imaginary) ||
        (!row->comparison && mode == REAL && row->real == 0)) {
        fprintf(stderr, "Numeric range exceeded at scope %u, line %u\n", row->scope, row->line);
        return 0;
    }
    return 1;
}

static int report(const Result *rows, size_t count, enum reading mode) {
    static const char *names[] = {"real", "amount", "circle"};
    const double tolerance = 1e-12;
    int status = 0;
    unsigned scope = 0;
    printf("{\"interpretation\":\"%s\",\"absolute_tolerance\":%.17g,\"scopes\":[",
           names[mode], tolerance);
    for (size_t i = 0; i < count; ++i) {
        const Result *row = &rows[i];
        if (row->scope != scope) {
            if (scope) printf("]},");
            scope = row->scope;
            printf("{\"scope\":%u,\"statements\":[", scope);
        } else {
            putchar(',');
        }
        printf("{\"line\":%u,", row->line);
        if (row->comparison) {
            int matches = fabs(row->real) <= tolerance;
            printf("\"residual\":%.17g,\"matches\":%s", row->real, matches ? "true" : "false");
            if (!matches) status = 1;
        } else if (mode == CIRCLE) {
            printf("\"value\":{\"real\":%.17g,\"imaginary\":%.17g}", row->real, row->imaginary);
        } else {
            printf("\"value\":%.17g", row->real);
        }
        putchar('}');
    }
    puts("]}]}");
    return status;
}
