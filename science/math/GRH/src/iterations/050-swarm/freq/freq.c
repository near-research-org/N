// 050/freq — the long-range Moebius sawtooth, frequency by frequency.
//
//   N m(N) - 1 = sum_{d<=N} mu(d){N/d} = M(N)/2 + sum_{d<=N} mu(d) psi*(N/d)       (N > 1)
//   psi*(y) = {y} - 1/2 off the integers, 0 on them  = -sum_{h>=1} sin(2 pi h y)/(pi h).
//
// For each N in the input list this streams mu(d), d <= max N, through a segmented sieve
// (threads over d-chunks) and accumulates, as contributions to W*(N) = sum mu(d) psi*(N/d):
//   F      short part  d <= U = isqrt N
//   L      long part    U < d <= N
//   S[h]   h = 1..H : -(1/(pi h)) sum_{U<d<=N} mu(d) sin(2 pi h N/d), split into
//          "smooth" (h <= d^2/N, phase moves < 1 turn per unit d) and "osc" (h > d^2/N)
//   HARD[c] -sum_{U<d<=N} mu(d) G_{floor(c d^2/N)}(N/d)  for c = 1/4, 1, 4: every frequency on
//          the smooth side of the frequency fold d = sqrt(hN/c);  EASY = L - HARD.
//   BAND[j] (if bands requested) -sum_{U<d<=N} mu(d) [G_{2^{j+1}-1} - G_{2^j-1}](N/d)
// where G_X(y) = sum_{h=1}^X sin(2 pi h y)/(pi h) is evaluated in closed form (see Gfun).
// Also M(N), m(N) for the exact check W* = N m(N) - 1 - M(N)/2.
//
// Usage: ./freq H JBANDS N1 N2 ...   (JBANDS = 0: no bands; else bands j < JBANDS)
// Build: clang -O3 -mcpu=apple-m4 -o freq freq.c -lpthread
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <complex.h>

extern void __sincospi(double, double *, double *);

#define MAXN 64
#define MAXH 256
#define MAXJ 40
#define NC 6
// cuts 0..2: smooth side h <= c d^2/N (c = 1/4, 1, 4): the frequency fold d = sqrt(hN/c)
// cuts 3..5: h <= d^kappa/(2 pi N), kappa = 3 - 2 theta for theta = 7/8, 3/4, 1/2:
//            the cells where the height T = 2 pi h N/d is below d^{2(1-theta)}
static const double CUTC[3] = {0.25, 1.0, 4.0};
static const double KAPPA[3] = {1.25, 1.5, 2.0};

typedef unsigned __int128 u128;
typedef struct {
  double F, L, M, m, mc;  // mc: Kahan compensation for m
  double sm[MAXH + 1], os[MAXH + 1];
  double hard[NC];
  double band[MAXJ];
  long long Mi;
} Acc;

static int nN, H, JB;
static int64_t Ns[MAXN], Us[MAXN];
static int64_t Nmax;
static int64_t *primes;
static int nprimes;
static int64_t chunk = 1 << 22;
static int64_t next_lo = 1;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static Acc *glob;

// Si(z) by its power series (only used for z <= ~25)
static double Si(double z) {
  double t = z, s = z, z2 = z * z;
  for (int k = 1; k < 80; k++) {
    t *= -z2 / ((2.0 * k) * (2.0 * k + 1));
    double term = t / (2 * k + 1);
    s += term;
    if (fabs(term) < 1e-17 * fabs(s)) break;
  }
  return s;
}

// G_X(y), y = r/d in [0,1), X >= 1:  sum_{h=1}^X sin(2 pi h r/d)/(pi h)
static double Gfun(int64_t X, int64_t r, int64_t d) {
  if (r == 0) return 0.0;
  int sign = 1;
  if (2 * r > d) { r = d - r; sign = -1; }
  double y = (double)r / (double)d;
  int64_t n = X + 1;
  double sp, cp;
  __sincospi(y, &sp, &cp);
  double a = (double)n * 2.0 * sp;  // n |1 - z|
  if (a >= 22.0) {
    // T_n(z) = sum_{h>=n} z^h/h = z^n/(1-z) sum_k (-w)^k k!/(n(n+1)...(n+k)), w = z/(1-z)
    double s2, c2;
    __sincospi(2.0 * y, &s2, &c2);
    double complex z = c2 + I * s2;
    double complex omz = 1.0 - z;
    double complex w = z / omz;
    int64_t nr = (int64_t)(((u128)n * (u128)r) % (u128)d);
    double sn, cn;
    __sincospi(2.0 * (double)nr / (double)d, &sn, &cn);
    double complex zn = cn + I * sn;
    double complex term = 1.0 / (double)n, sum = term;
    double prev = cabs(term);
    for (int k = 0; k < 60; k++) {
      double complex nt = term * (-w * (double)(k + 1) / (double)(n + k + 1));
      double an = cabs(nt);
      if (an >= prev) break;  // asymptotic series: stop at the smallest term
      term = nt; prev = an;
      sum += term;
      if (an < 1e-16 * cabs(sum)) break;
    }
    double complex T = zn / omz * sum;
    return sign * ((0.5 - y) - cimag(T) / M_PI);
  } else {
    // pi G = Si(kx) - x/2 + I1/24 + 7 I3/5760 + 31 I5/967680, k = X+1/2, x = 2 pi y
    double k = (double)X + 0.5, x = 2.0 * M_PI * y, kx = k * x;
    double s = sin(kx), c = cos(kx);
    double I1 = (s - kx * c) / (k * k);
    double x2 = x * x, x3 = x2 * x;
    double I3 = -x3 * c / k + 3 * x2 * s / (k * k) + 6 * x * c / (k * k * k) - 6 * s / (k * k * k * k);
    double x4 = x2 * x2, x5 = x4 * x;
    // int t^5 sin(kt) = -t^5 c/k + 5t^4 s/k^2 + 20 t^3 c/k^3 - 60 t^2 s/k^4 - 120 t c/k^5 + 120 s/k^6
    double k2 = k * k, k3 = k2 * k, k4 = k3 * k, k5 = k4 * k, k6 = k5 * k;
    double I5 = -x5 * c / k + 5 * x4 * s / k2 + 20 * x3 * c / k3 - 60 * x2 * s / k4 - 120 * x * c / k5 + 120 * s / k6;
    double v = Si(kx) - x / 2 + I1 / 24 + 7 * I3 / 5760 + 31 * I5 / 967680;
    return sign * v / M_PI;
  }
}


// Same G_X(y), with the y-only quantities precomputed once per (d, N).
typedef struct { int64_t r, d; int sign; double y, sp, aw; double complex omz, w; } Gctx;
static inline void Gctx_init(Gctx *c, int64_t r, int64_t d) {
  c->sign = 1;
  if (2 * r > d) { r = d - r; c->sign = -1; }
  c->r = r; c->d = d;
  c->y = (double)r / (double)d;
  double cp, s2, c2;
  __sincospi(c->y, &c->sp, &cp);
  __sincospi(2.0 * c->y, &s2, &c2);
  double complex z = c2 + I * s2;
  c->omz = 1.0 - z;
  c->w = z / c->omz;
  c->aw = 1.0 / (2.0 * c->sp);
}
// nr = (X+1) * c->r mod d
static inline double Gctx_eval(const Gctx *c, int64_t X, int64_t nr) {
  int64_t n = X + 1;
  double a = (double)n * 2.0 * c->sp;
  if (a < 22.0) return Gfun(X, c->sign > 0 ? c->r : c->d - c->r, c->d);
  double sn, cn;
  __sincospi(2.0 * (double)nr / (double)c->d, &sn, &cn);
  double complex zn = cn + I * sn;
  double complex term = 1.0 / (double)n, sum = term;
  double mag = 1.0 / (double)n;
  for (int k = 0; k < 60; k++) {
    double ratio = c->aw * (double)(k + 1) / (double)(n + k + 1);
    if (ratio >= 1.0) break;
    term *= -c->w * ((double)(k + 1) / (double)(n + k + 1));
    sum += term;
    mag *= ratio;
    if (mag < 1e-17) break;
  }
  double complex T = zn / c->omz * sum;
  return c->sign * ((0.5 - c->y) - cimag(T) / M_PI);
}

static void *worker(void *arg) {
  (void)arg;
  Acc *acc = calloc(nN, sizeof(Acc));
  int8_t *mu = malloc(chunk);
  int64_t *pr = malloc(chunk * sizeof(int64_t));
  double sh[MAXH + 1];
  for (;;) {
    pthread_mutex_lock(&lock);
    int64_t lo = next_lo;
    next_lo += chunk;
    pthread_mutex_unlock(&lock);
    if (lo > Nmax) break;
    int64_t hi = lo + chunk - 1;
    if (hi > Nmax) hi = Nmax;
    int64_t len = hi - lo + 1;
    for (int64_t i = 0; i < len; i++) { mu[i] = 1; pr[i] = 1; }
    for (int q = 0; q < nprimes; q++) {
      int64_t p = primes[q];
      if (p * p > hi) break;
      int64_t st = ((lo + p - 1) / p) * p;
      for (int64_t m = st; m <= hi; m += p) { mu[m - lo] = -mu[m - lo]; pr[m - lo] *= p; }
      int64_t p2 = p * p;
      st = ((lo + p2 - 1) / p2) * p2;
      for (int64_t m = st; m <= hi; m += p2) mu[m - lo] = 0;
    }
    for (int64_t i = 0; i < len; i++) {
      int64_t d = lo + i;
      if (mu[i] != 0 && pr[i] != d) mu[i] = -mu[i];
    }
    for (int64_t i = 0; i < len; i++) {
      int mud = mu[i];
      if (!mud) continue;
      int64_t d = lo + i;
      for (int t = 0; t < nN; t++) {
        int64_t N = Ns[t];
        if (d > N) continue;
        Acc *A = &acc[t];
        A->Mi += mud;
        {  // Kahan for m
          double yk = (double)mud / (double)d - A->mc;
          double tk = A->m + yk;
          A->mc = (tk - A->m) - yk;
          A->m = tk;
        }
        int64_t r = N % d;
        double psi = r ? (double)r / (double)d - 0.5 : 0.0;
        if (d <= Us[t]) { A->F += mud * psi; continue; }
        A->L += mud * psi;
        if (r == 0) continue;  // every frequency vanishes at an integer
        double y = (double)r / (double)d;
        double s1, c1;
        __sincospi(2.0 * y, &s1, &c1);
        double complex z = c1 + I * s1, zh = 1.0;
        double dd = (double)d * (double)d / (double)N;  // d^2/N
        int64_t hcut = (int64_t)dd;
        double cum = 0.0;
        sh[0] = 0.0;
        for (int h = 1; h <= H; h++) {
          if ((h & 31) == 0) {  // re-anchor to kill drift
            int64_t hr = (int64_t)(((u128)h * (u128)r) % (u128)d);
            double sa, ca;
            __sincospi(2.0 * (double)hr / (double)d, &sa, &ca);
            zh = ca + I * sa;
          } else zh *= z;
          double s = cimag(zh) / (M_PI * h);
          cum += s;
          sh[h] = cum;
          if (h <= hcut) A->sm[h] -= mud * s; else A->os[h] -= mud * s;
        }
        Gctx gc;
        Gctx_init(&gc, r, d);
        for (int c = 0; c < NC; c++) {
          int64_t X = c < 3 ? (int64_t)(CUTC[c] * dd)
                            : (int64_t)(pow((double)d, KAPPA[c - 3]) / (2.0 * M_PI * (double)N));
          double g = 0.0;
          if (X >= 1) g = (X <= H) ? sh[X] : Gctx_eval(&gc, X, (int64_t)(((u128)(X + 1) * (u128)gc.r) % (u128)d));
          A->hard[c] -= mud * g;
        }
        if (JB) {
          double gprev = 0.0;  // G_{2^0-1} = 0
          int64_t nr = gc.r;   // 2^{j+1} r mod d, by doubling
          for (int j = 0; j < JB; j++) {
            nr = 2 * nr; if (nr >= d) nr -= d;
            int64_t X = ((int64_t)1 << (j + 1)) - 1;
            double g = (X <= H) ? sh[X] : Gctx_eval(&gc, X, nr);
            A->band[j] -= mud * (g - gprev);
            gprev = g;
          }
        }
      }
    }
  }
  pthread_mutex_lock(&lock);
  for (int t = 0; t < nN; t++) {
    Acc *A = &acc[t], *G = &glob[t];
    G->F += A->F; G->L += A->L; G->Mi += A->Mi; G->m += A->m - A->mc;
    for (int h = 0; h <= H; h++) { G->sm[h] += A->sm[h]; G->os[h] += A->os[h]; }
    for (int c = 0; c < NC; c++) G->hard[c] += A->hard[c];
    for (int j = 0; j < JB; j++) G->band[j] += A->band[j];
  }
  pthread_mutex_unlock(&lock);
  free(acc); free(mu); free(pr);
  return NULL;
}

#ifdef GTEST
int main(void) {
  // compare Gfun with direct summation
  double worst = 0; long long cnt = 0;
  srand(1);
  for (int it = 0; it < 4000; it++) {
    int64_t d = 1000 + rand() % 2000000;
    int64_t r = (it % 5 == 0) ? (rand() % 20) : rand() % d;
    if (it % 7 == 0) r = d - 1 - rand() % 20;
    int64_t X = (it%2) ? 33 + rand() % 300 : 33 + rand() % 200000;
    double s = 0;
    for (int64_t h = X; h >= 1; h--) {
      int64_t hr = (int64_t)(((u128)h * (u128)r) % (u128)d);
      s += sin(2 * M_PI * (double)hr / (double)d) / (M_PI * h);
    }
    Gctx gc; Gctx_init(&gc, r, d);
    double g = Gctx_eval(&gc, X, (int64_t)(((u128)(X + 1) * (u128)gc.r) % (u128)d));
    double e = fabs(g - s);
    if (e > worst) { worst = e; printf("X=%lld r=%lld d=%lld direct=%.12f G=%.12f err=%.2e\n", (long long)X, (long long)r, (long long)d, s, g, e); }
    cnt++;
  }
  printf("tests %lld worst %.3e\n", cnt, worst);
  return 0;
}
#else
int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: freq H JBANDS N...\n"); return 1; }
  H = atoi(argv[1]);
  JB = atoi(argv[2]);
  nN = argc - 3;
  Nmax = 0;
  for (int t = 0; t < nN; t++) {
    Ns[t] = atoll(argv[3 + t]);
    int64_t u = (int64_t)sqrtl((long double)Ns[t]);
    while (u * u > Ns[t]) u--;
    while ((u + 1) * (u + 1) <= Ns[t]) u++;
    Us[t] = u;
    if (Ns[t] > Nmax) Nmax = Ns[t];
  }
  int64_t P = (int64_t)sqrtl((long double)Nmax) + 2;
  char *isc = calloc(P + 1, 1);
  primes = malloc(sizeof(int64_t) * (P / 2 + 10));
  for (int64_t i = 2; i <= P; i++) {
    if (isc[i]) continue;
    primes[nprimes++] = i;
    for (int64_t j = i * i; j <= P; j += i) isc[j] = 1;
  }
  glob = calloc(nN, sizeof(Acc));
  int nth = 10;
  pthread_t th[64];
  for (int i = 0; i < nth; i++) pthread_create(&th[i], NULL, worker, NULL);
  for (int i = 0; i < nth; i++) pthread_join(th[i], NULL);
  // output: one block per N
  for (int t = 0; t < nN; t++) {
    Acc *A = &glob[t];
    double N = (double)Ns[t];
    double Wstar = A->F + A->L;
    double Nm = N * A->m;
    printf("N %lld U %lld M %lld Nm %.10f F %.10f L %.10f Wcheck %.3e\n", (long long)Ns[t], (long long)Us[t],
           A->Mi, Nm, A->F, A->L, Wstar - (Nm - 1 - 0.5 * A->Mi));
    printf("hard");
    for (int c = 0; c < NC; c++) printf(" %.10f", A->hard[c]);
    printf("\nsm");
    for (int h = 1; h <= H; h++) printf(" %.10f", A->sm[h]);
    printf("\nos");
    for (int h = 1; h <= H; h++) printf(" %.10f", A->os[h]);
    printf("\nband");
    for (int j = 0; j < JB; j++) printf(" %.10f", A->band[j]);
    printf("\n");
  }
  return 0;
}
#endif
