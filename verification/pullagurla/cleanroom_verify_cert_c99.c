/*
 * cleanroom_verify_cert_c99.c — Independent Zero-Shared-Code Clean-Room C99 Verifier
 * for 4D Borsuk Low-Radius Asymmetric 3-Phase Certificates (cert_r3092.txt & cert_r3090.txt).
 *
 * Written from scratch using independent algorithmic choices:
 *  - Binary restoring integer square root (no Newton loop)
 *  - Independent 20-term alternating Taylor trig bounds at internal scale 10^24 -> 10^12
 *  - Independent exact matrix construction of G_1~, G_2~, G_3~, G_4 and D_err from scratch
 *  - Independent exact Gershgorin residual check + independent non-centered-fallback/centered 3D evaluator
 *  - Strict C99 (-std=c99 -O3 -Wall -Wextra -Werror), zero floating-point types or -lm.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 s128;
typedef unsigned __int128 u128;

#define BOX_U  10000000LL
#define BOX_U2 ((s128)100000000000000LL)
#define TRIG_S ((s128)1000000000000LL)
#define CERT_D ((s128)100000000LL)
#define CHOL_S ((s128)10000000000LL)
#define QUAD_S ((s128)1000000000000LL)

static void fail(const char *msg) {
    fprintf(stderr, "CLEANROOM FAIL: %s\n", msg);
    exit(3);
}

static s128 fl_div(s128 a, s128 b) {
    if (b <= 0) fail("nonpositive divisor");
    return (a >= 0) ? (a / b) : -((-a + b - 1) / b);
}

static s128 cl_div(s128 a, s128 b) {
    if (b <= 0) fail("nonpositive divisor");
    return (a >= 0) ? ((a + b - 1) / b) : -((-a) / b);
}

static s128 abs128(s128 x) { return x < 0 ? -x : x; }
static s128 max128(s128 a, s128 b) { return a > b ? a : b; }
static s128 min128(s128 a, s128 b) { return a < b ? a : b; }

/* Binary restoring exact integer square root (completely different algorithm from Newton) */
static s128 sqrt_fl(s128 n) {
    if (n <= 0) return 0;
    u128 un = (u128)n;
    u128 res = 0;
    u128 bit = (u128)1 << 126;
    while (bit > un) bit >>= 2;
    while (bit != 0) {
        if (un >= res + bit) {
            un -= res + bit;
            res = (res >> 1) + bit;
        } else {
            res >>= 1;
        }
        bit >>= 2;
    }
    return (s128)res;
}

static s128 sqrt_cl(s128 n) {
    if (n <= 0) return 0;
    s128 r = sqrt_fl(n);
    return (r * r < n) ? (r + 1) : r;
}

/* Global verified state */
typedef struct {
    s128 rn, rd, mn, md, m2n, m2d;
    s128 h0, beta, delta, a2, b, qang;
    s128 r_sqrt_up, omr_lo, omr_hi;
    s128 s5_lo, s5_hi;
    s128 c_h0, s_h0, c_be, s_be, c_de, s_de;
    s128 k_h0_lo, l_h0_hi, k_out_lo, l_out_hi;
} Ctx;

/* Independent 18-term alternating Taylor series at internal scale 10^23 */
static void trig_bounds_cr(s128 p, s128 q, s128 *clo, s128 *chi, s128 *slo, s128 *shi) {
    if (!(p > 0 && q > 0 && p <= 2 * q && q <= 1000000)) fail("angle out of range");
    const s128 B = (s128)100000000000LL * (s128)1000000000000LL; /* 10^23 */
    const s128 DOWN = B / TRIG_S; /* 10^11 */
    s128 tl = B, th = B, cl = B, ch = B;
    for (int k = 1; k <= 18; k++) {
        s128 den = q * q * (s128)(2 * k - 1) * (s128)(2 * k);
        tl = (tl * p * p) / den;
        th = cl_div(th * p * p, den);
        if (k & 1) { cl -= th; ch -= tl; } else { cl += tl; ch += th; }
    }
    /* k=19 is negative so subtract upper bound of next term from cl */
    { s128 den = q * q * (s128)37 * (s128)38; cl -= cl_div(th * p * p, den); }
    *clo = fl_div(cl, DOWN);
    *chi = cl_div(ch, DOWN);

    tl = (B * p) / q; th = cl_div(B * p, q);
    s128 sl = tl, sh = th;
    for (int k = 1; k <= 18; k++) {
        s128 den = q * q * (s128)(2 * k) * (s128)(2 * k + 1);
        tl = (tl * p * p) / den;
        th = cl_div(th * p * p, den);
        if (k & 1) { sl -= th; sh -= tl; } else { sl += tl; sh += th; }
    }
    { s128 den = q * q * (s128)38 * (s128)39; sl -= cl_div(th * p * p, den); }
    *slo = fl_div(sl, DOWN);
    *shi = cl_div(sh, DOWN);
    if (*chi < *clo || *shi < *slo) fail("trig inverted");
}

static s128 pick_mid(s128 lo, s128 hi) {
    if (hi - lo > 2) fail("trig bracket wider than 2");
    s128 m = (lo + hi) / 2;
    if (!(m - 1 <= lo && hi <= m + 1)) fail("mid enclosure failed");
    return m;
}

static void init_ctx(Ctx *C) {
    if (!(C->rn > 0 && 2 * C->rn < C->rd)) fail("invalid r");
    C->mn = C->rd - 2 * C->rn;
    C->md = 2 * C->rn;
    C->m2n = C->mn * C->mn;
    C->m2d = C->md * C->md;

    /* Rational geometric & measure checks */
    if (!(8 * C->m2n > 3 * C->m2d && 5 * C->mn > 3 * C->md)) fail("M bounds");
    {
        s128 lhs = 2 * 92 * 92 + 26000;
        if (!(lhs * lhs > (s128)140 * 92 * 92 * (10000 - 92 * 92))) fail("complementarity");
    }
    if (!(40 * C->m2d > 45 * C->m2n && 240 * C->m2d < 645 * C->m2n &&
          24 * C->m2d < 69 * C->m2n && 21 * C->m2n < 12 * C->m2d)) fail("L(s) bounds");
    s128 cm = max128(C->h0, C->beta + C->delta);
    if (!(45 * cm * 106 < 666 * C->qang)) fail("3-cluster measure");
    if (!(2 * C->a2 < C->b && 35 * C->b > 44 * C->qang)) fail("cluster sep");
    if (!(15 * (44 * C->qang - 28 * C->b) * 106 < 666 * 7 * C->qang)) fail("4-cluster measure");
    if (!(4 * C->a2 <= C->qang && C->h0 < C->a2 && C->beta > 0 && C->delta > 0 && C->beta + C->delta <= C->h0))
        fail("angle ordering");

    C->s5_lo = sqrt_fl((s128)5 * TRIG_S * TRIG_S);
    C->s5_hi = sqrt_cl((s128)5 * TRIG_S * TRIG_S);
    if (!(C->s5_lo * C->s5_lo < (s128)5 * TRIG_S * TRIG_S && (s128)5 * TRIG_S * TRIG_S < C->s5_hi * C->s5_hi))
        fail("sqrt5");

    s128 cl, ch, sl, sh;
    trig_bounds_cr(C->h0, C->qang, &cl, &ch, &sl, &sh);
    C->c_h0 = pick_mid(cl, ch); C->s_h0 = pick_mid(sl, sh);
    C->k_h0_lo = (2 * cl + (C->s5_lo * sl) / TRIG_S) / 3;
    C->l_h0_hi = cl_div(cl_div(C->s5_hi * ch, TRIG_S) - 2 * sl, 3);
    if (!(C->k_h0_lo > 0 && C->l_h0_hi > 0)) fail("h0 K/L");

    trig_bounds_cr(C->beta, C->qang, &cl, &ch, &sl, &sh);
    C->c_be = pick_mid(cl, ch); C->s_be = pick_mid(sl, sh);
    if (!((2 * cl + (C->s5_lo * sl) / TRIG_S) > 0 && ((C->s5_lo * cl) / TRIG_S - 2 * sh) > 0)) fail("beta K/L");

    trig_bounds_cr(C->delta, C->qang, &cl, &ch, &sl, &sh);
    C->c_de = pick_mid(cl, ch); C->s_de = pick_mid(sl, sh);
    if (!((2 * cl + (C->s5_lo * sl) / TRIG_S) > 0 && ((C->s5_lo * cl) / TRIG_S - 2 * sh) > 0)) fail("delta K/L");

    s128 cal, cah, sal, sah, cbl, cbh, sbl, sbh;
    trig_bounds_cr(C->a2, C->qang, &cal, &cah, &sal, &sah);
    trig_bounds_cr(C->b,  C->qang, &cbl, &cbh, &sbl, &sbh);
    if (!(cal > 0 && sal > 0 && cbl > 0 && sbl > 0)) fail("a2/b quadrant");
    if (!(((C->s5_lo * cal) / TRIG_S - 2 * sah) > 0)) fail("L(a2) > 0");
    s128 ka = (2 * cal + (C->s5_lo * sal) / TRIG_S) / 3;
    s128 kb = (2 * cbl + (C->s5_lo * sbl) / TRIG_S) / 3;
    C->k_out_lo = min128(ka, kb);
    s128 la = cl_div(cl_div(C->s5_hi * cah, TRIG_S) - 2 * sal, 3);
    s128 lb = cl_div(2 * sbh - (C->s5_lo * cbl) / TRIG_S, 3);
    C->l_out_hi = max128(max128(la, lb), 0);
    if (!(C->k_out_lo > 0)) fail("k_out_lo <= 0");

    C->r_sqrt_up = sqrt_cl(cl_div(C->rn * BOX_U2, C->rd));
    C->omr_lo = fl_div((C->rd - C->rn) * BOX_U2, C->rd);
    C->omr_hi = cl_div((C->rd - C->rn) * BOX_U2, C->rd);
}

typedef struct { int64_t s0, s1, d0, d1, f0, f1; } B3;
typedef struct {
    B3 b; int feas;
    int64_t C0, C1, Z0, Z1, D0, D1, F0, F1, t0;
} E3;

static int64_t amin64(int64_t a, int64_t b) { return (a <= 0 && b >= 0) ? 0 : (a > 0 ? a : -b); }
static int64_t amax64(int64_t a, int64_t b) { int64_t u = a < 0 ? -a : a, v = b < 0 ? -b : b; return u > v ? u : v; }

static s128 Lpoly(const Ctx *C, s128 s) {
    return C->m2d * (4 * BOX_U2 - 20 * (s128)BOX_U * s + 40 * s * s)
         - C->m2n * (9 * BOX_U2 - 30 * (s128)BOX_U * s + 45 * s * s);
}

static s128 T6poly(s128 s, s128 da, s128 fa) {
    return 9 * BOX_U2 - 30 * (s128)BOX_U * s + 30 * s * s + 15 * da * da + 15 * fa * fa;
}

static E3 eval3(const Ctx *C, B3 b) {
    E3 r; r.feas = 0;
    if (b.s0 > b.s1 || b.d0 > b.d1 || b.f0 > b.f1) return r;
    int64_t dm = amin64(b.d0, b.d1);
    s128 rhs = 15 * C->m2n * (s128)dm * (s128)dm;
    s128 L0 = Lpoly(C, b.s0);
    if (L0 < rhs) return r;
    if (Lpoly(C, b.s1) < rhs) {
        int64_t lo = b.s0, hi = b.s1;
        while (hi - lo > 1) {
            int64_t mid = lo + ((hi - lo) >> 1);
            if (Lpoly(C, mid) >= rhs) lo = mid; else hi = mid;
        }
        b.s1 = hi;
    }
    int64_t dcap = (int64_t)sqrt_cl(cl_div(L0, 15 * C->m2n));
    if (b.d0 < -dcap) b.d0 = -dcap;
    if (b.d1 >  dcap) b.d1 =  dcap;
    if (b.d0 > b.d1) return r;
    if (b.f0 < -b.s1) b.f0 = -b.s1;
    if (b.f1 >  b.s1) b.f1 =  b.s1;
    if (b.f0 > b.f1) return r;
    int64_t fm = amin64(b.f0, b.f1);
    if (b.s0 < fm) b.s0 = fm;
    if (b.s0 > b.s1) return r;

    dm = amin64(b.d0, b.d1);
    int64_t dM = amax64(b.d0, b.d1), fM = amax64(b.f0, b.f1);
    s128 s0 = b.s0, s1 = b.s1;
    s128 nh = 4 * BOX_U2 - 20 * (s128)BOX_U * s0 + 25 * s0 * s0 + 15 * (s128)fM * fM;
    s128 dl = T6poly(s0, dm, fM);
    if (nh * C->m2d < dl * C->m2n) return r;

    s128 nlo = 3 * (s128)BOX_U - 5 * s1, nhi = 3 * (s128)BOX_U - 5 * s0;
    r.C0 = (int64_t)sqrt_fl(fl_div(nlo * nlo * BOX_U2, T6poly(s1, dM, fM)));
    r.C1 = (int64_t)min128(sqrt_cl(cl_div(nhi * nhi * BOX_U2, T6poly(s0, dm, fm))), BOX_U);
    r.Z0 = (int64_t)sqrt_fl(fl_div(5 * s0 * s0 * BOX_U2, T6poly(s0, dM, fM)));
    r.Z1 = (int64_t)sqrt_cl(cl_div(5 * s1 * s1 * BOX_U2, T6poly(s1, dm, fm)));

    s128 d0 = b.d0, d1 = b.d1, f0 = b.f0, f1 = b.f1;
    r.D0 = (d0 >= 0) ? (int64_t)sqrt_fl(fl_div(15 * d0 * d0 * BOX_U2, T6poly(s0, d0, fM)))
                     : -(int64_t)sqrt_cl(cl_div(15 * d0 * d0 * BOX_U2, T6poly(s1, -d0, fm)));
    r.D1 = (d1 >= 0) ? (int64_t)sqrt_cl(cl_div(15 * d1 * d1 * BOX_U2, T6poly(s1, d1, fm)))
                     : -(int64_t)sqrt_fl(fl_div(15 * d1 * d1 * BOX_U2, T6poly(s0, -d1, fM)));
    r.F0 = (f0 >= 0) ? (int64_t)sqrt_fl(fl_div(15 * f0 * f0 * BOX_U2, T6poly(s0, dM, f0)))
                     : -(int64_t)sqrt_cl(cl_div(15 * f0 * f0 * BOX_U2, T6poly(s1, dm, -f0)));
    r.F1 = (f1 >= 0) ? (int64_t)sqrt_cl(cl_div(15 * f1 * f1 * BOX_U2, T6poly(s1, dm, f1)))
                     : -(int64_t)sqrt_fl(fl_div(15 * f1 * f1 * BOX_U2, T6poly(s0, dM, -f1)));

    s128 zu = cl_div(C->rn * nh * BOX_U2, C->rd * dl);
    s128 td = sqrt_cl(C->omr_hi + zu) + sqrt_cl(zu);
    r.t0 = (int64_t)fl_div(C->omr_lo, td);
    if (r.t0 <= 0 || r.t0 > C->r_sqrt_up) fail("t0 range");
    r.b = b; r.feas = 1;
    return r;
}

static void bisect3(B3 b, B3 *l, B3 *r) {
    int64_t ws = 4 * (b.s1 - b.s0), wd = b.d1 - b.d0, wf = 2 * (b.f1 - b.f0);
    *l = b; *r = b;
    if (ws >= wd && ws >= wf && b.s1 - b.s0 > 1) { int64_t m = b.s0 + ((b.s1 - b.s0) >> 1); l->s1 = m; r->s0 = m; }
    else if (wd >= wf && b.d1 - b.d0 > 1)        { int64_t m = b.d0 + ((b.d1 - b.d0) >> 1); l->d1 = m; r->d0 = m; }
    else if (b.f1 - b.f0 > 1)                    { int64_t m = b.f0 + ((b.f1 - b.f0) >> 1); l->f1 = m; r->f0 = m; }
    else fail("atomic 3D box");
}

static uint64_t g_conc = 0, g_out = 0, g_3d = 0;

static void verify_conc(const Ctx *C, B3 b, int dep) {
    if (dep > 40) fail("conc depth");
    E3 e = eval3(C, b);
    if (!e.feas || 100 * (s128)e.C0 >= 92 * (s128)BOX_U) { g_conc++; return; }
    B3 l, r; bisect3(e.b, &l, &r);
    verify_conc(C, l, dep + 1); verify_conc(C, r, dep + 1);
}

static void verify_outer(const Ctx *C, B3 a, B3 b, int dep) {
    if (dep > 50) fail("outer depth");
    E3 ea = eval3(C, a); if (!ea.feas) { g_out++; return; }
    E3 eb = eval3(C, b); if (!eb.feas) { g_out++; return; }
    s128 cc_zz = (s128)ea.C0 * eb.C0 - (s128)ea.Z1 * eb.Z1;
    if (cc_zz >= 0) {
        s128 cz_zc = (s128)ea.C1 * eb.Z1 + (s128)ea.Z1 * eb.C1;
        s128 df = (s128)ea.D1 * eb.F1 + (s128)ea.F1 * eb.D1;
        s128 num = C->k_out_lo * cc_zz - C->l_out_hi * cz_zc - TRIG_S * df;
        if (num > 0) {
            s128 g = fl_div(num, TRIG_S * (s128)BOX_U);
            s128 ta = ea.t0, tb = eb.t0;
            if ((ta * ta + tb * tb - BOX_U2) * (s128)BOX_U + 2 * ta * tb * g > 0) { g_out++; return; }
        }
    }
    int64_t sa = max128(3 * (ea.b.s1 - ea.b.s0), ea.b.d1 - ea.b.d0);
    int64_t sb = max128(3 * (eb.b.s1 - eb.b.s0), eb.b.d1 - eb.b.d0);
    B3 c1, c2;
    if (sa >= sb) {
        c1 = ea.b; c2 = ea.b;
        if (3 * (ea.b.s1 - ea.b.s0) >= ea.b.d1 - ea.b.d0 && ea.b.s1 - ea.b.s0 > 1) {
            int64_t m = ea.b.s0 + ((ea.b.s1 - ea.b.s0) >> 1); c1.s1 = m; c2.s0 = m;
        } else if (ea.b.d1 - ea.b.d0 > 1) {
            int64_t m = ea.b.d0 + ((ea.b.d1 - ea.b.d0) >> 1); c1.d1 = m; c2.d0 = m;
        } else fail("outer atomic");
        verify_outer(C, c1, eb.b, dep + 1); verify_outer(C, c2, eb.b, dep + 1);
    } else {
        c1 = eb.b; c2 = eb.b;
        if (3 * (eb.b.s1 - eb.b.s0) >= eb.b.d1 - eb.b.d0 && eb.b.s1 - eb.b.s0 > 1) {
            int64_t m = eb.b.s0 + ((eb.b.s1 - eb.b.s0) >> 1); c1.s1 = m; c2.s0 = m;
        } else if (eb.b.d1 - eb.b.d0 > 1) {
            int64_t m = eb.b.d0 + ((eb.b.d1 - eb.b.d0) >> 1); c1.d1 = m; c2.d0 = m;
        } else fail("outer atomic");
        verify_outer(C, ea.b, c1, dep + 1); verify_outer(C, ea.b, c2, dep + 1);
    }
}

static int check_d13(const Ctx *C, B3 b1, B3 b3) {
    E3 e1 = eval3(C, b1); if (!e1.feas) return 1;
    E3 e3 = eval3(C, b3); if (!e3.feas) return 1;
    s128 cc_zz = (s128)e1.C0 * e3.C0 - (s128)e1.Z1 * e3.Z1;
    if (cc_zz < 0) return 0;
    s128 cz_zc = (s128)e1.C1 * e3.Z1 + (s128)e1.Z1 * e3.C1;
    s128 p1 = (s128)e1.D0 * e3.F0, p2 = (s128)e1.D0 * e3.F1, p3 = (s128)e1.D1 * e3.F0, p4 = (s128)e1.D1 * e3.F1;
    s128 df_lo = min128(min128(p1, p2), min128(p3, p4));
    s128 q1 = (s128)e1.F0 * e3.D0, q2 = (s128)e1.F0 * e3.D1, q3 = (s128)e1.F1 * e3.D0, q4 = (s128)e1.F1 * e3.D1;
    s128 fd_lo = min128(min128(q1, q2), min128(q3, q4));
    s128 num = C->k_h0_lo * cc_zz - C->l_h0_hi * cz_zc + TRIG_S * (df_lo + fd_lo);
    if (num <= 0) return 0;
    s128 g = fl_div(num, TRIG_S * (s128)BOX_U);
    s128 t1 = e1.t0, t3 = e3.t0;
    return ((t1 * t1 + t3 * t3 - BOX_U2) * (s128)BOX_U + 2 * t1 * t3 * g > 0);
}

/* Build S_int = Phi*TS - (G4 + l1*G1~ + l2*G2~ + l3*G3~) - D_err explicitly from first principles */
static void check_psd17(const Ctx *C, int64_t l1, int64_t l2, int64_t l3, int64_t ctot,
                        const int64_t Q[4][4][4], const int64_t b[4][4], const int64_t L[17][17]) {
    if (l1 < 0 || l2 < 0 || l3 < 0) fail("neg lambda");
    s128 S[17][17];
    memset(S, 0, sizeof(S));
    /* Phi */
    for (int k = 0; k < 4; k++) {
        for (int i = 0; i < 4; i++) {
            for (int j = 0; j < 4; j++) S[4*k+i][4*k+j] = (s128)Q[k][i][j] * TRIG_S;
            S[4*k+i][16] = (s128)b[k][i] * TRIG_S;
            S[16][4*k+i] = (s128)b[k][i] * TRIG_S;
        }
    }
    S[16][16] = (s128)ctot * TRIG_S;
    /* -G4 = -(||x2 - y2||^2 - 1) */
    for (int i = 0; i < 4; i++) {
        S[8+i][8+i] -= CERT_D * TRIG_S;
        S[12+i][12+i] -= CERT_D * TRIG_S;
        S[8+i][12+i] += CERT_D * TRIG_S;
        S[12+i][8+i] += CERT_D * TRIG_S;
    }
    S[16][16] += CERT_D * TRIG_S;

    /* Helper for -lam * (1 - ||x_a - R~(c,s) x_b||^2) = +lam*(||x_a||^2 + ||x_b||^2 - 2 x_a^T R~ x_b - 1) */
    const int pa[3] = {0, 2, 0}, pb[3] = {1, 1, 3};
    const s128 lm[3] = {l1, l2, l3};
    const s128 cs[3] = {C->c_h0, C->c_de, C->c_be};
    const s128 sn[3] = {C->s_h0, C->s_de, C->s_be};
    for (int m = 0; m < 3; m++) {
        int ra = 4 * pa[m], rb = 4 * pb[m];
        s128 lam = lm[m], c = cs[m], s = sn[m];
        for (int i = 0; i < 4; i++) {
            S[ra+i][ra+i] += lam * TRIG_S - 2 * lam; /* includes -D_err = -2*lam! */
            S[rb+i][rb+i] += lam * TRIG_S - 2 * lam;
        }
        /* -lam * R~ at (ra, rb) and -lam * R~^T at (rb, ra) */
        S[ra+0][rb+0] -= lam * c; S[rb+0][ra+0] -= lam * c;
        S[ra+0][rb+1] += lam * s; S[rb+1][ra+0] += lam * s;
        S[ra+1][rb+0] -= lam * s; S[rb+0][ra+1] -= lam * s;
        S[ra+1][rb+1] -= lam * c; S[rb+1][ra+1] -= lam * c;
        S[ra+2][rb+2] -= lam * TRIG_S; S[rb+2][ra+2] -= lam * TRIG_S;
        S[ra+3][rb+3] -= lam * TRIG_S; S[rb+3][ra+3] -= lam * TRIG_S;
        S[16][16] -= lam * TRIG_S;
    }

    /* Exact symmetry & Gershgorin check on R = S - L L^T */
    for (int i = 0; i < 17; i++) {
        s128 diag = 0, off = 0;
        for (int j = 0; j < 17; j++) {
            if (S[i][j] != S[j][i]) fail("S asym");
            s128 dot = 0;
            int km = i < j ? i : j;
            for (int k = 0; k <= km; k++) dot += (s128)L[i][k] * (s128)L[j][k];
            s128 r = S[i][j] - dot;
            if (i == j) diag = r; else off += abs128(r);
        }
        if (diag < off) fail("Gershgorin PSD failed");
    }
}

static void verify_3d(const Ctx *C, B3 bx, int isI, const int64_t Qk[4][4], const int64_t bk[4], int64_t mt, int dep) {
    if (dep > 60) fail("3D depth");
    E3 e = eval3(C, bx);
    if (!e.feas) { g_3d++; return; }
    int64_t ul[4], uh[4];
    if (isI) {
        ul[0]=e.C0; uh[0]=e.C1; ul[1]=e.Z0; uh[1]=e.Z1; ul[2]=e.D0; uh[2]=e.D1; ul[3]=e.F0; uh[3]=e.F1;
    } else {
        ul[0]=(int64_t)fl_div(-2*(s128)e.C1*TRIG_S + C->s5_lo*(s128)e.Z0, 3*TRIG_S);
        uh[0]=(int64_t)cl_div(-2*(s128)e.C0*TRIG_S + C->s5_hi*(s128)e.Z1, 3*TRIG_S);
        ul[1]=(int64_t)fl_div(C->s5_lo*(s128)e.C0 + 2*(s128)e.Z0*TRIG_S, 3*TRIG_S);
        uh[1]=(int64_t)cl_div(C->s5_hi*(s128)e.C1 + 2*(s128)e.Z1*TRIG_S, 3*TRIG_S);
        ul[2]=-e.F1; uh[2]=-e.F0; ul[3]=-e.D1; uh[3]=-e.D0;
    }
    int64_t u0[4], hu[4];
    for (int i = 0; i < 4; i++) {
        u0[i] = (int64_t)fl_div((s128)ul[i] + uh[i], 2);
        hu[i] = (int64_t)max128((s128)uh[i] - u0[i], (s128)u0[i] - ul[i]);
    }
    s128 Qu[4], a0s = 0, b0s = 0;
    for (int i = 0; i < 4; i++) {
        s128 s = 0;
        for (int j = 0; j < 4; j++) s += (s128)Qk[i][j] * u0[j];
        Qu[i] = s;
        a0s += (s128)u0[i] * s;
        b0s += 2 * (s128)bk[i] * u0[i];
    }
    s128 a0 = cl_div(a0s, (CERT_D * BOX_U2) / QUAD_S);
    s128 b0 = cl_div(b0s, (CERT_D * BOX_U) / QUAD_S);
    s128 t0 = e.t0, t1 = C->r_sqrt_up;
    s128 pm = max128(a0 * t0 * t0 + b0 * t0 * BOX_U, a0 * t1 * t1 + b0 * t1 * BOX_U);
    if (a0 < 0) {
        s128 ma = -a0;
        if (2 * ma * t0 < b0 * BOX_U && b0 * BOX_U < 2 * ma * t1) {
            s128 pv = cl_div(b0 * b0, 4 * ma) * BOX_U2;
            if (pv > pm) pm = pv;
        }
    }
    s128 lsum = 0;
    for (int i = 0; i < 4; i++) {
        s128 g0 = abs128(t0 * Qu[i] + (s128)bk[i] * BOX_U2);
        s128 g1 = abs128(t1 * Qu[i] + (s128)bk[i] * BOX_U2);
        lsum += cl_div(max128(g0, g1), (CERT_D * BOX_U2) / QUAD_S) * hu[i];
    }
    s128 qe = 0;
    for (int i = 0; i < 4; i++) {
        if (Qk[i][i] > 0) qe += (s128)Qk[i][i] * hu[i] * hu[i];
        for (int j = i + 1; j < 4; j++) qe += 2 * abs128(Qk[i][j]) * hu[i] * hu[j];
    }
    s128 ub = pm + 2 * t1 * lsum + cl_div(qe, (CERT_D * BOX_U2) / QUAD_S) * t1 * t1;
    if (ub <= (s128)mt * (QUAD_S / CERT_D) * BOX_U2) { g_3d++; return; }
    B3 l, r; bisect3(e.b, &l, &r);
    verify_3d(C, l, isI, Qk, bk, mt, dep + 1);
    verify_3d(C, r, isI, Qk, bk, mt, dep + 1);
}

static uint64_t nI=0, nO=0, nD=0, nC=0, nS=0, nTot=0;

static void walk(FILE *fp, const Ctx *C, B3 b[4]) {
    char tag[8];
    if (fscanf(fp, "%7s", tag) != 1) fail("EOF inside tree");
    nTot++;
    if (tag[0] == 'I') {
        int ok = 0;
        for (int k = 0; k < 4; k++) if (!eval3(C, b[k]).feas) { ok = 1; break; }
        if (!ok) fail("I leaf feasible");
        nI++; return;
    }
    if (tag[0] == 'O') {
        if (!(b[0].d1 < amin64(b[1].d0, b[1].d1))) fail("O leaf invalid");
        nO++; return;
    }
    if (tag[0] == 'D') {
        if (!check_d13(C, b[0], b[1])) fail("D leaf invalid");
        nD++; return;
    }
    if (tag[0] == 'S') {
        int k, dim; long long mid;
        if (fscanf(fp, "%d %d %lld", &k, &dim, &mid) != 3) fail("S parse");
        if (k < 0 || k > 3 || dim < 0 || dim > 2) fail("S idx");
        B3 L[4], R[4]; memcpy(L, b, sizeof(L)); memcpy(R, b, sizeof(R));
        if (dim == 0) { if (!(b[k].s0 < mid && mid < b[k].s1)) fail("S s"); L[k].s1=mid; R[k].s0=mid; }
        else if (dim == 1) { if (!(b[k].d0 < mid && mid < b[k].d1)) fail("S d"); L[k].d1=mid; R[k].d0=mid; }
        else { if (!(b[k].f0 < mid && mid < b[k].f1)) fail("S f"); L[k].f1=mid; R[k].f0=mid; }
        nS++;
        walk(fp, C, L); walk(fp, C, R);
        return;
    }
    if (tag[0] == 'C') {
        long long l1, l2, l3, ct, mv[4];
        if (fscanf(fp, "%lld %lld %lld %lld %lld %lld %lld %lld", &l1,&l2,&l3,&ct,&mv[0],&mv[1],&mv[2],&mv[3]) != 8)
            fail("C hdr");
        int64_t Q[4][4][4], bv[4][4], L[17][17];
        memset(L, 0, sizeof(L));
        for (int k = 0; k < 4; k++) {
            for (int i = 0; i < 4; i++)
                for (int j = i; j < 4; j++) { long long v; if (fscanf(fp, "%lld", &v)!=1) fail("Q"); Q[k][i][j]=Q[k][j][i]=v; }
            for (int i = 0; i < 4; i++) { long long v; if (fscanf(fp, "%lld", &v)!=1) fail("b"); bv[k][i]=v; }
        }
        for (int i = 0; i < 17; i++)
            for (int j = 0; j <= i; j++) { long long v; if (fscanf(fp, "%lld", &v)!=1) fail("L"); L[i][j]=v; }
        if (!((s128)mv[0]+mv[1]+mv[2]+mv[3]+ct < 0)) fail("sum >= 0");
        check_psd17(C, l1, l2, l3, ct, Q, bv, L);
        for (int k = 0; k < 4; k++) verify_3d(C, b[k], (k==0||k==2), Q[k], bv[k], mv[k], 0);
        nC++; return;
    }
    fail("bad tag");
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    FILE *fp = fopen(argv[1], "r");
    if (!fp) fail("open");
    char h[16]; long long rn, rd, h0, be, de, a2, b, qa, ub, dc, sl, nn;
    if (fscanf(fp, "%15s %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld",
               h, &rn, &rd, &h0, &be, &de, &a2, &b, &qa, &ub, &dc, &sl, &nn) != 13 || strcmp(h, "HEADER") != 0)
        fail("HEADER");
    if (ub != BOX_U || dc != CERT_D || sl != CHOL_S) fail("scale");
    Ctx C;
    C.rn=rn; C.rd=rd; C.h0=h0; C.beta=be; C.delta=de; C.a2=a2; C.b=b; C.qang=qa;
    init_ctx(&C);
    int64_t SM = BOX_U / 10, DM = (int64_t)cl_div(BOX_U, 3);
    B3 rp = {0, SM, 0, DM, 0, SM};
    verify_conc(&C, rp, 0);
    verify_outer(&C, rp, rp, 0);
    B3 root[4] = {{0,SM,0,DM,-SM,SM}, {0,SM,-DM,DM,-SM,SM}, {0,SM,-DM,DM,-SM,SM}, {0,SM,-DM,DM,-SM,SM}};
    walk(fp, &C, root);
    char ex[8];
    if (fscanf(fp, "%7s", ex) == 1) fail("trailing");
    fclose(fp);
    if ((long long)nTot != nn) fail("node count");
    printf("CLEANROOM C99 PASS: r=%lld/%lld nodes=%llu conc=%llu outer=%llu I=%llu O=%llu D=%llu C=%llu S=%llu 3d=%llu\n",
           rn, rd, (unsigned long long)nTot, (unsigned long long)g_conc, (unsigned long long)g_out,
           (unsigned long long)nI, (unsigned long long)nO, (unsigned long long)nD,
           (unsigned long long)nC, (unsigned long long)nS, (unsigned long long)g_3d);
    return 0;
}
