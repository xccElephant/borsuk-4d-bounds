/*
 * verify_3phase_exact.c — Floating-Point-Free Exact 128-Bit Integer Verifier for 4D Borsuk Low-Radius Ascent
 *
 * Strictly C99 (-std=c99 -O3 -Wall -Wextra -Werror), NO -lm, ZERO floating-point types/operations.
 *
 * Verifies a self-contained exact-integer asymmetric 3-phase exclusion certificate:
 *   1. Exact rational constants & inequalities (M^2 > 3/8, M > 3/5, complementarity,
 *      L(s) convexity/monotonicity, circle measure 45*max(h0, beta+delta) < 2*pi via 333/106 < pi < 22/7,
 *      outer 2-phase [a2, b] cluster bounds, exact 16-term alternating Taylor cos/sin bounds to 10^-12).
 *   2. Exact 3D interval verification of concentration C(u) >= 92/100 on all feasible endpoints.
 *   3. Exact 4D interval verification of outer 2-phase exclusion on [a2, b].
 *   4. Exact 12D unified binary partition tree over the full symmetry-reduced domain
 *      {u1 in I, v3 in L, u2 in I, v2 in L : d1 >= |d3| >= 0}, where every leaf is certified by:
 *        - INFEAS:     one of the 4 endpoint boxes is infeasible (exact eval_box3),
 *        - ORDER_KILL: b1.d1 < abs_min(b3.d0, b3.d1) (violates d1 >= |d3|),
 *        - D13_KILL:   ||t1 u1 - t3 R(h0) v3||^2 > 1 on (b1, b3) (exact 10^-12 trig bounds),
 *        - SDP_CERT:   exact 17x17 separable quadratic PSD certificate:
 *                        (a) lam1, lam2, lam3 >= 0,
 *                        (b) exact integer S_int = S_L^2 * (Phi - (G4 + sum lam_i G_i~) - D_err)
 *                            = L * L^T + R with R strictly diagonally dominant (Gershgorin => S >= 0),
 *                        (c) four independent 3D exact interval maximizations proving
 *                            max_{B_k} Phi_k(t u) <= m_k / D_CERT for k=0,1,2,3,
 *                        (d) exact sum check m0 + m1 + m2 + m3 + c_tot < 0.
 *
 * Adversarial mutation test flags: --mutate 1..6 (MUST exit nonzero!).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

static const int64_t U       = 10000000LL;               /* 10^7 box & unit-vec scale */
static const i128 U2         = (i128)100000000000000LL;  /* 10^14 */
static const i128 TS_TRIG    = (i128)1000000000000LL;    /* 10^12 trig midpoint scale (err <= 1/10^12) */
static const i128 D_CERT     = (i128)100000000LL;        /* 10^8 cert rational scale */
static const i128 S_L        = (i128)10000000000LL;      /* 10^10 Cholesky L scale (S_L^2 = D_CERT * TS_TRIG) */
static const i128 S_Q        = (i128)1000000000000LL;    /* 10^12 3D quad-eval scale */

static inline i128 div_floor(i128 a, i128 b) { return (a >= 0) ? (a / b) : -((-a + b - 1) / b); }
static inline i128 div_ceil(i128 a, i128 b)  { return (a >= 0) ? ((a + b - 1) / b) : -((-a) / b); }
static inline i128 imax(i128 a, i128 b) { return a > b ? a : b; }
static inline i128 imin(i128 a, i128 b) { return a < b ? a : b; }
static inline i128 i128abs(i128 a) { return a < 0 ? -a : a; }
static inline int64_t i64abs(int64_t a) { return a < 0 ? -a : a; }

static inline i128 isqrt_floor(i128 n) {
    if (n <= 0) return 0;
    u128 un = (u128)n;
    int bits = 0; u128 tmp = un;
    while (tmp > 0) { tmp >>= 1; bits++; }
    u128 x = (u128)1 << ((bits + 1) / 2);
    for (;;) {
        u128 y = (x + un / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    while (x * x > un) x--;
    while ((x + 1) * (x + 1) <= un) x++;
    return (i128)x;
}
static inline i128 isqrt_ceil(i128 n) {
    if (n <= 0) return 0;
    i128 s = isqrt_floor(n);
    return (s * s < n) ? (s + 1) : s;
}
static inline void mul_iv(i128 a0, i128 a1, i128 b0, i128 b1, i128 *out_lo, i128 *out_hi) {
    i128 p1 = a0 * b0, p2 = a0 * b1, p3 = a1 * b0, p4 = a1 * b1;
    *out_lo = imin(imin(p1, p2), imin(p3, p4));
    *out_hi = imax(imax(p1, p2), imax(p3, p4));
}

/* Global verified constants */
static i128 R_NUM, R_DEN, M_NUM, M_DEN, M2_NUM, M2_DEN;
static i128 H0_NUM, BETA_NUM, DELTA_NUM, A2_NUM, B_NUM, Q_ANG;
static int64_t R_SQRT_UP;
static i128 OMR_DN, OMR_UP;
static i128 S5_LO, S5_HI; /* sqrt(5) at scale TS_TRIG = 10^12 */
static i128 K_H0_LO, L_H0_HI, K_OUT_LO, L_OUT_HI; /* at scale TS_TRIG */
/* Exact rational trig midpoints at scale TS_TRIG with certified |exact - mid/TS_TRIG| <= 1/TS_TRIG */
static i128 CH0_MID, SH0_MID, CB_MID, SB_MID, CD_MID, SD_MID;

static int MUTATE_MODE = 0;

/* Exact 16-term alternating Taylor bounds for cos(p/q), sin(p/q) at scale TS_TRIG = 10^12.
 * Uses internal base SB = 10^22 (safe in __int128 for p/q <= 2, q <= 10^5: 10^22 * (2*10^5)^2 = 4*10^32 < 1.7*10^38).
 */
static void exact_cos_sin_bounds(i128 p, i128 q, i128 *cos_lo, i128 *cos_hi, i128 *sin_lo, i128 *sin_hi) {
    if (!(p > 0 && q > 0 && p <= 2 * q && q <= 1000000)) {
        fprintf(stderr, "FAIL: angle out of exact Taylor range\n");
        exit(2);
    }
    const i128 SB = (i128)100000000000LL * (i128)100000000000LL; /* 10^22 */
    const i128 SCALE_DOWN = SB / TS_TRIG; /* 10^10 */

    i128 t_lo = SB, t_hi = SB, c_lo = SB, c_hi = SB;
    for (int k = 1; k <= 16; k++) {
        i128 denom = q * q * (i128)(2 * k - 1) * (i128)(2 * k);
        t_lo = (t_lo * p * p) / denom;
        t_hi = div_ceil(t_hi * p * p, denom);
        if (k % 2 == 1) { c_lo -= t_hi; c_hi -= t_lo; }
        else            { c_lo += t_lo; c_hi += t_hi; }
    }
    { int k = 17; i128 denom = q * q * (i128)(2 * k - 1) * (i128)(2 * k); c_lo -= div_ceil(t_hi * p * p, denom); }
    *cos_lo = div_floor(c_lo, SCALE_DOWN);
    *cos_hi = div_ceil(c_hi, SCALE_DOWN);

    t_lo = (SB * p) / q; t_hi = div_ceil(SB * p, q);
    i128 s_lo = t_lo, s_hi = t_hi;
    for (int k = 1; k <= 16; k++) {
        i128 denom = q * q * (i128)(2 * k) * (i128)(2 * k + 1);
        t_lo = (t_lo * p * p) / denom;
        t_hi = div_ceil(t_hi * p * p, denom);
        if (k % 2 == 1) { s_lo -= t_hi; s_hi -= t_lo; }
        else            { s_lo += t_lo; s_hi += t_hi; }
    }
    { int k = 17; i128 denom = q * q * (i128)(2 * k) * (i128)(2 * k + 1); s_lo -= div_ceil(t_hi * p * p, denom); }
    *sin_lo = div_floor(s_lo, SCALE_DOWN);
    *sin_hi = div_ceil(s_hi, SCALE_DOWN);

    if (!(*cos_hi >= *cos_lo && *sin_hi >= *sin_lo)) {
        fprintf(stderr, "FAIL: Taylor interval inverted\n");
        exit(2);
    }
}

static void certified_midpoint(i128 lo, i128 hi, i128 *mid_out) {
    /* Require hi - lo <= 2 so mid = (lo + hi)/2 satisfies |exact*TS_TRIG - mid| <= 1! */
    if (hi - lo > 2) {
        fprintf(stderr, "FAIL: Taylor trig interval too wide (%lld)\n", (long long)(hi - lo));
        exit(2);
    }
    *mid_out = (lo + hi) / 2;
    if (!(*mid_out - 1 <= lo && hi <= *mid_out + 1)) {
        fprintf(stderr, "FAIL: midpoint does not enclose [lo, hi] within +/-1\n");
        exit(2);
    }
}

static void verify_constants(void) {
    if (!(R_NUM > 0 && R_DEN > 2 * R_NUM)) { fprintf(stderr, "FAIL: invalid r\n"); exit(2); }
    M_NUM = R_DEN - 2 * R_NUM; M_DEN = 2 * R_NUM;
    M2_NUM = M_NUM * M_NUM; M2_DEN = M_DEN * M_DEN;

    /* 1. Active support c = 2 and complementarity bounds */
    if (!(M2_NUM * 8 > 3 * M2_DEN && M_NUM * 5 > 3 * M_DEN)) {
        fprintf(stderr, "FAIL: M^2 > 3/8 or M > 3/5 violated\n");
        exit(2);
    }
    {
        i128 lhs = 2 * 92 * 92 + 26000; lhs *= lhs;
        i128 rhs = (i128)140 * 92 * 92 * (10000 - 92 * 92);
        if (!(lhs > rhs)) { fprintf(stderr, "FAIL: complementarity inequality\n"); exit(2); }
    }
    /* 2. L(s) convexity, s in [0.1, 0.25] infeasibility, strict decrease on [0, 0.1] */
    if (!(40 * M2_DEN > 45 * M2_NUM && 240 * M2_DEN < 645 * M2_NUM &&
          24 * M2_DEN < 69 * M2_NUM && 21 * M2_NUM < 12 * M2_DEN)) {
        fprintf(stderr, "FAIL: L(s) convexity/monotonicity bounds\n");
        exit(2);
    }
    /* 3. Circle measure & asymmetric 3-phase angle inequalities via 333/106 < pi < 22/7 */
    {
        i128 c_meas = imax(H0_NUM, BETA_NUM + DELTA_NUM);
        if (!(45 * c_meas * 106 < 2 * 333 * Q_ANG)) {
            fprintf(stderr, "FAIL: 45 * max(h0, beta+delta) < 2*pi (via 333/106) violated!\n");
            exit(2);
        }
        if (!(2 * A2_NUM < B_NUM && 5 * B_NUM * 7 > 2 * 22 * Q_ANG)) {
            fprintf(stderr, "FAIL: cluster separation 2*a2 < b or 5*b > 2*pi violated!\n");
            exit(2);
        }
        if (!(15 * (44 * Q_ANG - 28 * B_NUM) * 106 < 666 * 7 * Q_ANG)) {
            fprintf(stderr, "FAIL: 4-cluster measure bound 15*(2*pi - 4*b) < 2*pi violated!\n");
            exit(2);
        }
        if (!(A2_NUM * 4 <= Q_ANG && H0_NUM < A2_NUM &&
              BETA_NUM > 0 && DELTA_NUM > 0 && BETA_NUM + DELTA_NUM <= H0_NUM)) {
            fprintf(stderr, "FAIL: angle ordering (0 < beta, delta; beta+delta <= h0 < a2 <= 1/4) violated!\n");
            exit(2);
        }
    }

    /* 4. Exact sqrt(5) at scale TS_TRIG = 10^12 */
    S5_LO = isqrt_floor((i128)5 * TS_TRIG * TS_TRIG);
    S5_HI = isqrt_ceil((i128)5 * TS_TRIG * TS_TRIG);
    if (!(S5_LO * S5_LO < (i128)5 * TS_TRIG * TS_TRIG && (i128)5 * TS_TRIG * TS_TRIG < S5_HI * S5_HI)) {
        fprintf(stderr, "FAIL: sqrt(5) enclosure\n"); exit(2);
    }

    /* 5. Exact cos/sin bounds at h0, beta, delta, a2, b */
    i128 cl, ch, sl, sh;
    exact_cos_sin_bounds(H0_NUM, Q_ANG, &cl, &ch, &sl, &sh);
    certified_midpoint(cl, ch, &CH0_MID);
    certified_midpoint(sl, sh, &SH0_MID);
    K_H0_LO = (2 * cl + (S5_LO * sl) / TS_TRIG) / 3;
    L_H0_HI = div_ceil(div_ceil(S5_HI * ch, TS_TRIG) - 2 * sl, 3);
    if (!(K_H0_LO > 0 && L_H0_HI > 0)) { fprintf(stderr, "FAIL: K/L sign at h0\n"); exit(2); }

    exact_cos_sin_bounds(BETA_NUM, Q_ANG, &cl, &ch, &sl, &sh);
    certified_midpoint(cl, ch, &CB_MID);
    certified_midpoint(sl, sh, &SB_MID);
    {
        i128 kb = (2 * cl + (S5_LO * sl) / TS_TRIG) / 3;
        i128 lb = ((S5_LO * cl) / TS_TRIG - 2 * sh) / 3;
        if (!(kb > 0 && lb > 0)) { fprintf(stderr, "FAIL: monotonicity K,L > 0 at beta\n"); exit(2); }
    }

    exact_cos_sin_bounds(DELTA_NUM, Q_ANG, &cl, &ch, &sl, &sh);
    certified_midpoint(cl, ch, &CD_MID);
    certified_midpoint(sl, sh, &SD_MID);
    {
        i128 kd = (2 * cl + (S5_LO * sl) / TS_TRIG) / 3;
        i128 ld = ((S5_LO * cl) / TS_TRIG - 2 * sh) / 3;
        if (!(kd > 0 && ld > 0)) { fprintf(stderr, "FAIL: monotonicity K,L > 0 at delta\n"); exit(2); }
    }

    i128 cal, cah, sal, sah, cbl, cbh, sbl, sbh;
    exact_cos_sin_bounds(A2_NUM, Q_ANG, &cal, &cah, &sal, &sah);
    exact_cos_sin_bounds(B_NUM,  Q_ANG, &cbl, &cbh, &sbl, &sbh);
    if (!(cal > 0 && sal > 0 && cbl > 0 && sbl > 0)) { fprintf(stderr, "FAIL: a2/b quadrant\n"); exit(2); }
    /* Also verify K(a2) > 0 and L(a2) > 0 so strict angle monotonicity holds on ALL of [0, a2]! */
    {
        i128 la2_lo = ((S5_LO * cal) / TS_TRIG - 2 * sah) / 3;
        if (!(la2_lo > 0)) { fprintf(stderr, "FAIL: L(a2) > 0 violated\n"); exit(2); }
    }
    i128 k_a = (2 * cal + (S5_LO * sal) / TS_TRIG) / 3;
    i128 k_b = (2 * cbl + (S5_LO * sbl) / TS_TRIG) / 3;
    K_OUT_LO = imin(k_a, k_b);
    i128 l_a_hi = div_ceil(div_ceil(S5_HI * cah, TS_TRIG) - 2 * sal, 3);
    i128 l_b_neg_hi = div_ceil(2 * sbh - (S5_LO * cbl) / TS_TRIG, 3);
    L_OUT_HI = imax(imax(l_a_hi, l_b_neg_hi), 0);
    if (!(K_OUT_LO > 0)) { fprintf(stderr, "FAIL: K_OUT_LO <= 0\n"); exit(2); }

    R_SQRT_UP = (int64_t)isqrt_ceil(div_ceil(R_NUM * U2, R_DEN));
    OMR_DN = div_floor((R_DEN - R_NUM) * U2, R_DEN);
    OMR_UP = div_ceil((R_DEN - R_NUM) * U2, R_DEN);

    printf("STEP 0 PASS: All exact rational constants & 10^-12 Taylor trig bounds verified.\n");
    printf("  r=%lld/%lld, h0=%lld/%lld, beta=%lld/%lld, delta=%lld/%lld, [a2,b]=[%lld,%lld]/%lld\n",
           (long long)R_NUM, (long long)R_DEN, (long long)H0_NUM, (long long)Q_ANG,
           (long long)BETA_NUM, (long long)Q_ANG, (long long)DELTA_NUM, (long long)Q_ANG,
           (long long)A2_NUM, (long long)B_NUM, (long long)Q_ANG);
}

static inline i128 L_res(i128 s) {
    i128 num = 4 * U2 - 20 * (i128)U * s + 40 * s * s;
    i128 base = 9 * U2 - 30 * (i128)U * s + 45 * s * s;
    return M2_DEN * num - M2_NUM * base;
}
static inline i128 T6_eval(i128 s, i128 da, i128 fa) {
    return 9 * U2 - 30 * (i128)U * s + 30 * s * s + 15 * da * da + 15 * fa * fa;
}

typedef struct { int64_t s0, s1, d0, d1, f0, f1; } Box3;
typedef struct {
    Box3 b;
    bool feasible;
    int64_t C0, C1, Z0, Z1, D0, D1, F0, F1;
    int64_t t_lo;
} EndInfo;

static inline int64_t abs_min_iv(int64_t lo, int64_t hi) { return (lo <= 0 && hi >= 0) ? 0 : (lo > 0 ? lo : -hi); }
static inline int64_t abs_max_iv(int64_t lo, int64_t hi) { int64_t a = i64abs(lo), b = i64abs(hi); return a > b ? a : b; }

static EndInfo eval_box3(Box3 b) {
    EndInfo info;
    info.feasible = false;
    if (b.s0 > b.s1 || b.d0 > b.d1 || b.f0 > b.f1) return info;

    int64_t dmin_a = abs_min_iv(b.d0, b.d1);
    i128 rhs_d = 15 * M2_NUM * (i128)dmin_a * (i128)dmin_a;
    i128 L0 = L_res(b.s0);
    if (L0 < rhs_d) return info;
    if (L_res(b.s1) < rhs_d) {
        int64_t lo = b.s0, hi = b.s1;
        while (hi - lo > 1) {
            int64_t mid = lo + (hi - lo) / 2;
            if (L_res(mid) >= rhs_d) lo = mid; else hi = mid;
        }
        b.s1 = hi;
    }
    int64_t d_cap = (int64_t)isqrt_ceil(div_ceil(L0, 15 * M2_NUM));
    if (b.d0 < -d_cap) b.d0 = -d_cap;
    if (b.d1 >  d_cap) b.d1 =  d_cap;
    if (b.d0 > b.d1) return info;

    if (b.f0 < -b.s1) b.f0 = -b.s1;
    if (b.f1 >  b.s1) b.f1 =  b.s1;
    if (b.f0 > b.f1) return info;
    int64_t fmin_a = abs_min_iv(b.f0, b.f1);
    if (b.s0 < fmin_a) b.s0 = fmin_a;
    if (b.s0 > b.s1) return info;

    dmin_a = abs_min_iv(b.d0, b.d1);
    int64_t dmax_a = abs_max_iv(b.d0, b.d1);
    int64_t fmax_a = abs_max_iv(b.f0, b.f1);
    i128 s0 = b.s0, s1 = b.s1, dm = dmin_a, dM = dmax_a, fm = fmin_a, fM = fmax_a;
    i128 num_hi = 4 * U2 - 20 * (i128)U * s0 + 25 * s0 * s0 + 15 * fM * fM;
    i128 den_lo_mu = T6_eval(s0, dm, fM);
    if (num_hi * M2_DEN < den_lo_mu * M2_NUM) return info;

    {
        i128 n_lo = 3 * (i128)U - 5 * s1, n_hi = 3 * (i128)U - 5 * s0;
        info.C0 = (int64_t)isqrt_floor(div_floor(n_lo * n_lo * U2, T6_eval(s1, dM, fM)));
        info.C1 = (int64_t)imin(isqrt_ceil(div_ceil(n_hi * n_hi * U2, T6_eval(s0, dm, fm))), (i128)U);
    }
    info.Z0 = (int64_t)isqrt_floor(div_floor(5 * s0 * s0 * U2, T6_eval(s0, dM, fM)));
    info.Z1 = (int64_t)isqrt_ceil(div_ceil(5 * s1 * s1 * U2, T6_eval(s1, dm, fm)));
    {
        i128 d0 = b.d0, d1 = b.d1;
        if (d0 >= 0) info.D0 =  (int64_t)isqrt_floor(div_floor(15 * d0 * d0 * U2, T6_eval(s0, d0, fM)));
        else         info.D0 = -(int64_t)isqrt_ceil(div_ceil(15 * d0 * d0 * U2, T6_eval(s1, -d0, fm)));
        if (d1 >= 0) info.D1 =  (int64_t)isqrt_ceil(div_ceil(15 * d1 * d1 * U2, T6_eval(s1, d1, fm)));
        else         info.D1 = -(int64_t)isqrt_floor(div_floor(15 * d1 * d1 * U2, T6_eval(s0, -d1, fM)));
    }
    {
        i128 f0 = b.f0, f1 = b.f1;
        if (f0 >= 0) info.F0 =  (int64_t)isqrt_floor(div_floor(15 * f0 * f0 * U2, T6_eval(s0, dM, f0)));
        else         info.F0 = -(int64_t)isqrt_ceil(div_ceil(15 * f0 * f0 * U2, T6_eval(s1, dm, -f0)));
        if (f1 >= 0) info.F1 =  (int64_t)isqrt_ceil(div_ceil(15 * f1 * f1 * U2, T6_eval(s1, dm, f1)));
        else         info.F1 = -(int64_t)isqrt_floor(div_floor(15 * f1 * f1 * U2, T6_eval(s0, dM, -f1)));
    }

    i128 z_up = div_ceil(R_NUM * num_hi * U2, R_DEN * den_lo_mu);
    i128 t_den = isqrt_ceil(OMR_UP + z_up) + isqrt_ceil(z_up);
    info.t_lo = (int64_t)div_floor(OMR_DN, t_den);
    if (info.t_lo <= 0 || info.t_lo > R_SQRT_UP) { fprintf(stderr, "FAIL: t_lo range\n"); exit(2); }

    info.b = b;
    info.feasible = true;
    return info;
}

static void split_box3(Box3 b, Box3 *c1, Box3 *c2) {
    int64_t ws = 4 * (b.s1 - b.s0), wd = (b.d1 - b.d0), wf = 2 * (b.f1 - b.f0);
    *c1 = b; *c2 = b;
    if (ws >= wd && ws >= wf && b.s1 - b.s0 > 1) { int64_t m = b.s0 + (b.s1 - b.s0) / 2; c1->s1 = m; c2->s0 = m; }
    else if (wd >= wf && b.d1 - b.d0 > 1)        { int64_t m = b.d0 + (b.d1 - b.d0) / 2; c1->d1 = m; c2->d0 = m; }
    else if (b.f1 - b.f0 > 1)                    { int64_t m = b.f0 + (b.f1 - b.f0) / 2; c1->f1 = m; c2->f0 = m; }
    else { fprintf(stderr, "FAIL: atomic box split reached (unprovable!)\n"); exit(2); }
}

/* STEP 1: Concentration C(u) >= 92/100 */
static uint64_t conc_leaves = 0;
static void check_concentration(Box3 b, int depth) {
    if (depth > 40) { fprintf(stderr, "FAIL: concentration depth exceeded\n"); exit(2); }
    EndInfo e = eval_box3(b);
    if (!e.feasible || 100 * (i128)e.C0 >= 92 * (i128)U) { conc_leaves++; return; }
    Box3 c1, c2; split_box3(e.b, &c1, &c2);
    check_concentration(c1, depth + 1); check_concentration(c2, depth + 1);
}

/* STEP 2: Outer 2-phase [a2, b] */
static uint64_t outer_leaves = 0;
static inline int64_t sz_2d(Box3 b) { int64_t a = 3 * (b.s1 - b.s0), c = b.d1 - b.d0; return a >= c ? a : c; }
static void split_2d(Box3 b, Box3 *c1, Box3 *c2) {
    *c1 = b; *c2 = b;
    if (3 * (b.s1 - b.s0) >= (b.d1 - b.d0) && b.s1 - b.s0 > 1) { int64_t m = b.s0 + (b.s1 - b.s0) / 2; c1->s1 = m; c2->s0 = m; }
    else if (b.d1 - b.d0 > 1) { int64_t m = b.d0 + (b.d1 - b.d0) / 2; c1->d1 = m; c2->d0 = m; }
    else { fprintf(stderr, "FAIL: outer 2-phase atomic box!\n"); exit(2); }
}
static void check_outer_2phase(Box3 a, Box3 b, int depth) {
    if (depth > 50) { fprintf(stderr, "FAIL: outer 2-phase depth exceeded\n"); exit(2); }
    EndInfo ea = eval_box3(a); if (!ea.feasible) { outer_leaves++; return; }
    EndInfo eb = eval_box3(b); if (!eb.feasible) { outer_leaves++; return; }
    i128 cc_zz_lo = (i128)ea.C0 * eb.C0 - (i128)ea.Z1 * eb.Z1;
    if (cc_zz_lo >= 0) {
        i128 cz_zc_hi = (i128)ea.C1 * eb.Z1 + (i128)ea.Z1 * eb.C1;
        i128 df_max = (i128)ea.D1 * eb.F1 + (i128)ea.F1 * eb.D1;
        i128 num = K_OUT_LO * cc_zz_lo - L_OUT_HI * cz_zc_hi - TS_TRIG * df_max;
        if (num > 0) {
            int64_t g_lb = (int64_t)div_floor(num, TS_TRIG * (i128)U);
            i128 ta = ea.t_lo, tb = eb.t_lo;
            if ((ta * ta + tb * tb - U2) * (i128)U + 2 * ta * tb * (i128)g_lb > 0) { outer_leaves++; return; }
        }
    }
    Box3 c1, c2;
    if (sz_2d(ea.b) >= sz_2d(eb.b)) { split_2d(ea.b, &c1, &c2); check_outer_2phase(c1, eb.b, depth + 1); check_outer_2phase(c2, eb.b, depth + 1); }
    else                             { split_2d(eb.b, &c1, &c2); check_outer_2phase(ea.b, c1, depth + 1); check_outer_2phase(ea.b, c2, depth + 1); }
}

/* Exact d13_killed at h0 using TS_TRIG = 10^12 bounds */
static bool d13_killed_exact(Box3 b1, Box3 b3) {
    EndInfo e1 = eval_box3(b1); if (!e1.feasible) return true;
    EndInfo e3 = eval_box3(b3); if (!e3.feasible) return true;
    i128 cc_zz_lo = (i128)e1.C0 * e3.C0 - (i128)e1.Z1 * e3.Z1;
    if (cc_zz_lo < 0) return false;
    i128 cz_zc_hi = (i128)e1.C1 * e3.Z1 + (i128)e1.Z1 * e3.C1;
    i128 df_lo, df_hi, fd_lo, fd_hi;
    mul_iv(e1.D0, e1.D1, e3.F0, e3.F1, &df_lo, &df_hi);
    mul_iv(e1.F0, e1.F1, e3.D0, e3.D1, &fd_lo, &fd_hi);
    i128 num = K_H0_LO * cc_zz_lo - L_H0_HI * cz_zc_hi + TS_TRIG * (df_lo + fd_lo);
    if (num <= 0) return false;
    i128 g13 = div_floor(num, TS_TRIG * (i128)U);
    i128 t1 = e1.t_lo, t3 = e3.t_lo;
    return ((t1 * t1 + t3 * t3 - U2) * (i128)U + 2 * t1 * t3 * g13 > 0);
}

/* Exact 17x17 PSD verification:
 *   S_int = S_L^2 * (Phi - (G4 + lam1 G1~ + lam2 G2~ + lam3 G3~) - D_err)
 *   Verify R = S_int - L * L^T is strictly diagonally dominant (R_ii >= sum_{j!=i} |R_ij|)!
 */
static void add_quad_block(i128 S[17][17], int ia, int ib, i128 lam_int, i128 cmid, i128 smid, int sign_dist) {
    /* Subtracts lam * sign_dist * (||x_a - R~ x_b||^2 - 1) scaled by S_L^2 = D_CERT * TS_TRIG!
     * Diagonal blocks: -lam * sign_dist * TS_TRIG * I_4 (note R^T R = I_4 EXACTLY!)
     * Off-diagonal (a,b): +lam * sign_dist * R~_int (entries cmid, +/-smid, TS_TRIG)
     * Constant (16,16): +lam * sign_dist * TS_TRIG
     */
    i128 diag_add = -lam_int * (i128)sign_dist * TS_TRIG;
    i128 off_s = lam_int * (i128)sign_dist;
    int ra = 4 * ia, rb = 4 * ib;
    for (int i = 0; i < 4; i++) {
        S[ra + i][ra + i] += diag_add;
        S[rb + i][rb + i] += diag_add;
    }
    /* R~ = [[c, -s, 0, 0], [s, c, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]] * TS_TRIG */
    i128 R00 = off_s * cmid, R01 = -off_s * smid, R10 = off_s * smid, R11 = off_s * cmid, R22 = off_s * TS_TRIG;
    S[ra + 0][rb + 0] += R00; S[rb + 0][ra + 0] += R00;
    S[ra + 0][rb + 1] += R01; S[rb + 1][ra + 0] += R01;
    S[ra + 1][rb + 0] += R10; S[rb + 0][ra + 1] += R10;
    S[ra + 1][rb + 1] += R11; S[rb + 1][ra + 1] += R11;
    S[ra + 2][rb + 2] += R22; S[rb + 2][ra + 2] += R22;
    S[ra + 3][rb + 3] += R22; S[rb + 3][ra + 3] += R22;
    S[16][16] += lam_int * (i128)sign_dist * TS_TRIG;
}

static void verify_psd_17x17(int64_t lam1, int64_t lam2, int64_t lam3, int64_t c_tot,
                             const int64_t Q[4][4][4], const int64_t b[4][4],
                             const int64_t Lmat[17][17]) {
    if (lam1 < 0 || lam2 < 0 || lam3 < 0) {
        fprintf(stderr, "FAIL: negative Lagrange multiplier\n");
        exit(2);
    }
    i128 S[17][17];
    memset(S, 0, sizeof(S));
    /* Populate Phi scaled by S_L^2 = D_CERT * TS_TRIG -> multiply D_CERT-scaled entries by TS_TRIG */
    for (int k = 0; k < 4; k++) {
        for (int i = 0; i < 4; i++) {
            for (int j = 0; j < 4; j++) S[4 * k + i][4 * k + j] = (i128)Q[k][i][j] * TS_TRIG;
            S[4 * k + i][16] = (i128)b[k][i] * TS_TRIG;
            S[16][4 * k + i] = (i128)b[k][i] * TS_TRIG;
        }
    }
    S[16][16] = (i128)c_tot * TS_TRIG;

    /* Subtract G4 (lam = D_CERT, exact I_4, sign_dist = +1) */
    add_quad_block(S, 2, 3, D_CERT, TS_TRIG, 0, +1);
    /* Subtract lam1 * G1~ (h0, sign_dist = -1) */
    add_quad_block(S, 0, 1, (i128)lam1, CH0_MID, SH0_MID, -1);
    /* Subtract lam2 * G2~ (delta, sign_dist = -1) */
    add_quad_block(S, 2, 1, (i128)lam2, CD_MID, SD_MID, -1);
    /* Subtract lam3 * G3~ (beta, sign_dist = -1) */
    add_quad_block(S, 0, 3, (i128)lam3, CB_MID, SB_MID, -1);

    /* Subtract exact trig perturbation diagonal D_err:
     *   ||Delta R(alpha)||_2 <= sqrt(2)/TS_TRIG < 2/TS_TRIG,
     *   so lam_i * (G_i - G_i~) <= (2/TS_TRIG) * lam_i * (||x_a||^2 + ||x_b||^2).
     *   Scaled by S_L^2 = D_CERT * TS_TRIG: subtract 2 * lam_i on each affected block diagonal!
     */
    for (int i = 0; i < 4; i++) {
        S[0  + i][0  + i] -= 2 * ((i128)lam1 + (i128)lam3);
        S[4  + i][4  + i] -= 2 * ((i128)lam1 + (i128)lam2);
        S[8  + i][8  + i] -= 2 * (i128)lam2;
        S[12 + i][12 + i] -= 2 * (i128)lam3;
    }

    /* Check exact symmetry and compute R = S - L * L^T, verify Gershgorin R_ii >= sum_{j!=i} |R_ij|! */
    for (int i = 0; i < 17; i++) {
        i128 diag_r = 0;
        i128 off_sum = 0;
        for (int j = 0; j < 17; j++) {
            if (S[i][j] != S[j][i]) { fprintf(stderr, "FAIL: S not symmetric\n"); exit(2); }
            i128 llt = 0;
            int kmax = i < j ? i : j;
            for (int k = 0; k <= kmax; k++) llt += (i128)Lmat[i][k] * (i128)Lmat[j][k];
            i128 rij = S[i][j] - llt;
            if (i == j) diag_r = rij;
            else        off_sum += i128abs(rij);
        }
        if (diag_r < off_sum) {
            fprintf(stderr, "FAIL: 17x17 PSD Gershgorin check failed on row %d (diag=%lld < off=%lld)\n",
                    i, (long long)(diag_r / (i128)1000000000LL), (long long)(off_sum / (i128)1000000000LL));
            exit(2);
        }
    }
}

/* Exact 3D interval upper bound check:
 *   Proves max_{u in D_k(box), t in [t_min(u), sqrt(r)]} (t^2 u^T Q_k u + 2 t b_k^T u) <= m_k / D_CERT!
 */
static uint64_t total_3d_leaves = 0;
static int max_3d_depth = 0;

static void check_3d_phi_bound(Box3 box, bool is_I, const int64_t Qk[4][4], const int64_t bk[4],
                               int64_t m_target, int depth) {
    if (depth > max_3d_depth) max_3d_depth = depth;
    if (depth > 60) {
        fprintf(stderr, "FAIL: 3D Phi_k max check exceeded depth 60 (m_target=%lld)\n", (long long)m_target);
        exit(2);
    }
    EndInfo e = eval_box3(box);
    if (!e.feasible) { total_3d_leaves++; return; }

    /* Compute exact 4D unit-vector coordinate intervals [u_lo[i], u_hi[i]] at scale U = 10^7 */
    int64_t ulo[4], uhi[4];
    if (is_I) {
        ulo[0] = e.C0; uhi[0] = e.C1;
        ulo[1] = e.Z0; uhi[1] = e.Z1;
        ulo[2] = e.D0; uhi[2] = e.D1;
        ulo[3] = e.F0; uhi[3] = e.F1;
    } else {
        /* v = ((-2*C + sqrt(5)*Z)/3, (sqrt(5)*C + 2*Z)/3, -F, -D) */
        i128 v0_lo = div_floor(-2 * (i128)e.C1 * TS_TRIG + S5_LO * (i128)e.Z0, 3 * TS_TRIG);
        i128 v0_hi = div_ceil (-2 * (i128)e.C0 * TS_TRIG + S5_HI * (i128)e.Z1, 3 * TS_TRIG);
        i128 v1_lo = div_floor(S5_LO * (i128)e.C0 + 2 * (i128)e.Z0 * TS_TRIG, 3 * TS_TRIG);
        i128 v1_hi = div_ceil (S5_HI * (i128)e.C1 + 2 * (i128)e.Z1 * TS_TRIG, 3 * TS_TRIG);
        ulo[0] = (int64_t)v0_lo; uhi[0] = (int64_t)v0_hi;
        ulo[1] = (int64_t)v1_lo; uhi[1] = (int64_t)v1_hi;
        ulo[2] = -e.F1; uhi[2] = -e.F0;
        ulo[3] = -e.D1; uhi[3] = -e.D0;
    }

    /* Exact centered-form quadratic upper bound on u = u0 + du (|du_i| <= hu_i / U), t in [t0/U, t1/U]:
     *   Phi_k(t u) = [t^2 (u0^T Qk u0) + 2 t (bk^T u0)]
     *                + 2 t sum_i (t (Qk u0)_i + bk_i) du_i
     *                + t^2 (du^T Qk du).
     * Eliminates first-order interval wrapping cancellation while staying 100% exact in __int128!
     */
    for (int i = 0; i < 4; i++) {
        if (i128abs((i128)bk[i]) > (i128)1000000000000LL) {
            fprintf(stderr, "FAIL: 3D bk magnitude overflow guard triggered\n");
            exit(2);
        }
        for (int j = 0; j < 4; j++) {
            if (i128abs((i128)Qk[i][j]) > (i128)1000000000000LL) {
                fprintf(stderr, "FAIL: 3D Qk magnitude overflow guard triggered\n");
                exit(2);
            }
        }
    }

    int64_t u0[4], hu[4];
    for (int i = 0; i < 4; i++) {
        u0[i] = (int64_t)div_floor((i128)ulo[i] + (i128)uhi[i], 2);
        hu[i] = (int64_t)imax((i128)uhi[i] - (i128)u0[i], (i128)u0[i] - (i128)ulo[i]);
    }

    i128 Qu0[4];
    for (int i = 0; i < 4; i++) {
        i128 s = 0;
        for (int j = 0; j < 4; j++) s += (i128)Qk[i][j] * (i128)u0[j];
        Qu0[i] = s; /* exact scale D_CERT * U = 10^15 */
    }

    /* Term 1: Center value p0(t) = a0_hi * t^2 + beta0_hi * t on [t0/U, t1/U] at scale S_Q * U2 = 10^26 */
    i128 a0_sum = 0, b0_sum = 0;
    for (int i = 0; i < 4; i++) {
        a0_sum += (i128)u0[i] * Qu0[i];          /* scale D_CERT * U2 = 10^22 */
        b0_sum += 2 * (i128)bk[i] * (i128)u0[i]; /* scale D_CERT * U  = 10^15 */
    }
    i128 a0_hi    = div_ceil(a0_sum, (D_CERT * U2) / S_Q);      /* scale S_Q = 10^12 */
    i128 beta0_hi = div_ceil(b0_sum, (D_CERT * (i128)U) / S_Q); /* scale S_Q = 10^12 */

    if (i128abs(a0_hi) > (i128)10000000000000000LL || i128abs(beta0_hi) > (i128)10000000000000000LL) {
        fprintf(stderr, "FAIL: 3D quad coefficient overflow guard triggered\n");
        exit(2);
    }

    i128 t0 = e.t_lo, t1 = R_SQRT_UP;
    i128 p0 = a0_hi * t0 * t0 + beta0_hi * t0 * (i128)U;
    i128 p1 = a0_hi * t1 * t1 + beta0_hi * t1 * (i128)U;
    i128 pmax = imax(p0, p1);
    if (a0_hi < 0) {
        i128 ma = -a0_hi;
        if (2 * ma * t0 < beta0_hi * (i128)U && beta0_hi * (i128)U < 2 * ma * t1) {
            i128 v_sq = div_ceil(beta0_hi * beta0_hi, 4 * ma); /* scale S_Q */
            i128 pv = v_sq * U2; /* scale S_Q * U2 */
            if (pv > pmax) pmax = pv;
        }
    }

    /* Term 2: First-order centered bound 2 * t1 * sum_i max_{t in [t0,t1]} |t*(Qk u0)_i + bk_i| * hu_i */
    i128 lin_sum = 0;
    for (int i = 0; i < 4; i++) {
        i128 g_lo  = t0 * Qu0[i] + (i128)bk[i] * U2; /* scale D_CERT * U2 = 10^22 */
        i128 g_hi  = t1 * Qu0[i] + (i128)bk[i] * U2; /* scale D_CERT * U2 = 10^22 */
        i128 g_abs = imax(i128abs(g_lo), i128abs(g_hi));
        i128 g_s   = div_ceil(g_abs, (D_CERT * U2) / S_Q); /* scale S_Q = 10^12 */
        if (g_s > (i128)10000000000000000LL) {
            fprintf(stderr, "FAIL: 3D gradient overflow guard triggered\n");
            exit(2);
        }
        lin_sum += g_s * (i128)hu[i]; /* scale S_Q * U */
    }
    i128 lin_term = 2 * t1 * lin_sum; /* exact scale S_Q * U2 = 10^26 */

    /* Term 3: Second-order centered remainder t1^2 * (sum_i max(0, Q_ii) hu_i^2 + 2 sum_{i<j} |Q_ij| hu_i hu_j) */
    i128 q_err = 0;
    for (int i = 0; i < 4; i++) {
        if (Qk[i][i] > 0) q_err += (i128)Qk[i][i] * (i128)hu[i] * (i128)hu[i];
        for (int j = i + 1; j < 4; j++) {
            q_err += 2 * i128abs((i128)Qk[i][j]) * (i128)hu[i] * (i128)hu[j];
        }
    }
    i128 q_s = div_ceil(q_err, (D_CERT * U2) / S_Q); /* scale S_Q = 10^12, always >= 0 */
    if (q_s > (i128)10000000000000000LL) {
        fprintf(stderr, "FAIL: 3D second-order overflow guard triggered\n");
        exit(2);
    }
    i128 quad_term = q_s * t1 * t1; /* exact scale S_Q * U2 = 10^26 */

    i128 total_ub = pmax + lin_term + quad_term;

    /* Compare total_ub (scale S_Q * U2) against m_target (scale D_CERT) -> scale m_target by (S_Q / D_CERT) * U2 */
    i128 rhs = (i128)m_target * (S_Q / D_CERT) * U2;
    if (total_ub <= rhs) { total_3d_leaves++; return; }

    Box3 c1, c2;
    split_box3(e.b, &c1, &c2);
    check_3d_phi_bound(c1, is_I, Qk, bk, m_target, depth + 1);
    check_3d_phi_bound(c2, is_I, Qk, bk, m_target, depth + 1);
}

/* Tree parsing & recursive certification */
static uint64_t cnt_infeas = 0, cnt_order = 0, cnt_d13 = 0, cnt_sdp = 0, cnt_split = 0, cnt_nodes_read = 0;

static void verify_tree_node(FILE *fp, Box3 boxes[4], int depth) {
    char tag[8];
    if (fscanf(fp, "%7s", tag) != 1) {
        fprintf(stderr, "FAIL: unexpected EOF reading tree node (incomplete partition!)\n");
        exit(2);
    }
    cnt_nodes_read++;

    if (tag[0] == 'I') {
        bool any_infeas = false;
        for (int k = 0; k < 4; k++) {
            if (!eval_box3(boxes[k]).feasible) { any_infeas = true; break; }
        }
        if (!any_infeas) {
            fprintf(stderr, "FAIL: INFEAS leaf is actually feasible!\n");
            exit(2);
        }
        cnt_infeas++;
        return;
    }
    if (tag[0] == 'O') {
        int64_t d3_min = abs_min_iv(boxes[1].d0, boxes[1].d1);
        if (!(boxes[0].d1 < d3_min)) {
            fprintf(stderr, "FAIL: ORDER_KILL leaf does not satisfy b1.d1 < |b3.d|_min!\n");
            exit(2);
        }
        cnt_order++;
        return;
    }
    if (tag[0] == 'D') {
        if (!d13_killed_exact(boxes[0], boxes[1])) {
            fprintf(stderr, "FAIL: D13_KILL leaf NOT killed by exact d13 check!\n");
            exit(2);
        }
        cnt_d13++;
        return;
    }
    if (tag[0] == 'S') {
        int k, dim;
        long long mid_ll;
        if (fscanf(fp, "%d %d %lld", &k, &dim, &mid_ll) != 3) {
            fprintf(stderr, "FAIL: malformed SPLIT node\n"); exit(2);
        }
        if (k < 0 || k > 3 || dim < 0 || dim > 2) {
            fprintf(stderr, "FAIL: invalid SPLIT k=%d dim=%d\n", k, dim); exit(2);
        }
        int64_t mid = (int64_t)mid_ll;
        /* Mutation 5: force invalid out-of-range split coordinate so real split assertion rejects it! */
        if (MUTATE_MODE == 5 && cnt_split == 0) {
            mid = (dim == 0) ? boxes[k].s0 : ((dim == 1) ? boxes[k].d0 : boxes[k].f0);
        }
        Box3 left[4], right[4];
        for (int i = 0; i < 4; i++) { left[i] = boxes[i]; right[i] = boxes[i]; }
        if (dim == 0) {
            if (!(boxes[k].s0 < mid && mid < boxes[k].s1)) { fprintf(stderr, "FAIL: invalid s split\n"); exit(2); }
            left[k].s1 = mid; right[k].s0 = mid;
        } else if (dim == 1) {
            if (!(boxes[k].d0 < mid && mid < boxes[k].d1)) { fprintf(stderr, "FAIL: invalid d split\n"); exit(2); }
            left[k].d1 = mid; right[k].d0 = mid;
        } else {
            if (!(boxes[k].f0 < mid && mid < boxes[k].f1)) { fprintf(stderr, "FAIL: invalid f split\n"); exit(2); }
            left[k].f1 = mid; right[k].f0 = mid;
        }
        cnt_split++;
        verify_tree_node(fp, left, depth + 1);
        verify_tree_node(fp, right, depth + 1);
        return;
    }
    if (tag[0] == 'C') {
        long long l1, l2, l3, ctot, m_ll[4];
        if (fscanf(fp, "%lld %lld %lld %lld %lld %lld %lld %lld",
                   &l1, &l2, &l3, &ctot, &m_ll[0], &m_ll[1], &m_ll[2], &m_ll[3]) != 8) {
            fprintf(stderr, "FAIL: malformed SDP_CERT header\n"); exit(2);
        }
        int64_t Q[4][4][4], b[4][4], Lmat[17][17];
        memset(Lmat, 0, sizeof(Lmat));
        for (int k = 0; k < 4; k++) {
            for (int i = 0; i < 4; i++) {
                for (int j = i; j < 4; j++) {
                    long long v;
                    if (fscanf(fp, "%lld", &v) != 1) { fprintf(stderr, "FAIL: reading Q\n"); exit(2); }
                    Q[k][i][j] = (int64_t)v;
                    Q[k][j][i] = (int64_t)v;
                }
            }
            for (int i = 0; i < 4; i++) {
                long long v;
                if (fscanf(fp, "%lld", &v) != 1) { fprintf(stderr, "FAIL: reading b\n"); exit(2); }
                b[k][i] = (int64_t)v;
            }
        }
        for (int i = 0; i < 17; i++) {
            for (int j = 0; j <= i; j++) {
                long long v;
                if (fscanf(fp, "%lld", &v) != 1) { fprintf(stderr, "FAIL: reading L\n"); exit(2); }
                Lmat[i][j] = (int64_t)v;
            }
        }

        /* Adversarial mutation hooks on the first SDP certificate */
        if (cnt_sdp == 0) {
            if (MUTATE_MODE == 3) {
                /* Tamper Q[0][0][0] downward by -10000 (-1e-4) -> MUST break 17x17 PSD! */
                Q[0][0][0] -= 10000;
            } else if (MUTATE_MODE == 4) {
                /* Tamper m_0 downward by -5000000 (-5e-2) -> MUST break 3D Phi_0 check! */
                m_ll[0] -= 5000000;
            } else if (MUTATE_MODE == 6) {
                /* Tamper c_tot upward so sum >= 0 -> MUST fail sum < 0 check! */
                ctot += 10000000;
            }
        }

        /* Check (d): strict sum < 0 */
        i128 msum = (i128)m_ll[0] + (i128)m_ll[1] + (i128)m_ll[2] + (i128)m_ll[3] + (i128)ctot;
        if (!(msum < 0)) {
            fprintf(stderr, "FAIL: SDP_CERT sum(m_k) + c_tot = %lld >= 0!\n", (long long)msum);
            exit(2);
        }
        /* Check (a)+(b): exact 17x17 PSD via L L^T + Gershgorin */
        verify_psd_17x17((int64_t)l1, (int64_t)l2, (int64_t)l3, (int64_t)ctot, Q, b, Lmat);
        /* Check (c): four independent 3D exact interval maximizations */
        for (int k = 0; k < 4; k++) {
            bool is_I = (k == 0 || k == 2);
            check_3d_phi_bound(boxes[k], is_I, Q[k], b[k], (int64_t)m_ll[k], 0);
        }
        cnt_sdp++;
        return;
    }

    fprintf(stderr, "FAIL: unknown node tag '%s'\n", tag);
    exit(2);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <cert_file.txt> [--mutate 1..6]\n", argv[0]);
        return 1;
    }
    const char *path = argv[1];
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--mutate") == 0 && i + 1 < argc) {
            MUTATE_MODE = atoi(argv[++i]);
        }
    }

    FILE *fp = fopen(path, "r");
    if (!fp) { fprintf(stderr, "FAIL: cannot open '%s'\n", path); return 2; }

    char hdr[16];
    long long r_n, r_d, h0_n, beta_n, del_n, a2_n, b_n, q_a, u_b, d_c, s_l, n_nodes;
    if (fscanf(fp, "%15s %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld",
               hdr, &r_n, &r_d, &h0_n, &beta_n, &del_n, &a2_n, &b_n,
               &q_a, &u_b, &d_c, &s_l, &n_nodes) != 13 || strcmp(hdr, "HEADER") != 0) {
        fprintf(stderr, "FAIL: invalid certificate HEADER\n");
        fclose(fp);
        return 2;
    }
    if (u_b != U || (i128)d_c != D_CERT || (i128)s_l != S_L) {
        fprintf(stderr, "FAIL: scale mismatch in certificate header\n");
        fclose(fp);
        return 2;
    }

    R_NUM = r_n; R_DEN = r_d;
    H0_NUM = h0_n; BETA_NUM = beta_n; DELTA_NUM = del_n;
    A2_NUM = a2_n; B_NUM = b_n; Q_ANG = q_a;

    /* Adversarial mutation modes 1 & 2 (before constant/tree checks) */
    if (MUTATE_MODE == 1) {
        /* Inflate radius above certified threshold -> MUST fail! */
        R_NUM = R_NUM * 10000 + R_DEN * 10; /* r + 0.0010 */
        R_DEN = R_DEN * 10000;
        printf("[MUTATION 1] Inflated r to %lld/%lld (expect FAIL!)\n", (long long)R_NUM, (long long)R_DEN);
    } else if (MUTATE_MODE == 2) {
        /* Inflate h0 to violate 45*h0 < 2*pi -> MUST fail in verify_constants! */
        H0_NUM = 13963;
        printf("[MUTATION 2] Inflated h0 to %lld/%lld (expect FAIL!)\n", (long long)H0_NUM, (long long)Q_ANG);
    }

    verify_constants();

    int64_t S_MAX = U / 10;
    int64_t D_MAX = (int64_t)div_ceil(U, 3);

    Box3 root_pos = {0, S_MAX, 0, D_MAX, 0, S_MAX};
    check_concentration(root_pos, 0);
    printf("STEP 1 PASS: Concentration C(u) >= 92/100 certified (%llu leaves)\n",
           (unsigned long long)conc_leaves);

    check_outer_2phase(root_pos, root_pos, 0);
    printf("STEP 2 PASS: Outer 2-phase [%lld, %lld]/%lld certified (%llu leaves)\n",
           (long long)A2_NUM, (long long)B_NUM, (long long)Q_ANG,
           (unsigned long long)outer_leaves);

    /* STEP 3: Full 12D root domain {d1 >= 0, d3 in [-D_MAX, D_MAX], mid in full signed domain} */
    Box3 root4[4] = {
        {0, S_MAX, 0,      D_MAX, -S_MAX, S_MAX}, /* u1 in I, d1 >= 0 */
        {0, S_MAX, -D_MAX, D_MAX, -S_MAX, S_MAX}, /* v3 in L */
        {0, S_MAX, -D_MAX, D_MAX, -S_MAX, S_MAX}, /* u2 in I */
        {0, S_MAX, -D_MAX, D_MAX, -S_MAX, S_MAX}, /* v2 in L */
    };
    verify_tree_node(fp, root4, 0);

    /* Verify exact EOF & exact node count (no trailing garbage!) */
    char extra[8];
    if (fscanf(fp, "%7s", extra) == 1) {
        fprintf(stderr, "FAIL: unexpected trailing data '%s' after complete tree!\n", extra);
        fclose(fp);
        return 2;
    }
    fclose(fp);
    if ((long long)cnt_nodes_read != n_nodes) {
        fprintf(stderr, "FAIL: node count mismatch (read=%llu, header=%lld)\n",
                (unsigned long long)cnt_nodes_read, n_nodes);
        return 2;
    }

    printf("STEP 3 PASS: Full 12D asymmetric 3-phase tree verified (%llu nodes)!\n",
           (unsigned long long)cnt_nodes_read);
    printf("  Leaves: INFEAS=%llu, ORDER_KILL=%llu, D13_KILL=%llu, SDP_CERT=%llu, SPLIT=%llu\n",
           (unsigned long long)cnt_infeas, (unsigned long long)cnt_order,
           (unsigned long long)cnt_d13, (unsigned long long)cnt_sdp, (unsigned long long)cnt_split);
    printf("  3D Phi_k interval checks: %llu leaves (max_depth=%d)\n",
           (unsigned long long)total_3d_leaves, max_3d_depth);
    printf("ALL CHECKS PASSED: certificate accepted for r = %lld/%lld\n",
           (long long)R_NUM, (long long)R_DEN);
    return 0;
}
