"""verify_independent_exact.py — Clean-Room Pure-Stdlib Floating-Point-Free Independent Exact Verifier
for 4D Borsuk Asymmetric 3-Phase Exclusion Certificates.

ZERO floating-point arithmetic, ZERO external libraries (stdlib int / math.isqrt / fractions.Fraction only),
ZERO shared code with verify_3phase_exact.c!

Key algorithmic independence from verify_3phase_exact.c:
  1. Trig bounds: direct exact Fraction 18-term alternating Taylor series + Machin-formula pi check
     (verifying 333/106 < pi < 22/7 from scratch with zero hardcoded pi trust!).
  2. 17x17 PSD proof: COMPLETELY IGNORES the Cholesky witness L in the certificate file, and proves
     strict positive definiteness S_exact > 0 directly via exact arbitrary-precision integer
     Bareiss fraction-free Sylvester leading principal minors (all 17 minors strictly > 0)!
  3. 3D Phi_k bounds, Concentration, Outer 2-phase, and D13_KILL: independent pure-Python
     arbitrary-precision integer / Fraction interval arithmetic from scratch.
  4. Built-in adversarial tamper checks (--self-test) verifying all 6 mutation classes fail!
"""
import sys
import time
import math
from fractions import Fraction as Q
from concurrent.futures import ProcessPoolExecutor

def fdiv(a, b): return a // b
def cdiv(a, b): return -((-a) // b)
def isqrt_dn(n): return math.isqrt(n) if n > 0 else 0
def isqrt_up(n):
    if n <= 0: return 0
    s = math.isqrt(n)
    return s + 1 if s * s < n else s

def verify_pi_bounds_machin():
    """Independently prove 333/106 < pi < 22/7 from Machin's identity:
       pi/4 = 4*arctan(1/5) - arctan(1/239), using exact Fraction alternating Taylor series!
    """
    def atan_bounds(x, terms=12):
        # For 0 < x < 1, alternating Taylor series: even terms give UB, odd terms give LB
        s = Q(0)
        for k in range(terms):
            t = (x ** (2*k + 1)) / (2*k + 1)
            s = s + t if k % 2 == 0 else s - t
        # Next term has sign (-1)^terms
        nxt = (x ** (2*terms + 1)) / (2*terms + 1)
        if terms % 2 == 0:
            return s, s + nxt
        return s - nxt, s
    a5_lo, a5_hi = atan_bounds(Q(1, 5), 10)
    a239_lo, a239_hi = atan_bounds(Q(1, 239), 4)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    assert Q(333, 106) < pi_lo and pi_hi < Q(22, 7), "Machin pi bound failed!"
    return pi_lo, pi_hi

def exact_trig_fraction(x):
    """Exact Fraction bounds [cos_lo, cos_hi], [sin_lo, sin_hi] for 0 < x <= 2 via 18-term Taylor."""
    assert Q(0) < x <= Q(2)
    c = Q(0); term = Q(1)
    for k in range(18):
        c = c + term if k % 2 == 0 else c - term
        term = term * x * x / ((2*k + 1) * (2*k + 2))
    # k=18 is positive (+x^36/36!), terms strictly decreasing for k >= 2 (since x^2 <= 4 < 12)
    cos_lo, cos_hi = c, c + term
    s = Q(0); term = x
    for k in range(18):
        s = s + term if k % 2 == 0 else s - term
        term = term * x * x / ((2*k + 2) * (2*k + 3))
    sin_lo, sin_hi = s, s + term
    assert cos_lo < cos_hi and sin_lo < sin_hi
    return cos_lo, cos_hi, sin_lo, sin_hi

def bareiss_sylvester_pd(M_int):
    """Exact arbitrary-precision integer Bareiss fraction-free elimination verifying
    ALL leading principal minors Delta_1, ..., Delta_n > 0 (Sylvester's Criterion => M_int > 0!).
    Zero divisions with remainder (exact divisibility guaranteed by Bareiss' theorem).
    """
    n = len(M_int)
    A = [row[:] for row in M_int]
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False, f"non-symmetric at ({i},{j})"
    prev_pivot = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False, f"leading principal minor Delta_{k+1} = {piv} <= 0"
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                assert num % prev_pivot == 0, "Bareiss exact divisibility violated!"
                A[i][j] = num // prev_pivot
        prev_pivot = piv
    return True, "OK"

def abs_min_iv(lo, hi): return 0 if (lo <= 0 <= hi) else (lo if lo > 0 else -hi)
def abs_max_iv(lo, hi): return max(abs(lo), abs(hi))
def mul_iv(a0, a1, b0, b1):
    p = (a0*b0, a0*b1, a1*b0, a1*b1)
    return min(p), max(p)

class CleanRoomVerifier:
    def __init__(self, r_n, r_d, h0_n, beta_n, del_n, a2_n, b_n, q_a, U_box, D_cert):
        self.r_q = Q(r_n, r_d)
        self.U = U_box
        self.U2 = U_box * U_box
        self.D = D_cert
        self.TS = 10**12
        self.S_Q = 10**12
        assert Q(0) < self.r_q < Q(1, 2), "invalid r"
        self.M_q = Q(1, 2 * self.r_q) - 1
        self.M2_q = self.M_q * self.M_q
        self.M2_num = self.M2_q.numerator
        self.M2_den = self.M2_q.denominator
        self.r_num = self.r_q.numerator
        self.r_den = self.r_q.denominator

        # 1. Independently prove 333/106 < pi < 22/7 via Machin
        verify_pi_bounds_machin()

        # 2. Exact rational constant proofs
        assert self.M2_q > Q(3, 8) and self.M_q > Q(3, 5), "M bounds failed"
        x92 = Q(92, 100)
        assert (2 * x92 * x92 - 1 + 6 * Q(3, 5))**2 > 140 * x92 * x92 * (1 - x92 * x92), "complementarity failed"
        assert 40 > 45 * self.M2_q, "L(s) convexity failed"
        assert 240 < 645 * self.M2_q and 24 < 69 * self.M2_q, "s in [0.1, 0.25] infeasibility failed"
        assert 21 * self.M2_q < 12, "L'(0.1) < 0 failed"

        h0_q, beta_q, del_q = Q(h0_n, q_a), Q(beta_n, q_a), Q(del_n, q_a)
        a2_q, b_q = Q(a2_n, q_a), Q(b_n, q_a)
        c_meas = max(h0_q, beta_q + del_q)
        assert 45 * c_meas < 2 * Q(333, 106), "45*meas < 2*pi failed"
        assert 2 * a2_q < b_q and 5 * b_q > 2 * Q(22, 7), "a2/b cluster separation failed"
        assert 15 * (2 * Q(22, 7) - 4 * b_q) < 2 * Q(333, 106), "4-cluster measure failed"
        assert Q(0) < beta_q and Q(0) < del_q and beta_q + del_q <= h0_q < a2_q <= Q(1, 4), "angle order failed"

        # 3. Exact sqrt(5) and exact Fraction trig enclosures + certified TS=10^12 midpoints
        TS = self.TS
        self.S5_lo = isqrt_dn(5 * TS * TS)
        self.S5_hi = isqrt_up(5 * TS * TS)
        assert self.S5_lo * self.S5_lo < 5 * TS * TS < self.S5_hi * self.S5_hi
        s5_lo_q, s5_hi_q = Q(self.S5_lo, TS), Q(self.S5_hi, TS)

        def trig_mid_and_err(ang_q):
            cl, ch, sl, sh = exact_trig_fraction(ang_q)
            cm = (cdiv(cl.numerator * TS, cl.denominator) + fdiv(ch.numerator * TS, ch.denominator)) // 2
            sm = (cdiv(sl.numerator * TS, sl.denominator) + fdiv(sh.numerator * TS, sh.denominator)) // 2
            # Certify |exact - mid/TS| <= 1/TS strictly in Fraction arithmetic!
            assert Q(cm - 1, TS) <= cl and ch <= Q(cm + 1, TS), "cos midpoint error > 1/TS"
            assert Q(sm - 1, TS) <= sl and sh <= Q(sm + 1, TS), "sin midpoint error > 1/TS"
            return cl, ch, sl, sh, cm, sm

        cl, ch, sl, sh, self.ch0, self.sh0 = trig_mid_and_err(h0_q)
        k_h0_q = (2 * cl + s5_lo_q * sl) / 3
        l_h0_q = (s5_hi_q * ch - 2 * sl) / 3
        assert k_h0_q > 0 and l_h0_q > 0
        self.K_H0_LO = fdiv(k_h0_q.numerator * TS, k_h0_q.denominator)
        self.L_H0_HI = cdiv(l_h0_q.numerator * TS, l_h0_q.denominator)

        clb, chb, slb, shb, self.cb, self.sb = trig_mid_and_err(beta_q)
        assert (2 * clb + s5_lo_q * slb) > 0 and (s5_lo_q * clb - 2 * shb) > 0
        cld, chd, sld, shd, self.cd, self.sd = trig_mid_and_err(del_q)
        assert (2 * cld + s5_lo_q * sld) > 0 and (s5_lo_q * cld - 2 * shd) > 0

        cal, cah, sal, sah = exact_trig_fraction(a2_q)
        cbl, cbh, sbl, sbh = exact_trig_fraction(b_q)
        assert min(cal, sal, cbl, sbl) > 0
        assert (s5_lo_q * cal - 2 * sah) > 0, "L(a2) > 0 monotonicity failed"
        k_out_q = min((2 * cal + s5_lo_q * sal) / 3, (2 * cbl + s5_lo_q * sbl) / 3)
        l_out_q = max((s5_hi_q * cah - 2 * sal) / 3, (2 * sbh - s5_lo_q * cbl) / 3, Q(0))
        assert k_out_q > 0
        self.K_OUT_LO = fdiv(k_out_q.numerator * TS, k_out_q.denominator)
        self.L_OUT_HI = cdiv(l_out_q.numerator * TS, l_out_q.denominator)

        self.R_SQRT_UP = isqrt_up(cdiv(self.r_num * self.U2, self.r_den))
        self.OMR_DN = fdiv((self.r_den - self.r_num) * self.U2, self.r_den)
        self.OMR_UP = cdiv((self.r_den - self.r_num) * self.U2, self.r_den)

        self.conc_leaves = 0
        self.outer_leaves = 0
        self.leaves_3d = 0
        self.cnt = {'I': 0, 'O': 0, 'D': 0, 'C': 0, 'S': 0}

    def L_res(self, s):
        U, U2 = self.U, self.U2
        return self.M2_den * (4*U2 - 20*U*s + 40*s*s) - self.M2_num * (9*U2 - 30*U*s + 45*s*s)

    def T6(self, s, da, fa):
        U, U2 = self.U, self.U2
        return 9*U2 - 30*U*s + 30*s*s + 15*da*da + 15*fa*fa

    def eval_box3(self, b):
        s0, s1, d0, d1, f0, f1 = b
        U, U2 = self.U, self.U2
        if s0 > s1 or d0 > d1 or f0 > f1: return None
        dm = abs_min_iv(d0, d1)
        rhs = 15 * self.M2_num * dm * dm
        L0 = self.L_res(s0)
        if L0 < rhs: return None
        if self.L_res(s1) < rhs:
            lo, hi = s0, s1
            while hi - lo > 1:
                m = (lo + hi) // 2
                if self.L_res(m) >= rhs: lo = m
                else: hi = m
            s1 = hi
        dcap = isqrt_up(cdiv(L0, 15 * self.M2_num))
        d0 = max(d0, -dcap); d1 = min(d1, dcap)
        if d0 > d1: return None
        f0 = max(f0, -s1); f1 = min(f1, s1)
        if f0 > f1: return None
        fm = abs_min_iv(f0, f1)
        s0 = max(s0, fm)
        if s0 > s1: return None
        dm = abs_min_iv(d0, d1); dM = abs_max_iv(d0, d1); fM = abs_max_iv(f0, f1)
        num_hi = 4*U2 - 20*U*s0 + 25*s0*s0 + 15*fM*fM
        den_lo = self.T6(s0, dm, fM)
        if num_hi * self.M2_den < den_lo * self.M2_num: return None
        C0 = isqrt_dn(fdiv((3*U - 5*s1)**2 * U2, self.T6(s1, dM, fM)))
        C1 = min(isqrt_up(cdiv((3*U - 5*s0)**2 * U2, self.T6(s0, dm, fm))), U)
        Z0 = isqrt_dn(fdiv(5*s0*s0*U2, self.T6(s0, dM, fM)))
        Z1 = isqrt_up(cdiv(5*s1*s1*U2, self.T6(s1, dm, fm)))
        D0 =  isqrt_dn(fdiv(15*d0*d0*U2, self.T6(s0, d0, fM))) if d0 >= 0 else -isqrt_up(cdiv(15*d0*d0*U2, self.T6(s1, -d0, fm)))
        D1 =  isqrt_up(cdiv(15*d1*d1*U2, self.T6(s1, d1, fm))) if d1 >= 0 else -isqrt_dn(fdiv(15*d1*d1*U2, self.T6(s0, -d1, fM)))
        F0 =  isqrt_dn(fdiv(15*f0*f0*U2, self.T6(s0, dM, f0))) if f0 >= 0 else -isqrt_up(cdiv(15*f0*f0*U2, self.T6(s1, dm, -f0)))
        F1 =  isqrt_up(cdiv(15*f1*f1*U2, self.T6(s1, dm, f1))) if f1 >= 0 else -isqrt_dn(fdiv(15*f1*f1*U2, self.T6(s0, dM, -f1)))
        z_up = cdiv(self.r_num * num_hi * U2, self.r_den * den_lo)
        t_lo = fdiv(self.OMR_DN, isqrt_up(self.OMR_UP + z_up) + isqrt_up(z_up))
        assert 0 < t_lo <= self.R_SQRT_UP
        return (s0, s1, d0, d1, f0, f1), C0, C1, Z0, Z1, D0, D1, F0, F1, t_lo

    def split3(self, b):
        s0, s1, d0, d1, f0, f1 = b
        ws, wd, wf = 4*(s1-s0), (d1-d0), 2*(f1-f0)
        if ws >= wd and ws >= wf and s1 - s0 > 1:
            m = (s0 + s1) // 2; return (s0,m,d0,d1,f0,f1), (m,s1,d0,d1,f0,f1)
        if wd >= wf and d1 - d0 > 1:
            m = (d0 + d1) // 2; return (s0,s1,d0,m,f0,f1), (s0,s1,m,d1,f0,f1)
        assert f1 - f0 > 1, "atomic box split"
        m = (f0 + f1) // 2; return (s0,s1,d0,d1,f0,m), (s0,s1,d0,d1,m,f1)

    def check_concentration(self, b, depth=0):
        assert depth <= 40
        e = self.eval_box3(b)
        if e is None or 100 * e[1] >= 92 * self.U:
            self.conc_leaves += 1; return
        c1, c2 = self.split3(e[0])
        self.check_concentration(c1, depth + 1)
        self.check_concentration(c2, depth + 1)

    def check_outer_2phase(self, a, b, depth=0):
        assert depth <= 50
        ea = self.eval_box3(a)
        if ea is None: self.outer_leaves += 1; return
        eb = self.eval_box3(b)
        if eb is None: self.outer_leaves += 1; return
        cc_zz = ea[1]*eb[1] - ea[4]*eb[4]
        if cc_zz >= 0:
            cz_zc = ea[2]*eb[4] + ea[4]*eb[2]
            df_mx = ea[6]*eb[8] + ea[8]*eb[6]
            num = self.K_OUT_LO * cc_zz - self.L_OUT_HI * cz_zc - self.TS * df_mx
            if num > 0:
                g = fdiv(num, self.TS * self.U)
                ta, tb = ea[9], eb[9]
                if (ta*ta + tb*tb - self.U2)*self.U + 2*ta*tb*g > 0:
                    self.outer_leaves += 1; return
        ba, bb = ea[0], eb[0]
        sa = max(3*(ba[1]-ba[0]), ba[3]-ba[2]); sb = max(3*(bb[1]-bb[0]), bb[3]-bb[2])
        def sp2(bx):
            if 3*(bx[1]-bx[0]) >= bx[3]-bx[2] and bx[1]-bx[0] > 1:
                m = (bx[0]+bx[1])//2; return (bx[0],m,bx[2],bx[3],bx[4],bx[5]), (m,bx[1],bx[2],bx[3],bx[4],bx[5])
            assert bx[3]-bx[2] > 1
            m = (bx[2]+bx[3])//2; return (bx[0],bx[1],bx[2],m,bx[4],bx[5]), (bx[0],bx[1],m,bx[3],bx[4],bx[5])
        if sa >= sb:
            c1, c2 = sp2(ba); self.check_outer_2phase(c1, bb, depth+1); self.check_outer_2phase(c2, bb, depth+1)
        else:
            c1, c2 = sp2(bb); self.check_outer_2phase(ba, c1, depth+1); self.check_outer_2phase(ba, c2, depth+1)

    def d13_killed(self, b1, b3):
        e1 = self.eval_box3(b1)
        if e1 is None: return True
        e3 = self.eval_box3(b3)
        if e3 is None: return True
        cc_zz = e1[1]*e3[1] - e1[4]*e3[4]
        if cc_zz < 0: return False
        cz_zc = e1[2]*e3[4] + e1[4]*e3[2]
        df_lo, _ = mul_iv(e1[5], e1[6], e3[7], e3[8])
        fd_lo, _ = mul_iv(e1[7], e1[8], e3[5], e3[6])
        num = self.K_H0_LO * cc_zz - self.L_H0_HI * cz_zc + self.TS * (df_lo + fd_lo)
        if num <= 0: return False
        g13 = fdiv(num, self.TS * self.U)
        t1, t3 = e1[9], e3[9]
        return (t1*t1 + t3*t3 - self.U2)*self.U + 2*t1*t3*g13 > 0

    def verify_psd_bareiss(self, l1, l2, l3, ctot, Qm, bm):
        """INDEPENDENT PSD CHECK: completely ignores Lmat, runs exact integer Bareiss Sylvester's Criterion!"""
        assert l1 >= 0 and l2 >= 0 and l3 >= 0, "negative multiplier"
        TS, D = self.TS, self.D
        S = [[0]*17 for _ in range(17)]
        for k in range(4):
            for i in range(4):
                for j in range(4): S[4*k+i][4*k+j] = Qm[k][i][j] * TS
                S[4*k+i][16] = bm[k][i] * TS
                S[16][4*k+i] = bm[k][i] * TS
        S[16][16] = ctot * TS
        def add_blk(ia, ib, lam, cm, sm, sg):
            da = -lam * sg * TS; os = lam * sg; ra, rb = 4*ia, 4*ib
            for i in range(4): S[ra+i][ra+i] += da; S[rb+i][rb+i] += da
            R00, R01, R10, R11, R22 = os*cm, -os*sm, os*sm, os*cm, os*TS
            S[ra+0][rb+0] += R00; S[rb+0][ra+0] += R00
            S[ra+0][rb+1] += R01; S[rb+1][ra+0] += R01
            S[ra+1][rb+0] += R10; S[rb+0][ra+1] += R10
            S[ra+1][rb+1] += R11; S[rb+1][ra+1] += R11
            S[ra+2][rb+2] += R22; S[rb+2][ra+2] += R22
            S[ra+3][rb+3] += R22; S[rb+3][ra+3] += R22
            S[16][16] += lam * sg * TS
        add_blk(2, 3, D, TS, 0, +1)
        add_blk(0, 1, l1, self.ch0, self.sh0, -1)
        add_blk(2, 1, l2, self.cd,  self.sd,  -1)
        add_blk(0, 3, l3, self.cb,  self.sb,  -1)
        for i in range(4):
            S[0+i][0+i]  -= 2 * (l1 + l3)
            S[4+i][4+i]  -= 2 * (l1 + l2)
            S[8+i][8+i]  -= 2 * l2
            S[12+i][12+i] -= 2 * l3
        ok, msg = bareiss_sylvester_pd(S)
        assert ok, f"Bareiss Sylvester PD check FAILED: {msg}"

    def check_3d_phi(self, box, is_I, Qk, bk, m_target, depth=0):
        TS, U, U2, D, S_Q = self.TS, self.U, self.U2, self.D, self.S_Q
        S5_lo, S5_hi, t1 = self.S5_lo, self.S5_hi, self.R_SQRT_UP
        TS3 = 3 * TS
        div_Q = (D * U2) // S_Q
        div_b = (D * U) // S_Q
        rhs = m_target * (S_Q // D) * U2
        q00, q01, q02, q03 = Qk[0]
        q11, q12, q13 = Qk[1][1], Qk[1][2], Qk[1][3]
        q22, q23, q33 = Qk[2][2], Qk[2][3], Qk[3][3]
        b0, b1, b2, b3 = bk
        b0U2, b1U2, b2U2, b3U2 = b0 * U2, b1 * U2, b2 * U2, b3 * U2
        aq01, aq02, aq03 = 2 * abs(q01), 2 * abs(q02), 2 * abs(q03)
        aq12, aq13, aq23 = 2 * abs(q12), 2 * abs(q13), 2 * abs(q23)
        pq00 = q00 if q00 > 0 else 0
        pq11 = q11 if q11 > 0 else 0
        pq22 = q22 if q22 > 0 else 0
        pq33 = q33 if q33 > 0 else 0
        eval_box3 = self.eval_box3
        leaves = 0
        stack = [(box, depth)]
        while stack:
            bx, dp = stack.pop()
            assert dp <= 60, f"3D Phi_k check exceeded depth 60 (m_target={m_target})"
            e = eval_box3(bx)
            if e is None:
                leaves += 1
                continue
            tb, C0, C1, Z0, Z1, D0, D1, F0, F1, t0 = e
            if is_I:
                u0l, u1l, u2l, u3l = C0, Z0, D0, F0
                u0h, u1h, u2h, u3h = C1, Z1, D1, F1
            else:
                u0l = (-2*C1*TS + S5_lo*Z0) // TS3
                u0h = -(-(-2*C0*TS + S5_hi*Z1) // TS3)
                u1l = (S5_lo*C0 + 2*Z0*TS) // TS3
                u1h = -(-(S5_hi*C1 + 2*Z1*TS) // TS3)
                u2l, u2h = -F1, -F0
                u3l, u3h = -D1, -D0
            c0 = (u0l + u0h) // 2; h0 = u0h - c0 if u0h - c0 >= c0 - u0l else c0 - u0l
            c1 = (u1l + u1h) // 2; h1 = u1h - c1 if u1h - c1 >= c1 - u1l else c1 - u1l
            c2 = (u2l + u2h) // 2; h2 = u2h - c2 if u2h - c2 >= c2 - u2l else c2 - u2l
            c3 = (u3l + u3h) // 2; h3 = u3h - c3 if u3h - c3 >= c3 - u3l else c3 - u3l
            Qu0 = q00*c0 + q01*c1 + q02*c2 + q03*c3
            Qu1 = q01*c0 + q11*c1 + q12*c2 + q13*c3
            Qu2 = q02*c0 + q12*c1 + q22*c2 + q23*c3
            Qu3 = q03*c0 + q13*c1 + q23*c2 + q33*c3
            a0_hi = -(-(c0*Qu0 + c1*Qu1 + c2*Qu2 + c3*Qu3) // div_Q)
            beta0_hi = -(-(2*(b0*c0 + b1*c1 + b2*c2 + b3*c3)) // div_b)
            p0 = a0_hi*t0*t0 + beta0_hi*t0*U
            p1 = a0_hi*t1*t1 + beta0_hi*t1*U
            pmax = p0 if p0 >= p1 else p1
            if a0_hi < 0:
                ma = -a0_hi
                if 2*ma*t0 < beta0_hi*U < 2*ma*t1:
                    pv = -(-(beta0_hi*beta0_hi) // (4*ma)) * U2
                    if pv > pmax: pmax = pv
            g0 = abs(t0*Qu0 + b0U2); g0h = abs(t1*Qu0 + b0U2)
            if g0h > g0: g0 = g0h
            g1 = abs(t0*Qu1 + b1U2); g1h = abs(t1*Qu1 + b1U2)
            if g1h > g1: g1 = g1h
            g2 = abs(t0*Qu2 + b2U2); g2h = abs(t1*Qu2 + b2U2)
            if g2h > g2: g2 = g2h
            g3 = abs(t0*Qu3 + b3U2); g3h = abs(t1*Qu3 + b3U2)
            if g3h > g3: g3 = g3h
            lin_sum = (-(-g0 // div_Q))*h0 + (-(-g1 // div_Q))*h1 + (-(-g2 // div_Q))*h2 + (-(-g3 // div_Q))*h3
            q_err = (pq00*h0*h0 + pq11*h1*h1 + pq22*h2*h2 + pq33*h3*h3
                     + aq01*h0*h1 + aq02*h0*h2 + aq03*h0*h3
                     + aq12*h1*h2 + aq13*h1*h3 + aq23*h2*h3)
            total_ub = pmax + 2*t1*lin_sum + (-(-q_err // div_Q))*t1*t1
            if total_ub <= rhs:
                leaves += 1
                continue
            s0, s1, d0, d1, f0, f1 = tb
            ws, wd, wf = 4*(s1-s0), (d1-d0), 2*(f1-f0)
            ndp = dp + 1
            if ws >= wd and ws >= wf and s1 - s0 > 1:
                m = (s0 + s1) // 2
                stack.append(((m,s1,d0,d1,f0,f1), ndp))
                stack.append(((s0,m,d0,d1,f0,f1), ndp))
            elif wd >= wf and d1 - d0 > 1:
                m = (d0 + d1) // 2
                stack.append(((s0,s1,m,d1,f0,f1), ndp))
                stack.append(((s0,s1,d0,m,f0,f1), ndp))
            else:
                assert f1 - f0 > 1, "atomic box split"
                m = (f0 + f1) // 2
                stack.append(((s0,s1,d0,d1,m,f1), ndp))
                stack.append(((s0,s1,d0,d1,f0,m), ndp))
        self.leaves_3d += leaves

def _verify_c_batch(args):
    init_params, batch = args
    v = CleanRoomVerifier(*init_params)
    for boxes, l1, l2, l3, ctot, m_vec, Qm, bm in batch:
        assert sum(m_vec) + ctot < 0, f"sum(m)+ctot={sum(m_vec)+ctot} >= 0"
        v.verify_psd_bareiss(l1, l2, l3, ctot, Qm, bm)
        for k in range(4):
            v.check_3d_phi(boxes[k], k in (0, 2), Qm[k], bm[k], m_vec[k])
    return v.leaves_3d

def verify_file(path, mutate=0):
    t0 = time.time()
    with open(path, "r") as f:
        hdr = f.readline().split()
        assert len(hdr) == 13 and hdr[0] == "HEADER"
        r_n, r_d, h0_n, beta_n, del_n, a2_n, b_n, q_a, u_b, d_c, s_l, n_nodes = [int(x) for x in hdr[1:]]
        if mutate == 1:
            r_n = r_n * 10000 + r_d * 10; r_d *= 10000
        elif mutate == 2:
            h0_n = 13963

        v = CleanRoomVerifier(r_n, r_d, h0_n, beta_n, del_n, a2_n, b_n, q_a, u_b, d_c)
        S_MAX = u_b // 10; D_MAX = cdiv(u_b, 3)
        root_pos = (0, S_MAX, 0, D_MAX, 0, S_MAX)
        v.check_concentration(root_pos)
        v.check_outer_2phase(root_pos, root_pos)
        root4 = [
            (0, S_MAX, 0,      D_MAX, -S_MAX, S_MAX),
            (0, S_MAX, -D_MAX, D_MAX, -S_MAX, S_MAX),
            (0, S_MAX, -D_MAX, D_MAX, -S_MAX, S_MAX),
            (0, S_MAX, -D_MAX, D_MAX, -S_MAX, S_MAX),
        ]
        # Iterative DFS stack to avoid Python recursion limit on deep trees
        stack = [root4]
        nodes_read = 0
        c_tasks = []
        while stack:
            boxes = stack.pop()
            line = f.readline()
            assert line, "unexpected EOF"
            toks = line.split()
            tag = toks[0]
            nodes_read += 1
            if tag == 'I':
                assert any(v.eval_box3(bx) is None for bx in boxes), "INFEAS leaf feasible!"
                v.cnt['I'] += 1
            elif tag == 'O':
                assert boxes[0][3] < abs_min_iv(boxes[1][2], boxes[1][3]), "ORDER_KILL invalid!"
                v.cnt['O'] += 1
            elif tag == 'D':
                assert v.d13_killed(boxes[0], boxes[1]), "D13_KILL invalid!"
                v.cnt['D'] += 1
            elif tag == 'S':
                k, dim, mid = int(toks[1]), int(toks[2]), int(toks[3])
                if mutate == 5 and v.cnt['S'] == 0:
                    mid = boxes[k][2*dim]
                assert 0 <= k <= 3 and 0 <= dim <= 2
                assert boxes[k][2*dim] < mid < boxes[k][2*dim + 1], "invalid SPLIT mid"
                left = [list(b) for b in boxes]; right = [list(b) for b in boxes]
                left[k][2*dim + 1] = mid; right[k][2*dim] = mid
                v.cnt['S'] += 1
                # Push right first so left is popped first (matching pre-order file layout!)
                stack.append([tuple(b) for b in right])
                stack.append([tuple(b) for b in left])
            elif tag == 'C':
                vals = [int(x) for x in toks[1:]]
                l1, l2, l3, ctot = vals[0], vals[1], vals[2], vals[3]
                m_vec = vals[4:8]
                idx = 8
                Qm = []; bm = []
                for k in range(4):
                    Qk = [[0]*4 for _ in range(4)]
                    for i in range(4):
                        for j in range(i, 4):
                            Qk[i][j] = Qk[j][i] = vals[idx]; idx += 1
                    bk = vals[idx:idx+4]; idx += 4
                    Qm.append(Qk); bm.append(bk)
                # NOTE: remaining 153 integers (Lmat) are DELIBERATELY IGNORED!
                assert len(vals) == idx + 153, "unexpected token count in C leaf"
                if v.cnt['C'] == 0:
                    if mutate == 3: Qm[0][0][0] -= 10000
                    elif mutate == 4: m_vec[0] -= 5000000
                    elif mutate == 6: ctot += 10000000
                if mutate != 0:
                    assert sum(m_vec) + ctot < 0, f"sum(m)+ctot={sum(m_vec)+ctot} >= 0"
                    v.verify_psd_bareiss(l1, l2, l3, ctot, Qm, bm)
                    for k in range(4):
                        v.check_3d_phi(boxes[k], k in (0, 2), Qm[k], bm[k], m_vec[k])
                else:
                    c_tasks.append((boxes, l1, l2, l3, ctot, m_vec, Qm, bm))
                v.cnt['C'] += 1
            else:
                raise AssertionError(f"unknown tag {tag}")
        assert f.readline() == "", "trailing data after tree!"
        assert nodes_read == n_nodes, f"node count mismatch {nodes_read} vs {n_nodes}"
        if c_tasks:
            init_params = (r_n, r_d, h0_n, beta_n, del_n, a2_n, b_n, q_a, u_b, d_c)
            n_workers = 4
            batches = [c_tasks[i::n_workers] for i in range(n_workers)]
            batches = [b for b in batches if b]
            with ProcessPoolExecutor(max_workers=len(batches)) as ex:
                for lv in ex.map(_verify_c_batch, [(init_params, b) for b in batches]):
                    v.leaves_3d += lv
    dt = time.time() - t0
    print(f"CLEAN-ROOM EXACT PYTHON PASS ({dt:.2f}s): r={r_n}/{r_d}, nodes={nodes_read}, "
          f"conc={v.conc_leaves}, outer={v.outer_leaves}, leaves={v.cnt}, 3d_leaves={v.leaves_3d}")
    print("  Verified via: Machin pi + Fraction 18-term Taylor + Bareiss exact-integer Sylvester PD (Lmat ignored!) + exact 3D int intervals.")
    return True

if __name__ == "__main__":
    cert_path = sys.argv[1]
    if "--self-test" in sys.argv:
        verify_file(cert_path, mutate=0)
        for m in range(1, 7):
            failed = False
            try:
                verify_file(cert_path, mutate=m)
            except AssertionError as e:
                failed = True
                print(f"  [CLEAN-ROOM MUTATION {m} REJECTED] {e}")
            assert failed, f"CRITICAL: Mutation {m} was NOT rejected!"
        print("CLEAN-ROOM SELF-TEST PASS: Genuine PASS + 6/6 adversarial mutations REJECTED!")
    else:
        mut = int(sys.argv[2]) if len(sys.argv) > 2 else 0
        verify_file(cert_path, mutate=mut)
