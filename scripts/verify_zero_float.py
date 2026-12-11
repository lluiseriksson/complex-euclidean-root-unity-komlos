#!/usr/bin/env python3
"""
AST-audited 100% zero-float exact rational / integer verifier for Cycle #85:
Complex & All-Block-Dimension Euclidean Komlos Discrepancy and Uniform All-q
Root-of-Unity Komlos Bounds.

ZERO floats, ZERO math/numpy/scipy imports, pure integers and fractions.Fraction.
Includes complete 3D/4D exact-Q branch-and-bound certification of the triangle
avoidance lemma (Lemma 4.1) with zero heuristic case exhaustion.
"""
import ast
import hashlib
import json
import os
from fractions import Fraction


def self_audit_ast(filepath):
    """Audit this script's AST: 0 float literals, 0 float() calls, 0 banned imports."""
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=filepath)
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "random", "statistics"}
    errors = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            errors.append(f"Float literal at line {node.lineno}: {node.value}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                errors.append(f"float() call at line {node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_modules:
                    errors.append(f"Banned import {alias.name} at line {node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in banned_modules:
                    errors.append(f"Banned from-import {node.module} at line {node.lineno}")
    assert not errors, "AST AUDIT FAILED: " + "; ".join(errors)
    return hashlib.sha256(src.encode("utf-8")).hexdigest()


# =========================================================================
# EXACT RATIONAL INTERVAL PRIMITIVES (OUTWARD-ROUNDED, ZERO FLOATS!)
# =========================================================================
SCALE = 10 ** 12


def floor_q(x, denom=SCALE):
    n = (x.numerator * denom) // x.denominator
    res = Fraction(n, denom)
    assert res <= x
    return res


def ceil_q(x, denom=SCALE):
    num = x.numerator * denom
    den = x.denominator
    n = -((-num) // den)
    res = Fraction(n, denom)
    assert res >= x
    return res


def isqrt_int(n):
    assert n >= 0
    if n == 0:
        return 0
    r = 1 << ((n.bit_length() + 1) // 2)
    while True:
        nr = (r + n // r) // 2
        if nr >= r:
            break
        r = nr
    while (r + 1) * (r + 1) <= n:
        r += 1
    while r * r > n:
        r -= 1
    assert r * r <= n < (r + 1) * (r + 1)
    return r


def sqrt_hi(x, denom=SCALE):
    assert x >= 0
    if x == 0:
        return Fraction(0)
    num = x.numerator * denom * denom
    den = x.denominator
    m = -((-num) // den)
    r = isqrt_int(m)
    if r * r < m:
        r += 1
    res = Fraction(r, denom)
    assert res * res >= x
    return res


def exp_neg_bounds(x, terms=14):
    assert x >= 0
    if x == 0:
        return Fraction(1), Fraction(1)
    m = int(x.numerator // x.denominator) + 1
    y = x / m
    assert 0 <= y < 1
    s = Fraction(0)
    term = Fraction(1)
    lo_y = Fraction(0)
    hi_y = Fraction(1)
    n_max = 2 * terms
    for j in range(n_max + 1):
        if j > 0:
            term = -term * y / j
        s += term
        if j == n_max - 1:
            lo_y = s
        elif j == n_max:
            hi_y = s
    assert 0 < lo_y <= hi_y <= 1
    lo_y = floor_q(lo_y, 10 ** 15)
    hi_y = ceil_q(hi_y, 10 ** 15)
    lo = floor_q(lo_y ** m, SCALE)
    hi = ceil_q(hi_y ** m, SCALE)
    return lo, hi


def exp_pos_hi(x, terms=14):
    lo, _ = exp_neg_bounds(x, terms=terms)
    assert lo > 0
    return ceil_q(Fraction(1, 1) / lo, SCALE)


def arctan_bounds(x, n_pairs=12):
    assert 0 < x < 1
    s = Fraction(0)
    p = x
    x2 = x * x
    lo = Fraction(0)
    hi = x
    for k in range(2 * n_pairs + 1):
        term = p / (2 * k + 1)
        if k % 2 == 0:
            s += term
            if k == 2 * n_pairs:
                hi = s
        else:
            s -= term
            if k == 2 * n_pairs - 1:
                lo = s
        p *= x2
    assert lo < hi
    return lo, hi


def certify_pi():
    a_lo, a_hi = arctan_bounds(Fraction(1, 5), n_pairs=14)
    b_lo, b_hi = arctan_bounds(Fraction(1, 239), n_pairs=8)
    pi_lo = 16 * a_lo - 4 * b_hi
    pi_hi = 16 * a_hi - 4 * b_lo
    assert Fraction(314159265, 100000000) < pi_lo < pi_hi < Fraction(314159266, 100000000)
    assert pi_hi < Fraction(355, 113)
    return floor_q(pi_lo, 10 ** 12), ceil_q(pi_hi, 10 ** 12)


def cos_bounds(x, n_pairs=10):
    assert 0 <= x <= 2
    s = Fraction(0)
    term = Fraction(1)
    x2 = x * x
    lo = Fraction(-1)
    hi = Fraction(1)
    for k in range(2 * n_pairs + 1):
        if k > 0:
            term = -term * x2 / ((2 * k - 1) * (2 * k))
        s += term
        if k == 2 * n_pairs - 1:
            lo = s
        elif k == 2 * n_pairs:
            hi = s
    assert lo <= hi
    return lo, hi


def bessel_J_bounds(nu, x, n_pairs=14):
    assert nu >= 0 and x > 0
    hx = x / 2
    hx2 = hx * hx
    fact_nu = 1
    for i in range(1, nu + 1):
        fact_nu *= i
    term = (hx ** nu) / fact_nu
    s = Fraction(0)
    lo = Fraction(0)
    hi = Fraction(0)
    m_start = max(n_pairs, 12)
    for m in range(2 * m_start + 1):
        if m > 0:
            term = -term * hx2 / (m * (m + nu))
        s += term
        if m == 2 * m_start - 1:
            lo = s
        elif m == 2 * m_start:
            hi = s
    assert lo <= hi
    return lo, hi


# =========================================================================
# CERTIFICATE 1: EXACT 2D & 3D BETA p=2 HELLINGER MONOTONICITY
# =========================================================================
def certify_beta2_hellinger():
    def H3(d):
        return ((2 - d) ** 4) * (3 * d**3 + 24 * d**2 + 64 * d + 32) / 512

    def dH3(d):
        t1 = -4 * ((2 - d) ** 3) * (3 * d**3 + 24 * d**2 + 64 * d + 32)
        t2 = ((2 - d) ** 4) * (9 * d**2 + 48 * d + 64)
        return Fraction(t1 + t2, 512)

    for k in range(10):
        d = Fraction(k, 10)
        lhs = dH3(d) + Fraction(7, 2) * d * H3(d)
        rhs = Fraction(7, 1024) * (d ** 2) * ((2 - d) ** 3) * (60 - 22 * d - 18 * d**2 - 3 * d**3)
        assert lhs == rhs
    assert 60 - 22 - 18 - 3 == 17

    pi_ub = Fraction(355, 113)
    c = [
        Fraction(64),
        -72 * pi_ub,
        Fraction(48 + 144),
        36 * pi_ub,
        Fraction(-144 - 72),
        Fraction(0),
        Fraction(32),
    ]
    s_half = Fraction(1, 2)
    p_arch = (
        64 + 48 * s_half**2 - 144 * s_half**4 + 32 * s_half**6
        - 72 * (Fraction(22, 7) - 2 * s_half) * s_half * (1 - s_half**2 / 2)
    )
    assert p_arch == 0

    def comb(n, k):
        num = 1
        den = 1
        for i in range(k):
            num *= (n - i)
            den *= (i + 1)
        return num // den

    def bernstein_coeffs_on_subinterval(coeffs, a, b):
        deg = len(coeffs) - 1
        h = b - a
        q = [Fraction(0)] * (deg + 1)
        for k, ck in enumerate(coeffs):
            for j in range(k + 1):
                q[j] += ck * comb(k, j) * (a ** (k - j)) * (h ** j)
        B = []
        for i in range(deg + 1):
            bi = Fraction(0)
            for j in range(i + 1):
                bi += q[j] * Fraction(comb(i, j), comb(deg, j))
            B.append(bi)
        return B

    min_bern = None
    n_sub = 8
    for idx in range(n_sub):
        a = Fraction(idx, 2 * n_sub)
        b = Fraction(idx + 1, 2 * n_sub)
        B = bernstein_coeffs_on_subinterval(c, a, b)
        mb = min(B)
        assert mb > 0
        if min_bern is None or mb < min_bern:
            min_bern = mb
    return {
        "H3_identity_verified": True,
        "H3_min_cubic_factor_on_0_1": 17,
        "H2_archimedes_22_7_exact_zero_at_half": True,
        "H2_bernstein_subintervals": n_sub,
        "H2_min_bernstein_coeff_gt_0": str(floor_q(min_bern, 10 ** 6)),
    }


# =========================================================================
# CERTIFICATE 2: EXACT RATIONAL BESSEL ZEROS & PI
# =========================================================================
def certify_constants():
    pi_lo, pi_hi = certify_pi()
    j0_lo = Fraction(2404825, 1000000)
    j0_hi = Fraction(2404826, 1000000)
    v_lo, _ = bessel_J_bounds(0, j0_lo, n_pairs=14)
    _, v_hi = bessel_J_bounds(0, j0_hi, n_pairs=14)
    assert v_lo > 0 and v_hi < 0

    j1_lo = Fraction(3831705, 1000000)
    j1_hi = Fraction(3831706, 1000000)
    w_lo, _ = bessel_J_bounds(1, j1_lo, n_pairs=16)
    _, w_hi = bessel_J_bounds(1, j1_hi, n_pairs=16)
    assert w_lo > 0 and w_hi < 0

    x_lo = pi_lo / 7
    _, cos_hi = cos_bounds(x_lo, n_pairs=8)
    assert cos_hi < Fraction(901, 1000)

    I_bes2_hi = ceil_q(2 * j0_hi * j0_hi, 10 ** 8)
    I_sinc3_hi = ceil_q(Fraction(4, 3) * pi_hi * pi_hi, 10 ** 8)
    I_bes4_hi = ceil_q(j1_hi * j1_hi, 10 ** 8)
    return {
        "pi_lo": str(pi_lo),
        "pi_hi": str(pi_hi),
        "j0_1_bracket": [str(j0_lo), str(j0_hi)],
        "j1_1_bracket": [str(j1_lo), str(j1_hi)],
        "cos_pi_7_hi": str(ceil_q(cos_hi, 10 ** 6)),
        "I_bes2_hi": I_bes2_hi,
        "I_sinc3_hi": I_sinc3_hi,
        "I_bes4_hi": I_bes4_hi,
    }


# =========================================================================
# CERTIFICATE 3: EXACT MONOTONE CELL ENCLOSURE FOR Z-SHIFTED 1D EPIGRAPH LIFT
# =========================================================================
def certify_zshift_bound(I_hi, C_cand, a_val, mode, N_half=150):
    h = Fraction(3, N_half)
    w_lo_arr = []
    for idx in range(2 * N_half):
        x = Fraction(-3) + idx * h
        y = x + h
        max_sq = max(x * x, y * y)
        wl, _ = exp_neg_bounds(a_val * max_sq, terms=14)
        w_lo_arr.append(wl)

    assert 18 * a_val <= 1
    w_mid_hi = []
    for idx in range(2 * N_half):
        x = Fraction(-3) + idx * h
        mid = x + h / 2
        _, wm = exp_neg_bounds(a_val * mid * mid, terms=14)
        w_mid_hi.append(wm)
    Za_hi = h * sum(w_mid_hi)

    inv_8C2 = Fraction(1, 8) / (C_cand * C_cand)
    H2_lo_by_m = {}
    H_lo_by_m = {}
    V_hi_by_m = {}
    needed_m = {1}
    for k in range(1, 2 * N_half + 1):
        needed_m.add(2 * k)
    for m in needed_m:
        D2_hi = (Fraction(m, 2) * h) ** 2
        S_hi = ceil_q(I_hi * D2_hi * inv_8C2, SCALE)
        if mode == "wh_exp":
            h2_lo, _ = exp_neg_bounds(2 * S_hi, terms=14)
            H2_lo_by_m[m] = h2_lo
        elif mode == "wh_pb":
            h_lo = max(Fraction(0), Fraction(1) - S_hi)
            H2_lo_by_m[m] = floor_q(h_lo * h_lo, SCALE)
        elif mode == "tj_univ":
            h_lo, _ = exp_neg_bounds(S_hi, terms=14)
            eS_hi = exp_pos_hi(S_hi, terms=14)
            H_lo_by_m[m] = h_lo
            V_hi_by_m[m] = ceil_q(8 * (eS_hi - 1), SCALE)

    def eval_ov_lo(w1, w2, m):
        if mode in ("wh_exp", "wh_pb"):
            H2 = H2_lo_by_m[m]
            s12 = w1 + w2
            disc = s12 * s12 - 4 * w1 * w2 * H2
            assert disc >= 0
            return Fraction(1, 2) * (s12 - sqrt_hi(disc, SCALE))
        assert a_val == 0
        arg_hi = Fraction(1, 2) * sqrt_hi(V_hi_by_m[m], SCALE)
        e_arg_lo, _ = exp_neg_bounds(arg_hi, terms=14)
        return floor_q(H_lo_by_m[m] * e_arg_lo, SCALE)

    tj_cache = {}
    if mode == "tj_univ":
        for m in needed_m:
            tj_cache[m] = eval_ov_lo(Fraction(1), Fraction(1), m)

    half_sum = Fraction(0)
    for i in range(N_half, 2 * N_half):
        w1 = w_lo_arr[i]
        for j in range(2 * N_half):
            w2 = w_lo_arr[j]
            d_idx = abs(i - j)
            if d_idx == 0:
                if mode == "tj_univ":
                    ov_cell = Fraction(3, 4) * tj_cache[1] + Fraction(1, 4) * tj_cache[2]
                else:
                    ov_cell = Fraction(3, 4) * eval_ov_lo(w1, w2, 1) + Fraction(1, 4) * eval_ov_lo(w1, w2, 2)
            else:
                m1 = 2 * d_idx
                m2 = 2 * (d_idx + 1)
                if mode == "tj_univ":
                    ov_cell = Fraction(1, 2) * (tj_cache[m1] + tj_cache[m2])
                else:
                    ov_cell = Fraction(1, 2) * (eval_ov_lo(w1, w2, m1) + eval_ov_lo(w1, w2, m2))
            half_sum += ov_cell

    h_star_lo = (h * h * half_sum) / Za_hi
    assert h_star_lo >= 2, f"Certification failed for {mode} at C={C_cand}: h_star_lo={floor_q(h_star_lo, 10**6)}"
    return str(floor_q(h_star_lo, 10 ** 6))


# =========================================================================
# CERTIFICATE 4: COMPLETE EXACT-Q 3D/4D BRANCH-AND-BOUND FOR LEMMA 4.1
# =========================================================================
DELTA_REF = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))]


def normal_vec_q(t):
    if t <= 2:
        return (Fraction(1), t - 1)
    if t <= 4:
        return (3 - t, Fraction(1))
    if t <= 6:
        return (Fraction(-1), 5 - t)
    return (t - 7, Fraction(-1))


def clip_poly_q(poly, nx, ny, c):
    out = []
    n = len(poly)
    if n < 3:
        return out
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        d1 = nx * x1 + ny * y1 - c
        d2 = nx * x2 + ny * y2 - c
        if d1 <= 0:
            out.append((x1, y1))
        if (d1 < 0 and d2 > 0) or (d1 > 0 and d2 < 0):
            t = d1 / (d1 - d2)
            out.append((x1 + (x2 - x1) * t, y1 + (y2 - y1) * t))
    return out


def area_ratio_q(poly):
    n = len(poly)
    if n < 3:
        return Fraction(0)
    s = Fraction(0)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s)


def pts_at_c_q(c):
    d1 = Fraction(2) * (1 + c) / (81 * c)
    d2 = Fraction(4) * (1 + c) / 81
    a1, b1 = Fraction(1, 3) - 2 * d1, Fraction(1, 3) + d1
    a2, b2 = Fraction(1, 3) - 2 * d2, Fraction(1, 3) + d2
    return [(a1, b1), (b2, a2), (b2, b2)]


def certify_bnb_avoidance(cl_init, ch_init, target):
    """
    100% rigorous exact-Q 3D/4D branch-and-bound certifying:
      sup_{c in [cl_init, ch_init]} sup_{(t1,t2,t3) in [0,8]^3}
        Area(Delta_ref cap H1(t1;c) cap H2(t2;c) cap H3(t3;c)) / Area(Delta_ref) <= target.
    Zero floats, zero heuristic case exhaustion, handles all degenerate & overlapping cuts.
    """
    edges = [
        (Fraction(0), Fraction(2)),
        (Fraction(2), Fraction(4)),
        (Fraction(4), Fraction(6)),
        (Fraction(6), Fraction(8)),
    ]
    if cl_init == ch_init:
        c_list = [(cl_init, ch_init)]
    else:
        c_list = [
            (cl_init, Fraction(7, 10)),
            (Fraction(7, 10), Fraction(82, 100)),
            (Fraction(82, 100), ch_init),
        ]
    stack = []
    for cl, ch in c_list:
        for e1 in edges:
            for e2 in edges:
                for e3 in edges:
                    stack.append((cl, ch, e1, e2, e3))

    nodes = 0
    while stack:
        cl, ch, b1, b2, b3 = stack.pop()
        nodes += 1
        pts_l = pts_at_c_q(cl)
        pts_h = pts_at_c_q(ch)
        A = []
        B = []
        for i, (al, be) in enumerate([b1, b2, b3]):
            nax, nay = normal_vec_q(al)
            nbx, nby = normal_vec_q(be)
            ca = max(nax * pts_l[i][0] + nay * pts_l[i][1], nax * pts_h[i][0] + nay * pts_h[i][1])
            cb = max(nbx * pts_l[i][0] + nby * pts_l[i][1], nbx * pts_h[i][0] + nby * pts_h[i][1])
            A.append((nax, nay, ca))
            B.append((nbx, nby, cb))

        def clipA(P, idx):
            return clip_poly_q(P, *A[idx])

        def clipS(P, idx):
            return clip_poly_q(clip_poly_q(P, *B[idx]), -A[idx][0], -A[idx][1], -A[idx][2])

        P_A = [clipA(DELTA_REF, i) for i in range(3)]
        P_S = [clipS(DELTA_REF, i) for i in range(3)]
        if min(area_ratio_q(P_A[i]) + area_ratio_q(P_S[i]) for i in range(3)) <= target:
            continue

        pruned = False
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            ub2 = (
                area_ratio_q(clipA(P_A[i], j))
                + area_ratio_q(clipA(P_S[i], j))
                + area_ratio_q(clipS(P_A[i], j))
                + area_ratio_q(clipS(P_S[i], j))
            )
            if ub2 <= target:
                pruned = True
                break
        if pruned:
            continue

        P01_AA = clipA(P_A[0], 1)
        a_AAA = area_ratio_q(clipA(P01_AA, 2))
        if cl < ch and a_AAA > target:
            cm = (cl + ch) / 2
            stack.append((cl, cm, b1, b2, b3))
            stack.append((cm, ch, b1, b2, b3))
            continue

        P01_SA = clipA(P_S[0], 1)
        P01_AS = clipS(P_A[0], 1)
        P01_SS = clipS(P_S[0], 1)

        a_SAA = area_ratio_q(clipA(P01_SA, 2))
        a_ASA = area_ratio_q(clipA(P01_AS, 2))
        a_AAS = area_ratio_q(clipS(P01_AA, 2))
        a_SSA = area_ratio_q(clipA(P01_SS, 2))
        a_SAS = area_ratio_q(clipS(P01_SA, 2))
        a_ASS = area_ratio_q(clipS(P01_AS, 2))
        a_SSS = area_ratio_q(clipS(P01_SS, 2))

        ub3 = a_AAA + a_SAA + a_ASA + a_AAS + a_SSA + a_SAS + a_ASS + a_SSS
        if ub3 <= target:
            continue

        s_t0 = a_SAA + a_SSA + a_SAS + a_SSS
        s_t1 = a_ASA + a_SSA + a_ASS + a_SSS
        s_t2 = a_AAS + a_SAS + a_ASS + a_SSS
        scores = [(s_t0, b1[1] - b1[0], 0), (s_t1, b2[1] - b2[0], 1), (s_t2, b3[1] - b3[0], 2)]
        _, _, best_dim = max(scores)
        if best_dim == 0:
            m = (b1[0] + b1[1]) / 2
            stack.append((cl, ch, (b1[0], m), b2, b3))
            stack.append((cl, ch, (m, b1[1]), b2, b3))
        elif best_dim == 1:
            m = (b2[0] + b2[1]) / 2
            stack.append((cl, ch, b1, (b2[0], m), b3))
            stack.append((cl, ch, b1, (m, b2[1]), b3))
        else:
            m = (b3[0] + b3[1]) / 2
            stack.append((cl, ch, b1, b2, (b3[0], m)))
            stack.append((cl, ch, b1, b2, (m, b3[1])))

    return nodes


# =========================================================================
# CERTIFICATE 5: ROOT-OF-UNITY Udisc_3 & UNIFORM ALL-q BOUNDS FROM BnB
# =========================================================================
def certify_root_of_unity(cos_pi_7_hi):
    R = Fraction(9, 2)
    c_hi = Fraction(901, 1000)
    assert cos_pi_7_hi <= c_hi

    # Exact-Q BnB avoidance certificates (zero heuristic case exhaustion!)
    alpha3_ub = Fraction(355, 1000)
    nodes_mu3 = certify_bnb_avoidance(Fraction(1, 2), Fraction(1, 2), alpha3_ub)
    alpha_all_ub = Fraction(410, 1000)
    nodes_all = certify_bnb_avoidance(Fraction(1, 2), c_hi, alpha_all_ub)

    th3_hi = Fraction(3, 2) * sqrt_hi(alpha3_ub, SCALE)
    assert th3_hi < Fraction(894, 1000)
    # 1-line Jensen-Plancherel Udisc_3 bound from BnB alpha3 <= 355/1000:
    # E[|z1-z2|^2] = R^2 / 2 = 81/8, I = 12
    C_ph3_hi = sqrt_hi(Fraction(12) * (R * R / 2), SCALE) / (2 * (1 - th3_hi))
    assert C_ph3_hi < Fraction(52, 1)

    # Exact vertex-max triangle subdivision (M=28) certifying Udisc_3 <= 50.8 from BnB alpha3 <= 355/1000
    M = 28
    tris = []

    def pt_uv(a_f, b_f):
        return (-1 + Fraction(3, 2) * (a_f + b_f), Fraction(1, 2) * (b_f - a_f))

    for i in range(M):
        for j in range(M - i):
            v0 = pt_uv(Fraction(i, M), Fraction(j, M))
            v1 = pt_uv(Fraction(i + 1, M), Fraction(j, M))
            v2 = pt_uv(Fraction(i, M), Fraction(j + 1, M))
            tris.append((v0, v1, v2))
            if i + j < M - 1:
                w0 = pt_uv(Fraction(i + 1, M), Fraction(j + 1, M))
                tris.append((w0, v1, v2))
    assert len(tris) == M * M

    d2_max_counts = {}
    n_t = len(tris)
    for p in range(n_t):
        tp = tris[p]
        for q in range(p, n_t):
            tq = tris[q]
            md2 = Fraction(0)
            for u1, v1 in tp:
                for u2, v2 in tq:
                    du = u1 - u2
                    dv = v1 - v2
                    val = du * du + 3 * dv * dv
                    if val > md2:
                        md2 = val
            wt = 1 if p == q else 2
            d2_max_counts[md2] = d2_max_counts.get(md2, 0) + wt

    C_u3_cand = Fraction(508, 10)  # 50.8
    pref = Fraction(12) * R * R / (8 * C_u3_cand * C_u3_cand)
    ov_tot = Fraction(0)
    for md2, wt in d2_max_counts.items():
        S_hi = ceil_q(pref * md2, SCALE)
        e2S_lo, _ = exp_neg_bounds(2 * S_hi, terms=14)
        ov_lo = Fraction(1) - sqrt_hi(Fraction(1) - e2S_lo, SCALE)
        ov_tot += wt * ov_lo
    mean_ov_lo = ov_tot / (n_t * n_t)
    assert mean_ov_lo >= th3_hi, f"Udisc_3 BnB vertex-max cert failed: {floor_q(mean_ov_lo, 10**6)} vs {ceil_q(th3_hi, 10**6)}"

    # Uniform All-Odd-q bound from BnB alpha_all <= 410/1000!
    th_all_hi = Fraction(3, 2) * sqrt_hi(alpha_all_ub, SCALE)
    assert th_all_hi < Fraction(9605, 10000)
    E_d2_hi = Fraction(243, 16) * (2 * c_hi * c_hi + 1) / ((1 + c_hi) ** 2)
    C_all_hi = sqrt_hi(12 * E_d2_hi, SCALE) / (2 * (1 - th_all_hi))
    assert C_all_hi < Fraction(146, 1)

    return {
        "mu3_R": "9/2",
        "mu3_bnb_alpha_ub": str(alpha3_ub),
        "mu3_bnb_nodes": nodes_mu3,
        "mu3_bnb_thresh_hi": str(ceil_q(th3_hi, 10 ** 6)),
        "Udisc3_bnb_1line_cert": str(ceil_q(C_ph3_hi, 10 ** 2)),
        "Udisc3_bnb_vertex_max_M28_cert": str(C_u3_cand),
        "Udisc3_M28_mean_ov_lo": str(floor_q(mean_ov_lo, 10 ** 6)),
        "all_odd_q_bnb_alpha_ub": str(alpha_all_ub),
        "all_odd_q_bnb_nodes": nodes_all,
        "all_odd_q_bnb_thresh_hi": str(ceil_q(th_all_hi, 10 ** 6)),
        "all_odd_q_uniform_C_cert": str(ceil_q(C_all_hi, 10 ** 2)),
    }


def main():
    script_path = os.path.abspath(__file__)
    script_sha = self_audit_ast(script_path)
    print(f"[AST AUDIT PASS] 0 floats, 0 banned imports | SHA-256={script_sha[:16]}...", flush=True)

    c1 = certify_beta2_hellinger()
    print("[CERT 1 PASS] 2D & 3D Beta p=2 Hellinger monotonicity:", c1, flush=True)

    c2 = certify_constants()
    print("[CERT 2 PASS] Exact rational pi, j_{0,1}, j_{1,1}, cos(pi/7):", {k: str(v) for k, v in c2.items()}, flush=True)

    c3 = {}
    specs = [
        ("k2_beta2_wh_zshift", Fraction(12), Fraction(956, 100), Fraction(1, 50), "wh_exp", 240),
        ("k3_beta2_wh_zshift", Fraction(14), Fraction(1035, 100), Fraction(1, 50), "wh_exp", 150),
        ("k2_beta2_tj_univ", Fraction(12), Fraction(971, 100), Fraction(0), "tj_univ", 150),
        ("k2_bes_pb_zshift", c2["I_bes2_hi"], Fraction(979, 100), Fraction(1, 50), "wh_pb", 150),
        ("k3_sinc_pb_zshift", c2["I_sinc3_hi"], Fraction(1045, 100), Fraction(1, 50), "wh_pb", 150),
        ("k4_bes_pb_zshift", c2["I_bes4_hi"], Fraction(1105, 100), Fraction(1, 50), "wh_pb", 150),
    ]
    for name, I_hi, C_cand, a_val, mode, nh in specs:
        hs = certify_zshift_bound(I_hi, C_cand, a_val, mode, N_half=nh)
        c3[name] = {"C_cert": str(C_cand), "a": str(a_val), "h_star_lo": hs}
        print(f"[CERT 3 PASS] {name:22s}: C <= {C_cand} (h*_lo = {hs} >= 2)", flush=True)

    c4 = certify_root_of_unity(Fraction(c2["cos_pi_7_hi"]))
    print("[CERT 4+5 PASS] Exact-Q 3D/4D BnB avoidance & Udisc_3 / uniform all-q:", c4, flush=True)

    manifest = {
        "script_sha256": script_sha,
        "ast_audit": "PASS (0 float literals, 0 float() calls, 0 banned imports)",
        "cert1_beta2_hellinger": c1,
        "cert2_constants": {k: str(v) for k, v in c2.items()},
        "cert3_euclidean_komlos": c3,
        "cert4_bnb_and_root_of_unity": c4,
    }
    out_path = os.path.join(os.path.dirname(script_path), "cert_manifest.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(manifest, fh, indent=2, sort_keys=True)
    print(f"\nALL ZERO-FLOAT CERTIFICATES (INCL. 3D/4D BnB) PASSED! Manifest saved to {out_path}", flush=True)


if __name__ == "__main__":
    main()
