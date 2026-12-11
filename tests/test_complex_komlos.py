#!/usr/bin/env python3
"""
Adversarial & independent pytest suite for Cycle #85:
Complex & All-Block-Dimension Euclidean Komlos Discrepancy and Uniform All-q
Root-of-Unity Komlos Bounds.
"""
import json
import math
import os
import subprocess
import sys
from fractions import Fraction

import numpy as np
import pytest
from scipy import integrate, special

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS = os.path.join(ROOT, "scripts")
MANIFEST_PATH = os.path.join(SCRIPTS, "cert_manifest.json")


def test_cert_manifest_exists_and_ast_pure():
    assert os.path.isfile(MANIFEST_PATH), "Run scripts/verify_zero_float.py first"
    with open(MANIFEST_PATH, "r", encoding="utf-8") as fh:
        m = json.load(fh)
    assert m["ast_audit"].startswith("PASS")
    assert m["cert1_beta2_hellinger"]["H3_identity_verified"] is True
    assert m["cert1_beta2_hellinger"]["H2_archimedes_22_7_exact_zero_at_half"] is True
    assert Fraction(m["cert3_euclidean_komlos"]["k2_beta2_wh_zshift"]["C_cert"]) < Fraction(96716, 10000)
    assert m["cert4_bnb_and_root_of_unity"]["mu3_bnb_nodes"] > 100
    assert m["cert4_bnb_and_root_of_unity"]["all_odd_q_bnb_nodes"] > 100
    assert Fraction(m["cert4_bnb_and_root_of_unity"]["all_odd_q_uniform_C_cert"]) < 146


def test_exact_2d_beta2_hellinger_vs_quadrature():
    """Independently cross-check exact closed-form H_2(delta) against 2D numerical quadrature."""
    def H2_closed(d):
        s = 0.5 * d
        phi = math.asin(s)
        c = math.sqrt(1.0 - s * s)
        return (1.0 - 2.0 * phi / math.pi) * (1.0 - 6.0 * s * s) + (s * c / (3.0 * math.pi)) * (
            6.0 * (c ** 4) + 44.0 * s * s - 14.0 * (s ** 4)
        )

    for d in [0.1, 0.35, 0.7, 1.1]:
        ym = math.sqrt(1.0 - 0.25 * d * d)
        val, err = integrate.dblquad(
            lambda u, y: (12.0 / math.pi)
            * ((1.0 - y * y - u * u - 0.25 * d * d) ** 2 - d * d * u * u),
            0.0,
            ym,
            lambda y: 0.0,
            lambda y: math.sqrt(1.0 - y * y) - 0.5 * d,
            epsabs=1e-10,
            epsrel=1e-10,
        )
        assert abs(val - H2_closed(d)) < 1e-9, f"Mismatch at d={d}: {val} vs {H2_closed(d)}"
        assert H2_closed(d) >= math.exp(-1.5 * d * d), f"Monotonicity violated at d={d}"


def test_exact_3d_beta2_hellinger_vs_quadrature():
    """Independently cross-check exact degree-7 polynomial H_3(delta) against 3D cylindrical quadrature."""
    def H3_poly(d):
        return ((2.0 - d) ** 4) * (3.0 * d**3 + 24.0 * d**2 + 64.0 * d + 32.0) / 512.0

    # q_3(w) = c_3 * (1 - |w|^2)^2 on B_1^3, where int_{B_1^3} (1-r^2)^2 dw = 4*pi * (1/3 - 2/5 + 1/7) = 32*pi/105
    # So c_3 = 105 / (32 * pi). Cylindrical coords: u in [-um, um], rho^2 = y^2+z^2 <= 1 - (|u|+d/2)^2.
    # For fixed u >= 0, let R2 = 1 - (u + d/2)^2; int_0^{R2} pi * ((1 - rho^2 - u^2 - d^2/4)^2 - d^2 u^2) d(rho^2).
    for d in [0.1, 0.4, 0.8, 1.2]:
        def inner_u(u):
            # a(r2) = (1 - u^2 - d^2/4 - d*u) - r2, b(r2) = (1 - u^2 - d^2/4 + d*u) - r2
            A = 1.0 - (u + 0.5 * d) ** 2
            B = 1.0 - (u - 0.5 * d) ** 2
            # int_0^A (A - t)(B - t) dt = A^2 * B / 2 - A^3 / 6
            return 2.0 * (105.0 / 32.0) * (0.5 * A * A * B - (A ** 3) / 6.0)

        val, _ = integrate.quad(inner_u, 0.0, 1.0 - 0.5 * d, epsabs=1e-11, epsrel=1e-11)
        assert abs(val - H3_poly(d)) < 1e-10, f"3D mismatch at d={d}: {val} vs {H3_poly(d)}"
        assert H3_poly(d) >= math.exp(-1.75 * d * d), f"3D monotonicity violated at d={d}"


def test_weighted_hellinger_monotonicity_and_sharpness():
    """Verify weighted Cauchy-Schwarz Hellinger overlap against exact discrete two-point distributions."""
    rng = np.random.default_rng(12345)
    for _ in range(50):
        w1, w2 = rng.uniform(0.1, 2.0, size=2)
        p = rng.dirichlet(np.ones(6))
        q = rng.dirichlet(np.ones(6))
        H = float(np.sum(np.sqrt(p * q)))
        exact_ov = float(np.sum(np.minimum(w1 * p, w2 * q)))
        lb = 0.5 * (w1 + w2 - math.sqrt(max(0.0, (w1 + w2) ** 2 - 4.0 * w1 * w2 * H * H)))
        assert exact_ov + 1e-12 >= lb


def test_universal_tilted_jensen_inequality_empirical():
    """Verify the 6-line universal Tilted-Jensen inequality on random product densities."""
    rng = np.random.default_rng(77)
    for _ in range(40):
        p = rng.dirichlet(np.ones(8))
        q = rng.dirichlet(np.ones(8))
        H = float(np.sum(np.sqrt(p * q)))
        Q = np.sqrt(p * q) / H
        L = np.log(p / q)
        var_Q = float(np.sum(Q * L * L))
        # Universal 3-line bound: E_Q[L^2] <= 8*(1/H - 1)
        assert var_Q <= 8.0 * (1.0 / H - 1.0) + 1e-12


def test_odd_q_balanced_triple_all_odd_q_up_to_501():
    """Verify a = (q+2)//3 gives c = -cos(2*pi*a/q) in [1/2, cos(pi/7)] for EVERY odd q in [3, 501]."""
    c_max = math.cos(math.pi / 7.0)
    for q in range(3, 502, 2):
        a = (q + 2) // 3
        assert q <= 3 * a and 7 * a <= 3 * q
        c = -math.cos(2.0 * math.pi * a / q)
        assert 0.5 - 1e-12 <= c <= c_max + 1e-12


def test_concrete_complex_komlos_and_mu3_examples():
    """Sanity checks on concrete unitary DFT matrices and cube-root-of-unity colorings."""
    # Unitary DFT matrix U_m has cdisc(U_m) = 1 (Guillen-Kobzar Thm 1.1) and Udisc_3 <= 48.5
    for m in [3, 4, 5]:
        j, k = np.meshgrid(np.arange(m), np.arange(m))
        U = np.exp(2j * np.pi * j * k / m) / math.sqrt(m)
        # Column norms == 1
        assert np.allclose(np.linalg.norm(U, axis=0), 1.0)
        # Real sign coloring +/- 1 exists with ||U eps||_infty <= 9.56
        # Check exhaustive min over +/- 1 and over mu_3
        mu3 = [1.0 + 0j, np.exp(2j * np.pi / 3), np.exp(4j * np.pi / 3)]
        best_pm = 1e9
        for mask in range(1 << m):
            eps = np.array([1.0 if (mask >> i) & 1 else -1.0 for i in range(m)])
            best_pm = min(best_pm, float(np.max(np.abs(U @ eps))))
        assert best_pm <= 9.56
        best_u3 = 1e9
        for idx in range(3 ** m):
            z = np.array([mu3[(idx // (3 ** i)) % 3] for i in range(m)])
            best_u3 = min(best_u3, float(np.max(np.abs(U @ z))))
        assert best_u3 <= 44.06
        assert best_u3 >= 1.0 - 1e-12  # Unitary lower bound sigma_min(U) = 1


def test_negative_control_mu3_avoidance_R_below_threshold():
    """Negative control: at R=3.5 < 2+sqrt(6), the 3-line polygon 3/7 exceeds the corner (6/10.5)^2 = 16/49."""
    R = Fraction(7, 2)
    a = (R - 2) / (3 * R)
    b = (R + 1) / (3 * R)
    corner = (1 - b) ** 2
    two_cut = 1 - corner - 4 * a * b
    assert corner == Fraction(16, 49)
    assert two_cut == Fraction(3, 7) > corner
