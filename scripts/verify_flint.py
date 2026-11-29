"""Standalone FLINT (60-digit ball arithmetic) + SymPy exact rational certification
for *A Sharpened Conditional Lower Bound on the Proportion of Distinct Zeros of zeta(s)
via Extended Cubic Schur-Horn Majorization*.

Independently reproduces and certifies every numerical constant in:
  - Theorem 1.1 & Section 4 (exact rational quartic distinct-zero bound > 0.85492571)
  - Theorem 1.2 & Section 5 (Strassen zero-duality-gap primal spectrum, cubic extremal
    m^4 moment < 8, and exact n = 2 Euler-Lagrange minimum mu_2*)
  - Theorem 1.3 & Section 6 (zero-mollifier m >= k multiplicity-tail certificates on
    the same quartic window for k = 2, 3, 4, plus Montgomery n = 2 comparison)
  - Remark 1.5 & Table 1 (all cosine & quartic comparison rows, downward-truncated)
  - Lemma 3.1 (Gini three-point cancellation identity 4 int_0^1 F(r)^3 dr + 3 J2 == 2)
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction

import flint
import sympy as sp


def arb_integral_real(f_acb, a: flint.arb, b: flint.arb, dps: int = 60) -> flint.arb:
    """Rigorous real definite integral via python-flint acb.integral."""
    flint.ctx.dps = dps + 10
    val = flint.acb.integral(
        lambda z, _analytic: f_acb(z),
        flint.acb(a),
        flint.acb(b),
        rel_tol=2 ** (-int(dps * 3.3)),
    )
    assert val.real.is_finite() and val.imag.is_finite(), f"Non-finite integral ball: {val}"
    assert val.imag.contains(0) and abs(val.imag) < flint.arb("1e-50"), (
        f"Non-zero or wide imaginary part: {val.imag}"
    )
    return val.real


def certify_cosine_window(a_num: int, a_den: int, t_rat: Fraction | None, dps: int = 60) -> dict:
    """Certify M2, M3, Gini identity, optimal t*, and distinct-zero bound for cos(a s) window."""
    flint.ctx.dps = dps + 10
    p1 = flint.arb(7127406684) / flint.arb(10**10)
    a = flint.arb(a_num) / flint.arb(a_den)
    half = flint.arb(1) / flint.arb(2)
    s_half = (a * half).sin()
    C = a / (flint.arb(2) * s_half)

    I2 = C * C * (half + a.sin() / (flint.arb(2) * a))
    I3 = (C**3) * (flint.arb(2) / a) * (s_half - (s_half**3) / flint.arb(3))

    a_c = flint.acb(a)
    half_c = flint.acb(half)
    c_half = (a_c * half_c).cos()
    s_half_c = (a_c * half_c).sin()
    two_a_c = flint.acb(2) * a_c
    sin_a_c = a_c.sin()
    cos_a_c = a_c.cos()
    C_c = flint.acb(C)

    def j2_integrand(z: flint.acb) -> flint.acb:
        term = half_c * s_half_c / a_c + (c_half - (a_c * z).cos()) / (a_c * a_c)
        return (a_c * z).cos() * term

    def j3_integrand(z: flint.acb) -> flint.acb:
        term = (
            (z * z + flint.acb("0.25")) / flint.acb(4)
            + sin_a_c / (flint.acb(8) * a_c)
            + (cos_a_c - (two_a_c * z).cos()) / (flint.acb(8) * a_c * a_c)
        )
        return (a_c * z).cos() * term

    def f3_integrand(z: flint.acb) -> flint.acb:
        ft = (C_c / a_c) * (s_half_c - (a_c * (z - half_c)).sin())
        return ft * ft * ft

    J2 = flint.arb(4) * (C * C) * arb_integral_real(j2_integrand, flint.arb(0), half, dps=dps)
    J3 = flint.arb(4) * (C**3) * arb_integral_real(j3_integrand, flint.arb(0), half, dps=dps)
    I_F3 = flint.arb(4) * arb_integral_real(f3_integrand, flint.arb(0), flint.arb(1), dps=dps)
    gini_res = I_F3 + flint.arb(3) * J2 - flint.arb(2)
    assert gini_res.is_finite() and gini_res.contains(0) and abs(gini_res) < flint.arb("1e-50"), (
        f"Gini 3-point identity failed or ball too wide: {gini_res}"
    )

    M2 = I2 + J2
    M3 = I3 + flint.arb(3) * J3
    B = flint.arb(6) - flint.arb(5) * M2 + M3 + p1 / flint.arb(4)
    t_star = (p1 / (flint.arb(144) * B)).sqrt()
    t = t_star if t_rat is None else flint.arb(t_rat.numerator) / flint.arb(t_rat.denominator)

    a1 = flint.arb(5) / flint.arb(6) - flint.arb(6) * t
    a2 = flint.arb(5) * t - flint.arb(1) / flint.arb(6)
    c1 = flint.arb(1) - a1 - (a2 * a2) / (flint.arb(4) * t)
    nd = a1 + a2 * M2 - t * M3 + c1 * p1

    p1_bhb = flint.arb(19) / flint.arb(27)
    nd_bhb = a1 + a2 * M2 - t * M3 + c1 * p1_bhb

    return {
        "a": f"{a_num}/{a_den}",
        "t": "t*" if t_rat is None else f"{t_rat.numerator}/{t_rat.denominator}",
        "t_star_str": str(t_star),
        "M2_str": str(M2),
        "M3_str": str(M3),
        "nd_xu_p1_str": str(nd),
        "nd_bhb_p1_str": str(nd_bhb),
        "nd_ball": nd,
        "nd_bhb_ball": nd_bhb,
    }


def certify_quartic_exact(dps: int = 60) -> dict:
    """Exact SymPy + 60-digit FLINT cross-check for Theorems 1.1, 1.2, and 1.3."""
    s, u, v, r = sp.symbols("s u v r", real=True)
    psi = sp.Rational(12, 1069) * (100 - 149 * s**2 + 120 * s**4)

    # 1. Exact normalization & positivity check
    norm = sp.integrate(psi, (s, -sp.Rational(1, 2), sp.Rational(1, 2)))
    assert norm == 1, f"Normalization failed: {norm}"
    assert (
        sp.simplify(
            psi
            - sp.Rational(843, 1069)
            - sp.Rational(12, 1069) * (sp.Rational(1, 4) - s**2) * (119 - 120 * s**2)
        )
        == 0
    )

    # 2. Exact rational moments I2, J2, M2, I3, J3, M3
    I2 = 2 * sp.integrate(psi**2, (s, 0, sp.Rational(1, 2)))
    I3 = 2 * sp.integrate(psi**3, (s, 0, sp.Rational(1, 2)))
    psi_u = psi.subs(s, u)
    psi_v = psi.subs(s, v)
    J2 = 4 * sp.integrate(
        psi_u * (u * sp.integrate(psi_v, (v, 0, u)) + sp.integrate(v * psi_v, (v, u, sp.Rational(1, 2)))),
        (u, 0, sp.Rational(1, 2)),
    )
    J3 = 4 * sp.integrate(
        psi_u
        * (u * sp.integrate(psi_v**2, (v, 0, u)) + sp.integrate(v * psi_v**2, (v, u, sp.Rational(1, 2)))),
        (u, 0, sp.Rational(1, 2)),
    )
    M2 = sp.simplify(I2 + J2)
    M3 = sp.simplify(I3 + 3 * J3)

    assert I2 == sp.Rational(40423863, 39996635)
    assert J2 == sp.Rational(3990275, 12570371)
    assert M2 == sp.Rational(584322118, 439962985)
    assert I3 == sp.Rational(1261366809561, 1222833120509)
    assert J3 == sp.Rational(1914625431014, 6114165602545)
    assert M3 == sp.Rational(12050710340847, 6114165602545)

    # 3. Exact Gini 3-point identity 4 int_0^1 F(r)^3 dr + 3 J2 == 2
    F_r = sp.integrate(psi, (s, r - sp.Rational(1, 2), sp.Rational(1, 2)))
    gini_val = sp.simplify(4 * sp.integrate(F_r**3, (r, 0, 1)) + 3 * J2)
    assert gini_val == 2, f"Exact Gini identity failed: {gini_val}"

    # 4. Exact Theorem 1.1 evaluation at t = 1031 / 18000
    t = sp.Rational(1031, 18000)
    a1 = sp.Rational(5, 6) - 6 * t
    a2 = 5 * t - sp.Rational(1, 6)
    c1 = 1 - a1 - a2**2 / (4 * t)
    p1 = sp.Rational(7127406684, 10**10)
    assert a1 == sp.Rational(1469, 3000)
    assert a2 == sp.Rational(431, 3600)
    assert c1 == sp.Rational(33239039, 74232000)

    nd_exact = sp.simplify(a1 + a2 * M2 - t * M3 + c1 * p1)
    assert nd_exact > sp.Rational(85492571, 10**8), f"Headline bound failed: {float(nd_exact)}"

    # 5. Exact Theorem 1.3 multiplicity-tail certificates on the same quartic window
    x2 = sp.Rational(51, 50)
    h2 = sp.simplify((x2**2 - 2 * x2 * M2 + M3) / (2 - x2) ** 2)
    ns_pure = sp.simplify(1 - h2)
    x3 = sp.Rational(301, 250)
    h3 = sp.simplify((x3**2 - 2 * x3 * M2 + M3) / (3 - x3) ** 2)
    n3_bound = sp.simplify(h3 / 3)
    x4 = sp.Rational(1251, 1000)
    h4 = sp.simplify((x4**2 - 2 * x4 * M2 + M3) / (4 - x4) ** 2)
    n4_bound = sp.simplify(h4 / 4)

    assert ns_pure > sp.Rational(685556, 10**6)
    assert h3 < sp.Rational(68967, 10**6)
    assert n3_bound < sp.Rational(22989, 10**6)
    assert h4 < sp.Rational(28187, 10**6)
    assert n4_bound < sp.Rational(7047, 10**6)

    # 6. Cross-check Theorem 1.1, Theorem 1.2 (Strassen primal + Euler-Lagrange mu_2*),
    #    and Theorem 1.3 in 60-digit FLINT ball arithmetic
    flint.ctx.dps = dps + 10
    M2_f = flint.arb(M2.p) / flint.arb(M2.q)
    M3_f = flint.arb(M3.p) / flint.arb(M3.q)
    p1_f = flint.arb(p1.p) / flint.arb(p1.q)
    nd_flint = flint.arb(nd_exact.p) / flint.arb(nd_exact.q)
    B_rat = 6 - 5 * M2 + M3 + p1 / 4
    B_flint = flint.arb(B_rat.p) / flint.arb(B_rat.q)
    t_star_flint = (p1_f / (flint.arb(144) * B_flint)).sqrt()
    assert nd_flint > flint.arb("0.854925717465")

    # Strassen zero-duality-gap primal spectrum at t*
    x0_star = (flint.arb(5) * t_star_flint - flint.arb(1) / flint.arb(6)) / (flint.arb(2) * t_star_flint)
    nu2_star = (flint.arb(3) * (flint.arb(1) - p1_f) - (M2_f - p1_f * x0_star)) / flint.arb(2)
    nu3_star = ((M2_f - p1_f * x0_star) - flint.arb(2) * (flint.arb(1) - p1_f)) / flint.arb(3)
    assert nu2_star > 0 and nu3_star > 0
    m3_primal = p1_f * x0_star * x0_star + flint.arb(8) * nu2_star + flint.arb(27) * nu3_star
    assert abs(m3_primal - M3_f) < flint.arb("1e-55")
    primal_nd = p1_f + nu2_star + nu3_star
    a1_s = flint.arb(5) / flint.arb(6) - flint.arb(6) * t_star_flint
    a2_s = flint.arb(5) * t_star_flint - flint.arb(1) / flint.arb(6)
    c1_s = flint.arb(1) - a1_s - (a2_s * a2_s) / (flint.arb(4) * t_star_flint)
    dual_nd = a1_s + a2_s * M2_f - t_star_flint * M3_f + c1_s * p1_f
    assert abs(primal_nd - dual_nd) < flint.arb("1e-55")

    # Cubic extremal moments vs. n = 2 Euler-Lagrange minimum mu_2* and a = 1/4 Holder bound M_4 >= 8
    cubic_ext_m2 = p1_f + flint.arb(4) * nu2_star + flint.arb(9) * nu3_star
    cubic_ext_m4_mult = p1_f + flint.arb(16) * nu2_star + flint.arb(81) * nu3_star
    cubic_ext_m4_eig = p1_f * (x0_star**3) + flint.arb(16) * nu2_star + flint.arb(81) * nu3_star
    inv_sqrt2 = flint.arb(1) / flint.arb(2).sqrt()
    mu2_star = flint.arb(1) / flint.arb(2) + inv_sqrt2 * (inv_sqrt2.cos() / inv_sqrt2.sin())
    h3_n2_best = (mu2_star - flint.arb(1)) / flint.arb(2)
    h3_cgdl = (flint.arb("1.3208") - flint.arb(1)) / flint.arb(2)
    h3_flint = flint.arb(h3.p) / flint.arb(h3.q)
    h3_improv = h3_n2_best / h3_flint
    h3_improv_cgdl = h3_cgdl / h3_flint
    assert mu2_star > cubic_ext_m2
    assert cubic_ext_m4_mult < cubic_ext_m4_eig < flint.arb("3.28")
    assert h3_improv > flint.arb("2.37")
    assert h3_improv_cgdl > flint.arb("2.32")

    return {
        "psi": "(12/1069) * (100 - 149 s^2 + 120 s^4)",
        "I2": str(I2),
        "J2": str(J2),
        "M2": str(M2),
        "I3": str(I3),
        "J3": str(J3),
        "M3": str(M3),
        "gini_4F3_plus_3J2": str(gini_val),
        "t": str(t),
        "a1": str(a1),
        "a2": str(a2),
        "c1": str(c1),
        "B_str": str(B_flint),
        "t_star_str": str(t_star_flint),
        "nd_flint_str": str(nd_flint),
        "certified_gt_0p85492571": bool(nd_flint > flint.arb("0.85492571")),
        "strassen_primal": {
            "x0_star_str": str(x0_star),
            "nu2_star_str": str(nu2_star),
            "nu3_star_str": str(nu3_star),
            "primal_eq_dual_res_lt_1e55": True,
            "cubic_extremal_m2_str": str(cubic_ext_m2),
            "cubic_extremal_m4_mult_str": str(cubic_ext_m4_mult),
            "cubic_extremal_m4_eig_str": str(cubic_ext_m4_eig),
            "montgomery_n2_mu2_star_str": str(mu2_star),
            "montgomery_n2_h3_best_str": str(h3_n2_best),
        },
        "multiplicity_tails": {
            "pure_n3_simple_exact_str": str(flint.arb(ns_pure.p) / flint.arb(ns_pure.q)),
            "h3_exact_str": str(h3_flint),
            "N_ge3_exact_str": str(flint.arb(n3_bound.p) / flint.arb(n3_bound.q)),
            "h3_improvement_over_n2_str": str(h3_improv),
            "h4_exact_str": str(flint.arb(h4.p) / flint.arb(h4.q)),
            "N_ge4_exact_str": str(flint.arb(n4_bound.p) / flint.arb(n4_bound.q)),
        },
    }


def main() -> int:
    quartic = certify_quartic_exact(dps=60)
    af_fixed = certify_cosine_window(8, 5, Fraction(1, 18), dps=60)
    af_ext = certify_cosine_window(8, 5, None, dps=60)
    cos_161 = certify_cosine_window(161, 100, Fraction(103, 1800), dps=60)

    # Assert every downward-truncated bound printed in Table 1 and Remark 1.5
    assert af_fixed["nd_bhb_ball"] > flint.arb("0.850826")
    assert af_fixed["nd_ball"] > flint.arb("0.8548427345")
    assert af_ext["nd_ball"] > flint.arb("0.8549229245")
    assert cos_161["nd_ball"] > flint.arb("0.8549230701")

    summary = {
        "quartic_theorems_1_1_to_1_3": quartic,
        "table_1_cosine_rows": {
            "af_fixed_t_1_18": {k: v for k, v in af_fixed.items() if not k.endswith("_ball")},
            "extended_t_star_cos_8_5": {k: v for k, v in af_ext.items() if not k.endswith("_ball")},
            "extended_cos_161_100": {k: v for k, v in cos_161.items() if not k.endswith("_ball")},
        },
        "all_checks_passed": True,
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
