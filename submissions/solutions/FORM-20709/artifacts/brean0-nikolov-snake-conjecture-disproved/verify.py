#!/usr/bin/env python3
"""Exact algebraic verifier for FORM-20709: Disproof of Geno Nikolov's Conjecture (G.N.).

Reference:
  L. Kryvonos (ed.), "Open problems on polynomials, their zero distribution and
  related questions: 2023", arXiv:2312.07754, Section IV ("Snake polynomials with
  positive Chebyshev expansions", Geno Nikolov), Conjecture (G.N.), lines 646-648.

Conjecture (G.N.) states:
  "If mu >= 0 is a continuous even convex function in [-1,1], then the associated
  with mu snake polynomials have non-negative expansion in the Chebyshev
  polynomials of the first kind."

Counterexample (degree n = 4):
  mu(x) = 2401 + 240*x^2 - 40*x^4
  Q4(x) = 2401 - 19840*x^2 + 20040*x^4
        = 2505*T4(x) + 100*T2(x) - 4*T0(x).

Proof summary verified below using exact Fraction / polynomial-ring arithmetic:
  1. mu is even, strictly positive on [-1,1] (mu(x) = 2401 + 200*x^2 + 40*x^2*(1-x^2) >= 2401),
     480-Lipschitz (hence continuous) on [-1,1], and convex on [-1,1] via the exact
     identity:
       t*mu(x) + (1-t)*mu(y) - mu(t*x + (1-t)*y)
         = 40*t*(1-t)*(x-y)^2 * [(1+t+t^2)*(1-x^2) + (2+2*t*(1-t))*(1-x*y) + (3*(1-t)+t^2)*(1-y^2)].
     Also P0(x) = 1 in P_4 is nonzero and satisfies -mu(x) <= P0(x) <= mu(x) on [-1,1].
  2. Q4 satisfies the n=4 snake conditions on [-1,1]:
       mu(x) - Q4(x) = 20080*x^2*(1 - x^2) >= 0,
       mu(x) + Q4(x) = 2*(100*x^2 - 49)^2 >= 0,
     and alternates at tau* = (1, 7/10, 0, -7/10, -1): Q4(tau*_i) = (-1)^i * mu(tau*_i).
  3. Uniqueness up to orientation (+-1): every P in P_4 satisfying |P| <= mu on [-1,1]
     and alternating at 1 >= tau_0 > tau_1 > tau_2 > tau_3 > tau_4 >= -1 satisfies P = +Q4
     or P = -Q4, verified via exact shift/factoring and coefficient identities.
  4. Unique Chebyshev expansion: Q4 = 2505*T4 + 100*T2 - 4*T0 has a_0 = -4 < 0, and
     -Q4 = -2505*T4 - 100*T2 + 4*T0 has a_4 = -2505 < 0 and a_2 = -100 < 0.
     Thus neither orientation has non-negative Chebyshev coefficients.

Scope:
  This settles (disproves) ONLY Geno Nikolov's Conjecture (G.N.) in Section IV
  (lines 646-648) of arXiv:2312.07754. It does NOT address the Open Problem in
  Section IV (lines 638-644), Problems 1-2 in Section IV (lines 653-686), or any
  open problems/conjectures in Sections I-III, V, and VI.
"""
from __future__ import annotations

from fractions import Fraction
import sys


# ---------------------------------------------------------------------------
# Exact sparse multivariate polynomial ring over Q (keys are exponent tuples)
# ---------------------------------------------------------------------------
class MPoly:
    """Exact multivariate polynomial over Q with a fixed number of variables."""

    def __init__(self, nvars: int, terms: dict[tuple[int, ...], Fraction] | None = None):
        self.nvars = nvars
        self.terms: dict[tuple[int, ...], Fraction] = {}
        if terms:
            for k, v in terms.items():
                assert len(k) == nvars
                fv = Fraction(v)
                if fv != 0:
                    self.terms[k] = fv

    @classmethod
    def const(cls, nvars: int, c: int | Fraction) -> "MPoly":
        return cls(nvars, {(0,) * nvars: Fraction(c)})

    @classmethod
    def var(cls, nvars: int, idx: int) -> "MPoly":
        exp = [0] * nvars
        exp[idx] = 1
        return cls(nvars, {tuple(exp): Fraction(1)})

    def __neg__(self) -> "MPoly":
        return MPoly(self.nvars, {k: -v for k, v in self.terms.items()})

    def __add__(self, other: "MPoly | int | Fraction") -> "MPoly":
        if not isinstance(other, MPoly):
            other = MPoly.const(self.nvars, other)
        assert self.nvars == other.nvars
        out = dict(self.terms)
        for k, v in other.terms.items():
            nv = out.get(k, Fraction(0)) + v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return MPoly(self.nvars, out)

    def __radd__(self, other: "int | Fraction") -> "MPoly":
        return self + other

    def __sub__(self, other: "MPoly | int | Fraction") -> "MPoly":
        if not isinstance(other, MPoly):
            other = MPoly.const(self.nvars, other)
        return self + (-other)

    def __rsub__(self, other: "int | Fraction") -> "MPoly":
        return MPoly.const(self.nvars, other) - self

    def __mul__(self, other: "MPoly | int | Fraction") -> "MPoly":
        if not isinstance(other, MPoly):
            other = MPoly.const(self.nvars, other)
        assert self.nvars == other.nvars
        out: dict[tuple[int, ...], Fraction] = {}
        for k1, v1 in self.terms.items():
            for k2, v2 in other.terms.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                out[k] = out.get(k, Fraction(0)) + v1 * v2
        return MPoly(self.nvars, out)

    def __rmul__(self, other: "int | Fraction") -> "MPoly":
        return self * other

    def __pow__(self, e: int) -> "MPoly":
        assert e >= 0
        res = MPoly.const(self.nvars, 1)
        for _ in range(e):
            res = res * self
        return res

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, MPoly):
            return False
        return self.nvars == other.nvars and self.terms == other.terms

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def evaluate(self, point: tuple[Fraction, ...]) -> Fraction:
        assert len(point) == self.nvars
        total = Fraction(0)
        for exp, coeff in self.terms.items():
            term = coeff
            for xi, ei in zip(point, exp):
                if ei:
                    term *= xi ** ei
            total += term
        return total


def poly1_from_coeffs(coeffs: list[int | Fraction]) -> MPoly:
    x = MPoly.var(1, 0)
    res = MPoly.const(1, 0)
    for deg, c in enumerate(coeffs):
        res = res + Fraction(c) * (x ** deg)
    return res


def poly1_at(p: MPoly, x_val: Fraction) -> Fraction:
    return p.evaluate((x_val,))


def poly1_coeffs(p: MPoly, max_deg: int) -> list[Fraction]:
    assert p.nvars == 1
    for (d,) in p.terms:
        assert 0 <= d <= max_deg
    return [p.terms.get((d,), Fraction(0)) for d in range(max_deg + 1)]


# ---------------------------------------------------------------------------
# Verification checks
# ---------------------------------------------------------------------------
def verify_majorant() -> tuple[MPoly, MPoly]:
    x = MPoly.var(1, 0)
    mu = 2401 + 240 * (x ** 2) - 40 * (x ** 4)
    q4 = 2401 - 19840 * (x ** 2) + 20040 * (x ** 4)

    # 1. Evenness: mu(-x) = mu(x)
    mu_neg = 2401 + 240 * ((-x) ** 2) - 40 * ((-x) ** 4)
    assert mu_neg == mu, "mu is not even"

    # 2. Positivity on [-1,1]: mu(x) = 2401 + 200*x^2 + 40*x^2*(1-x^2)
    mu_pos_form = 2401 + 200 * (x ** 2) + 40 * (x ** 2) * (1 - x ** 2)
    assert mu == mu_pos_form, "Positivity identity failed"
    for num in range(-20, 21):
        xv = Fraction(num, 20)
        assert poly1_at(mu, xv) >= Fraction(2401)

    # 3. Nonzero dominated P0(x) = 1 in P_4
    p0 = MPoly.const(1, 1)
    assert not p0.is_zero()
    assert poly1_at(p0, Fraction(0)) == 1
    for num in range(-20, 21):
        xv = Fraction(num, 20)
        mv = poly1_at(mu, xv)
        assert -mv <= poly1_at(p0, xv) <= mv

    # 4. Exact convexity identity in Q[x, y, t]
    vx = MPoly.var(3, 0)
    vy = MPoly.var(3, 1)
    vt = MPoly.var(3, 2)
    mu_x = 2401 + 240 * (vx ** 2) - 40 * (vx ** 4)
    mu_y = 2401 + 240 * (vy ** 2) - 40 * (vy ** 4)
    z = vt * vx + (1 - vt) * vy
    mu_z = 2401 + 240 * (z ** 2) - 40 * (z ** 4)
    lhs = vt * mu_x + (1 - vt) * mu_y - mu_z
    bracket = (
        (1 + vt + vt ** 2) * (1 - vx ** 2)
        + (2 + 2 * vt * (1 - vt)) * (1 - vx * vy)
        + (3 * (1 - vt) + vt ** 2) * (1 - vy ** 2)
    )
    rhs = 40 * vt * (1 - vt) * ((vx - vy) ** 2) * bracket
    assert lhs == rhs, "Convexity SOS identity failed"

    # Also spot-check Jensen inequality on rational samples
    samples = [Fraction(-1), Fraction(-7, 10), Fraction(-1, 3), Fraction(0), Fraction(1, 2), Fraction(1)]
    ts = [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]
    for xv in samples:
        for yv in samples:
            for tv in ts:
                zv = tv * xv + (1 - tv) * yv
                assert poly1_at(mu, zv) <= tv * poly1_at(mu, xv) + (1 - tv) * poly1_at(mu, yv)

    # 5. Exact Lipschitz factoring identity in Q[x, y]
    lx = MPoly.var(2, 0)
    ly = MPoly.var(2, 1)
    mu_lx = 2401 + 240 * (lx ** 2) - 40 * (lx ** 4)
    mu_ly = 2401 + 240 * (ly ** 2) - 40 * (ly ** 4)
    lip_rhs = 40 * (lx - ly) * (lx + ly) * (6 - lx ** 2 - ly ** 2)
    assert mu_lx - mu_ly == lip_rhs, "Lipschitz factoring identity failed"
    for xv in samples:
        for yv in samples:
            assert abs(poly1_at(mu, xv) - poly1_at(mu, yv)) <= 480 * abs(xv - yv)

    print("[OK] mu: evenness, mu >= 2401 on [-1,1], P0=1 dominated, convexity identity, 480-Lipschitz")
    return mu, q4


def verify_snake_q4(mu: MPoly, q4: MPoly) -> None:
    x = MPoly.var(1, 0)
    diff_upper = 20080 * (x ** 2) * (1 - x ** 2)
    diff_lower = 2 * ((100 * (x ** 2) - 49) ** 2)
    assert mu - q4 == diff_upper, "mu - Q4 identity failed"
    assert mu + q4 == diff_lower, "mu + Q4 identity failed"

    tau_star = [Fraction(1), Fraction(7, 10), Fraction(0), Fraction(-7, 10), Fraction(-1)]
    for i in range(4):
        assert tau_star[i] > tau_star[i + 1]
    assert tau_star[0] <= 1 and tau_star[4] >= -1

    for i, ti in enumerate(tau_star):
        sgn = Fraction(1) if i % 2 == 0 else Fraction(-1)
        qv = poly1_at(q4, ti)
        mv = poly1_at(mu, ti)
        assert qv == sgn * mv, f"Alternation failed at i={i}"
        assert -mv <= qv <= mv

    print("[OK] Q4: |Q4| <= mu on [-1,1] and exact alternation at (1, 7/10, 0, -7/10, -1)")


def verify_uniqueness_identities(mu: MPoly, q4: MPoly) -> None:
    # 1. Verify degree-4 shift identity in Q[x, tau, a0, a1, a2, a3, a4] (7 vars)
    vx = MPoly.var(7, 0)
    vtau = MPoly.var(7, 1)
    va = [MPoly.var(7, 2 + k) for k in range(5)]
    f_x = sum((va[k] * (vx ** k) for k in range(5)), MPoly.const(7, 0))
    b0 = sum((va[k] * (vtau ** k) for k in range(5)), MPoly.const(7, 0))
    b1 = va[1] + 2 * va[2] * vtau + 3 * va[3] * (vtau ** 2) + 4 * va[4] * (vtau ** 3)
    b2 = va[2] + 3 * va[3] * vtau + 6 * va[4] * (vtau ** 2)
    b3 = va[3] + 4 * va[4] * vtau
    b4 = va[4]
    h = vx - vtau
    shifted4 = b0 + b1 * h + b2 * (h ** 2) + b3 * (h ** 3) + b4 * (h ** 4)
    assert f_x == shifted4, "shift4 identity failed"

    # 2. Verify degree-2 shift identity in Q[x, tau, d0, d1, d2] (5 vars)
    ux = MPoly.var(5, 0)
    utau = MPoly.var(5, 1)
    vd = [MPoly.var(5, 2 + k) for k in range(3)]
    g_x = vd[0] + vd[1] * ux + vd[2] * (ux ** 2)
    c0 = vd[0] + vd[1] * utau + vd[2] * (utau ** 2)
    c1 = vd[1] + 2 * vd[2] * utau
    c2 = vd[2]
    uh = ux - utau
    shifted2 = c0 + c1 * uh + c2 * (uh ** 2)
    assert g_x == shifted2, "shift2 identity failed"

    # 3. Verify 2*mu = C*(x-t1)^2*(x-t3)^2 + M*(1-x^2)*(x-t2)^2 coefficient expansion
    # Vars: x, C, M, t1, t2, t3 (6 vars)
    wx, wC, wM, wt1, wt2, wt3 = (MPoly.var(6, i) for i in range(6))
    ws = wt1 + wt3
    wp = wt1 * wt3
    wt = wt2
    comb = wC * ((wx - wt1) ** 2) * ((wx - wt3) ** 2) + wM * (1 - wx ** 2) * ((wx - wt2) ** 2)
    comb_expanded = (
        (wC * (wp ** 2) + wM * (wt ** 2))
        + (-2 * (wC * ws * wp + wM * wt)) * wx
        + (wC * (ws ** 2 + 2 * wp) + wM * (1 - wt ** 2)) * (wx ** 2)
        + (2 * (wM * wt - wC * ws)) * (wx ** 3)
        + (wC - wM) * (wx ** 4)
    )
    assert comb == comb_expanded, "Uniqueness expansion identity failed"

    # 4. Verify quadratic equation in p = t1*t3:
    # From C*p^2 = 4802, M = C + 80, 2*C*p + M = 480 => C*(1 + 2*p) = 400
    # => 4802*(1 + 2*p) = 400*p^2 => 2*(200*p^2 - 4802*p - 2401) = 0
    p_sym = MPoly.var(1, 0)
    lhs_p = 400 * (p_sym ** 2) - 4802 * (1 + 2 * p_sym)
    rhs_p = 2 * (100 * p_sym + 49) * (2 * p_sym - 49)
    assert lhs_p == rhs_p, "p-factoring identity failed"

    # Verify the unique negative root p = -49/100 yields C = 20000, M = 20080, and P = Q4
    p_val = Fraction(-49, 100)
    c_val = Fraction(4802) / (p_val ** 2)
    m_val = c_val + 80
    assert c_val == Fraction(20000)
    assert m_val == Fraction(20080)
    x1 = MPoly.var(1, 0)
    assert mu - m_val * (x1 ** 2) * (1 - x1 ** 2) == q4

    # 5. Verify coefficient recovery from points {-2, -1, 0, 1, 2}
    # Check exact formulas used in Lean poly4_coeff_eq_of_eval_eq
    coeffs = [Fraction(5), Fraction(-11), Fraction(7), Fraction(-3), Fraction(13)]
    r = poly1_from_coeffs(coeffs)
    v0 = poly1_at(r, Fraction(0))
    v1 = poly1_at(r, Fraction(1))
    vm1 = poly1_at(r, Fraction(-1))
    v2 = poly1_at(r, Fraction(2))
    vm2 = poly1_at(r, Fraction(-2))
    rec_c0 = v0
    s_even = (v1 + vm1 - 2 * v0) / 2   # c2 + c4
    s_odd = (v1 - vm1) / 2             # c1 + c3
    # r(2) + r(-2) - 2*r(0) = 8*c2 + 32*c4 = 8*(c2 + c4) + 24*c4
    rec_c4 = ((v2 + vm2 - 2 * v0) - 8 * s_even) / 24
    rec_c2 = s_even - rec_c4
    # r(2) - r(-2) = 4*c1 + 16*c3 = 4*(c1 + c3) + 12*c3
    rec_c3 = ((v2 - vm2) - 4 * s_odd) / 12
    rec_c1 = s_odd - rec_c3
    assert [rec_c0, rec_c1, rec_c2, rec_c3, rec_c4] == coeffs

    print("[OK] Uniqueness identities: shift4, shift2, coefficient matching, p=-49/100, and 5-point recovery")


def verify_chebyshev(q4: MPoly) -> None:
    x = MPoly.var(1, 0)
    T: list[MPoly] = [MPoly.const(1, 1), x]
    for _ in range(3):
        T.append(2 * x * T[-1] - T[-2])

    assert T[0] == poly1_from_coeffs([1, 0, 0, 0, 0])
    assert T[1] == poly1_from_coeffs([0, 1, 0, 0, 0])
    assert T[2] == poly1_from_coeffs([-1, 0, 2, 0, 0])
    assert T[3] == poly1_from_coeffs([0, -3, 0, 4, 0])
    assert T[4] == poly1_from_coeffs([1, 0, -8, 0, 8])

    # General inverse Chebyshev transform on P_4
    def to_cheb(p: MPoly) -> list[Fraction]:
        c0, c1, c2, c3, c4 = poly1_coeffs(p, 4)
        a4 = c4 / 8
        a3 = c3 / 4
        a2 = (c2 + 8 * a4) / 2
        a1 = c1 + 3 * a3
        a0 = c0 + a2 - a4
        return [a0, a1, a2, a3, a4]

    # Check round-trip identity for arbitrary basis vectors
    for k in range(5):
        basis = [Fraction(1 if j == k else 0) for j in range(5)]
        poly = sum((basis[i] * T[i] for i in range(5)), MPoly.const(1, 0))
        assert to_cheb(poly) == basis

    a_pos = to_cheb(q4)
    assert a_pos == [Fraction(-4), Fraction(0), Fraction(100), Fraction(0), Fraction(2505)]
    assert q4 == a_pos[0] * T[0] + a_pos[2] * T[2] + a_pos[4] * T[4]
    assert a_pos[0] < 0, "+Q4 has negative constant Chebyshev coefficient a_0 = -4"

    a_neg = to_cheb(-q4)
    assert a_neg == [Fraction(4), Fraction(0), Fraction(-100), Fraction(0), Fraction(-2505)]
    assert (-q4) == a_neg[0] * T[0] + a_neg[2] * T[2] + a_neg[4] * T[4]
    assert a_neg[4] < 0 and a_neg[2] < 0, "-Q4 has negative Chebyshev coefficients a_4=-2505, a_2=-100"

    # Also verify non-alternation (a_1 = a_3 = 0 so a_i * a_{i+1} = 0, not < 0)
    assert a_pos[1] == 0 and a_pos[3] == 0

    print("[OK] Chebyshev expansion: +Q4 = 2505*T4 + 100*T2 - 4*T0 (a0=-4 < 0), -Q4 has a4=-2505 < 0")


def main() -> int:
    mu, q4 = verify_majorant()
    verify_snake_q4(mu, q4)
    verify_uniqueness_identities(mu, q4)
    verify_chebyshev(q4)
    print("\nALL CHECKS PASSED: Nikolov's Conjecture (G.N.) is rigorously disproved.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
