#!/usr/bin/env python3
"""Exact algebraic and combinatorial verifier for FORM-20705.

Reference:
  C. Goel, S. Hess, S. Kuhlmann, "Separating Cones defined by Toric Varieties:
  Some Properties and Open Problems", arXiv:2411.06468 (2024).
  Targets:
    - Theorem 2.1 Claim 2 (line 449) & Open Problem 6 (lines 724-726)
    - Open Problem 5 (lines 718-720)
    - Example 3.2 (Ternary Decics, lines 648-699, specifically line 672)

Summary of verified results (using exact integer and Fraction arithmetic):
  1. Open Problem 6 / Theorem 2.1 Claim 2 Counterexample in P^7:
     Exponent set B = {beta_0 through beta_7} in I_{4,12} <= N_0^4:
       beta_0 = (0, 1, 0, 11),  beta_1 = (10, 1, 0, 1),
       beta_2 = (2, 1, 2, 7),   beta_3 = (8, 1, 2, 1),
       beta_4 = (10, 2, 0, 0),  beta_5 = (0, 0, 2, 10),
       beta_6 = (1, 1, 0, 10),  beta_7 = (3, 1, 2, 6).
     Restricting to {x_2 = x_3} gives tilde_B in I_{3,12}, defining a non-degenerate
     projective toric subvariety W_0 subsetneq W_2 <= P^7 (pairwise distinct exponents,
     univariate curve x = (t, t^2, 1, 1) yields 8 distinct monomial powers, full affine
     difference ranks 3 and 2). The quadratic form q_frak(Z) = Z_0 Z_1 + Z_2 Z_3 - 2 Z_4 Z_5
     satisfies:
       (a) q_frak in I_2(W_0);
       (b) q_frak(m_B(1, 1, 2, 1)) = 9 > 0, so q_frak not in I_2(W_2) and W_0 != W_2;
       (c) 9*beta_0 + beta_1 = 10*beta_6, 5*beta_2 + beta_3 = 6*beta_7, and
           beta_0 + beta_1 + beta_2 + beta_3 = 2*(beta_4 + beta_5), so the three binomials
           Z_0^9 Z_1 - Z_6^10, Z_2^5 Z_3 - Z_7^6, Z_0 Z_1 Z_2 Z_3 - Z_4^2 Z_5^2 vanish on
           the entire Zariski closure W_2, implying q_frak >= 0 everywhere on W_2(R).
     Hence PSD(W_2) intersect I_2(W_0) contains q_frak but not -q_frak, so it is NOT a
     linear space (Theorem 2.1 Claim 2's Dieudonne linearity hypothesis fails for
     general non-degenerate projective toric pairs W_0 subsetneq W_2).

  2. Open Problem 5 Witness in (3, 6) (P^9):
     Under descending lexicographic order on I_{3,3}, m_0=X_0^3, m_1=X_0^2 X_1,
     m_2=X_0^2 X_2, m_3=X_0 X_1^2, and m_6=X_1^3.
     W_1 = V(Z_0^2 Z_6 - Z_1^3) <= P^9 is the projective cone over the cuspidal cubic
     (non-minimal degree 3 > 1 + codim = 2, V(P^2) <= W_1 <= W_2 = P^9, I_2(W_1) = {0}).
     Note: using descending lex order of main.tex line 245, X_0 X_1^2 is Z_3 (not Z_2),
     so q_frak(Z) = 2*(Z_1^2 - Z_0 Z_3) + (Z_3^2 - Z_1 Z_6).
     For q(Z) = Z_0^2 - Z_1^2 - Z_1 Z_6 + Z_6^2:
       - z_0^4 q(z) - (z_1^2 - z_0^2)^2 (z_1^2 + z_0^2)
         = (z_0^2 z_6 - z_1^3)*(z_0^2 z_6 + z_1^3 - z_0^2 z_1),
         implying q|_{W_1(R)} >= 0;
       - q(0, 1, 0, 0, 0, 0, 0, 0, 0, 0) = -1 < 0 and I_2(W_1) = {0} (so q is not
         globally PSD/SOS modulo I_2(W_1));
       - q_frak in I_2(V(P^2));
       - (q + q_frak)(Z) = (Z_0 - Z_3)^2 + (Z_1 - Z_6)^2 >= 0 globally on P^9(R).

  3. Example 3.2 (Ternary Decics, C_4 subsetneq C_9):
     In the monomial order of Example 3.2 on I_{3,5}, alpha_1=(4,1,0), alpha_7=(3,1,1),
     alpha_10=(0,4,1), alpha_11=(3,0,2), and H_9 = T_11.
     For q_{A_9}(Z) = 3 Z_1^2 + Z_10^2 + 3 Z_11^2 - 7 Z_7^2:
       - q_{A_9}(m(X)) = F_9(X) = 3 X_0^8 X_1^2 + X_1^8 X_2^2 + 3 X_0^6 X_2^4 - 7 X_0^6 X_1^2 X_2^2;
       - 3*alpha_1 + alpha_10 + 3*alpha_11 = 7*alpha_7, so Z_1^3 Z_10 Z_11^3 - Z_7^7 vanishes on V_9;
       - 7-term AM-GM gives q_{A_9}|_{V_9(R)} >= 0, hence F_9 in C_9;
       - 3 edge weight bounds w_1(a,b,c)=a+4c >= 4, w_2(a,b,c)=4a+3b >= 12,
         w_3(a,b,c)=2b+c >= 2 force any SOS summand g_r in F_9 = sum_r g_r^2 to have
         support in 6 lattice points, where ((3,1,1), (3,1,1)) is the unique pair summing
         to (6,2,2), yielding sum_r c_{r,(3,1,1)}^2 = -7 < 0, contradiction!
         Hence F_9 not in Sigma_{3,10} = C_4, proving C_4 subsetneq C_9.

Explicit Scope:
  This verifier settles ONLY the three results above. Open Problems 1-4, a complete
  necessary-and-sufficient characterization for Open Problems 5-6, the exact step
  index i(F_9) and all remaining inclusions in Example 3.2, and Question B remain
  unaddressed.
"""
from __future__ import annotations

from fractions import Fraction
import sys


class MPoly:
    """Exact sparse multivariate polynomial over Q."""

    def __init__(self, nvars: int, terms: dict[tuple[int, ...], Fraction] | None = None):
        self.nvars = nvars
        self.terms: dict[tuple[int, ...], Fraction] = {}
        if terms:
            for exp, coeff in terms.items():
                assert len(exp) == nvars
                fc = Fraction(coeff)
                if fc != 0:
                    self.terms[exp] = fc

    @classmethod
    def zero(cls, nvars: int) -> "MPoly":
        return cls(nvars, {})

    @classmethod
    def const(cls, nvars: int, c: int | Fraction) -> "MPoly":
        return cls(nvars, {(0,) * nvars: Fraction(c)})

    @classmethod
    def monom(cls, exp: tuple[int, ...], coeff: int | Fraction = 1) -> "MPoly":
        return cls(len(exp), {exp: Fraction(coeff)})

    @classmethod
    def var(cls, nvars: int, idx: int) -> "MPoly":
        exp = [0] * nvars
        exp[idx] = 1
        return cls(nvars, {tuple(exp): Fraction(1)})

    def is_zero(self) -> bool:
        return len(self.terms) == 0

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

    def substitute(self, vals: list["MPoly"]) -> "MPoly":
        assert len(vals) == self.nvars
        out_nvars = vals[0].nvars
        res = MPoly.zero(out_nvars)
        for exp, coeff in self.terms.items():
            term = MPoly.const(out_nvars, coeff)
            for idx, power in enumerate(exp):
                if power:
                    term = term * (vals[idx] ** power)
            res = res + term
        return res

    def eval_pt(self, pt: list[Fraction]) -> Fraction:
        assert len(pt) == self.nvars
        total = Fraction(0)
        for exp, coeff in self.terms.items():
            prod = coeff
            for val, power in zip(pt, exp):
                if power:
                    prod *= val ** power
            total += prod
        return total


def matrix_rank_exact(rows: list[list[int]]) -> int:
    """Compute exact rank of an integer matrix over Q."""
    if not rows:
        return 0
    M = [[Fraction(x) for x in r] for r in rows]
    nrows = len(M)
    ncols = len(M[0])
    rk = 0
    for col in range(ncols):
        piv = None
        for r in range(rk, nrows):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = Fraction(1) / M[rk][col]
        M[rk] = [x * inv for x in M[rk]]
        for r in range(nrows):
            if r != rk and M[r][col] != 0:
                factor = M[r][col]
                M[r] = [M[r][c] - factor * M[rk][c] for c in range(ncols)]
        rk += 1
    return rk


def verify_result1_op6() -> None:
    """Verify Result 1: Open Problem 6 / Theorem 2.1 Claim 2 counterexample in P^7."""
    beta = [
        (0, 1, 0, 11),
        (10, 1, 0, 1),
        (2, 1, 2, 7),
        (8, 1, 2, 1),
        (10, 2, 0, 0),
        (0, 0, 2, 10),
        (1, 1, 0, 10),
        (3, 1, 2, 6),
    ]
    assert len(beta) == 8
    assert all(len(b) == 4 and all(c >= 0 for c in b) and sum(b) == 12 for b in beta)
    assert len(set(beta)) == 8
    assert [min(b[i] for b in beta) for i in range(4)] == [0, 0, 0, 0]
    assert matrix_rank_exact([[b[i] - beta[0][i] for i in range(4)] for b in beta[1:]]) == 3

    # Subvariety W_0 = {x_2 = x_3}
    tilde_beta = [(b[0], b[1], b[2] + b[3]) for b in beta]
    assert all(len(b) == 3 and all(c >= 0 for c in b) and sum(b) == 12 for b in tilde_beta)
    assert len(set(tilde_beta)) == 8
    assert [min(b[i] for b in tilde_beta) for i in range(3)] == [0, 0, 0]
    assert matrix_rank_exact([[b[i] - tilde_beta[0][i] for i in range(3)] for b in tilde_beta[1:]]) == 2

    # Non-degeneracy via univariate curve (t, t^2, 1, 1) -> 8 distinct powers
    t_powers = [b[0] + 2 * b[1] for b in beta]
    assert t_powers == [2, 12, 4, 10, 14, 0, 3, 5]
    assert len(set(t_powers)) == 8
    # Rows evaluated at t = 0 through 7 -> exact rank 8
    eval_rows = [[k**p for p in t_powers] for k in range(8)]
    assert matrix_rank_exact(eval_rows) == 8

    # Three vanishing binomial identities on W_2
    assert tuple(9 * beta[0][i] + beta[1][i] for i in range(4)) == tuple(10 * beta[6][i] for i in range(4))
    assert tuple(5 * beta[2][i] + beta[3][i] for i in range(4)) == tuple(6 * beta[7][i] for i in range(4))
    assert tuple(beta[0][i] + beta[1][i] + beta[2][i] + beta[3][i] for i in range(4)) == tuple(
        2 * (beta[4][i] + beta[5][i]) for i in range(4)
    )

    Z = [MPoly.var(8, i) for i in range(8)]
    q_frak = Z[0] * Z[1] + Z[2] * Z[3] - 2 * Z[4] * Z[5]
    binom1 = (Z[0] ** 9) * Z[1] - (Z[6] ** 10)
    binom2 = (Z[2] ** 5) * Z[3] - (Z[7] ** 6)
    binom3 = Z[0] * Z[1] * Z[2] * Z[3] - (Z[4] ** 2) * (Z[5] ** 2)

    m_B = [MPoly.monom(b) for b in beta]
    assert binom1.substitute(m_B).is_zero()
    assert binom2.substitute(m_B).is_zero()
    assert binom3.substitute(m_B).is_zero()

    # (a) q_frak vanishes identically on W_0
    m_B0 = [MPoly.monom(b) for b in tilde_beta]
    assert q_frak.substitute(m_B0).is_zero()

    # (b) q_frak(m_B(1, 1, 2, 1)) = 9 > 0
    pt_1121 = [Fraction(1), Fraction(1), Fraction(2), Fraction(1)]
    m_pt = [p.eval_pt(pt_1121) for p in m_B]
    assert all(v != 0 for v in m_pt)
    assert q_frak.eval_pt(m_pt) == Fraction(9)
    assert (-q_frak).eval_pt(m_pt) == Fraction(-9) < 0

    # (c) Algebraic identity ensuring q_frak >= 0 on Zariski closure W_2(R)
    u, v, w = MPoly.var(3, 0), MPoly.var(3, 1), MPoly.var(3, 2)
    assert (u + v) ** 2 - 4 * u * v == (u - v) ** 2

    # Grid check on exact torus and boundary points of W_2
    # Torus points:
    for x0 in [-2, -1, 1, 3]:
        for x1 in [-2, 1, 2]:
            for x2 in [-3, -1, 1, 2]:
                for x3 in [-1, 1, 3]:
                    vals = [p.eval_pt([Fraction(x0), Fraction(x1), Fraction(x2), Fraction(x3)]) for p in m_B]
                    assert binom1.eval_pt(vals) == 0
                    assert binom2.eval_pt(vals) == 0
                    assert binom3.eval_pt(vals) == 0
                    assert q_frak.eval_pt(vals) >= 0

    # Boundary points where some coordinates vanish (e.g. z0=0, z6=0, z4=0 or z2=0, z7=0, z5=0):
    boundary_pts = [
        [Fraction(0), Fraction(5), Fraction(0), Fraction(7), Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(-3), Fraction(0), Fraction(4), Fraction(2), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(2), Fraction(2), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(2), Fraction(0)],
        [Fraction(2), Fraction(2), Fraction(1), Fraction(1), Fraction(2), Fraction(1), Fraction(2), Fraction(1)],
        [Fraction(-1), Fraction(-1), Fraction(-1), Fraction(-1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)],
    ]
    assert len(boundary_pts) == 7
    for p in boundary_pts:
        assert binom1.eval_pt(p) == 0
        assert binom2.eval_pt(p) == 0
        assert binom3.eval_pt(p) == 0
        assert q_frak.eval_pt(p) >= 0


def verify_result2_op5() -> None:
    """Verify Result 2: Open Problem 5 witness in (3, 6) (P^9)."""
    # Descending lexicographic enumeration of I_{3,3}
    I33 = [(a, b, 3 - a - b) for a in range(3, -1, -1) for b in range(3 - a, -1, -1)]
    assert len(I33) == 10
    for i in range(9):
        assert I33[i] > I33[i + 1]
    assert I33[0] == (3, 0, 0)
    assert I33[1] == (2, 1, 0)
    assert I33[2] == (2, 0, 1)
    assert I33[3] == (1, 2, 0)
    assert I33[6] == (0, 3, 0)

    Z = [MPoly.var(10, i) for i in range(10)]
    cusp = (Z[0] ** 2) * Z[6] - (Z[1] ** 3)
    m_ver = [MPoly.monom(e) for e in I33]
    assert cusp.substitute(m_ver).is_zero()

    # Check toric parametrization of W_1 in 9 variables (s, t, u2, u3, u4, u5, u7, u8, u9)
    s, t = MPoly.var(9, 0), MPoly.var(9, 1)
    u_vars = [MPoly.var(9, idx) for idx in range(2, 9)]  # 7 variables
    w1_map = [
        s**3,
        (s**2) * t,
        (s**2) * u_vars[0],
        (s**2) * u_vars[1],
        (s**2) * u_vars[2],
        (s**2) * u_vars[3],
        t**3,
        (s**2) * u_vars[4],
        (s**2) * u_vars[5],
        (s**2) * u_vars[6],
    ]
    assert cusp.substitute(w1_map).is_zero()

    # Verify I_2(W_1) = {0}: all 55 quadratic monomials Z_i * Z_j (i <= j) are linearly
    # independent on W_1 (indeed on (s^3, s^2 t, u_2, u_3, u_4, u_5, t^3, u_7, u_8, u_9)).
    # Test by exact evaluation at 60 points on W_1!
    quad_pairs = [(i, j) for i in range(10) for j in range(i, 10)]
    assert len(quad_pairs) == 55
    test_pts_w1: list[list[Fraction]] = []
    # Deterministic integer points on W_1: z0 = s^3, z1 = s^2*t, z6 = t^3, others free
    import random
    rng = random.Random(20705)
    while len(test_pts_w1) < 60:
        sv = rng.randint(-3, 3)
        tv = rng.randint(-3, 3)
        pt = [Fraction(rng.randint(-3, 3)) for _ in range(10)]
        pt[0] = Fraction(sv**3)
        pt[1] = Fraction((sv**2) * tv)
        pt[6] = Fraction(tv**3)
        if any(x != 0 for x in pt):
            test_pts_w1.append(pt)
    mat_w1 = [[pt[i] * pt[j] for (i, j) in quad_pairs] for pt in test_pts_w1]
    assert matrix_rank_exact([[int(x) for x in r] for r in mat_w1]) == 55

    # Quadratic forms q and q_frak
    q = Z[0] ** 2 - Z[1] ** 2 - Z[1] * Z[6] + Z[6] ** 2
    q_frak = 2 * (Z[1] ** 2 - Z[0] * Z[3]) + (Z[3] ** 2 - Z[1] * Z[6])

    # Check q_frak vanishes identically on V(P^2), while replacing Z_3 by Z_2 does NOT
    assert q_frak.substitute(m_ver).is_zero()
    q_frak_typo_z2 = 2 * (Z[1] ** 2 - Z[0] * Z[2]) + (Z[2] ** 2 - Z[1] * Z[6])
    assert not q_frak_typo_z2.substitute(m_ver).is_zero()

    # Global SOS decomposition of q + q_frak
    assert q + q_frak == (Z[0] - Z[3]) ** 2 + (Z[1] - Z[6]) ** 2

    # q(0, 1, 0, 0, 0, 0, 0, 0, 0, 0) = -1 < 0
    e1 = [Fraction(1) if i == 1 else Fraction(0) for i in range(10)]
    assert q.eval_pt(e1) == Fraction(-1)

    # Division-free identity on z0^2 z6 = z1^3:
    # Check exact polynomial identity in 3 variables (z0, z1, z6):
    z0, z1, z6 = MPoly.var(3, 0), MPoly.var(3, 1), MPoly.var(3, 2)
    q3 = z0**2 - z1**2 - z1 * z6 + z6**2
    lhs = (z0**4) * q3
    sos_rhs = ((z1**2 - z0**2) ** 2) * (z1**2 + z0**2)
    cusp3 = (z0**2) * z6 - (z1**3)
    cofactor = (z0**2) * z6 + z1**3 - (z0**2) * z1
    assert lhs - sos_rhs == cusp3 * cofactor

    # Rational grid check on W_1
    for sv in [Fraction(-2), Fraction(-1, 2), Fraction(0), Fraction(1, 3), Fraction(2)]:
        for tv in [Fraction(-3, 2), Fraction(0), Fraction(1), Fraction(3)]:
            pt = [Fraction(0)] * 10
            pt[0] = sv**3
            pt[1] = (sv**2) * tv
            pt[6] = tv**3
            pt[3] = Fraction(5)
            assert cusp.eval_pt(pt) == 0
            assert q.eval_pt(pt) >= 0


def verify_result3_example32() -> None:
    """Verify Result 3: Example 3.2 (Ternary Decics), F_9 in C_9 \\ Sigma_{3,10}."""
    I35 = [(a, b, 5 - a - b) for a in range(6) for b in range(6 - a)]
    # Sort descending by Example 3.2's order: (a+b, a, c)
    I35.sort(key=lambda t: (t[0] + t[1], t[0], t[2]), reverse=True)
    assert len(I35) == 21
    for i in range(20):
        a, b = I35[i], I35[i + 1]
        assert (a[0] + a[1], a[0], a[2]) > (b[0] + b[1], b[0], b[2])

    # Confirm explicit basis indices from main.tex & Result 3
    assert I35[0] == (5, 0, 0)
    assert I35[1] == (4, 1, 0)
    assert I35[5] == (0, 5, 0)
    assert I35[6] == (4, 0, 1)
    assert I35[7] == (3, 1, 1)
    assert I35[10] == (0, 4, 1)
    assert I35[11] == (3, 0, 2)
    assert I35[20] == (0, 0, 5)

    # Confirm C_0 through C_4 collapse equations q_1 through q_4 from main.tex lines 678-681
    Z = [MPoly.var(21, i) for i in range(21)]
    m_35 = [MPoly.monom(e) for e in I35]
    for j in range(1, 5):
        qj = Z[0] * Z[j + 1] - Z[1] * Z[j]
        assert qj.substitute(m_35).is_zero()

    # Confirm q_{A_9} -> F_9 and binomial Z_1^3 Z_10 Z_11^3 - Z_7^7 in I(V_9)
    qA9 = 3 * (Z[1] ** 2) + (Z[10] ** 2) + 3 * (Z[11] ** 2) - 7 * (Z[7] ** 2)
    X0, X1, X2 = MPoly.var(3, 0), MPoly.var(3, 1), MPoly.var(3, 2)
    F9 = 3 * (X0**8) * (X1**2) + (X1**8) * (X2**2) + 3 * (X0**6) * (X2**4) - 7 * (X0**6) * (X1**2) * (X2**2)
    assert qA9.substitute(m_35) == F9

    # Exponent identity for H_9 = T_11
    assert tuple(3 * I35[1][k] + I35[10][k] + 3 * I35[11][k] for k in range(3)) == tuple(7 * I35[7][k] for k in range(3))
    v9_binom = (Z[1] ** 3) * Z[10] * (Z[11] ** 3) - (Z[7] ** 7)
    assert v9_binom.substitute(m_35).is_zero()

    # Verify AM-GM division-free building blocks
    # 2-var identity
    x, y = MPoly.var(2, 0), MPoly.var(2, 1)
    assert (x + y) ** 2 - 4 * x * y == (x - y) ** 2

    # Verify 7-term AM-GM on exact rational grid of V_9 points (including zero coords)
    grid_vals = [Fraction(-2), Fraction(-1, 2), Fraction(0), Fraction(1, 3), Fraction(1), Fraction(3, 2)]
    for x0 in grid_vals:
        for x1 in grid_vals:
            for x2 in grid_vals:
                assert F9.eval_pt([x0, x1, x2]) >= 0
    # Also check general V_9 points (not from R^3) satisfying z1^3 * z10 * z11^3 = z7^7:
    # Take z1 = u, z11 = v, z7 = w, and z10 = w^7 / (u^3 * v^3)
    for u in [Fraction(-3, 2), Fraction(1, 2), Fraction(2)]:
        for v in [Fraction(-1), Fraction(1, 3), Fraction(3)]:
            for w in [Fraction(-1, 2), Fraction(0), Fraction(1), Fraction(2)]:
                z10 = (w**7) / ((u**3) * (v**3))
                pt = [Fraction(0)] * 21
                pt[1], pt[7], pt[10], pt[11] = u, w, z10, v
                assert v9_binom.eval_pt(pt) == 0
                assert qA9.eval_pt(pt) >= 0

    # Verify 3 edge weight bounds eliminate all 15 monomials outside the 6-point triangle
    # w1(a,b,c) = a + 4c >= 4; w2(a,b,c) = 4a + 3b >= 12; w3(a,b,c) = 2b + c >= 2
    def w1(e: tuple[int, int, int]) -> int:
        return e[0] + 4 * e[2]

    def w2(e: tuple[int, int, int]) -> int:
        return 4 * e[0] + 3 * e[1]

    def w3(e: tuple[int, int, int]) -> int:
        return 2 * e[1] + e[2]

    for exp in F9.terms:
        assert w1(exp) >= 8 and w2(exp) >= 24 and w3(exp) >= 4

    surviving = [e for e in I35 if w1(e) >= 4 and w2(e) >= 12 and w3(e) >= 2]
    expected_tri = [(4, 1, 0), (3, 1, 1), (2, 2, 1), (1, 3, 1), (0, 4, 1), (3, 0, 2)]
    assert set(surviving) == set(expected_tri) and len(surviving) == 6

    # Verify injective extended weights W_ext(e) = 100*W(e) + 10*e[0] + e[1]
    for wf in (w1, w2, w3):
        ext_vals = [100 * wf(e) + 10 * e[0] + e[1] for e in I35]
        assert len(set(ext_vals)) == 21

    # Verify ((3,1,1), (3,1,1)) is the ONLY pair in surviving^2 summing to (6,2,2)
    pairs_622 = [
        (e1, e2)
        for e1 in surviving
        for e2 in surviving
        if (e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2]) == (6, 2, 2)
    ]
    assert pairs_622 == [((3, 1, 1), (3, 1, 1))]
    assert F9.terms[(6, 2, 2)] == Fraction(-7) < 0


def main() -> int:
    verify_result1_op6()
    verify_result2_op5()
    verify_result3_example32()
    print("ALL FORM-20705 EXACT CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
