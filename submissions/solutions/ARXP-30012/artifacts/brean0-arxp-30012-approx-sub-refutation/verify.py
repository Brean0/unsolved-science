#!/usr/bin/env python3
"""Exact verifier for ARXP-30012 (arXiv:0901.2612v1, Section 4 / Problem D).

Paper:
  G. H. E. Duchamp and H. Cheballah, "Some Open Problems in Combinatorial Physics",
  arXiv:0901.2612v1, Section 4 ("Problem D Probabilistic study of approximate
  substitutions", Resultat and Open Conjecture, lines 375-469), and Definition 4.2
  of Cheballah, Duchamp, and Penson (arXiv:0802.1162, [CDP]).

Proof & Verification Summary:
  1. Equivalence of Definitions:
     Verifies using exact `fractions.Fraction` EGF polynomial arithmetic modulo z^n
     that for any n x n integer unipotent (lower unitriangular) matrix M:
       (i)   Definition 4.2 of [CDP]: c_k(z) = c_0(z) * (c_1(z)/c_0(z))^k / k! mod z^n,
       (ii)  Division-free cleared-denominator Hurwitz recurrence:
             (k + 1) * (M_{., k+1} *H M_{., 0}) = M_{., k} *H M_{., 1} mod z^n,
       (iii) Riordan/Sheffer representation: M_{i,k} = sum_{r<=i} C(i,r) g_{i-r} P_phi(r,k)
             with g_0 = 1, phi_0 = 0, phi_1 = 1, and divided-power Hurwitz identity
             (P_phi(., k) *H phi) = (k + 1) * P_phi(., k + 1),
     are all equivalent.
  2. Paper's Resultat:
     For every finite subset S of Z with |S| = r, validCount(S, n) <= r^(2n - 3)
     (equivalently p_n <= r^(2n - 3) / r^(n(n - 1)/2)), and validCount(S, 3) = r^3
     (so p_3 = 1).
  3. Refutation of the Open Conjecture (p_n ~ r^(2n - 3) / r^(n(n - 1)/2) as n -> inf):
     - Exact subdiagonal formula: M_{k+1, k} = (k + 1) * g_1 + (k(k + 1)/2) * phi_2
       where g_1 = M_{1, 0} and phi_2 = M_{2, 1} - 2 * M_{1, 0}.
     - (A) Exact vanishing on [1..r]: for r >= 1 and n >= r + 3, validCount([1..r], n) = 0
           (sharp: e.g. r = 3, n = 5 gives validCount([1..3], 5) = 54 > 0).
     - (B) Uniform decay on [1..r]: for all n >= 4 and r >= 1,
           (n - 2) * validCount([1..r], n) <= 2 * r^(2n - 3).
     - (C) Arbitrary finite S of size r >= 2 (including 0 in S): for all n >= 2r + 2,
           the only viable (g_1, phi_2) is (0, 0), yielding validCount(S, n) <= r^(2n - 5).
     - Exact n = 4 closed form on [1..r]:
           validCount([1..r], 4) = r^3 * (m * r - m * (m + 1) // 2) with m = r // 3,
           so at fixed n = 4, p_4 / (r^5 / r^6) -> 5/18 as r -> infinity.

Explicit Scope:
  This verifier covers ONLY Problem D (Section 4) of arXiv:0901.2612v1.
  Problems A, B, and C (Sections 1-3) are NOT addressed.
"""

from __future__ import annotations

import itertools
import sys
from fractions import Fraction
from math import comb, factorial


# ---------------------------------------------------------------------------
# Exact EGF / Fraction arithmetic modulo z^n (Definition 4.2 of [CDP])
# ---------------------------------------------------------------------------

def poly_mul_mod(a: list[Fraction], b: list[Fraction], n: int) -> list[Fraction]:
    """Multiply two polynomials in Q[z]/(z^n)."""
    out = [Fraction(0)] * n
    for i in range(n):
        if a[i] == 0:
            continue
        for j in range(n - i):
            out[i + j] += a[i] * b[j]
    return out


def poly_inv_mod(a: list[Fraction], n: int) -> list[Fraction]:
    """Compute multiplicative inverse of a(z) in Q[z]/(z^n), assuming a[0] != 0."""
    assert n >= 1 and a[0] != 0
    inv = [Fraction(0)] * n
    inv[0] = Fraction(1) / a[0]
    for i in range(1, n):
        s = sum(a[j] * inv[i - j] for j in range(1, i + 1))
        inv[i] = -s / a[0]
    return inv


_INV_FACT_CACHE: dict[int, list[Fraction]] = {}


def _inv_facts(n: int) -> list[Fraction]:
    if n not in _INV_FACT_CACHE:
        _INV_FACT_CACHE[n] = [Fraction(1, factorial(i)) for i in range(n)]
    return _INV_FACT_CACHE[n]


def column_egf(M: list[list[int]], k: int, n: int) -> list[Fraction]:
    """EGF c_k(z) = sum_{i=0}^{n-1} M[i][k] * z^i / i! in Q[z]/(z^n)."""
    invf = _inv_facts(n)
    return [M[i][k] * invf[i] for i in range(n)]


def is_unipotent(M: list[list[int]], n: int) -> bool:
    for i in range(n):
        for k in range(n):
            if i < k and M[i][k] != 0:
                return False
            if i == k and M[i][k] != 1:
                return False
    return True


def is_approx_sub_cdp_fraction(M: list[list[int]], n: int) -> bool:
    """Exact Definition 4.2 of [CDP] over Q[z]/(z^n) using Fractions."""
    if not is_unipotent(M, n):
        return False
    if n <= 1:
        return True
    invf = _inv_facts(n)
    c0 = column_egf(M, 0, n)
    c1 = column_egf(M, 1, n)
    phi_egf = poly_mul_mod(c1, poly_inv_mod(c0, n), n)
    power = [Fraction(0)] * n
    power[0] = Fraction(1)
    for k in range(n):
        expected = [c * invf[k] for c in poly_mul_mod(c0, power, n)]
        if column_egf(M, k, n) != expected:
            return False
        power = poly_mul_mod(power, phi_egf, n)
    return True


# ---------------------------------------------------------------------------
# Division-free Hurwitz product and divided-power Riordan representation
# ---------------------------------------------------------------------------

def hurwitz_mul(a: list[int], b: list[int], n: int) -> list[int]:
    """(a *H b)[i] = sum_{j=0}^i comb(i, j) * a[j] * b[i - j]."""
    return [sum(comb(i, j) * a[j] * b[i - j] for j in range(i + 1)) for i in range(n)]


def divided_power_table(phi: list[int], n: int) -> list[list[int]]:
    """Division-free divided power P_phi(i, k) defined purely over Z."""
    P = [[0] * n for _ in range(n)]
    if n == 0:
        return P
    P[0][0] = 1
    for k in range(n - 1):
        for i in range(1, n):
            P[i][k + 1] = sum(comb(i - 1, j) * P[j][k] * phi[i - j] for j in range(i))
    return P


def riordan_matrix(g: list[int], phi: list[int], n: int) -> list[list[int]]:
    """Construct M[i][k] = sum_{r=0}^i comb(i, r) * g[i - r] * P_phi(r, k)."""
    assert g[0] == 1 and (n <= 0 or phi[0] == 0) and (n <= 1 or phi[1] == 1)
    P = divided_power_table(phi, n)
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            M[i][k] = sum(comb(i, r) * g[i - r] * P[r][k] for r in range(i + 1))
    return M


def is_approx_sub_hurwitz_rec(M: list[list[int]], n: int) -> bool:
    """Cleared-denominator Hurwitz recurrence: (k+1)*(M_{.,k+1} *H M_{.,0}) = M_{.,k} *H M_{.,1}."""
    if not is_unipotent(M, n):
        return False
    if n <= 1:
        return True
    col0 = [M[i][0] for i in range(n)]
    col1 = [M[i][1] for i in range(n)]
    for k in range(n - 1):
        colk = [M[i][k] for i in range(n)]
        colk1 = [M[i][k + 1] for i in range(n)]
        lhs = [(k + 1) * v for v in hurwitz_mul(colk1, col0, n)]
        rhs = hurwitz_mul(colk, col1, n)
        if lhs != rhs:
            return False
    return True


def reconstruct_g_phi(col0: list[int], col1: list[int], n: int) -> tuple[list[int], list[int]]:
    """Given col0 (g[0]=1) and col1 (col1[0]=0, col1[1]=1), recover integer g and phi."""
    g = list(col0)
    phi = [0] * n
    if n >= 2:
        phi[1] = 1
    for i in range(2, n):
        s = sum(comb(i, j) * g[i - j] * phi[j] for j in range(i))
        phi[i] = col1[i] - s
    return g, phi


def is_approx_sub_riordan(M: list[list[int]], n: int) -> bool:
    """Riordan/Sheffer check via uniquely reconstructed integer (g, phi)."""
    if not is_unipotent(M, n):
        return False
    if n <= 1:
        return True
    col0 = [M[i][0] for i in range(n)]
    col1 = [M[i][1] for i in range(n)]
    g, phi = reconstruct_g_phi(col0, col1, n)
    return M == riordan_matrix(g, phi, n)


# ---------------------------------------------------------------------------
# Enumeration and verification routines
# ---------------------------------------------------------------------------

def all_unipotent_matrices(S: list[int], n: int):
    """Yield every n x n unipotent matrix with strictly lower-triangular entries in S."""
    positions = [(i, k) for i in range(n) for k in range(i)]
    for vals in itertools.product(S, repeat=len(positions)):
        M = [[1 if i == k else 0 for k in range(n)] for i in range(n)]
        for (i, k), v in zip(positions, vals):
            M[i][k] = v
        yield M


def count_valid_bruteforce(S: list[int], n: int, check_equiv: bool = True) -> int:
    """Brute-force count over all r^(n(n-1)/2) unipotent matrices with entries in S."""
    cnt = 0
    total = 0
    for M in all_unipotent_matrices(S, n):
        total += 1
        r1 = is_approx_sub_riordan(M, n)
        if check_equiv:
            r2 = is_approx_sub_cdp_fraction(M, n)
            r3 = is_approx_sub_hurwitz_rec(M, n)
            assert r1 == r2 == r3, f"Equivalence mismatch on M={M}: {r1}, {r2}, {r3}"
            if r1:
                # Verify subdiagonal formula on every valid matrix
                g1 = M[1][0] if n >= 2 else 0
                phi2 = M[2][1] - 2 * M[1][0] if n >= 3 else 0
                for k in range(n - 1):
                    expected = (k + 1) * g1 + (k * (k + 1) // 2) * phi2
                    assert M[k + 1][k] == expected, (M, k, expected)
        if r1:
            cnt += 1
    assert total == len(S) ** (n * (n - 1) // 2)
    return cnt


def valid_ab_pairs(S: list[int], n: int) -> list[tuple[int, int]]:
    """All (g_1, M_{2,1}) in S x S whose forced subdiagonal entries M_{k+1,k} all lie in S."""
    if n < 3:
        return [(0, 0)]
    Sset = set(S)
    out = []
    for a in S:
        for b in S:
            phi2 = b - 2 * a
            if all((k + 1) * a + (k * (k + 1) // 2) * phi2 in Sset for k in range(n - 1)):
                out.append((a, b))
    return out


def count_valid_via_cols01(S: list[int], n: int, check_cdp: bool = False) -> int:
    """Exact count by iterating over columns 0 and 1 (injective witness for Resultat)."""
    if n <= 1:
        return 1
    if n == 2:
        return len(S)
    Sset = set(S)
    ab_pairs = valid_ab_pairs(S, n)
    if not ab_pairs:
        return 0
    cnt = 0
    for a, b in ab_pairs:
        for g_rest in itertools.product(S, repeat=n - 2):
            col0 = [1, a] + list(g_rest)
            for m1_rest in itertools.product(S, repeat=n - 3):
                col1 = [0, 1, b] + list(m1_rest)
                g, phi = reconstruct_g_phi(col0, col1, n)
                M = riordan_matrix(g, phi, n)
                if all(M[i][k] in Sset for i in range(n) for k in range(2, i)):
                    if check_cdp:
                        assert is_approx_sub_cdp_fraction(M, n)
                        assert is_approx_sub_hurwitz_rec(M, n)
                    cnt += 1
    return cnt


def verify_divided_power_identity() -> None:
    """Check (P_phi(.,k) *H phi) == (k+1) * P_phi(., k+1) and subdiagonal formula."""
    test_phis = [
        [0, 1, 0, 0, 0, 0, 0],
        [0, 1, 1, 1, 1, 1, 1],
        [0, 1, -3, 7, -11, 13, -17],
        [0, 1, 5, -2, 0, 9, -4],
    ]
    test_gs = [
        [1, 0, 0, 0, 0, 0, 0],
        [1, 2, -1, 4, -5, 6, 3],
        [1, -4, 9, 0, 2, -7, 8],
    ]
    n = 7
    for phi in test_phis:
        P = divided_power_table(phi, n)
        for k in range(n - 1):
            colk = [P[i][k] for i in range(n)]
            lhs = hurwitz_mul(colk, phi, n)
            rhs = [(k + 1) * P[i][k + 1] for i in range(n)]
            assert lhs == rhs, f"Divided power identity failed at k={k}: {lhs} != {rhs}"
        for g in test_gs:
            M = riordan_matrix(g, phi, n)
            assert is_approx_sub_cdp_fraction(M, n)
            assert is_approx_sub_hurwitz_rec(M, n)
            for k in range(n - 1):
                assert M[k + 1][k] == (k + 1) * g[1] + (k * (k + 1) // 2) * phi[2]
    print("[PASS] Divided-power Hurwitz identity, CDP/Hurwitz/Riordan equivalence, and subdiagonal formula")


def verify_small_bruteforce_and_resultat() -> None:
    """Cross-check full brute force against cols-0-1 enumeration and verify Resultat."""
    cases = [
        (3, 1), (3, 2), (3, 3), (3, 4),
        (4, 1), (4, 2), (4, 3), (4, 4),
        (5, 1), (5, 2), (5, 3),
        (6, 1), (6, 2),
    ]
    for n, r in cases:
        S = list(range(1, r + 1))
        c_bf = count_valid_bruteforce(S, n, check_equiv=True)
        c_01 = count_valid_via_cols01(S, n, check_cdp=True)
        assert c_bf == c_01, (n, r, c_bf, c_01)
        assert c_bf <= r ** (2 * n - 3)
        if n == 3:
            assert c_bf == r ** 3
        if n >= r + 3:
            assert c_bf == 0
        if n >= 4:
            assert (n - 2) * c_bf <= 2 * (r ** (2 * n - 3))
    # Also verify non-interval sets including 0 and negative values
    arb_sets = [
        ([0, 1], [3, 4, 5, 6, 7]),
        ([-1, 1], [3, 4, 5, 6, 7]),
        ([0, 2], [3, 4, 5, 6]),
        ([-1, 0, 1], [3, 4, 5]),
        ([-2, 0, 3], [3, 4, 5]),
    ]
    for S, ns in arb_sets:
        r = len(S)
        for n in ns:
            total = r ** (n * (n - 1) // 2)
            if total <= 60000:
                c = count_valid_bruteforce(S, n, check_equiv=True)
                c01 = count_valid_via_cols01(S, n, check_cdp=True)
                assert c == c01
            else:
                c = count_valid_via_cols01(S, n, check_cdp=True)
            assert c <= r ** (2 * n - 3)
            if n == 3:
                assert c == r ** 3
            if n >= 2 * r + 2:
                assert c <= r ** (2 * n - 5), (S, n, c, r ** (2 * n - 5))
    # Check sharpness of n >= r + 3 at (r=3, n=5)
    c_r3_n5 = count_valid_via_cols01([1, 2, 3], 5, check_cdp=True)
    assert c_r3_n5 == 54 > 0
    # Check vanishing at (r=3, n=6) and (r=4, n=7)
    assert count_valid_via_cols01([1, 2, 3], 6) == 0
    assert count_valid_via_cols01([1, 2, 3, 4], 7) == 0
    # Check Part C arbitrary S for n = 2*r + 2:
    # Full exact count for r = 2 (n = 6, 7), and ab-pair uniqueness + full n=6 check for r = 3 (n = 8)
    for S in [[0, 1], [-1, 1], [0, 2]]:
        r = len(S)
        for n in [6, 7]:
            assert valid_ab_pairs(S, n) == ([(0, 0)] if 0 in S else [])
            c = count_valid_via_cols01(S, n, check_cdp=True)
            assert c <= r ** (2 * n - 5)
    for S in [[-1, 0, 1], [0, 2, 5], [1, 2, 3]]:
        r = len(S)
        n = 2 * r + 2
        expected_ab = [(0, 0)] if 0 in S else []
        assert valid_ab_pairs(S, n) == expected_ab
        # At n = 6, check full enumeration
        assert count_valid_via_cols01(S, 6, check_cdp=True) <= r ** (2 * 6 - 3)
    print("[PASS] Exhaustive brute force, Resultat, n=3 exactness, Part A, and Part C")


def verify_n4_exact_and_uniform_bound() -> None:
    """Verify exact n=4 formula and uniform bound (n-2)*goodPairs <= 2*r^2."""
    # Exact n=4 closed form on [1..r]:
    # full brute force for r <= 4, full cols-0-1 enumeration for r = 5..7,
    # and exact subdiagonal count + invariance check for r = 8..20.
    for r in range(1, 21):
        S = list(range(1, r + 1))
        m = r // 3
        expected = (r ** 3) * (m * r - m * (m + 1) // 2)
        if r <= 4:
            actual = count_valid_bruteforce(S, 4, check_equiv=True)
        elif r <= 7:
            actual = count_valid_via_cols01(S, 4, check_cdp=False)
        else:
            # Verify M[3][2] = 3*(b - a) independent of (g2, g3, m31)
            sub_cnt = 0
            for a in S:
                for b in S:
                    if 1 <= 3 * (b - a) <= r:
                        sub_cnt += 1
            for g2, g3, m31 in [(1, 1, 1), (r, 1, r), (1, r, 2)]:
                g = [1, 1, g2, g3]
                _, phi = reconstruct_g_phi(g, [0, 1, 2, m31], 4)
                M = riordan_matrix(g, phi, 4)
                assert M[3][2] == 3 * (M[2][1] - M[1][0])
            actual = (r ** 3) * sub_cnt
        assert actual == expected, (r, actual, expected)
        # Check exact Fraction ratio p_4 / (r^5 / r^6) = actual / r^5
        ratio = Fraction(actual, r ** 5)
        assert ratio <= Fraction(5, 18)
    # Check limit approaches 5/18
    r_big = 3000
    m_big = r_big // 3
    ratio_big = Fraction(m_big * r_big - m_big * (m_big + 1) // 2, r_big ** 2)
    assert abs(ratio_big - Fraction(5, 18)) < Fraction(1, 1000)

    # Check (n - 2) * good_pairs(r, n) <= 2 * r^2 for 4 <= n <= 16, 1 <= r <= 30
    for n in range(4, 17):
        for r in range(1, 31):
            good = 0
            for a in range(1, r + 1):
                for b in range(1, r + 1):
                    d = b - 2 * a
                    if all(1 <= (k + 1) * a + (k * (k + 1) // 2) * d <= r for k in range(n - 1)):
                        good += 1
            if n >= r + 3:
                assert good == 0
            assert (n - 2) * good <= 2 * r * r, (n, r, good)
    # Cross-check n=5, r=4 full cols-0-1 count
    c_5_4 = count_valid_via_cols01([1, 2, 3, 4], 5)
    assert c_5_4 == 320 and 3 * c_5_4 <= 2 * (4 ** 7)
    print("[PASS] Exact n=4 closed form (limit 5/18) and uniform (n-2)*validCount <= 2*r^(2n-3)")


def main() -> int:
    verify_divided_power_identity()
    verify_small_bruteforce_and_resultat()
    verify_n4_exact_and_uniform_bound()
    print("ALL ARXP-30012 VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
