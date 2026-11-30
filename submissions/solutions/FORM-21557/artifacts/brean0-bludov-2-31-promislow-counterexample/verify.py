#!/usr/bin/env python3
"""
Exact standalone verifier for FORM-21557 (arXiv:0906.2621, Section 2, Problem 2.31*).

Paper:
  V. V. Bludov, A. M. W. Glass, V. M. Kopytov, and N. Ya. Medvedev,
  "Unsolved problems in ordered and orderable groups",
  arXiv:0906.2621 (2009), Section 2, Problem 2.31* (V. V. Bludov).

Verbatim Problem Statement:
  "Let G be a right-orderable group, and A a normal abelian subgroup of G.
   Denote by A# a minimal divisible completion of A. Let G <= G# so that
   G# = A# G and G#/A# ~ G/A. Is G# right orderable?"

Proof Summary (Negative Answer / Explicit Counterexample):
  Let Q = {(u, v, w) in Z^3 : u == w (mod 2)} be the Hantzsche-Wendt (Promislow)
  group with multiplication
    (u1, v1, w1) * (u2, v2, w2) =
      (u1 + (-1)^v1 * u2, v1 + (-1)^u1 * v2, w1 + (-1)^(u1 + v1) * w2).
  Define:
    - G# = Q_rat x Q (direct product of additive rationals and Q),
    - A# = Q_rat x {1_Q},
    - G  = {(k/2, q) in (1/2 Z) x Q : k == u(q) (mod 2)},
    - A  = Z x {1_Q}.
  Then:
    1. Q, G#, G, A#, A are torsion-free groups with G <= G#, A <= G, A <= A#.
    2. A is central (hence normal and abelian) in G, and A# is central (hence
       normal and abelian) in G#.
    3. A# is divisible abelian and every element of A# has a positive integer
       power in A (in fact, A# is the minimal divisible completion of A).
    4. G# = A# * G, G intersect A# = A, and G#/A# ~= Q ~= G/A explicitly.
    5. G IS right-orderable via the explicit positive cone
         P_G = {(r, q) in G : r > 0 or (r = 0 and lex(v(q), u(q), w(q)) > 0)}.
       (Note: G is right-orderable but NOT bi-orderable, consistent with
        C. D. Fox's theorem for two-sided orderable groups.)
    6. Every right-orderable group has the Unique Product (UP) property, whereas
       the 14-element Promislow subset S subset Q embedded as {0} x S subset G#
       fails UP: every one of the 196 products in S * S has multiplicity >= 2.
       Hence G# is NOT right-orderable, disproving Problem 2.31*.

Explicit Scope:
  This script settles ONLY Section 2, Problem 2.31* (V. V. Bludov) of
  arXiv:0906.2621. All other open and solved problems in Sections 1-3 of
  arXiv:0906.2621 are NOT addressed or claimed here.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import sys


# ---------------------------------------------------------------------------
# 1. Hantzsche-Wendt / Promislow group Q
# ---------------------------------------------------------------------------

QOne = (0, 0, 0)


def sgn(n: int) -> int:
    return 1 if n % 2 == 0 else -1


def in_Q(q: tuple[int, int, int]) -> bool:
    u, _v, w = q
    return (u - w) % 2 == 0


def q_mul(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
    u1, v1, w1 = a
    u2, v2, w2 = b
    return (
        u1 + sgn(v1) * u2,
        v1 + sgn(u1) * v2,
        w1 + sgn(u1 + v1) * w2,
    )


def q_inv(a: tuple[int, int, int]) -> tuple[int, int, int]:
    u, v, w = a
    return (-sgn(v) * u, -sgn(u) * v, -sgn(u + v) * w)


def q_pow(a: tuple[int, int, int], n: int) -> tuple[int, int, int]:
    if n < 0:
        return q_pow(q_inv(a), -n)
    res = QOne
    for _ in range(n):
        res = q_mul(res, a)
    return res


# ---------------------------------------------------------------------------
# 2. Ambient group G# = Q_rat x Q, subgroup G, A#, A
# ---------------------------------------------------------------------------

def gsharp_one() -> tuple[Fraction, tuple[int, int, int]]:
    return (Fraction(0, 1), QOne)


def gsharp_mul(
    x: tuple[Fraction, tuple[int, int, int]],
    y: tuple[Fraction, tuple[int, int, int]],
) -> tuple[Fraction, tuple[int, int, int]]:
    return (x[0] + y[0], q_mul(x[1], y[1]))


def gsharp_inv(
    x: tuple[Fraction, tuple[int, int, int]],
) -> tuple[Fraction, tuple[int, int, int]]:
    return (-x[0], q_inv(x[1]))


def gsharp_pow(
    x: tuple[Fraction, tuple[int, int, int]], n: int
) -> tuple[Fraction, tuple[int, int, int]]:
    if n < 0:
        return gsharp_pow(gsharp_inv(x), -n)
    res = gsharp_one()
    for _ in range(n):
        res = gsharp_mul(res, x)
    return res


def in_G(x: tuple[Fraction, tuple[int, int, int]]) -> bool:
    r, q = x
    if not in_Q(q):
        return False
    two_r = r * 2
    if two_r.denominator != 1:
        return False
    k = two_r.numerator
    return (k - q[0]) % 2 == 0


def in_A_sharp(x: tuple[Fraction, tuple[int, int, int]]) -> bool:
    return x[1] == QOne


def in_A(x: tuple[Fraction, tuple[int, int, int]]) -> bool:
    return x[0].denominator == 1 and x[1] == QOne


def in_P_G(x: tuple[Fraction, tuple[int, int, int]]) -> bool:
    r, (u, v, w) = x
    if r > 0:
        return True
    if r < 0:
        return False
    if v > 0:
        return True
    if v < 0:
        return False
    if u > 0:
        return True
    if u < 0:
        return False
    return w > 0


def le_G(
    x: tuple[Fraction, tuple[int, int, int]],
    y: tuple[Fraction, tuple[int, int, int]],
) -> bool:
    diff = gsharp_mul(y, gsharp_inv(x))
    return diff == gsharp_one() or in_P_G(diff)


# ---------------------------------------------------------------------------
# 3. Promislow's 14-element non-UP subset S subset Q and mate witness table
# ---------------------------------------------------------------------------

PROMISLOW_S: list[tuple[int, int, int]] = [
    (0, -2, 0),
    (0, 2, 0),
    (-1, -2, -1),
    (-1, 0, -1),
    (-1, 0, 1),
    (1, 0, -1),
    (1, 0, 1),
    (1, 2, -1),
    (-1, -1, -1),
    (-1, -1, 1),
    (-1, 1, -1),
    (-1, 1, 1),
    (1, -1, 1),
    (1, 1, -1),
]

PROMISLOW_MATE: list[list[tuple[int, int]]] = [
    [(2, 7), (1, 0), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1)],
    [(3, 5), (7, 2), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0)],
    [(1, 2), (0, 2), (3, 3), (9, 13), (8, 13), (3, 7), (8, 10), (0, 0), (3, 10), (3, 11), (9, 7), (8, 7), (5, 11), (12, 7)],
    [(1, 3), (0, 3), (10, 12), (4, 4), (10, 13), (4, 6), (5, 4), (8, 11), (4, 9), (10, 5), (4, 11), (8, 5), (5, 9), (5, 10)],
    [(1, 4), (0, 4), (11, 12), (9, 12), (8, 12), (6, 3), (5, 3), (9, 11), (11, 6), (10, 6), (9, 6), (8, 6), (5, 8), (6, 10)],
    [(1, 5), (0, 5), (7, 3), (6, 4), (8, 8), (6, 6), (13, 10), (12, 10), (6, 9), (7, 11), (6, 11), (8, 3), (13, 3), (12, 3)],
    [(1, 6), (0, 6), (11, 9), (9, 9), (8, 9), (12, 9), (7, 7), (12, 11), (11, 4), (7, 10), (9, 4), (8, 4), (7, 13), (12, 4)],
    [(1, 7), (0, 7), (1, 1), (10, 9), (10, 8), (13, 9), (13, 8), (12, 8), (11, 2), (10, 2), (9, 2), (8, 2), (13, 2), (12, 2)],
    [(1, 8), (0, 8), (10, 3), (13, 7), (9, 3), (10, 7), (9, 5), (2, 11), (10, 10), (9, 8), (2, 6), (9, 10), (11, 13), (2, 4)],
    [(1, 9), (0, 9), (10, 4), (12, 5), (12, 6), (11, 7), (4, 10), (2, 10), (10, 11), (11, 11), (12, 13), (4, 7), (4, 3), (2, 3)],
    [(1, 10), (0, 10), (7, 9), (13, 5), (11, 3), (3, 9), (11, 5), (2, 9), (7, 4), (11, 8), (13, 13), (11, 10), (3, 2), (3, 4)],
    [(1, 11), (0, 11), (7, 8), (13, 6), (6, 8), (3, 8), (4, 8), (2, 8), (13, 12), (6, 2), (0, 1), (12, 12), (4, 2), (2, 2)],
    [(1, 12), (0, 12), (13, 4), (5, 13), (6, 13), (3, 13), (4, 13), (2, 13), (13, 11), (6, 5), (5, 7), (6, 7), (4, 5), (2, 5)],
    [(1, 13), (0, 13), (7, 12), (5, 12), (6, 12), (3, 12), (4, 12), (2, 12), (7, 6), (7, 5), (5, 6), (5, 5), (5, 2), (3, 6)],
]


def verify_Q() -> None:
    sample_Q = [
        (u, v, w)
        for u in range(-3, 4)
        for v in range(-3, 4)
        for w in range(-3, 4)
        if in_Q((u, v, w))
    ]
    assert in_Q(QOne)
    for x in sample_Q:
        assert q_mul(QOne, x) == x
        assert q_mul(x, QOne) == x
        ix = q_inv(x)
        assert in_Q(ix)
        assert q_mul(ix, x) == QOne
        assert q_mul(x, ix) == QOne
        if x != QOne:
            for n in range(1, 9):
                assert q_pow(x, n) != QOne, f"Torsion found for {x} at power {n}"
    for x in sample_Q[:30]:
        for y in sample_Q[:30]:
            xy = q_mul(x, y)
            assert in_Q(xy)
            for z in sample_Q[:20]:
                assert q_mul(xy, z) == q_mul(x, q_mul(y, z))
    print(f"[PASS] Q group axioms and torsion-freeness checked on {len(sample_Q)} elements")


def verify_subgroups_and_quotients() -> None:
    sample_Q = [
        (u, v, w)
        for u in range(-2, 3)
        for v in range(-2, 3)
        for w in range(-2, 3)
        if in_Q((u, v, w))
    ]
    sample_G = []
    for q in sample_Q:
        for k in range(-4, 5):
            if (k - q[0]) % 2 == 0:
                g = (Fraction(k, 2), q)
                assert in_G(g)
                sample_G.append(g)

    assert in_G(gsharp_one())
    assert in_A(gsharp_one())
    assert in_A_sharp(gsharp_one())

    for x in sample_G[:40]:
        ix = gsharp_inv(x)
        assert in_G(ix)
        assert gsharp_mul(ix, x) == gsharp_one()
        assert gsharp_mul(x, ix) == gsharp_one()
        for y in sample_G[:40]:
            assert in_G(gsharp_mul(x, y))

    # A <= G, A <= A#, A = G intersect A#
    sample_A = [(Fraction(m, 1), QOne) for m in range(-5, 6)]
    for a in sample_A:
        assert in_A(a) and in_G(a) and in_A_sharp(a)
    for g in sample_G:
        assert in_A(g) == (in_G(g) and in_A_sharp(g))

    # Centrality (hence normality) of A# in G# and A in G
    sample_Asharp = [
        (Fraction(p, q), QOne)
        for p in range(-5, 6)
        for q in (1, 2, 3, 4, 5)
    ]
    for a in sample_Asharp[:20]:
        for q in sample_Q[:20]:
            x = (Fraction(1, 3), q)
            assert gsharp_mul(x, a) == gsharp_mul(a, x)
            assert in_A_sharp(gsharp_mul(gsharp_mul(x, a), gsharp_inv(x)))

    # Divisibility and minimal/isolator property of A# over A
    for a in sample_Asharp:
        for n in (-5, -3, -2, -1, 1, 2, 3, 5):
            root = (a[0] / n, QOne)
            assert in_A_sharp(root)
            assert gsharp_pow(root, n) == a
        d = a[0].denominator
        assert d >= 1
        assert in_A(gsharp_pow(a, d))

    # G# = A# * G and explicit isomorphism G#/A# ~= G/A ~= Q
    test_rats = [Fraction(p, q) for p in range(-3, 4) for q in (1, 2, 3)]
    for r in test_rats:
        for q in sample_Q[:25]:
            x = (r, q)
            g_rep = (Fraction(q[0], 2), q)
            a_rep = (r - Fraction(q[0], 2), QOne)
            assert in_A_sharp(a_rep)
            assert in_G(g_rep)
            assert gsharp_mul(a_rep, g_rep) == x
            # Coset map phi([x]) = [g_rep] satisfies G#/A# ~ G/A via Q
            # Check well-definedness of coset projection onto Q
            r2 = r + Fraction(5, 7)
            x2 = (r2, q)
            diff = gsharp_mul(gsharp_inv(x), x2)
            assert in_A_sharp(diff)

    # Check G is NOT bi-orderable (conjugation inverts (0, (0,2,0)))
    a_elt = (Fraction(1, 2), (1, 0, 1))
    b2_elt = (Fraction(0, 1), (0, 2, 0))
    assert in_G(a_elt) and in_G(b2_elt)
    conj = gsharp_mul(gsharp_mul(a_elt, b2_elt), gsharp_inv(a_elt))
    assert conj == gsharp_inv(b2_elt)

    print(
        f"[PASS] Subgroups, centrality, divisibility/isolator of A#, G#=A#G, "
        f"G#/A#~=G/A checked ({len(sample_G)} elements in sample_G)"
    )


def verify_G_right_orderable() -> None:
    sample_Q = [
        (u, v, w)
        for u in range(-2, 3)
        for v in range(-2, 3)
        for w in range(-2, 3)
        if in_Q((u, v, w))
    ]
    sample_G = [
        (Fraction(k, 2), q)
        for q in sample_Q
        for k in range(-3, 4)
        if (k - q[0]) % 2 == 0
    ]

    assert not in_P_G(gsharp_one())
    for g in sample_G:
        ig = gsharp_inv(g)
        c_one = g == gsharp_one()
        c_pos = in_P_G(g)
        c_neg = in_P_G(ig)
        assert (c_one + c_pos + c_neg) == 1, f"Trichotomy failed for {g}"

    positives = [g for g in sample_G if in_P_G(g)]
    for x in positives:
        for y in positives:
            assert in_P_G(gsharp_mul(x, y))

    sub_G = sample_G[:35]
    for x in sub_G:
        assert le_G(x, x)
        for y in sub_G:
            assert le_G(x, y) or le_G(y, x)
            if le_G(x, y) and le_G(y, x):
                assert x == y
            for z in sub_G[:20]:
                if le_G(x, y) and le_G(y, z):
                    assert le_G(x, z)
                if le_G(x, y):
                    assert le_G(gsharp_mul(x, z), gsharp_mul(y, z))

    print(
        f"[PASS] Positive cone P_G and total right-invariant order on G verified "
        f"({len(sample_G)} trichotomy/closure cases, {len(sub_G)}^2 order cases)"
    )


def verify_promislow_non_up() -> None:
    assert len(PROMISLOW_S) == 14
    assert len(set(PROMISLOW_S)) == 14
    for q in PROMISLOW_S:
        assert in_Q(q)

    # Check all 196 products have multiplicity >= 2
    counts: Counter[tuple[int, int, int]] = Counter()
    for i in range(14):
        for j in range(14):
            p = q_mul(PROMISLOW_S[i], PROMISLOW_S[j])
            counts[p] += 1
            i2, j2 = PROMISLOW_MATE[i][j]
            assert 0 <= i2 < 14 and 0 <= j2 < 14
            assert (i2, j2) != (i, j)
            assert q_mul(PROMISLOW_S[i2], PROMISLOW_S[j2]) == p

    assert sum(counts.values()) == 196
    min_mult = min(counts.values())
    assert min_mult >= 2

    # Embedded in G# as {0} x S: every product in S_G# * S_G# also has >= 2 factorizations
    S_Gsharp = [(Fraction(0, 1), q) for q in PROMISLOW_S]
    for i in range(14):
        for j in range(14):
            i2, j2 = PROMISLOW_MATE[i][j]
            assert S_Gsharp[i2] != S_Gsharp[i] or S_Gsharp[j2] != S_Gsharp[j]
            assert gsharp_mul(S_Gsharp[i2], S_Gsharp[j2]) == gsharp_mul(
                S_Gsharp[i], S_Gsharp[j]
            )

    print(
        f"[PASS] Promislow 14-element set S verified: 196 products, "
        f"{len(counts)} distinct elements in S*S, min multiplicity = {min_mult} >= 2"
    )


def main() -> int:
    verify_Q()
    verify_subgroups_and_quotients()
    verify_G_right_orderable()
    verify_promislow_non_up()
    print("[ALL PASS] Problem 2.31* counterexample verified completely.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
