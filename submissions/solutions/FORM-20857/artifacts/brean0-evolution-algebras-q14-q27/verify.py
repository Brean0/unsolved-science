#!/usr/bin/env python3
"""Exact verifier for FORM-20857 (arXiv:2610.22248, Oct 2026, Kaygorodov,
Martín González, Viruel: "Evolution algebras: a survey of results and a list
of open problems").

Settles two clean yes/no open subquestions in Section `sec:questions`:
1. Question 27 (`q:invariants`, 3rd subquestion) -- NEGATIVE:
   "Is the balance independent of the natural basis for arbitrary (possibly
   degenerate) evolution algebras?"
   Counterexample (4D over any field K, verified here over Q and F_p for
   p in {2, 3, 5, 7, 11}):
     e1^2 = e2 + e4, e2^2 = e3, e3^2 = e1, e4^2 = 0, e_i*e_j = 0 (i != j),
     and f1 = e1 + e4, f2 = e2, f3 = e3, f4 = e4.
   Both B = {e1,e2,e3,e4} and B' = {f1,f2,f3,f4} are natural bases of the
   same algebra A, both Gamma(A, B) and Gamma(A, B') are connected loopless
   digraphs with simple underlying undirected graphs, yet b(Gamma(A, B)) = 3
   (mod-3 potential [0, 1, 2, 1] divides all closed walk balances, and the
   3-cycle 0 -> 1 -> 2 -> 0 has balance 3) whereas b(Gamma(A, B')) = 1
   (simple 3-cycle 0 -> 3 <- 2 -> 0 has net balance 1).

2. Question 14 (`q:bases`, 3rd subquestion) -- POSITIVE:
   "Can it [the set of natural bases, up to permutation and scaling, of a
   non-degenerate evolution algebra] be infinite for an algebra whose
   automorphism group is finite?"
   Witness: A_1 = Q^2 with (x1, x2) * (y1, y2) = (0, x1*y1 + x2*y2).
   A_1 is non-degenerate (Ann(A_1) = 0, every natural basis vector has
   nonzero square), every Q-algebra automorphism is id or flip (x1,x2)->(-x1,x2)
   so |Aut(A_1)| = 2, and B_m = {(1, m), (-m, 1)} (m >= 1) is an infinite
   family of natural bases that are pairwise inequivalent up to permutation
   and nonzero scaling (and even modulo Aut(A_1)).

Explicit scope disclaimer:
  All remaining questions and conjectures in arXiv:2610.22248 — namely
  Questions 1-13, Question 14 subquestions 1-2, Questions 15-26, Question 27
  subquestions 1-2, Questions 28-50, and Conjectures 1-9 — are UNADDRESSED
  by this submission.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
import sys
from typing import Callable


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    m = len(B[0])
    k = len(B)
    return [
        [sum((A[i][r] * B[r][j] for r in range(k)), Fraction(0)) for j in range(m)]
        for i in range(n)
    ]


def mat_vec(A: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum((A[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(A))]


def identity_matrix(n: int) -> list[list[Fraction]]:
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def det_small(M: list[list[Fraction]]) -> Fraction:
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    total = Fraction(0)
    for col in range(n):
        minor = [[M[r][c] for c in range(n) if c != col] for r in range(1, n)]
        sign = Fraction(1) if col % 2 == 0 else Fraction(-1)
        total += sign * M[0][col] * det_small(minor)
    return total


# ---------------------------------------------------------------------------
# Part 1: Question 27 (q:invariants, 3rd subquestion) -- NEGATIVE
# ---------------------------------------------------------------------------

def mul_q27(x: list[Fraction], y: list[Fraction]) -> list[Fraction]:
    """Product in A_Q27: e1^2=e2+e4, e2^2=e3, e3^2=e1, e4^2=0."""
    return [
        x[2] * y[2],
        x[0] * y[0],
        x[1] * y[1],
        x[0] * y[0],
    ]


def mul_q27_mod_p(x: list[int], y: list[int], p: int) -> list[int]:
    return [
        (x[2] * y[2]) % p,
        (x[0] * y[0]) % p,
        (x[1] * y[1]) % p,
        (x[0] * y[0]) % p,
    ]


def check_simple_undirected_and_connected(edges: set[tuple[int, int]], n: int) -> None:
    for u, v in edges:
        assert u != v, f"Loop found at {u}"
        assert (v, u) not in edges, f"2-cycle found between {u} and {v}"
    adj: dict[int, set[int]] = {i: set() for i in range(n)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    seen = {0}
    queue = [0]
    while queue:
        cur = queue.pop()
        for nxt in adj[cur]:
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    assert len(seen) == n, f"Underlying graph not connected: reached {seen}"


def simple_cycle_balances(edges: set[tuple[int, int]], n: int) -> list[tuple[tuple, int]]:
    """Find all undirected simple cycles up to canonical start and return (cycle, |balance|)."""
    adj: dict[int, list[tuple[int, int]]] = {i: [] for i in range(n)}
    for u, v in sorted(edges):
        adj[u].append((v, 1))
        adj[v].append((u, -1))
    found: dict[tuple, int] = {}

    def dfs(start: int, cur: int, path: list[int], weight: int) -> None:
        for nxt, w in adj[cur]:
            if nxt == start and len(path) >= 3:
                rev = tuple([path[0]] + list(reversed(path[1:])))
                key = min(tuple(path), rev)
                if key not in found:
                    found[key] = abs(weight + w)
            elif nxt > start and nxt not in path:
                dfs(start, nxt, path + [nxt], weight + w)

    for s in range(n):
        dfs(s, s, [s], 0)
    return sorted(found.items())


def all_closed_walk_balances_up_to(
    edges: set[tuple[int, int]], n: int, max_len: int
) -> set[int]:
    adj: dict[int, list[tuple[int, int]]] = {i: [] for i in range(n)}
    for u, v in edges:
        adj[u].append((v, 1))
        adj[v].append((u, -1))
    balances: set[int] = {0}

    def walk(start: int, cur: int, rem: int, weight: int) -> None:
        if cur == start:
            balances.add(abs(weight))
        if rem == 0:
            return
        for nxt, w in adj[cur]:
            walk(start, nxt, rem - 1, weight + w)

    for s in range(n):
        walk(s, s, max_len, 0)
    return balances


def verify_question_27() -> dict[str, object]:
    # Standard basis B = [e1, e2, e3, e4]
    B = identity_matrix(4)
    # Alternate basis B' = [e1+e4, e2, e3, e4] (columns of P)
    P = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(1)],
    ]
    P_inv = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(-1), Fraction(0), Fraction(0), Fraction(1)],
    ]
    assert det_small(P) == Fraction(1)
    assert mat_mul(P, P_inv) == identity_matrix(4)
    assert mat_mul(P_inv, P) == identity_matrix(4)

    # Basis vectors B' as list of vectors (columns of P)
    Bp = [[P[r][c] for r in range(4)] for c in range(4)]

    # Verify both B and B' satisfy e_i * e_j = 0 for i != j, and e4 in Ann(A)
    for i in range(4):
        assert mul_q27(B[3], B[i]) == [Fraction(0)] * 4
        for j in range(4):
            if i != j:
                assert mul_q27(B[i], B[j]) == [Fraction(0)] * 4
                assert mul_q27(Bp[i], Bp[j]) == [Fraction(0)] * 4

    # Structure matrices M_B and M_Bp: f_i^2 = sum_j M[i][j] f_j
    M_B = [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    ]
    M_Bp = [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(-1)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    ]
    for i in range(4):
        lhs_B = mul_q27(B[i], B[i])
        rhs_B = [sum((M_B[i][j] * B[j][r] for j in range(4)), Fraction(0)) for r in range(4)]
        assert lhs_B == rhs_B
        lhs_Bp = mul_q27(Bp[i], Bp[i])
        rhs_Bp = [sum((M_Bp[i][j] * Bp[j][r] for j in range(4)), Fraction(0)) for r in range(4)]
        assert lhs_Bp == rhs_Bp

    edges_B = {(i, j) for i in range(4) for j in range(4) if M_B[i][j] != 0}
    edges_Bp = {(i, j) for i in range(4) for j in range(4) if M_Bp[i][j] != 0}
    assert edges_B == {(0, 1), (0, 3), (1, 2), (2, 0)}
    assert edges_Bp == {(0, 1), (0, 3), (1, 2), (2, 0), (2, 3)}

    check_simple_undirected_and_connected(edges_B, 4)
    check_simple_undirected_and_connected(edges_Bp, 4)

    # Check mod-3 potential on Gamma(A, B)
    pot = [0, 1, 2, 1]
    for u, v in edges_B:
        assert (pot[v] - pot[u]) % 3 == 1

    cycles_B = simple_cycle_balances(edges_B, 4)
    cycles_Bp = simple_cycle_balances(edges_Bp, 4)
    gcd_B = math.gcd(*(b for _, b in cycles_B))
    gcd_Bp = math.gcd(*(b for _, b in cycles_Bp))
    assert gcd_B == 3
    assert gcd_Bp == 1

    walks_B = all_closed_walk_balances_up_to(edges_B, 4, 8)
    walks_Bp = all_closed_walk_balances_up_to(edges_Bp, 4, 8)
    assert all(w % 3 == 0 for w in walks_B) and 3 in walks_B
    assert 1 in walks_Bp

    # Verify the same counterexample holds over F_p for primes p in {2, 3, 5, 7, 11}
    for p in (2, 3, 5, 7, 11):
        B_p = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
        Bp_p = [[int(P[r][c]) % p for r in range(4)] for c in range(4)]
        M_Bp_p = [[int(M_Bp[i][j]) % p for j in range(4)] for i in range(4)]
        for i in range(4):
            for j in range(4):
                if i != j:
                    assert mul_q27_mod_p(Bp_p[i], Bp_p[j], p) == [0, 0, 0, 0]
            lhs = mul_q27_mod_p(Bp_p[i], Bp_p[i], p)
            rhs = [sum(M_Bp_p[i][j] * Bp_p[j][r] for j in range(4)) % p for r in range(4)]
            assert lhs == rhs
        edges_Bp_p = {(i, j) for i in range(4) for j in range(4) if M_Bp_p[i][j] != 0}
        assert edges_Bp_p == edges_Bp

    return {
        "q27_status": "NEGATIVE",
        "edges_B": sorted(edges_B),
        "edges_Bp": sorted(edges_Bp),
        "cycles_B": cycles_B,
        "cycles_Bp": cycles_Bp,
        "balance_B": gcd_B,
        "balance_Bp": gcd_Bp,
    }


# ---------------------------------------------------------------------------
# Part 2: Question 14 (q:bases, 3rd subquestion) -- POSITIVE
# ---------------------------------------------------------------------------

def mul_a1(x: list[Fraction], y: list[Fraction]) -> list[Fraction]:
    """Product in A_1 = Q^2: (x1, x2) * (y1, y2) = (0, x1*y1 + x2*y2)."""
    return [Fraction(0), x[0] * y[0] + x[1] * y[1]]


def is_algebra_auto_a1(M: list[list[Fraction]]) -> bool:
    if det_small(M) == 0:
        return False
    # Bilinear check on basis pairs (e_i, e_j)
    std = identity_matrix(2)
    for i in range(2):
        for j in range(2):
            lhs = mat_vec(M, mul_a1(std[i], std[j]))
            rhs = mul_a1(mat_vec(M, std[i]), mat_vec(M, std[j]))
            if lhs != rhs:
                return False
    return True


def basis_m(m: int) -> list[list[Fraction]]:
    return [
        [Fraction(1), Fraction(m)],
        [Fraction(-m), Fraction(1)],
    ]


def equiv_mod_perm_scaling(B: list[list[Fraction]], C: list[list[Fraction]]) -> bool:
    for perm in ((0, 1), (1, 0)):
        ok = True
        for i in range(2):
            v = B[perm[i]]
            w = C[i]
            # Check w = lam * v for some nonzero scalar lam
            if v[0] != 0:
                lam = w[0] / v[0]
                if lam == 0 or [lam * v[0], lam * v[1]] != w:
                    ok = False
                    break
            elif v[1] != 0:
                lam = w[1] / v[1]
                if lam == 0 or [lam * v[0], lam * v[1]] != w:
                    ok = False
                    break
            else:
                ok = False
                break
        if ok:
            return True
    return False


def verify_question_14() -> dict[str, object]:
    # 1. Verify A_1 is non-degenerate: Ann(A_1) = 0 and standard basis squares nonzero
    e1 = [Fraction(1), Fraction(0)]
    e2 = [Fraction(0), Fraction(1)]
    assert mul_a1(e1, e2) == [Fraction(0), Fraction(0)]
    assert mul_a1(e1, e1) == e2 != [Fraction(0), Fraction(0)]
    assert mul_a1(e2, e2) == e2 != [Fraction(0), Fraction(0)]
    # Check annihilator equations: x*e1 = (0, x1) = 0 and x*e2 = (0, x2) = 0 => x = 0
    for x1 in range(-3, 4):
        for x2 in range(-3, 4):
            x = [Fraction(x1), Fraction(x2)]
            if mul_a1(x, e1) == [Fraction(0), Fraction(0)] and mul_a1(x, e2) == [Fraction(0), Fraction(0)]:
                assert x == [Fraction(0), Fraction(0)]

    # 2. Verify Aut(A_1) = {id, flip} of order 2
    M_id = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    M_flip = [[Fraction(-1), Fraction(0)], [Fraction(0), Fraction(1)]]
    assert is_algebra_auto_a1(M_id)
    assert is_algebra_auto_a1(M_flip)
    assert M_id != M_flip
    assert mat_mul(M_flip, M_flip) == M_id

    # Exhaustive check over small rational entries that no other matrix is an automorphism
    small_q = [Fraction(-2), Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2)]
    found_autos: list[list[list[Fraction]]] = []
    for c, a, d, b in itertools.product(small_q, repeat=4):
        M = [[c, a], [d, b]]
        if is_algebra_auto_a1(M):
            found_autos.append(M)
    assert found_autos == [M_flip, M_id] or found_autos == [M_id, M_flip]
    assert len(found_autos) == 2

    # Also verify algebraically: for M = [[c, a], [d, b]],
    # M(u^2) = M(u)^2 => (a, b) = (0, a^2 + b^2) => a=0, b in {0,1}; det!=0 => b=1.
    # M(e1*u) = M(e1)*M(u) => (0, 0) = (0, d) => d=0.
    # M(e1^2) = M(e1)^2 => (0, 1) = (0, c^2) => c in {-1, 1}.
    for c in (Fraction(-1), Fraction(1)):
        M = [[c, Fraction(0)], [Fraction(0), Fraction(1)]]
        assert is_algebra_auto_a1(M)

    # 3. Verify B_m for m = 1 to 50 are valid natural bases and pairwise inequivalent
    max_m = 50
    bases = {m: basis_m(m) for m in range(1, max_m + 1)}
    for m, Bm in bases.items():
        # Matrix with columns Bm[0], Bm[1]
        Pm = [[Bm[0][0], Bm[1][0]], [Bm[0][1], Bm[1][1]]]
        d = det_small(Pm)
        assert d == Fraction(1 + m * m) and d > 0
        Pm_inv = [
            [Fraction(1, 1 + m * m), Fraction(m, 1 + m * m)],
            [Fraction(-m, 1 + m * m), Fraction(1, 1 + m * m)],
        ]
        assert mat_mul(Pm, Pm_inv) == identity_matrix(2)
        assert mat_mul(Pm_inv, Pm) == identity_matrix(2)
        assert mul_a1(Bm[0], Bm[1]) == [Fraction(0), Fraction(0)]
        assert mul_a1(Bm[1], Bm[0]) == [Fraction(0), Fraction(0)]
        # Verify v1^2 = v2^2 = m * v1 + 1 * v2 != 0
        expected_sq = [Fraction(m) * Bm[0][r] + Fraction(1) * Bm[1][r] for r in range(2)]
        assert expected_sq == [Fraction(0), Fraction(1 + m * m)]
        assert mul_a1(Bm[0], Bm[0]) == expected_sq
        assert mul_a1(Bm[1], Bm[1]) == expected_sq

    # Pairwise inequivalence up to permutation and scaling (and even up to Aut(A_1))
    for m in range(1, max_m + 1):
        for k in range(m + 1, max_m + 1):
            assert not equiv_mod_perm_scaling(bases[m], bases[k])
            flipped_m = [mat_vec(M_flip, bases[m][0]), mat_vec(M_flip, bases[m][1])]
            assert not equiv_mod_perm_scaling(flipped_m, bases[k])

    return {
        "q14_status": "POSITIVE",
        "aut_order": len(found_autos),
        "verified_bases_count": max_m,
        "verified_pairs": max_m * (max_m - 1) // 2,
    }


def main() -> int:
    r27 = verify_question_27()
    r14 = verify_question_14()
    print("FORM-20857 exact verification PASSED")
    print(f"  Question 27 (q:invariants, subq 3): {r27['q27_status']} "
          f"(balance(Gamma(A,B))={r27['balance_B']} != balance(Gamma(A,B'))={r27['balance_Bp']})")
    print(f"  Question 14 (q:bases, subq 3):      {r14['q14_status']} "
          f"(|Aut(A_1)|={r14['aut_order']}, {r14['verified_bases_count']} bases / "
          f"{r14['verified_pairs']} pairs inequivalent)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
