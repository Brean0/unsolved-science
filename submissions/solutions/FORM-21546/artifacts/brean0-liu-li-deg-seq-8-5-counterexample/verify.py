#!/usr/bin/env python3
"""Exact Python 3 stdlib verifier for FORM-21546.

Source paper:
  Lele Liu and Bo Ning, "Unsolved Problems in Spectral Graph Theory",
  arXiv:2305.10290 (work/papers/FORM-21546/tex/main.tex).

Exact problem settled:
  Disproof of the Liu-Li Degree-Sequence Conjecture ([Liu-Li2008], Section 10,
  lines 610-619 of tex/main.tex):
    "Let 3 <= Delta <= n - 2 and G in G(n, Delta) [connected nonregular n-vertex
     graphs with maximum degree Delta attaining the maximum spectral radius].
     Then G has degree sequence (Delta, Delta, [n-1 copies], delta), where
     delta = Delta - 1 if n * Delta is odd, and delta = Delta - 2 if n * Delta is even."

Proof summary at minimal Delta = 5 case (n, Delta) = (8, 5):
  1. Parameters n = 8, Delta = 5 satisfy 3 <= 5 <= 8 - 2 = 6, and n * Delta = 40
     is even, so Liu-Li predicts degree sequence (5, 5, 5, 5, 5, 5, 5, 3) = (5^7, 3).
  2. Explicit counterexample graph A_571 on 8 vertices has degree sequence
     (1, 5, 5, 5, 5, 5, 5, 5), is connected and nonregular with Delta(A_571) = 5.
     For witness v = (10, 59, 59, 58, 58, 58, 58, 49):
       v^T v = 22919,  v^T A_571 v = 112342,
       10 * 112342 = 1123420 > 1123031 = 49 * 22919,
     so lambda_1(A_571) >= 112342 / 22919 > 49 / 10.
     Moreover, the exact characteristic polynomial p(t) = det(t I - A_571) satisfies
     p(49/10) = -27065510199/100000000 < 0 < 16800 = p(5) and p(u + 5) has all
     strictly positive coefficients, confirming lambda_1(A_571) in (49/10, 5).
  3. Upper bound for ALL 8-vertex graphs H with degree sequence (5^7, 3):
     Partition V(H) = {u0} union U union W where deg(u0) = 3, U = N_H(u0) (|U| = 3),
     and W = V setminus ({u0} union U) (|W| = 4). Using positive Schur weights
     x_{u0} = 570, x_u = 931 (u in U), x_w = 980 (w in W), every vertex satisfies
     10 * (H x)_i <= 49 * x_i, yielding 10 * y^T H y <= 49 * y^T y for all y.
     Exhaustively enumerating all 75 canonical-labeled (5^7, 3) graphs (confirmed
     by two independent enumerations) additionally verifies exact rational LDL^T
     positivity of (49/10) I - H and strict positivity of all Taylor coefficients
     of det((u + 49/10) I - H), so every eigenvalue mu of every (5^7, 3) graph
     satisfies mu < 49/10 < lambda_1(A_571).
  4. Since the finite candidate class C(8, 5) is nonempty (containing A_571), G(8, 5)
     is nonempty, and no G in G(8, 5) can have degree sequence (5^7, 3).

Explicit scope (what IS settled vs. what is NOT claimed):
  - SETTLED: The Liu-Li Degree-Sequence Conjecture ([Liu-Li2008], Sec. 10,
    lines 610-619) is FALSE at (n, Delta) = (8, 5).
  - NOT CLAIMED: No claim is made about Conjecture 3 (Liu [Liu2022],
    conj:new-degree-sequence), Gregory's Conjecture (Conjecture 10), nor any other
    conjectures or problems in arXiv:2305.10290 (Conjectures 1-24 and Problems 1-11
    outside the specific Liu-Li conjecture at (8, 5)). Nor is uniqueness of A_571
    in G(8, 5) claimed or required.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import sys


N_VERTICES = 8
DELTA = 5
BOUND = Fraction(49, 10)

A571_EDGES: tuple[tuple[int, int], ...] = (
    (0, 7),
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 3), (2, 4), (2, 5), (2, 6),
    (3, 5), (3, 6), (3, 7),
    (4, 5), (4, 6), (4, 7),
    (5, 7),
    (6, 7),
)

WITNESS_V: tuple[int, ...] = (10, 59, 59, 58, 58, 58, 58, 49)


def adj_from_edges(n: int, edges: list[tuple[int, int]] | tuple[tuple[int, int], ...]) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        assert adj[u][v] == 0 and adj[v][u] == 0
        adj[u][v] = 1
        adj[v][u] = 1
    return adj


def verify_simple_graph(adj: list[list[int]]) -> None:
    n = len(adj)
    for i in range(n):
        assert adj[i][i] == 0, f"self-loop at {i}"
        for j in range(n):
            assert adj[i][j] in (0, 1), f"non-0/1 entry at ({i}, {j})"
            assert adj[i][j] == adj[j][i], f"asymmetric entry at ({i}, {j})"


def is_connected(adj: list[list[int]]) -> bool:
    n = len(adj)
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in range(n):
            if adj[u][v] and v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def degrees(adj: list[list[int]]) -> list[int]:
    return [sum(row) for row in adj]


def quad_form_int(adj: list[list[int]], vec: tuple[int, ...] | list[int]) -> int:
    n = len(adj)
    return sum(adj[i][j] * vec[i] * vec[j] for i in range(n) for j in range(n))


def norm_sq_int(vec: tuple[int, ...] | list[int]) -> int:
    return sum(x * x for x in vec)


def mat_mul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def char_poly_int(adj: list[list[int]]) -> list[int]:
    """Exact coefficients [c_0, c_1, ..., c_n] of det(t*I - A) via Faddeev-LeVerrier."""
    n = len(adj)
    c = [0] * (n + 1)
    c[n] = 1
    m = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        am = mat_mul_int(adj, m)
        m = [[am[i][j] + (c[n - k + 1] if i == j else 0) for j in range(n)] for i in range(n)]
        am2 = mat_mul_int(adj, m)
        tr = sum(am2[i][i] for i in range(n))
        assert tr % k == 0
        c[n - k] = -tr // k
    return c


def eval_poly_frac(coeffs: list[int], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for ck in reversed(coeffs):
        acc = acc * x + ck
    return acc


def shift_poly_frac(coeffs: list[int], a: Fraction) -> list[Fraction]:
    """Exact coefficients of p(u + a) as a polynomial in u."""
    n = len(coeffs) - 1
    out = [Fraction(0)] * (n + 1)
    for k, ck in enumerate(coeffs):
        row = [Fraction(1)]
        for _ in range(k):
            nxt = [Fraction(0)] * (len(row) + 1)
            for j, val in enumerate(row):
                nxt[j] += val * a
                nxt[j + 1] += val
            row = nxt
        for j, val in enumerate(row):
            out[j] += ck * val
    return out


def ldlt_strictly_positive(mat: list[list[Fraction]]) -> list[Fraction]:
    """Exact rational LDL^T factorization; raises AssertionError if any pivot <= 0."""
    n = len(mat)
    l_mat = [[Fraction(0)] * n for _ in range(n)]
    d_vec = [Fraction(0)] * n
    for i in range(n):
        l_mat[i][i] = Fraction(1)
        diag_sub = sum(l_mat[i][k] * l_mat[i][k] * d_vec[k] for k in range(i))
        d_vec[i] = mat[i][i] - diag_sub
        assert d_vec[i] > 0, f"non-positive LDL^T pivot at index {i}: {d_vec[i]}"
        for j in range(i + 1, n):
            off_sub = sum(l_mat[j][k] * l_mat[i][k] * d_vec[k] for k in range(i))
            l_mat[j][i] = (mat[j][i] - off_sub) / d_vec[i]
    # Reconstruct L D L^T and confirm exact equality with mat
    for i in range(n):
        for j in range(n):
            recon = sum(l_mat[i][k] * d_vec[k] * l_mat[j][k] for k in range(n))
            assert recon == mat[i][j], f"LDL^T reconstruction mismatch at ({i}, {j})"
    return d_vec


def check_parameters() -> None:
    assert 3 <= DELTA <= N_VERTICES - 2, "Liu-Li hypothesis 3 <= Delta <= n - 2 violated"
    assert (N_VERTICES * DELTA) % 2 == 0, "Expected even n * Delta"
    predicted_delta = DELTA - 2
    assert predicted_delta == 3
    print(f"[PASS] Parameters (n={N_VERTICES}, Delta={DELTA}): 3 <= {DELTA} <= {N_VERTICES - 2}, "
          f"n*Delta={N_VERTICES * DELTA} even => Liu-Li predicts deg seq (5^7, 3).")


def check_a571() -> None:
    adj = adj_from_edges(N_VERTICES, A571_EDGES)
    verify_simple_graph(adj)
    assert is_connected(adj), "A_571 must be connected"
    degs = degrees(adj)
    assert degs == [1, 5, 5, 5, 5, 5, 5, 5], f"unexpected degrees: {degs}"
    assert max(degs) == DELTA
    assert len(set(degs)) > 1, "A_571 must be nonregular"

    assert any(x != 0 for x in WITNESS_V)
    vv = norm_sq_int(WITNESS_V)
    vav = quad_form_int(adj, WITNESS_V)
    assert vv == 22919, f"expected v^T v = 22919, got {vv}"
    assert vav == 112342, f"expected v^T A v = 112342, got {vav}"
    assert 10 * vav == 1123420
    assert 49 * vv == 1123031
    assert 10 * vav > 49 * vv
    rq = Fraction(vav, vv)
    assert rq > BOUND

    cp = char_poly_int(adj)
    p_at_bound = eval_poly_frac(cp, BOUND)
    p_at_5 = eval_poly_frac(cp, Fraction(5))
    assert p_at_bound == Fraction(-27065510199, 100000000) and p_at_bound < 0
    assert p_at_5 == Fraction(16800) and p_at_5 > 0
    shifted_5 = shift_poly_frac(cp, Fraction(5))
    assert all(coeff > 0 for coeff in shifted_5), f"expected all shifted coeffs > 0: {shifted_5}"

    print(f"[PASS] A_571: connected, degs={degs}, nonregular, Delta=5.")
    print(f"[PASS] A_571 Rayleigh witness: v^T A v / v^T v = {vav}/{vv} > {BOUND} "
          f"(margin {10 * vav - 49 * vv}/10/vv).")
    print(f"[PASS] A_571 char poly: p(49/10) = {p_at_bound} < 0 < {p_at_5} = p(5), "
          f"all Taylor coeffs at 5 positive => lambda_1(A_571) in (49/10, 5).")


def check_abstract_schur_inequalities() -> None:
    x_u0, x_u, x_w = 570, 931, 980
    # Vertex u0 (3 neighbors, all in U)
    assert 10 * (3 * x_u) <= 49 * x_u0
    # Vertex u in U (neighbor u0, a neighbors in U, b neighbors in W; a <= 2, b <= 4, a + b = 4)
    for a in range(3):
        b = 4 - a
        assert 0 <= b <= 4
        lhs = 10 * (x_u0 + a * x_u + b * x_w)
        rhs = 49 * x_u
        assert lhs <= rhs
    # Vertex w in W (c neighbors in U, d neighbors in W; c <= 3, d <= 3, c + d = 5)
    for d in range(4):
        c = 5 - d
        if c > 3:
            continue
        assert 0 <= c <= 3
        lhs = 10 * (c * x_u + d * x_w)
        rhs = 49 * x_w
        assert lhs <= rhs
    print("[PASS] Abstract Schur inequalities verified for all valid (a,b) and (c,d) neighborhoods "
          "with weights (570, 931, 980).")


def enumerate_canonical_573_constructive() -> list[tuple[tuple[int, ...], ...]]:
    """Method 1: Enumerate all labeled (5^7, 3) graphs with u0 = 0 and N(0) = {1, 2, 3}."""
    results: list[tuple[tuple[int, ...], ...]] = []
    pairs_w = list(itertools.combinations([4, 5, 6, 7], 2))
    for w_mask in range(1 << len(pairs_w)):
        deg_w = {w: 0 for w in (4, 5, 6, 7)}
        edges_w: list[tuple[int, int]] = []
        for idx, (u, v) in enumerate(pairs_w):
            if (w_mask >> idx) & 1:
                edges_w.append((u, v))
                deg_w[u] += 1
                deg_w[v] += 1
        need_u = {w: 5 - deg_w[w] for w in (4, 5, 6, 7)}
        if any(c < 0 or c > 3 for c in need_u.values()):
            continue
        choices = [list(itertools.combinations([1, 2, 3], need_u[w])) for w in (4, 5, 6, 7)]
        for prod in itertools.product(*choices):
            deg_uw = {1: 0, 2: 0, 3: 0}
            edges_uw: list[tuple[int, int]] = []
            for w, nbrs in zip((4, 5, 6, 7), prod):
                for u in nbrs:
                    deg_uw[u] += 1
                    edges_uw.append((u, w))
            need_in_u = {u: 4 - deg_uw[u] for u in (1, 2, 3)}
            if any(d < 0 or d > 2 for d in need_in_u.values()):
                continue
            d1, d2, d3 = need_in_u[1], need_in_u[2], need_in_u[3]
            if (d1 + d2 + d3) % 2 != 0:
                continue
            x12 = (d1 + d2 - d3) // 2
            x13 = (d1 + d3 - d2) // 2
            x23 = (d2 + d3 - d1) // 2
            if not all(x in (0, 1) for x in (x12, x13, x23)):
                continue
            edges_u = [e for flag, e in zip((x12, x13, x23), ((1, 2), (1, 3), (2, 3))) if flag]
            adj = adj_from_edges(N_VERTICES, [(0, 1), (0, 2), (0, 3)] + edges_w + edges_uw + edges_u)
            results.append(tuple(tuple(row) for row in adj))
    return results


def enumerate_canonical_573_complement() -> list[tuple[tuple[int, ...], ...]]:
    """Method 2: Independent enumeration via 5-edge complement graphs on {1..7}."""
    results: list[tuple[tuple[int, ...], ...]] = []
    pairs_17 = list(itertools.combinations(range(1, 8), 2))
    # Inside {1..7}, vertices 1,2,3 have deg 4 (complement deg 2) and 4,5,6,7 have deg 5 (complement deg 1).
    # Total complement edges on {1..7} = (2+2+2+1+1+1+1) / 2 = 5.
    target_comp_deg = {1: 2, 2: 2, 3: 2, 4: 1, 5: 1, 6: 1, 7: 1}
    for comp_edges in itertools.combinations(pairs_17, 5):
        cdeg = {v: 0 for v in range(1, 8)}
        for u, v in comp_edges:
            cdeg[u] += 1
            cdeg[v] += 1
        if cdeg != target_comp_deg:
            continue
        comp_set = {frozenset((u, v)) for u, v in comp_edges}
        edges = [(0, 1), (0, 2), (0, 3)] + [
            (u, v) for u, v in pairs_17 if frozenset((u, v)) not in comp_set
        ]
        adj = adj_from_edges(N_VERTICES, edges)
        results.append(tuple(tuple(row) for row in adj))
    return results


def check_all_573_graphs() -> None:
    graphs_1 = enumerate_canonical_573_constructive()
    graphs_2 = enumerate_canonical_573_complement()
    assert len(graphs_1) == 75, f"expected 75 canonical (5^7, 3) graphs, got {len(graphs_1)}"
    assert set(graphs_1) == set(graphs_2), "two independent enumerations disagreed"

    schur_x = [570, 931, 931, 931, 980, 980, 980, 980]
    distinct_polys: set[tuple[int, ...]] = set()
    min_det = None

    for mat_t in graphs_1:
        adj = [list(row) for row in mat_t]
        verify_simple_graph(adj)
        assert is_connected(adj)
        assert degrees(adj) == [3, 5, 5, 5, 5, 5, 5, 5]

        # 1. Exact Schur check on this graph
        for i in range(N_VERTICES):
            hx_i = sum(adj[i][j] * schur_x[j] for j in range(N_VERTICES))
            assert 10 * hx_i <= 49 * schur_x[i]

        # 2. Exact rational LDL^T check on (49/10)I - H
        m_mat = [
            [BOUND if i == j else Fraction(-adj[i][j]) for j in range(N_VERTICES)]
            for i in range(N_VERTICES)
        ]
        pivots = ldlt_strictly_positive(m_mat)
        det_val = Fraction(1)
        for d in pivots:
            det_val *= d
        if min_det is None or det_val < min_det:
            min_det = det_val

        # 3. Exact characteristic polynomial shift at 49/10
        cp = char_poly_int(adj)
        distinct_polys.add(tuple(cp))
        shifted = shift_poly_frac(cp, BOUND)
        assert all(c > 0 for c in shifted), f"shifted char poly not strictly positive: {shifted}"
        assert shifted[0] == det_val

    assert len(distinct_polys) == 3, f"expected 3 distinct char polys, got {len(distinct_polys)}"
    assert min_det == Fraction(784932497701, 100000000)
    print(f"[PASS] Enumerated all {len(graphs_1)} canonical (5^7, 3) graphs (confirmed by 2 independent methods; "
          f"{8 * 35 * len(graphs_1)} total labeled graphs).")
    print(f"[PASS] All 75 graphs: connected, Schur test <= 49/10, exact LDL^T((49/10)I - H) > 0, "
          f"all Taylor coeffs at 49/10 > 0, min det((49/10)I - H) = {min_det}.")


def main() -> int:
    check_parameters()
    check_a571()
    check_abstract_schur_inequalities()
    check_all_573_graphs()
    print("[VERIFIED] Liu-Li Degree-Sequence Conjecture refuted at (n, Delta) = (8, 5).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
