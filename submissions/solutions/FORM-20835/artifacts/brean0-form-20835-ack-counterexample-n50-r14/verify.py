#!/usr/bin/env python3
"""Exact stdlib-only verifier disproving Problem 1.2 (ACK Row-Space Conjecture) in arXiv:2611.08244.

Paper:
  K. Kranthi Priya and K. C. Sivakumar,
  "Open Problems on the Null Space and Image Space of the Adjacency Matrix",
  https://arxiv.org/abs/2611.08244

Target Problem:
  Problem 1.2 (\\label{conj2}, ACK Row-Space Conjecture):
  "Given any graph G with at least one edge, there exists a nonzero (0, 1)-vector
   in the row space of its adjacency matrix A (over the real numbers), which does
   not occur as a row of A."

Proof Summary:
  We construct an explicit simple connected graph G on n = 50 vertices (551 edges)
  of rank r = 14 via an invertible 14 x 14 induced subgraph A_11 (det = -9) and
  36 Schur-complement extensions S subset of {0,1}^14. Using exact rational arithmetic
  (fractions.Fraction, zero floating point), we verify:
    1. A is a valid simple graph (symmetric, zero-diagonal, (0,1)-valued, 551 edges).
    2. All Theorem 2.5 necessary conditions hold (connected, diameter 3, non-regular
       with degrees in [11, 32], non-bipartite, every vertex and edge in a triangle,
       core graph, 0 is a main eigenvalue, all 50 rows distinct).
    3. Exact RREF over Q gives rank(A) = 14 and nullity(A) = 36, and yields an exact
       reduced integer pivot certificate B_u * A_{P,:} = d_u * A_{14+u,:} with d_u in {1, 3}
       (and uniformly B_raw * A_{P,:} = 9 * A_{\\bar{P},:}).
    4. Exhaustive enumeration of all 2^14 = 16,384 Boolean assignments on the 14 pivot
       coordinates proves R(A) intersect {0,1}^50 = {0} union Rows(A) (51 vectors total,
       0 extra nonzero (0,1)-vectors). Since A is rational, R_R(A) intersect {0,1}^50
       equals R_Q(A) intersect {0,1}^50.
    5. A pruned branch-and-bound Boolean tree (807 nodes) independently certifies the
       same exhaustive exclusion.

Explicit Scope:
  - Settled: Problem 1.2 (ACK Row-Space Conjecture) is DISPROVED by a 50-vertex, rank-14
    counterexample (strictly smaller than n = 52).
  - Unaddressed (NOT claimed): Problem 1.1 ({-1,0,1}-basis of null space), m(r) = n(r),
    strict monotonicity of m(r), and the Collatz-Sinogowitz problem.
"""
from __future__ import annotations

import math
import sys
from collections import deque
from fractions import Fraction

R = 14
S = 36
N = R + S  # 50

A11_STR = [
    "01001100110100",
    "10000110001100",
    "00000011010010",
    "00001111000000",
    "10010001101010",
    "11010001000010",
    "01110001111010",
    "00111110001110",
    "10001010001101",
    "10100010001011",
    "01001011110111",
    "11000001101010",
    "00101111011100",
    "00000000111000",
]

S_MASKS = [
    38, 2606, 8900, 6035, 7896, 8206, 12547, 8075, 10322, 10816, 5104, 7289,
    1780, 7954, 2802, 3820, 3172, 7998, 9415, 5329, 8403, 7694, 6027, 3776,
    4080, 1920, 5379, 14403, 4902, 1540, 4864, 7177, 13633, 3700, 1124, 4992,
]


def exact_inv_and_det(mat: list[list[int]]) -> tuple[list[list[Fraction]], Fraction]:
    """Compute exact inverse and determinant over Q using Gauss-Jordan elimination."""
    n = len(mat)
    aug = [
        [Fraction(mat[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for row in range(col, n):
            if aug[row][col] != 0:
                piv = row
                break
        if piv is None:
            raise AssertionError("Matrix is singular")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        pv = aug[col][col]
        det *= pv
        aug[col] = [x / pv for x in aug[col]]
        for row in range(n):
            if row != col and aug[row][col] != 0:
                fac = aug[row][col]
                aug[row] = [aug[row][j] - fac * aug[col][j] for j in range(2 * n)]
    inv = [row[n:] for row in aug]
    # Verify A * inv == I
    for i in range(n):
        for j in range(n):
            val = sum(Fraction(mat[i][k]) * inv[k][j] for k in range(n))
            assert val == (Fraction(1) if i == j else Fraction(0))
    return inv, det


def exact_rref(mat: list[list[int]]) -> tuple[list[list[Fraction]], list[int]]:
    """Compute exact RREF and pivot columns over Q."""
    m = len(mat)
    n = len(mat[0])
    M = [[Fraction(mat[i][j]) for j in range(n)] for i in range(m)]
    piv_cols: list[int] = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(n)]
        piv_cols.append(c)
        r += 1
    return M, piv_cols


def build_bnb_tree(B_red: list[list[int]], D_red: list[int]):
    """Build the adaptive interval-pruned branch-and-bound tree over {0,1}^R."""

    def row_bounds(u: int, assign: list[int | None]) -> tuple[int, int]:
        lo = hi = 0
        for i in range(R):
            b = B_red[u][i]
            a = assign[i]
            if a is None:
                if b < 0:
                    lo += b
                else:
                    hi += b
            elif a == 1:
                lo += b
                hi += b
        return lo, hi

    def is_pruned(u: int, assign: list[int | None]) -> bool:
        lo, hi = row_bounds(u, assign)
        d = D_red[u]
        return hi < 0 or lo > d or (lo > 0 and hi < d)

    def build(assign: list[int | None]):
        for u in range(S):
            if is_pruned(u, assign):
                return ("prune", u)
        unassigned = [i for i in range(R) if assign[i] is None]
        if not unassigned:
            return ("leaf", tuple(assign))
        best_var = unassigned[0]
        best_score = -1.0
        for var in unassigned:
            sc = 0.0
            for val in (0, 1):
                a2 = assign[:]
                a2[var] = val
                if any(is_pruned(u, a2) for u in range(S)):
                    sc += 1000.0
                for u in range(S):
                    if B_red[u][var] != 0:
                        lo, hi = row_bounds(u, a2)
                        sc += max(0, 10 - (hi - lo)) / D_red[u]
            if sc > best_score:
                best_score = sc
                best_var = var
        a0 = assign[:]
        a0[best_var] = 0
        a1 = assign[:]
        a1[best_var] = 1
        return ("branch", best_var, build(a0), build(a1))

    return build([None] * R)


def check_bnb_tree(
    tree,
    assign: list[int | None],
    B_red: list[list[int]],
    D_red: list[int],
    A: list[list[int]],
) -> tuple[int, list[tuple[int, ...]]]:
    """Independently verify the BnB tree and collect all surviving prefix vectors."""
    tag = tree[0]
    if tag == "prune":
        u = tree[1]
        assert 0 <= u < S
        lo = hi = 0
        for i in range(R):
            b = B_red[u][i]
            a = assign[i]
            if a is None:
                if b < 0:
                    lo += b
                else:
                    hi += b
            elif a == 1:
                lo += b
                hi += b
        d = D_red[u]
        assert hi < 0 or lo > d or (lo > 0 and hi < d)
        return 1, []
    if tag == "leaf":
        w = tree[1]
        assert all(assign[i] is not None and assign[i] == w[i] for i in range(R))
        if all(x == 0 for x in w):
            return 1, [w]
        matches = [k for k in range(N) if tuple(A[k][:R]) == w]
        assert len(matches) == 1
        return 1, [w]
    assert tag == "branch"
    var, f_sub, t_sub = tree[1], tree[2], tree[3]
    assert 0 <= var < R and assign[var] is None
    a0 = assign[:]
    a0[var] = 0
    n0, l0 = check_bnb_tree(f_sub, a0, B_red, D_red, A)
    a1 = assign[:]
    a1[var] = 1
    n1, l1 = check_bnb_tree(t_sub, a1, B_red, D_red, A)
    return 1 + n0 + n1, l0 + l1


def main() -> int:
    # 1. Build and validate A11
    assert len(A11_STR) == R and all(len(row) == R for row in A11_STR)
    A11 = [[int(ch) for ch in row] for row in A11_STR]
    for i in range(R):
        assert A11[i][i] == 0
        for j in range(R):
            assert A11[i][j] in (0, 1) and A11[i][j] == A11[j][i]

    Q, det = exact_inv_and_det(A11)
    assert det == Fraction(-9), f"Expected det(A11) = -9, got {det}"

    # 2. Build A12 and A22 = A12^T Q A12
    assert len(S_MASKS) == S and len(set(S_MASKS)) == S
    A12 = [[(m >> i) & 1 for m in S_MASKS] for i in range(R)]
    A22 = [[0] * S for _ in range(S)]
    for u in range(S):
        for v in range(S):
            val = sum(
                Fraction(A12[i][u]) * Q[i][j] * Fraction(A12[j][v])
                for i in range(R)
                for j in range(R)
            )
            assert val.denominator == 1 and val in (0, 1)
            if u == v:
                assert val == 0
            A22[u][v] = int(val)

    # Assemble full 50 x 50 adjacency matrix A
    A = [[0] * N for _ in range(N)]
    for i in range(R):
        for j in range(R):
            A[i][j] = A11[i][j]
        for v in range(S):
            A[i][R + v] = A[R + v][i] = A12[i][v]
    for u in range(S):
        for v in range(S):
            A[R + u][R + v] = A22[u][v]

    # 3. Validate simple graph axioms
    for i in range(N):
        assert A[i][i] == 0
        for j in range(N):
            assert A[i][j] in (0, 1) and A[i][j] == A[j][i]
    degs = [sum(row) for row in A]
    num_edges = sum(degs) // 2
    assert num_edges == 551 and num_edges >= 1
    assert len({tuple(row) for row in A}) == N  # reduced (twin-free)

    # 4. Verify all Theorem 2.5 necessary conditions
    # Connectedness & diameter
    diam = 0
    for src in range(N):
        dist = [-1] * N
        dist[src] = 0
        dq = deque([src])
        while dq:
            u = dq.popleft()
            for v in range(N):
                if A[u][v] and dist[v] == -1:
                    dist[v] = dist[u] + 1
                    dq.append(v)
        assert all(d >= 0 for d in dist)
        diam = max(diam, max(dist))
    assert diam == 3

    # Non-regular & non-bipartite & every vertex and edge in a triangle
    assert min(degs) == 11 and max(degs) == 32 and min(degs) < max(degs)
    for u in range(N):
        has_tri_v = False
        for v in range(N):
            if A[u][v]:
                tri = any(A[u][w] and A[v][w] for w in range(N))
                assert tri, f"Edge ({u}, {v}) not in a triangle"
                has_tri_v = True
        assert has_tri_v

    # Exact RREF rank & kernel basis -> core graph & 0 main eigenvalue
    rref, piv_cols = exact_rref(A)
    assert piv_cols == list(range(R)), f"Unexpected pivot cols: {piv_cols}"
    free_cols = [c for c in range(N) if c not in piv_cols]
    assert len(free_cols) == S
    ker_basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * N
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -rref[row_idx][fc]
        # Verify A * vec == 0
        for i in range(N):
            assert sum(Fraction(A[i][j]) * vec[j] for j in range(N)) == 0
        ker_basis.append(vec)

    for v in range(N):
        assert any(vec[v] != 0 for vec in ker_basis), f"Vertex {v} not core"
    assert any(sum(vec) != 0 for vec in ker_basis), "0 is not a main eigenvalue"

    # 5. Verify exact integer pivot certificates
    # B_raw = 9 * A12^T * Q  (satisfies B_raw * A_{P,:} = 9 * A_{Pbar,:})
    C = [
        [sum(Q[i][j] * Fraction(A12[j][u]) for j in range(R)) for i in range(R)]
        for u in range(S)
    ]
    B_raw = []
    for u in range(S):
        row = []
        for i in range(R):
            val = 9 * C[u][i]
            assert val.denominator == 1
            row.append(int(val))
        B_raw.append(row)

    for u in range(S):
        for j in range(N):
            lhs = sum(B_raw[u][i] * A[i][j] for i in range(R))
            rhs = 9 * A[R + u][j]
            assert lhs == rhs

    # Reduced per-row integer certificate (d_u in {1, 3})
    B_red: list[list[int]] = []
    D_red: list[int] = []
    for u in range(S):
        g = math.gcd(9, *B_raw[u])
        assert g in (3, 9)
        B_red.append([x // g for x in B_raw[u]])
        D_red.append(9 // g)
    for u in range(S):
        for j in range(N):
            lhs = sum(B_red[u][i] * A[i][j] for i in range(R))
            rhs = D_red[u] * A[R + u][j]
            assert lhs == rhs

    # 6. Exhaustive enumeration of all 2^14 = 16,384 Boolean assignments on P
    row_set = {tuple(row) for row in A}
    bool_vecs_in_rowspace: list[tuple[int, ...]] = []
    for mask in range(1 << R):
        w = [(mask >> i) & 1 for i in range(R)]
        y_tail: list[int] = []
        ok = True
        for u in range(S):
            dot = sum(B_red[u][i] * w[i] for i in range(R))
            d = D_red[u]
            if dot == 0:
                y_tail.append(0)
            elif dot == d:
                y_tail.append(1)
            else:
                ok = False
                break
        if ok:
            y = tuple(w) + tuple(y_tail)
            # Cross-check against RREF row space via exact Fraction
            coeffs = [sum(Fraction(w[i]) * Q[i][j] for i in range(R)) for j in range(R)]
            for j in range(N):
                reconstructed = sum(coeffs[i] * Fraction(A[i][j]) for i in range(R))
                assert reconstructed == Fraction(y[j])
            bool_vecs_in_rowspace.append(y)

    assert len(bool_vecs_in_rowspace) == N + 1  # 0 + 50 distinct rows
    assert tuple([0] * N) in bool_vecs_in_rowspace
    for y in bool_vecs_in_rowspace:
        if any(y):
            assert y in row_set, "Found unexpected extra (0,1)-vector in R(A)!"
    for row in row_set:
        assert row in bool_vecs_in_rowspace

    # 7. Verify pruned branch-and-bound certificate tree
    tree = build_bnb_tree(B_red, D_red)
    nodes, leaves = check_bnb_tree(tree, [None] * R, B_red, D_red, A)
    assert set(leaves) == {y[:R] for y in bool_vecs_in_rowspace}

    print(
        f"VERIFIED: n={N}, r={R}, edges={num_edges}, diam={diam}, "
        f"deg=[{min(degs)},{max(degs)}], R(A) cap {{0,1}}^{N} = {{0}} U Rows(A) "
        f"({len(bool_vecs_in_rowspace)} total, 0 extra), bnb_nodes={nodes}."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
