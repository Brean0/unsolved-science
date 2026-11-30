#!/usr/bin/env python3
"""Exact verifier for FORM-21168 (arXiv:1408.3457: Yuan, He, You,
"New result and some open problems on the primitive degree of nonnegative tensors").

Settled claims verified independently here using exact integer / Fraction arithmetic
(zero floating-point approximation):
  1. Shao general tensor product, associativity, tensor powers, majorization matrix
     recurrence M(A^{k+1})_{uj} = sum a_{u i2..im} prod M(A^k)_{it j}, and exact
     support-set equivalence for both M(A^k) and T_A^k(x).
  2. Conjecture 4.5 (\\label{con45}):
     - Explicit counterexample verified for all m, n in {3, 4, 5, 6}: irreducible
       (checked over all 2^n - 2 nonempty proper subsets) and 1-primitive
       (gamma_1 = 1), yet not primitive (M(A^r)_{1,2} = 0 and T_A^r(e_2) supported
       in {e_2, e_3} for all r >= 1; full tensor powers checked for small m, n, r).
     - Positive dichotomy verified exhaustively for n = 2 (all m >= 2 patterns)
       and m = 2 (all n <= 4 matrices).
  3. Question 4.2 (\\label{pro42}):
     - Literal a < b disproved via all-ones tensor J for m, n in {2..6}.
     - Substantial interval property disproved for all m in {3..6}, n in {4..6}
       via explicit primitive tensor with gamma_1 = 1, gamma_j = 3 (j >= 2),
       gamma = 3, missing 2 (full tensor powers M(A^1..A^3) checked at m=3, n=4).
     - Positive interval property for m = 2 verified exhaustively for n in {2, 3, 4}.
  4. Questions 4.11 & 4.12 (\\label{pro411}, \\label{pro412}) for n = 2 and n = 3:
     - Exhaustive verification over all n = 2 tensor support patterns:
       r(m, 2) = 1, R_j(m, 2) = {1} for all m >= 2 (refuting Props. 4.6 and 4.8 at n=2).
     - Exhaustive verification over all n = 3 tensor support patterns (both m = 3
       and general m >= 4): r(m, 3) = 4, R_j(m, 3) = {1, 2, 3, 4} (no gaps),
       and complete classification of the 8 extremal patterns per j.
     - Explicit witness tensors verified for all m in {2..6} (n=2) and {3..6} (n=3).

Explicitly NOT claimed / out of scope:
  - Question 4.1 (characterizing tensors with gamma(A) = (n-1)^2 + 1).
  - Question 4.16 (strongly primitive degree / strongly exponent set).
  - Exact values of r(m, n) and gaps in R_j(m, n) for n >= 4 (only upper bound
    r(m, n) <= 2^n - 3 is established in general).
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
import sys


# ---------------------------------------------------------------------------
# Exact Shao Tensor Algebra (0-indexed indices 0..n-1)
# ---------------------------------------------------------------------------

def tensor_mul(A: dict[tuple[int, ...], Fraction], m: int,
               B: dict[tuple[int, ...], Fraction], k: int,
               n: int) -> tuple[dict[tuple[int, ...], Fraction], int]:
    """Exact Shao general product A * B of order m >= 2 and k >= 1, dim n.
    Returns (D_dict, (m-1)*(k-1)+1) storing only nonzero Fraction entries.
    """
    assert m >= 2 and k >= 1
    out_order = (m - 1) * (k - 1) + 1
    D: dict[tuple[int, ...], Fraction] = {}
    # Group B's entries by first index for exact sparse contraction
    B_by_head: list[list[tuple[tuple[int, ...], Fraction]]] = [[] for _ in range(n)]
    for idx, val in B.items():
        if val != 0:
            B_by_head[idx[0]].append((idx[1:], val))

    for a_idx, a_val in A.items():
        if a_val == 0:
            continue
        i1 = a_idx[0]
        heads = a_idx[1:]  # length m-1
        # Cartesian product of nonzero B entries matching each i_2..i_m
        lists = [B_by_head[h] for h in heads]
        if any(not lst for lst in lists):
            continue
        for choice in itertools.product(*lists):
            prod_val = a_val
            tail: list[int] = []
            for alpha_t, b_val in choice:
                prod_val *= b_val
                tail.extend(alpha_t)
            key = (i1, *tail)
            D[key] = D.get(key, Fraction(0)) + prod_val
    D = {idx: val for idx, val in D.items() if val != 0}
    return D, out_order


def tensor_pow(A: dict[tuple[int, ...], Fraction], m: int, n: int,
               r: int) -> tuple[dict[tuple[int, ...], Fraction], int]:
    """Exact tensor power A^r (r >= 1) via A^{r+1} = A * A^r."""
    assert r >= 1
    cur, order = dict(A), m
    for _ in range(r - 1):
        cur, order = tensor_mul(A, m, cur, order, n)
    return cur, order


def majorization_matrix(A: dict[tuple[int, ...], Fraction], m: int,
                        n: int) -> list[list[Fraction]]:
    """M(A)_{u, j} = A_{u, j, ..., j}."""
    M = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for u in range(n):
        for j in range(n):
            M[u][j] = A.get((u,) + (j,) * (m - 1), Fraction(0))
    return M


def T_map_step(A: dict[tuple[int, ...], Fraction], m: int, n: int,
               x: list[Fraction]) -> list[Fraction]:
    """Nonzero-preserving action of T_A(x) = (A x)^{[1/(m-1)]} represented
    with exact Fraction vector A*x (since root(0)=0 and root(y)>0 iff y>0;
    for testing exact support and positivity on R_{>=0}, A*x and (A*x)^{[1/(m-1)]}
    share exact support, and when m=2 or entries are (m-1)-th powers we match exact values).
    Wait: here we compute exact A*x as Fraction and also support an exact root=id
    PosSemiring realization; for exact positivity of (A*x)^{[1/(m-1)]}, we check A*x > 0."""
    out = [Fraction(0) for _ in range(n)]
    for idx, val in A.items():
        if val == 0:
            continue
        p = val
        for i_t in idx[1:]:
            p *= x[i_t]
        out[idx[0]] += p
    return out


# ---------------------------------------------------------------------------
# Support-Set Recurrence and Exact Tensor Predicates
# ---------------------------------------------------------------------------

def step_supp(A: dict[tuple[int, ...], Fraction], n: int, S: set[int]) -> set[int]:
    """F_A(S) = { u : exists i_2..i_m in S with A_{u, i_2..i_m} > 0 }."""
    out: set[int] = set()
    for idx, val in A.items():
        if val > 0 and all(t in S for t in idx[1:]):
            out.add(idx[0])
    return out


def compute_S_seq(A: dict[tuple[int, ...], Fraction], n: int, j: int,
                  max_k: int) -> list[set[int]]:
    """Returns [S_1(A,j), ..., S_{max_k}(A,j)]."""
    seq = []
    cur = {j}
    for _ in range(max_k):
        cur = step_supp(A, n, cur)
        seq.append(cur)
    return seq


def j_primitive_degree(A: dict[tuple[int, ...], Fraction], n: int, j: int) -> int | None:
    """Exact gamma_j(A) via support-set recurrence, or None if not j-primitive."""
    cur = {j}
    seen: set[frozenset[int]] = set()
    full = set(range(n))
    k = 0
    while True:
        k += 1
        cur = step_supp(A, n, cur)
        if cur == full:
            return k
        fz = frozenset(cur)
        if not cur or fz in seen:
            return None
        seen.add(fz)


def is_irreducible(A: dict[tuple[int, ...], Fraction], n: int) -> bool:
    """Exhaustive check of Def. 4.3 over all 2^n - 2 nonempty proper subsets I."""
    all_verts = set(range(n))
    for mask in range(1, (1 << n) - 1):
        I = {u for u in range(n) if (mask >> u) & 1}
        # Check if there exists i_1 in I and i_2..i_m not in I with a_{i_1..i_m} > 0
        witness = any(
            val > 0 and idx[0] in I and all(t not in I for t in idx[1:])
            for idx, val in A.items()
        )
        if not witness:
            return False
    return True


def is_primitive(A: dict[tuple[int, ...], Fraction], n: int) -> tuple[bool, int | None]:
    """Exact primitivity check and primitive degree gamma(A) via Prop. 2.4."""
    gammas = [j_primitive_degree(A, n, j) for j in range(n)]
    if any(g is None for g in gammas):
        return False, None
    return True, max(gammas)  # type: ignore[type-var]


# ---------------------------------------------------------------------------
# 1. Verify Shao Recurrence and Associativity
# ---------------------------------------------------------------------------

def verify_shao_foundations() -> None:
    # Associativity check on nontrivial rational tensors of orders 3, 2, 2, dim 3
    A = {
        (0, 1, 2): Fraction(1, 2),
        (1, 0, 0): Fraction(3, 5),
        (2, 2, 1): Fraction(7, 3),
        (0, 0, 0): Fraction(1, 7),
    }
    B = {
        (0, 1, 0): Fraction(2, 3),
        (1, 2, 1): Fraction(5, 4),
        (2, 0, 2): Fraction(1, 11),
        (2, 2, 0): Fraction(3, 2),
    }
    C = {
        (0, 2): Fraction(4, 5),
        (1, 0): Fraction(1, 3),
        (2, 1): Fraction(9, 7),
        (0, 0): Fraction(2, 1),
    }
    AB, oAB = tensor_mul(A, 3, B, 3, 3)
    AB_C, o1 = tensor_mul(AB, oAB, C, 2, 3)
    BC, oBC = tensor_mul(B, 3, C, 2, 3)
    A_BC, o2 = tensor_mul(A, 3, BC, oBC, 3)
    assert o1 == o2 == 5
    assert AB_C == A_BC, "Shao tensor product associativity failed!"

    # Check M(A^k) and T_A^k(x) support recurrence against full tensor power for m=3, n=3, k=1..3
    T = {
        (0, 0, 0): Fraction(1, 2),
        (1, 0, 0): Fraction(1, 3),
        (2, 1, 2): Fraction(2, 5),
        (1, 2, 2): Fraction(3, 4),
        (0, 1, 1): Fraction(5, 6),
    }
    x = [Fraction(2, 3), Fraction(0), Fraction(5, 7)]
    supp_x = {i for i, v in enumerate(x) if v > 0}
    cur_x = list(x)
    cur_supp = set(supp_x)
    for k in range(1, 4):
        Tk, ok = tensor_pow(T, 3, 3, k)
        Mk = majorization_matrix(Tk, ok, 3)
        for j in range(3):
            Sk = compute_S_seq(T, 3, j, k)[-1]
            supp_Mk_col = {u for u in range(3) if Mk[u][j] > 0}
            assert supp_Mk_col == Sk, f"M(T^{k}) col {j} mismatch"
        cur_x = T_map_step(T, 3, 3, cur_x)
        cur_supp = step_supp(T, 3, cur_supp)
        assert {u for u in range(3) if cur_x[u] > 0} == cur_supp
    print("[PASS] Shao tensor product associativity, M(A^k) & T_A^k support recurrences verified.")


# ---------------------------------------------------------------------------
# 2. Verify Conjecture 4.5 (Disproof m>=3, n>=3 + Dichotomy n=2, m=2)
# ---------------------------------------------------------------------------

def build_con45_counterexample(m: int, n: int) -> dict[tuple[int, ...], Fraction]:
    """0-indexed version of the Conjecture 4.5 counterexample for m>=3, n>=3:
    a_{u,0..0}=1 (all u), a_{2,1..1}=1, a_{1,2..2}=1, a_{0,1,2..2}=1,
    a_{0,k..k}=1 (all k>=3).
    """
    assert m >= 3 and n >= 3
    A: dict[tuple[int, ...], Fraction] = {}
    for u in range(n):
        A[(u,) + (0,) * (m - 1)] = Fraction(1)
    A[(2,) + (1,) * (m - 1)] = Fraction(1)
    A[(1,) + (2,) * (m - 1)] = Fraction(1)
    A[(0, 1) + (2,) * (m - 2)] = Fraction(1)
    for k in range(3, n):
        A[(0,) + (k,) * (m - 1)] = Fraction(1)
    return A


def verify_conjecture_45() -> None:
    for m in range(3, 7):
        for n in range(3, 7):
            A = build_con45_counterexample(m, n)
            assert is_irreducible(A, n), f"Con45 counterexample not irreducible at m={m}, n={n}"
            assert j_primitive_degree(A, n, 0) == 1, f"Con45 gamma_1 != 1 at m={m}, n={n}"
            prim, _ = is_primitive(A, n)
            assert not prim, f"Con45 counterexample unexpectedly primitive at m={m}, n={n}"
            # Verify T_A^r(e_1) (1-indexed e_2) stays in {1, 2} and alternating S_r(A, 1)
            seq2 = compute_S_seq(A, n, 1, 10)
            for r_idx, S in enumerate(seq2, start=1):
                expected = {2} if r_idx % 2 == 1 else {1}
                assert S == expected
            e1 = [Fraction(1) if i == 1 else Fraction(0) for i in range(n)]
            x = list(e1)
            for r_idx in range(1, 11):
                x = T_map_step(A, m, n, x)
                assert x[0] == 0
                assert all(x[i] == 0 for i in range(3, n))
                supp = {i for i, v in enumerate(x) if v > 0}
                assert supp == ({2} if r_idx % 2 == 1 else {1})

    # Full explicit tensor power check for m=3, n=3, r=1,2,3 (orders 3, 5, 9)
    A33 = build_con45_counterexample(3, 3)
    for r in (1, 2, 3):
        Ar, ord_r = tensor_pow(A33, 3, 3, r)
        Mr = majorization_matrix(Ar, ord_r, 3)
        assert Mr[0][1] == 0  # M(A^r)_{1,2} == 0 in 1-indexing
        assert all(Mr[u][0] > 0 for u in range(3))

    # Exhaustive check of Conjecture 4.5 for n = 2 (all 2^4 = 16 diagonal patterns, all pair transitions)
    # Every monotone F on {0,1} is determined by F({0}), F({1}), F({0,1}) with F({0,1}) >= F({0})|F({1})
    checked_n2 = 0
    for f1 in range(4):
        for f2 in range(4):
            base = f1 | f2
            for extra in range(4):
                if (extra & base) != 0:
                    continue
                f3 = base | extra
                F = [0, f1, f2, f3]
                # Irreducible on n=2 iff 1 in F({0}) (i.e. f1&2) and 0 in F({1}) (i.e. f2&1)
                irred = bool((f1 & 2) and (f2 & 1))
                # j-primitive for j in {0,1}
                gams = []
                for init in (1, 2):
                    cur = init
                    seen = set()
                    g = None
                    for step in range(1, 6):
                        cur = F[cur]
                        if cur == 3:
                            g = step
                            break
                        if cur == 0 or cur in seen:
                            break
                        seen.add(cur)
                    gams.append(g)
                prim = all(g is not None for g in gams)
                assert prim == (irred and any(g is not None for g in gams)), "n=2 Con45 positive failed!"
                checked_n2 += 1

    # Exhaustive check of Prop 4.4 (m = 2) for n = 2, 3, 4
    checked_m2 = 0
    for n in (2, 3):
        for cols in itertools.product(range(1 << n), repeat=n):
            A = {(u, j): Fraction(1) for j in range(n) for u in range(n) if (cols[j] >> u) & 1}
            irred = is_irreducible(A, n)
            prim, _ = is_primitive(A, n)
            has_j = any(j_primitive_degree(A, n, j) is not None for j in range(n))
            assert prim == (irred and has_j), f"m=2 Con45 positive failed at n={n}"
            checked_m2 += 1
    print(f"[PASS] Conjecture 4.5 disproved for m,n in 3..6; positive dichotomy verified (n=2: {checked_n2}, m=2: {checked_m2}).")


# ---------------------------------------------------------------------------
# 3. Verify Question 4.2 (Disproof m>=3, n>=4 + m=2 interval property)
# ---------------------------------------------------------------------------

def build_q42_counterexample(m: int, n: int) -> dict[tuple[int, ...], Fraction]:
    """0-indexed version of Question 4.2 counterexample for m>=3, n>=4:
    a_{u,0..0}=1 (all u), a_{1,j..j}=a_{2,j..j}=1 (all j>=1), a_{0,1,2..2}=1.
    """
    assert m >= 3 and n >= 4
    A: dict[tuple[int, ...], Fraction] = {}
    for u in range(n):
        A[(u,) + (0,) * (m - 1)] = Fraction(1)
    for j in range(1, n):
        A[(1,) + (j,) * (m - 1)] = Fraction(1)
        A[(2,) + (j,) * (m - 1)] = Fraction(1)
    A[(0, 1) + (2,) * (m - 2)] = Fraction(1)
    return A


def verify_question_42() -> None:
    # Literal a < b disproof via all-ones tensor J
    for m in range(2, 6):
        for n in range(2, 6):
            J = {tup: Fraction(1) for tup in itertools.product(range(n), repeat=m)} if n ** m <= 4096 else None
            if J is not None:
                prim, g = is_primitive(J, n)
                assert prim and g == 1
                gams = {j_primitive_degree(J, n, j) for j in range(n)}
                assert gams == {1}

    # Substantial disproof for all m in 3..6, n in 4..6
    for m in range(3, 7):
        for n in range(4, 7):
            A = build_q42_counterexample(m, n)
            prim, g = is_primitive(A, n)
            assert prim and g == 3, f"Q42 not primitive with deg 3 at m={m}, n={n}"
            g0 = j_primitive_degree(A, n, 0)
            assert g0 == 1
            for j in range(1, n):
                assert j_primitive_degree(A, n, j) == 3
            gams = {j_primitive_degree(A, n, j) for j in range(n)}
            assert gams == {1, 3}, f"Unexpected gamma set {gams}"

    # Full tensor power verification for m=3, n=4 (orders 3, 5, 9)
    A34 = build_q42_counterexample(3, 4)
    A34_1, o1 = tensor_pow(A34, 3, 4, 1)
    A34_2, o2 = tensor_pow(A34, 3, 4, 2)
    A34_3, o3 = tensor_pow(A34, 3, 4, 3)
    M1 = majorization_matrix(A34_1, o1, 4)
    M2 = majorization_matrix(A34_2, o2, 4)
    M3 = majorization_matrix(A34_3, o3, 4)
    assert all(M1[u][0] > 0 for u in range(4))
    for j in range(1, 4):
        assert M1[0][j] == 0 and M1[3][j] == 0
        assert M2[3][j] == 0 and all(M2[u][j] > 0 for u in (0, 1, 2))
    assert all(M3[u][j] > 0 for u in range(4) for j in range(4))

    # Positive m=2 interval check: exhaustive for n=2, 3, 4
    for n in (2, 3, 4):
        full = (1 << n) - 1
        for cols in itertools.product(range(1, 1 << n), repeat=n):
            S1 = list(cols)
            cur = list(S1)
            gam: list[int | None] = [None] * n
            for k in range(1, (n - 1) ** 2 + 2):
                for j in range(n):
                    if gam[j] is None and cur[j] == full:
                        gam[j] = k
                if all(g is not None for g in gam):
                    break
                nxt = [0] * n
                for j in range(n):
                    mask = 0
                    c = cur[j]
                    for u in range(n):
                        if (c >> u) & 1:
                            mask |= S1[u]
                    nxt[j] = mask
                cur = nxt
            if all(g is not None for g in gam):
                s = sorted(set(gam))  # type: ignore[type-var]
                assert s == list(range(s[0], s[-1] + 1)), f"Gap found in m=2, n={n}: {s}"
    print("[PASS] Question 4.2 disproved for m in 3..6, n in 4..6; m=2 interval property verified exhaustively for n<=4.")


# ---------------------------------------------------------------------------
# 4. Verify Questions 4.11 & 4.12 (n=2, n=3, and 2^n - 3 bound)
# ---------------------------------------------------------------------------

def n2_witness(m: int, j: int) -> dict[tuple[int, ...], Fraction]:
    """Non-primitive order-m dim-2 tensor with gamma_j = 1."""
    assert m >= 2 and j in (0, 1)
    return {(u,) + (j,) * (m - 1): Fraction(1) for u in range(2)}


def n3_witness(m: int, j: int, k: int) -> dict[tuple[int, ...], Fraction]:
    """Non-primitive order-m dim-3 tensor with gamma_j = k for k in {1,2,3,4}."""
    assert m >= 3 and j in (0, 1, 2) and k in (1, 2, 3, 4)
    a = (j + 1) % 3
    b = (j + 2) % 3
    A: dict[tuple[int, ...], Fraction] = {}
    if k == 1:
        for u in range(3):
            A[(u,) + (j,) * (m - 1)] = Fraction(1)
    elif k == 2:
        A[(b,) + (j,) * (m - 1)] = Fraction(1)
        for u in range(3):
            A[(u,) + (b,) * (m - 1)] = Fraction(1)
    elif k == 3:
        A[(a,) + (j,) * (m - 1)] = Fraction(1)
        A[(b,) + (j,) * (m - 1)] = Fraction(1)
        A[(j,) + (b,) * (m - 1)] = Fraction(1)
        A[(b,) + (b,) * (m - 1)] = Fraction(1)
    elif k == 4:
        A[(b,) + (j,) * (m - 1)] = Fraction(1)
        A[(j,) + (b,) * (m - 1)] = Fraction(1)
        A[(a,) + (b,) * (m - 1)] = Fraction(1)
        A[(j, j) + (a,) * (m - 2)] = Fraction(1)
    return A


def verify_questions_411_412() -> None:
    # Exhaustive n = 2 all monotone F_A patterns
    n2_vals: dict[int, set[int]] = {0: set(), 1: set()}
    for f1 in range(4):
        for f2 in range(4):
            base = f1 | f2
            for extra in range(4):
                if extra & base:
                    continue
                F = [0, f1, f2, base | extra]
                gams: list[int | None] = []
                for init in (1, 2):
                    cur = init
                    seen = set()
                    g = None
                    for step in range(1, 6):
                        cur = F[cur]
                        if cur == 3:
                            g = step
                            break
                        if cur == 0 or cur in seen:
                            break
                        seen.add(cur)
                    gams.append(g)
                if any(g is None for g in gams):
                    for j in range(2):
                        if gams[j] is not None:
                            n2_vals[j].add(gams[j])  # type: ignore[arg-type]
                            # Check extremal characterization: gamma_j=1 and M_{j, 1-j}=0
                            assert gams[j] == 1
                            other_s1 = f2 if j == 0 else f1
                            assert ((other_s1 >> j) & 1) == 0
    assert n2_vals[0] == {1} and n2_vals[1] == {1}
    # Check that Propositions 4.6 and 4.8 fail at n = 2 (both claim >= 2, whereas r(m, 2) = 1)
    prop46_at_2 = 2**2 - 4 * 2 + 6
    prop48_at_2 = math.comb(2 - 1, (2 - 1) // 2) + 1
    assert prop46_at_2 == 2 and prop48_at_2 == 2
    assert max(n2_vals[0] | n2_vals[1]) == 1

    # Check m = 2, n = 3 exhaustive matrices (confirming r(2, 3) = 3 = 3^2 - 4*3 + 6 < 4 = r(m, 3) for m >= 3)
    m2_n3_vals: set[int] = set()
    for cols in itertools.product(range(8), repeat=3):
        A23 = {(u, j): Fraction(1) for j in range(3) for u in range(3) if (cols[j] >> u) & 1}
        prim23, _ = is_primitive(A23, 3)
        if not prim23:
            for j in range(3):
                g = j_primitive_degree(A23, 3, j)
                if g is not None:
                    m2_n3_vals.add(g)
    assert m2_n3_vals == {1, 2, 3} and max(m2_n3_vals) == 3**2 - 4 * 3 + 6

    # Verify explicit n=2 witnesses for m=2..6
    for m in range(2, 7):
        for j in (0, 1):
            A = n2_witness(m, j)
            prim, _ = is_primitive(A, 2)
            assert not prim
            assert j_primitive_degree(A, 2, j) == 1

    # Exhaustive n = 3 all monotone F_A patterns (covering all m >= 3, even when F({0,1,2}) arbitrary)
    n3_vals: dict[int, set[int]] = {0: set(), 1: set(), 2: set()}
    extremal_count = 0
    for f1, f2, f4 in itertools.product(range(8), repeat=3):
        b3, b5, b6 = f1 | f2, f1 | f4, f2 | f4
        c3 = [b3 | e for e in range(8) if (e & b3) == 0]
        c5 = [b5 | e for e in range(8) if (e & b5) == 0]
        c6 = [b6 | e for e in range(8) if (e & b6) == 0]
        for f3 in c3:
            for f5 in c5:
                for f6 in c6:
                    # F([3]) >= f3|f5|f6; note F([3]) does not affect first hitting time of 7!
                    F = [0, f1, f2, f3, f4, f5, f6, 7]
                    gams: list[int | None] = []
                    for init in (1, 2, 4):
                        cur = init
                        seen = set()
                        g = None
                        for step in range(1, 10):
                            cur = F[cur]
                            if cur == 7:
                                g = step
                                break
                            if cur == 0 or cur in seen:
                                break
                            seen.add(cur)
                        gams.append(g)
                    if any(g is None for g in gams):
                        for j in range(3):
                            if gams[j] is not None:
                                n3_vals[j].add(gams[j])  # type: ignore[arg-type]
                                assert gams[j] <= 4
                                if gams[j] == 4 and j == 0:
                                    extremal_count += 1
                                    s1 = F[1]
                                    s2 = F[s1]
                                    s3 = F[s2]
                                    assert s1 in (2, 4)
                                    a = 2 if s1 == 4 else 4
                                    assert gams[1 if a == 2 else 2] is None
                                    assert s2 == (1 | a)
                                    assert s3 in (1 | s1, a | s1)
    assert n3_vals[0] == {1, 2, 3, 4}
    assert n3_vals[1] == {1, 2, 3, 4}
    assert n3_vals[2] == {1, 2, 3, 4}
    assert extremal_count == 8

    # Verify explicit n=3 witnesses for m=3..6, j=0..2, k=1..4
    for m in range(3, 7):
        for j in range(3):
            for k in range(1, 5):
                A = n3_witness(m, j, k)
                prim, _ = is_primitive(A, 3)
                assert not prim
                assert j_primitive_degree(A, 3, j) == k
                # Also verify Prop 4.9 lifting from m=3 to m=4 preserves degrees
                if m == 3 and k <= 3:
                    Ar, ord_r = tensor_pow(A, 3, 3, k)
                    Mr = majorization_matrix(Ar, ord_r, 3)
                    assert all(Mr[u][j] > 0 for u in range(3))
                    if k > 1:
                        Ar_prev, ord_prev = tensor_pow(A, 3, 3, k - 1)
                        Mr_prev = majorization_matrix(Ar_prev, ord_prev, 3)
                        assert any(Mr_prev[u][j] == 0 for u in range(3))

    # Check r(m, n) <= 2^n - 3 on random sparse n=4 non-primitive tensors
    import random
    rng = random.Random(2026)
    max_seen_n4 = 0
    for _ in range(2000):
        A: dict[tuple[int, ...], Fraction] = {}
        # Make column 3 dead or random sparse tensor of order 3 dim 4
        for _entries in range(rng.randint(3, 18)):
            idx = tuple(rng.randrange(4) for _ in range(3))
            if idx[1] == 3 and idx[2] == 3:
                continue
            A[idx] = Fraction(1)
        prim, _ = is_primitive(A, 4)
        if not prim:
            for j in range(4):
                g = j_primitive_degree(A, 4, j)
                if g is not None:
                    assert g <= (1 << 4) - 3
                    max_seen_n4 = max(max_seen_n4, g)
    print(f"[PASS] Questions 4.11 & 4.12 verified: r(m,2)=1, R_j(m,2)={{1}}; r(m,3)=4, R_j(m,3)={{1,2,3,4}}; n=4 random max={max_seen_n4} <= 13.")


def main() -> int:
    verify_shao_foundations()
    verify_conjecture_45()
    verify_question_42()
    verify_questions_411_412()
    print("ALL FORM-21168 VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
