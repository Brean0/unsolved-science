#!/usr/bin/env python3
"""
Exact stdlib verifier for FORM-21120:
Fenstermacher, Ganguly, Hedetniemi, Laskar,
"P-Matchings in Graphs: A Brief Survey with Some Open Problems",
arXiv:1805.03334 (Sections 3, 4, 6; OP-1 and OP-4).

Proof summary & exact scope:
1. OP-4 (Nordhaus-Gaddum inequalities, Sec. 6) for Bipartite Matching beta_b (Def. 4.4):
   - Exact small-n ranges:
     * n = 0, 1: beta_b(G) = beta_b(G_bar) = 0 (sum = 0, prod = 0).
     * n = 2: beta_b(G) + beta_b(G_bar) = 1, beta_b(G) * beta_b(G_bar) = 0.
     * n = 3: 1 <= sum <= 2, 0 <= prod <= 1 (both endpoints realized by K_3 and P_3).
   - General theorem for all n >= 4 (upper bounds also hold for all n >= 0):
     * 1 <= beta_b(G) + beta_b(G_bar) <= floor(n/2) + 2
     * 0 <= beta_b(G) * beta_b(G_bar) <= floor((floor(n/2) + 2)^2 / 4)
   - Explicit infinite tightness families for every n >= 4:
     * K_n achieves sum = 1, prod = 0.
     * floor(n/2) * K_2 (+ K_1 if n odd) achieves beta_b(G) = floor(n/2), beta_b(G_bar) = 2 (sum = floor(n/2) + 2).
     * bipartite_prod_witness(n) achieves beta_b(G) = floor((k+3)/2), beta_b(G_bar) = floor((k+2)/2)
       where k = floor(n/2), realizing BOTH sum = k + 2 and prod = floor((k+2)^2 / 4).

2. OP-4 (Nordhaus-Gaddum inequalities, Sec. 6) for Independent Matching beta_i (Def. 4.3):
   - Exact small-n ranges for n = 0, 1, 2, 3 (matching n=3 upper bounds).
   - General theorem for all n >= 4 (upper bounds hold for all n >= 0):
     * 1 <= beta_i(G) + beta_i(G_bar) <= 2 * floor(n/2)
     * 0 <= beta_i(G) * beta_i(G_bar) <= floor(n/2)^2
   - Explicit infinite tightness families for every n >= 4:
     * K_n achieves sum = 1, prod = 0.
     * Split graph indep_tight_witness(n) achieves beta_i(G) = beta_i(G_bar) = floor(n/2).

3. OP-1 (Structural hierarchy & strict separations, Sec. 6):
   - For every finite simple graph G:
       beta_*(G) <= beta_ac(G) <= beta_b(G) <= beta_i(G) <= min(beta_0(G), beta_1(G)).
   - Minimal strict-separation witnesses:
     * P_4 (n=4): (1, 2, 2, 2, 2, 2), separating beta_* < beta_ac.
     * C_4 (n=4): (1, 1, 2, 2, 2, 2), separating beta_ac < beta_b.
     * paw (n=4): (1, 1, 1, 2, 2, 2), separating beta_b < beta_i (plus 3-sun on n=6: (1, 2, 2, 3, 3, 3)).
     * K_4 + K_1 (n=5, minimal overall): (1, 1, 1, 1, 2, 2), separating beta_i < min(beta_0, beta_1).
     * G_7 (n=7, K_5 with two pendant leaves at vertex 0, minimal connected): (1, 1, 1, 2, 3, 3),
       separating beta_i < min(beta_0, beta_1).

What is NOT claimed:
- Other open problems in Sec. 5-6 (complexity of beta_dc, OP-2 characterizations, OP-3 Gallai
  identities, OP-5 complexity of P-matchings, lower parameters beta^-_P, and other P-matchings
  such as vertex/edge-irredundant, onbr, cnbr, beta_dc) are not claimed or resolved here.
"""

from __future__ import annotations

import sys


def adj_from_edges(n: int, edges: list[tuple[int, int]]) -> list[int]:
    adj = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def adj_from_mask(n: int, mask: int) -> list[int]:
    adj = [0] * n
    idx = 0
    for i in range(n):
        for j in range(i + 1, n):
            if (mask >> idx) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return adj


def comp_adj(n: int, adj: list[int]) -> list[int]:
    all_v = (1 << n) - 1
    return [all_v ^ adj[i] ^ (1 << i) for i in range(n)]


def is_connected(n: int, adj: list[int]) -> bool:
    if n == 0:
        return True
    vis = 1
    stack = [0]
    while stack:
        u = stack.pop()
        nb = adj[u] & ~vis
        while nb:
            v = (nb & -nb).bit_length() - 1
            vis |= 1 << v
            stack.append(v)
            nb &= nb - 1
    return vis == (1 << n) - 1


def is_indep_mask(n: int, adj: list[int], vmask: int) -> bool:
    for i in range(n):
        if ((vmask >> i) & 1) and (adj[i] & vmask):
            return False
    return True


def is_bipartite_sub(n: int, adj: list[int], vmask: int) -> bool:
    color = [-1] * n
    for start in range(n):
        if ((vmask >> start) & 1) and color[start] == -1:
            color[start] = 0
            stack = [start]
            while stack:
                u = stack.pop()
                nb = adj[u] & vmask
                while nb:
                    v = (nb & -nb).bit_length() - 1
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        stack.append(v)
                    elif color[v] == color[u]:
                        return False
                    nb &= nb - 1
    return True


def is_acyclic_sub(n: int, adj: list[int], vmask: int) -> bool:
    vis = [False] * n
    for start in range(n):
        if ((vmask >> start) & 1) and not vis[start]:
            vis[start] = True
            stack = [(start, -1)]
            while stack:
                u, par = stack.pop()
                nb = adj[u] & vmask
                while nb:
                    v = (nb & -nb).bit_length() - 1
                    if v != par:
                        if vis[v]:
                            return False
                        vis[v] = True
                        stack.append((v, u))
                    nb &= nb - 1
    return True


def all_matchings(n: int, adj: list[int]) -> list[list[tuple[int, int]]]:
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if (adj[i] >> j) & 1]
    res: list[list[tuple[int, int]]] = [[]]

    def bt(idx: int, used: int, cur: list[tuple[int, int]]) -> None:
        for k in range(idx, len(edges)):
            u, v = edges[k]
            if not ((used >> u) & 1) and not ((used >> v) & 1):
                cur.append((u, v))
                res.append(list(cur))
                bt(k + 1, used | (1 << u) | (1 << v), cur)
                cur.pop()

    bt(0, 0, [])
    return res


def exact_all_params(n: int, adj: list[int], check_bip_equiv: bool = False) -> tuple[int, int, int, int, int, int]:
    """Return (beta_star, beta_ac, beta_b, beta_i, beta_0, beta_1) exactly."""
    b0 = 0
    for s in range(1 << n):
        if is_indep_mask(n, adj, s):
            c = s.bit_count()
            if c > b0:
                b0 = c

    ms = all_matchings(n, adj)
    b1 = max(len(m) for m in ms)
    b_star = 0
    b_ac = 0
    b_b = 0
    b_i = 0

    for m in ms:
        k = len(m)
        vmask = 0
        for u, v in m:
            vmask |= (1 << u) | (1 << v)

        # Induced matching: <M> has exactly k edges (disjoint K_2's).
        ecnt = sum((adj[u] & vmask).bit_count() for u in range(n) if (vmask >> u) & 1) // 2
        if ecnt == k and k > b_star:
            b_star = k

        # Acyclic matching: <M> is acyclic.
        if is_acyclic_sub(n, adj, vmask) and k > b_ac:
            b_ac = k

        # Orientation checks for Def 4.3 (beta_i) and Def 4.4 (beta_b).
        ok_i = False
        ok_b = False
        for bits in range(1 << k):
            xmask = 0
            ymask = 0
            for idx, (u, v) in enumerate(m):
                if (bits >> idx) & 1:
                    xmask |= 1 << u
                    ymask |= 1 << v
                else:
                    xmask |= 1 << v
                    ymask |= 1 << u
            if is_indep_mask(n, adj, xmask):
                ok_i = True
                if is_indep_mask(n, adj, ymask):
                    ok_b = True
                    break

        if check_bip_equiv:
            assert ok_b == is_bipartite_sub(n, adj, vmask), "Def 4.4 must match <M> bipartite"

        if ok_i and k > b_i:
            b_i = k
        if ok_b and k > b_b:
            b_b = k

    return b_star, b_ac, b_b, b_i, b0, b1


def exact_beta_bi(n: int, adj: list[int]) -> tuple[int, int]:
    """Fast exact computation of (beta_b, beta_i) for n up to 8."""
    ms = all_matchings(n, adj)
    ms.sort(key=len, reverse=True)
    b_b = 0
    b_i = 0
    for m in ms:
        k = len(m)
        if k <= b_b and k <= b_i:
            break
        for bits in range(1 << k):
            xmask = 0
            ymask = 0
            for idx, (u, v) in enumerate(m):
                if (bits >> idx) & 1:
                    xmask |= 1 << u
                    ymask |= 1 << v
                else:
                    xmask |= 1 << v
                    ymask |= 1 << u
            if is_indep_mask(n, adj, xmask):
                if k > b_i:
                    b_i = k
                if is_indep_mask(n, adj, ymask):
                    if k > b_b:
                        b_b = k
                    break
    return b_b, b_i


# --- Witness families (matching Solution.lean constructions) ---

def complete_graph(n: int) -> list[int]:
    all_v = (1 << n) - 1
    return [all_v ^ (1 << i) for i in range(n)]


def matching_graph(n: int) -> list[int]:
    k = n // 2
    edges = [(2 * j, 2 * j + 1) for j in range(k)]
    return adj_from_edges(n, edges)


def bipartite_prod_witness(n: int) -> list[int]:
    assert n >= 4
    k = n // 2
    a = (k + 3) // 2

    def in_x2(v: int) -> bool:
        return v < 2 or (2 * a <= v < 2 * k and v % 2 == 0)

    def in_y2(v: int) -> bool:
        return v == 2 or v == 3 or (2 * a <= v < 2 * k and v % 2 == 1)

    def in_m1_edge(u: int, v: int) -> bool:
        return 4 <= u < 2 * a and u % 2 == 0 and v == u + 1

    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if (in_x2(u) and in_x2(v)) or (in_y2(u) and in_y2(v)) or in_m1_edge(u, v) or in_m1_edge(v, u):
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    return adj


def indep_tight_witness(n: int) -> list[int]:
    assert n >= 4
    k = n // 2
    adj = [0] * n
    for u in range(k, 2 * k):
        for v in range(u + 1, 2 * k):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    for i in range(k):
        adj[i] |= 1 << (k + i)
        adj[k + i] |= 1 << i
    return adj


def verify_bipartite_orientation(n: int, adj: list[int], pairs: list[tuple[int, int]], check_y: bool = True) -> None:
    xs = [u for u, _ in pairs]
    ys = [v for _, v in pairs]
    assert len(set(xs + ys)) == 2 * len(pairs), "Matching vertices must be distinct"
    for u, v in pairs:
        assert 0 <= u < n and 0 <= v < n and u != v
        assert (adj[u] >> v) & 1, f"Missing edge ({u}, {v})"
    xmask = 0
    ymask = 0
    for u in xs:
        xmask |= 1 << u
    for v in ys:
        ymask |= 1 << v
    assert is_indep_mask(n, adj, xmask), "X must be independent"
    if check_y:
        assert is_indep_mask(n, adj, ymask), "Y must be independent"


def verify_exhaustive_small_n() -> None:
    print("[1/4] Exhaustive check on all labeled graphs for n = 0..6...")
    # Track exact NG ranges and minimality properties.
    conn_gt5_sep = False
    for n in range(0, 7):
        m_edges = n * (n - 1) // 2
        b_sums: set[int] = set()
        b_prods: set[int] = set()
        i_sums: set[int] = set()
        i_prods: set[int] = set()
        for mask in range(1 << m_edges):
            adj = adj_from_mask(n, mask)
            cadj = comp_adj(n, adj)
            if n <= 5:
                bs, bac, bb, bi, b0, b1 = exact_all_params(n, adj, check_bip_equiv=True)
                assert bs <= bac <= bb <= bi <= min(b0, b1), f"OP-1 hierarchy failed at n={n}"
                if n <= 3:
                    assert bs == bac == bb == bi == b1, f"Unexpected separation at n={n}"
                if n <= 4:
                    assert bi == min(b0, b1), f"Unexpected bi < min(b0,b1) at n={n}"
                _, _, bbc, bic, _, _ = exact_all_params(n, cadj, check_bip_equiv=True)
            else:
                # For n=6 check full OP-1 hierarchy on all 32,768 graphs too (and connectedness check).
                bs, bac, bb, bi, b0, b1 = exact_all_params(n, adj, check_bip_equiv=False)
                assert bs <= bac <= bb <= bi <= min(b0, b1), f"OP-1 hierarchy failed at n=6"
                if bi < min(b0, b1) and is_connected(n, adj):
                    conn_gt5_sep = True
                bbc, bic = exact_beta_bi(n, cadj)

            b_sums.add(bb + bbc)
            b_prods.add(bb * bbc)
            i_sums.add(bi + bic)
            i_prods.add(bi * bic)

            # Universal upper bounds for all n >= 0:
            max_sum_b = n // 2 + 2
            max_prod_b = (max_sum_b * max_sum_b) // 4
            assert bb + bbc <= max_sum_b
            assert bb * bbc <= max_prod_b
            max_sum_i = 2 * (n // 2)
            max_prod_i = (n // 2) ** 2
            assert bi + bic <= max_sum_i
            assert bi * bic <= max_prod_i
            if n >= 2:
                assert 1 <= bb + bbc and 1 <= bi + bic

        if n in (0, 1):
            assert b_sums == {0} and b_prods == {0}
            assert i_sums == {0} and i_prods == {0}
        elif n == 2:
            assert b_sums == {1} and b_prods == {0}
            assert i_sums == {1} and i_prods == {0}
        elif n == 3:
            assert min(b_sums) == 1 and max(b_sums) == 2
            assert min(b_prods) == 0 and max(b_prods) == 1
            assert min(i_sums) == 1 and max(i_sums) == 2
            assert min(i_prods) == 0 and max(i_prods) == 1
        else:
            max_sum_b = n // 2 + 2
            max_prod_b = (max_sum_b * max_sum_b) // 4
            assert min(b_sums) == 1 and max(b_sums) == max_sum_b
            assert min(b_prods) == 0 and max(b_prods) == max_prod_b
            max_sum_i = 2 * (n // 2)
            max_prod_i = (n // 2) ** 2
            assert min(i_sums) == 1 and max(i_sums) == max_sum_i
            assert min(i_prods) == 0 and max(i_prods) == max_prod_i

    assert not conn_gt5_sep, "Expected no connected n=6 graph with beta_i < min(beta_0, beta_1)"
    print("  Exhaustive check n = 0..6 passed (33,868 graphs verified).")


def verify_separations() -> None:
    print("[2/4] Verifying OP-1 strict separation witnesses...")
    p4 = adj_from_edges(4, [(0, 1), (1, 2), (2, 3)])
    assert exact_all_params(4, p4, True) == (1, 2, 2, 2, 2, 2)

    c4 = adj_from_edges(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    assert exact_all_params(4, c4, True) == (1, 1, 2, 2, 2, 2)

    paw = adj_from_edges(4, [(0, 1), (1, 2), (0, 2), (0, 3)])
    assert exact_all_params(4, paw, True) == (1, 1, 1, 2, 2, 2)

    sun3 = adj_from_edges(6, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 3), (1, 4), (2, 4), (2, 5), (0, 5)])
    assert exact_all_params(6, sun3, True) == (1, 2, 2, 3, 3, 3)

    net = adj_from_edges(6, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)])
    assert exact_all_params(6, net, True) == (1, 2, 2, 3, 3, 3)

    k4_k1 = adj_from_edges(5, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
    assert exact_all_params(5, k4_k1, True) == (1, 1, 1, 1, 2, 2)

    g7 = adj_from_edges(7, [(i, j) for i in range(5) for j in range(i + 1, 5)] + [(0, 5), (0, 6)])
    assert is_connected(7, g7)
    assert exact_all_params(7, g7, True) == (1, 1, 1, 2, 3, 3)
    print("  All strict separation witnesses (P_4, C_4, paw, 3-sun, net, K_4+K_1, G_7) verified.")


def verify_tightness_small_exact() -> None:
    print("[3/4] Exact brute-force check of all 4 tightness families for n = 4..8...")
    for n in range(4, 9):
        k = n // 2
        # 1. K_n: lower bounds
        kn = complete_graph(n)
        bb_k, bi_k = exact_beta_bi(n, kn)
        bbc_k, bic_k = exact_beta_bi(n, comp_adj(n, kn))
        assert (bb_k, bbc_k, bi_k, bic_k) == (1, 0, 1, 0)

        # 2. Matching graph k*K_2: sum witness for beta_b
        mg = matching_graph(n)
        bb_m, _ = exact_beta_bi(n, mg)
        bbc_m, _ = exact_beta_bi(n, comp_adj(n, mg))
        assert (bb_m, bbc_m) == (k, 2)
        assert bb_m + bbc_m == k + 2

        # 3. Bipartite product witness: simultaneous sum & prod witness for beta_b
        bpw = bipartite_prod_witness(n)
        bb_p, _ = exact_beta_bi(n, bpw)
        bbc_p, _ = exact_beta_bi(n, comp_adj(n, bpw))
        a = (k + 3) // 2
        b = (k + 2) // 2
        assert (bb_p, bbc_p) == (a, b)
        assert bb_p + bbc_p == k + 2
        assert bb_p * bbc_p == ((k + 2) ** 2) // 4

        # 4. Independent tight witness: simultaneous sum & prod witness for beta_i
        itw = indep_tight_witness(n)
        _, bi_t = exact_beta_bi(n, itw)
        _, bic_t = exact_beta_bi(n, comp_adj(n, itw))
        assert (bi_t, bic_t) == (k, k)
        assert bi_t + bic_t == 2 * k
        assert bi_t * bic_t == k * k
    print("  Exact brute-force tightness check for n = 4..8 passed.")


def verify_tightness_family_up_to_40() -> None:
    print("[4/4] Constructive verification of all 4 infinite families for n = 4..40...")
    for n in range(4, 41):
        k = n // 2
        # 1. K_n: edge (0,1) gives beta_b >= 1; comp has 0 edges so beta_i = beta_b = 0; K_n clique => beta_0 = 1.
        kn = complete_graph(n)
        verify_bipartite_orientation(n, kn, [(0, 1)], check_y=True)
        assert all(c == 0 for c in comp_adj(n, kn))

        # 2. Matching graph: M1 = [(2j, 2j+1) for j < k] in G, M2 = [(0,2), (1,3)] in G_bar.
        mg = matching_graph(n)
        cmg = comp_adj(n, mg)
        verify_bipartite_orientation(n, mg, [(2 * j, 2 * j + 1) for j in range(k)], check_y=True)
        verify_bipartite_orientation(n, cmg, [(0, 2), (1, 3)], check_y=True)

        # 3. Bipartite product witness:
        bpw = bipartite_prod_witness(n)
        cbpw = comp_adj(n, bpw)
        a = (k + 3) // 2
        b = (k + 2) // 2
        m1 = [(2 * j, 2 * j + 1) for j in range(a)]
        m2 = [(0, 2), (1, 3)] + [(2 * a + 2 * j, 2 * a + 2 * j + 1) for j in range(b - 2)]
        verify_bipartite_orientation(n, bpw, m1, check_y=True)
        verify_bipartite_orientation(n, cbpw, m2, check_y=True)
        assert a + b == k + 2
        assert a * b == ((k + 2) ** 2) // 4

        # 4. Independent tight witness:
        itw = indep_tight_witness(n)
        citw = comp_adj(n, itw)
        im1 = [(j, k + j) for j in range(k)]
        im2 = [(k + j, (j + 1) % k) for j in range(k)]
        verify_bipartite_orientation(n, itw, im1, check_y=False)
        verify_bipartite_orientation(n, citw, im2, check_y=False)
    print("  Constructive family verification for n = 4..40 passed.")


def main() -> int:
    verify_exhaustive_small_n()
    verify_separations()
    verify_tightness_small_n = verify_tightness_small_exact
    verify_tightness_small_n()
    verify_tightness_family_up_to_40()
    print("ALL VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
