# Solution to FORM-21120 (OP-1 and OP-4 of arXiv:1805.03334)

## Overview

This submission resolves **Open Question OP-1** (upper bounds and structural hierarchy of $P$-matching invariants) and **Open Question OP-4** (exact Nordhaus–Gaddum bounds and infinite tightness families) from Section 6 of Fenstermacher, Ganguly, Hedetniemi, and Laskar (*"P-Matchings in Graphs"*, [arXiv:1805.03334](https://arxiv.org/abs/1805.03334)), for **bipartite matching** $\beta_b$ (Def. 4.4) and **independent matching** $\beta_i$ (Def. 4.3).

## Formalized Results (`artifacts/brean0-bipartite-indep-matching-ng-hierarchy/Solution.lean`)

All results are formally proved in pure **Lean 4.36.0 core (`Init` only)** with zero external dependencies and audited on 765 declarations (`propext`, `Classical.choice`, `Quot.sound` only):

1. **Equivalence of Bipartite Matching Definitions (`bipMatching_implies_twoColorable`, `twoColorable_implies_bipMatching`):**
   - Proves that a matching $M$ on a finite simple graph $G$ is a bipartite matching (no $2k+1$ vertices induce a $(k+1)$-edge alternating substructure as in Def. 4.4) if and only if the induced subgraph $\langle V(M) \rangle_G$ is $2$-colorable.
   - Proves that every acyclic induced matching subgraph is $2$-colorable (`acyclic_two_colorable`).
2. **OP-1 Structural Hierarchy and Strict Separation (`op1_hierarchy`):**
   - For every finite simple graph $G$:
     $$\beta_*(G) \le \beta_{\mathrm{ac}}(G) \le \beta_b(G) \le \beta_i(G) \le \min(\beta_0(G), \beta_1(G)).$$
   - Verified strict separations via explicit witnesses:
     - `P4_separation`: $P_4$ ($n=4$) gives $\beta_*(P_4)=1 < \beta_{\mathrm{ac}}(P_4)=2$.
     - `C4_separation`: $C_4$ ($n=4$) gives $\beta_{\mathrm{ac}}(C_4)=1 < \beta_b(C_4)=2$.
     - `paw_separation`: the paw graph ($n=4$) gives $\beta_b=1 < \beta_i=2$.
     - `K4DisjK1_separation`: $K_4 \sqcup K_1$ ($n=5$) gives $\beta_i=1 < \min(\beta_0,\beta_1)=2$.
     - `G7_separation`: connected $7$-vertex witness $G_7$ ($K_5$ with two pendant leaves) gives $\beta_i(G_7)=2 < \min(\beta_0(G_7),\beta_1(G_7))=3$.
3. **OP-4 Complete Nordhaus–Gaddum Theorems (`bipartite_ng_theorem`, `indep_ng_theorem`):**
   - **Bipartite matching $\beta_b$ ($n \ge 4$):**
     $$1 \le \beta_b(G) + \beta_b(\overline{G}) \le \lfloor n/2 \rfloor + 2, \qquad 0 \le \beta_b(G) \cdot \beta_b(\overline{G}) \le \left\lfloor \frac{(\lfloor n/2 \rfloor + 2)^2}{4} \right\rfloor,$$
     tight for all $n \ge 4$ via $K_n$, $\lfloor n/2 \rfloor K_2$ (`matchingGraph_sum_tight`), and `bipartiteProdWitness n` (`bipartiteProdWitness_tight`), plus exact characterizations for $n = 0, 1, 2, 3$ (`ng_n0`, `ng_n1`, `ng_n2`, `ng_n3`).
   - **Independent matching $\beta_i$ ($n \ge 4$):**
     $$1 \le \beta_i(G) + \beta_i(\overline{G}) \le 2\lfloor n/2 \rfloor, \qquad 0 \le \beta_i(G) \cdot \beta_i(\overline{G}) \le \lfloor n/2 \rfloor^2,$$
     tight for all $n \ge 4$ via $K_n$ and the split family `indepTightWitness n` (`indepTightWitness_tight`).

## Scope Notice

Only **OP-1** (for $\beta_*, \beta_{\mathrm{ac}}, \beta_b, \beta_i, \min(\beta_0,\beta_1)$) and **OP-4** (for $\beta_b$ and $\beta_i$) of arXiv:1805.03334 are resolved. Complexity of $\beta_{\mathrm{dc}}$, OP-2, OP-3, OP-5, lower parameters $\beta^-_P$, and other $P$-matching invariants in Sections 5–6 remain unaddressed.

## Verification Commands

```bash
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21120/artifacts/brean0-bipartite-indep-matching-ng-hierarchy/Solution.lean
python3 submissions/solutions/FORM-21120/artifacts/brean0-bipartite-indep-matching-ng-hierarchy/verify.py
```
