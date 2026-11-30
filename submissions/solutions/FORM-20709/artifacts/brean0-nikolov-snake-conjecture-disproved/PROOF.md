# Solution to FORM-20709 (Geno Nikolov's Conjecture (G.N.), Section IV of arXiv:2312.07754)

## Overview

This submission disproves **Conjecture (G.N.)** from Section IV (lines 646–648) of [arXiv:2312.07754](https://arxiv.org/abs/2312.07754) (*"Open problems in approximation theory and analysis"*, Sofia Open Problems, Geno Nikolov), which conjectured that for every even continuous convex function $\mu \ge 0$ on $[-1, 1]$, the associated snake polynomials have non-negative expansions in the Chebyshev polynomials of the first kind $T_k$.

## Explicit Counterexample ($n = 4$)

- **Majorant:** $\mu(x) = 2401 + 240 x^2 - 40 x^4$
- **Snake Polynomial:**
  $$Q_4(x) = 2401 - 19840 x^2 + 20040 x^4 = 2505\, T_4(x) + 100\, T_2(x) - 4\, T_0(x)$$

## Formalized Results (`artifacts/brean0-nikolov-snake-conjecture-disproved/Solution.lean`)

All proofs compile standalone in pure **Lean 4.36.0 core (`Init` only)** with zero external imports over any `LinearOrderedField F` (instantiated constructively by `RatQ := Quot QRel`) and are audited on 490 declarations (`propext`, `Classical.choice`, `Quot.sound` only):

- **Majorant Admissibility (`mu_even`, `mu_ge_2401`, `one_dominated`, `mu_convex`, `mu_lipschitz`, `mu_continuous`):** Proves $\mu$ is even, strictly positive ($\ge 2401$ on $[-1, 1]$), $480$-Lipschitz continuous, Jensen-convex via an exact algebraic sum-of-squares identity (`mu_convex_identity`), and dominates $P_0 \equiv 1 \in \mathcal{P}_4$.
- **Snake Property (`mu_sub_Q4_eq`, `mu_add_Q4_eq`, `Q4_dominated`, `Q4_isSnakePoly`):** Proves $|Q_4(x)| \le \mu(x)$ on $[-1, 1]$ and exact alternation $Q_4(\tau_i^*) = (-1)^i \mu(\tau_i^*)$ at $(1, 7/10, 0, -7/10, -1)$.
- **Uniqueness Up to Orientation (`snakePoly_unique`, `snakePoly_unique_up_to_sign`):** Proves algebraically that $\pm Q_4$ are the **only** degree-$4$ snake polynomials associated with $\mu$.
- **Disproof of Non-Negative Chebyshev Expansion (`Q4_cheb_not_nonneg`, `negQ4_cheb_not_nonneg`, `nikolov_conjecture_GN_disproved`, `nikolov_conjecture_GN_disproved_ratQ`):** $+Q_4$ has $a_0 = -4 < 0$ while $-Q_4$ has $a_4 = -2505 < 0$ and $a_2 = -100 < 0$.

## Scope Notice

Disproves **only** Conjecture (G.N.) in Section IV (lines 646–648) of arXiv:2312.07754. The Open Problem (lines 638–644), Problems 1–2 (lines 653–686), and all problems/conjectures in Sections I–III, V, and VI remain unaddressed.

## Verification Commands

```bash
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20709/artifacts/brean0-nikolov-snake-conjecture-disproved/Solution.lean
python3 submissions/solutions/FORM-20709/artifacts/brean0-nikolov-snake-conjecture-disproved/verify.py
```
