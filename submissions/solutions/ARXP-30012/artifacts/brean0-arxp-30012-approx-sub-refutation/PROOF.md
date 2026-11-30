# Solution to ARXP-30012 (Section 4 / Problem D of arXiv:0901.2612v1)

## Overview

This submission resolves **Section 4 (Problem D: Probabilistic study of approximate substitutions)** of Duchamp and Cheballah (*"Some Open Problems in Combinatorial Physics"*, [arXiv:0901.2612v1](https://arxiv.org/abs/0901.2612v1)): proving the `[CDP]` Definition 4.2 equivalence, proving the paper's `Resultat` ($p_n \le r^{2n-3} / r^{n(n-1)/2}$) and $p_3 = 1$, and **disproving** the Section 4 Open Conjecture $p_n \sim r^{2n-3} / r^{n(n-1)/2}$ as $n \to \infty$ via exact vanishing, uniform bounds in $r$, and arbitrary-range bounds.

## Formalized Results (`artifacts/brean0-arxp-30012-approx-sub-refutation/Solution.lean`)

All proofs compile standalone in pure **Lean 4.36.0 core (`Init` only)** with zero external imports and are audited on 925 declarations (`propext`, `Classical.choice`, `Quot.sound` only):

1. **Definition 4.2 Equivalence (`divPow_hurwitz_step`, `isApproxSub_iff_CDP`, `approxSub_unique_of_cols01`):** Proves equivalence between the cleared-denominator `[CDP]` Hurwitz-product characterization and the Riordan/Sheffer form $M_{i,k} = \sum_{r \le i} \binom{i}{r} g_{i-r} P_\phi(r, k)$.
2. **Exact Enumeration & `Resultat` (`resultat_bound`, `resultat_prob_bound`, `validCount_three`):** For every finite duplicate-free integer alphabet $S \subset \mathbb{Z}$ ($|S| = r$), proves `validCount S n ≤ r^(2n-3)` and exactness `validCount S 3 = r^3` ($p_3 = 1$).
3. **Refutation of the Section 4 Open Conjecture (`subdiag_formula`, `subdiag_formula_double`):**
   - **Part A (`refutation_exact_vanishing`, `validCount_r3_n5_pos`):** `validCount (range1 r) n = 0` for all $r \ge 1, n \ge r + 3$ (sharp at $r = 3, n = 5$).
   - **Part B (`refutation_uniform_bound`):** $(n - 2) \cdot \mathrm{validCount}([1..r], n) \le 2 r^{2n-3}$ for all $n \ge 4, r \ge 1$ (normalized ratio $\le 2/(n-2) \to 0$ uniformly in $r$).
   - **Part C (`refutation_arbitrary_range`, `refutation_arbitrary_range_quarter`):** For any duplicate-free $S \subset \mathbb{Z}$ with $r = |S| \ge 2$ and $n \ge 2r + 2$, `validCount S n ≤ r^(2n-5)` and `4 * validCount S n ≤ r^(2n-3)`.
   - **Exact $n = 4$ Closed Form (`validCount_four_range1`, `validCount_four_ratio_le`):** Proves `18 * validCount (range1 r) 4 ≤ 5 * r^5` ($5/18$ limit).

## Scope Notice

Settles **only Problem D (Section 4)** of arXiv:0901.2612v1; Problems A, B, and C (Sections 1–3) remain unaddressed.

## Verification Commands

```bash
python3 tools/lean_check.py --require-compile submissions/solutions/ARXP-30012/artifacts/brean0-arxp-30012-approx-sub-refutation/Solution.lean
python3 submissions/solutions/ARXP-30012/artifacts/brean0-arxp-30012-approx-sub-refutation/verify.py
```
