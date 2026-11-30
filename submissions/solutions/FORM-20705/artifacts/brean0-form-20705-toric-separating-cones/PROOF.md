# Solution to FORM-20705 (Open Problems 5–6 and Example 3.2 of arXiv:2411.06468)

## Overview

This submission settles three open problems and separating-cone witnesses from Goel, Hess, and Kuhlmann (*"Separating Cones defined by Toric Varieties: Some Properties and Open Problems"*, [arXiv:2411.06468](https://arxiv.org/abs/2411.06468)).

## Formalized Results (`artifacts/brean0-form-20705-toric-separating-cones/Solution.lean`)

All proofs compile standalone in pure **Lean 4.36.0 core (`Init` only)** with zero external imports over any `[LinearOrderedCommRing R]` (instantiated concretely on `Int` and `RatQ := Quot QRel`) and are audited on 708 declarations (`propext`, `Classical.choice`, `Quot.sound` only):

1. **Open Problem 6 / Theorem 2.1 Claim 2 Counterexample in $\mathbb{P}^7$ (`op6_W0_nondegenerate`, `op6_W2_nondegenerate`, `op6_q_vanishes_W0`, `op6_q_witness_pos`, `op6_param_in_W2`, `op6_q_nonneg_W2`, `op6_dieudonne_linearity_fails`, `op6_int`, `op6_ratQ`):**
   - Constructs non-degenerate toric subvariety $W_0 = \{x_2 = x_3\} \subsetneq W_2 \subseteq \mathbb{P}^7$ via 8 distinct degree-12 exponent vectors, and proves $q_{\mathfrak{f}}(Z) = Z_0 Z_1 + Z_2 Z_3 - 2 Z_4 Z_5 \in \mathrm{PSD}(W_2) \cap I_2(W_0)$ while $q_{\mathfrak{f}}(m_{\mathcal{B}}(1,1,2,1)) = 9 > 0$, refuting Dieudonné linearity for general projective toric pairs.
2. **Open Problem 5 Witness in $(3, 6)$ ($\mathbb{P}^9$) (`op5_param_in_W1`, `op5_q_nonneg_W1`, `op5_q_neg_e1`, `op5_q_not_sos`, `op5_I2_W1_trivial`, `op5_qfrk_vanishes_veronese`, `op5_sum_sos`, `op5_int`, `op5_ratQ`):**
   - For $W_1 = \mathcal{V}(Z_0^2 Z_6 - Z_1^3) \subseteq \mathbb{P}^9$, proves division-free $q_5|_{W_1} \ge 0$, $q_5(e_1) = -1 < 0$, $I_2(W_1) = 0$, $\mathfrak{q}_5 \in I_2(V(\mathbb{P}^2))$ (with $X_0 X_1^2 = Z_3$ under descending lex order on $I_{3,3}$), and $(q_5 + \mathfrak{q}_5)(Z) = (Z_0 - Z_3)^2 + (Z_1 - Z_6)^2 \ge 0$.
3. **Example 3.2 Witness $F_9 \in C_9 \setminus \Sigma_{3,10}$ (`qA9_eval_eq_F9`, `veronese35_inV9`, `qA9_nonneg_V9`, `F9_nonneg`, `F9_not_sos`, `F9_not_sos_eval`, `ex32_witness_C9_not_Sigma310`, `ex32_int`, `ex32_ratQ`):**
   - Proves $F_9 \in C_9$ via division-free 7-term AM–GM on $V_9$, and refutes SOS representability over ternary quintics both formally (`F9_not_sos`) and pointwise (`F9_not_sos_eval`) using Newton-polytope edge weights, establishing $C_4 = \Sigma_{3,10} \subsetneq C_9$.

## Scope Notice

Open Problems 1–4, complete characterizations in Open Problems 5–6, the exact step index $i(F_9)$ and strictness of intermediate steps in Example 3.2, and Question B remain unaddressed.

## Verification Commands

```bash
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20705/artifacts/brean0-form-20705-toric-separating-cones/Solution.lean
python3 submissions/solutions/FORM-20705/artifacts/brean0-form-20705-toric-separating-cones/verify.py
```
