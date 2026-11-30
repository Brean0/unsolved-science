# Solution to FORM-21168 (Conjecture 4.5, Question 4.2, and Questions 4.11–4.12 of arXiv:1408.3457)

## Overview

This submission settles three open problems from Section 4 of Yuan, He, and You (*"New result and some open problems on the primitive degree of nonnegative tensors"*, [arXiv:1408.3457](https://arxiv.org/abs/1408.3457)) under Shao's general product of nonnegative tensors.

## Formalized Results (`artifacts/brean0-primitive-degree-tensors-sec4-settled/Solution.lean`)

All proofs compile standalone in pure **Lean 4.36.0 core (`Init` only)** with zero external imports over the axiom-free ordered semiring interface `PosSemiring R` (instantiated concretely for `Nat` and `NNRat`), and are audited on 843 declarations (`propext`, `Classical.choice`, `Quot.sound` only):

1. **Conjecture 4.5 — Disproved for $m \ge 3, n \ge 3$ + Complete Dichotomy:**
   - `conjecture45_disproof`: Explicit tensor `con45Tensor` is proved irreducible (`con45Tensor_irreducible`) and $0$-primitive with $\gamma_0 = 1$ (`con45Tensor_jPrimDegree_0`), yet fails primitivity (`con45Tensor_not_primitiveDef11`, `con45Tensor_M_pow_0_1_eq_zero`).
   - `conjecture45_n2_pos`, `conjecture45_m2_pos`: Positive biconditionals for $n = 2$ (all $m \ge 2$) and $m = 2$ (all $n \ge 2$, Prop. 4.4).
2. **Question 4.2 — Disproved Literally ($a < b$) and Substantially ($m \ge 3, n \ge 4$) + Positive $m = 2$ Case:**
   - `question42_literal_disproof`: All-ones tensor refutes literal $a < b$ for all $m \ge 1, n \ge 2$.
   - `question42_disproof`: Explicit primitive tensor `q42Tensor` has $\gamma = 3$ (`q42Tensor_primDegree`), $\gamma_0 = 1$ (`q42Tensor_jPrimDegree_0`), and $\gamma_j = 3$ for all $j \ge 1$ (`q42Tensor_jPrimDegree_ge1`), missing $2$ (`q42Tensor_missing_two`).
   - `question42_m2_interval`: Discrete intermediate-value proof of the full interval property `[a, b]` for all primitive matrices ($m = 2, n \ge 2$).
3. **Questions 4.11 & 4.12 — Upper Bound $r(m, n) \le 2^n - 3$ and Complete $n = 2, 3$ Settlements:**
   - `nonprim_jPrimDegree_le_two_pow_sub_three`: Universal upper bound $r(m, n) \le 2^n - 3$ for all $m \ge 2, n \ge 2$.
   - `questions411_412_n2`, `n2_extremal_iff`: For all $m \ge 2$, $r(m, 2) = 1$ and $R_j(m, 2) = \{1\}$ (refuting Props. 4.6 and 4.8 at $n = 2$), with exact extremal characterization.
   - `nonprim_n3_jPrimDegree_le_four`, `questions411_412_n3`, `n3_extremal_characterization`: For all $m \ge 3$, $r(m, 3) = 4$ and $R_j(m, 3) = \{1, 2, 3, 4\}$ with no gaps, plus exact support-trajectory characterization.

## Scope Notice

Settles Conjecture 4.5, Question 4.2, and Questions 4.11–4.12 (complete for $n = 2, 3$; universal upper bound $2^n - 3$). Question 4.1, Question 4.16, and exact values of $r(m, n)$ and $R_j(m, n)$ for $n \ge 4$ remain unaddressed.

## Verification Commands

```bash
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21168/artifacts/brean0-primitive-degree-tensors-sec4-settled/Solution.lean
python3 submissions/solutions/FORM-21168/artifacts/brean0-primitive-degree-tensors-sec4-settled/verify.py
```
