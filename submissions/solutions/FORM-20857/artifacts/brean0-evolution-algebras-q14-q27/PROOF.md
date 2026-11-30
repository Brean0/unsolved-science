# Solution to FORM-20857 (Questions 27 and 14 of arXiv:2610.22248)

## Overview

This submission resolves two yes/no open subquestions in Section `sec:questions` of Kaygorodov, Martín González, and Viruel (*"Evolution algebras: a survey of results and a list of open problems"*, [arXiv:2610.22248](https://arxiv.org/abs/2610.22248)):

1. **Question 27 (`q:invariants`, 3rd subquestion) — NEGATIVE:** Whether balance of $\Gamma(A, B)$ is independent of the natural basis for arbitrary (possibly degenerate) evolution algebras.
2. **Question 14 (`q:bases`, 3rd subquestion) — POSITIVE:** Whether a non-degenerate evolution algebra with finite automorphism group can have infinitely many inequivalent natural bases.

## Formalized Results (`artifacts/brean0-evolution-algebras-q14-q27/Solution.lean`)

All proofs compile in pure **Lean 4.36.0 core (`Init` only)** with zero external dependencies and are audited on 432 declarations (`propext`, `Classical.choice`, `Quot.sound` only):

- **Question 27 (`q27_balance_not_invariant`, `q27_balance_not_invariant_RatQ`):** Over any `Field K` (instantiated to concrete `RatQ`), the $4$-dimensional degenerate evolution algebra `e_0^2 = e_1 + e_3, e_1^2 = e_2, e_2^2 = e_0, e_3^2 = 0` exhibits natural basis `B_1 = (e_0, e_1, e_2, e_3)` with graph/simple-cycle balance $3$ and natural basis `B_2 = (e_0 + e_3, e_1, e_2, e_3)` with balance $1$.
- **Question 14 (`q14_infinite_bases_finite_aut`, `q14_infinite_bases_finite_aut_RatQ`):** Over any `[Field K] [CharZero K]` (instantiated to concrete `RatQ`), the $2$-dimensional non-degenerate evolution algebra $A_1$ with $(x_0, x_1)*(y_0, y_1) = (0, x_0 y_0 + x_1 y_1)$ satisfies $\mathrm{Ann}(A_1) = 0$, $|\mathrm{Aut}(A_1)| = 2$ (bijection onto `Bool`), and has infinitely many natural bases $B_m = \{(1, m+1), (-(m+1), 1)\}$ ($m \ge 0$) pairwise inequivalent modulo permutation, nonzero scaling, and $\mathrm{Aut}(A_1)$.

## Scope Notice

Settles **only** Question 27 (`q:invariants`, 3rd subquestion) and Question 14 (`q:bases`, 3rd subquestion) of arXiv:2610.22248. Questions 1–13, Q14 subquestions 1–2, Questions 15–26, Q27 subquestions 1–2, Questions 28–50, and Conjectures 1–9 are explicitly unaddressed.

## Verification Commands

```bash
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20857/artifacts/brean0-evolution-algebras-q14-q27/Solution.lean
python3 submissions/solutions/FORM-20857/artifacts/brean0-evolution-algebras-q14-q27/verify.py
```
