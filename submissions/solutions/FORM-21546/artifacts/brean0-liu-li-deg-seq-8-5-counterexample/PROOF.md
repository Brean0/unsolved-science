# Solution to FORM-21546 (Liu–Li Degree-Sequence Conjecture at `(8, 5)`, arXiv:2305.10290)

## Overview

This submission disproves the **Liu–Li Degree-Sequence Conjecture** (`[Liu-Li2008]`, Section 10, lines 610–619 of [arXiv:2305.10290](https://arxiv.org/abs/2305.10290)) at $(n, \Delta) = (8, 5)$ (satisfying $3 \le 5 \le 8 - 2$ and $n\Delta = 40$ even, where the conjecture predicts every graph in $\mathcal{G}(8,5)$ has degree sequence $(5^7, 3)$).

## Formalized Results (`artifacts/brean0-liu-li-deg-seq-8-5-counterexample/Solution.lean`)

All results compile in pure **Lean 4.36.0 core (`Init` only)** with zero external dependencies and are audited on 420 declarations (`propext`, `Classical.choice`, `Quot.sound` only):

- **Upper Bound on All $(5^7, 3)$ Graphs (`deg573_spectral_le`, `deg573_eigenvalue_le`, `deg573_no_rayleigh_above`):** Over any `LinearOrderedField F`, Schur scaling with integer weights $(570, 931, 980)$ proves $y^T A(H) y \le \frac{49}{10}\|y\|_2^2$ for every $8$-vertex graph $H$ with degree sequence $(5^7, 3)$ (and every eigenvalue $\mu \le \frac{49}{10}$).
- **Counterexample `A571` (`a571_inClass`, `a571_hasDegSeq571`, `a571_rayleigh_gt_bound`, `a571_beats_all_573`):** Explicit connected simple nonregular $8$-vertex graph with degree sequence $(5^7, 1)$ ($\Delta = 5$) and witness $v = (10, 59, 59, 58, 58, 58, 58, 49)$ achieving $\frac{v^T A_{571} v}{\|v\|_2^2} = \frac{112342}{22919} > \frac{49}{10}$.
- **Extremal Class Separation (`exists_extremal_in_class`, `liu_li_disproved_at_8_5`, `liu_li_counterexample_ratQ`):** Proves $\mathcal{G}(8, 5)$ is nonempty and strictly disjoint from degree sequence $(5^7, 3)$ (instantiated unconditionally over concrete `RatQ`).

## Scope Notice

Refutes **only** the Liu–Li Degree-Sequence Conjecture (`[Liu-Li2008]`, Sec. 10, lines 610–619) at $(n, \Delta) = (8, 5)$. Conjectures 1–24 (including `conj:new-degree-sequence` / `[Liu2022]` and Gregory's Conjecture) and Problems 1–11 in `main.tex` remain unaddressed.

## Verification Commands

```bash
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21546/artifacts/brean0-liu-li-deg-seq-8-5-counterexample/Solution.lean
python3 submissions/solutions/FORM-21546/artifacts/brean0-liu-li-deg-seq-8-5-counterexample/verify.py
```
