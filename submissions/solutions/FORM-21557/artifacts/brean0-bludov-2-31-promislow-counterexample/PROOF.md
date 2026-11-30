# Solution to FORM-21557 (Section 2, Problem 2.31* of arXiv:0906.2621)

## Overview

This submission disproves **Open Problem 2.31\*** (V. V. Bludov, Section 2) of Bludov, Glass, Kopytov, and Medvedev (*"Unsolved Problems in Ordered and Orderable Groups"*, [arXiv:0906.2621](https://arxiv.org/abs/0906.2621)): *"Let $G$ be a right-orderable group, and $A$ a normal abelian subgroup of $G$. Denote by $A^\#$ a minimal divisible completion of $A$. Let $G \le G^\#$ so that $G^\# = A^\# G$ and $G^\#/A^\# \cong G/A$. Is $G^\#$ right orderable?"*

Using the torsion-free Hantzsche–Wendt / Promislow group $Q = \{(u,v,w) \in \mathbb{Z}^3 : u \equiv w \pmod{2}\}$, we set $G^\# = \mathbb{Q} \times Q$, $A^\# = \mathbb{Q} \times \{1_Q\}$, $G = \{(k/2, q) \in (\frac{1}{2}\mathbb{Z}) \times Q : k \equiv u(q) \pmod{2}\}$, and $A = \mathbb{Z} \times \{1_Q\}$.

## Formalized Results (`artifacts/brean0-bludov-2-31-promislow-counterexample/Solution.lean`)

All proofs are formalized in pure **Lean 4.36.0 core (`Init` only)** with zero external dependencies and audited on 654 declarations (`propext`, `Classical.choice`, `Quot.sound` only):

- **Main Theorem (`FORM21557.problem_2_31_counterexample`):** Collects every hypothesis and the refutation $\neg\,\mathrm{RightOrderable}\ G^\#$.
- **Group & Minimal Divisible Completion Properties:**
  - `qEl_torsionFree`, `gSharp_torsionFree`: $Q$ and $G^\#$ are torsion-free.
  - `inA_central_in_G`, `aSub_abelian`, `inASharp_central`, `inASharp_normal`, `inA_iff_inG_and_inASharp`: $A$ is central (hence normal and abelian) in $G$, $A^\#$ is central normal in $G^\#$, and $G \cap A^\# = A$.
  - `aSharp_abelian`, `aSharp_torsionFree`, `aSharp_divisible`, `aSharp_isolator_of_A`, `aSharp_minimal_divisible`: $A^\#$ is the minimal divisible completion of $A$.
  - `gSharp_eq_aSharp_mul_G`, `quot_iso`: $G^\# = A^\# G$ and $G^\#/A^\# \cong G/A$.
- **Right-Orderability vs. Promislow No-UP Obstruction:**
  - `G_rightOrderable`: $G$ is right-orderable via the explicit positive cone `InPG`.
  - `rightOrder_hasUniqueProduct`, `promislowQ_no_unique_product`, `promislowGSharp_no_unique_product`, `gSharp_not_rightOrderable`: Every right-ordered group satisfies the Unique Product property, whereas the 14-element Promislow subset `promislowGSharp` in $\{0\} \times Q \subseteq G^\#$ has multiplicity $\ge 2$ across all 196 pairwise products (`decide`-checked), so $G^\#$ is not right-orderable.

## Scope Notice

Settles **only Problem 2.31\*** (Section 2) of arXiv:0906.2621; all other problems in Sections 1–3 remain open/unaddressed.

## Verification Commands

```bash
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21557/artifacts/brean0-bludov-2-31-promislow-counterexample/Solution.lean
python3 submissions/solutions/FORM-21557/artifacts/brean0-bludov-2-31-promislow-counterexample/verify.py
```
