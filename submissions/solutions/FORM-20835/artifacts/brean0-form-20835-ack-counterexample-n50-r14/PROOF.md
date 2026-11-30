# Solution to FORM-20835 (Problem 1.2 / ACK Row-Space Conjecture of arXiv:2611.08244)

## Overview

This submission disproves **Problem 1.2** (the ACK Row-Space Conjecture, `\label{conj2}`) in [arXiv:2611.08244](https://arxiv.org/abs/2611.08244) by constructing an explicit connected simple graph `G50` on $n = 50$ vertices ($551$ edges, adjacency rank $r = 14$, diameter $3$, degrees in $[11, 32]$) such that over **every** characteristic-zero commutative ring $K$ (including $\mathbb{R}$, $\mathbb{Q}$, and $\mathbb{Z}$), the row space $R_K(A(G_{50}))$ contains **no** nonzero $(0,1)$-vector other than the $50$ rows of $A(G_{50})$ itself.

## Formalized Results (`artifacts/brean0-form-20835-ack-counterexample-n50-r14/Solution.lean`)

All proofs are written in pure **Lean 4.36.0 core (`Init` only)** with zero external dependencies and audited on 548 declarations (`propext`, `Classical.choice`, `Quot.sound` only):

- **Main Theorem (`FORM20835.ack_row_space_counterexample`):**
  $$\exists (n : \mathbb{N})\ (G : \mathrm{AdjMat}\ n),\ \mathrm{ValidSimpleGraph}\ G \land \mathrm{HasEdge}\ G \land \forall (K : \mathrm{Type})\ [\mathrm{CharZeroCommRing}\ K],\ \neg \mathrm{HasExtraBoolRowSpaceVec}\ G\ K.$$
- **Witness & Exact Certificate Verification (`G50_valid`, `G50_has_edge`, `pivot_identity`, `checkBnB_sound`, `G50_no_extra_bool_row_vec`):**
  - Verifies that `G50` is symmetric, loopless, and contains at least one edge (`G50 0 1 = true`; connectedness and diameter $3$ are additionally verified in `verify.py`).
  - Certifies $36$ reduced integer pivot identities $B_u \cdot A_{\{0..13\},:} = d_u \cdot A_{14+u,:}$ ($d_u \in \{1, 3\}$), lifting linear-combination equalities from any `CharZeroCommRing K` back to $\mathbb{Z}$ via injectivity of `ofIntK`.
  - Executes an 807-node interval-pruned branch-and-bound certificate tree (`checkBnB_sound`) over $\{0,1\}^{14}$ proving that every $(0,1)$-vector in $R_K(A(G_{50}))$ equals $\mathbf{0}$ or one of the $50$ rows of $A(G_{50})$.

## Scope Notice

Only **Problem 1.2** (`\label{conj2}`) of arXiv:2611.08244 is resolved. Problem 1.1 (`{-1,0,1}`-nullspace bases), $m(r) = n(r)$, strict monotonicity of $m(r)$, and the Collatz–Sinogowitz problem are explicitly not claimed.

## Verification Commands

```bash
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20835/artifacts/brean0-form-20835-ack-counterexample-n50-r14/Solution.lean
python3 submissions/solutions/FORM-20835/artifacts/brean0-form-20835-ack-counterexample-n50-r14/verify.py
```
