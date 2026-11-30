# Solution to FORM-21864 (Open Questions of arXiv:2609.36279)

## Overview

This submission resolves the remaining open questions in **Section 8.8** (`OQ-1a`, `OQ-1b`, `OQ-1c`, `OQ-3`) together with all ancillary `openproblem` targets in Benzmüller (*"Proofs Without Nominals: Gödel's Ontological Argument, its Shallow Embedding, and the Open Questions of the Monatshefte Notes"*, [arXiv:2609.36279](https://arxiv.org/abs/2609.36279)).

## Formalized Results (`artifacts/brean0-form-21864-godel-oq1-oq3-settlement/Solution.lean`)

All proofs compile standalone in pure **Lean 4.36.0 core (`Init` only)** with zero external imports and are audited on 1,115 declarations (`propext`, `Classical.choice`, `Quot.sound` only):

1. **OQ-1a (`OQ1a_V3_Two_Th4`) — Variant 3 under `Ax1GenTwo` + `Th4` without `someNonGod` (`†`) or `OneWorld`:**
   - Using the pure object-language witness `fun _ => Mneg (Mexiact (G B.S))` and `Serial` in logic **K**, proves `G_ne`, `E_ne`, `PTop`, `NotPBot`, `L_Two`, `G_ex`, `Th5`, `Th3`, `MC`, `AllExist`, `Reach_K`, `EssMemI_K`, `UniqueEss1`, `UniqueEss2`, and `Two_gives_Ax1Gen`.
2. **OQ-1b (`OQ1b_V3Plain_BoxTwo`) — Variant 3' under `Ax1GenBoxTwo`:**
   - Proves `PTop`, `NotPBot`, `L_BoxTwo`, `Th4_BoxTwo`, `Serial`, `G_ex`, `Th5`, `Th3`, `MC`, `AllExist`, `Reach_K`, `EssMemI_K`, `UniqueEss1`, `UniqueEss2`, `BoxTwo_gives_Two`, `Two_gives_Ax1Gen`, and `BoxTwo_gives_Ax1Gen` hybrid-free in logic **K**.
3. **OQ-1c (`OQ1c_V3_One`) — Variant 3 under `Ax1GenOne`:**
   - Proves `AllActual_of_PBot`, `OnlyTop_of_PBot`, `NotPBot`, `PTop`, `G_ne`, `L_One`, `Th4`, `G_ex`, `Th5`, `Th3`, `MC`, `AllExist`, `Reach_K`, `EssMemI_K`, `UniqueEss1`, `UniqueEss2`, `One_gives_S` (`Ax1GenOne → Ax1Gen`), and `One_gives_Box` hybrid-free in logic **K**.
4. **Ancillary `openproblem`s (`Bonus`):**
   - Settles `Bonus.V3_Box`, `Bonus.V2_One`, `Bonus.V3_Two` (`L_Two` unconditionally and `Th4_Two_actual`–`UniqueEss2_actual` under `ae`), and all four possibilist/mixed `Ax1GenTwo → Ax1Gen` theories (`Bonus.V2Poss_Two`, `Bonus.V2Mixed_Two`, `Bonus.V3PlainPoss_Two`, `Bonus.V3PlainMixed_Two`) hybrid-free in logic **K**.
5. **OQ-3 (`OQ3`) — Separating $\mathcal{L}$-general models for Variant 3:**
   - **Part A (`OQ3.PartA_V3`, `OQ3.PartA_V3Prime`):** Formalizes Definition 2 (`LGeneralModelV3`, `LGeneralModelV3Prime`), proves `Pσ_dichotomy` and `Pσ_dichotomy_V3Prime` ($P_\sigma \subseteq \{\bot, \top\}$), and proves `everyWorldAnAtom_holds` / `everyWorldAnAtom_holds_V3Prime` ($\varphi_{\text{sep}}$ holds in every $\mathcal{L}$-general model).
   - **Part B (`theta_AC_standard`, `M_FM`, `not_sat_FM_theta_AC`):** Constructs the 1-world Fraenkel–Mostowski $\mathcal{L}$-general model `M_FM` over `D_FM := Option (Nat × Bool)` with computable finite flip supports satisfying Variant 3 + `Ax1Gen`, proves `tThetaAC` in standard HOL via `Classical.choose`, and refutes `tThetaAC` in `M_FM`.

## Scope Notice

Settles §8.8 (`OQ-1a`, `OQ-1b`, `OQ-1c`, `OQ-3`) and the ancillary Lean `openproblem`s in `tex/anc/OpenQuestions/lean/`. Secondary heuristic remarks in §§5.4 and 8.1 remain outside this formalization.

## Verification Commands

```bash
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21864/artifacts/brean0-form-21864-godel-oq1-oq3-settlement/Solution.lean
python3 submissions/solutions/FORM-21864/artifacts/brean0-form-21864-godel-oq1-oq3-settlement/verify.py
```
