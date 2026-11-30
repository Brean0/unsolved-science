/-!
# FORM-21120: Nordhaus-Gaddum Inequalities and Hierarchy for Bipartite and Independent Matchings

Paper: Todd Fenstermacher, Soumendra Ganguly, Stephen Hedetniemi, and Renu Laskar,
"$P$-Matchings in Graphs: A Brief Survey with Some Open Problems",
arXiv:1805.03334 (2018), Sections 3, 4, and 6 (Open Questions OP-1 and OP-4).

Verbatim Open Questions addressed:
- Section 6 (OP-1): "find good upper bounds on `\beta_P` and good lower bounds on `\beta^-_P`
  for each of the `P`-matchings introduced."
- Section 6 (OP-4): "It would also be desirable to have Nordhaus-Gaddum type results for these
  parameters, i.e., to complete the following inequalities
    `? \le \beta_P(G) + \beta_P(\bar{G}) \le ?`
    `? \le \beta_P(G) \cdot \beta_P(\bar{G}) \le ?`"

## Exact Formalized Scope (Pure Lean 4.36.0 `Init`, zero Mathlib)

1. **Exact Definitions (matching Sections 1, 3, and 4 of arXiv:1805.03334)**:
   - Finite simple graphs `SimpleGraph n` on `Fin n` and graph complement `SimpleGraph.comp`.
   - Independence number `beta_0`, matching number `beta_1`, induced matching number `beta_star`,
     acyclic matching number `beta_ac`, bipartite matching number `beta_b` (Def. 4.4), and
     independent matching number `beta_i` (Def. 4.3).
   - Equivalence of Def. 4.4 (existence of an orientation `(X, Y)` with both `X, Y` independent)
     and 2-colorability of the induced subgraph `<M>` (`bipMatching_implies_twoColorable` and
     `twoColorable_implies_bipMatching`).

2. **OP-4: Complete Nordhaus-Gaddum Theorem for Bipartite Matching `beta_b`**:
   - Universal upper bounds (for all `n : Nat` and `G : SimpleGraph n`):
     `beta_b G + beta_b G.comp <= n / 2 + 2` (`bipartite_ng_sum_upper`) and
     `beta_b G * beta_b G.comp <= ((n / 2 + 2) * (n / 2 + 2)) / 4` (`bipartite_ng_prod_upper`).
   - Universal lower bounds (`n >= 2` for sum, all `n` for product):
     `1 <= beta_b G + beta_b G.comp` (`bipartite_ng_sum_lower`).
   - Exact small-`n` characterizations for `n = 0, 1, 2, 3` (`ng_n0`, `ng_n1`, `ng_n2`, `ng_n3`
     with realized extremal graphs `completeGraph 3` and `P3Graph`).
   - Full `n >= 4` Nordhaus-Gaddum theorem (`bipartite_ng_theorem`) with explicit infinite-family
     witnesses on `Fin n` proving ALL four bounds are tight for EVERY `n >= 4`:
     * `completeGraph n` achieves `beta_b = 1, beta_b comp = 0` (sum `1`, product `0`);
     * `matchingGraph n` (`(n/2) * K_2`) achieves `beta_b = n / 2, beta_b comp = 2` (sum `n / 2 + 2`);
     * `bipartiteProdWitness n` achieves `beta_b = (n / 2 + 3) / 2, beta_b comp = (n / 2 + 2) / 2`,
       simultaneously saturating sum `n / 2 + 2` and product `((n / 2 + 2)^2) / 4`.

3. **OP-4: Complete Nordhaus-Gaddum Theorem for Independent Matching `beta_i`**:
   - Universal upper bounds (all `n`): `beta_i G + beta_i G.comp <= 2 * (n / 2)` and
     `beta_i G * beta_i G.comp <= (n / 2) * (n / 2)`.
   - Universal lower bounds (`n >= 2`): `1 <= beta_i G + beta_i G.comp`.
   - Exact small-`n` cases `n = 0, 1, 2, 3` and full `n >= 4` theorem (`indep_ng_theorem`) with
     explicit infinite tightness families `completeGraph n` (lower bounds) and split graph
     `indepTightWitness n` (`beta_i = beta_i comp = n / 2`, saturating both upper bounds).

4. **OP-1: Structural Hierarchy and Strict Separations**:
   - Universal hierarchy (`op1_hierarchy`) for every `n : Nat` and `G : SimpleGraph n`:
     `beta_star G <= beta_ac G <= beta_b G <= beta_i G <= minNat (beta_0 G) (beta_1 G)`.
   - Minimal strict-separation witnesses:
     * `P4Graph` (`n = 4`): `beta_star = 1 < 2 = beta_ac`;
     * `C4Graph` (`n = 4`): `beta_ac = 1 < 2 = beta_b`;
     * `pawGraph` (`n = 4`): `beta_b = 1 < 2 = beta_i`;
     * `K4DisjK1` (`n = 5`, minimal overall): `beta_i = 1 < 2 = minNat beta_0 beta_1`;
     * `G7` (`n = 7`, `K_5` + two pendant leaves, minimal connected): `beta_i = 2 < 3 = minNat beta_0 beta_1`.

## Explicit Disclaimers (What is NOT claimed)
- Other open problems in Sections 5-6 of arXiv:1805.03334 (computational complexity of `beta_dc`,
  OP-2 characterization theorems, OP-3 Gallai identities, OP-5 complexity questions, lower
  parameters `beta^-_P`, and other `P`-matchings such as `beta_dc`, `beta_ur`, `beta^v_IR`,
  `beta^e_IR`, `beta_on`, `beta_cn`) are not claimed or resolved here.
-/

namespace FORM21120

-- ============================================================================
-- Section 1: Elementary Arithmetic, Classical Indicators, and Counting Helpers
-- ============================================================================

private theorem mul_le_mul_left_nat {a b : Nat} (k : Nat) (h : a ≤ b) : k * a ≤ k * b := by
  induction k with
  | zero => simp only [Nat.zero_mul]; exact Nat.le_refl 0
  | succ _ ih => simp only [Nat.succ_mul]; omega

private theorem mul_le_mul_right_nat {a b : Nat} (k : Nat) (h : a ≤ b) : a * k ≤ b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact mul_le_mul_left_nat k h

private theorem mul_le_mul_nat {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : a * b ≤ c * d :=
  Nat.le_trans (mul_le_mul_right_nat b h1) (mul_le_mul_left_nat c h2)

private theorem four_mul_le_sq_add (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  cases Classical.em (a ≤ b) with
  | inl _ =>
    let d := b - a
    have hb : b = a + d := by omega
    rw [hb]
    simp only [Nat.add_mul, Nat.mul_add]
    rw [Nat.mul_comm d a]
    omega
  | inr _ =>
    let d := a - b
    have ha : a = b + d := by omega
    rw [ha]
    simp only [Nat.add_mul, Nat.mul_add]
    rw [Nat.mul_comm d b]
    omega

private theorem prod_witness_arith (k : Nat) :
    ((k + 3) / 2) * ((k + 2) / 2) = ((k + 2) * (k + 2)) / 4 := by
  cases Classical.em (k % 2 = 0) with
  | inl _ =>
    let m := k / 2
    have hk : k = 2 * m := by omega
    have ha : (k + 3) / 2 = m + 1 := by omega
    have hb : (k + 2) / 2 = m + 1 := by omega
    rw [ha, hb, hk]
    have hm1 : (2 * m) * (2 * m) = 4 * (m * m) := by
      rw [Nat.mul_assoc 2 m (2 * m), Nat.mul_left_comm m 2 m]
      exact (Nat.mul_assoc 2 2 (m * m)).symm
    have hm2 : (2 * m) * 2 = 4 * m := by
      rw [Nat.mul_comm (2 * m) 2]
      exact (Nat.mul_assoc 2 2 m).symm
    have hm3 : 2 * (2 * m) = 4 * m := (Nat.mul_assoc 2 2 m).symm
    have hsq : (2 * m + 2) * (2 * m + 2) = 4 * ((m + 1) * (m + 1)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      rw [hm1, hm2, hm3]
    rw [hsq]
    omega
  | inr _ =>
    let m := k / 2
    have hk : k = 2 * m + 1 := by omega
    have ha : (k + 3) / 2 = m + 2 := by omega
    have hb : (k + 2) / 2 = m + 1 := by omega
    rw [ha, hb, hk]
    have hmul : (m + 2) * (m + 1) = m * m + 3 * m + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    have hm1 : (2 * m) * (2 * m) = 4 * (m * m) := by
      rw [Nat.mul_assoc 2 m (2 * m), Nat.mul_left_comm m 2 m]
      exact (Nat.mul_assoc 2 2 (m * m)).symm
    have hm2 : (2 * m) * 3 = 6 * m := by
      rw [Nat.mul_comm (2 * m) 3]
      exact (Nat.mul_assoc 3 2 m).symm
    have hm3 : 3 * (2 * m) = 6 * m := (Nat.mul_assoc 3 2 m).symm
    have hm4 : 4 * (m * m + 3 * m + 2) + 1 = 4 * (m * m) + 12 * m + 9 := by
      simp only [Nat.mul_add]
      rw [← Nat.mul_assoc 4 3 m]
    have hlhs : (2 * m + 3) * (2 * m + 3) = 4 * (m * m) + 12 * m + 9 := by
      simp only [Nat.add_mul, Nat.mul_add]
      rw [hm1, hm2, hm3]
      omega
    have h23 : 2 * m + 1 + 2 = 2 * m + 3 := by omega
    have hsq : (2 * m + 1 + 2) * (2 * m + 1 + 2) = 4 * (m * m + 3 * m + 2) + 1 := by
      rw [h23, hlhs, hm4]
    rw [hmul, hsq]
    omega

private theorem ite_pos' {α : Type} {c : Prop} [d : Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases d with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private theorem ite_neg' {α : Type} {c : Prop} [d : Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  cases d with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private theorem dite_pos' {α : Type} {c : Prop} [d : Decidable c] {t : c → α} {e : ¬c → α}
    (h : c) : (if hc : c then t hc else e hc) = t h := by
  cases d with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private theorem dite_neg' {α : Type} {c : Prop} [d : Decidable c] {t : c → α} {e : ¬c → α}
    (h : ¬c) : (if hc : c then t hc else e hc) = e h := by
  cases d with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

abbrev minNat (a b : Nat) : Nat :=
  if a ≤ b then a else b

theorem minNat_le_left (a b : Nat) : minNat a b ≤ a := by
  unfold minNat
  cases Classical.em (a ≤ b) with
  | inl h => rw [ite_pos' h]; exact Nat.le_refl a
  | inr h => rw [ite_neg' h]; omega

theorem minNat_le_right (a b : Nat) : minNat a b ≤ b := by
  unfold minNat
  cases Classical.em (a ≤ b) with
  | inl h => rw [ite_pos' h]; exact h
  | inr h => rw [ite_neg' h]; exact Nat.le_refl b

theorem le_minNat {a b c : Nat} (hb : a ≤ b) (hc : a ≤ c) : a ≤ minNat b c := by
  unfold minNat
  cases Classical.em (b ≤ c) with
  | inl h => rw [ite_pos' h]; exact hb
  | inr h => rw [ite_neg' h]; exact hc

/-- Classical 0/1 indicator of a proposition. -/
noncomputable def ind (P : Prop) : Nat :=
  @ite Nat P (Classical.propDecidable P) 1 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 :=
  ite_pos' (d := Classical.propDecidable P) h

theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 :=
  ite_neg' (d := Classical.propDecidable P) h

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  cases Classical.em P with
  | inl hp => rw [ind_pos hp]; exact Nat.le_refl 1
  | inr hnp => rw [ind_neg hnp]; exact Nat.zero_le 1

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  cases Classical.em P with
  | inl hp => rw [ind_pos hp, ind_pos (h hp)]; exact Nat.le_refl 1
  | inr hnp => rw [ind_neg hnp]; exact Nat.zero_le _

theorem ind_incl_excl (P Q : Prop) :
    ind P + ind Q = ind (P ∨ Q) + ind (P ∧ Q) := by
  cases Classical.em P with
  | inl hp =>
    cases Classical.em Q with
    | inl hq =>
      rw [ind_pos hp, ind_pos hq, ind_pos (Or.inl hp), ind_pos ⟨hp, hq⟩]
    | inr hnq =>
      rw [ind_pos hp, ind_neg hnq, ind_pos (Or.inl hp), ind_neg (fun h => hnq h.2)]
  | inr hnp =>
    cases Classical.em Q with
    | inl hq =>
      rw [ind_neg hnp, ind_pos hq, ind_pos (Or.inr hq), ind_neg (fun h => hnp h.1)]
    | inr hnq =>
      have hnor : ¬ (P ∨ Q) := fun h =>
        match h with
        | Or.inl hp => hnp hp
        | Or.inr hq => hnq hq
      rw [ind_neg hnp, ind_neg hnq, ind_neg hnor, ind_neg (fun h => hnp h.1)]

/-- Number of naturals `v < m` satisfying `P v`. -/
noncomputable def countPred (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m + 1 => countPred P m + ind (P m)

theorem countPred_le (P : Nat → Prop) (n : Nat) : countPred P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m _ =>
    dsimp [countPred]
    have hind := ind_le_one (P m)
    omega

theorem countPred_mono {P Q : Nat → Prop} (h : ∀ (v : Nat), P v → Q v) (n : Nat) :
    countPred P n ≤ countPred Q n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m _ =>
    dsimp [countPred]
    have hind := ind_mono (h m)
    omega

theorem countPred_congr {P Q : Nat → Prop} (n : Nat)
    (h : ∀ (v : Nat), v < n → (P v ↔ Q v)) :
    countPred P n = countPred Q n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [countPred]
    have ihm := ih (fun v hv => h v (by omega))
    have hm := h m (by omega)
    have hind : ind (P m) = ind (Q m) := by
      cases Classical.em (P m) with
      | inl hp => rw [ind_pos hp, ind_pos (hm.mp hp)]
      | inr hnp => rw [ind_neg hnp, ind_neg (fun hq => hnp (hm.mpr hq))]
    rw [ihm, hind]

theorem countPred_zero_of_false {P : Nat → Prop} (n : Nat)
    (h : ∀ (v : Nat), v < n → ¬ P v) : countPred P n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [countPred]
    have ihm := ih (fun v hv => h v (by omega))
    have hnm := h m (by omega)
    rw [ihm, ind_neg hnm]

theorem countPred_pos_of_witness {P : Nat → Prop} {c n : Nat}
    (hc : c < n) (hpc : P c) : 1 ≤ countPred P n := by
  induction n with
  | zero => omega
  | succ m ih =>
    dsimp [countPred]
    cases Classical.em (c = m) with
    | inl heq =>
      rw [heq] at hpc
      rw [ind_pos hpc]
      omega
    | inr _ =>
      have _ := ih (by omega)
      omega

theorem countPred_incl_excl (P Q : Nat → Prop) (n : Nat) :
    countPred P n + countPred Q n =
      countPred (fun v => P v ∨ Q v) n + countPred (fun v => P v ∧ Q v) n := by
  induction n with
  | zero => rfl
  | succ m _ =>
    dsimp [countPred]
    have hind := ind_incl_excl (P m) (Q m)
    omega

theorem countPred_or_le (P Q : Nat → Prop) (n : Nat) :
    countPred (fun v => P v ∨ Q v) n ≤ countPred P n + countPred Q n := by
  have h := countPred_incl_excl P Q n
  omega

theorem countPred_add_of_disj {P Q : Nat → Prop} (n : Nat)
    (h : ∀ (v : Nat), v < n → ¬ (P v ∧ Q v)) :
    countPred (fun v => P v ∨ Q v) n = countPred P n + countPred Q n := by
  have hie := countPred_incl_excl P Q n
  have hzero := countPred_zero_of_false n h
  omega

theorem countPred_at_most_one (P : Nat → Prop) (n : Nat)
    (huniq : ∀ (u v : Nat), u < n → v < n → P u → P v → u = v) :
    countPred P n ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le 1
  | succ m ih =>
    dsimp [countPred]
    cases Classical.em (P m) with
    | inl hpm =>
      have hzero : countPred P m = 0 := by
        apply countPred_zero_of_false
        intro v hv hpv
        have heq := huniq v m (by omega) (by omega) hpv hpm
        omega
      rw [hzero, ind_pos hpm]
      exact Nat.le_refl 1
    | inr hnpm =>
      have ihm := ih (fun u v hu hv => huniq u v (by omega) (by omega))
      rw [ind_neg hnpm]
      omega

private theorem countPred_remove_eq (P : Nat → Prop) (c : Nat) (hpc : P c) (n : Nat) (hc : c < n) :
    countPred (fun v => P v ∧ v ≠ c) n + 1 = countPred P n := by
  induction n with
  | zero => omega
  | succ m ih =>
    dsimp [countPred]
    cases Classical.em (c = m) with
    | inl heq =>
      have hpm : P m := by rw [← heq]; exact hpc
      have hne : ¬ (P m ∧ m ≠ c) := fun h => h.2 heq.symm
      have hcongr : countPred (fun v => P v ∧ v ≠ c) m = countPred P m := by
        apply countPred_congr
        intro v hv
        exact ⟨fun h => h.1, fun hp => ⟨hp, by omega⟩⟩
      rw [hcongr, ind_neg hne, ind_pos hpm] <;> omega
    | inr hne =>
      have ihm : countPred (fun v => P v ∧ v ≠ c) m + 1 = countPred P m := ih (by omega)
      have hind : ind (P m ∧ m ≠ c) = ind (P m) := by
        cases Classical.em (P m) with
        | inl hpm => rw [ind_pos ⟨hpm, fun h => hne h.symm⟩, ind_pos hpm]
        | inr hnpm => rw [ind_neg (fun h => hnpm h.1), ind_neg hnpm]
      rw [hind]
      have hcomm : countPred (fun v => P v ∧ v ≠ c) m + ind (P m) + 1 =
          (countPred (fun v => P v ∧ v ≠ c) m + 1) + ind (P m) :=
        Nat.add_right_comm _ (ind (P m)) 1
      rw [hcomm, ihm]

/-- Maximum `m ≤ n` satisfying `P m`, or `0` if none. -/
noncomputable def maxUpTo (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m + 1 => @ite Nat (P (m + 1)) (Classical.propDecidable (P (m + 1))) (m + 1) (maxUpTo P m)

theorem maxUpTo_le (P : Nat → Prop) (n : Nat) : maxUpTo P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m _ =>
    dsimp [maxUpTo]
    cases Classical.em (P (m + 1)) with
    | inl hp =>
      rw [ite_pos' (d := Classical.propDecidable (P (m + 1))) hp]
      exact Nat.le_refl (m + 1)
    | inr hnp =>
      rw [ite_neg' (d := Classical.propDecidable (P (m + 1))) hnp]
      omega

theorem maxUpTo_spec {P : Nat → Prop} (h0 : P 0) (n : Nat) : P (maxUpTo P n) := by
  induction n with
  | zero => exact h0
  | succ m ih =>
    dsimp [maxUpTo]
    cases Classical.em (P (m + 1)) with
    | inl hp =>
      rw [ite_pos' (d := Classical.propDecidable (P (m + 1))) hp]
      exact hp
    | inr hnp =>
      rw [ite_neg' (d := Classical.propDecidable (P (m + 1))) hnp]
      exact ih

theorem le_maxUpTo {P : Nat → Prop} {n k : Nat} (hk : k ≤ n) (hpk : P k) :
    k ≤ maxUpTo P n := by
  induction n with
  | zero => omega
  | succ m ih =>
    dsimp [maxUpTo]
    cases Classical.em (P (m + 1)) with
    | inl hp =>
      rw [ite_pos' (d := Classical.propDecidable (P (m + 1))) hp]
      exact hk
    | inr hnp =>
      rw [ite_neg' (d := Classical.propDecidable (P (m + 1))) hnp]
      have hkm : k ≤ m := by
        cases Classical.em (k = m + 1) with
        | inl heq =>
          rw [heq] at hpk
          exact absurd hpk hnp
        | inr _ => omega
      exact ih hkm

-- ============================================================================
-- Section 2: Finite Simple Graphs, Matchings, and P-Matching Parameters
-- ============================================================================

def Inj {α β : Type} (f : α → β) : Prop :=
  ∀ (a b : α), f a = f b → a = b

theorem card_le_countPred {n : Nat} :
    ∀ (k : Nat) (f : Fin k → Fin n), Inj f → ∀ (P : Nat → Prop),
      (∀ (i : Fin k), P (f i).val) → k ≤ countPred P n
  | 0, _, _, _, _ => Nat.zero_le _
  | m + 1, f, hf, P, hP => by
    let z : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let c : Nat := (f z).val
    have hcn : c < n := (f z).isLt
    have hpc : P c := hP z
    let P' : Nat → Prop := fun v => P v ∧ v ≠ c
    let f' : Fin m → Fin n := fun i => f ⟨i.val + 1, by omega⟩
    have hf' : Inj f' := by
      intro a b hab
      have hidx : (⟨a.val + 1, by omega⟩ : Fin (m + 1)) = ⟨b.val + 1, by omega⟩ := hf _ _ hab
      have hval : a.val + 1 = b.val + 1 := congrArg Fin.val hidx
      exact Fin.ext (by omega)
    have hP' : ∀ (i : Fin m), P' (f' i).val := by
      intro i
      refine ⟨hP ⟨i.val + 1, by omega⟩, ?_⟩
      intro heq
      have hfeq : f ⟨i.val + 1, by omega⟩ = f z := Fin.ext heq
      have hidx := hf _ _ hfeq
      have hval : i.val + 1 = 0 := congrArg Fin.val hidx
      omega
    have hih : m ≤ countPred P' n := card_le_countPred m f' hf' P' hP'
    have hrem : countPred P' n + 1 = countPred P n := countPred_remove_eq P c hpc n hcn
    omega

theorem inj_le_bound {n k : Nat} (f : Fin k → Fin n) (hf : Inj f) : k ≤ n := by
  have h1 := card_le_countPred k f hf (fun _ => True) (fun _ => trivial)
  have h2 := countPred_le (fun _ => True) n
  omega

/-- Reusable 2-element and 3-element vertex tuple helpers for concrete finite witnesses. -/
private def mkPair2 {n : Nat} (a b : Nat) (ha : a < n) (hb : b < n) : Fin 2 → Fin n :=
  fun i => if i.val = 0 then ⟨a, ha⟩ else ⟨b, hb⟩

private theorem mkPair2_spec {n a b : Nat} {ha : a < n} {hb : b < n} (i : Fin 2) :
    (i.val = 0 ∧ (mkPair2 a b ha hb i).val = a) ∨
    (i.val = 1 ∧ (mkPair2 a b ha hb i).val = b) := by
  have hi := i.isLt
  dsimp [mkPair2]
  cases Classical.em (i.val = 0) with
  | inl h0 => rw [ite_pos' h0]; exact Or.inl ⟨h0, rfl⟩
  | inr h0 => rw [ite_neg' h0]; exact Or.inr ⟨by omega, rfl⟩

private theorem mkPair2_inj {n a b : Nat} {ha : a < n} {hb : b < n} (hne : a ≠ b) :
    Inj (mkPair2 a b ha hb) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  have si := mkPair2_spec (ha := ha) (hb := hb) i
  have sj := mkPair2_spec (ha := ha) (hb := hb) j
  exact Fin.ext (by omega)

private theorem mkPair2_disj {n a b c d : Nat} {ha : a < n} {hb : b < n} {hc : c < n} {hd : d < n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∀ (i j : Fin 2), mkPair2 a b ha hb i ≠ mkPair2 c d hc hd j := by
  intro i j hij
  have hv := congrArg Fin.val hij
  have si := mkPair2_spec (ha := ha) (hb := hb) i
  have sj := mkPair2_spec (ha := hc) (hb := hd) j
  omega

private def mkTriple3 {n : Nat} (a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n) :
    Fin 3 → Fin n :=
  fun i => if i.val = 0 then ⟨a, ha⟩ else if i.val = 1 then ⟨b, hb⟩ else ⟨c, hc⟩

private theorem mkTriple3_spec {n a b c : Nat} {ha : a < n} {hb : b < n} {hc : c < n}
    (i : Fin 3) :
    (i.val = 0 ∧ (mkTriple3 a b c ha hb hc i).val = a) ∨
    (i.val = 1 ∧ (mkTriple3 a b c ha hb hc i).val = b) ∨
    (i.val = 2 ∧ (mkTriple3 a b c ha hb hc i).val = c) := by
  have hi := i.isLt
  dsimp [mkTriple3]
  cases Classical.em (i.val = 0) with
  | inl h0 => rw [ite_pos' h0]; exact Or.inl ⟨h0, rfl⟩
  | inr h0 =>
    rw [ite_neg' h0]
    cases Classical.em (i.val = 1) with
    | inl h1 => rw [ite_pos' h1]; exact Or.inr (Or.inl ⟨h1, rfl⟩)
    | inr h1 => rw [ite_neg' h1]; exact Or.inr (Or.inr ⟨by omega, rfl⟩)

private theorem mkTriple3_inj {n a b c : Nat} {ha : a < n} {hb : b < n} {hc : c < n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Inj (mkTriple3 a b c ha hb hc) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  have si := mkTriple3_spec (ha := ha) (hb := hb) (hc := hc) i
  have sj := mkTriple3_spec (ha := ha) (hb := hb) (hc := hc) j
  exact Fin.ext (by omega)

/-- Finite simple graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v : Fin n}, adj u v → adj v u
  loopless : ∀ (u : Fin n), ¬ adj u u

/-- Graph complement `\bar{G}` on the same vertex set `Fin n`. -/
def SimpleGraph.comp {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := u ≠ v ∧ ¬ G.adj u v
  symm := fun h => ⟨h.1.symm, fun hadj => h.2 (G.symm hadj)⟩
  loopless := fun _ h => h.1 rfl

/-- An independent set of size `k` in `G`. -/
def HasIndepSet {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ (f : Fin k → Fin n), Inj f ∧ ∀ (i j : Fin k), ¬ G.adj (f i) (f j)

/-- Oriented representation of a matching `M` of cardinality `k`. -/
def IsMatchingPair {n k : Nat} (G : SimpleGraph n) (x y : Fin k → Fin n) : Prop :=
  Inj x ∧ Inj y ∧ (∀ (i j : Fin k), x i ≠ y j) ∧ (∀ (i : Fin k), G.adj (x i) (y i))

def HasMatching {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ (x y : Fin k → Fin n), IsMatchingPair G x y

/-- Def. 4.3: Independent matching: has orientation `(X, Y)` with `X` independent. -/
def IsIndepMatching {n k : Nat} (G : SimpleGraph n) (x y : Fin k → Fin n) : Prop :=
  IsMatchingPair G x y ∧ (∀ (i j : Fin k), ¬ G.adj (x i) (x j))

def HasIndepMatching {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ (x y : Fin k → Fin n), IsIndepMatching G x y

/-- Def. 4.4: Bipartite matching: has orientation `(X, Y)` with both `X` and `Y` independent. -/
def IsBipMatching {n k : Nat} (G : SimpleGraph n) (x y : Fin k → Fin n) : Prop :=
  IsMatchingPair G x y ∧
  (∀ (i j : Fin k), ¬ G.adj (x i) (x j)) ∧
  (∀ (i j : Fin k), ¬ G.adj (y i) (y j))

def HasBipMatching {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ (x y : Fin k → Fin n), IsBipMatching G x y

/-- Sec. 3: Induced (strong) matching: `<M>` is a disjoint union of `K_2`'s. -/
def IsInducedMatching {n k : Nat} (G : SimpleGraph n) (x y : Fin k → Fin n) : Prop :=
  IsMatchingPair G x y ∧
  (∀ (i j : Fin k), ¬ G.adj (x i) (x j)) ∧
  (∀ (i j : Fin k), ¬ G.adj (y i) (y j)) ∧
  (∀ (i j : Fin k), i ≠ j → ¬ G.adj (x i) (y j))

def HasInducedMatching {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ (x y : Fin k → Fin n), IsInducedMatching G x y

/-- Vertex set `V(M)` saturated by matching `(x, y)`. -/
def MatchingVerts {n k : Nat} (x y : Fin k → Fin n) (v : Fin n) : Prop :=
  (∃ (i : Fin k), x i = v) ∨ (∃ (i : Fin k), y i = v)

private def nextIdx (m t : Nat) : Nat :=
  if t + 1 < m then t + 1 else 0

private theorem nextIdx_lt {m t : Nat} (ht : t < m) : nextIdx m t < m := by
  unfold nextIdx
  cases Classical.em (t + 1 < m) with
  | inl h => rw [ite_pos' h]; exact h
  | inr h => rw [ite_neg' h]; omega

/-- Simple cycle of length `m >= 3` inside induced subgraph `G[S]`. -/
def IsCycleIn {n : Nat} (G : SimpleGraph n) (S : Fin n → Prop)
    (m : Nat) (c : Fin m → Fin n) : Prop :=
  3 ≤ m ∧ Inj c ∧ (∀ (t : Fin m), S (c t)) ∧
  (∀ (t : Nat) (ht : t < m), G.adj (c ⟨t, ht⟩) (c ⟨nextIdx m t, nextIdx_lt ht⟩))

/-- `G[S]` is acyclic iff it contains no simple cycle. -/
def IsAcyclicSet {n : Nat} (G : SimpleGraph n) (S : Fin n → Prop) : Prop :=
  ¬ ∃ (m : Nat) (c : Fin m → Fin n), IsCycleIn G S m c

/-- Sec. 3: Acyclic matching: `<M>` is acyclic. -/
def IsAcyclicMatching {n k : Nat} (G : SimpleGraph n) (x y : Fin k → Fin n) : Prop :=
  IsMatchingPair G x y ∧ IsAcyclicSet G (MatchingVerts x y)

def HasAcyclicMatching {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ (x y : Fin k → Fin n), IsAcyclicMatching G x y

/-- Proper 2-coloring of induced subgraph `G[S]`. -/
def TwoColorable {n : Nat} (G : SimpleGraph n) (S : Fin n → Prop) : Prop :=
  ∃ (col : Fin n → Bool), ∀ (u v : Fin n), S u → S v → G.adj u v → col u ≠ col v

theorem matching_size_bound {n k : Nat} {G : SimpleGraph n} (h : HasMatching G k) :
    2 * k ≤ n := by
  cases h with
  | intro x hx =>
    cases hx with
    | intro y hy =>
      let Px : Nat → Prop := fun v => ∃ (i : Fin k), (x i).val = v
      let Py : Nat → Prop := fun v => ∃ (i : Fin k), (y i).val = v
      have hkx : k ≤ countPred Px n :=
        card_le_countPred k x hy.1 Px (fun i => ⟨i, rfl⟩)
      have hky : k ≤ countPred Py n :=
        card_le_countPred k y hy.2.1 Py (fun i => ⟨i, rfl⟩)
      have hdisj : ∀ (v : Nat), v < n → ¬ (Px v ∧ Py v) := by
        intro v _ hp
        cases hp.1 with
        | intro i hi =>
          cases hp.2 with
          | intro j hj =>
            have heq : x i = y j := Fin.ext (by omega)
            exact hy.2.2.1 i j heq
      have hsum : countPred (fun v => Px v ∨ Py v) n = countPred Px n + countPred Py n :=
        countPred_add_of_disj n hdisj
      have hle : countPred (fun v => Px v ∨ Py v) n ≤ n := countPred_le _ n
      omega

theorem matching_le_half {n k : Nat} {G : SimpleGraph n} (h : HasMatching G k) :
    k ≤ n / 2 := by
  have h2 := matching_size_bound h
  omega

private def emptyFinMap (n : Nat) : Fin 0 → Fin n :=
  fun i => False.elim (Nat.not_lt_zero i.val i.isLt)

private theorem hasIndepSet_zero {n : Nat} (_G : SimpleGraph n) : HasIndepSet _G 0 := by
  refine ⟨emptyFinMap n, ?_, ?_⟩
  · intro a; have ha := a.isLt; omega
  · intro i; have hi := i.isLt; omega

private theorem hasMatching_zero {n : Nat} (_G : SimpleGraph n) : HasMatching _G 0 := by
  refine ⟨emptyFinMap n, emptyFinMap n, ?_, ?_, ?_, ?_⟩
  · intro a; have ha := a.isLt; omega
  · intro a; have ha := a.isLt; omega
  · intro i; have hi := i.isLt; omega
  · intro i; have hi := i.isLt; omega

private theorem hasIndepMatching_zero {n : Nat} (_G : SimpleGraph n) : HasIndepMatching _G 0 := by
  refine ⟨emptyFinMap n, emptyFinMap n, ?_, ?_⟩
  · exact ⟨fun a => by have ha := a.isLt; omega, fun a => by have ha := a.isLt; omega,
           fun i => by have hi := i.isLt; omega, fun i => by have hi := i.isLt; omega⟩
  · intro i; have hi := i.isLt; omega

private theorem hasBipMatching_zero {n : Nat} (_G : SimpleGraph n) : HasBipMatching _G 0 := by
  refine ⟨emptyFinMap n, emptyFinMap n, ?_, ?_, ?_⟩
  · exact ⟨fun a => by have ha := a.isLt; omega, fun a => by have ha := a.isLt; omega,
           fun i => by have hi := i.isLt; omega, fun i => by have hi := i.isLt; omega⟩
  · intro i; have hi := i.isLt; omega
  · intro i; have hi := i.isLt; omega

private theorem hasAcyclicMatching_zero {n : Nat} (_G : SimpleGraph n) : HasAcyclicMatching _G 0 := by
  refine ⟨emptyFinMap n, emptyFinMap n, ?_, ?_⟩
  · exact ⟨fun a => by have ha := a.isLt; omega, fun a => by have ha := a.isLt; omega,
           fun i => by have hi := i.isLt; omega, fun i => by have hi := i.isLt; omega⟩
  · intro hcyc
    cases hcyc with
    | intro m hm =>
      cases hm with
      | intro c hc =>
        have _ := hc.1
        have hs := hc.2.2.1 ⟨0, by omega⟩
        cases hs with
        | inl hx =>
          cases hx with
          | intro i _ => have hi := i.isLt; omega
        | inr hy =>
          cases hy with
          | intro i _ => have hi := i.isLt; omega

private theorem hasInducedMatching_zero {n : Nat} (_G : SimpleGraph n) : HasInducedMatching _G 0 := by
  refine ⟨emptyFinMap n, emptyFinMap n, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun a => by have ha := a.isLt; omega, fun a => by have ha := a.isLt; omega,
           fun i => by have hi := i.isLt; omega, fun i => by have hi := i.isLt; omega⟩
  · intro i; have hi := i.isLt; omega
  · intro i; have hi := i.isLt; omega
  · intro i; have hi := i.isLt; omega

/-- Graph parameters defined as exact maxima over bounded cardinalities. -/
noncomputable def beta_0 {n : Nat} (G : SimpleGraph n) : Nat :=
  maxUpTo (HasIndepSet G) n

noncomputable def beta_1 {n : Nat} (G : SimpleGraph n) : Nat :=
  maxUpTo (HasMatching G) (n / 2)

noncomputable def beta_i {n : Nat} (G : SimpleGraph n) : Nat :=
  maxUpTo (HasIndepMatching G) (n / 2)

noncomputable def beta_b {n : Nat} (G : SimpleGraph n) : Nat :=
  maxUpTo (HasBipMatching G) (n / 2)

noncomputable def beta_ac {n : Nat} (G : SimpleGraph n) : Nat :=
  maxUpTo (HasAcyclicMatching G) (n / 2)

noncomputable def beta_star {n : Nat} (G : SimpleGraph n) : Nat :=
  maxUpTo (HasInducedMatching G) (n / 2)

theorem beta_0_spec {n : Nat} (G : SimpleGraph n) : HasIndepSet G (beta_0 G) :=
  maxUpTo_spec (hasIndepSet_zero G) n

theorem le_beta_0 {n k : Nat} {G : SimpleGraph n} (h : HasIndepSet G k) : k ≤ beta_0 G := by
  cases h with
  | intro f hf => exact le_maxUpTo (inj_le_bound f hf.1) ⟨f, hf⟩

theorem beta_0_le_of {n U : Nat} {G : SimpleGraph n}
    (h : ∀ (k : Nat), HasIndepSet G k → k ≤ U) : beta_0 G ≤ U :=
  h (beta_0 G) (beta_0_spec G)

theorem beta_1_spec {n : Nat} (G : SimpleGraph n) : HasMatching G (beta_1 G) :=
  maxUpTo_spec (hasMatching_zero G) (n / 2)

theorem le_beta_1 {n k : Nat} {G : SimpleGraph n} (h : HasMatching G k) : k ≤ beta_1 G :=
  le_maxUpTo (matching_le_half h) h

theorem beta_1_le_half {n : Nat} (G : SimpleGraph n) : beta_1 G ≤ n / 2 :=
  maxUpTo_le (HasMatching G) (n / 2)

theorem beta_1_le_of {n U : Nat} {G : SimpleGraph n}
    (h : ∀ (k : Nat), HasMatching G k → k ≤ U) : beta_1 G ≤ U :=
  h (beta_1 G) (beta_1_spec G)

theorem beta_i_spec {n : Nat} (G : SimpleGraph n) : HasIndepMatching G (beta_i G) :=
  maxUpTo_spec (hasIndepMatching_zero G) (n / 2)

theorem le_beta_i {n k : Nat} {G : SimpleGraph n} (h : HasIndepMatching G k) : k ≤ beta_i G := by
  cases h with
  | intro x hx =>
    cases hx with
    | intro y hy => exact le_maxUpTo (matching_le_half ⟨x, y, hy.1⟩) ⟨x, y, hy⟩

theorem beta_i_le_of {n U : Nat} {G : SimpleGraph n}
    (h : ∀ (k : Nat), HasIndepMatching G k → k ≤ U) : beta_i G ≤ U :=
  h (beta_i G) (beta_i_spec G)

theorem beta_b_spec {n : Nat} (G : SimpleGraph n) : HasBipMatching G (beta_b G) :=
  maxUpTo_spec (hasBipMatching_zero G) (n / 2)

theorem le_beta_b {n k : Nat} {G : SimpleGraph n} (h : HasBipMatching G k) : k ≤ beta_b G := by
  cases h with
  | intro x hx =>
    cases hx with
    | intro y hy => exact le_maxUpTo (matching_le_half ⟨x, y, hy.1⟩) ⟨x, y, hy⟩

theorem beta_b_le_of {n U : Nat} {G : SimpleGraph n}
    (h : ∀ (k : Nat), HasBipMatching G k → k ≤ U) : beta_b G ≤ U :=
  h (beta_b G) (beta_b_spec G)

theorem beta_ac_spec {n : Nat} (G : SimpleGraph n) : HasAcyclicMatching G (beta_ac G) :=
  maxUpTo_spec (hasAcyclicMatching_zero G) (n / 2)

theorem le_beta_ac {n k : Nat} {G : SimpleGraph n} (h : HasAcyclicMatching G k) : k ≤ beta_ac G := by
  cases h with
  | intro x hx =>
    cases hx with
    | intro y hy => exact le_maxUpTo (matching_le_half ⟨x, y, hy.1⟩) ⟨x, y, hy⟩

theorem beta_ac_le_of {n U : Nat} {G : SimpleGraph n}
    (h : ∀ (k : Nat), HasAcyclicMatching G k → k ≤ U) : beta_ac G ≤ U :=
  h (beta_ac G) (beta_ac_spec G)

theorem beta_star_spec {n : Nat} (G : SimpleGraph n) : HasInducedMatching G (beta_star G) :=
  maxUpTo_spec (hasInducedMatching_zero G) (n / 2)

theorem le_beta_star {n k : Nat} {G : SimpleGraph n} (h : HasInducedMatching G k) :
    k ≤ beta_star G := by
  cases h with
  | intro x hx =>
    cases hx with
    | intro y hy => exact le_maxUpTo (matching_le_half ⟨x, y, hy.1⟩) ⟨x, y, hy⟩

theorem beta_star_le_of {n U : Nat} {G : SimpleGraph n}
    (h : ∀ (k : Nat), HasInducedMatching G k → k ≤ U) : beta_star G ≤ U :=
  h (beta_star G) (beta_star_spec G)

-- ============================================================================
-- Section 3: Equivalence of Def. 4.4 and Bipartiteness of <M>, and OP-1 Hierarchy
-- ============================================================================

theorem bipMatching_implies_twoColorable {n k : Nat} {G : SimpleGraph n}
    {x y : Fin k → Fin n} (hb : IsBipMatching G x y) :
    TwoColorable G (MatchingVerts x y) := by
  refine ⟨fun v => @ite Bool (∃ (i : Fin k), x i = v)
    (Classical.propDecidable (∃ (i : Fin k), x i = v)) true false, ?_⟩
  intro u v hu hv hadj
  cases hu with
  | inl hux =>
    cases hux with
    | intro i hi =>
      cases hv with
      | inl hvx =>
        cases hvx with
        | intro j hj =>
          rw [← hi, ← hj] at hadj
          exact absurd hadj (hb.2.1 i j)
      | inr hvy =>
        cases hvy with
        | intro j hj =>
          have hux' : ∃ (i : Fin k), x i = u := ⟨i, hi⟩
          have hvx' : ¬ ∃ (i : Fin k), x i = v := by
            intro h
            cases h with
            | intro a ha =>
              have hxy : x a = y j := by rw [ha, hj]
              exact hb.1.2.2.1 a j hxy
          dsimp
          rw [ite_pos' (d := Classical.propDecidable (∃ (i : Fin k), x i = u)) hux']
          rw [ite_neg' (d := Classical.propDecidable (∃ (i : Fin k), x i = v)) hvx']
          intro hbool
          cases hbool
  | inr huy =>
    cases huy with
    | intro i hi =>
      cases hv with
      | inl hvx =>
        cases hvx with
        | intro j hj =>
          have hux' : ¬ ∃ (i : Fin k), x i = u := by
            intro h
            cases h with
            | intro a ha =>
              have hxy : x a = y i := by rw [ha, hi]
              exact hb.1.2.2.1 a i hxy
          have hvx' : ∃ (i : Fin k), x i = v := ⟨j, hj⟩
          dsimp
          rw [ite_neg' (d := Classical.propDecidable (∃ (i : Fin k), x i = u)) hux']
          rw [ite_pos' (d := Classical.propDecidable (∃ (i : Fin k), x i = v)) hvx']
          intro hbool
          cases hbool
      | inr hvy =>
        cases hvy with
        | intro j hj =>
          rw [← hi, ← hj] at hadj
          exact absurd hadj (hb.2.2 i j)

theorem twoColorable_implies_bipMatching {n k : Nat} {G : SimpleGraph n}
    {x y : Fin k → Fin n} (hm : IsMatchingPair G x y)
    (hcol : TwoColorable G (MatchingVerts x y)) :
    HasBipMatching G k := by
  cases hcol with
  | intro col hproper =>
    let x' : Fin k → Fin n := fun i => if col (x i) = true then x i else y i
    let y' : Fin k → Fin n := fun i => if col (x i) = true then y i else x i
    have hdiff : ∀ (i : Fin k), col (x i) ≠ col (y i) :=
      fun i => hproper (x i) (y i) (Or.inl ⟨i, rfl⟩) (Or.inr ⟨i, rfl⟩) (hm.2.2.2 i)
    have hcx' : ∀ (i : Fin k), col (x' i) = true := by
      intro i
      dsimp [x']
      cases Classical.em (col (x i) = true) with
      | inl ht => rw [ite_pos' ht]; exact ht
      | inr hf =>
        rw [ite_neg' hf]
        have hdi := hdiff i
        cases hcx : col (x i) <;> cases hcy : col (y i)
        · rw [hcx, hcy] at hdi; exact absurd rfl hdi
        · rfl
        · rw [hcx] at hf; exact absurd rfl hf
        · rfl
    have hcy' : ∀ (i : Fin k), col (y' i) = false := by
      intro i
      dsimp [y']
      cases Classical.em (col (x i) = true) with
      | inl ht =>
        rw [ite_pos' ht]
        have hdi := hdiff i
        rw [ht] at hdi
        cases hcy : col (y i)
        · rfl
        · rw [hcy] at hdi; exact absurd rfl hdi
      | inr hf =>
        rw [ite_neg' hf]
        cases hcx : col (x i)
        · rfl
        · rw [hcx] at hf; exact absurd rfl hf
    have hsx' : ∀ (i : Fin k), MatchingVerts x y (x' i) := by
      intro i
      dsimp [x']
      cases Classical.em (col (x i) = true) with
      | inl ht => rw [ite_pos' ht]; exact Or.inl ⟨i, rfl⟩
      | inr hf => rw [ite_neg' hf]; exact Or.inr ⟨i, rfl⟩
    have hsy' : ∀ (i : Fin k), MatchingVerts x y (y' i) := by
      intro i
      dsimp [y']
      cases Classical.em (col (x i) = true) with
      | inl ht => rw [ite_pos' ht]; exact Or.inr ⟨i, rfl⟩
      | inr hf => rw [ite_neg' hf]; exact Or.inl ⟨i, rfl⟩
    refine ⟨x', y', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j heq
      dsimp [x'] at heq
      cases Classical.em (col (x i) = true) with
      | inl hi =>
        rw [ite_pos' hi] at heq
        cases Classical.em (col (x j) = true) with
        | inl hj => rw [ite_pos' hj] at heq; exact hm.1 i j heq
        | inr hj => rw [ite_neg' hj] at heq; exact False.elim (hm.2.2.1 i j heq)
      | inr hi =>
        rw [ite_neg' hi] at heq
        cases Classical.em (col (x j) = true) with
        | inl hj => rw [ite_pos' hj] at heq; exact False.elim (hm.2.2.1 j i heq.symm)
        | inr hj => rw [ite_neg' hj] at heq; exact hm.2.1 i j heq
    · intro i j heq
      dsimp [y'] at heq
      cases Classical.em (col (x i) = true) with
      | inl hi =>
        rw [ite_pos' hi] at heq
        cases Classical.em (col (x j) = true) with
        | inl hj => rw [ite_pos' hj] at heq; exact hm.2.1 i j heq
        | inr hj => rw [ite_neg' hj] at heq; exact False.elim (hm.2.2.1 j i heq.symm)
      | inr hi =>
        rw [ite_neg' hi] at heq
        cases Classical.em (col (x j) = true) with
        | inl hj => rw [ite_pos' hj] at heq; exact False.elim (hm.2.2.1 i j heq)
        | inr hj => rw [ite_neg' hj] at heq; exact hm.1 i j heq
    · intro i j heq
      have h1 := hcx' i
      have h2 := hcy' j
      rw [heq] at h1
      rw [h1] at h2
      cases h2
    · intro i
      cases Classical.em (col (x i) = true) with
      | inl hi =>
        have hx' : x' i = x i := by dsimp [x']; rw [ite_pos' hi]
        have hy' : y' i = y i := by dsimp [y']; rw [ite_pos' hi]
        rw [hx', hy']; exact hm.2.2.2 i
      | inr hi =>
        have hx' : x' i = y i := by dsimp [x']; rw [ite_neg' hi]
        have hy' : y' i = x i := by dsimp [y']; rw [ite_neg' hi]
        rw [hx', hy']; exact G.symm (hm.2.2.2 i)
    · intro i j hadj
      have h := hproper (x' i) (x' j) (hsx' i) (hsx' j) hadj
      rw [hcx' i, hcx' j] at h
      exact h rfl
    · intro i j hadj
      have h := hproper (y' i) (y' j) (hsy' i) (hsy' j) hadj
      rw [hcy' i, hcy' j] at h
      exact h rfl

def IsPath {n : Nat} (G : SimpleGraph n) (S : Fin n → Prop)
    (m : Nat) (p : Fin (m + 1) → Fin n) : Prop :=
  Inj p ∧ (∀ (t : Fin (m + 1)), S (p t)) ∧
  (∀ (t : Nat) (ht : t < m), G.adj (p ⟨t, by omega⟩) (p ⟨t + 1, by omega⟩))

private theorem acyclic_leaf_lemma {n : Nat} {G : SimpleGraph n} {S : Fin n → Prop}
    (hacyc : IsAcyclicSet G S) {v0 : Fin n} (hv0 : S v0) :
    ∃ (v : Fin n), S v ∧ ∀ (w1 w2 : Fin n), S w1 → S w2 → G.adj v w1 → G.adj v w2 → w1 = w2 := by
  let HasPath : Nat → Prop := fun m => ∃ (p : Fin (m + 1) → Fin n), IsPath G S m p
  have hp0 : HasPath 0 := by
    refine ⟨fun _ => v0, ?_, ?_, ?_⟩
    · intro a b _; exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
    · intro _; exact hv0
    · intro t ht; omega
  let mMax := maxUpTo HasPath n
  have hmMax : HasPath mMax := maxUpTo_spec hp0 n
  have hnoSucc : ¬ HasPath (mMax + 1) := by
    intro hsucc
    cases hsucc with
    | intro p hp =>
      have hle : mMax + 2 ≤ n := inj_le_bound p hp.1
      have hup : mMax + 1 ≤ mMax := le_maxUpTo (by omega) ⟨p, hp⟩
      omega
  cases hmMax with
  | intro p hp =>
    let v : Fin n := p ⟨mMax, Nat.lt_succ_self mMax⟩
    have hsv : S v := hp.2.1 ⟨mMax, Nat.lt_succ_self mMax⟩
    have hstep : ∀ (w : Fin n), S w → G.adj v w →
        ∃ (t : Fin (mMax + 1)), p t = w ∧ t.val + 1 = mMax := by
      intro w hsw hadj
      cases Classical.em (∃ (t : Fin (mMax + 1)), p t = w) with
      | inr hnot =>
        let p' : Fin (mMax + 2) → Fin n :=
          fun t => if ht : t.val < mMax + 1 then p ⟨t.val, ht⟩ else w
        have hp' : IsPath G S (mMax + 1) p' := by
          refine ⟨?_, ?_, ?_⟩
          · intro a b hab
            dsimp [p'] at hab
            cases Classical.em (a.val < mMax + 1) with
            | inl ha =>
              rw [dite_pos' ha] at hab
              cases Classical.em (b.val < mMax + 1) with
              | inl hb =>
                rw [dite_pos' hb] at hab
                have heq := hp.1 _ _ hab
                have hv := congrArg Fin.val heq
                exact Fin.ext (by omega)
              | inr hb =>
                rw [dite_neg' hb] at hab
                exact False.elim (hnot ⟨⟨a.val, ha⟩, hab⟩)
            | inr ha =>
              rw [dite_neg' ha] at hab
              cases Classical.em (b.val < mMax + 1) with
              | inl hb =>
                rw [dite_pos' hb] at hab
                exact False.elim (hnot ⟨⟨b.val, hb⟩, hab.symm⟩)
              | inr _ =>
                have ha2 := a.isLt; have hb2 := b.isLt
                exact Fin.ext (by omega)
          · intro t
            dsimp [p']
            cases Classical.em (t.val < mMax + 1) with
            | inl ht => rw [dite_pos' ht]; exact hp.2.1 ⟨t.val, ht⟩
            | inr ht => rw [dite_neg' ht]; exact hsw
          · intro t ht
            dsimp [p']
            rw [dite_pos' ht]
            cases Classical.em (t + 1 < mMax + 1) with
            | inl ht1 =>
              rw [dite_pos' ht1]
              exact hp.2.2 t (by omega)
            | inr ht1 =>
              rw [dite_neg' ht1]
              have hpeq : (⟨t, ht⟩ : Fin (mMax + 1)) = ⟨mMax, Nat.lt_succ_self mMax⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hpeq]
              exact hadj
        exact False.elim (hnoSucc ⟨p', hp'⟩)
      | inl hex =>
        cases hex with
        | intro t hpt =>
          have hne_end : t.val ≠ mMax := by
            intro heq
            have hteq : t = ⟨mMax, Nat.lt_succ_self mMax⟩ := Fin.ext heq
            rw [hteq] at hpt
            have hvv : G.adj v v := by
              have h' := hadj
              dsimp [v] at h' ⊢
              rw [hpt] at h' ⊢
              exact h'
            exact G.loopless v hvv
          cases Classical.em (t.val + 1 < mMax) with
          | inl hgap =>
            let cLen := mMax - t.val + 1
            let c : Fin cLen → Fin n := fun r => p ⟨t.val + r.val, by have hr := r.isLt; omega⟩
            have hcyc : IsCycleIn G S cLen c := by
              refine ⟨by omega, ?_, ?_, ?_⟩
              · intro r1 r2 hr
                have heq := hp.1 _ _ hr
                have hval := congrArg Fin.val heq
                exact Fin.ext (by dsimp at hval; omega)
              · intro r
                exact hp.2.1 ⟨t.val + r.val, by have hr := r.isLt; omega⟩
              · intro r hr
                cases Classical.em (r + 1 < cLen) with
                | inl hrl =>
                  have hc1 : c ⟨r, hr⟩ = p ⟨t.val + r, by omega⟩ := rfl
                  have hc2 : c ⟨nextIdx cLen r, nextIdx_lt hr⟩ = p ⟨(t.val + r) + 1, by omega⟩ := by
                    apply congrArg p
                    apply Fin.ext
                    dsimp [nextIdx]
                    rw [ite_pos' hrl]
                    omega
                  rw [hc1, hc2]
                  exact hp.2.2 (t.val + r) (by omega)
                | inr hrl =>
                  have hc1 : c ⟨r, hr⟩ = p ⟨mMax, Nat.lt_succ_self mMax⟩ := by
                    apply congrArg p
                    apply Fin.ext
                    dsimp
                    omega
                  have hc2 : c ⟨nextIdx cLen r, nextIdx_lt hr⟩ = p t := by
                    apply congrArg p
                    apply Fin.ext
                    dsimp [nextIdx]
                    rw [ite_neg' hrl]
                    omega
                  rw [hc1, hc2, hpt]
                  exact hadj
            exact False.elim (hacyc ⟨cLen, c, hcyc⟩)
          | inr _ =>
            exact ⟨t, hpt, by have ht := t.isLt; omega⟩
    refine ⟨v, hsv, ?_⟩
    intro w1 w2 hsw1 hsw2 hadj1 hadj2
    cases hstep w1 hsw1 hadj1 with
    | intro t1 ht1 =>
      cases hstep w2 hsw2 hadj2 with
      | intro t2 ht2 =>
        have hteq : t1 = t2 := Fin.ext (by omega)
        rw [← ht1.1, ← ht2.1, hteq]

private theorem acyclic_two_colorable_aux {n : Nat} (G : SimpleGraph n) :
    ∀ (k : Nat) (S : Fin n → Prop),
      countPred (fun v => ∃ (hv : v < n), S ⟨v, hv⟩) n = k →
      IsAcyclicSet G S →
      TwoColorable G S
  | 0, S, hcnt, _ => by
    refine ⟨fun _ => true, ?_⟩
    intro u _ hsu _ _
    have hpos : 1 ≤ countPred (fun v => ∃ (hv : v < n), S ⟨v, hv⟩) n :=
      countPred_pos_of_witness u.isLt ⟨u.isLt, by
        have heq : (⟨u.val, u.isLt⟩ : Fin n) = u := Fin.ext rfl
        rw [heq]; exact hsu⟩
    omega
  | k + 1, S, hcnt, hacyc => by
    have hex : ∃ (v0 : Fin n), S v0 := by
      apply Classical.byContradiction
      intro hno
      have hzero : countPred (fun v => ∃ (hv : v < n), S ⟨v, hv⟩) n = 0 := by
        apply countPred_zero_of_false
        intro v _ hpv
        cases hpv with
        | intro hv hsv => exact hno ⟨⟨v, hv⟩, hsv⟩
      omega
    cases hex with
    | intro v0 hv0 =>
      cases acyclic_leaf_lemma hacyc hv0 with
      | intro v hv =>
        let S' : Fin n → Prop := fun u => S u ∧ u ≠ v
        have hacyc' : IsAcyclicSet G S' := by
          intro hcyc
          cases hcyc with
          | intro m hm =>
            cases hm with
            | intro c hc =>
              exact hacyc ⟨m, c, hc.1, hc.2.1, fun t => (hc.2.2.1 t).1, hc.2.2.2⟩
        let PS : Nat → Prop := fun w => ∃ (hw : w < n), S ⟨w, hw⟩
        let PS' : Nat → Prop := fun w => ∃ (hw : w < n), S' ⟨w, hw⟩
        have hcnt_ps : countPred PS n = k + 1 := hcnt
        have hcongr : countPred PS' n = countPred (fun w => PS w ∧ w ≠ v.val) n := by
          apply countPred_congr
          intro w _
          refine ⟨?_, ?_⟩
          · intro h
            cases h with
            | intro hw hsw =>
              exact ⟨⟨hw, hsw.1⟩, fun heq => hsw.2 (Fin.ext heq)⟩
          · intro h
            cases h.1 with
            | intro hw hsw =>
              exact ⟨hw, hsw, fun heq => h.2 (congrArg Fin.val heq)⟩
        have hpsv : PS v.val := ⟨v.isLt, by
          have heq : (⟨v.val, v.isLt⟩ : Fin n) = v := Fin.ext rfl
          rw [heq]; exact hv.1⟩
        have hrem : countPred (fun w => PS w ∧ w ≠ v.val) n + 1 = countPred PS n :=
          countPred_remove_eq PS v.val hpsv n v.isLt
        have hcnt' : countPred PS' n = k := by omega
        cases acyclic_two_colorable_aux G k S' hcnt' hacyc' with
        | intro col' hcol' =>
          cases Classical.em (∃ (u0 : Fin n), S' u0 ∧ G.adj v u0) with
          | inl hnbr =>
            cases hnbr with
            | intro u0 hu0 =>
              let col : Fin n → Bool :=
                fun x => @ite Bool (x = v) (Classical.propDecidable (x = v)) (!(col' u0)) (col' x)
              refine ⟨col, ?_⟩
              intro a b hsa hsb hadj
              cases Classical.em (a = v) with
              | inl hav =>
                have hbv : b ≠ v := by
                  intro hbv
                  rw [hav, hbv] at hadj
                  exact G.loopless v hadj
                have hadj_vb : G.adj v b := by rw [← hav]; exact hadj
                have hbu0 : b = u0 := hv.2 b u0 hsb hu0.1.1 hadj_vb hu0.2
                dsimp [col]
                rw [ite_pos' (d := Classical.propDecidable (a = v)) hav]
                rw [ite_neg' (d := Classical.propDecidable (b = v)) hbv]
                rw [hbu0]
                cases col' u0 <;> intro heq <;> cases heq
              | inr hav =>
                cases Classical.em (b = v) with
                | inl hbv =>
                  have hadj_va : G.adj v a := by rw [← hbv]; exact G.symm hadj
                  have hau0 : a = u0 := hv.2 a u0 hsa hu0.1.1 hadj_va hu0.2
                  dsimp [col]
                  rw [ite_neg' (d := Classical.propDecidable (a = v)) hav]
                  rw [ite_pos' (d := Classical.propDecidable (b = v)) hbv]
                  rw [hau0]
                  cases col' u0 <;> intro heq <;> cases heq
                | inr hbv =>
                  dsimp [col]
                  rw [ite_neg' (d := Classical.propDecidable (a = v)) hav]
                  rw [ite_neg' (d := Classical.propDecidable (b = v)) hbv]
                  exact hcol' a b ⟨hsa, hav⟩ ⟨hsb, hbv⟩ hadj
          | inr hnonbr =>
            refine ⟨col', ?_⟩
            intro a b hsa hsb hadj
            have hav : a ≠ v := by
              intro heq
              cases Classical.em (b = v) with
              | inl hbv => rw [heq, hbv] at hadj; exact G.loopless v hadj
              | inr hbv =>
                have hadj_vb : G.adj v b := by rw [← heq]; exact hadj
                exact hnonbr ⟨b, ⟨hsb, hbv⟩, hadj_vb⟩
            have hbv : b ≠ v := by
              intro heq
              have hadj_va : G.adj v a := by rw [← heq]; exact G.symm hadj
              exact hnonbr ⟨a, ⟨hsa, hav⟩, hadj_va⟩
            exact hcol' a b ⟨hsa, hav⟩ ⟨hsb, hbv⟩ hadj

theorem acyclic_two_colorable {n : Nat} {G : SimpleGraph n} {S : Fin n → Prop}
    (hacyc : IsAcyclicSet G S) : TwoColorable G S :=
  acyclic_two_colorable_aux G (countPred (fun v => ∃ (hv : v < n), S ⟨v, hv⟩) n) S rfl hacyc

theorem beta_star_le_beta_ac {n : Nat} (G : SimpleGraph n) : beta_star G ≤ beta_ac G := by
  apply beta_star_le_of
  intro k hk
  apply le_beta_ac
  cases hk with
  | intro x hx =>
    cases hx with
    | intro y hy =>
      refine ⟨x, y, hy.1, ?_⟩
      intro hcyc
      cases hcyc with
      | intro m hm =>
        cases hm with
        | intro c hc =>
          have hm3 : 3 ≤ m := hc.1
          have h0 : MatchingVerts x y (c ⟨0, by omega⟩) := hc.2.2.1 ⟨0, by omega⟩
          have hadj01 : G.adj (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) := by
            have h := hc.2.2.2 0 (by omega)
            have hlt : 0 + 1 < m := by omega
            have hid : (⟨nextIdx m 0, nextIdx_lt (by omega)⟩ : Fin m) = ⟨1, by omega⟩ := by
              apply Fin.ext
              dsimp [nextIdx]
              rw [ite_pos' hlt]
            rw [hid] at h
            exact h
          have hadj_last : G.adj (c ⟨m - 1, by omega⟩) (c ⟨0, by omega⟩) := by
            have h := hc.2.2.2 (m - 1) (by omega)
            have hnl : ¬ ((m - 1) + 1 < m) := by omega
            have hid : (⟨nextIdx m (m - 1), nextIdx_lt (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
              apply Fin.ext
              dsimp [nextIdx]
              rw [ite_neg' hnl]
            rw [hid] at h
            exact h
          have hadj0m : G.adj (c ⟨0, by omega⟩) (c ⟨m - 1, by omega⟩) := G.symm hadj_last
          have hv1 : MatchingVerts x y (c ⟨1, by omega⟩) := hc.2.2.1 ⟨1, by omega⟩
          have hvm : MatchingVerts x y (c ⟨m - 1, by omega⟩) := hc.2.2.1 ⟨m - 1, by omega⟩
          have huniq_x : ∀ (i : Fin k) (w : Fin n),
              MatchingVerts x y w → G.adj (x i) w → w = y i := by
            intro i w hw ha
            cases hw with
            | inl hwx =>
              cases hwx with
              | intro j hj => rw [← hj] at ha; exact False.elim (hy.2.1 i j ha)
            | inr hwy =>
              cases hwy with
              | intro j hj =>
                cases Classical.em (i = j) with
                | inl hij => rw [← hj, ← hij]
                | inr hij => rw [← hj] at ha; exact False.elim (hy.2.2.2 i j hij ha)
          have huniq_y : ∀ (i : Fin k) (w : Fin n),
              MatchingVerts x y w → G.adj (y i) w → w = x i := by
            intro i w hw ha
            cases hw with
            | inl hwx =>
              cases hwx with
              | intro j hj =>
                cases Classical.em (j = i) with
                | inl hji => rw [← hj, hji]
                | inr hji =>
                  have ha' : G.adj (x j) (y i) := by rw [hj]; exact G.symm ha
                  exact False.elim (hy.2.2.2 j i hji ha')
            | inr hwy =>
              cases hwy with
              | intro j hj => rw [← hj] at ha; exact False.elim (hy.2.2.1 i j ha)
          cases h0 with
          | inl h0x =>
            cases h0x with
            | intro i hi =>
              have w1 := huniq_x i _ hv1 (by rw [hi]; exact hadj01)
              have wm := huniq_x i _ hvm (by rw [hi]; exact hadj0m)
              have hceq : c ⟨1, by omega⟩ = c ⟨m - 1, by omega⟩ := by rw [w1, wm]
              have hval := congrArg Fin.val (hc.2.1 _ _ hceq)
              dsimp at hval
              omega
          | inr h0y =>
            cases h0y with
            | intro i hi =>
              have w1 := huniq_y i _ hv1 (by rw [hi]; exact hadj01)
              have wm := huniq_y i _ hvm (by rw [hi]; exact hadj0m)
              have hceq : c ⟨1, by omega⟩ = c ⟨m - 1, by omega⟩ := by rw [w1, wm]
              have hval := congrArg Fin.val (hc.2.1 _ _ hceq)
              dsimp at hval
              omega

theorem beta_ac_le_beta_b {n : Nat} (G : SimpleGraph n) : beta_ac G ≤ beta_b G := by
  apply beta_ac_le_of
  intro _ hk
  apply le_beta_b
  cases hk with
  | intro x hx =>
    cases hx with
    | intro y hy =>
      exact twoColorable_implies_bipMatching hy.1 (acyclic_two_colorable hy.2)

theorem beta_b_le_beta_i {n : Nat} (G : SimpleGraph n) : beta_b G ≤ beta_i G := by
  apply beta_b_le_of
  intro _ hk
  apply le_beta_i
  cases hk with
  | intro x hx =>
    cases hx with
    | intro y hy => exact ⟨x, y, hy.1, hy.2.1⟩

theorem beta_i_le_beta_0 {n : Nat} (G : SimpleGraph n) : beta_i G ≤ beta_0 G := by
  apply beta_i_le_of
  intro _ hk
  apply le_beta_0
  cases hk with
  | intro x hx =>
    cases hx with
    | intro y hy => exact ⟨x, hy.1.1, hy.2⟩

theorem beta_i_le_beta_1 {n : Nat} (G : SimpleGraph n) : beta_i G ≤ beta_1 G := by
  apply beta_i_le_of
  intro _ hk
  apply le_beta_1
  cases hk with
  | intro x hx =>
    cases hx with
    | intro y hy => exact ⟨x, y, hy.1⟩

/-- OP-1 Structural Hierarchy for every finite simple graph `G`. -/
theorem op1_hierarchy (n : Nat) (G : SimpleGraph n) :
    beta_star G ≤ beta_ac G ∧
    beta_ac G ≤ beta_b G ∧
    beta_b G ≤ beta_i G ∧
    beta_i G ≤ minNat (beta_0 G) (beta_1 G) :=
  ⟨beta_star_le_beta_ac G,
   beta_ac_le_beta_b G,
   beta_b_le_beta_i G,
   le_minNat (beta_i_le_beta_0 G) (beta_i_le_beta_1 G)⟩

-- ============================================================================
-- Section 4: OP-4 Nordhaus-Gaddum Inequalities for beta_b and beta_i
-- ============================================================================

theorem single_edge_bip {n : Nat} (G : SimpleGraph n) {u v : Fin n} (h : G.adj u v) :
    1 ≤ beta_b G := by
  apply le_beta_b
  refine ⟨fun _ => u, fun _ => v, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b _; exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
  · intro a b _; exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
  · intro _ _ heq; have huv : u = v := heq; rw [huv] at h; exact G.loopless v h
  · intro _; exact h
  · intro _ _ hadj; exact G.loopless u hadj
  · intro _ _ hadj; exact G.loopless v hadj

theorem bipartite_ng_sum_lower (n : Nat) (hn : 2 ≤ n) (G : SimpleGraph n) :
    1 ≤ beta_b G + beta_b G.comp := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [u, v] at hv
    omega
  cases Classical.em (G.adj u v) with
  | inl hadj =>
    have _ := single_edge_bip G hadj
    omega
  | inr hnadj =>
    have _ := single_edge_bip G.comp ⟨huv, hnadj⟩
    omega

theorem bipartite_ng_sum_upper (n : Nat) (G : SimpleGraph n) :
    beta_b G + beta_b G.comp ≤ n / 2 + 2 := by
  cases beta_b_spec G with
  | intro x1 hx1 =>
    cases hx1 with
    | intro y1 hy1 =>
      cases beta_b_spec G.comp with
      | intro x2 hx2 =>
        cases hx2 with
        | intro y2 hy2 =>
          let a := beta_b G
          let b := beta_b G.comp
          let X1 : Nat → Prop := fun v => ∃ (i : Fin a), (x1 i).val = v
          let Y1 : Nat → Prop := fun v => ∃ (i : Fin a), (y1 i).val = v
          let X2 : Nat → Prop := fun v => ∃ (j : Fin b), (x2 j).val = v
          let Y2 : Nat → Prop := fun v => ∃ (j : Fin b), (y2 j).val = v
          let P1 : Nat → Prop := fun v => X1 v ∨ Y1 v
          let P2 : Nat → Prop := fun v => X2 v ∨ Y2 v
          have ha_x : a ≤ countPred X1 n := card_le_countPred a x1 hy1.1.1 X1 (fun i => ⟨i, rfl⟩)
          have ha_y : a ≤ countPred Y1 n := card_le_countPred a y1 hy1.1.2.1 Y1 (fun i => ⟨i, rfl⟩)
          have hb_x : b ≤ countPred X2 n := card_le_countPred b x2 hy2.1.1 X2 (fun j => ⟨j, rfl⟩)
          have hb_y : b ≤ countPred Y2 n := card_le_countPred b y2 hy2.1.2.1 Y2 (fun j => ⟨j, rfl⟩)
          have hdisj1 : ∀ (v : Nat), v < n → ¬ (X1 v ∧ Y1 v) := by
            intro v _ h
            cases h.1 with
            | intro i hi =>
              cases h.2 with
              | intro j hj => exact hy1.1.2.2.1 i j (Fin.ext (by omega))
          have hdisj2 : ∀ (v : Nat), v < n → ¬ (X2 v ∧ Y2 v) := by
            intro v _ h
            cases h.1 with
            | intro i hi =>
              cases h.2 with
              | intro j hj => exact hy2.1.2.2.1 i j (Fin.ext (by omega))
          have hp1 : 2 * a ≤ countPred P1 n := by
            have hadd := countPred_add_of_disj n hdisj1
            change countPred P1 n = countPred X1 n + countPred Y1 n at hadd
            omega
          have hp2 : 2 * b ≤ countPred P2 n := by
            have hadd := countPred_add_of_disj n hdisj2
            change countPred P2 n = countPred X2 n + countPred Y2 n at hadd
            omega
          have inter_le_one : ∀ (A B : Nat → Prop),
              (∀ (u v : Nat) (hu : u < n) (hv : v < n), A u → A v → u ≠ v → ¬ G.adj ⟨u, hu⟩ ⟨v, hv⟩) →
              (∀ (u v : Nat) (hu : u < n) (hv : v < n), B u → B v → u ≠ v → ¬ G.comp.adj ⟨u, hu⟩ ⟨v, hv⟩) →
              countPred (fun v => A v ∧ B v) n ≤ 1 := by
            intro A B hA hB
            apply countPred_at_most_one
            intro u v hu hv hauv hbuv
            cases Classical.em (u = v) with
            | inl heq => exact heq
            | inr hne =>
              have hna : ¬ G.adj ⟨u, hu⟩ ⟨v, hv⟩ := hA u v hu hv hauv.1 hbuv.1 hne
              have hnb : ¬ G.comp.adj ⟨u, hu⟩ ⟨v, hv⟩ := hB u v hu hv hauv.2 hbuv.2 hne
              have hne_fin : (⟨u, hu⟩ : Fin n) ≠ ⟨v, hv⟩ := fun h => hne (congrArg Fin.val h)
              exact False.elim (hnb ⟨hne_fin, hna⟩)
          have hx1x2 : countPred (fun v => X1 v ∧ X2 v) n ≤ 1 := by
            apply inter_le_one
            · intro u v _ _ hu hv _
              cases hu with | intro i hi =>
              cases hv with | intro j hj =>
              have he1 : (⟨u, by omega⟩ : Fin n) = x1 i := Fin.ext hi.symm
              have he2 : (⟨v, by omega⟩ : Fin n) = x1 j := Fin.ext hj.symm
              rw [he1, he2]; exact hy1.2.1 i j
            · intro u v _ _ hu hv _
              cases hu with | intro i hi =>
              cases hv with | intro j hj =>
              have he1 : (⟨u, by omega⟩ : Fin n) = x2 i := Fin.ext hi.symm
              have he2 : (⟨v, by omega⟩ : Fin n) = x2 j := Fin.ext hj.symm
              rw [he1, he2]; exact hy2.2.1 i j
          have hx1y2 : countPred (fun v => X1 v ∧ Y2 v) n ≤ 1 := by
            apply inter_le_one
            · intro u v _ _ hu hv _
              cases hu with | intro i hi =>
              cases hv with | intro j hj =>
              have he1 : (⟨u, by omega⟩ : Fin n) = x1 i := Fin.ext hi.symm
              have he2 : (⟨v, by omega⟩ : Fin n) = x1 j := Fin.ext hj.symm
              rw [he1, he2]; exact hy1.2.1 i j
            · intro u v _ _ hu hv _
              cases hu with | intro i hi =>
              cases hv with | intro j hj =>
              have he1 : (⟨u, by omega⟩ : Fin n) = y2 i := Fin.ext hi.symm
              have he2 : (⟨v, by omega⟩ : Fin n) = y2 j := Fin.ext hj.symm
              rw [he1, he2]; exact hy2.2.2 i j
          have hy1x2 : countPred (fun v => Y1 v ∧ X2 v) n ≤ 1 := by
            apply inter_le_one
            · intro u v _ _ hu hv _
              cases hu with | intro i hi =>
              cases hv with | intro j hj =>
              have he1 : (⟨u, by omega⟩ : Fin n) = y1 i := Fin.ext hi.symm
              have he2 : (⟨v, by omega⟩ : Fin n) = y1 j := Fin.ext hj.symm
              rw [he1, he2]; exact hy1.2.2 i j
            · intro u v _ _ hu hv _
              cases hu with | intro i hi =>
              cases hv with | intro j hj =>
              have he1 : (⟨u, by omega⟩ : Fin n) = x2 i := Fin.ext hi.symm
              have he2 : (⟨v, by omega⟩ : Fin n) = x2 j := Fin.ext hj.symm
              rw [he1, he2]; exact hy2.2.1 i j
          have hy1y2 : countPred (fun v => Y1 v ∧ Y2 v) n ≤ 1 := by
            apply inter_le_one
            · intro u v _ _ hu hv _
              cases hu with | intro i hi =>
              cases hv with | intro j hj =>
              have he1 : (⟨u, by omega⟩ : Fin n) = y1 i := Fin.ext hi.symm
              have he2 : (⟨v, by omega⟩ : Fin n) = y1 j := Fin.ext hj.symm
              rw [he1, he2]; exact hy1.2.2 i j
            · intro u v _ _ hu hv _
              cases hu with | intro i hi =>
              cases hv with | intro j hj =>
              have he1 : (⟨u, by omega⟩ : Fin n) = y2 i := Fin.ext hi.symm
              have he2 : (⟨v, by omega⟩ : Fin n) = y2 j := Fin.ext hj.symm
              rw [he1, he2]; exact hy2.2.2 i j
          have hmono : countPred (fun v => P1 v ∧ P2 v) n ≤
              countPred (fun v => ((X1 v ∧ X2 v) ∨ (X1 v ∧ Y2 v)) ∨
                                   ((Y1 v ∧ X2 v) ∨ (Y1 v ∧ Y2 v))) n := by
            apply countPred_mono
            intro v h
            cases h.1 with
            | inl h1 =>
              cases h.2 with
              | inl h2 => exact Or.inl (Or.inl ⟨h1, h2⟩)
              | inr h2 => exact Or.inl (Or.inr ⟨h1, h2⟩)
            | inr h1 =>
              cases h.2 with
              | inl h2 => exact Or.inr (Or.inl ⟨h1, h2⟩)
              | inr h2 => exact Or.inr (Or.inr ⟨h1, h2⟩)
          have hcap1 := countPred_or_le
            (fun v => (X1 v ∧ X2 v) ∨ (X1 v ∧ Y2 v))
            (fun v => (Y1 v ∧ X2 v) ∨ (Y1 v ∧ Y2 v)) n
          have hcap2 := countPred_or_le (fun v => X1 v ∧ X2 v) (fun v => X1 v ∧ Y2 v) n
          have hcap3 := countPred_or_le (fun v => Y1 v ∧ X2 v) (fun v => Y1 v ∧ Y2 v) n
          have hcap4 : countPred (fun v => P1 v ∧ P2 v) n ≤ 4 := by omega
          have hie := countPred_incl_excl P1 P2 n
          have huni : countPred (fun v => P1 v ∨ P2 v) n ≤ n := countPred_le _ n
          have hsum_ab : a + b ≤ n / 2 + 2 := by omega
          exact hsum_ab

theorem bipartite_ng_prod_upper (n : Nat) (G : SimpleGraph n) :
    beta_b G * beta_b G.comp ≤ ((n / 2 + 2) * (n / 2 + 2)) / 4 := by
  have hsum : beta_b G + beta_b G.comp ≤ n / 2 + 2 := bipartite_ng_sum_upper n G
  have h1 : 4 * (beta_b G * beta_b G.comp) ≤
      (beta_b G + beta_b G.comp) * (beta_b G + beta_b G.comp) :=
    four_mul_le_sq_add (beta_b G) (beta_b G.comp)
  have h2 : (beta_b G + beta_b G.comp) * (beta_b G + beta_b G.comp) ≤
      (n / 2 + 2) * (n / 2 + 2) :=
    mul_le_mul_nat hsum hsum
  have _ : 4 * (beta_b G * beta_b G.comp) ≤ (n / 2 + 2) * (n / 2 + 2) :=
    Nat.le_trans h1 h2
  omega

theorem indep_ng_sum_lower (n : Nat) (hn : 2 ≤ n) (G : SimpleGraph n) :
    1 ≤ beta_i G + beta_i G.comp := by
  have _ := bipartite_ng_sum_lower n hn G
  have _ := beta_b_le_beta_i G
  have _ := beta_b_le_beta_i G.comp
  omega

theorem indep_ng_sum_upper (n : Nat) (G : SimpleGraph n) :
    beta_i G + beta_i G.comp ≤ 2 * (n / 2) := by
  have _ := Nat.le_trans (beta_i_le_beta_1 G) (beta_1_le_half G)
  have _ := Nat.le_trans (beta_i_le_beta_1 G.comp) (beta_1_le_half G.comp)
  omega

theorem indep_ng_prod_upper (n : Nat) (G : SimpleGraph n) :
    beta_i G * beta_i G.comp ≤ (n / 2) * (n / 2) := by
  have h1 := Nat.le_trans (beta_i_le_beta_1 G) (beta_1_le_half G)
  have h2 := Nat.le_trans (beta_i_le_beta_1 G.comp) (beta_1_le_half G.comp)
  exact mul_le_mul_nat h1 h2

-- ============================================================================
-- Section 5: Infinite Tightness Families (All n >= 4) and Small-n Cases
-- ============================================================================

/-- Complete graph `K_n`. -/
def completeGraph (n : Nat) : SimpleGraph n where
  adj u v := u ≠ v
  symm := fun h => h.symm
  loopless := fun _ h => h rfl

theorem completeGraph_beta_0_le_one (n : Nat) : beta_0 (completeGraph n) ≤ 1 := by
  apply beta_0_le_of
  intro k hk
  cases hk with
  | intro f hf =>
    cases Classical.em (2 ≤ k) with
    | inl _ =>
      have hne : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := by
        intro heq
        have hval := congrArg Fin.val (hf.1 _ _ heq)
        dsimp at hval
        omega
      exact False.elim (hf.2 ⟨0, by omega⟩ ⟨1, by omega⟩ hne)
    | inr _ => omega

theorem completeGraph_comp_beta_1_zero (n : Nat) : beta_1 (completeGraph n).comp = 0 := by
  have hle : beta_1 (completeGraph n).comp ≤ 0 := by
    apply beta_1_le_of
    intro k hk
    cases hk with
    | intro _ hx =>
      cases hx with
      | intro _ hy =>
        cases Classical.em (1 ≤ k) with
        | inl _ =>
          have hadj := hy.2.2.2 ⟨0, by omega⟩
          exact False.elim (hadj.2 hadj.1)
        | inr _ => omega
  omega

theorem completeGraph_ng_tight (n : Nat) (hn : 2 ≤ n) :
    beta_b (completeGraph n) = 1 ∧ beta_b (completeGraph n).comp = 0 ∧
    beta_i (completeGraph n) = 1 ∧ beta_i (completeGraph n).comp = 0 := by
  have _ : 1 ≤ beta_b (completeGraph n) := by
    apply single_edge_bip (completeGraph n) (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩)
    intro heq
    have hval : 0 = 1 := congrArg Fin.val heq
    omega
  have _ := beta_b_le_beta_i (completeGraph n)
  have _ := beta_i_le_beta_0 (completeGraph n)
  have _ := completeGraph_beta_0_le_one n
  have _ := completeGraph_comp_beta_1_zero n
  have _ := beta_i_le_beta_1 (completeGraph n).comp
  have _ := beta_b_le_beta_i (completeGraph n).comp
  omega

/-- Matching graph `(n/2) * K_2` (+ isolated vertex if `n` odd): sum witness for `beta_b`. -/
def matchingGraph (n : Nat) : SimpleGraph n where
  adj u v :=
    u.val < 2 * (n / 2) ∧ v.val < 2 * (n / 2) ∧
    ((u.val % 2 = 0 ∧ v.val = u.val + 1) ∨ (v.val % 2 = 0 ∧ u.val = v.val + 1))
  symm := fun h => ⟨h.2.1, h.1, match h.2.2 with | Or.inl a => Or.inr a | Or.inr a => Or.inl a⟩
  loopless := fun _ h => by
    cases h.2.2 with
    | inl _ => omega
    | inr _ => omega

theorem matchingGraph_sum_tight (n : Nat) (hn : 4 ≤ n) :
    beta_b (matchingGraph n) = n / 2 ∧
    beta_b (matchingGraph n).comp = 2 ∧
    beta_b (matchingGraph n) + beta_b (matchingGraph n).comp = n / 2 + 2 := by
  have hmg : n / 2 ≤ beta_b (matchingGraph n) := by
    apply le_beta_b
    let x : Fin (n / 2) → Fin n := fun j => ⟨2 * j.val, by have hj := j.isLt; omega⟩
    let y : Fin (n / 2) → Fin n := fun j => ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩
    refine ⟨x, y, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a b hab; exact Fin.ext (by have hv := congrArg Fin.val hab; dsimp [x] at hv; omega)
    · intro a b hab; exact Fin.ext (by have hv := congrArg Fin.val hab; dsimp [y] at hv; omega)
    · intro a b hab; have hv := congrArg Fin.val hab; dsimp [x, y] at hv; omega
    · intro j
      dsimp [matchingGraph, x, y]
      have hj := j.isLt
      exact ⟨by omega, by omega, Or.inl ⟨by omega, rfl⟩⟩
    · intro a b hadj
      dsimp [matchingGraph, x] at hadj
      cases hadj.2.2 with
      | inl _ => omega
      | inr _ => omega
    · intro a b hadj
      dsimp [matchingGraph, y] at hadj
      cases hadj.2.2 with
      | inl _ => omega
      | inr _ => omega
  have hcmg : 2 ≤ beta_b (matchingGraph n).comp := by
    apply le_beta_b
    let x := mkPair2 0 1 (by omega : 0 < n) (by omega : 1 < n)
    let y := mkPair2 2 3 (by omega : 2 < n) (by omega : 3 < n)
    refine ⟨x, y, ⟨mkPair2_inj (by omega), mkPair2_inj (by omega),
        mkPair2_disj (by omega) (by omega) (by omega) (by omega), ?_⟩, ?_, ?_⟩
    · intro j
      have sj : (j.val = 0 ∧ (x j).val = 0) ∨ (j.val = 1 ∧ (x j).val = 1) :=
        mkPair2_spec (ha := (by omega : 0 < n)) (hb := (by omega : 1 < n)) j
      have tj : (j.val = 0 ∧ (y j).val = 2) ∨ (j.val = 1 ∧ (y j).val = 3) :=
        mkPair2_spec (ha := (by omega : 2 < n)) (hb := (by omega : 3 < n)) j
      dsimp [SimpleGraph.comp, matchingGraph]
      refine ⟨fun heq => by have hv : (x j).val = (y j).val := congrArg Fin.val heq; omega, ?_⟩
      intro hadj
      cases hadj.2.2 with
      | inl _ => omega
      | inr _ => omega
    · intro a b hadj
      have sa : (a.val = 0 ∧ (x a).val = 0) ∨ (a.val = 1 ∧ (x a).val = 1) :=
        mkPair2_spec (ha := (by omega : 0 < n)) (hb := (by omega : 1 < n)) a
      have sb : (b.val = 0 ∧ (x b).val = 0) ∨ (b.val = 1 ∧ (x b).val = 1) :=
        mkPair2_spec (ha := (by omega : 0 < n)) (hb := (by omega : 1 < n)) b
      dsimp [SimpleGraph.comp, matchingGraph] at hadj
      have hne : (x a).val ≠ (x b).val := fun hv => hadj.1 (Fin.ext hv)
      have hpair : ((x a).val % 2 = 0 ∧ (x b).val = (x a).val + 1) ∨
          ((x b).val % 2 = 0 ∧ (x a).val = (x b).val + 1) := by
        cases sa with
        | inl _ =>
          cases sb with
          | inl _ => omega
          | inr _ => exact Or.inl ⟨by omega, by omega⟩
        | inr _ =>
          cases sb with
          | inl _ => exact Or.inr ⟨by omega, by omega⟩
          | inr _ => omega
      exact hadj.2 ⟨by omega, by omega, hpair⟩
    · intro a b hadj
      have sa : (a.val = 0 ∧ (y a).val = 2) ∨ (a.val = 1 ∧ (y a).val = 3) :=
        mkPair2_spec (ha := (by omega : 2 < n)) (hb := (by omega : 3 < n)) a
      have sb : (b.val = 0 ∧ (y b).val = 2) ∨ (b.val = 1 ∧ (y b).val = 3) :=
        mkPair2_spec (ha := (by omega : 2 < n)) (hb := (by omega : 3 < n)) b
      dsimp [SimpleGraph.comp, matchingGraph] at hadj
      have hne : (y a).val ≠ (y b).val := fun hv => hadj.1 (Fin.ext hv)
      have hpair : ((y a).val % 2 = 0 ∧ (y b).val = (y a).val + 1) ∨
          ((y b).val % 2 = 0 ∧ (y a).val = (y b).val + 1) := by
        cases sa with
        | inl _ =>
          cases sb with
          | inl _ => omega
          | inr _ => exact Or.inl ⟨by omega, by omega⟩
        | inr _ =>
          cases sb with
          | inl _ => exact Or.inr ⟨by omega, by omega⟩
          | inr _ => omega
      exact hadj.2 ⟨by omega, by omega, hpair⟩
  have _ := bipartite_ng_sum_upper n (matchingGraph n)
  have _ := Nat.le_trans (Nat.le_trans (beta_b_le_beta_i (matchingGraph n)) (beta_i_le_beta_1 _))
    (beta_1_le_half _)
  omega

/-- Simultaneous sum and product tightness witness for `beta_b` (`n >= 4`). -/
def bpwInX2 (n v : Nat) : Prop :=
  v < 2 ∨ (2 * ((n / 2 + 3) / 2) ≤ v ∧ v < 2 * (n / 2) ∧ v % 2 = 0)

def bpwInY2 (n v : Nat) : Prop :=
  (v = 2 ∨ v = 3) ∨ (2 * ((n / 2 + 3) / 2) ≤ v ∧ v < 2 * (n / 2) ∧ v % 2 = 1)

def bpwM1Edge (n u v : Nat) : Prop :=
  4 ≤ u ∧ u < 2 * ((n / 2 + 3) / 2) ∧ u % 2 = 0 ∧ v = u + 1

def bipartiteProdWitness (n : Nat) : SimpleGraph n where
  adj u v := u ≠ v ∧
    ((bpwInX2 n u.val ∧ bpwInX2 n v.val) ∨
     (bpwInY2 n u.val ∧ bpwInY2 n v.val) ∨
     bpwM1Edge n u.val v.val ∨
     bpwM1Edge n v.val u.val)
  symm := fun h => ⟨h.1.symm, match h.2 with
    | Or.inl a => Or.inl ⟨a.2, a.1⟩
    | Or.inr (Or.inl a) => Or.inr (Or.inl ⟨a.2, a.1⟩)
    | Or.inr (Or.inr (Or.inl a)) => Or.inr (Or.inr (Or.inr a))
    | Or.inr (Or.inr (Or.inr a)) => Or.inr (Or.inr (Or.inl a))⟩
  loopless := fun _ h => h.1 rfl

theorem bipartiteProdWitness_tight (n : Nat) (hn : 4 ≤ n) :
    beta_b (bipartiteProdWitness n) = (n / 2 + 3) / 2 ∧
    beta_b (bipartiteProdWitness n).comp = (n / 2 + 2) / 2 ∧
    beta_b (bipartiteProdWitness n) + beta_b (bipartiteProdWitness n).comp = n / 2 + 2 ∧
    beta_b (bipartiteProdWitness n) * beta_b (bipartiteProdWitness n).comp =
      ((n / 2 + 2) * (n / 2 + 2)) / 4 := by
  have ha_ge : (n / 2 + 3) / 2 ≤ beta_b (bipartiteProdWitness n) := by
    apply le_beta_b
    let x1 : Fin ((n / 2 + 3) / 2) → Fin n := fun j => ⟨2 * j.val, by have hj := j.isLt; omega⟩
    let y1 : Fin ((n / 2 + 3) / 2) → Fin n := fun j => ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩
    refine ⟨x1, y1, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j hij; exact Fin.ext (by have hv := congrArg Fin.val hij; dsimp [x1] at hv; omega)
    · intro i j hij; exact Fin.ext (by have hv := congrArg Fin.val hij; dsimp [y1] at hv; omega)
    · intro i j hij; have hv := congrArg Fin.val hij; dsimp [x1, y1] at hv; omega
    · intro j
      have hj := j.isLt
      dsimp [bipartiteProdWitness, bpwInX2, bpwInY2, bpwM1Edge, x1, y1]
      refine ⟨fun heq => by have hv := congrArg Fin.val heq; dsimp at hv; omega, ?_⟩
      cases Classical.em (j.val = 0) with
      | inl _ => exact Or.inl ⟨Or.inl (by omega), Or.inl (by omega)⟩
      | inr _ =>
        cases Classical.em (j.val = 1) with
        | inl _ => exact Or.inr (Or.inl ⟨Or.inl (by omega), Or.inl (by omega)⟩)
        | inr _ => exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
    · intro i j hadj
      have hi := i.isLt; have hj := j.isLt
      dsimp [bipartiteProdWitness, bpwInX2, bpwInY2, bpwM1Edge, x1] at hadj
      have hne : (x1 i).val ≠ (x1 j).val := fun hv => hadj.1 (Fin.ext hv)
      dsimp [x1] at hne
      cases hadj.2 with
      | inl _ => omega
      | inr h =>
        cases h with
        | inl _ => omega
        | inr h =>
          cases h with
          | inl _ => omega
          | inr _ => omega
    · intro i j hadj
      have hi := i.isLt; have hj := j.isLt
      dsimp [bipartiteProdWitness, bpwInX2, bpwInY2, bpwM1Edge, y1] at hadj
      have hne : (y1 i).val ≠ (y1 j).val := fun hv => hadj.1 (Fin.ext hv)
      dsimp [y1] at hne
      cases hadj.2 with
      | inl _ => omega
      | inr h =>
        cases h with
        | inl _ => omega
        | inr h =>
          cases h with
          | inl _ => omega
          | inr _ => omega
  have hb_ge : (n / 2 + 2) / 2 ≤ beta_b (bipartiteProdWitness n).comp := by
    apply le_beta_b
    let x2 : Fin ((n / 2 + 2) / 2) → Fin n := fun j =>
      if h0 : j.val = 0 then ⟨0, by omega⟩
      else if h1 : j.val = 1 then ⟨1, by omega⟩
      else ⟨2 * ((n / 2 + 3) / 2) + 2 * (j.val - 2), by have hj := j.isLt; omega⟩
    let y2 : Fin ((n / 2 + 2) / 2) → Fin n := fun j =>
      if h0 : j.val = 0 then ⟨2, by omega⟩
      else if h1 : j.val = 1 then ⟨3, by omega⟩
      else ⟨2 * ((n / 2 + 3) / 2) + 2 * (j.val - 2) + 1, by have hj := j.isLt; omega⟩
    have hx2_mem : ∀ (j : Fin ((n / 2 + 2) / 2)), bpwInX2 n (x2 j).val := by
      intro j; have hj := j.isLt
      dsimp [x2, bpwInX2]
      cases Classical.em (j.val = 0) with
      | inl h0 => rw [dite_pos' h0]; dsimp; exact Or.inl (by omega)
      | inr h0 =>
        rw [dite_neg' h0]
        cases Classical.em (j.val = 1) with
        | inl h1 => rw [dite_pos' h1]; dsimp; exact Or.inl (by omega)
        | inr h1 => rw [dite_neg' h1]; dsimp; exact Or.inr (by omega)
    have hy2_mem : ∀ (j : Fin ((n / 2 + 2) / 2)), bpwInY2 n (y2 j).val := by
      intro j; have hj := j.isLt
      dsimp [y2, bpwInY2]
      cases Classical.em (j.val = 0) with
      | inl h0 => rw [dite_pos' h0]; dsimp; exact Or.inl (by omega)
      | inr h0 =>
        rw [dite_neg' h0]
        cases Classical.em (j.val = 1) with
        | inl h1 => rw [dite_pos' h1]; dsimp; exact Or.inl (by omega)
        | inr h1 => rw [dite_neg' h1]; dsimp; exact Or.inr (by omega)
    have hx2_spec : ∀ (j : Fin ((n / 2 + 2) / 2)),
        (j.val = 0 ∧ (x2 j).val = 0) ∨
        (j.val = 1 ∧ (x2 j).val = 1) ∨
        (2 ≤ j.val ∧ (x2 j).val = 2 * ((n / 2 + 3) / 2) + 2 * (j.val - 2)) := by
      intro j; have hj := j.isLt; dsimp [x2]
      cases Classical.em (j.val = 0) with
      | inl h0 => rw [dite_pos' h0]; exact Or.inl ⟨h0, rfl⟩
      | inr h0 =>
        rw [dite_neg' h0]
        cases Classical.em (j.val = 1) with
        | inl h1 => rw [dite_pos' h1]; exact Or.inr (Or.inl ⟨h1, rfl⟩)
        | inr h1 => rw [dite_neg' h1]; exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    have hy2_spec : ∀ (j : Fin ((n / 2 + 2) / 2)),
        (j.val = 0 ∧ (y2 j).val = 2) ∨
        (j.val = 1 ∧ (y2 j).val = 3) ∨
        (2 ≤ j.val ∧ (y2 j).val = 2 * ((n / 2 + 3) / 2) + 2 * (j.val - 2) + 1) := by
      intro j; have hj := j.isLt; dsimp [y2]
      cases Classical.em (j.val = 0) with
      | inl h0 => rw [dite_pos' h0]; exact Or.inl ⟨h0, rfl⟩
      | inr h0 =>
        rw [dite_neg' h0]
        cases Classical.em (j.val = 1) with
        | inl h1 => rw [dite_pos' h1]; exact Or.inr (Or.inl ⟨h1, rfl⟩)
        | inr h1 => rw [dite_neg' h1]; exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    refine ⟨x2, y2, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      have hv := congrArg Fin.val hij
      have si := hx2_spec i; have sj := hx2_spec j
      have hi := i.isLt; have hj := j.isLt
      exact Fin.ext (by omega)
    · intro i j hij
      have hv := congrArg Fin.val hij
      have si := hy2_spec i; have sj := hy2_spec j
      have hi := i.isLt; have hj := j.isLt
      exact Fin.ext (by omega)
    · intro i j hij
      have hv := congrArg Fin.val hij
      have si := hx2_spec i; have sj := hy2_spec j
      have hi := i.isLt; have hj := j.isLt
      omega
    · intro j
      have sj := hx2_spec j; have tj := hy2_spec j
      have hj := j.isLt
      dsimp [SimpleGraph.comp, bipartiteProdWitness, bpwInX2, bpwInY2, bpwM1Edge]
      refine ⟨fun heq => by have hv : (x2 j).val = (y2 j).val := congrArg Fin.val heq; omega, ?_⟩
      intro hadj
      cases hadj.2 with
      | inl _ => omega
      | inr h =>
        cases h with
        | inl _ => omega
        | inr h =>
          cases h with
          | inl _ => omega
          | inr _ => omega
    · intro i j hadj
      dsimp [SimpleGraph.comp] at hadj
      exact hadj.2 ⟨hadj.1, Or.inl ⟨hx2_mem i, hx2_mem j⟩⟩
    · intro i j hadj
      dsimp [SimpleGraph.comp] at hadj
      exact hadj.2 ⟨hadj.1, Or.inr (Or.inl ⟨hy2_mem i, hy2_mem j⟩)⟩
  have _ := bipartite_ng_sum_upper n (bipartiteProdWitness n)
  have hba : beta_b (bipartiteProdWitness n) = (n / 2 + 3) / 2 := by omega
  have hbb : beta_b (bipartiteProdWitness n).comp = (n / 2 + 2) / 2 := by omega
  refine ⟨hba, hbb, by omega, ?_⟩
  rw [hba, hbb]
  exact prod_witness_arith (n / 2)

/-- Split-graph witness achieving `beta_i G = beta_i G.comp = n / 2` for all `n >= 4`. -/
def indepTightWitness (n : Nat) : SimpleGraph n where
  adj u v :=
    u ≠ v ∧
    ((n / 2 ≤ u.val ∧ u.val < 2 * (n / 2) ∧ n / 2 ≤ v.val ∧ v.val < 2 * (n / 2)) ∨
     (u.val < n / 2 ∧ v.val = n / 2 + u.val) ∨
     (v.val < n / 2 ∧ u.val = n / 2 + v.val))
  symm := fun h => ⟨h.1.symm, match h.2 with
    | Or.inl a => Or.inl ⟨a.2.2.1, a.2.2.2, a.1, a.2.1⟩
    | Or.inr (Or.inl a) => Or.inr (Or.inr a)
    | Or.inr (Or.inr a) => Or.inr (Or.inl a)⟩
  loopless := fun _ h => h.1 rfl

theorem indepTightWitness_tight (n : Nat) (hn : 4 ≤ n) :
    beta_i (indepTightWitness n) = n / 2 ∧
    beta_i (indepTightWitness n).comp = n / 2 ∧
    beta_i (indepTightWitness n) + beta_i (indepTightWitness n).comp = 2 * (n / 2) ∧
    beta_i (indepTightWitness n) * beta_i (indepTightWitness n).comp = (n / 2) * (n / 2) := by
  have hg : n / 2 ≤ beta_i (indepTightWitness n) := by
    apply le_beta_i
    let x1 : Fin (n / 2) → Fin n := fun j => ⟨j.val, by have hj := j.isLt; omega⟩
    let y1 : Fin (n / 2) → Fin n := fun j => ⟨n / 2 + j.val, by have hj := j.isLt; omega⟩
    refine ⟨x1, y1, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j hij; exact Fin.ext (by have hv := congrArg Fin.val hij; dsimp [x1] at hv; omega)
    · intro i j hij; exact Fin.ext (by have hv := congrArg Fin.val hij; dsimp [y1] at hv; omega)
    · intro i j hij; have hv := congrArg Fin.val hij; dsimp [x1, y1] at hv; omega
    · intro j; have hj := j.isLt
      dsimp [indepTightWitness, x1, y1]
      exact ⟨fun heq => by have hv : j.val = n / 2 + j.val := congrArg Fin.val heq; omega, Or.inr (Or.inl ⟨hj, rfl⟩)⟩
    · intro i j hadj
      have hi := i.isLt; have hj := j.isLt
      dsimp [indepTightWitness, x1] at hadj
      cases hadj.2 with
      | inl _ => omega
      | inr h =>
        cases h with
        | inl _ => omega
        | inr _ => omega
  have hgc : n / 2 ≤ beta_i (indepTightWitness n).comp := by
    apply le_beta_i
    let x2 : Fin (n / 2) → Fin n := fun j => ⟨n / 2 + j.val, by have hj := j.isLt; omega⟩
    let y2 : Fin (n / 2) → Fin n := fun j =>
      ⟨if j.val + 1 < n / 2 then j.val + 1 else 0, by
        cases Classical.em (j.val + 1 < n / 2) with
        | inl h => rw [ite_pos' h]; omega
        | inr h => rw [ite_neg' h]; omega⟩
    have hy2_spec : ∀ (j : Fin (n / 2)),
        (j.val + 1 < n / 2 ∧ (y2 j).val = j.val + 1) ∨
        (j.val + 1 = n / 2 ∧ (y2 j).val = 0) := by
      intro j; have hj := j.isLt; dsimp [y2]
      cases Classical.em (j.val + 1 < n / 2) with
      | inl h => rw [ite_pos' h]; exact Or.inl ⟨h, rfl⟩
      | inr h => rw [ite_neg' h]; exact Or.inr ⟨by omega, rfl⟩
    refine ⟨x2, y2, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j hij; exact Fin.ext (by have hv := congrArg Fin.val hij; dsimp [x2] at hv; omega)
    · intro i j hij
      have hv := congrArg Fin.val hij
      have si := hy2_spec i; have sj := hy2_spec j
      have hi := i.isLt; have hj := j.isLt
      exact Fin.ext (by omega)
    · intro i j hij
      have hv := congrArg Fin.val hij
      have sj := hy2_spec j
      have hi := i.isLt; have hj := j.isLt
      dsimp [x2] at hv
      omega
    · intro j
      have hj := j.isLt
      have sj := hy2_spec j
      dsimp [SimpleGraph.comp, indepTightWitness, x2]
      refine ⟨fun heq => by have hv : n / 2 + j.val = (y2 j).val := congrArg Fin.val heq; omega, ?_⟩
      intro hadj
      cases hadj.2 with
      | inl _ => omega
      | inr h =>
        cases h with
        | inl _ => omega
        | inr _ => omega
    · intro i j hadj
      have hi := i.isLt; have hj := j.isLt
      dsimp [SimpleGraph.comp, indepTightWitness, x2] at hadj
      exact hadj.2 ⟨hadj.1, Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩
  have _ := Nat.le_trans (beta_i_le_beta_1 (indepTightWitness n)) (beta_1_le_half _)
  have _ := Nat.le_trans (beta_i_le_beta_1 (indepTightWitness n).comp) (beta_1_le_half _)
  have he1 : beta_i (indepTightWitness n) = n / 2 := by omega
  have he2 : beta_i (indepTightWitness n).comp = n / 2 := by omega
  exact ⟨he1, he2, by omega, by rw [he1, he2]⟩

/-- Full OP-4 Nordhaus-Gaddum Theorem for Bipartite Matching (`n >= 4`, all four bounds tight). -/
theorem bipartite_ng_theorem (n : Nat) (hn : 4 ≤ n) :
    (∀ (G : SimpleGraph n),
      1 ≤ beta_b G + beta_b G.comp ∧
      beta_b G + beta_b G.comp ≤ n / 2 + 2 ∧
      beta_b G * beta_b G.comp ≤ ((n / 2 + 2) * (n / 2 + 2)) / 4) ∧
    (∃ (Gmin : SimpleGraph n),
      beta_b Gmin + beta_b Gmin.comp = 1 ∧ beta_b Gmin * beta_b Gmin.comp = 0) ∧
    (∃ (Gsum : SimpleGraph n),
      beta_b Gsum + beta_b Gsum.comp = n / 2 + 2) ∧
    (∃ (Gprod : SimpleGraph n),
      beta_b Gprod + beta_b Gprod.comp = n / 2 + 2 ∧
      beta_b Gprod * beta_b Gprod.comp = ((n / 2 + 2) * (n / 2 + 2)) / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G
    exact ⟨bipartite_ng_sum_lower n (by omega) G,
           bipartite_ng_sum_upper n G,
           bipartite_ng_prod_upper n G⟩
  · have hk := completeGraph_ng_tight n (by omega)
    exact ⟨completeGraph n, by omega, by rw [hk.1, hk.2.1]⟩
  · have hm := matchingGraph_sum_tight n hn
    exact ⟨matchingGraph n, hm.2.2⟩
  · have hp := bipartiteProdWitness_tight n hn
    exact ⟨bipartiteProdWitness n, hp.2.2.1, hp.2.2.2⟩

/-- Full OP-4 Nordhaus-Gaddum Theorem for Independent Matching (`n >= 4`, all four bounds tight). -/
theorem indep_ng_theorem (n : Nat) (hn : 4 ≤ n) :
    (∀ (G : SimpleGraph n),
      1 ≤ beta_i G + beta_i G.comp ∧
      beta_i G + beta_i G.comp ≤ 2 * (n / 2) ∧
      beta_i G * beta_i G.comp ≤ (n / 2) * (n / 2)) ∧
    (∃ (Gmin : SimpleGraph n),
      beta_i Gmin + beta_i Gmin.comp = 1 ∧ beta_i Gmin * beta_i Gmin.comp = 0) ∧
    (∃ (Gmax : SimpleGraph n),
      beta_i Gmax + beta_i Gmax.comp = 2 * (n / 2) ∧
      beta_i Gmax * beta_i Gmax.comp = (n / 2) * (n / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G
    exact ⟨indep_ng_sum_lower n (by omega) G,
           indep_ng_sum_upper n G,
           indep_ng_prod_upper n G⟩
  · have hk := completeGraph_ng_tight n (by omega)
    exact ⟨completeGraph n, by omega, by rw [hk.2.2.1, hk.2.2.2]⟩
  · have ht := indepTightWitness_tight n hn
    exact ⟨indepTightWitness n, ht.2.2.1, ht.2.2.2⟩

-- Exact small-n characterizations (n = 0, 1, 2, 3)

theorem ng_n0 (G : SimpleGraph 0) :
    beta_b G = 0 ∧ beta_b G.comp = 0 ∧ beta_i G = 0 ∧ beta_i G.comp = 0 := by
  have _ := Nat.le_trans (beta_b_le_beta_i G) (Nat.le_trans (beta_i_le_beta_1 G) (beta_1_le_half G))
  have _ := Nat.le_trans (beta_b_le_beta_i G.comp) (Nat.le_trans (beta_i_le_beta_1 G.comp) (beta_1_le_half G.comp))
  have _ := Nat.le_trans (beta_i_le_beta_1 G) (beta_1_le_half G)
  have _ := Nat.le_trans (beta_i_le_beta_1 G.comp) (beta_1_le_half G.comp)
  omega

theorem ng_n1 (G : SimpleGraph 1) :
    beta_b G = 0 ∧ beta_b G.comp = 0 ∧ beta_i G = 0 ∧ beta_i G.comp = 0 := by
  have _ := Nat.le_trans (beta_b_le_beta_i G) (Nat.le_trans (beta_i_le_beta_1 G) (beta_1_le_half G))
  have _ := Nat.le_trans (beta_b_le_beta_i G.comp) (Nat.le_trans (beta_i_le_beta_1 G.comp) (beta_1_le_half G.comp))
  have _ := Nat.le_trans (beta_i_le_beta_1 G) (beta_1_le_half G)
  have _ := Nat.le_trans (beta_i_le_beta_1 G.comp) (beta_1_le_half G.comp)
  omega

theorem ng_n2 (G : SimpleGraph 2) :
    beta_b G + beta_b G.comp = 1 ∧ beta_b G * beta_b G.comp = 0 ∧
    beta_i G + beta_i G.comp = 1 ∧ beta_i G * beta_i G.comp = 0 := by
  have _ := beta_i_le_beta_1 G
  have _ := beta_i_le_beta_1 G.comp
  have _ := Nat.le_trans (beta_i_le_beta_1 G) (beta_1_le_half G)
  have _ := Nat.le_trans (beta_i_le_beta_1 G.comp) (beta_1_le_half G.comp)
  have _ := beta_b_le_beta_i G
  have _ := beta_b_le_beta_i G.comp
  let u0 : Fin 2 := ⟨0, by omega⟩
  let u1 : Fin 2 := ⟨1, by omega⟩
  cases Classical.em (G.adj u0 u1) with
  | inl hadj =>
    have _ : 1 ≤ beta_b G := single_edge_bip G hadj
    have _ : beta_1 G.comp ≤ 0 := by
      apply beta_1_le_of
      intro k hk
      cases hk with | intro x hx => cases hx with | intro y hy =>
      cases Classical.em (1 ≤ k) with
      | inl _ =>
        have hxy := hy.2.2.2 ⟨0, by omega⟩
        have hxv := (x ⟨0, by omega⟩).isLt
        have hyv := (y ⟨0, by omega⟩).isLt
        have hne : (x ⟨0, by omega⟩).val ≠ (y ⟨0, by omega⟩).val :=
          fun hv => hxy.1 (Fin.ext hv)
        have hpair : ((x ⟨0, by omega⟩).val = 0 ∧ (y ⟨0, by omega⟩).val = 1) ∨
            ((x ⟨0, by omega⟩).val = 1 ∧ (y ⟨0, by omega⟩).val = 0) := by omega
        cases hpair with
        | inl p =>
          have hx0 : x ⟨0, by omega⟩ = u0 := Fin.ext p.1
          have hy1 : y ⟨0, by omega⟩ = u1 := Fin.ext p.2
          rw [hx0, hy1] at hxy
          exact False.elim (hxy.2 hadj)
        | inr p =>
          have hx1 : x ⟨0, by omega⟩ = u1 := Fin.ext p.1
          have hy0 : y ⟨0, by omega⟩ = u0 := Fin.ext p.2
          rw [hx1, hy0] at hxy
          exact False.elim (hxy.2 (G.symm hadj))
      | inr _ => omega
    have hbg_eq : beta_b G = 1 := by omega
    have hig_eq : beta_i G = 1 := by omega
    have hbc_eq : beta_b G.comp = 0 := by omega
    have hic_eq : beta_i G.comp = 0 := by omega
    refine ⟨by omega, ?_, by omega, ?_⟩
    · rw [hbg_eq, hbc_eq]
    · rw [hig_eq, hic_eq]
  | inr hnadj =>
    have hne01 : u0 ≠ u1 := fun h => by have hv : 0 = 1 := congrArg Fin.val h; omega
    have _ : 1 ≤ beta_b G.comp := single_edge_bip G.comp ⟨hne01, hnadj⟩
    have _ : beta_1 G ≤ 0 := by
      apply beta_1_le_of
      intro k hk
      cases hk with | intro x hx => cases hx with | intro y hy =>
      cases Classical.em (1 ≤ k) with
      | inl _ =>
        have hxy := hy.2.2.2 ⟨0, by omega⟩
        have hxv := (x ⟨0, by omega⟩).isLt
        have hyv := (y ⟨0, by omega⟩).isLt
        have hne : (x ⟨0, by omega⟩).val ≠ (y ⟨0, by omega⟩).val :=
          fun hv => hy.2.2.1 ⟨0, by omega⟩ ⟨0, by omega⟩ (Fin.ext hv)
        have hpair : ((x ⟨0, by omega⟩).val = 0 ∧ (y ⟨0, by omega⟩).val = 1) ∨
            ((x ⟨0, by omega⟩).val = 1 ∧ (y ⟨0, by omega⟩).val = 0) := by omega
        cases hpair with
        | inl p =>
          have hx0 : x ⟨0, by omega⟩ = u0 := Fin.ext p.1
          have hy1 : y ⟨0, by omega⟩ = u1 := Fin.ext p.2
          rw [hx0, hy1] at hxy
          exact False.elim (hnadj hxy)
        | inr p =>
          have hx1 : x ⟨0, by omega⟩ = u1 := Fin.ext p.1
          have hy0 : y ⟨0, by omega⟩ = u0 := Fin.ext p.2
          rw [hx1, hy0] at hxy
          exact False.elim (hnadj (G.symm hxy))
      | inr _ => omega
    have hbg_eq : beta_b G = 0 := by omega
    have hig_eq : beta_i G = 0 := by omega
    have hbc_eq : beta_b G.comp = 1 := by omega
    have hic_eq : beta_i G.comp = 1 := by omega
    refine ⟨by omega, ?_, by omega, ?_⟩
    · rw [hbg_eq, hbc_eq]
    · rw [hig_eq, hic_eq]

def P3Graph : SimpleGraph 3 where
  adj u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
             (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)
  symm := fun h => by
    cases h with
    | inl a => exact Or.inr (Or.inl ⟨a.2, a.1⟩)
    | inr h =>
      cases h with
      | inl a => exact Or.inl ⟨a.2, a.1⟩
      | inr h =>
        cases h with
        | inl a => exact Or.inr (Or.inr (Or.inr ⟨a.2, a.1⟩))
        | inr a => exact Or.inr (Or.inr (Or.inl ⟨a.2, a.1⟩))
  loopless := fun _ h => by
    cases h with
    | inl _ => omega
    | inr h => cases h with | inl _ => omega | inr h => cases h with | inl _ => omega | inr _ => omega

theorem ng_n3 :
    (∀ (G : SimpleGraph 3),
      1 ≤ beta_b G + beta_b G.comp ∧ beta_b G + beta_b G.comp ≤ 2 ∧
      beta_b G * beta_b G.comp ≤ 1 ∧
      1 ≤ beta_i G + beta_i G.comp ∧ beta_i G + beta_i G.comp ≤ 2 ∧
      beta_i G * beta_i G.comp ≤ 1) ∧
    (beta_b (completeGraph 3) + beta_b (completeGraph 3).comp = 1 ∧
     beta_b (completeGraph 3) * beta_b (completeGraph 3).comp = 0) ∧
    (beta_b P3Graph + beta_b P3Graph.comp = 2 ∧
     beta_b P3Graph * beta_b P3Graph.comp = 1 ∧
     beta_i P3Graph + beta_i P3Graph.comp = 2 ∧
     beta_i P3Graph * beta_i P3Graph.comp = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G
    have hb1 := Nat.le_trans (beta_b_le_beta_i G) (Nat.le_trans (beta_i_le_beta_1 G) (beta_1_le_half G))
    have hb2 := Nat.le_trans (beta_b_le_beta_i G.comp) (Nat.le_trans (beta_i_le_beta_1 G.comp) (beta_1_le_half G.comp))
    have hi1 := Nat.le_trans (beta_i_le_beta_1 G) (beta_1_le_half G)
    have hi2 := Nat.le_trans (beta_i_le_beta_1 G.comp) (beta_1_le_half G.comp)
    have hlow_b := bipartite_ng_sum_lower 3 (by omega) G
    have hlow_i := indep_ng_sum_lower 3 (by omega) G
    have hpb : beta_b G * beta_b G.comp ≤ 1 := mul_le_mul_nat hb1 hb2
    have hpi : beta_i G * beta_i G.comp ≤ 1 := mul_le_mul_nat hi1 hi2
    exact ⟨hlow_b, by omega, hpb, hlow_i, by omega, hpi⟩
  · have hk := completeGraph_ng_tight 3 (by omega)
    exact ⟨by omega, by rw [hk.1, hk.2.1]⟩
  · have _ : 1 ≤ beta_b P3Graph :=
      single_edge_bip P3Graph (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) (Or.inl ⟨rfl, rfl⟩)
    have _ : 1 ≤ beta_b P3Graph.comp := by
      apply single_edge_bip P3Graph.comp (u := ⟨0, by omega⟩) (v := ⟨2, by omega⟩)
      refine ⟨fun heq => by have hv : 0 = 2 := congrArg Fin.val heq; omega, ?_⟩
      intro hadj
      dsimp [P3Graph] at hadj
      cases hadj with
      | inl _ => omega
      | inr h => cases h with | inl _ => omega | inr h => cases h with | inl _ => omega | inr _ => omega
    have _ := Nat.le_trans (beta_b_le_beta_i P3Graph) (Nat.le_trans (beta_i_le_beta_1 P3Graph) (beta_1_le_half P3Graph))
    have _ := Nat.le_trans (beta_b_le_beta_i P3Graph.comp) (Nat.le_trans (beta_i_le_beta_1 P3Graph.comp) (beta_1_le_half P3Graph.comp))
    have _ := Nat.le_trans (beta_i_le_beta_1 P3Graph) (beta_1_le_half P3Graph)
    have _ := Nat.le_trans (beta_i_le_beta_1 P3Graph.comp) (beta_1_le_half P3Graph.comp)
    have _ := beta_b_le_beta_i P3Graph
    have _ := beta_b_le_beta_i P3Graph.comp
    have e1 : beta_b P3Graph = 1 := by omega
    have e2 : beta_b P3Graph.comp = 1 := by omega
    have e3 : beta_i P3Graph = 1 := by omega
    have e4 : beta_i P3Graph.comp = 1 := by omega
    refine ⟨by omega, ?_, by omega, ?_⟩
    · rw [e1, e2]
    · rw [e3, e4]

-- ============================================================================
-- Section 6: Strict Separation Witnesses for the OP-1 Hierarchy
-- ============================================================================

/-- `P_4` (`0-1-2-3`, `n = 4`): minimal witness separating `beta_* < beta_ac`. -/
def P4Graph : SimpleGraph 4 where
  adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := fun h => match h with | Or.inl a => Or.inr a | Or.inr a => Or.inl a
  loopless := fun _ h => by cases h with | inl _ => omega | inr _ => omega

theorem P4_separation :
    beta_star P4Graph = 1 ∧ beta_ac P4Graph = 2 ∧
    beta_b P4Graph = 2 ∧ beta_i P4Graph = 2 ∧
    beta_0 P4Graph = 2 ∧ beta_1 P4Graph = 2 := by
  have _ : 1 ≤ beta_star P4Graph := by
    apply le_beta_star
    refine ⟨fun _ => ⟨0, by omega⟩, fun _ => ⟨1, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a b _; exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
    · intro a b _; exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
    · intro _ _ heq; have hval : 0 = 1 := congrArg Fin.val heq; omega
    · intro _; exact Or.inl rfl
    · intro _ _ hadj; exact P4Graph.loopless _ hadj
    · intro _ _ hadj; exact P4Graph.loopless _ hadj
    · intro a b _ _; have ha := a.isLt; have hb := b.isLt; omega
  have _ : beta_star P4Graph ≤ 1 := by
    apply beta_star_le_of
    intro k hk
    cases hk with | intro x hx => cases hx with | intro y hy =>
    cases Classical.em (2 ≤ k) with
    | inr _ => omega
    | inl _ =>
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      have ha0 : P4Graph.adj (x i0) (y i0) := hy.1.2.2.2 i0
      have ha1 : P4Graph.adj (x i1) (y i1) := hy.1.2.2.2 i1
      have hne_xx : (x i0).val ≠ (x i1).val := fun hv => by
        have hiv := congrArg Fin.val (hy.1.1 i0 i1 (Fin.ext hv))
        dsimp [i0, i1] at hiv
        omega
      have hne_yy : (y i0).val ≠ (y i1).val := fun hv => by
        have hiv := congrArg Fin.val (hy.1.2.1 i0 i1 (Fin.ext hv))
        dsimp [i0, i1] at hiv
        omega
      have hne_x0y1 : (x i0).val ≠ (y i1).val := fun hv => hy.1.2.2.1 i0 i1 (Fin.ext hv)
      have hne_x1y0 : (x i1).val ≠ (y i0).val := fun hv => hy.1.2.2.1 i1 i0 (Fin.ext hv)
      have hne_x0y0 : (x i0).val ≠ (y i0).val := fun hv => hy.1.2.2.1 i0 i0 (Fin.ext hv)
      have hne_x1y1 : (x i1).val ≠ (y i1).val := fun hv => hy.1.2.2.1 i1 i1 (Fin.ext hv)
      have hx0_lt := (x i0).isLt; have hy0_lt := (y i0).isLt
      have hx1_lt := (x i1).isLt; have hy1_lt := (y i1).isLt
      dsimp [P4Graph] at ha0 ha1
      have h12 :
          (((x i0).val = 1 ∨ (y i0).val = 1) ∧ ((x i1).val = 2 ∨ (y i1).val = 2)) ∨
          (((x i1).val = 1 ∨ (y i1).val = 1) ∧ ((x i0).val = 2 ∨ (y i0).val = 2)) := by
        omega
      cases h12 with
      | inl h =>
        cases h.1 with
        | inl _ =>
          cases h.2 with
          | inl _ =>
            have ha : P4Graph.adj (x i0) (x i1) := by dsimp [P4Graph]; exact Or.inl (by omega)
            exact False.elim (hy.2.1 i0 i1 ha)
          | inr _ =>
            have ha : P4Graph.adj (x i0) (y i1) := by dsimp [P4Graph]; exact Or.inl (by omega)
            exact False.elim (hy.2.2.2 i0 i1 (fun hi => by have hv := congrArg Fin.val hi; dsimp [i0, i1] at hv; omega) ha)
        | inr _ =>
          cases h.2 with
          | inl _ =>
            have ha : P4Graph.adj (x i1) (y i0) := by dsimp [P4Graph]; exact Or.inr (by omega)
            exact False.elim (hy.2.2.2 i1 i0 (fun hi => by have hv := congrArg Fin.val hi; dsimp [i0, i1] at hv; omega) ha)
          | inr _ =>
            have ha : P4Graph.adj (y i0) (y i1) := by dsimp [P4Graph]; exact Or.inl (by omega)
            exact False.elim (hy.2.2.1 i0 i1 ha)
      | inr h =>
        cases h.1 with
        | inl _ =>
          cases h.2 with
          | inl _ =>
            have ha : P4Graph.adj (x i1) (x i0) := by dsimp [P4Graph]; exact Or.inl (by omega)
            exact False.elim (hy.2.1 i1 i0 ha)
          | inr _ =>
            have ha : P4Graph.adj (x i1) (y i0) := by dsimp [P4Graph]; exact Or.inl (by omega)
            exact False.elim (hy.2.2.2 i1 i0 (fun hi => by have hv := congrArg Fin.val hi; dsimp [i0, i1] at hv; omega) ha)
        | inr _ =>
          cases h.2 with
          | inl _ =>
            have ha : P4Graph.adj (x i0) (y i1) := by dsimp [P4Graph]; exact Or.inr (by omega)
            exact False.elim (hy.2.2.2 i0 i1 (fun hi => by have hv := congrArg Fin.val hi; dsimp [i0, i1] at hv; omega) ha)
          | inr _ =>
            have ha : P4Graph.adj (y i1) (y i0) := by dsimp [P4Graph]; exact Or.inl (by omega)
            exact False.elim (hy.2.2.1 i1 i0 ha)
  have _ : 2 ≤ beta_ac P4Graph := by
    apply le_beta_ac
    let x := mkPair2 0 2 (by omega : 0 < 4) (by omega : 2 < 4)
    let y := mkPair2 1 3 (by omega : 1 < 4) (by omega : 3 < 4)
    refine ⟨x, y, ⟨mkPair2_inj (by omega), mkPair2_inj (by omega),
        mkPair2_disj (by omega) (by omega) (by omega) (by omega), ?_⟩, ?_⟩
    · intro j
      have sj : (j.val = 0 ∧ (x j).val = 0) ∨ (j.val = 1 ∧ (x j).val = 2) :=
        mkPair2_spec (ha := (by omega : 0 < 4)) (hb := (by omega : 2 < 4)) j
      have tj : (j.val = 0 ∧ (y j).val = 1) ∨ (j.val = 1 ∧ (y j).val = 3) :=
        mkPair2_spec (ha := (by omega : 1 < 4)) (hb := (by omega : 3 < 4)) j
      dsimp [P4Graph]
      exact Or.inl (by omega)
    · intro hcyc
      cases hcyc with | intro m hm => cases hm with | intro c hc =>
      have _ := hc.1
      have hin12 : ∀ (t : Fin m), (c t).val = 1 ∨ (c t).val = 2 := by
        intro t
        have ht_lt := t.isLt
        let prev : Fin m := ⟨if t.val = 0 then m - 1 else t.val - 1, by
          cases Classical.em (t.val = 0) with
          | inl h0 => rw [ite_pos' h0]; omega
          | inr h0 => rw [ite_neg' h0]; omega⟩
        let next : Fin m := ⟨nextIdx m t.val, nextIdx_lt ht_lt⟩
        have hpn_ne : (c prev).val ≠ (c next).val := by
          intro hv
          have hiv := congrArg Fin.val (hc.2.1 prev next (Fin.ext hv))
          dsimp [prev, next, nextIdx] at hiv
          cases Classical.em (t.val = 0) with
          | inl h0 =>
            rw [ite_pos' h0] at hiv
            have hlt : t.val + 1 < m := by omega
            rw [ite_pos' hlt] at hiv
            omega
          | inr h0 =>
            rw [ite_neg' h0] at hiv
            cases Classical.em (t.val + 1 < m) with
            | inl hlt => rw [ite_pos' hlt] at hiv; omega
            | inr hlt => rw [ite_neg' hlt] at hiv; omega
        have hadj_next : P4Graph.adj (c t) (c next) := by
          have h := hc.2.2.2 t.val ht_lt
          have hte : (⟨t.val, ht_lt⟩ : Fin m) = t := Fin.ext rfl
          rw [hte] at h
          exact h
        have hadj_prev : P4Graph.adj (c prev) (c t) := by
          cases Classical.em (t.val = 0) with
          | inl h0 =>
            have hnl : ¬ ((m - 1) + 1 < m) := by omega
            have h := hc.2.2.2 (m - 1) (by omega)
            have he1 : (⟨m - 1, by omega⟩ : Fin m) = prev := by
              apply Fin.ext; dsimp [prev]; rw [ite_pos' h0]
            have he2 : (⟨nextIdx m (m - 1), nextIdx_lt (by omega)⟩ : Fin m) = t := by
              apply Fin.ext; dsimp [nextIdx]; rw [ite_neg' hnl]; omega
            rw [he1, he2] at h
            exact h
          | inr h0 =>
            have hlt : (t.val - 1) + 1 < m := by omega
            have h := hc.2.2.2 (t.val - 1) (by omega)
            have he1 : (⟨t.val - 1, by omega⟩ : Fin m) = prev := by
              apply Fin.ext; dsimp [prev]; rw [ite_neg' h0]
            have he2 : (⟨nextIdx m (t.val - 1), nextIdx_lt (by omega)⟩ : Fin m) = t := by
              apply Fin.ext; dsimp [nextIdx]; rw [ite_pos' hlt]; omega
            rw [he1, he2] at h
            exact h
        dsimp [P4Graph] at hadj_next hadj_prev
        have _ := (c t).isLt
        omega
      have hc0 := hin12 ⟨0, by omega⟩
      have hc1 := hin12 ⟨1, by omega⟩
      have hc2 := hin12 ⟨2, by omega⟩
      have h01 : (c ⟨0, by omega⟩).val ≠ (c ⟨1, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hc.2.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have h02 : (c ⟨0, by omega⟩).val ≠ (c ⟨2, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hc.2.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have h12 : (c ⟨1, by omega⟩).val ≠ (c ⟨2, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hc.2.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      omega
  have _ := beta_ac_le_beta_b P4Graph
  have _ := beta_b_le_beta_i P4Graph
  have _ := beta_i_le_beta_0 P4Graph
  have _ := beta_i_le_beta_1 P4Graph
  have _ := beta_1_le_half P4Graph
  have _ : beta_0 P4Graph ≤ 2 := by
    apply beta_0_le_of
    intro k hk
    cases hk with | intro f hf =>
    cases Classical.em (3 ≤ k) with
    | inr _ => omega
    | inl _ =>
      have hv0 := (f ⟨0, by omega⟩).isLt
      have hv1 := (f ⟨1, by omega⟩).isLt
      have hv2 := (f ⟨2, by omega⟩).isLt
      have h01 : (f ⟨0, by omega⟩).val ≠ (f ⟨1, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have h02 : (f ⟨0, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have h12 : (f ⟨1, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have ha01 := hf.2 ⟨0, by omega⟩ ⟨1, by omega⟩
      have ha02 := hf.2 ⟨0, by omega⟩ ⟨2, by omega⟩
      have ha12 := hf.2 ⟨1, by omega⟩ ⟨2, by omega⟩
      dsimp [P4Graph] at ha01 ha02 ha12
      omega
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- `C_4` (`0-1-2-3-0`, `n = 4`): minimal witness separating `beta_ac < beta_b`. -/
def C4Graph : SimpleGraph 4 where
  adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := fun h => match h with | Or.inl a => Or.inr a | Or.inr a => Or.inl a
  loopless := fun u h => by
    have _ := u.isLt
    cases h with | inl _ => omega | inr _ => omega

theorem C4_separation :
    beta_star C4Graph = 1 ∧ beta_ac C4Graph = 1 ∧
    beta_b C4Graph = 2 ∧ beta_i C4Graph = 2 ∧
    beta_0 C4Graph = 2 ∧ beta_1 C4Graph = 2 := by
  have _ : beta_ac C4Graph ≤ 1 := by
    apply beta_ac_le_of
    intro k hk
    cases hk with | intro x hx => cases hx with | intro y hy =>
    cases Classical.em (2 ≤ k) with
    | inr _ => omega
    | inl _ =>
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      have hne_xx : (x i0).val ≠ (x i1).val := fun hv => by
        have hval := congrArg Fin.val (hy.1.1 i0 i1 (Fin.ext hv)); dsimp [i0, i1] at hval; omega
      have hne_yy : (y i0).val ≠ (y i1).val := fun hv => by
        have hval := congrArg Fin.val (hy.1.2.1 i0 i1 (Fin.ext hv)); dsimp [i0, i1] at hval; omega
      have hne_x0y0 : (x i0).val ≠ (y i0).val := fun hv => hy.1.2.2.1 i0 i0 (Fin.ext hv)
      have hne_x0y1 : (x i0).val ≠ (y i1).val := fun hv => hy.1.2.2.1 i0 i1 (Fin.ext hv)
      have hne_x1y0 : (x i1).val ≠ (y i0).val := fun hv => hy.1.2.2.1 i1 i0 (Fin.ext hv)
      have hne_x1y1 : (x i1).val ≠ (y i1).val := fun hv => hy.1.2.2.1 i1 i1 (Fin.ext hv)
      have hx0_lt := (x i0).isLt; have hy0_lt := (y i0).isLt
      have hx1_lt := (x i1).isLt; have hy1_lt := (y i1).isLt
      have hall : ∀ (u : Fin 4), MatchingVerts x y u := by
        intro u
        have _ := u.isLt
        have hcases : u.val = (x i0).val ∨ u.val = (y i0).val ∨
            u.val = (x i1).val ∨ u.val = (y i1).val := by omega
        cases hcases with
        | inl h => exact Or.inl ⟨i0, Fin.ext h.symm⟩
        | inr h =>
          cases h with
          | inl h => exact Or.inr ⟨i0, Fin.ext h.symm⟩
          | inr h =>
            cases h with
            | inl h => exact Or.inl ⟨i1, Fin.ext h.symm⟩
            | inr h => exact Or.inr ⟨i1, Fin.ext h.symm⟩
      have hcyc : IsCycleIn C4Graph (MatchingVerts x y) 4 id := by
        refine ⟨by omega, fun _ _ hab => hab, hall, ?_⟩
        intro t ht
        dsimp [C4Graph, nextIdx]
        cases Classical.em (t + 1 < 4) with
        | inl hlt => rw [ite_pos' hlt]; exact Or.inl (by omega)
        | inr hlt => rw [ite_neg' hlt]; exact Or.inl (by omega)
      exact False.elim (hy.2 ⟨4, id, hcyc⟩)
  have _ : 2 ≤ beta_b C4Graph := by
    apply le_beta_b
    let x := mkPair2 0 2 (by omega : 0 < 4) (by omega : 2 < 4)
    let y := mkPair2 1 3 (by omega : 1 < 4) (by omega : 3 < 4)
    refine ⟨x, y, ⟨mkPair2_inj (by omega), mkPair2_inj (by omega),
        mkPair2_disj (by omega) (by omega) (by omega) (by omega), ?_⟩, ?_, ?_⟩
    · intro j
      have sj : (j.val = 0 ∧ (x j).val = 0) ∨ (j.val = 1 ∧ (x j).val = 2) :=
        mkPair2_spec (ha := (by omega : 0 < 4)) (hb := (by omega : 2 < 4)) j
      have tj : (j.val = 0 ∧ (y j).val = 1) ∨ (j.val = 1 ∧ (y j).val = 3) :=
        mkPair2_spec (ha := (by omega : 1 < 4)) (hb := (by omega : 3 < 4)) j
      dsimp [C4Graph]
      cases sj with
      | inl h0 =>
        cases tj with
        | inl h1 => rw [h0.2, h1.2]; exact Or.inl rfl
        | inr _ => omega
      | inr h0 =>
        cases tj with
        | inl _ => omega
        | inr h1 => rw [h0.2, h1.2]; exact Or.inl rfl
    · intro a b hadj
      have sa : (a.val = 0 ∧ (x a).val = 0) ∨ (a.val = 1 ∧ (x a).val = 2) :=
        mkPair2_spec (ha := (by omega : 0 < 4)) (hb := (by omega : 2 < 4)) a
      have sb : (b.val = 0 ∧ (x b).val = 0) ∨ (b.val = 1 ∧ (x b).val = 2) :=
        mkPair2_spec (ha := (by omega : 0 < 4)) (hb := (by omega : 2 < 4)) b
      dsimp [C4Graph] at hadj
      cases sa with
      | inl ha0 =>
        cases sb with
        | inl hb0 => rw [ha0.2, hb0.2] at hadj; cases hadj with | inl _ => omega | inr _ => omega
        | inr hb1 => rw [ha0.2, hb1.2] at hadj; cases hadj with | inl _ => omega | inr _ => omega
      | inr ha1 =>
        cases sb with
        | inl hb0 => rw [ha1.2, hb0.2] at hadj; cases hadj with | inl _ => omega | inr _ => omega
        | inr hb1 => rw [ha1.2, hb1.2] at hadj; cases hadj with | inl _ => omega | inr _ => omega
    · intro a b hadj
      have sa : (a.val = 0 ∧ (y a).val = 1) ∨ (a.val = 1 ∧ (y a).val = 3) :=
        mkPair2_spec (ha := (by omega : 1 < 4)) (hb := (by omega : 3 < 4)) a
      have sb : (b.val = 0 ∧ (y b).val = 1) ∨ (b.val = 1 ∧ (y b).val = 3) :=
        mkPair2_spec (ha := (by omega : 1 < 4)) (hb := (by omega : 3 < 4)) b
      dsimp [C4Graph] at hadj
      cases sa with
      | inl ha0 =>
        cases sb with
        | inl hb0 => rw [ha0.2, hb0.2] at hadj; cases hadj with | inl _ => omega | inr _ => omega
        | inr hb1 => rw [ha0.2, hb1.2] at hadj; cases hadj with | inl _ => omega | inr _ => omega
      | inr ha1 =>
        cases sb with
        | inl hb0 => rw [ha1.2, hb0.2] at hadj; cases hadj with | inl _ => omega | inr _ => omega
        | inr hb1 => rw [ha1.2, hb1.2] at hadj; cases hadj with | inl _ => omega | inr _ => omega
  have _ : 1 ≤ beta_star C4Graph := by
    apply le_beta_star
    refine ⟨fun _ => ⟨0, by omega⟩, fun _ => ⟨1, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a b _; exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
    · intro a b _; exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
    · intro _ _ heq; have hval : 0 = 1 := congrArg Fin.val heq; omega
    · intro _; exact Or.inl rfl
    · intro _ _ hadj; exact C4Graph.loopless _ hadj
    · intro _ _ hadj; exact C4Graph.loopless _ hadj
    · intro a b _ _; have ha := a.isLt; have hb := b.isLt; omega
  have _ : beta_0 C4Graph ≤ 2 := by
    apply beta_0_le_of
    intro k hk
    cases hk with | intro f hf =>
    cases Classical.em (3 ≤ k) with
    | inr _ => omega
    | inl _ =>
      have hv0 := (f ⟨0, by omega⟩).isLt
      have hv1 := (f ⟨1, by omega⟩).isLt
      have hv2 := (f ⟨2, by omega⟩).isLt
      have h01 : (f ⟨0, by omega⟩).val ≠ (f ⟨1, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have h02 : (f ⟨0, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have h12 : (f ⟨1, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have ha01 := hf.2 ⟨0, by omega⟩ ⟨1, by omega⟩
      have ha02 := hf.2 ⟨0, by omega⟩ ⟨2, by omega⟩
      have ha12 := hf.2 ⟨1, by omega⟩ ⟨2, by omega⟩
      dsimp [C4Graph] at ha01 ha02 ha12
      omega
  have _ := beta_star_le_beta_ac C4Graph
  have _ := beta_b_le_beta_i C4Graph
  have _ := beta_i_le_beta_0 C4Graph
  have _ := beta_i_le_beta_1 C4Graph
  have _ := beta_1_le_half C4Graph
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Paw graph (`K_3` on `{0,1,2}` + pendant `0-3`, `n = 4`): minimal witness for `beta_b < beta_i`. -/
def pawGraph : SimpleGraph 4 where
  adj u v := u ≠ v ∧
    ((u.val < 3 ∧ v.val < 3) ∨ (u.val = 0 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 0))
  symm := fun h => ⟨h.1.symm, match h.2 with
    | Or.inl a => Or.inl ⟨a.2, a.1⟩
    | Or.inr (Or.inl a) => Or.inr (Or.inr ⟨a.2, a.1⟩)
    | Or.inr (Or.inr a) => Or.inr (Or.inl ⟨a.2, a.1⟩)⟩
  loopless := fun _ h => h.1 rfl

theorem paw_separation :
    beta_star pawGraph = 1 ∧ beta_ac pawGraph = 1 ∧
    beta_b pawGraph = 1 ∧ beta_i pawGraph = 2 ∧
    beta_0 pawGraph = 2 ∧ beta_1 pawGraph = 2 := by
  have _ : beta_b pawGraph ≤ 1 := by
    apply beta_b_le_of
    intro k hk
    cases hk with | intro x hx => cases hx with | intro y hy =>
    cases Classical.em (2 ≤ k) with
    | inr _ => omega
    | inl _ =>
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      have hne_x : (x i0).val ≠ (x i1).val := fun hv => by
        have hval := congrArg Fin.val (hy.1.1 i0 i1 (Fin.ext hv)); dsimp [i0, i1] at hval; omega
      have hne_y : (y i0).val ≠ (y i1).val := fun hv => by
        have hval := congrArg Fin.val (hy.1.2.1 i0 i1 (Fin.ext hv)); dsimp [i0, i1] at hval; omega
      have hna_x : ¬ pawGraph.adj (x i0) (x i1) := hy.2.1 i0 i1
      have hna_y : ¬ pawGraph.adj (y i0) (y i1) := hy.2.2 i0 i1
      dsimp [pawGraph] at hna_x hna_y
      have _ := (x i0).isLt; have _ := (x i1).isLt
      have _ := (y i0).isLt; have _ := (y i1).isLt
      have hx3 : (x i0).val = 3 ∨ (x i1).val = 3 := by
        apply Classical.byContradiction
        intro _
        exact hna_x ⟨fun h => hne_x (congrArg Fin.val h), Or.inl ⟨by omega, by omega⟩⟩
      have hy3 : (y i0).val = 3 ∨ (y i1).val = 3 := by
        apply Classical.byContradiction
        intro _
        exact hna_y ⟨fun h => hne_y (congrArg Fin.val h), Or.inl ⟨by omega, by omega⟩⟩
      cases hx3 with
      | inl _ =>
        cases hy3 with
        | inl _ => exact False.elim (hy.1.2.2.1 i0 i0 (Fin.ext (by omega)))
        | inr _ => exact False.elim (hy.1.2.2.1 i0 i1 (Fin.ext (by omega)))
      | inr _ =>
        cases hy3 with
        | inl _ => exact False.elim (hy.1.2.2.1 i1 i0 (Fin.ext (by omega)))
        | inr _ => exact False.elim (hy.1.2.2.1 i1 i1 (Fin.ext (by omega)))
  have _ : 2 ≤ beta_i pawGraph := by
    apply le_beta_i
    let x := mkPair2 1 3 (by omega : 1 < 4) (by omega : 3 < 4)
    let y := mkPair2 2 0 (by omega : 2 < 4) (by omega : 0 < 4)
    refine ⟨x, y, ⟨mkPair2_inj (by omega), mkPair2_inj (by omega),
        mkPair2_disj (by omega) (by omega) (by omega) (by omega), ?_⟩, ?_⟩
    · intro j
      have sj : (j.val = 0 ∧ (x j).val = 1) ∨ (j.val = 1 ∧ (x j).val = 3) :=
        mkPair2_spec (ha := (by omega : 1 < 4)) (hb := (by omega : 3 < 4)) j
      have tj : (j.val = 0 ∧ (y j).val = 2) ∨ (j.val = 1 ∧ (y j).val = 0) :=
        mkPair2_spec (ha := (by omega : 2 < 4)) (hb := (by omega : 0 < 4)) j
      dsimp [pawGraph]
      refine ⟨fun heq => by have hv : (x j).val = (y j).val := congrArg Fin.val heq; omega, ?_⟩
      cases sj with
      | inl _ => exact Or.inl ⟨by omega, by omega⟩
      | inr _ => exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · intro a b hadj
      have sa : (a.val = 0 ∧ (x a).val = 1) ∨ (a.val = 1 ∧ (x a).val = 3) :=
        mkPair2_spec (ha := (by omega : 1 < 4)) (hb := (by omega : 3 < 4)) a
      have sb : (b.val = 0 ∧ (x b).val = 1) ∨ (b.val = 1 ∧ (x b).val = 3) :=
        mkPair2_spec (ha := (by omega : 1 < 4)) (hb := (by omega : 3 < 4)) b
      dsimp [pawGraph] at hadj
      have hne : (x a).val ≠ (x b).val := fun hv => hadj.1 (Fin.ext hv)
      have _ := hadj.2
      omega
  have _ : 1 ≤ beta_star pawGraph := by
    apply le_beta_star
    refine ⟨fun _ => ⟨0, by omega⟩, fun _ => ⟨1, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a b _; exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
    · intro a b _; exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
    · intro _ _ heq; have hv : 0 = 1 := congrArg Fin.val heq; omega
    · intro _; exact ⟨fun heq => by have hv : 0 = 1 := congrArg Fin.val heq; omega, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · intro _ _ hadj; exact pawGraph.loopless _ hadj
    · intro _ _ hadj; exact pawGraph.loopless _ hadj
    · intro a b _ _; have ha := a.isLt; have hb := b.isLt; omega
  have _ : beta_0 pawGraph ≤ 2 := by
    apply beta_0_le_of
    intro k hk
    cases hk with | intro f hf =>
    cases Classical.em (3 ≤ k) with
    | inr _ => omega
    | inl _ =>
      have _ := (f ⟨0, by omega⟩).isLt
      have _ := (f ⟨1, by omega⟩).isLt
      have _ := (f ⟨2, by omega⟩).isLt
      have h01 : (f ⟨0, by omega⟩).val ≠ (f ⟨1, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have h02 : (f ⟨0, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have h12 : (f ⟨1, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have ha01 := hf.2 ⟨0, by omega⟩ ⟨1, by omega⟩
      have ha02 := hf.2 ⟨0, by omega⟩ ⟨2, by omega⟩
      have ha12 := hf.2 ⟨1, by omega⟩ ⟨2, by omega⟩
      dsimp [pawGraph] at ha01 ha02 ha12
      cases Classical.em ((f ⟨0, by omega⟩).val < 3 ∧ (f ⟨1, by omega⟩).val < 3) with
      | inl h => exact False.elim (ha01 ⟨fun heq => h01 (congrArg Fin.val heq), Or.inl h⟩)
      | inr _ =>
        cases Classical.em ((f ⟨0, by omega⟩).val < 3 ∧ (f ⟨2, by omega⟩).val < 3) with
        | inl h' => exact False.elim (ha02 ⟨fun heq => h02 (congrArg Fin.val heq), Or.inl h'⟩)
        | inr _ =>
          cases Classical.em ((f ⟨1, by omega⟩).val < 3 ∧ (f ⟨2, by omega⟩).val < 3) with
          | inl h'' => exact False.elim (ha12 ⟨fun heq => h12 (congrArg Fin.val heq), Or.inl h''⟩)
          | inr _ => omega
  have _ := beta_star_le_beta_ac pawGraph
  have _ := beta_ac_le_beta_b pawGraph
  have _ := beta_i_le_beta_0 pawGraph
  have _ := beta_i_le_beta_1 pawGraph
  have _ := beta_1_le_half pawGraph
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- `K_4 ⊔ K_1` (`n = 5`): minimal witness overall for `beta_i < min(beta_0, beta_1)`. -/
def K4DisjK1 : SimpleGraph 5 where
  adj u v := u ≠ v ∧ u.val < 4 ∧ v.val < 4
  symm := fun h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := fun _ h => h.1 rfl

theorem K4DisjK1_separation :
    beta_i K4DisjK1 = 1 ∧ beta_0 K4DisjK1 = 2 ∧ beta_1 K4DisjK1 = 2 ∧
    beta_i K4DisjK1 < minNat (beta_0 K4DisjK1) (beta_1 K4DisjK1) := by
  have _ : 1 ≤ beta_i K4DisjK1 :=
    Nat.le_trans
      (single_edge_bip K4DisjK1 (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩)
        ⟨fun h => by have hv : 0 = 1 := congrArg Fin.val h; omega, by dsimp; omega, by dsimp; omega⟩)
      (beta_b_le_beta_i K4DisjK1)
  have _ : beta_i K4DisjK1 ≤ 1 := by
    apply beta_i_le_of
    intro k hk
    cases hk with | intro x hx => cases hx with | intro _ hy =>
    cases Classical.em (2 ≤ k) with
    | inr _ => omega
    | inl _ =>
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      have ha0 := hy.1.2.2.2 i0
      have ha1 := hy.1.2.2.2 i1
      dsimp [K4DisjK1] at ha0 ha1
      have hne : x i0 ≠ x i1 := fun h => by
        have hv := congrArg Fin.val (hy.1.1 i0 i1 h)
        dsimp [i0, i1] at hv
        omega
      exact False.elim (hy.2 i0 i1 ⟨hne, ha0.2.1, ha1.2.1⟩)
  have _ : 2 ≤ beta_0 K4DisjK1 := by
    apply le_beta_0
    let f := mkPair2 0 4 (by omega : 0 < 5) (by omega : 4 < 5)
    refine ⟨f, mkPair2_inj (by omega), ?_⟩
    intro a b hadj
    have sa : (a.val = 0 ∧ (f a).val = 0) ∨ (a.val = 1 ∧ (f a).val = 4) :=
      mkPair2_spec (ha := (by omega : 0 < 5)) (hb := (by omega : 4 < 5)) a
    have sb : (b.val = 0 ∧ (f b).val = 0) ∨ (b.val = 1 ∧ (f b).val = 4) :=
      mkPair2_spec (ha := (by omega : 0 < 5)) (hb := (by omega : 4 < 5)) b
    dsimp [K4DisjK1] at hadj
    have hne : (f a).val ≠ (f b).val := fun hv => hadj.1 (Fin.ext hv)
    have _ := hadj.2.1
    have _ := hadj.2.2
    omega
  have _ : beta_0 K4DisjK1 ≤ 2 := by
    apply beta_0_le_of
    intro k hk
    cases hk with | intro f hf =>
    cases Classical.em (3 ≤ k) with
    | inr _ => omega
    | inl _ =>
      have _ := (f ⟨0, by omega⟩).isLt
      have _ := (f ⟨1, by omega⟩).isLt
      have _ := (f ⟨2, by omega⟩).isLt
      have h01 : (f ⟨0, by omega⟩).val ≠ (f ⟨1, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have h02 : (f ⟨0, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have h12 : (f ⟨1, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp at hval; omega
      have ha01 := hf.2 ⟨0, by omega⟩ ⟨1, by omega⟩
      have ha02 := hf.2 ⟨0, by omega⟩ ⟨2, by omega⟩
      have ha12 := hf.2 ⟨1, by omega⟩ ⟨2, by omega⟩
      dsimp [K4DisjK1] at ha01 ha02 ha12
      cases Classical.em ((f ⟨0, by omega⟩).val < 4 ∧ (f ⟨1, by omega⟩).val < 4) with
      | inl h => exact False.elim (ha01 ⟨fun heq => h01 (congrArg Fin.val heq), h⟩)
      | inr _ =>
        cases Classical.em ((f ⟨0, by omega⟩).val < 4 ∧ (f ⟨2, by omega⟩).val < 4) with
        | inl h' => exact False.elim (ha02 ⟨fun heq => h02 (congrArg Fin.val heq), h'⟩)
        | inr _ =>
          cases Classical.em ((f ⟨1, by omega⟩).val < 4 ∧ (f ⟨2, by omega⟩).val < 4) with
          | inl h'' => exact False.elim (ha12 ⟨fun heq => h12 (congrArg Fin.val heq), h''⟩)
          | inr _ => omega
  have _ : 2 ≤ beta_1 K4DisjK1 := by
    apply le_beta_1
    let x := mkPair2 0 2 (by omega : 0 < 5) (by omega : 2 < 5)
    let y := mkPair2 1 3 (by omega : 1 < 5) (by omega : 3 < 5)
    refine ⟨x, y, mkPair2_inj (by omega), mkPair2_inj (by omega),
        mkPair2_disj (by omega) (by omega) (by omega) (by omega), ?_⟩
    intro j
    have sj : (j.val = 0 ∧ (x j).val = 0) ∨ (j.val = 1 ∧ (x j).val = 2) :=
      mkPair2_spec (ha := (by omega : 0 < 5)) (hb := (by omega : 2 < 5)) j
    have tj : (j.val = 0 ∧ (y j).val = 1) ∨ (j.val = 1 ∧ (y j).val = 3) :=
      mkPair2_spec (ha := (by omega : 1 < 5)) (hb := (by omega : 3 < 5)) j
    dsimp [K4DisjK1]
    exact ⟨fun h => by have hv : (x j).val = (y j).val := congrArg Fin.val h; omega, by omega, by omega⟩
  have _ := beta_1_le_half K4DisjK1
  have ei : beta_i K4DisjK1 = 1 := by omega
  have e0 : beta_0 K4DisjK1 = 2 := by omega
  have e1 : beta_1 K4DisjK1 = 2 := by omega
  have hlt : beta_i K4DisjK1 < minNat (beta_0 K4DisjK1) (beta_1 K4DisjK1) := by
    rw [ei, e0, e1]
    unfold minNat
    rw [ite_pos' (Nat.le_refl 2)]
    omega
  exact ⟨ei, e0, e1, hlt⟩

/-- Connected 7-vertex graph `G_7` (`K_5` on `{0..4}` + pendants `0-5`, `0-6`): minimal connected witness for `beta_i < min(beta_0, beta_1)`. -/
def G7 : SimpleGraph 7 where
  adj u v := u ≠ v ∧
    ((u.val < 5 ∧ v.val < 5) ∨
     (u.val = 0 ∧ (v.val = 5 ∨ v.val = 6)) ∨
     (v.val = 0 ∧ (u.val = 5 ∨ u.val = 6)))
  symm := fun h => ⟨h.1.symm, match h.2 with
    | Or.inl a => Or.inl ⟨a.2, a.1⟩
    | Or.inr (Or.inl a) => Or.inr (Or.inr a)
    | Or.inr (Or.inr a) => Or.inr (Or.inl a)⟩
  loopless := fun _ h => h.1 rfl

theorem G7_separation :
    beta_i G7 = 2 ∧ beta_0 G7 = 3 ∧ beta_1 G7 = 3 ∧
    beta_i G7 < minNat (beta_0 G7) (beta_1 G7) := by
  have _ : 2 ≤ beta_i G7 := by
    apply le_beta_i
    let x := mkPair2 5 1 (by omega : 5 < 7) (by omega : 1 < 7)
    let y := mkPair2 0 2 (by omega : 0 < 7) (by omega : 2 < 7)
    refine ⟨x, y, ⟨mkPair2_inj (by omega), mkPair2_inj (by omega),
        mkPair2_disj (by omega) (by omega) (by omega) (by omega), ?_⟩, ?_⟩
    · intro j
      have sj : (j.val = 0 ∧ (x j).val = 5) ∨ (j.val = 1 ∧ (x j).val = 1) :=
        mkPair2_spec (ha := (by omega : 5 < 7)) (hb := (by omega : 1 < 7)) j
      have tj : (j.val = 0 ∧ (y j).val = 0) ∨ (j.val = 1 ∧ (y j).val = 2) :=
        mkPair2_spec (ha := (by omega : 0 < 7)) (hb := (by omega : 2 < 7)) j
      dsimp [G7]
      refine ⟨fun h => by have hv : (x j).val = (y j).val := congrArg Fin.val h; omega, ?_⟩
      cases sj with
      | inl _ => exact Or.inr (Or.inr ⟨by omega, Or.inl (by omega)⟩)
      | inr _ => exact Or.inl ⟨by omega, by omega⟩
    · intro a b hadj
      have sa : (a.val = 0 ∧ (x a).val = 5) ∨ (a.val = 1 ∧ (x a).val = 1) :=
        mkPair2_spec (ha := (by omega : 5 < 7)) (hb := (by omega : 1 < 7)) a
      have sb : (b.val = 0 ∧ (x b).val = 5) ∨ (b.val = 1 ∧ (x b).val = 1) :=
        mkPair2_spec (ha := (by omega : 5 < 7)) (hb := (by omega : 1 < 7)) b
      dsimp [G7] at hadj
      have hne : (x a).val ≠ (x b).val := fun h => hadj.1 (Fin.ext h)
      have _ := hadj.2
      omega
  have _ : beta_i G7 ≤ 2 := by
    apply beta_i_le_of
    intro k hk
    cases hk with | intro x hx => cases hx with | intro y hy =>
    cases Classical.em (3 ≤ k) with
    | inr _ => omega
    | inl _ =>
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      let i2 : Fin k := ⟨2, by omega⟩
      have h01 : (x i0).val ≠ (x i1).val := fun hv => by
        have hval := congrArg Fin.val (hy.1.1 i0 i1 (Fin.ext hv)); dsimp [i0, i1] at hval; omega
      have h02 : (x i0).val ≠ (x i2).val := fun hv => by
        have hval := congrArg Fin.val (hy.1.1 i0 i2 (Fin.ext hv)); dsimp [i0, i2] at hval; omega
      have h12 : (x i1).val ≠ (x i2).val := fun hv => by
        have hval := congrArg Fin.val (hy.1.1 i1 i2 (Fin.ext hv)); dsimp [i1, i2] at hval; omega
      have na01 := hy.2 i0 i1; have na02 := hy.2 i0 i2; have na12 := hy.2 i1 i2
      dsimp [G7] at na01 na02 na12
      have hnot01 : ¬ ((x i0).val < 5 ∧ (x i1).val < 5) :=
        fun h => na01 ⟨fun heq => h01 (congrArg Fin.val heq), Or.inl h⟩
      have hnot02 : ¬ ((x i0).val < 5 ∧ (x i2).val < 5) :=
        fun h => na02 ⟨fun heq => h02 (congrArg Fin.val heq), Or.inl h⟩
      have hnot12 : ¬ ((x i1).val < 5 ∧ (x i2).val < 5) :=
        fun h => na12 ⟨fun heq => h12 (congrArg Fin.val heq), Or.inl h⟩
      have hx0 := (x i0).isLt; have hx1 := (x i1).isLt; have hx2 := (x i2).isLt
      have h56 : ∃ (a b : Fin k), a ≠ b ∧ (x a).val = 5 ∧ (x b).val = 6 := by
        cases Classical.em ((x i0).val < 5) with
        | inl hlt0 =>
          have hge1 : 5 ≤ (x i1).val := by omega
          have hge2 : 5 ≤ (x i2).val := by omega
          cases Classical.em ((x i1).val = 5) with
          | inl h1 => exact ⟨i1, i2, fun h => by have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega, h1, by omega⟩
          | inr _ => exact ⟨i2, i1, fun h => by have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega, by omega, by omega⟩
        | inr hge0 =>
          cases Classical.em ((x i1).val < 5) with
          | inl hlt1 =>
            have hge2 : 5 ≤ (x i2).val := by omega
            cases Classical.em ((x i0).val = 5) with
            | inl h0 => exact ⟨i0, i2, fun h => by have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega, h0, by omega⟩
            | inr _ => exact ⟨i2, i0, fun h => by have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega, by omega, by omega⟩
          | inr hge1 =>
            cases Classical.em ((x i0).val = 5) with
            | inl h0 => exact ⟨i0, i1, fun h => by have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega, h0, by omega⟩
            | inr _ => exact ⟨i1, i0, fun h => by have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega, by omega, by omega⟩
      cases h56 with
      | intro a ha =>
        cases ha with
        | intro b hb =>
          have hadja := hy.1.2.2.2 a
          have hadjb := hy.1.2.2.2 b
          dsimp [G7] at hadja hadjb
          have _ := hadja.2
          have _ := hadjb.2
          have _ : (y a).val = 0 := by omega
          have _ : (y b).val = 0 := by omega
          exact False.elim (hb.1 (hy.1.2.1 a b (Fin.ext (by omega))))
  have _ : 3 ≤ beta_0 G7 := by
    apply le_beta_0
    let f := mkTriple3 1 5 6 (by omega : 1 < 7) (by omega : 5 < 7) (by omega : 6 < 7)
    refine ⟨f, mkTriple3_inj (by omega) (by omega) (by omega), ?_⟩
    intro a b hadj
    have sa : (a.val = 0 ∧ (f a).val = 1) ∨ (a.val = 1 ∧ (f a).val = 5) ∨ (a.val = 2 ∧ (f a).val = 6) :=
      mkTriple3_spec (ha := (by omega : 1 < 7)) (hb := (by omega : 5 < 7)) (hc := (by omega : 6 < 7)) a
    have sb : (b.val = 0 ∧ (f b).val = 1) ∨ (b.val = 1 ∧ (f b).val = 5) ∨ (b.val = 2 ∧ (f b).val = 6) :=
      mkTriple3_spec (ha := (by omega : 1 < 7)) (hb := (by omega : 5 < 7)) (hc := (by omega : 6 < 7)) b
    dsimp [G7] at hadj
    have hne : (f a).val ≠ (f b).val := fun h => hadj.1 (Fin.ext h)
    have _ := hadj.2
    omega
  have _ : beta_0 G7 ≤ 3 := by
    apply beta_0_le_of
    intro k hk
    cases hk with | intro f hf =>
    cases Classical.em (4 ≤ k) with
    | inr _ => omega
    | inl _ =>
      let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
      let i2 : Fin k := ⟨2, by omega⟩; let i3 : Fin k := ⟨3, by omega⟩
      have h01 : (f i0).val ≠ (f i1).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp [i0, i1] at hval; omega
      have h02 : (f i0).val ≠ (f i2).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp [i0, i2] at hval; omega
      have h03 : (f i0).val ≠ (f i3).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp [i0, i3] at hval; omega
      have h12 : (f i1).val ≠ (f i2).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp [i1, i2] at hval; omega
      have h13 : (f i1).val ≠ (f i3).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp [i1, i3] at hval; omega
      have h23 : (f i2).val ≠ (f i3).val := fun hv => by
        have hval := congrArg Fin.val (hf.1 _ _ (Fin.ext hv)); dsimp [i2, i3] at hval; omega
      have _ := (f i0).isLt; have _ := (f i1).isLt
      have _ := (f i2).isLt; have _ := (f i3).isLt
      have hnot01 : ¬ ((f i0).val < 5 ∧ (f i1).val < 5) := fun h => by
        have ha := hf.2 i0 i1; dsimp [G7] at ha
        exact ha ⟨fun heq => h01 (congrArg Fin.val heq), Or.inl h⟩
      have hnot02 : ¬ ((f i0).val < 5 ∧ (f i2).val < 5) := fun h => by
        have ha := hf.2 i0 i2; dsimp [G7] at ha
        exact ha ⟨fun heq => h02 (congrArg Fin.val heq), Or.inl h⟩
      have hnot03 : ¬ ((f i0).val < 5 ∧ (f i3).val < 5) := fun h => by
        have ha := hf.2 i0 i3; dsimp [G7] at ha
        exact ha ⟨fun heq => h03 (congrArg Fin.val heq), Or.inl h⟩
      have hnot12 : ¬ ((f i1).val < 5 ∧ (f i2).val < 5) := fun h => by
        have ha := hf.2 i1 i2; dsimp [G7] at ha
        exact ha ⟨fun heq => h12 (congrArg Fin.val heq), Or.inl h⟩
      have hnot13 : ¬ ((f i1).val < 5 ∧ (f i3).val < 5) := fun h => by
        have ha := hf.2 i1 i3; dsimp [G7] at ha
        exact ha ⟨fun heq => h13 (congrArg Fin.val heq), Or.inl h⟩
      have hnot23 : ¬ ((f i2).val < 5 ∧ (f i3).val < 5) := fun h => by
        have ha := hf.2 i2 i3; dsimp [G7] at ha
        exact ha ⟨fun heq => h23 (congrArg Fin.val heq), Or.inl h⟩
      have not_lt5_to_ge5 : ∀ (v : Nat), ¬ v < 5 → 5 ≤ v := fun _ _ => by omega
      have h01' : (f i0).val < 5 → 5 ≤ (f i1).val := fun h =>
        match Classical.em ((f i1).val < 5) with
        | Or.inl h' => False.elim (hnot01 ⟨h, h'⟩)
        | Or.inr h' => not_lt5_to_ge5 (f i1).val h'
      have h02' : (f i0).val < 5 → 5 ≤ (f i2).val := fun h =>
        match Classical.em ((f i2).val < 5) with
        | Or.inl h' => False.elim (hnot02 ⟨h, h'⟩)
        | Or.inr h' => not_lt5_to_ge5 (f i2).val h'
      have h03' : (f i0).val < 5 → 5 ≤ (f i3).val := fun h =>
        match Classical.em ((f i3).val < 5) with
        | Or.inl h' => False.elim (hnot03 ⟨h, h'⟩)
        | Or.inr h' => not_lt5_to_ge5 (f i3).val h'
      have h12' : (f i1).val < 5 → 5 ≤ (f i2).val := fun h =>
        match Classical.em ((f i2).val < 5) with
        | Or.inl h' => False.elim (hnot12 ⟨h, h'⟩)
        | Or.inr h' => not_lt5_to_ge5 (f i2).val h'
      have h13' : (f i1).val < 5 → 5 ≤ (f i3).val := fun h =>
        match Classical.em ((f i3).val < 5) with
        | Or.inl h' => False.elim (hnot13 ⟨h, h'⟩)
        | Or.inr h' => not_lt5_to_ge5 (f i3).val h'
      have h23' : (f i2).val < 5 → 5 ≤ (f i3).val := fun h =>
        match Classical.em ((f i3).val < 5) with
        | Or.inl h' => False.elim (hnot23 ⟨h, h'⟩)
        | Or.inr h' => not_lt5_to_ge5 (f i3).val h'
      have three_ge5_contra : ∀ (a b c : Nat),
          5 ≤ a → a < 7 → 5 ≤ b → b < 7 → 5 ≤ c → c < 7 →
          a ≠ b → a ≠ c → b ≠ c → False := by
        intro _ _ _ _ _ _ _ _ _ _ _ _
        omega
      have hcontra : False := by
        cases Classical.em ((f i0).val < 5) with
        | inl h0 =>
          exact three_ge5_contra (f i1).val (f i2).val (f i3).val
            (h01' h0) (f i1).isLt (h02' h0) (f i2).isLt (h03' h0) (f i3).isLt h12 h13 h23
        | inr h0n =>
          have h0ge : 5 ≤ (f i0).val := not_lt5_to_ge5 (f i0).val h0n
          cases Classical.em ((f i1).val < 5) with
          | inl h1 =>
            exact three_ge5_contra (f i0).val (f i2).val (f i3).val
              h0ge (f i0).isLt (h12' h1) (f i2).isLt (h13' h1) (f i3).isLt h02 h03 h23
          | inr h1n =>
            have h1ge : 5 ≤ (f i1).val := not_lt5_to_ge5 (f i1).val h1n
            cases Classical.em ((f i2).val < 5) with
            | inl h2 =>
              exact three_ge5_contra (f i0).val (f i1).val (f i3).val
                h0ge (f i0).isLt h1ge (f i1).isLt (h23' h2) (f i3).isLt h01 h03 h13
            | inr h2n =>
              have h2ge : 5 ≤ (f i2).val := not_lt5_to_ge5 (f i2).val h2n
              exact three_ge5_contra (f i0).val (f i1).val (f i2).val
                h0ge (f i0).isLt h1ge (f i1).isLt h2ge (f i2).isLt h01 h02 h12
      exact False.elim hcontra
  have _ : 3 ≤ beta_1 G7 := by
    apply le_beta_1
    let x := mkTriple3 0 1 3 (by omega : 0 < 7) (by omega : 1 < 7) (by omega : 3 < 7)
    let y := mkTriple3 5 2 4 (by omega : 5 < 7) (by omega : 2 < 7) (by omega : 4 < 7)
    refine ⟨x, y, mkTriple3_inj (by omega) (by omega) (by omega),
        mkTriple3_inj (by omega) (by omega) (by omega), ?_, ?_⟩
    · intro a b hab
      have hv : (x a).val = (y b).val := congrArg Fin.val hab
      have sa : (a.val = 0 ∧ (x a).val = 0) ∨ (a.val = 1 ∧ (x a).val = 1) ∨ (a.val = 2 ∧ (x a).val = 3) :=
        mkTriple3_spec (ha := (by omega : 0 < 7)) (hb := (by omega : 1 < 7)) (hc := (by omega : 3 < 7)) a
      have sb : (b.val = 0 ∧ (y b).val = 5) ∨ (b.val = 1 ∧ (y b).val = 2) ∨ (b.val = 2 ∧ (y b).val = 4) :=
        mkTriple3_spec (ha := (by omega : 5 < 7)) (hb := (by omega : 2 < 7)) (hc := (by omega : 4 < 7)) b
      omega
    · intro j
      have sj : (j.val = 0 ∧ (x j).val = 0) ∨ (j.val = 1 ∧ (x j).val = 1) ∨ (j.val = 2 ∧ (x j).val = 3) :=
        mkTriple3_spec (ha := (by omega : 0 < 7)) (hb := (by omega : 1 < 7)) (hc := (by omega : 3 < 7)) j
      have tj : (j.val = 0 ∧ (y j).val = 5) ∨ (j.val = 1 ∧ (y j).val = 2) ∨ (j.val = 2 ∧ (y j).val = 4) :=
        mkTriple3_spec (ha := (by omega : 5 < 7)) (hb := (by omega : 2 < 7)) (hc := (by omega : 4 < 7)) j
      dsimp [G7]
      refine ⟨fun h => by have hv : (x j).val = (y j).val := congrArg Fin.val h; omega, ?_⟩
      cases sj with
      | inl _ => exact Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩)
      | inr _ => exact Or.inl ⟨by omega, by omega⟩
  have _ := beta_1_le_half G7
  have ei : beta_i G7 = 2 := by omega
  have e0 : beta_0 G7 = 3 := by omega
  have e1 : beta_1 G7 = 3 := by omega
  have hlt : beta_i G7 < minNat (beta_0 G7) (beta_1 G7) := by
    rw [ei, e0, e1]
    unfold minNat
    rw [ite_pos' (Nat.le_refl 3)]
    omega
  exact ⟨ei, e0, e1, hlt⟩

end FORM21120
