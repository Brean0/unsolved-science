/-!
# ARXP-30012: Probabilistic Study of Approximate Substitutions (Problem D)

Paper:
  G. H. E. Duchamp and H. Cheballah, "Some Open Problems in Combinatorial Physics",
  arXiv:0901.2612v1 (2009), Section 4: "Problem D Probabilistic study of approximate
  substitutions" (`Open_prob_CombPhys_v5.tex`, lines 375–469).

Verbatim Problem Statement (Section 4, lines 441–468):
  - `Resultat` (lines 441–461):
    "Let r represent the cardinality of the range of variables and n x n be the size of
     the matrix. According to the results obtained; we can say that the probability p_n
     of appearance of the matrices of substitutions depends on r and n and we have the
     following upper bound: p_n <= r^(2n-3) / r^(n(n-1)/2) which shows that p_n -> 0
     as n -> infinity."
  - `Problem D` Open Conjecture (lines 463–468):
    "One can conjecture that the effect of the range selection vanishes when n tends to
     infinity. More precisely: p_n ~ r^(2n-3) / r^(n(n-1)/2)."

Summary of Formalized Results (Pure Lean 4.36.0 `Init` only, zero Mathlib):
  1. **Division-free Hurwitz / Riordan / [CDP] Definition 4.2 Equivalence**:
     - `divPow` (`P_phi`) defines the divided-power coefficients of `phi(z)^k / k!` over `Int`
       without division, and `divPow_hurwitz_step` proves `(P φ · k) *H φ = (k + 1) • P φ · (k + 1)`.
     - `isApproxSub_iff_CDP` proves exact equivalence between the Riordan/Sheffer matrix
       representation `IsApproxSub` (`M_{i,k} = ∑_{r ≤ i} C(i,r) P_phi(r, k) g_{i-r}`) and
       the cleared-denominator Definition 4.2 of [CDP] (`IsApproxSubCDP`:
       `(k + 1) * (c_{k+1} *H c_0) = c_k *H c_1` mod `z^n` with unipotency).
  2. **Exact Enumeration & Paper's `Resultat`**:
     - `allUnipotent S n` enumerates every `n × n` unipotent matrix with strictly
       lower-triangular entries in `S` (sound, complete, duplicate-free when `S.Nodup`,
       exact cardinality `|S|^(n(n-1)/2)`).
     - `resultat_bound` & `resultat_prob_bound`: For every finite `S : List Int` with
       `S.Nodup` (`r = S.length`) and all `n : Nat`, `validCount S n ≤ r^(2n - 3)`.
     - `validCount_three`: For every `S`, `validCount S 3 = S.length ^ 3` (`p_3 = 1`).
  3. **Refutation of the Open Conjecture** (`p_n ~ r^(2n-3) / r^(n(n-1)/2)`):
     - `subdiag_formula` & `subdiag_formula_double`: Exact subdiagonal law
       `M_{k+1,k} = (k + 1) g_1 + C(k + 1, 2) phi_2` (`2 M_{k+1,k} = (k + 1)(2 g_1 + k phi_2)`).
     - (A) `refutation_exact_vanishing`: For every `r ≥ 1` and `n ≥ r + 3`,
       `validCount (range1 r) n = 0` (hence `p_n = 0`, refuting positive asymptotic ratio).
       Sharpness at `n = r + 2` is witnessed at `r = 3, n = 5` (`validCount_r3_n5_pos`).
     - (B) `refutation_uniform_bound`: For all `n ≥ 4` and `r ≥ 1` (even if `r = r(n) → ∞`),
       `(n - 2) * validCount (range1 r) n ≤ 2 * r^(2n - 3)`.
     - (C) `refutation_arbitrary_range`: For EVERY finite `S : List Int` (`S.Nodup`,
       `r = S.length ≥ 2`, e.g. containing `0`) and every `n ≥ 2r + 2`,
       `validCount S n ≤ r^(2n - 5)` (so `4 * validCount S n ≤ r^(2n - 3)`).
     - Bonus: `validCount_four_range1` gives the exact `n = 4` closed form on `[1..r]`
       and `validCount_four_ratio_le` proves `18 * validCount (range1 r) 4 ≤ 5 * r^5`
       (with exact `5/18` asymptotic factor at fixed `n = 4`).

Explicit Scope:
  ONLY Problem D (Section 4 of arXiv:0901.2612v1) is formalized and resolved.
  Problems A, B, and C (Sections 1–3) are NOT addressed.
-/

namespace ARXP30012

-- ============================================================================
-- Section 1: Pure-Core Primitive Helpers (Nat, Int, Bool, List)
-- ============================================================================

private theorem ite_eq_left {α : Type} {c : Prop} [d : Decidable c]
    {a b : α} (hc : c) :
    (if c then a else b) = a := by
  cases d with
  | isFalse hnc => exact absurd hc hnc
  | isTrue _ => rfl

private theorem ite_eq_right {α : Type} {c : Prop} [d : Decidable c]
    {a b : α} (hnc : ¬ c) :
    (if c then a else b) = b := by
  cases d with
  | isFalse _ => rfl
  | isTrue hc => exact absurd hc hnc

private theorem dite_eq_left {α : Type} {c : Prop} [d : Decidable c]
    {t : c → α} {e : ¬ c → α} (hc : c) :
    (if h : c then t h else e h) = t hc := by
  cases d with
  | isFalse hnc => exact absurd hc hnc
  | isTrue _ => rfl

private theorem dite_eq_right {α : Type} {c : Prop} [d : Decidable c]
    {t : c → α} {e : ¬ c → α} (hnc : ¬ c) :
    (if h : c then t h else e h) = e hnc := by
  cases d with
  | isFalse _ => rfl
  | isTrue hc => exact absurd hc hnc

private theorem bool_and_eq_true (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem ite_bool_eq_true {P : Prop} [d : Decidable P] :
    (if P then true else false) = true ↔ P := by
  cases d with
  | isTrue hp =>
    constructor
    · intro _; exact hp
    · intro _; rfl
  | isFalse hnp =>
    constructor
    · intro h; change false = true at h; cases h
    · intro hp; exact absurd hp hnp

private theorem pow_zero' (a : Nat) : a ^ 0 = 1 := rfl
private theorem pow_succ' (a k : Nat) : a ^ (k + 1) = a ^ k * a := rfl

private theorem pow_add' (a x y : Nat) : a ^ (x + y) = a ^ x * a ^ y := by
  induction y with
  | zero =>
    rw [Nat.add_zero, pow_zero', Nat.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, pow_succ', pow_succ', ih, Nat.mul_assoc]

private theorem nat_mul_le_mul_left (c a b : Nat) (h : a ≤ b) : c * a ≤ c * b := by
  induction c with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

private theorem nat_mul_le_mul_right (a b c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact nat_mul_le_mul_left c a b h

private theorem nat_mul_le_mul {a b c d : Nat} (hac : a ≤ c) (hbd : b ≤ d) : a * b ≤ c * d :=
  Nat.le_trans (nat_mul_le_mul_left a b d hbd) (nat_mul_le_mul_right a c d hac)

private theorem int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [Int.mul_comm, Int.mul_add, Int.mul_comm c a, Int.mul_comm c b]

private theorem int_mul_one (a : Int) : a * 1 = a := by
  rw [Int.mul_comm, Int.one_mul]

private theorem int_zero_mul (a : Int) : 0 * a = 0 := by
  rw [Int.mul_comm, Int.mul_zero]

private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem int_mul_right_comm (a b c : Int) : (a * b) * c = (a * c) * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

private theorem int_neg_mul (a b : Int) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← int_add_mul]
    have h0 : a + -a = 0 := by omega
    rw [h0, int_zero_mul]
  omega

private theorem int_mul_neg (a b : Int) : a * (-b) = -(a * b) := by
  rw [Int.mul_comm, int_neg_mul, Int.mul_comm]

private theorem int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  have h : a - b = a + -b := by omega
  rw [h, int_add_mul, int_neg_mul]
  omega

private theorem int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  rw [Int.mul_comm, int_sub_mul, Int.mul_comm b a, Int.mul_comm c a]

private theorem int_zero_add (a : Int) : 0 + a = a := by omega

private theorem int_le_refl (a : Int) : a ≤ a := by omega

private theorem nat_not_lt_zero (n : Nat) : ¬ n < 0 := by omega

private theorem nat_le_of_eq {a b : Nat} (h : a = b) : a ≤ b := by omega

private theorem natCast_add (m n : Nat) : ((m + n : Nat) : Int) = (m : Int) + (n : Int) := by
  omega

private theorem natCast_mul (m n : Nat) : ((m * n : Nat) : Int) = (m : Int) * (n : Int) := by
  induction m with
  | zero =>
    have h0 : ((0 : Nat) : Int) = 0 := by omega
    rw [Nat.zero_mul, h0, int_zero_mul]
  | succ k ih =>
    have hs : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hm : (k + 1) * n = k * n + n := Nat.succ_mul k n
    have ha : ((k * n + n : Nat) : Int) = ((k * n : Nat) : Int) + (n : Int) := by omega
    rw [hm, ha, hs, int_add_mul, ih, Int.one_mul]

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change 0 < (m : Int) at ha
      change 0 < (n : Int) at hb
      have hm : 0 < m := by omega
      have hn : 0 < n := by omega
      have hmn : 0 < m * n := Nat.mul_pos hm hn
      change 0 < (m : Int) * (n : Int)
      rw [← natCast_mul]
      omega
    | negSucc _ =>
      exfalso
      omega
  | negSucc _ =>
    exfalso
    omega

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · rw [ha0, int_zero_mul]
    omega
  · by_cases hb0 : b = 0
    · rw [hb0, Int.mul_zero]
      omega
    · have ha1 : 0 < a := by omega
      have hb1 : 0 < b := by omega
      have hpos : 0 < a * b := int_mul_pos ha1 hb1
      omega

private theorem int_mul_le_mul_of_nonneg_left {c a b : Int}
    (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by omega
  have hprod : 0 ≤ c * (b - a) := int_mul_nonneg hc hba
  rw [int_mul_sub] at hprod
  omega

private theorem int_mul_eq_zero {a b : Int} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by
  by_cases hb : b = 0
  · exact hb
  · exfalso
    by_cases ha0 : 0 < a
    · by_cases hb0 : 0 < b
      · have hpos : 0 < a * b := int_mul_pos ha0 hb0
        omega
      · have hbneg : 0 < -b := by omega
        have hpos : 0 < a * (-b) := int_mul_pos ha0 hbneg
        rw [int_mul_neg] at hpos
        omega
    · have haneg : 0 < -a := by omega
      by_cases hb0 : 0 < b
      · have hpos : 0 < (-a) * b := int_mul_pos haneg hb0
        rw [int_neg_mul] at hpos
        omega
      · have hbneg : 0 < -b := by omega
        have hpos : 0 < (-a) * (-b) := int_mul_pos haneg hbneg
        rw [int_neg_mul, int_mul_neg] at hpos
        omega

private theorem int_mul_left_cancel {k a b : Int} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  have hsub : k * (a - b) = 0 := by
    rw [int_mul_sub]
    omega
  have hz : a - b = 0 := int_mul_eq_zero hk hsub
  omega

private theorem exists_nat_of_nonneg (x : Int) (hx : 0 ≤ x) : ∃ (d : Nat), (d : Int) = x := by
  cases x with
  | ofNat m => exact ⟨m, rfl⟩
  | negSucc _ =>
    exfalso
    omega

-- ============================================================================
-- Section 2: List Utilities & Nodup Pigeonhole Bound
-- ============================================================================

private theorem nodup_nil' {α : Type} : ([] : List α).Nodup :=
  List.Pairwise.nil

private theorem not_mem_nil' {α : Type} (x : α) : x ∈ ([] : List α) ↔ False :=
  ⟨(fun h => by cases h), fun h => False.elim h⟩

private theorem nodup_cons_of {α : Type} {a : α} {l : List α}
    (ha : a ∉ l) (hl : l.Nodup) : (a :: l).Nodup := by
  refine List.Pairwise.cons ?_ hl
  intro a' ha' heq
  exact ha (heq ▸ ha')

private theorem nodup_cons_inv {α : Type} {a : α} {l : List α}
    (h : (a :: l).Nodup) : a ∉ l ∧ l.Nodup := by
  cases h with
  | cons h1 h2 =>
    refine ⟨?_, h2⟩
    intro ha
    have hne : a ≠ a := by
      apply h1
      exact ha
    exact hne rfl

private theorem length_map' {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, List.length]
    omega

private theorem mem_map_iff {α β : Type} (f : α → β) (xs : List α) (y : β) :
    y ∈ xs.map f ↔ ∃ (x : α), x ∈ xs ∧ f x = y := by
  induction xs with
  | nil =>
    simp only [List.map_nil, not_mem_nil']
    constructor
    · intro h; exact False.elim h
    · intro ⟨_, hx, _⟩; exact hx
  | cons a xs ih =>
    simp only [List.map_cons, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl heq => exact ⟨a, Or.inl rfl, heq.symm⟩
      | inr htail =>
        rcases ih.mp htail with ⟨x, hx, hfx⟩
        exact ⟨x, Or.inr hx, hfx⟩
    · intro ⟨x, hx, hfx⟩
      cases hx with
      | inl heq => exact Or.inl (heq ▸ hfx.symm)
      | inr htail => exact Or.inr (ih.mpr ⟨x, htail, hfx⟩)

private theorem map_nodup {α β : Type} (f : α → β) (xs : List α)
    (hnd : xs.Nodup)
    (hinj : ∀ (x y : α), x ∈ xs → y ∈ xs → f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact nodup_nil'
  | cons a xs ih =>
    rcases nodup_cons_inv hnd with ⟨ha, hxs⟩
    have hinj_xs : ∀ (x y : α), x ∈ xs → y ∈ xs → f x = f y → x = y :=
      fun x y hx hy heq => hinj x y (List.Mem.tail _ hx) (List.Mem.tail _ hy) heq
    have hmap_xs : (xs.map f).Nodup := ih hxs hinj_xs
    refine nodup_cons_of ?_ hmap_xs
    intro hmem
    rcases (mem_map_iff f xs (f a)).mp hmem with ⟨y, hy, hfy⟩
    have heq : y = a := hinj y a (List.Mem.tail _ hy) (List.Mem.head _) hfy
    exact ha (heq ▸ hy)

private def filterB {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: l => if p a = true then a :: filterB p l else filterB p l

private theorem mem_filterB_iff {α : Type} (p : α → Bool) (l : List α) (x : α) :
    x ∈ filterB p l ↔ x ∈ l ∧ p x = true := by
  induction l with
  | nil =>
    simp only [filterB, not_mem_nil']
    constructor
    · intro h; exact False.elim h
    · intro ⟨h, _⟩; exact h
  | cons a l ih =>
    unfold filterB
    by_cases hpa : p a = true
    · rw [ite_eq_left hpa]
      simp only [List.mem_cons]
      constructor
      · intro hx
        cases hx with
        | inl heq => exact ⟨Or.inl heq, heq ▸ hpa⟩
        | inr htl =>
          rcases ih.mp htl with ⟨hxl, hpx⟩
          exact ⟨Or.inr hxl, hpx⟩
      · intro ⟨hx, hpx⟩
        cases hx with
        | inl heq => exact Or.inl heq
        | inr htl => exact Or.inr (ih.mpr ⟨htl, hpx⟩)
    · rw [ite_eq_right hpa]
      simp only [List.mem_cons]
      constructor
      · intro hx
        rcases ih.mp hx with ⟨hxl, hpx⟩
        exact ⟨Or.inr hxl, hpx⟩
      · intro ⟨hx, hpx⟩
        cases hx with
        | inl heq =>
          exfalso
          exact hpa (heq ▸ hpx)
        | inr htl => exact ih.mpr ⟨htl, hpx⟩

private theorem filterB_nodup {α : Type} (p : α → Bool) (l : List α)
    (hnd : l.Nodup) : (filterB p l).Nodup := by
  induction l with
  | nil => exact nodup_nil'
  | cons a l ih =>
    rcases nodup_cons_inv hnd with ⟨ha, hl⟩
    unfold filterB
    by_cases hpa : p a = true
    · rw [ite_eq_left hpa]
      refine nodup_cons_of ?_ (ih hl)
      intro hm
      exact ha ((mem_filterB_iff p l a).mp hm).1
    · rw [ite_eq_right hpa]
      exact ih hl

private theorem filterB_length_le {α : Type} (p : α → Bool) (l : List α) :
    (filterB p l).length ≤ l.length := by
  induction l with
  | nil => simp only [filterB, Nat.le_refl]
  | cons a l ih =>
    unfold filterB
    by_cases hpa : p a = true
    · rw [ite_eq_left hpa]
      simp only [List.length]
      omega
    · rw [ite_eq_right hpa]
      simp only [List.length]
      omega

private theorem filterB_eq_self_of_forall {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ (x : α), x ∈ l → p x = true) :
    filterB p l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold filterB
    have hpa : p a = true := h a (List.Mem.head _)
    rw [ite_eq_left hpa]
    have htl : filterB p l = l :=
      ih (fun x hx => h x (by simp only [List.mem_cons]; exact Or.inr hx))
    rw [htl]

private theorem filterB_eq_nil_of_forall_false {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ (x : α), x ∈ l → p x ≠ true) :
    filterB p l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold filterB
    have hpa : p a ≠ true := h a (List.Mem.head _)
    rw [ite_eq_right hpa]
    exact ih (fun x hx => h x (by simp only [List.mem_cons]; exact Or.inr hx))

private def eraseOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseOne x ys

private theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] (x z : α) (ys : List α)
    (hz : z ∈ ys) (hne : z ≠ x) : z ∈ eraseOne x ys := by
  induction ys with
  | nil =>
    simp only [not_mem_nil'] at hz
  | cons y ys ih =>
    unfold eraseOne
    simp only [List.mem_cons] at hz
    by_cases hy : y = x
    · rw [ite_eq_left hy]
      cases hz with
      | inl hzy => exact absurd (hzy.trans hy) hne
      | inr hzys => exact hzys
    · rw [ite_eq_right hy]
      simp only [List.mem_cons]
      cases hz with
      | inl hzy => exact Or.inl hzy
      | inr hzys => exact Or.inr (ih hzys)

private theorem length_eraseOne_of_mem {α : Type} [DecidableEq α] (x : α) (ys : List α)
    (hx : x ∈ ys) : (eraseOne x ys).length + 1 = ys.length := by
  induction ys with
  | nil =>
    simp only [not_mem_nil'] at hx
  | cons y ys ih =>
    unfold eraseOne
    simp only [List.mem_cons] at hx
    by_cases hy : y = x
    · rw [ite_eq_left hy]
      rfl
    · rw [ite_eq_right hy]
      cases hx with
      | inl hxy => exact absurd hxy.symm hy
      | inr hxys =>
        have hlen := ih hxys
        simp only [List.length] at hlen ⊢
        omega

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    (xs ys : List α) (hnd : xs.Nodup) (hsub : ∀ (x : α), x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.length]
    exact Nat.zero_le ys.length
  | cons a xs ih =>
    rcases nodup_cons_inv hnd with ⟨ha, hxs⟩
    have ha_ys : a ∈ ys := hsub a (List.Mem.head _)
    have hsub' : ∀ (z : α), z ∈ xs → z ∈ eraseOne a ys := by
      intro z hz
      have hne : z ≠ a := fun hza => ha (hza ▸ hz)
      have hzys : z ∈ ys := hsub z (by simp only [List.mem_cons]; exact Or.inr hz)
      exact mem_eraseOne_of_ne a z ys hzys hne
    have hlen_sub : xs.length ≤ (eraseOne a ys).length := ih (eraseOne a ys) hxs hsub'
    have hlen_er : (eraseOne a ys).length + 1 = ys.length := length_eraseOne_of_mem a ys ha_ys
    simp only [List.length]
    omega

private def flatMapL {α β : Type} (xs : List α) (f : α → List β) : List β :=
  match xs with
  | [] => []
  | x :: xs' => f x ++ flatMapL xs' f

private theorem mem_flatMapL_iff {α β : Type} (xs : List α) (f : α → List β) (y : β) :
    y ∈ flatMapL xs f ↔ ∃ (x : α), x ∈ xs ∧ y ∈ f x := by
  induction xs with
  | nil =>
    simp only [flatMapL, not_mem_nil']
    constructor
    · intro h; exact False.elim h
    · intro ⟨_, hx, _⟩; exact hx
  | cons x xs' ih =>
    simp only [flatMapL, List.mem_append, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl hl => exact ⟨x, Or.inl rfl, hl⟩
      | inr hr =>
        rcases ih.mp hr with ⟨a, ha, hfa⟩
        exact ⟨a, Or.inr ha, hfa⟩
    · intro ⟨a, ha, hfa⟩
      cases ha with
      | inl heq => exact Or.inl (heq ▸ hfa)
      | inr htl => exact Or.inr (ih.mpr ⟨a, htl, hfa⟩)

private theorem length_flatMapL_const {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (hm : ∀ (x : α), x ∈ xs → (f x).length = m) :
    (flatMapL xs f).length = xs.length * m := by
  induction xs with
  | nil =>
    simp only [flatMapL, List.length, Nat.zero_mul]
  | cons x xs' ih =>
    simp only [flatMapL, List.length_append, List.length, Nat.succ_mul]
    have hx : (f x).length = m := hm x (List.Mem.head _)
    have htl : (flatMapL xs' f).length = xs'.length * m :=
      ih (fun y hy => hm y (by simp only [List.mem_cons]; exact Or.inr hy))
    rw [hx, htl]
    omega

private theorem mul_length_flatMapL_le {α β : Type} (xs : List α) (f : α → List β)
    (m bound : Nat) (hm : ∀ (x : α), x ∈ xs → m * (f x).length ≤ bound) :
    m * (flatMapL xs f).length ≤ xs.length * bound := by
  induction xs with
  | nil =>
    simp only [flatMapL, List.length, Nat.mul_zero, Nat.zero_mul, Nat.le_refl]
  | cons x xs' ih =>
    simp only [flatMapL, List.length_append, List.length, Nat.mul_add, Nat.succ_mul]
    have hx : m * (f x).length ≤ bound := hm x (List.Mem.head _)
    have htl : m * (flatMapL xs' f).length ≤ xs'.length * bound :=
      ih (fun y hy => hm y (by simp only [List.mem_cons]; exact Or.inr hy))
    omega

private theorem nodup_append {α : Type} {xs ys : List α}
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hdisj : ∀ (x : α), x ∈ xs → x ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    exact hys
  | cons a xs' ih =>
    rcases nodup_cons_inv hxs with ⟨ha, hxs'⟩
    simp only [List.cons_append]
    refine nodup_cons_of ?_ (ih hxs' (fun z hz => hdisj z (by simp only [List.mem_cons]; exact Or.inr hz)))
    simp only [List.mem_append]
    intro hm
    cases hm with
    | inl hm1 => exact ha hm1
    | inr hm2 => exact hdisj a (List.Mem.head _) hm2

private theorem nodup_flatMapL {α β : Type} (xs : List α) (f : α → List β)
    (hxs : xs.Nodup)
    (hf : ∀ (x : α), x ∈ xs → (f x).Nodup)
    (hdisj : ∀ (x₁ x₂ : α) (y : β), x₁ ∈ xs → x₂ ∈ xs → y ∈ f x₁ → y ∈ f x₂ → x₁ = x₂) :
    (flatMapL xs f).Nodup := by
  induction xs with
  | nil =>
    simp only [flatMapL]
    exact nodup_nil'
  | cons x xs' ih =>
    rcases nodup_cons_inv hxs with ⟨hx, hxs'⟩
    simp only [flatMapL]
    refine nodup_append
      (hf x (List.Mem.head _))
      (ih hxs'
        (fun a ha => hf a (by simp only [List.mem_cons]; exact Or.inr ha))
        (fun a₁ a₂ y ha₁ ha₂ hy₁ hy₂ =>
          hdisj a₁ a₂ y (by simp only [List.mem_cons]; exact Or.inr ha₁)
            (by simp only [List.mem_cons]; exact Or.inr ha₂) hy₁ hy₂))
      ?_
    intro y hy₁ hy₂
    rcases (mem_flatMapL_iff xs' f y).mp hy₂ with ⟨x', hx', hy₂'⟩
    have heq : x = x' :=
      hdisj x x' y (List.Mem.head _)
        (by simp only [List.mem_cons]; exact Or.inr hx') hy₁ hy₂'
    exact hx (heq ▸ hx')

private theorem append_eq_append_of_length_eq {α : Type} {a₁ a₂ b₁ b₂ : List α}
    (hlen : a₁.length = a₂.length) (h : a₁ ++ b₁ = a₂ ++ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ =>
      simp only [List.length] at hlen
      omega
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      simp only [List.length] at hlen
      omega
    | cons y ys =>
      simp only [List.cons_append] at h
      simp only [List.length] at hlen
      injection h with hxy hrest
      subst hxy
      have hrec := ih (by omega) hrest
      exact ⟨congrArg (fun t => x :: t) hrec.1, hrec.2⟩

private def prodLists {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  flatMapL xs (fun x => ys.map (fun y => (x, y)))

private theorem mem_prodLists_iff {α β : Type} (xs : List α) (ys : List β) (p : α × β) :
    p ∈ prodLists xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  unfold prodLists
  rw [mem_flatMapL_iff]
  constructor
  · intro ⟨x, hx, hp⟩
    rcases (mem_map_iff (fun y => (x, y)) ys p).mp hp with ⟨y, hy, heq⟩
    subst heq
    exact ⟨hx, hy⟩
  · intro ⟨hp1, hp2⟩
    refine ⟨p.1, hp1, (mem_map_iff (fun y => (p.1, y)) ys p).mpr ⟨p.2, hp2, ?_⟩⟩
    cases p
    rfl

private theorem length_prodLists {α β : Type} (xs : List α) (ys : List β) :
    (prodLists xs ys).length = xs.length * ys.length := by
  unfold prodLists
  exact length_flatMapL_const xs (fun x => ys.map (fun y => (x, y))) ys.length
    (fun _ _ => length_map' _ ys)

private theorem nodup_prodLists {α β : Type} (xs : List α) (ys : List β)
    (hxs : xs.Nodup) (hys : ys.Nodup) : (prodLists xs ys).Nodup := by
  unfold prodLists
  refine nodup_flatMapL xs _ hxs ?_ ?_
  · intro x _
    refine map_nodup (fun y => (x, y)) ys hys ?_
    intro y₁ y₂ _ _ heq
    exact congrArg Prod.snd heq
  · intro x₁ x₂ p _ _ hp₁ hp₂
    rcases (mem_map_iff (fun y => (x₁, y)) ys p).mp hp₁ with ⟨y₁, _, h₁⟩
    rcases (mem_map_iff (fun y => (x₂, y)) ys p).mp hp₂ with ⟨y₂, _, h₂⟩
    have hpair : (x₁, y₁) = (x₂, y₂) := h₁.trans h₂.symm
    exact congrArg Prod.fst hpair

-- ============================================================================
-- Section 3: Binomial Coefficients, Finite Sums, and Hurwitz Product
-- ============================================================================

/-- Binomial coefficient `C(n, k)` defined via Pascal's recurrence (zero division). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private theorem binom_gt (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      have h1 : binom n' k' = 0 := ih k' (by omega)
      have h2 : binom n' (k' + 1) = 0 := ih (k' + 1) (by omega)
      rw [h1, h2]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [binom]
    rw [ih, binom_gt n' (n' + 1) (by omega)]

private theorem binom_one_right (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [binom, binom_zero_right, ih]
    omega

private theorem two_mul_binom_two (n : Nat) : 2 * binom n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    cases n' with
    | zero => decide
    | succ m =>
      have hdef : binom (m + 2) 2 = binom (m + 1) 1 + binom (m + 1) 2 := rfl
      rw [hdef, binom_one_right, Nat.mul_add, ih]
      have hs : m + 1 + 1 - 1 = m + 1 := by omega
      have hs2 : m + 1 - 1 = m := by omega
      rw [hs, hs2, Nat.succ_mul (m + 1) (m + 1), Nat.mul_succ (m + 1) m]
      omega

private theorem binom_two_ge_of_ge_two (m : Nat) (hm : 2 ≤ m) : m ≤ binom (m + 1) 2 := by
  have h := two_mul_binom_two (m + 1)
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub] at h
  have hm2 : 2 * m ≤ (m + 1) * m := nat_mul_le_mul_right 2 (m + 1) m (by omega)
  omega

private theorem binom_symm (n k : Nat) (hk : k ≤ n) : binom n (n - k) = binom n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n' ih =>
    cases k with
    | zero =>
      rw [Nat.sub_zero, binom_self, binom_zero_right]
    | succ k' =>
      by_cases hkn : k' = n'
      · subst hkn
        rw [Nat.sub_self, binom_zero_right, binom_self]
      · have hsub : n' + 1 - (k' + 1) = (n' - k' - 1) + 1 := by omega
        rw [hsub]
        simp only [binom]
        have h1 : binom n' (n' - k' - 1) = binom n' (k' + 1) := by
          have hs : n' - (k' + 1) = n' - k' - 1 := by omega
          rw [← hs]
          exact ih (k' + 1) (by omega)
        have h2 : binom n' (n' - k' - 1 + 1) = binom n' k' := by
          have hs : n' - k' - 1 + 1 = n' - k' := by omega
          rw [hs]
          exact ih k' (by omega)
        rw [h1, h2, Nat.add_comm]

private theorem binom_trinomial (n a b : Nat) (hba : b ≤ a) (han : a ≤ n) :
    binom n a * binom a b = binom n b * binom (n - b) (a - b) := by
  induction n generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; rfl
  | succ n' ih =>
    cases b with
    | zero =>
      rw [binom_zero_right, binom_zero_right, Nat.mul_one, Nat.one_mul, Nat.sub_zero, Nat.sub_zero]
    | succ b' =>
      cases a with
      | zero => omega
      | succ a' =>
        by_cases ha_top : a' = n'
        · subst ha_top
          rw [binom_self, Nat.one_mul, binom_self, Nat.mul_one]
        · have hsub_nb : n' + 1 - (b' + 1) = n' - b' := by omega
          have hsub_ab : a' + 1 - (b' + 1) = a' - b' := by omega
          rw [hsub_nb, hsub_ab]
          have h1 : binom n' a' * binom a' b' = binom n' b' * binom (n' - b') (a' - b') :=
            ih a' b' (by omega) (by omega)
          have h3 : binom n' (a' + 1) * binom (a' + 1) (b' + 1) =
              binom n' (b' + 1) * binom (n' - (b' + 1)) (a' - b') := by
            have hs : a' + 1 - (b' + 1) = a' - b' := by omega
            rw [← hs]
            exact ih (a' + 1) (b' + 1) (by omega) (by omega)
          by_cases hab_eq : b' = a'
          · rw [hab_eq, binom_self, Nat.sub_self, binom_zero_right]
          · have hblt : b' + 1 ≤ a' := by omega
            have h2 : binom n' a' * binom a' (b' + 1) =
                binom n' (b' + 1) * binom (n' - (b' + 1)) (a' - (b' + 1)) :=
              ih a' (b' + 1) hblt (by omega)
            have hpa_n : binom (n' + 1) (a' + 1) = binom n' a' + binom n' (a' + 1) := rfl
            have hpa_a : binom (a' + 1) (b' + 1) = binom a' b' + binom a' (b' + 1) := rfl
            have hpa_b : binom (n' + 1) (b' + 1) = binom n' b' + binom n' (b' + 1) := rfl
            have h_nb_split : n' - b' = (n' - (b' + 1)) + 1 := by omega
            have h_ab_split : a' - b' = (a' - (b' + 1)) + 1 := by omega
            have hpa_diff : binom (n' - b') (a' - b') =
                binom (n' - (b' + 1)) (a' - (b' + 1)) + binom (n' - (b' + 1)) (a' - b') := by
              rw [h_nb_split, h_ab_split]
              simp only [binom]
            rw [hpa_n, Nat.add_mul, h3, hpa_a, Nat.mul_add (binom n' a'), h1, h2]
            rw [hpa_b, Nat.add_mul, hpa_diff, Nat.mul_add (binom n' (b' + 1))]
            omega

private theorem binom_trinomial_comm (n b c : Nat) (hbc : b + c ≤ n) :
    binom n (b + c) * binom (b + c) b = binom n (n - c) * binom (n - c) b := by
  have h1 : binom n (b + c) * binom (b + c) b = binom n b * binom (n - b) c := by
    have htr := binom_trinomial n (b + c) b (by omega) hbc
    have hs : b + c - b = c := by omega
    rw [hs] at htr
    exact htr
  have h2 : binom n (n - c) * binom (n - c) b = binom n b * binom (n - b) (n - c - b) :=
    binom_trinomial n (n - c) b (by omega) (by omega)
  have h3 : binom (n - b) (n - c - b) = binom (n - b) c := by
    have hs : (n - b) - c = n - c - b := by omega
    rw [← hs]
    exact binom_symm (n - b) c (by omega)
  rw [h1, h2, h3]

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)`. -/
def sumNat (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => sumNat m f + f m

private theorem sumNat_add (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, ih]
    omega

private theorem sumNat_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero =>
    simp only [sumNat, Int.mul_zero]
  | succ m ih =>
    simp only [sumNat, ih, Int.mul_add]

private theorem sumNat_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero =>
    simp only [sumNat, int_zero_mul]
  | succ m ih =>
    simp only [sumNat, ih, int_add_mul]

private theorem sumNat_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ (i : Nat), i < n → f i = g i) : sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    have h1 : sumNat m f = sumNat m g := ih (fun i hi => h i (by omega))
    have h2 : f m = g m := h m (by omega)
    rw [h1, h2]

private theorem sumNat_zero_const (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hdef : sumNat (m + 1) (fun _ => 0) = sumNat m (fun _ => 0) + 0 := rfl
    rw [hdef, ih]
    rfl

private theorem sumNat_zero (n : Nat) (f : Nat → Int)
    (h : ∀ (i : Nat), i < n → f i = 0) : sumNat n f = 0 :=
  (sumNat_congr n f (fun _ => 0) h).trans (sumNat_zero_const n)

private theorem sumNat_succ_start (n : Nat) (f : Nat → Int) :
    sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
  induction n with
  | zero =>
    simp only [sumNat]
    omega
  | succ m ih =>
    simp only [sumNat] at ih ⊢
    rw [ih]
    omega

private theorem sumNat_rev (n : Nat) (f : Nat → Int) :
    sumNat n (fun i => f (n - 1 - i)) = sumNat n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumNat_succ_start m (fun i => f (m + 1 - 1 - i))]
    have h0 : m + 1 - 1 - 0 = m := by omega
    rw [h0]
    have hcongr : sumNat m (fun i => f (m + 1 - 1 - (i + 1))) =
        sumNat m (fun i => f (m - 1 - i)) := by
      apply sumNat_congr
      intro i hi
      have hs : m + 1 - 1 - (i + 1) = m - 1 - i := by omega
      rw [hs]
    rw [hcongr, ih]
    simp only [sumNat]
    omega

private theorem sumNat_triangle_swap (n : Nat) (F : Nat → Nat → Int) :
    sumNat (n + 1) (fun a => sumNat (a + 1) (fun b => F a b)) =
      sumNat (n + 1) (fun c => sumNat (n + 1 - c) (fun b => F (b + c) b)) := by
  induction n with
  | zero =>
    simp only [sumNat, Nat.sub_zero, Nat.zero_add]
  | succ m ih =>
    have hL : sumNat (m + 2) (fun a => sumNat (a + 1) (fun b => F a b)) =
        sumNat (m + 1) (fun a => sumNat (a + 1) (fun b => F a b)) +
          sumNat (m + 2) (fun b => F (m + 1) b) := rfl
    rw [hL, ih]
    have hR_last : sumNat (m + 2) (fun c => sumNat (m + 2 - c) (fun b => F (b + c) b)) =
        sumNat (m + 1) (fun c => sumNat (m + 2 - c) (fun b => F (b + c) b)) +
          F (m + 1) 0 := by
      simp only [sumNat]
      have hs : m + 2 - (m + 1) = 1 := by omega
      rw [hs]
      simp only [sumNat, Nat.zero_add]
      omega
    rw [hR_last]
    have hR_split : sumNat (m + 1) (fun c => sumNat (m + 2 - c) (fun b => F (b + c) b)) =
        sumNat (m + 1) (fun c => sumNat (m + 1 - c) (fun b => F (b + c) b) + F (m + 1) (m + 1 - c)) := by
      apply sumNat_congr
      intro c hc
      have hs : m + 2 - c = (m + 1 - c) + 1 := by omega
      rw [hs]
      simp only [sumNat]
      have hbc : (m + 1 - c) + c = m + 1 := by omega
      rw [hbc]
    rw [hR_split, sumNat_add]
    have hrev : sumNat (m + 1) (fun c => F (m + 1) (m + 1 - c)) =
        sumNat (m + 1) (fun b => F (m + 1) (b + 1)) := by
      have hcongr : sumNat (m + 1) (fun c => F (m + 1) (m + 1 - c)) =
          sumNat (m + 1) (fun c => F (m + 1) ((m + 1 - 1 - c) + 1)) := by
        apply sumNat_congr
        intro c hc
        have hs : (m + 1 - 1 - c) + 1 = m + 1 - c := by omega
        rw [hs]
      rw [hcongr]
      exact sumNat_rev (m + 1) (fun b => F (m + 1) (b + 1))
    rw [hrev]
    rw [sumNat_succ_start (m + 1) (fun b => F (m + 1) b)]
    omega

private theorem sumNat_triangle_swap_outer (n : Nat) (F : Nat → Nat → Int) :
    sumNat (n + 1) (fun m => sumNat (m + 1) (fun j => F m j)) =
      sumNat (n + 1) (fun j => sumNat (n + 1 - j) (fun d => F (j + d) j)) := by
  induction n with
  | zero =>
    simp only [sumNat, Nat.sub_zero, Nat.add_zero]
  | succ k ih =>
    have hL : sumNat (k + 2) (fun m => sumNat (m + 1) (fun j => F m j)) =
        sumNat (k + 1) (fun m => sumNat (m + 1) (fun j => F m j)) +
          sumNat (k + 2) (fun j => F (k + 1) j) := rfl
    rw [hL, ih]
    have hR_last : sumNat (k + 2) (fun j => sumNat (k + 2 - j) (fun d => F (j + d) j)) =
        sumNat (k + 1) (fun j => sumNat (k + 2 - j) (fun d => F (j + d) j)) +
          F (k + 1) (k + 1) := by
      simp only [sumNat]
      have hs : k + 2 - (k + 1) = 1 := by omega
      rw [hs]
      simp only [sumNat, Nat.add_zero]
      omega
    rw [hR_last]
    have hR_split : sumNat (k + 1) (fun j => sumNat (k + 2 - j) (fun d => F (j + d) j)) =
        sumNat (k + 1) (fun j => sumNat (k + 1 - j) (fun d => F (j + d) j) + F (k + 1) j) := by
      apply sumNat_congr
      intro j hj
      have hs : k + 2 - j = (k + 1 - j) + 1 := by omega
      rw [hs]
      simp only [sumNat]
      have hjd : j + (k + 1 - j) = k + 1 := by omega
      rw [hjd]
    rw [hR_split, sumNat_add]
    have hlast : sumNat (k + 2) (fun j => F (k + 1) j) =
        sumNat (k + 1) (fun j => F (k + 1) j) + F (k + 1) (k + 1) := rfl
    have heta : sumNat (k + 1) (fun j => F (k + 1) j) = sumNat (k + 1) (F (k + 1)) := rfl
    rw [hlast, heta]
    omega

/-- Sequence `Nat → Int` representing EGF coefficients `(a_i)_{i ≥ 0}`. -/
abbrev Seq := Nat → Int

/-- Division-free Hurwitz (binomial) product: `(a *H b)_i = ∑_{j ≤ i} C(i, j) a_j b_{i-j}`. -/
def hurwitzMul (a b : Seq) (i : Nat) : Int :=
  sumNat (i + 1) (fun j => (binom i j : Int) * a j * b (i - j))

private theorem hurwitzMul_congr (a₁ a₂ b₁ b₂ : Seq) (n : Nat)
    (ha : ∀ (j : Nat), j ≤ n → a₁ j = a₂ j)
    (hb : ∀ (j : Nat), j ≤ n → b₁ j = b₂ j) :
    hurwitzMul a₁ b₁ n = hurwitzMul a₂ b₂ n := by
  unfold hurwitzMul
  apply sumNat_congr
  intro j hj
  rw [ha j (by omega), hb (n - j) (by omega)]

private theorem hurwitzMul_comm (a b : Seq) (i : Nat) :
    hurwitzMul a b i = hurwitzMul b a i := by
  unfold hurwitzMul
  have h1 : sumNat (i + 1) (fun j => (binom i j : Int) * a j * b (i - j)) =
      sumNat (i + 1) (fun j => (binom i (i + 1 - 1 - j) : Int) * a (i + 1 - 1 - j) *
        b (i - (i + 1 - 1 - j))) :=
    (sumNat_rev (i + 1) (fun j => (binom i j : Int) * a j * b (i - j))).symm
  rw [h1]
  apply sumNat_congr
  intro j hj
  have hs1 : i + 1 - 1 - j = i - j := by omega
  have hs2 : i - (i - j) = j := by omega
  rw [hs1, hs2, binom_symm i j (by omega)]
  rw [Int.mul_assoc, Int.mul_comm (a (i - j)) (b j), ← Int.mul_assoc]

private theorem hurwitzMul_assoc (a b c : Seq) (i : Nat) :
    hurwitzMul (hurwitzMul a b) c i = hurwitzMul a (hurwitzMul b c) i := by
  unfold hurwitzMul
  have hL : sumNat (i + 1) (fun m => (binom i m : Int) *
      sumNat (m + 1) (fun j => (binom m j : Int) * a j * b (m - j)) * c (i - m)) =
      sumNat (i + 1) (fun m => sumNat (m + 1) (fun j =>
        ((binom i m * binom m j : Nat) : Int) * a j * b (m - j) * c (i - m))) := by
    apply sumNat_congr
    intro m _
    rw [Int.mul_assoc, ← sumNat_mul_right, ← sumNat_mul_left]
    apply sumNat_congr
    intro j _
    rw [natCast_mul]
    rw [← Int.mul_assoc (binom i m : Int) ((binom m j : Int) * a j * b (m - j)) (c (i - m))]
    rw [← Int.mul_assoc (binom i m : Int) ((binom m j : Int) * a j) (b (m - j))]
    rw [← Int.mul_assoc (binom i m : Int) (binom m j : Int) (a j)]
  have hR : sumNat (i + 1) (fun j => (binom i j : Int) * a j *
      sumNat (i - j + 1) (fun d => (binom (i - j) d : Int) * b d * c (i - j - d))) =
      sumNat (i + 1) (fun j => sumNat (i + 1 - j) (fun d =>
        ((binom i j * binom (i - j) d : Nat) : Int) * a j * b d * c (i - j - d))) := by
    apply sumNat_congr
    intro j hj
    have hs : i - j + 1 = i + 1 - j := by omega
    rw [hs, ← sumNat_mul_left]
    apply sumNat_congr
    intro d _
    rw [natCast_mul]
    rw [← Int.mul_assoc ((binom i j : Int) * a j) ((binom (i - j) d : Int) * b d) (c (i - j - d))]
    rw [← Int.mul_assoc ((binom i j : Int) * a j) (binom (i - j) d : Int) (b d)]
    rw [int_mul_right_comm (binom i j : Int) (a j) (binom (i - j) d : Int)]
  rw [hL, hR]
  rw [sumNat_triangle_swap_outer i (fun m j =>
    ((binom i m * binom m j : Nat) : Int) * a j * b (m - j) * c (i - m))]
  apply sumNat_congr
  intro j hj
  apply sumNat_congr
  intro d hd
  have hjd : j + d ≤ i := by omega
  have htr : binom i (j + d) * binom (j + d) j = binom i j * binom (i - j) d := by
    have htr0 := binom_trinomial i (j + d) j (by omega) hjd
    have hs : j + d - j = d := by omega
    rw [hs] at htr0
    exact htr0
  have hs1 : j + d - j = d := by omega
  have hs2 : i - (j + d) = i - j - d := by omega
  rw [htr, hs1, hs2]

private theorem hurwitzMul_delta0 (a : Seq) (i : Nat) :
    hurwitzMul (fun j => if j = 0 then (1 : Int) else 0) a i = a i := by
  unfold hurwitzMul
  rw [sumNat_succ_start i]
  have hz : sumNat i (fun j =>
      (binom i (j + 1) : Int) * (if j + 1 = 0 then (1 : Int) else 0) * a (i - (j + 1))) = 0 := by
    apply sumNat_zero
    intro j _
    have hne : j + 1 ≠ 0 := by omega
    rw [ite_eq_right hne, Int.mul_zero, int_zero_mul]
  have h0 : (binom i 0 : Int) * (if (0 : Nat) = 0 then (1 : Int) else 0) * a (i - 0) = a i := by
    rw [binom_zero_right, ite_eq_left (rfl : (0 : Nat) = 0), Nat.sub_zero]
    have h1 : ((1 : Nat) : Int) = 1 := by omega
    rw [h1, Int.one_mul, Int.one_mul]
  rw [hz, h0]
  omega

private theorem hurwitzMul_cancel_unit (n : Nat) (a b g : Seq) (hg0 : g 0 = 1)
    (h : ∀ (i : Nat), i < n → hurwitzMul a g i = hurwitzMul b g i) :
    ∀ (i : Nat), i < n → a i = b i := by
  have hbound : ∀ (m i : Nat), i ≤ m → i < n → a i = b i := by
    intro m
    induction m with
    | zero =>
      intro i him hin
      have hi0 : i = 0 := by omega
      subst hi0
      have heq := h 0 hin
      unfold hurwitzMul at heq
      simp only [sumNat, binom_zero_right, Nat.sub_zero, hg0] at heq
      have h1 : ((1 : Nat) : Int) = 1 := by omega
      rw [h1, Int.one_mul, int_mul_one, int_mul_one] at heq
      omega
    | succ m' ih =>
      intro i him hin
      by_cases hi : i ≤ m'
      · exact ih i hi hin
      · have heq := h i hin
        unfold hurwitzMul at heq
        have hsplitA : sumNat (i + 1) (fun j => (binom i j : Int) * a j * g (i - j)) =
            sumNat i (fun j => (binom i j : Int) * a j * g (i - j)) +
              (binom i i : Int) * a i * g (i - i) := rfl
        have hsplitB : sumNat (i + 1) (fun j => (binom i j : Int) * b j * g (i - j)) =
            sumNat i (fun j => (binom i j : Int) * b j * g (i - j)) +
              (binom i i : Int) * b i * g (i - i) := rfl
        rw [hsplitA, hsplitB] at heq
        have hsum : sumNat i (fun j => (binom i j : Int) * a j * g (i - j)) =
            sumNat i (fun j => (binom i j : Int) * b j * g (i - j)) := by
          apply sumNat_congr
          intro j hj
          rw [ih j (by omega) (by omega)]
        rw [hsum, binom_self, Nat.sub_self, hg0] at heq
        have h1 : ((1 : Nat) : Int) = 1 := by omega
        rw [h1, Int.one_mul, int_mul_one, int_mul_one] at heq
        omega
  intro i hin
  exact hbound i i (Nat.le_refl i) hin

-- ============================================================================
-- Section 4: Divided Powers `P_phi` and Hurwitz Product Identity
-- ============================================================================

/-- Division-free divided power `divPow phi k i` = coefficient of `z^i / i!` in `phi(z)^k / k!`. -/
def divPow (phi : Seq) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | k + 1, i + 1 => sumNat (i + 1) (fun j => (binom i j : Int) * divPow phi k j * phi (i + 1 - j))

/-- Standard `(row, col)` indexing for divided powers `P_phi(i, k)`. -/
abbrev P_phi (phi : Seq) (i k : Nat) : Int := divPow phi k i

private theorem divPow_lt (phi : Seq) (k i : Nat) (h : i < k) : P_phi phi i k = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k' ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      change divPow phi (k' + 1) (i' + 1) = 0
      simp only [divPow]
      apply sumNat_zero
      intro j hj
      have hj_lt : j < k' := by omega
      have hij := ih j hj_lt
      change divPow phi k' j = 0 at hij
      rw [hij, Int.mul_zero, int_zero_mul]

private theorem divPow_diag (phi : Seq) (h1 : phi 1 = 1) (k : Nat) : P_phi phi k k = 1 := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    change divPow phi (k' + 1) (k' + 1) = 1
    change divPow phi k' k' = 1 at ih
    have hdef : divPow phi (k' + 1) (k' + 1) =
        sumNat (k' + 1) (fun j => (binom k' j : Int) * divPow phi k' j * phi (k' + 1 - j)) := rfl
    rw [hdef]
    have hsplit : sumNat (k' + 1) (fun j => (binom k' j : Int) * divPow phi k' j * phi (k' + 1 - j)) =
        sumNat k' (fun j => (binom k' j : Int) * divPow phi k' j * phi (k' + 1 - j)) +
          (binom k' k' : Int) * divPow phi k' k' * phi (k' + 1 - k') := rfl
    rw [hsplit]
    have hz : sumNat k' (fun j => (binom k' j : Int) * divPow phi k' j * phi (k' + 1 - j)) = 0 := by
      apply sumNat_zero
      intro j hj
      have hj0 : P_phi phi j k' = 0 := divPow_lt phi k' j hj
      change divPow phi k' j = 0 at hj0
      rw [hj0, Int.mul_zero, int_zero_mul]
    have hsub : k' + 1 - k' = 1 := by omega
    rw [hz, binom_self, ih, hsub, h1]
    have h1c : ((1 : Nat) : Int) = 1 := by omega
    rw [h1c]
    omega

private theorem divPow_subdiag (phi : Seq) (h1 : phi 1 = 1) (k : Nat) :
    P_phi phi (k + 1) k = (binom (k + 1) 2 : Int) * phi 2 := by
  induction k with
  | zero =>
    change divPow phi 0 1 = (binom 1 2 : Int) * phi 2
    have hb : binom 1 2 = 0 := by decide
    rw [hb]
    simp only [divPow]
    have h0 : ((0 : Nat) : Int) = 0 := by omega
    rw [h0, int_zero_mul]
  | succ k' ih =>
    change divPow phi (k' + 1) (k' + 2) = (binom (k' + 2) 2 : Int) * phi 2
    change divPow phi k' (k' + 1) = (binom (k' + 1) 2 : Int) * phi 2 at ih
    have hdef : divPow phi (k' + 1) (k' + 2) =
        sumNat (k' + 2) (fun j => (binom (k' + 1) j : Int) * divPow phi k' j * phi (k' + 2 - j)) := rfl
    rw [hdef]
    have hsplit1 : sumNat (k' + 2) (fun j => (binom (k' + 1) j : Int) * divPow phi k' j * phi (k' + 2 - j)) =
        sumNat (k' + 1) (fun j => (binom (k' + 1) j : Int) * divPow phi k' j * phi (k' + 2 - j)) +
          (binom (k' + 1) (k' + 1) : Int) * divPow phi k' (k' + 1) * phi (k' + 2 - (k' + 1)) := rfl
    have hsplit2 : sumNat (k' + 1) (fun j => (binom (k' + 1) j : Int) * divPow phi k' j * phi (k' + 2 - j)) =
        sumNat k' (fun j => (binom (k' + 1) j : Int) * divPow phi k' j * phi (k' + 2 - j)) +
          (binom (k' + 1) k' : Int) * divPow phi k' k' * phi (k' + 2 - k') := rfl
    rw [hsplit1, hsplit2]
    have hz : sumNat k' (fun j => (binom (k' + 1) j : Int) * divPow phi k' j * phi (k' + 2 - j)) = 0 := by
      apply sumNat_zero
      intro j hj
      have hj0 : P_phi phi j k' = 0 := divPow_lt phi k' j hj
      change divPow phi k' j = 0 at hj0
      rw [hj0, Int.mul_zero, int_zero_mul]
    have hdiag : divPow phi k' k' = 1 := divPow_diag phi h1 k'
    have hs1 : k' + 2 - k' = 2 := by omega
    have hs2 : k' + 2 - (k' + 1) = 1 := by omega
    have hbin1 : binom (k' + 1) k' = k' + 1 := by
      have hsym := binom_symm (k' + 1) 1 (by omega)
      have hs : k' + 1 - 1 = k' := by omega
      rw [hs, binom_one_right] at hsym
      exact hsym
    have hbin2 : binom (k' + 2) 2 = (k' + 1) + binom (k' + 1) 2 := by
      have hrec : binom (k' + 2) 2 = binom (k' + 1) 1 + binom (k' + 1) 2 := rfl
      rw [hrec, binom_one_right]
    rw [hz, hdiag, hs1, hs2, h1, binom_self, ih, hbin1]
    have h1c : ((1 : Nat) : Int) = 1 := by omega
    rw [h1c, Int.one_mul, int_mul_one, int_mul_one]
    rw [hbin2, natCast_add (k' + 1) (binom (k' + 1) 2), int_add_mul]
    omega

/-- **Division-free divided-power Hurwitz identity**:
    `(P_phi phi · k) *H phi = (k + 1) • P_phi phi · (k + 1)` for all `k, i : Nat`. -/
theorem divPow_hurwitz_step (phi : Seq) (h0 : phi 0 = 0) (k i : Nat) :
    hurwitzMul (fun j => P_phi phi j k) phi i = ((k : Int) + 1) * P_phi phi i (k + 1) := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero =>
      unfold hurwitzMul
      simp only [sumNat, divPow, binom_zero_right, Nat.sub_zero, h0, Int.mul_zero]
      omega
    | succ n =>
      unfold hurwitzMul
      rw [sumNat_succ_start (n + 1)]
      have hzL : sumNat (n + 1) (fun j =>
          (binom (n + 1) (j + 1) : Int) * P_phi phi (j + 1) 0 * phi (n + 1 - (j + 1))) = 0 := by
        apply sumNat_zero
        intro j _
        change (binom (n + 1) (j + 1) : Int) * divPow phi 0 (j + 1) * phi (n + 1 - (j + 1)) = 0
        simp only [divPow, Int.mul_zero, int_zero_mul]
      have hL0 : (binom (n + 1) 0 : Int) * P_phi phi 0 0 * phi (n + 1 - 0) = phi (n + 1) := by
        change (binom (n + 1) 0 : Int) * divPow phi 0 0 * phi (n + 1 - 0) = phi (n + 1)
        simp only [divPow, binom_zero_right, Nat.sub_zero]
        have h1 : ((1 : Nat) : Int) = 1 := by omega
        rw [h1, Int.one_mul, Int.one_mul]
      rw [hzL, hL0]
      change phi (n + 1) + 0 = (((0 : Nat) : Int) + 1) * divPow phi 1 (n + 1)
      simp only [divPow]
      rw [sumNat_succ_start n]
      have hzR : sumNat n (fun j =>
          (binom n (j + 1) : Int) * divPow phi 0 (j + 1) * phi (n + 1 - (j + 1))) = 0 := by
        apply sumNat_zero
        intro j _
        simp only [divPow, Int.mul_zero, int_zero_mul]
      have hR0 : (binom n 0 : Int) * divPow phi 0 0 * phi (n + 1 - 0) = phi (n + 1) := by
        simp only [divPow, binom_zero_right, Nat.sub_zero]
        have h1 : ((1 : Nat) : Int) = 1 := by omega
        rw [h1, Int.one_mul, Int.one_mul]
      rw [hzR, hR0]
      have h01 : ((0 : Nat) : Int) + 1 = 1 := by omega
      rw [h01, Int.one_mul]
  | succ k' ih =>
    cases i with
    | zero =>
      unfold hurwitzMul
      simp only [sumNat]
      change (0 : Int) + (binom 0 0 : Int) * divPow phi (k' + 1) 0 * phi (0 - 0) =
        (((k' + 1 : Nat) : Int) + 1) * divPow phi (k' + 2) 0
      simp only [divPow, Int.mul_zero, int_zero_mul]
      omega
    | succ n =>
      have hk1 : ((k' + 1 : Nat) : Int) + 1 = ((k' : Int) + 1) + 1 := by omega
      change hurwitzMul (fun j => divPow phi (k' + 1) j) phi (n + 1) =
        (((k' + 1 : Nat) : Int) + 1) * divPow phi (k' + 2) (n + 1)
      rw [hk1, int_add_mul, Int.one_mul]
      have hTerm1 : ((k' : Int) + 1) * divPow phi (k' + 2) (n + 1) =
          sumNat n (fun t => (binom n t : Int) * divPow phi (k' + 1) (t + 1) * phi (n - t)) := by
        have hdef : divPow phi (k' + 2) (n + 1) =
            sumNat (n + 1) (fun a => (binom n a : Int) * divPow phi (k' + 1) a * phi (n + 1 - a)) := rfl
        rw [hdef, ← sumNat_mul_left]
        have hpush : sumNat (n + 1) (fun a =>
            ((k' : Int) + 1) * ((binom n a : Int) * divPow phi (k' + 1) a * phi (n + 1 - a))) =
            sumNat (n + 1) (fun a => sumNat (a + 1) (fun b =>
              ((binom n a * binom a b : Nat) : Int) * divPow phi k' b * phi (a - b) * phi (n + 1 - a))) := by
          apply sumNat_congr
          intro a _
          rw [← Int.mul_assoc ((k' : Int) + 1) ((binom n a : Int) * divPow phi (k' + 1) a) (phi (n + 1 - a))]
          rw [int_mul_left_comm ((k' : Int) + 1) (binom n a : Int) (divPow phi (k' + 1) a)]
          have hih := ih a
          unfold hurwitzMul at hih
          dsimp only at hih
          change sumNat (a + 1) (fun b => (binom a b : Int) * divPow phi k' b * phi (a - b)) =
            ((k' : Int) + 1) * divPow phi (k' + 1) a at hih
          rw [← hih, Int.mul_assoc (binom n a : Int), ← sumNat_mul_right, ← sumNat_mul_left]
          apply sumNat_congr
          intro b _
          rw [natCast_mul]
          rw [← Int.mul_assoc (binom n a : Int) ((binom a b : Int) * divPow phi k' b * phi (a - b)) (phi (n + 1 - a))]
          rw [← Int.mul_assoc (binom n a : Int) ((binom a b : Int) * divPow phi k' b) (phi (a - b))]
          rw [← Int.mul_assoc (binom n a : Int) (binom a b : Int) (divPow phi k' b)]
        rw [hpush, sumNat_triangle_swap n]
        have hnorm : sumNat (n + 1) (fun c => sumNat (n + 1 - c) (fun b =>
            ((binom n (b + c) * binom (b + c) b : Nat) : Int) * divPow phi k' b * phi (b + c - b) *
              phi (n + 1 - (b + c)))) =
            sumNat (n + 1) (fun c => sumNat (n + 1 - c) (fun b =>
            ((binom n (b + c) * binom (b + c) b : Nat) : Int) * divPow phi k' b * phi c *
              phi (n + 1 - (b + c)))) := by
          apply sumNat_congr
          intro c _
          apply sumNat_congr
          intro b _
          have hsub : b + c - b = c := by omega
          rw [hsub]
        rw [hnorm, sumNat_succ_start n]
        have hc0 : sumNat (n + 1 - 0) (fun b =>
            ((binom n (b + 0) * binom (b + 0) b : Nat) : Int) * divPow phi k' b * phi 0 *
              phi (n + 1 - (b + 0))) = 0 := by
          apply sumNat_zero
          intro b _
          rw [h0, Int.mul_zero, int_zero_mul]
        rw [hc0, int_zero_add]
        have hc_step : sumNat n (fun c' => sumNat (n + 1 - (c' + 1)) (fun b =>
            ((binom n (b + (c' + 1)) * binom (b + (c' + 1)) b : Nat) : Int) *
              divPow phi k' b * phi (c' + 1) * phi (n + 1 - (b + (c' + 1))))) =
            sumNat n (fun c' =>
              (binom n (n - c' - 1) : Int) * divPow phi (k' + 1) (n - c') * phi (c' + 1)) := by
          apply sumNat_congr
          intro c' hc'
          have hsub_len : n + 1 - (c' + 1) = n - c' := by omega
          have hs_succ : n - c' = (n - c' - 1) + 1 := by omega
          rw [hsub_len]
          have hinner : sumNat (n - c') (fun b =>
              ((binom n (b + (c' + 1)) * binom (b + (c' + 1)) b : Nat) : Int) *
                divPow phi k' b * phi (c' + 1) * phi (n + 1 - (b + (c' + 1)))) =
              sumNat (n - c') (fun b =>
                ((binom n (n - c' - 1) : Int) * phi (c' + 1)) *
                  ((binom (n - c' - 1) b : Int) * divPow phi k' b * phi ((n - c' - 1) + 1 - b))) := by
            apply sumNat_congr
            intro b hb
            have hcomm := binom_trinomial_comm n b (c' + 1) (by omega)
            have hnc : n - (c' + 1) = n - c' - 1 := by omega
            rw [hnc] at hcomm
            rw [hcomm, natCast_mul]
            have hphi1 : n + 1 - (b + (c' + 1)) = (n - c' - 1) + 1 - b := by omega
            rw [hphi1]
            have hreassoc : (binom n (n - c' - 1) : Int) * (binom (n - c' - 1) b : Int) *
                divPow phi k' b * phi (c' + 1) * phi ((n - c' - 1) + 1 - b) =
                (binom n (n - c' - 1) : Int) * phi (c' + 1) *
                  ((binom (n - c' - 1) b : Int) * divPow phi k' b * phi ((n - c' - 1) + 1 - b)) := by
              rw [Int.mul_assoc ((binom n (n - c' - 1) : Int) * (binom (n - c' - 1) b : Int)) (divPow phi k' b) (phi (c' + 1)),
                  Int.mul_comm (divPow phi k' b) (phi (c' + 1)),
                  ← Int.mul_assoc ((binom n (n - c' - 1) : Int) * (binom (n - c' - 1) b : Int)) (phi (c' + 1)) (divPow phi k' b)]
              rw [Int.mul_assoc (binom n (n - c' - 1) : Int) (binom (n - c' - 1) b : Int) (phi (c' + 1)),
                  Int.mul_comm (binom (n - c' - 1) b : Int) (phi (c' + 1)),
                  ← Int.mul_assoc (binom n (n - c' - 1) : Int) (phi (c' + 1)) (binom (n - c' - 1) b : Int)]
              rw [Int.mul_assoc ((binom n (n - c' - 1) : Int) * phi (c' + 1)) (binom (n - c' - 1) b : Int) (divPow phi k' b),
                  Int.mul_assoc ((binom n (n - c' - 1) : Int) * phi (c' + 1)) ((binom (n - c' - 1) b : Int) * divPow phi k' b) (phi ((n - c' - 1) + 1 - b))]
            exact hreassoc
          rw [hinner, sumNat_mul_left]
          have hP : sumNat (n - c') (fun b =>
              (binom (n - c' - 1) b : Int) * divPow phi k' b * phi ((n - c' - 1) + 1 - b)) =
              divPow phi (k' + 1) (n - c') := by
            have hs_eq : divPow phi (k' + 1) (n - c') =
                sumNat (n - c') (fun b =>
                  (binom (n - c' - 1) b : Int) * divPow phi k' b * phi ((n - c' - 1) + 1 - b)) := by
              rw [hs_succ]
              rfl
            exact hs_eq.symm
          rw [hP]
          rw [int_mul_right_comm (binom n (n - c' - 1) : Int) (phi (c' + 1)) (divPow phi (k' + 1) (n - c'))]
        rw [hc_step]
        have hrev : sumNat n (fun c' => (binom n (n - c' - 1) : Int) * divPow phi (k' + 1) (n - c') * phi (c' + 1)) =
            sumNat n (fun t => (binom n t : Int) * divPow phi (k' + 1) (t + 1) * phi (n - t)) := by
          have hcongr : sumNat n (fun c' => (binom n (n - c' - 1) : Int) * divPow phi (k' + 1) (n - c') * phi (c' + 1)) =
              sumNat n (fun c' =>
                (binom n (n - 1 - c') : Int) * divPow phi (k' + 1) ((n - 1 - c') + 1) * phi (n - (n - 1 - c'))) := by
            apply sumNat_congr
            intro c' hc'
            have hs1 : n - c' - 1 = n - 1 - c' := by omega
            have hs2 : n - c' = (n - 1 - c') + 1 := by omega
            have hs3 : c' + 1 = n - (n - 1 - c') := by omega
            rw [hs1, hs2, hs3]
          rw [hcongr]
          exact sumNat_rev n (fun t => (binom n t : Int) * divPow phi (k' + 1) (t + 1) * phi (n - t))
        exact hrev
      have hTerm2 : divPow phi (k' + 2) (n + 1) =
          sumNat n (fun t => (binom n (t + 1) : Int) * divPow phi (k' + 1) (t + 1) * phi (n - t)) := by
        have hdef : divPow phi (k' + 2) (n + 1) =
            sumNat (n + 1) (fun s => (binom n s : Int) * divPow phi (k' + 1) s * phi (n + 1 - s)) := rfl
        rw [hdef, sumNat_succ_start n]
        have h0' : (binom n 0 : Int) * divPow phi (k' + 1) 0 * phi (n + 1 - 0) = 0 := by
          simp only [divPow, Int.mul_zero, int_zero_mul]
        rw [h0', int_zero_add]
        apply sumNat_congr
        intro t _
        have hs : n + 1 - (t + 1) = n - t := by omega
        rw [hs]
      have hL : hurwitzMul (fun j => divPow phi (k' + 1) j) phi (n + 1) =
          sumNat n (fun t => (binom (n + 1) (t + 1) : Int) * divPow phi (k' + 1) (t + 1) * phi (n - t)) := by
        unfold hurwitzMul
        have hdrop : sumNat (n + 2) (fun s => (binom (n + 1) s : Int) * divPow phi (k' + 1) s * phi (n + 1 - s)) =
            sumNat (n + 1) (fun s => (binom (n + 1) s : Int) * divPow phi (k' + 1) s * phi (n + 1 - s)) := by
          have hs : sumNat (n + 2) (fun s => (binom (n + 1) s : Int) * divPow phi (k' + 1) s * phi (n + 1 - s)) =
              sumNat (n + 1) (fun s => (binom (n + 1) s : Int) * divPow phi (k' + 1) s * phi (n + 1 - s)) +
                (binom (n + 1) (n + 1) : Int) * divPow phi (k' + 1) (n + 1) * phi (n + 1 - (n + 1)) := rfl
          rw [hs, Nat.sub_self, h0, Int.mul_zero]
          omega
        rw [hdrop, sumNat_succ_start n]
        have h0' : (binom (n + 1) 0 : Int) * divPow phi (k' + 1) 0 * phi (n + 1 - 0) = 0 := by
          simp only [divPow, Int.mul_zero, int_zero_mul]
        rw [h0', int_zero_add]
        apply sumNat_congr
        intro t _
        have hs : n + 1 - (t + 1) = n - t := by omega
        rw [hs]
      rw [hL, hTerm1, hTerm2, ← sumNat_add]
      apply sumNat_congr
      intro t _
      have hpas : binom (n + 1) (t + 1) = binom n t + binom n (t + 1) := rfl
      rw [hpas, natCast_add, int_add_mul, int_add_mul]

private theorem divPow_one_col (phi : Seq) (h0 : phi 0 = 0) (j : Nat) :
    P_phi phi j 1 = phi j := by
  have h := divPow_hurwitz_step phi h0 0 j
  have h0c : ((0 : Nat) : Int) + 1 = 1 := by omega
  rw [h0c, Int.one_mul] at h
  rw [← h]
  have heq : hurwitzMul (fun r => P_phi phi r 0) phi j =
      hurwitzMul (fun r => if r = 0 then (1 : Int) else 0) phi j := by
    apply hurwitzMul_congr
    · intro r _
      cases r <;> rfl
    · intro _ _; rfl
  rw [heq, hurwitzMul_delta0]

-- ============================================================================
-- Section 5: Matrices, Riordan / [CDP] Equivalence, Uniqueness, Subdiagonal Law
-- ============================================================================

/-- `n × n` integer matrix indexed by `Fin n`. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

/-- Unipotent (lower unitriangular) `n × n` matrix: diagonal = 1, strictly upper = 0. -/
def IsUnipotent (n : Nat) (M : Mat n) : Prop :=
  (∀ (i : Fin n), M i i = 1) ∧
  (∀ (i k : Fin n), i.val < k.val → M i k = 0)

/-- Strictly lower-triangular entries lie in `S`. -/
def SubdiagIn (n : Nat) (S : List Int) (M : Mat n) : Prop :=
  ∀ (i k : Fin n), k.val < i.val → M i k ∈ S

/-- Column `k` of `M` extended as a sequence `Nat → Int` (zero outside `Fin n`). -/
def colSeq (n : Nat) (M : Mat n) (k i : Nat) : Int :=
  if hi : i < n then
    if hk : k < n then M ⟨i, hi⟩ ⟨k, hk⟩ else 0
  else 0

private theorem colSeq_eq (n : Nat) (M : Mat n) {k i : Nat} (hi : i < n) (hk : k < n) :
    colSeq n M k i = M ⟨i, hi⟩ ⟨k, hk⟩ := by
  unfold colSeq
  rw [dite_eq_left hi, dite_eq_left hk]

/-- Riordan/Sheffer approximate substitution matrix (modulo `z^n`):
    `M_{i,k} = ∑_{r ≤ i} C(i,r) P_phi(r, k) g_{i-r}` with `g_0 = 1, phi_0 = 0, phi_1 = 1`. -/
def IsApproxSub (n : Nat) (M : Mat n) : Prop :=
  ∃ (g phi : Seq),
    g 0 = 1 ∧ phi 0 = 0 ∧ phi 1 = 1 ∧
    ∀ (i k : Fin n), M i k = hurwitzMul (fun r => P_phi phi r k.val) g i.val

/-- Definition 4.2 of [CDP] in cleared-denominator Hurwitz-product form:
    `(k + 1) * (c_{k+1} *H c_0) = c_k *H c_1` modulo `z^n`, with `M` unipotent. -/
def IsApproxSubCDP (n : Nat) (M : Mat n) : Prop :=
  IsUnipotent n M ∧
  ∀ (k : Nat), k + 1 < n → ∀ (i : Nat), i < n →
    ((k : Int) + 1) * hurwitzMul (colSeq n M (k + 1)) (colSeq n M 0) i =
      hurwitzMul (colSeq n M k) (colSeq n M 1) i

private theorem riordan_isUnipotent (n : Nat) (M : Mat n) (g phi : Seq)
    (hg0 : g 0 = 1) (hphi1 : phi 1 = 1)
    (hM : ∀ (i k : Fin n), M i k = hurwitzMul (fun r => P_phi phi r k.val) g i.val) :
    IsUnipotent n M := by
  constructor
  · intro i
    rw [hM i i]
    unfold hurwitzMul
    have hsplit : sumNat (i.val + 1) (fun j => (binom i.val j : Int) * P_phi phi j i.val * g (i.val - j)) =
        sumNat i.val (fun j => (binom i.val j : Int) * P_phi phi j i.val * g (i.val - j)) +
          (binom i.val i.val : Int) * P_phi phi i.val i.val * g (i.val - i.val) := rfl
    rw [hsplit]
    have hz : sumNat i.val (fun j => (binom i.val j : Int) * P_phi phi j i.val * g (i.val - j)) = 0 := by
      apply sumNat_zero
      intro j hj
      rw [divPow_lt phi i.val j hj, Int.mul_zero, int_zero_mul]
    rw [hz, binom_self, divPow_diag phi hphi1 i.val, Nat.sub_self, hg0]
    have h1 : ((1 : Nat) : Int) = 1 := by omega
    rw [h1]
    omega
  · intro i k hik
    rw [hM i k]
    unfold hurwitzMul
    apply sumNat_zero
    intro j hj
    dsimp only
    rw [divPow_lt phi k.val j (by omega), Int.mul_zero, int_zero_mul]

theorem isApproxSub_isUnipotent (n : Nat) (M : Mat n) (h : IsApproxSub n M) :
    IsUnipotent n M := by
  rcases h with ⟨g, phi, hg0, _, hphi1, hM⟩
  exact riordan_isUnipotent n M g phi hg0 hphi1 hM

private theorem riordan_cdp_seq (g phi : Seq) (hphi0 : phi 0 = 0) (k i : Nat) :
    ((k : Int) + 1) * hurwitzMul (fun r => hurwitzMul (fun s => P_phi phi s (k + 1)) g r) g i =
      hurwitzMul (fun r => hurwitzMul (fun s => P_phi phi s k) g r) (hurwitzMul phi g) i := by
  have hcongr1 : hurwitzMul (fun r => ((k : Int) + 1) * hurwitzMul (fun s => P_phi phi s (k + 1)) g r) g i =
      ((k : Int) + 1) * hurwitzMul (fun r => hurwitzMul (fun s => P_phi phi s (k + 1)) g r) g i := by
    unfold hurwitzMul
    dsimp only
    rw [← sumNat_mul_left]
    apply sumNat_congr
    intro r _
    rw [← Int.mul_assoc ((k : Int) + 1), int_mul_left_comm ((k : Int) + 1) (binom i r : Int)]
  have hcongr2 : hurwitzMul (fun r => ((k : Int) + 1) * hurwitzMul (fun s => P_phi phi s (k + 1)) g r) g i =
      hurwitzMul (fun r => hurwitzMul (fun s => ((k : Int) + 1) * P_phi phi s (k + 1)) g r) g i := by
    apply hurwitzMul_congr
    · intro r _
      unfold hurwitzMul
      dsimp only
      rw [← sumNat_mul_left]
      apply sumNat_congr
      intro s _
      rw [← Int.mul_assoc ((k : Int) + 1), int_mul_left_comm ((k : Int) + 1) (binom r s : Int)]
    · intro _ _; rfl
  have hcongr3 : hurwitzMul (fun r => hurwitzMul (fun s => ((k : Int) + 1) * P_phi phi s (k + 1)) g r) g i =
      hurwitzMul (fun r => hurwitzMul (hurwitzMul (fun s => P_phi phi s k) phi) g r) g i := by
    apply hurwitzMul_congr
    · intro r _
      apply hurwitzMul_congr
      · intro s _; exact (divPow_hurwitz_step phi hphi0 k s).symm
      · intro _ _; rfl
    · intro _ _; rfl
  rw [← hcongr1, hcongr2, hcongr3]
  have hre1 : hurwitzMul (fun r => hurwitzMul (hurwitzMul (fun s => P_phi phi s k) phi) g r) g i =
      hurwitzMul (hurwitzMul (fun s => P_phi phi s k) phi) (hurwitzMul g g) i :=
    hurwitzMul_assoc _ g g i
  have hre2 : hurwitzMul (hurwitzMul (fun s => P_phi phi s k) phi) (hurwitzMul g g) i =
      hurwitzMul (fun s => P_phi phi s k) (hurwitzMul phi (hurwitzMul g g)) i :=
    hurwitzMul_assoc _ phi _ i
  have hcomm_seq : hurwitzMul phi g = hurwitzMul g phi := by
    funext x
    exact hurwitzMul_comm phi g x
  have hre4 : hurwitzMul (fun s => P_phi phi s k) (hurwitzMul phi (hurwitzMul g g)) i =
      hurwitzMul (fun s => P_phi phi s k) (hurwitzMul g (hurwitzMul phi g)) i := by
    apply hurwitzMul_congr
    · intro _ _; rfl
    · intro r _
      have h1 : hurwitzMul phi (hurwitzMul g g) r = hurwitzMul (hurwitzMul phi g) g r :=
        (hurwitzMul_assoc phi g g r).symm
      have h2 : hurwitzMul (hurwitzMul phi g) g r = hurwitzMul (hurwitzMul g phi) g r := by
        rw [hcomm_seq]
      have h3 : hurwitzMul (hurwitzMul g phi) g r = hurwitzMul g (hurwitzMul phi g) r :=
        hurwitzMul_assoc g phi g r
      exact h1.trans (h2.trans h3)
  have hre5 : hurwitzMul (fun s => P_phi phi s k) (hurwitzMul g (hurwitzMul phi g)) i =
      hurwitzMul (hurwitzMul (fun s => P_phi phi s k) g) (hurwitzMul phi g) i :=
    (hurwitzMul_assoc _ g _ i).symm
  exact hre1.trans (hre2.trans (hre4.trans hre5))

def nthInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthInt xs k

private theorem nthInt_append_lt (xs ys : List Int) (k : Nat) (hk : k < xs.length) :
    nthInt (xs ++ ys) k = nthInt xs k := by
  induction xs generalizing k with
  | nil =>
    simp only [List.length] at hk
    omega
  | cons x xs' ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.cons_append, nthInt]
      simp only [List.length] at hk
      exact ih k' (by omega)

private theorem nthInt_append_eq (xs : List Int) (y : Int) :
    nthInt (xs ++ [y]) xs.length = y := by
  induction xs with
  | nil => rfl
  | cons _ xs' ih =>
    simp only [List.cons_append, List.length, nthInt]
    exact ih

private theorem nthInt_append_eq_of (xs : List Int) (y : Int) (k : Nat) (hk : xs.length = k) :
    nthInt (xs ++ [y]) k = y := by
  subst hk
  exact nthInt_append_eq xs y

private theorem nthInt_append_ge (xs ys : List Int) (k : Nat) (hk : xs.length ≤ k) :
    nthInt (xs ++ ys) k = nthInt ys (k - xs.length) := by
  induction xs generalizing k with
  | nil =>
    simp only [List.nil_append, List.length, Nat.sub_zero]
  | cons _ xs' ih =>
    cases k with
    | zero =>
      simp only [List.length] at hk
      omega
    | succ k' =>
      simp only [List.cons_append, List.length, nthInt]
      simp only [List.length] at hk
      have hsub : k' + 1 - (xs'.length + 1) = k' - xs'.length := by omega
      rw [hsub]
      exact ih k' (by omega)

def phiList (g col1 : Seq) : Nat → List Int
  | 0 => []
  | m + 1 =>
    let prev := phiList g col1 m
    let nextVal :=
      if m = 0 then 0
      else col1 m - sumNat m (fun j => (binom m j : Int) * nthInt prev j * g (m - j))
    prev ++ [nextVal]

private theorem phiList_length (g col1 : Seq) (m : Nat) :
    (phiList g col1 m).length = m := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [phiList, List.length_append, List.length, ih]

private theorem nthInt_phiList_lt (g col1 : Seq) (m i : Nat) (hi : i < m) :
    nthInt (phiList g col1 m) i = nthInt (phiList g col1 (i + 1)) i := by
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases him : i = m'
    · subst him; rfl
    · have hi' : i < m' := by omega
      simp only [phiList]
      rw [nthInt_append_lt _ _ i (by rw [phiList_length]; exact hi')]
      exact ih hi'

/-- Reconstructed integer sequence `phi` satisfying `phi *H g = col1`. -/
def phiSeq (g col1 : Seq) (i : Nat) : Int :=
  nthInt (phiList g col1 (i + 1)) i

private theorem phiSeq_zero (g col1 : Seq) : phiSeq g col1 0 = 0 := by
  unfold phiSeq
  have hdef : phiList g col1 1 = [] ++ [if (0 : Nat) = 0 then (0 : Int) else
      col1 0 - sumNat 0 (fun j => (binom 0 j : Int) * nthInt [] j * g (0 - j))] := rfl
  rw [hdef, List.nil_append]
  change (if (0 : Nat) = 0 then (0 : Int) else _) = 0
  rw [ite_eq_left (rfl : (0 : Nat) = 0)]

private theorem phiSeq_one (g col1 : Seq) (h1 : col1 1 = 1) : phiSeq g col1 1 = 1 := by
  unfold phiSeq
  have hdef : phiList g col1 2 = phiList g col1 1 ++
      [if (1 : Nat) = 0 then (0 : Int) else
        col1 1 - sumNat 1 (fun j => (binom 1 j : Int) * nthInt (phiList g col1 1) j * g (1 - j))] := rfl
  rw [hdef]
  have hne : (1 : Nat) ≠ 0 := by omega
  rw [ite_eq_right hne]
  rw [nthInt_append_eq_of _ _ 1 (phiList_length g col1 1)]
  have h0 : nthInt (phiList g col1 1) 0 = 0 := by
    have hlt := nthInt_phiList_lt g col1 1 0 (by omega)
    rw [hlt]
    exact phiSeq_zero g col1
  simp only [sumNat, h0, Int.mul_zero, int_zero_mul, h1]
  omega

private theorem hurwitzMul_phiSeq (g col1 : Seq) (hg0 : g 0 = 1) (hc0 : col1 0 = 0)
    (i : Nat) : hurwitzMul (phiSeq g col1) g i = col1 i := by
  cases i with
  | zero =>
    unfold hurwitzMul
    simp only [sumNat, binom_zero_right, Nat.sub_zero, phiSeq_zero, hc0]
    rw [Int.mul_zero, int_zero_mul]
    omega
  | succ m =>
    unfold hurwitzMul
    have hsplit : sumNat (m + 2) (fun j => (binom (m + 1) j : Int) * phiSeq g col1 j * g (m + 1 - j)) =
        sumNat (m + 1) (fun j => (binom (m + 1) j : Int) * phiSeq g col1 j * g (m + 1 - j)) +
          (binom (m + 1) (m + 1) : Int) * phiSeq g col1 (m + 1) * g (m + 1 - (m + 1)) := rfl
    rw [hsplit, binom_self, Nat.sub_self, hg0]
    have h1 : ((1 : Nat) : Int) = 1 := by omega
    rw [h1, Int.one_mul, int_mul_one]
    have hval : phiSeq g col1 (m + 1) =
        col1 (m + 1) - sumNat (m + 1) (fun j =>
          (binom (m + 1) j : Int) * phiSeq g col1 j * g (m + 1 - j)) := by
      unfold phiSeq
      have hdef : phiList g col1 (m + 2) = phiList g col1 (m + 1) ++
          [if m + 1 = 0 then (0 : Int) else
            col1 (m + 1) - sumNat (m + 1) (fun j =>
              (binom (m + 1) j : Int) * nthInt (phiList g col1 (m + 1)) j * g (m + 1 - j))] := rfl
      rw [hdef]
      have hne : m + 1 ≠ 0 := by omega
      rw [ite_eq_right hne]
      rw [nthInt_append_eq_of _ _ (m + 1) (phiList_length g col1 (m + 1))]
      have hsum : sumNat (m + 1) (fun j =>
          (binom (m + 1) j : Int) * nthInt (phiList g col1 (m + 1)) j * g (m + 1 - j)) =
          sumNat (m + 1) (fun j =>
            (binom (m + 1) j : Int) * phiSeq g col1 j * g (m + 1 - j)) := by
        apply sumNat_congr
        intro j hj
        rw [nthInt_phiList_lt g col1 (m + 1) j hj]
        rfl
      rw [hsum]
      rfl
    rw [hval]
    omega

private theorem approxSubCDP_eq_riordan (n : Nat) (M : Mat n) (h : IsApproxSubCDP n M) :
    let g := colSeq n M 0
    let phi := phiSeq (colSeq n M 0) (colSeq n M 1)
    ∀ (k i : Nat) (hk : k < n) (hi : i < n),
      M ⟨i, hi⟩ ⟨k, hk⟩ = hurwitzMul (fun r => P_phi phi r k) g i := by
  intro g phi
  rcases h with ⟨hU, hrec⟩
  have hstep : ∀ (k : Nat), k < n → ∀ (i : Nat), i < n →
      colSeq n M k i = hurwitzMul (fun r => P_phi phi r k) g i := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      have hd : hurwitzMul (fun r => P_phi phi r 0) g i =
          hurwitzMul (fun r => if r = 0 then (1 : Int) else 0) g i := by
        apply hurwitzMul_congr
        · intro r _
          cases r <;> rfl
        · intro _ _; rfl
      rw [hd, hurwitzMul_delta0]
    | succ k' ih =>
      intro hk'1 i hi
      by_cases hk0 : k' = 0
      · subst hk0
        have hg0 : g 0 = 1 := by
          change colSeq n M 0 0 = 1
          rw [colSeq_eq n M (by omega) (by omega)]
          exact hU.1 ⟨0, by omega⟩
        have hc0 : colSeq n M 1 0 = 0 := by
          rw [colSeq_eq n M (by omega) (by omega)]
          exact hU.2 ⟨0, by omega⟩ ⟨1, hk'1⟩ (by dsimp only; omega)
        have hphi0 : phi 0 = 0 := phiSeq_zero (colSeq n M 0) (colSeq n M 1)
        have h1col : ∀ (j : Nat), j ≤ i → P_phi phi j 1 = phi j :=
          fun j _ => divPow_one_col phi hphi0 j
        rw [hurwitzMul_congr _ phi g g i h1col (fun _ _ => rfl)]
        exact (hurwitzMul_phiSeq g (colSeq n M 1) hg0 hc0 i).symm
      · have hg0 : g 0 = 1 := by
          change colSeq n M 0 0 = 1
          rw [colSeq_eq n M (by omega) (by omega)]
          exact hU.1 ⟨0, by omega⟩
        have hc0 : colSeq n M 1 0 = 0 := by
          rw [colSeq_eq n M (by omega) (by omega)]
          exact hU.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega)
        have hphi0 : phi 0 = 0 := phiSeq_zero (colSeq n M 0) (colSeq n M 1)
        have hih : ∀ (j : Nat), j < n → colSeq n M k' j = hurwitzMul (fun r => P_phi phi r k') g j :=
          ih (by omega)
        have hcol1_eq : ∀ (j : Nat), j < n → colSeq n M 1 j = hurwitzMul phi g j :=
          fun j _ => (hurwitzMul_phiSeq g (colSeq n M 1) hg0 hc0 j).symm
        have heq_mul : ∀ (j : Nat), j < n →
            ((k' : Int) + 1) * hurwitzMul (colSeq n M (k' + 1)) g j =
              ((k' : Int) + 1) * hurwitzMul (fun r => hurwitzMul (fun s => P_phi phi s (k' + 1)) g r) g j := by
          intro j hj
          have hcdpj := hrec k' hk'1 j hj
          change ((k' : Int) + 1) * hurwitzMul (colSeq n M (k' + 1)) g j =
            hurwitzMul (colSeq n M k') (colSeq n M 1) j at hcdpj
          rw [hcdpj]
          rw [hurwitzMul_congr (colSeq n M k') (fun r => hurwitzMul (fun s => P_phi phi s k') g r)
              (colSeq n M 1) (hurwitzMul phi g) j
              (fun r hr => hih r (by omega))
              (fun r hr => hcol1_eq r (by omega))]
          exact (riordan_cdp_seq g phi hphi0 k' j).symm
        have hcancel1 : ∀ (j : Nat), j < n →
            hurwitzMul (colSeq n M (k' + 1)) g j =
              hurwitzMul (fun r => hurwitzMul (fun s => P_phi phi s (k' + 1)) g r) g j := by
          intro j hj
          have hne : (k' : Int) + 1 ≠ 0 := by omega
          exact int_mul_left_cancel hne (heq_mul j hj)
        exact hurwitzMul_cancel_unit n (colSeq n M (k' + 1))
          (fun r => hurwitzMul (fun s => P_phi phi s (k' + 1)) g r) g hg0 hcancel1 i hi
  intro k i hk hi
  rw [← colSeq_eq n M hi hk]
  exact hstep k hk i hi

/-- Exact equivalence between Riordan/Sheffer approximate substitutions and
    Definition 4.2 of [CDP] (cleared-denominator Hurwitz recurrence). -/
theorem isApproxSub_iff_CDP (n : Nat) (M : Mat n) :
    IsApproxSub n M ↔ IsApproxSubCDP n M := by
  constructor
  · intro h
    rcases h with ⟨g, phi, hg0, hphi0, hphi1, hM⟩
    refine ⟨riordan_isUnipotent n M g phi hg0 hphi1 hM, ?_⟩
    intro k hk i hi
    have hck : ∀ (r : Nat), r ≤ i → colSeq n M k r = hurwitzMul (fun s => P_phi phi s k) g r := by
      intro r hr
      rw [colSeq_eq n M (by omega) (by omega)]
      exact hM ⟨r, by omega⟩ ⟨k, by omega⟩
    have hck1 : ∀ (r : Nat), r ≤ i → colSeq n M (k + 1) r = hurwitzMul (fun s => P_phi phi s (k + 1)) g r := by
      intro r hr
      rw [colSeq_eq n M (by omega) hk]
      exact hM ⟨r, by omega⟩ ⟨k + 1, hk⟩
    have hc0 : ∀ (r : Nat), r ≤ i → colSeq n M 0 r = g r := by
      intro r hr
      rw [colSeq_eq n M (by omega) (by omega), hM ⟨r, by omega⟩ ⟨0, by omega⟩]
      have hd : hurwitzMul (fun s => P_phi phi s 0) g r =
          hurwitzMul (fun s => if s = 0 then (1 : Int) else 0) g r := by
        apply hurwitzMul_congr
        · intro s _; cases s <;> rfl
        · intro _ _; rfl
      rw [hd, hurwitzMul_delta0]
    have hc1 : ∀ (r : Nat), r ≤ i → colSeq n M 1 r = hurwitzMul phi g r := by
      intro r hr
      rw [colSeq_eq n M (by omega) (by omega), hM ⟨r, by omega⟩ ⟨1, by omega⟩]
      apply hurwitzMul_congr
      · intro s _; exact divPow_one_col phi hphi0 s
      · intro _ _; rfl
    rw [hurwitzMul_congr _ (fun r => hurwitzMul (fun s => P_phi phi s (k + 1)) g r)
          _ g i hck1 hc0]
    rw [hurwitzMul_congr _ (fun r => hurwitzMul (fun s => P_phi phi s k) g r)
          _ (hurwitzMul phi g) i hck hc1]
    exact riordan_cdp_seq g phi hphi0 k i
  · intro h
    rcases h with ⟨hU, hrec⟩
    cases n with
    | zero =>
      refine ⟨fun i => if i = 0 then 1 else 0, fun i => if i = 1 then 1 else 0, rfl, rfl, rfl, ?_⟩
      intro i
      exact False.elim (nat_not_lt_zero i.val i.isLt)
    | succ n' =>
      cases n' with
      | zero =>
        refine ⟨fun i => if i = 0 then 1 else 0, fun i => if i = 1 then 1 else 0, rfl, rfl, rfl, ?_⟩
        intro i k
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi0; subst hk0
        rw [hU.1 ⟨0, by omega⟩]
        unfold hurwitzMul
        simp only [sumNat]
        have hb0 : binom 0 0 = 1 := rfl
        have hp0 : P_phi (fun i => if i = 1 then (1 : Int) else 0) 0 0 = 1 := rfl
        have h1 : ((1 : Nat) : Int) = 1 := by omega
        rw [hb0, hp0, h1]
        rfl
      | succ m =>
        let g := colSeq (m + 2) M 0
        let phi := phiSeq (colSeq (m + 2) M 0) (colSeq (m + 2) M 1)
        have hg0 : g 0 = 1 := by
          change colSeq (m + 2) M 0 0 = 1
          rw [colSeq_eq (m + 2) M (by omega) (by omega)]
          exact hU.1 ⟨0, by omega⟩
        have hphi0 : phi 0 = 0 := phiSeq_zero (colSeq (m + 2) M 0) (colSeq (m + 2) M 1)
        have hphi1 : phi 1 = 1 := by
          apply phiSeq_one
          rw [colSeq_eq (m + 2) M (by omega) (by omega)]
          exact hU.1 ⟨1, by omega⟩
        refine ⟨g, phi, hg0, hphi0, hphi1, ?_⟩
        intro i k
        have heq := approxSubCDP_eq_riordan (m + 2) M ⟨hU, hrec⟩ k.val i.val k.isLt i.isLt
        have hi_eq : (⟨i.val, i.isLt⟩ : Fin (m + 2)) = i := Fin.ext rfl
        have hk_eq : (⟨k.val, k.isLt⟩ : Fin (m + 2)) = k := Fin.ext rfl
        rw [hi_eq, hk_eq] at heq
        exact heq

/-- Uniqueness: any two approximate substitution matrices agreeing on columns 0 and 1 are equal. -/
theorem approxSub_unique_of_cols01 (n : Nat) (M₁ M₂ : Mat n)
    (h₁ : IsApproxSub n M₁) (h₂ : IsApproxSub n M₂)
    (hc0 : ∀ (i : Fin n) (h0 : 0 < n), M₁ i ⟨0, h0⟩ = M₂ i ⟨0, h0⟩)
    (hc1 : ∀ (i : Fin n) (h1 : 1 < n), M₁ i ⟨1, h1⟩ = M₂ i ⟨1, h1⟩) :
    M₁ = M₂ := by
  have hcdp1 := (isApproxSub_iff_CDP n M₁).mp h₁
  have hcdp2 := (isApproxSub_iff_CDP n M₂).mp h₂
  have hcol0_eq : colSeq n M₁ 0 = colSeq n M₂ 0 := by
    funext i
    unfold colSeq
    by_cases hi : i < n
    · rw [dite_eq_left hi, dite_eq_left hi]
      have h0 : 0 < n := by omega
      rw [dite_eq_left h0, dite_eq_left h0]
      exact hc0 ⟨i, hi⟩ h0
    · rw [dite_eq_right hi, dite_eq_right hi]
  have hcol1_eq : colSeq n M₁ 1 = colSeq n M₂ 1 := by
    funext i
    unfold colSeq
    by_cases hi : i < n
    · rw [dite_eq_left hi, dite_eq_left hi]
      by_cases h1 : 1 < n
      · rw [dite_eq_left h1, dite_eq_left h1]
        exact hc1 ⟨i, hi⟩ h1
      · rw [dite_eq_right h1, dite_eq_right h1]
    · rw [dite_eq_right hi, dite_eq_right hi]
  funext i k
  have e1 := approxSubCDP_eq_riordan n M₁ hcdp1 k.val i.val k.isLt i.isLt
  have e2 := approxSubCDP_eq_riordan n M₂ hcdp2 k.val i.val k.isLt i.isLt
  have hi_eq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
  have hk_eq : (⟨k.val, k.isLt⟩ : Fin n) = k := Fin.ext rfl
  rw [hi_eq, hk_eq] at e1 e2
  rw [e1, e2, hcol0_eq, hcol1_eq]

/-- **Exact Subdiagonal Formula**:
    For any `n × n` approximate substitution matrix `M` (`n ≥ 3`) and `k + 1 < n`,
    `M_{k+1, k} = (k + 1) M_{1,0} + C(k + 1, 2) (M_{2,1} - 2 M_{1,0})`. -/
theorem subdiag_formula (n : Nat) (M : Mat n) (h : IsApproxSub n M) (hn : 3 ≤ n)
    (k : Nat) (hk : k + 1 < n) :
    M ⟨k + 1, hk⟩ ⟨k, by omega⟩ =
      ((k : Int) + 1) * M ⟨1, by omega⟩ ⟨0, by omega⟩ +
        (binom (k + 1) 2 : Int) * (M ⟨2, by omega⟩ ⟨1, by omega⟩ - 2 * M ⟨1, by omega⟩ ⟨0, by omega⟩) := by
  rcases h with ⟨g, phi, hg0, _, hphi1, hM⟩
  have hsub_gen : ∀ (m : Nat) (hm : m + 1 < n),
      M ⟨m + 1, hm⟩ ⟨m, by omega⟩ =
        ((m : Int) + 1) * g 1 + (binom (m + 1) 2 : Int) * phi 2 := by
    intro m hm
    rw [hM ⟨m + 1, hm⟩ ⟨m, by omega⟩]
    unfold hurwitzMul
    have hsplit1 : sumNat (m + 2) (fun j => (binom (m + 1) j : Int) * P_phi phi j m * g (m + 1 - j)) =
        sumNat (m + 1) (fun j => (binom (m + 1) j : Int) * P_phi phi j m * g (m + 1 - j)) +
          (binom (m + 1) (m + 1) : Int) * P_phi phi (m + 1) m * g (m + 1 - (m + 1)) := rfl
    have hsplit2 : sumNat (m + 1) (fun j => (binom (m + 1) j : Int) * P_phi phi j m * g (m + 1 - j)) =
        sumNat m (fun j => (binom (m + 1) j : Int) * P_phi phi j m * g (m + 1 - j)) +
          (binom (m + 1) m : Int) * P_phi phi m m * g (m + 1 - m) := rfl
    rw [hsplit1, hsplit2]
    have hz : sumNat m (fun j => (binom (m + 1) j : Int) * P_phi phi j m * g (m + 1 - j)) = 0 := by
      apply sumNat_zero
      intro j hj
      rw [divPow_lt phi m j hj, Int.mul_zero, int_zero_mul]
    have hbin_m : binom (m + 1) m = m + 1 := by
      have hsym := binom_symm (m + 1) 1 (by omega)
      have hs : m + 1 - 1 = m := by omega
      rw [hs, binom_one_right] at hsym
      exact hsym
    have hs1 : m + 1 - m = 1 := by omega
    rw [hz, hbin_m, divPow_diag phi hphi1 m, hs1, binom_self, divPow_subdiag phi hphi1 m,
        Nat.sub_self, hg0]
    have h1c : ((1 : Nat) : Int) = 1 := by omega
    rw [natCast_add, h1c, int_mul_one, Int.one_mul, int_mul_one]
    omega
  have hm10 : M ⟨1, by omega⟩ ⟨0, by omega⟩ = g 1 := by
    have h0 := hsub_gen 0 (by omega)
    have hb : binom 1 2 = 0 := by decide
    rw [hb] at h0
    have h0c : ((0 : Nat) : Int) = 0 := by omega
    have h01 : (0 : Int) + 1 = 1 := by omega
    rw [h0c, int_zero_mul, h01, Int.one_mul] at h0
    change M ⟨0 + 1, by omega⟩ ⟨0, by omega⟩ = g 1
    rw [h0]
    omega
  have hm21 : M ⟨2, by omega⟩ ⟨1, by omega⟩ = 2 * g 1 + phi 2 := by
    have h1 := hsub_gen 1 (by omega)
    have hb : binom 2 2 = 1 := by decide
    rw [hb] at h1
    have h1c : ((1 : Nat) : Int) = 1 := by omega
    have h2c : (1 : Int) + 1 = 2 := by omega
    rw [h1c, h2c, Int.one_mul] at h1
    exact h1
  have hphi2 : phi 2 = M ⟨2, by omega⟩ ⟨1, by omega⟩ - 2 * M ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    rw [hm10, hm21]
    omega
  rw [hsub_gen k hk, hphi2, hm10]

/-- Cleared-denominator subdiagonal formula:
    `2 * M_{k+1, k} = (k + 1) * (2 * M_{1,0} + k * (M_{2,1} - 2 * M_{1,0}))`. -/
theorem subdiag_formula_double (n : Nat) (M : Mat n) (h : IsApproxSub n M) (hn : 3 ≤ n)
    (k : Nat) (hk : k + 1 < n) :
    2 * M ⟨k + 1, hk⟩ ⟨k, by omega⟩ =
      ((k : Int) + 1) * (2 * M ⟨1, by omega⟩ ⟨0, by omega⟩ +
        (k : Int) * (M ⟨2, by omega⟩ ⟨1, by omega⟩ - 2 * M ⟨1, by omega⟩ ⟨0, by omega⟩)) := by
  have hf := subdiag_formula n M h hn k hk
  have hbin : 2 * binom (k + 1) 2 = (k + 1) * k := by
    have ht := two_mul_binom_two (k + 1)
    have hs : k + 1 - 1 = k := by omega
    rw [hs] at ht
    exact ht
  have hbin_int : 2 * (binom (k + 1) 2 : Int) = ((k : Int) + 1) * (k : Int) := by
    have h2 : (2 : Int) * (binom (k + 1) 2 : Int) = ((2 * binom (k + 1) 2 : Nat) : Int) := by
      rw [natCast_mul]
      omega
    have h1c : ((1 : Nat) : Int) = 1 := by omega
    rw [h2, hbin, natCast_mul, natCast_add, h1c]
  have ha := congrArg (fun x : Int => 2 * x) hf
  rw [Int.mul_add, ← Int.mul_assoc 2, ← Int.mul_assoc 2, hbin_int] at ha
  rw [Int.mul_comm 2 ((k : Int) + 1), Int.mul_assoc ((k : Int) + 1) 2,
      Int.mul_assoc ((k : Int) + 1) (k : Int)] at ha
  rw [Int.mul_add ((k : Int) + 1)]
  exact ha

-- ============================================================================
-- Section 6: Matrix Enumeration, `validCount`, `Resultat`, and `n = 3`
-- ============================================================================

/-- Triangular number `n * (n - 1) / 2`. -/
def triNum : Nat → Nat
  | 0 => 0
  | n + 1 => triNum n + n

theorem two_mul_triNum (n : Nat) : 2 * triNum n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hdef : triNum (m + 2) = triNum (m + 1) + (m + 1) := rfl
      rw [hdef, Nat.mul_add, ih]
      have hs1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hs2 : m + 1 - 1 = m := by omega
      rw [hs1, hs2, Nat.succ_mul (m + 1) (m + 1), Nat.mul_succ (m + 1) m]
      omega

/-- All lists of length `k` with entries in `S`. -/
def allLists (S : List Int) : Nat → List (List Int)
  | 0 => [[]]
  | k + 1 => flatMapL S (fun x => (allLists S k).map (fun xs => x :: xs))

private theorem mem_allLists_iff (S : List Int) (k : Nat) (xs : List Int) :
    xs ∈ allLists S k ↔ xs.length = k ∧ ∀ (x : Int), x ∈ xs → x ∈ S := by
  induction k generalizing xs with
  | zero =>
    simp only [allLists, List.mem_cons, not_mem_nil']
    constructor
    · intro h
      cases h with
      | inl heq =>
        subst heq
        exact ⟨rfl, fun x hx => False.elim (by simp only [not_mem_nil'] at hx)⟩
      | inr hf => exact False.elim hf
    · intro ⟨hlen, _⟩
      cases xs with
      | nil => exact Or.inl rfl
      | cons _ _ =>
        simp only [List.length] at hlen
        omega
  | succ k' ih =>
    simp only [allLists]
    rw [mem_flatMapL_iff]
    constructor
    · intro ⟨x, hx, hmap⟩
      rcases (mem_map_iff (fun xs' => x :: xs') (allLists S k') xs).mp hmap with ⟨xs', hxs', heq⟩
      subst heq
      rcases (ih xs').mp hxs' with ⟨hlen', hall'⟩
      refine ⟨by simp only [List.length]; omega, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      cases hy with
      | inl hyx => exact hyx ▸ hx
      | inr hyxs => exact hall' y hyxs
    · intro ⟨hlen, hall⟩
      cases xs with
      | nil =>
        simp only [List.length] at hlen
        omega
      | cons x xs' =>
        simp only [List.length] at hlen
        have hx : x ∈ S := hall x (List.Mem.head _)
        have hxs' : xs' ∈ allLists S k' :=
          (ih xs').mpr ⟨by omega, fun y hy => hall y (by simp only [List.mem_cons]; exact Or.inr hy)⟩
        exact ⟨x, hx, (mem_map_iff (fun t => x :: t) (allLists S k') (x :: xs')).mpr ⟨xs', hxs', rfl⟩⟩

private theorem length_allLists (S : List Int) (k : Nat) :
    (allLists S k).length = S.length ^ k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [allLists]
    rw [length_flatMapL_const S _ (allLists S k').length (fun _ _ => length_map' _ (allLists S k'))]
    rw [ih, pow_succ', Nat.mul_comm]

private theorem nodup_allLists (S : List Int) (hS : S.Nodup) (k : Nat) :
    (allLists S k).Nodup := by
  induction k with
  | zero =>
    simp only [allLists]
    exact nodup_cons_of (fun h => (not_mem_nil' _).mp h) nodup_nil'
  | succ k' ih =>
    simp only [allLists]
    refine nodup_flatMapL S _ hS ?_ ?_
    · intro x _
      exact map_nodup (fun xs => x :: xs) (allLists S k') ih
        (fun _ _ _ _ heq => congrArg List.tail heq)
    · intro x₁ x₂ ys _ _ hy₁ hy₂
      rcases (mem_map_iff (fun xs => x₁ :: xs) (allLists S k') ys).mp hy₁ with ⟨xs₁, _, h₁⟩
      rcases (mem_map_iff (fun xs => x₂ :: xs) (allLists S k') ys).mp hy₂ with ⟨xs₂, _, h₂⟩
      have heq : x₁ :: xs₁ = x₂ :: xs₂ := h₁.trans h₂.symm
      exact congrArg (fun l : List Int => match l with | [] => (0 : Int) | h :: _ => h) heq

/-- Extend an `n × n` matrix by adding row `n` with entries from `row` and diagonal `1`. -/
def extendMat (n : Nat) (M : Mat n) (row : List Int) : Mat (n + 1) :=
  fun i k =>
    if hi : i.val < n then
      if hk : k.val < n then M ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0
    else
      if _hk : k.val < n then nthInt row k.val else 1

private theorem extendMat_lt_lt (n : Nat) (M : Mat n) (row : List Int)
    (i k : Fin (n + 1)) (hi : i.val < n) (hk : k.val < n) :
    extendMat n M row i k = M ⟨i.val, hi⟩ ⟨k.val, hk⟩ := by
  unfold extendMat
  rw [dite_eq_left hi, dite_eq_left hk]

private theorem extendMat_lt_eq (n : Nat) (M : Mat n) (row : List Int)
    (i k : Fin (n + 1)) (hi : i.val < n) (hk : k.val = n) :
    extendMat n M row i k = 0 := by
  unfold extendMat
  have hnk : ¬ (k.val < n) := by omega
  rw [dite_eq_left hi, dite_eq_right hnk]

private theorem extendMat_eq_lt (n : Nat) (M : Mat n) (row : List Int)
    (i k : Fin (n + 1)) (hi : i.val = n) (hk : k.val < n) :
    extendMat n M row i k = nthInt row k.val := by
  unfold extendMat
  have hni : ¬ (i.val < n) := by omega
  rw [dite_eq_right hni, dite_eq_left hk]

private theorem extendMat_eq_eq (n : Nat) (M : Mat n) (row : List Int)
    (i k : Fin (n + 1)) (hi : i.val = n) (hk : k.val = n) :
    extendMat n M row i k = 1 := by
  unfold extendMat
  have hni : ¬ (i.val < n) := by omega
  have hnk : ¬ (k.val < n) := by omega
  rw [dite_eq_right hni, dite_eq_right hnk]

def restrictMat (n : Nat) (M : Mat (n + 1)) : Mat n :=
  fun i k => M ⟨i.val, by omega⟩ ⟨k.val, by omega⟩

def extractRowAux (n : Nat) (M : Mat (n + 1)) : Nat → List Int
  | 0 => []
  | m + 1 =>
    extractRowAux n M m ++
      [if hm : m < n then M ⟨n, by omega⟩ ⟨m, by omega⟩ else 0]

private theorem extractRowAux_length (n : Nat) (M : Mat (n + 1)) (m : Nat) :
    (extractRowAux n M m).length = m := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [extractRowAux, List.length_append, List.length, ih]

private theorem nthInt_extractRowAux (n : Nat) (M : Mat (n + 1)) (m k : Nat)
    (hk : k < m) (hkn : k < n) :
    nthInt (extractRowAux n M m) k = M ⟨n, by omega⟩ ⟨k, by omega⟩ := by
  induction m with
  | zero => omega
  | succ m' ih =>
    simp only [extractRowAux]
    by_cases hkm : k = m'
    · subst hkm
      rw [nthInt_append_eq_of _ _ k (extractRowAux_length n M k), dite_eq_left hkn]
    · rw [nthInt_append_lt _ _ k (by rw [extractRowAux_length]; omega)]
      exact ih (by omega)

private theorem mem_extractRowAux_subdiagIn (S : List Int) (n : Nat) (M : Mat (n + 1))
    (hS : SubdiagIn (n + 1) S M) (m : Nat) (hm : m ≤ n) :
    ∀ (x : Int), x ∈ extractRowAux n M m → x ∈ S := by
  induction m with
  | zero =>
    intro x hx
    simp only [extractRowAux, not_mem_nil'] at hx
  | succ m' ih =>
    intro x hx
    simp only [extractRowAux, List.mem_append, List.mem_cons, not_mem_nil'] at hx
    cases hx with
    | inl hl => exact ih (by omega) x hl
    | inr hr =>
      cases hr with
      | inl heq =>
        have hm' : m' < n := by omega
        rw [dite_eq_left hm'] at heq
        subst heq
        exact hS ⟨n, by omega⟩ ⟨m', by omega⟩ (by omega)
      | inr hf => exact False.elim hf

private theorem list_eq_of_nthInt {a b : List Int} (hlen : a.length = b.length)
    (h : ∀ (k : Nat), k < a.length → nthInt a k = nthInt b k) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ =>
      simp only [List.length] at hlen
      omega
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [List.length] at hlen
      omega
    | cons y ys =>
      have h0 : x = y := h 0 (by simp only [List.length]; omega)
      subst h0
      simp only [List.length] at hlen
      have htl : xs = ys := ih (by omega) (fun k hk => h (k + 1) (by simp only [List.length]; omega))
      rw [htl]

private theorem nthInt_mem_of_lt (xs : List Int) (k : Nat) (hk : k < xs.length) :
    nthInt xs k ∈ xs := by
  induction xs generalizing k with
  | nil =>
    simp only [List.length] at hk
    omega
  | cons x xs' ih =>
    cases k with
    | zero =>
      exact List.Mem.head _
    | succ k' =>
      simp only [List.length] at hk
      exact List.Mem.tail _ (ih k' (by omega))

/-- Canonical list of ALL `n × n` unipotent matrices with strictly lower-triangular entries in `S`. -/
def allUnipotent (S : List Int) : (n : Nat) → List (Mat n)
  | 0 => [fun i _ => False.elim (nat_not_lt_zero i.val i.isLt)]
  | n + 1 => flatMapL (allUnipotent S n) (fun M => (allLists S n).map (fun row => extendMat n M row))

private theorem extendMat_isUnipotent (n : Nat) (M : Mat n) (row : List Int)
    (hU : IsUnipotent n M) : IsUnipotent (n + 1) (extendMat n M row) := by
  constructor
  · intro i
    by_cases hi : i.val < n
    · rw [extendMat_lt_lt n M row i i hi hi]
      exact hU.1 ⟨i.val, hi⟩
    · have hieq : i.val = n := by omega
      exact extendMat_eq_eq n M row i i hieq hieq
  · intro i k hik
    by_cases hk : k.val < n
    · have hi : i.val < n := by omega
      rw [extendMat_lt_lt n M row i k hi hk]
      exact hU.2 ⟨i.val, hi⟩ ⟨k.val, hk⟩ hik
    · have hkeq : k.val = n := by omega
      have hi : i.val < n := by omega
      exact extendMat_lt_eq n M row i k hi hkeq

private theorem extendMat_subdiagIn (S : List Int) (n : Nat) (M : Mat n) (row : List Int)
    (hS : SubdiagIn n S M) (hrow : row.length = n ∧ ∀ (x : Int), x ∈ row → x ∈ S) :
    SubdiagIn (n + 1) S (extendMat n M row) := by
  intro i k hki
  by_cases hi : i.val < n
  · have hk : k.val < n := by omega
    rw [extendMat_lt_lt n M row i k hi hk]
    exact hS ⟨i.val, hi⟩ ⟨k.val, hk⟩ hki
  · have hieq : i.val = n := by omega
    have hk : k.val < n := by omega
    rw [extendMat_eq_lt n M row i k hieq hk]
    exact hrow.2 (nthInt row k.val) (nthInt_mem_of_lt row k.val (by omega))

private theorem extendMat_inj (n : Nat) (M₁ M₂ : Mat n) (r₁ r₂ : List Int)
    (hr1 : r₁.length = n) (hr2 : r₂.length = n)
    (heq : extendMat n M₁ r₁ = extendMat n M₂ r₂) :
    M₁ = M₂ ∧ r₁ = r₂ := by
  constructor
  · funext i k
    have hval := congrArg (fun f => f ⟨i.val, by omega⟩ ⟨k.val, by omega⟩) heq
    rw [extendMat_lt_lt n M₁ r₁ ⟨i.val, by omega⟩ ⟨k.val, by omega⟩ i.isLt k.isLt,
        extendMat_lt_lt n M₂ r₂ ⟨i.val, by omega⟩ ⟨k.val, by omega⟩ i.isLt k.isLt] at hval
    exact hval
  · apply list_eq_of_nthInt (hr1.trans hr2.symm)
    intro k hk
    have hkn : k < n := by omega
    have hval := congrArg (fun f => f ⟨n, by omega⟩ ⟨k, by omega⟩) heq
    rw [extendMat_eq_lt n M₁ r₁ ⟨n, by omega⟩ ⟨k, by omega⟩ rfl hkn,
        extendMat_eq_lt n M₂ r₂ ⟨n, by omega⟩ ⟨k, by omega⟩ rfl hkn] at hval
    exact hval

theorem mem_allUnipotent_iff (S : List Int) (n : Nat) (M : Mat n) :
    M ∈ allUnipotent S n ↔ IsUnipotent n M ∧ SubdiagIn n S M := by
  induction n with
  | zero =>
    simp only [allUnipotent, List.mem_cons, not_mem_nil']
    constructor
    · intro h
      cases h with
      | inl _ =>
        refine ⟨⟨fun i => False.elim (nat_not_lt_zero i.val i.isLt),
            fun i => False.elim (nat_not_lt_zero i.val i.isLt)⟩,
          fun i => False.elim (nat_not_lt_zero i.val i.isLt)⟩
      | inr hf => exact False.elim hf
    · intro _
      refine Or.inl ?_
      funext i
      exact False.elim (nat_not_lt_zero i.val i.isLt)
  | succ n' ih =>
    simp only [allUnipotent]
    rw [mem_flatMapL_iff]
    constructor
    · intro ⟨M', hM', hmap⟩
      rcases (mem_map_iff (fun row => extendMat n' M' row) (allLists S n') M).mp hmap with
        ⟨row, hrow, heq⟩
      subst heq
      rcases (ih M').mp hM' with ⟨hU', hS'⟩
      rcases (mem_allLists_iff S n' row).mp hrow with hrow_spec
      exact ⟨extendMat_isUnipotent n' M' row hU', extendMat_subdiagIn S n' M' row hS' hrow_spec⟩
    · intro ⟨hU, hS⟩
      let M' := restrictMat n' M
      let row := extractRowAux n' M n'
      have hU' : IsUnipotent n' M' := by
        constructor
        · intro i; exact hU.1 ⟨i.val, by omega⟩
        · intro i k hik; exact hU.2 ⟨i.val, by omega⟩ ⟨k.val, by omega⟩ hik
      have hS' : SubdiagIn n' S M' := by
        intro i k hki; exact hS ⟨i.val, by omega⟩ ⟨k.val, by omega⟩ hki
      have hM' : M' ∈ allUnipotent S n' := (ih M').mpr ⟨hU', hS'⟩
      have hrow : row ∈ allLists S n' := (mem_allLists_iff S n' row).mpr
        ⟨extractRowAux_length n' M n', mem_extractRowAux_subdiagIn S n' M hS n' (Nat.le_refl n')⟩
      have hext : extendMat n' M' row = M := by
        funext i k
        by_cases hi : i.val < n'
        · by_cases hk : k.val < n'
          · rw [extendMat_lt_lt n' M' row i k hi hk]
            rfl
          · have hkeq : k.val = n' := by omega
            rw [extendMat_lt_eq n' M' row i k hi hkeq]
            exact (hU.2 i k (by omega)).symm
        · have hieq : i.val = n' := by omega
          by_cases hk : k.val < n'
          · rw [extendMat_eq_lt n' M' row i k hieq hk]
            rw [nthInt_extractRowAux n' M n' k.val hk hk]
            have hi_eq : (⟨n', by omega⟩ : Fin (n' + 1)) = i := Fin.ext hieq.symm
            have hk_eq : (⟨k.val, by omega⟩ : Fin (n' + 1)) = k := Fin.ext rfl
            rw [hi_eq, hk_eq]
          · have hkeq : k.val = n' := by omega
            rw [extendMat_eq_eq n' M' row i k hieq hkeq]
            have hik : i = k := Fin.ext (by omega)
            rw [hik, hU.1 k]
      exact ⟨M', hM', (mem_map_iff (fun r => extendMat n' M' r) (allLists S n') M).mpr ⟨row, hrow, hext⟩⟩

theorem nodup_allUnipotent (S : List Int) (hS : S.Nodup) (n : Nat) :
    (allUnipotent S n).Nodup := by
  induction n with
  | zero =>
    simp only [allUnipotent]
    exact nodup_cons_of (fun h => (not_mem_nil' _).mp h) nodup_nil'
  | succ n' ih =>
    simp only [allUnipotent]
    refine nodup_flatMapL (allUnipotent S n') _ ih ?_ ?_
    · intro M' _
      refine map_nodup (fun row => extendMat n' M' row) (allLists S n') (nodup_allLists S hS n') ?_
      intro r₁ r₂ hr₁ hr₂ heq
      have hr1_len := ((mem_allLists_iff S n' r₁).mp hr₁).1
      have hr2_len := ((mem_allLists_iff S n' r₂).mp hr₂).1
      exact (extendMat_inj n' M' M' r₁ r₂ hr1_len hr2_len heq).2
    · intro M₁ M₂ M _ _ hM1 hM2
      rcases (mem_map_iff (fun r => extendMat n' M₁ r) (allLists S n') M).mp hM1 with ⟨r₁, hr₁, heq1⟩
      rcases (mem_map_iff (fun r => extendMat n' M₂ r) (allLists S n') M).mp hM2 with ⟨r₂, hr₂, heq2⟩
      have hr1_len := ((mem_allLists_iff S n' r₁).mp hr₁).1
      have hr2_len := ((mem_allLists_iff S n' r₂).mp hr₂).1
      exact (extendMat_inj n' M₁ M₂ r₁ r₂ hr1_len hr2_len (heq1.trans heq2.symm)).1

theorem length_allUnipotent (S : List Int) (n : Nat) :
    (allUnipotent S n).length = S.length ^ (triNum n) := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [allUnipotent, triNum]
    rw [length_flatMapL_const (allUnipotent S n') _ (allLists S n').length
        (fun _ _ => length_map' _ (allLists S n'))]
    rw [ih, length_allLists, pow_add']

/-- Boolean check for `IsUnipotent n M` and `IsApproxSubCDP n M`. -/
def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m + 1, p => allLt m p && p m

private theorem allLt_eq_true (n : Nat) (p : Nat → Bool) :
    allLt n p = true ↔ ∀ (i : Nat), i < n → p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ m ih =>
    simp only [allLt, bool_and_eq_true]
    constructor
    · intro ⟨h1, h2⟩ i hi
      by_cases him : i = m
      · subst him; exact h2
      · exact (ih.mp h1) i (by omega)
    · intro h
      exact ⟨ih.mpr (fun i hi => h i (by omega)), h m (by omega)⟩

def isUnipotentB (n : Nat) (M : Mat n) : Bool :=
  allLt n (fun i =>
    allLt n (fun k =>
      if hi : i < n then
        if hk : k < n then
          if i = k then (if M ⟨i, hi⟩ ⟨k, hk⟩ = 1 then true else false)
          else if i < k then (if M ⟨i, hi⟩ ⟨k, hk⟩ = 0 then true else false)
          else true
        else true
      else true))

private theorem isUnipotentB_eq_true (n : Nat) (M : Mat n) :
    isUnipotentB n M = true ↔ IsUnipotent n M := by
  unfold isUnipotentB
  rw [allLt_eq_true]
  constructor
  · intro h
    constructor
    · intro i
      have hi := (allLt_eq_true n _).mp (h i.val i.isLt) i.val i.isLt
      rw [dite_eq_left i.isLt, dite_eq_left i.isLt, ite_eq_left (rfl : i.val = i.val),
          ite_bool_eq_true] at hi
      have hidx : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
      rw [hidx] at hi
      exact hi
    · intro i k hik
      have hk := (allLt_eq_true n _).mp (h i.val i.isLt) k.val k.isLt
      have hne : i.val ≠ k.val := by omega
      rw [dite_eq_left i.isLt, dite_eq_left k.isLt, ite_eq_right hne, ite_eq_left hik,
          ite_bool_eq_true] at hk
      exact hk
  · intro hU i hi
    rw [allLt_eq_true]
    intro k hk
    rw [dite_eq_left hi, dite_eq_left hk]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left (rfl : i = i), ite_bool_eq_true]
      exact hU.1 ⟨i, hi⟩
    · rw [ite_eq_right hik]
      by_cases hlt : i < k
      · rw [ite_eq_left hlt, ite_bool_eq_true]
        exact hU.2 ⟨i, hi⟩ ⟨k, hk⟩ hlt
      · rw [ite_eq_right hlt]

def isApproxSubCheck (n : Nat) (M : Mat n) : Bool :=
  isUnipotentB n M &&
    allLt (n - 1) (fun k =>
      allLt n (fun i =>
        if ((k : Int) + 1) * hurwitzMul (colSeq n M (k + 1)) (colSeq n M 0) i =
           hurwitzMul (colSeq n M k) (colSeq n M 1) i
        then true else false))

theorem isApproxSubCheck_eq_true_iff (n : Nat) (M : Mat n) :
    isApproxSubCheck n M = true ↔ IsApproxSub n M := by
  rw [isApproxSub_iff_CDP]
  unfold isApproxSubCheck
  rw [bool_and_eq_true, isUnipotentB_eq_true, allLt_eq_true]
  constructor
  · intro ⟨hU, hrec⟩
    refine ⟨hU, ?_⟩
    intro k hk i hi
    have h' := (allLt_eq_true n _).mp (hrec k (by omega)) i hi
    rw [ite_bool_eq_true] at h'
    exact h'
  · intro ⟨hU, hrec⟩
    refine ⟨hU, ?_⟩
    intro k hk
    rw [allLt_eq_true]
    intro i hi
    rw [ite_bool_eq_true]
    exact hrec k (by omega) i hi

/-- Exact list and cardinality of valid approximate substitution matrices over `S`. -/
def validMatrices (S : List Int) (n : Nat) : List (Mat n) :=
  filterB (isApproxSubCheck n) (allUnipotent S n)

def validCount (S : List Int) (n : Nat) : Nat :=
  (validMatrices S n).length

theorem mem_validMatrices_iff (S : List Int) (n : Nat) (M : Mat n) :
    M ∈ validMatrices S n ↔ IsUnipotent n M ∧ SubdiagIn n S M ∧ IsApproxSub n M := by
  unfold validMatrices
  rw [mem_filterB_iff, mem_allUnipotent_iff, isApproxSubCheck_eq_true_iff]
  constructor
  · intro ⟨⟨hU, hS⟩, hA⟩; exact ⟨hU, hS, hA⟩
  · intro ⟨hU, hS, hA⟩; exact ⟨⟨hU, hS⟩, hA⟩

theorem nodup_validMatrices (S : List Int) (hS : S.Nodup) (n : Nat) :
    (validMatrices S n).Nodup :=
  filterB_nodup (isApproxSubCheck n) (allUnipotent S n) (nodup_allUnipotent S hS n)

/-- Extract a vertical slice `[M (start, col), ..., M (start + len - 1, col)]`. -/
def colSlice (n : Nat) (M : Mat n) (col start : Nat) : Nat → List Int
  | 0 => []
  | len + 1 =>
    colSlice n M col start len ++
      [if h1 : start + len < n then
         if h2 : col < n then M ⟨start + len, h1⟩ ⟨col, h2⟩
         else 0
       else 0]

private theorem colSlice_length (n : Nat) (M : Mat n) (col start len : Nat) :
    (colSlice n M col start len).length = len := by
  induction len with
  | zero => rfl
  | succ len' ih =>
    simp only [colSlice, List.length_append, List.length, ih]

private theorem nthInt_colSlice (n : Nat) (M : Mat n) (col start len j : Nat)
    (hj : j < len) (h1 : start + j < n) (h2 : col < n) :
    nthInt (colSlice n M col start len) j = M ⟨start + j, h1⟩ ⟨col, h2⟩ := by
  induction len with
  | zero => omega
  | succ len' ih =>
    simp only [colSlice]
    by_cases hjl : j = len'
    · subst hjl
      rw [nthInt_append_eq_of _ _ j (colSlice_length n M col start j), dite_eq_left h1, dite_eq_left h2]
    · rw [nthInt_append_lt _ _ j (by rw [colSlice_length]; omega)]
      exact ih (by omega)

private theorem mem_colSlice_subdiagIn (S : List Int) (n : Nat) (M : Mat n)
    (hS : SubdiagIn n S M) (col start len : Nat)
    (hcol : col < start) (hend : start + len ≤ n) :
    ∀ (x : Int), x ∈ colSlice n M col start len → x ∈ S := by
  induction len with
  | zero =>
    intro x hx
    simp only [colSlice, not_mem_nil'] at hx
  | succ len' ih =>
    intro x hx
    simp only [colSlice, List.mem_append, List.mem_cons, not_mem_nil'] at hx
    cases hx with
    | inl hl => exact ih (by omega) x hl
    | inr hr =>
      cases hr with
      | inl heq =>
        have h1 : start + len' < n := by omega
        have h2 : col < n := by omega
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        subst heq
        exact hS ⟨start + len', h1⟩ ⟨col, h2⟩ (by dsimp only; omega)
      | inr hf => exact False.elim hf

private theorem colSlice_ext_eq (n : Nat) (M₁ M₂ : Mat n) (col start len : Nat)
    (hcol : col < n) (hend : start + len ≤ n)
    (h : colSlice n M₁ col start len = colSlice n M₂ col start len) :
    ∀ (i : Nat), start ≤ i → i < start + len → ∀ (hi : i < n),
      M₁ ⟨i, hi⟩ ⟨col, hcol⟩ = M₂ ⟨i, hi⟩ ⟨col, hcol⟩ := by
  intro i hsi hil hi
  have hj : i - start < len := by omega
  have hsj : start + (i - start) = i := by omega
  have hn1 := nthInt_colSlice n M₁ col start len (i - start) hj (by omega) hcol
  have hn2 := nthInt_colSlice n M₂ col start len (i - start) hj (by omega) hcol
  have hval : nthInt (colSlice n M₁ col start len) (i - start) =
      nthInt (colSlice n M₂ col start len) (i - start) := congrArg (fun l => nthInt l (i - start)) h
  rw [hn1, hn2] at hval
  have hfin : (⟨start + (i - start), by omega⟩ : Fin n) = ⟨i, hi⟩ := Fin.ext hsj
  rw [hfin] at hval
  exact hval

/-- Subdiagonal entries of columns 0 and 1 concatenated (`length = 2n - 3` for `n ≥ 2`). -/
def cols01List (n : Nat) (M : Mat n) : List Int :=
  colSlice n M 0 1 (n - 1) ++ colSlice n M 1 2 (n - 2)

private theorem cols01List_inj (n : Nat) (hn : 2 ≤ n) (M₁ M₂ : Mat n)
    (h₁ : IsApproxSub n M₁) (h₂ : IsApproxSub n M₂)
    (heq : cols01List n M₁ = cols01List n M₂) : M₁ = M₂ := by
  unfold cols01List at heq
  have hlen : (colSlice n M₁ 0 1 (n - 1)).length = (colSlice n M₂ 0 1 (n - 1)).length := by
    rw [colSlice_length, colSlice_length]
  have hsplit := append_eq_append_of_length_eq hlen heq
  have hU1 := isApproxSub_isUnipotent n M₁ h₁
  have hU2 := isApproxSub_isUnipotent n M₂ h₂
  have hc0 : ∀ (i : Fin n) (h0 : 0 < n), M₁ i ⟨0, h0⟩ = M₂ i ⟨0, h0⟩ := by
    intro i h0
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, h0⟩ := Fin.ext hi0
      rw [hi_eq, hU1.1 ⟨0, h0⟩, hU2.1 ⟨0, h0⟩]
    · have hsub := colSlice_ext_eq n M₁ M₂ 0 1 (n - 1) h0 (by omega) hsplit.1 i.val (by omega) (by omega) i.isLt
      have hi_eq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
      rw [hi_eq] at hsub
      exact hsub
  have hc1 : ∀ (i : Fin n) (h1 : 1 < n), M₁ i ⟨1, h1⟩ = M₂ i ⟨1, h1⟩ := by
    intro i h1
    by_cases hi0 : i.val = 0
    · have hi_lt : i.val < 1 := by omega
      rw [hU1.2 i ⟨1, h1⟩ hi_lt, hU2.2 i ⟨1, h1⟩ hi_lt]
    · by_cases hi1 : i.val = 1
      · have hi_eq : i = ⟨1, h1⟩ := Fin.ext hi1
        rw [hi_eq, hU1.1 ⟨1, h1⟩, hU2.1 ⟨1, h1⟩]
      · have hsub := colSlice_ext_eq n M₁ M₂ 1 2 (n - 2) h1 (by omega) hsplit.2 i.val (by omega) (by omega) i.isLt
        have hi_eq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
        rw [hi_eq] at hsub
        exact hsub
  exact approxSub_unique_of_cols01 n M₁ M₂ h₁ h₂ hc0 hc1

/-- **Paper's `Resultat` (Section 4, lines 441–461)**:
    For every finite range `S : List Int` (`S.Nodup`, `r = S.length`) and every `n : Nat`,
    `validCount S n ≤ r ^ (2 * n - 3)`. -/
theorem resultat_bound (S : List Int) (hS : S.Nodup) (n : Nat) :
    validCount S n ≤ S.length ^ (2 * n - 3) := by
  by_cases hn2 : n < 2
  · have htri : triNum n = 0 := by
      cases n with
      | zero => rfl
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; rfl
    have hpow : 2 * n - 3 = 0 := by omega
    rw [hpow, pow_zero']
    have hle1 : validCount S n ≤ (allUnipotent S n).length := filterB_length_le _ _
    rw [length_allUnipotent, htri, pow_zero'] at hle1
    exact hle1
  · have hn : 2 ≤ n := by omega
    let mapped := (validMatrices S n).map (cols01List n)
    have hnd : mapped.Nodup := by
      refine map_nodup (cols01List n) (validMatrices S n) (nodup_validMatrices S hS n) ?_
      intro M₁ M₂ hM₁ hM₂ heq
      have hA1 := ((mem_validMatrices_iff S n M₁).mp hM₁).2.2
      have hA2 := ((mem_validMatrices_iff S n M₂).mp hM₂).2.2
      exact cols01List_inj n hn M₁ M₂ hA1 hA2 heq
    have hsub : ∀ (xs : List Int), xs ∈ mapped → xs ∈ allLists S (2 * n - 3) := by
      intro xs hxs
      rcases (mem_map_iff (cols01List n) (validMatrices S n) xs).mp hxs with ⟨M, hM, heq⟩
      subst heq
      have hSub := ((mem_validMatrices_iff S n M).mp hM).2.1
      refine (mem_allLists_iff S (2 * n - 3) (cols01List n M)).mpr ⟨?_, ?_⟩
      · unfold cols01List
        rw [List.length_append, colSlice_length, colSlice_length]
        omega
      · intro x hx
        unfold cols01List at hx
        simp only [List.mem_append] at hx
        cases hx with
        | inl hx0 => exact mem_colSlice_subdiagIn S n M hSub 0 1 (n - 1) (by omega) (by omega) x hx0
        | inr hx1 => exact mem_colSlice_subdiagIn S n M hSub 1 2 (n - 2) (by omega) (by omega) x hx1
    have hle := nodup_length_le_of_subset mapped (allLists S (2 * n - 3)) hnd hsub
    have hlen_m : mapped.length = validCount S n := length_map' (cols01List n) (validMatrices S n)
    rw [hlen_m, length_allLists] at hle
    exact hle

/-- Cross-multiplied probability form of `Resultat`:
    `validCount S n * r^(n(n-1)/2) ≤ r^(2n - 3) * totalCount S n`. -/
theorem resultat_prob_bound (S : List Int) (hS : S.Nodup) (n : Nat) :
    validCount S n * S.length ^ (triNum n) ≤ S.length ^ (2 * n - 3) * (allUnipotent S n).length := by
  rw [length_allUnipotent]
  exact nat_mul_le_mul_right _ _ (S.length ^ (triNum n)) (resultat_bound S hS n)

/-- Every `3 × 3` unipotent matrix is an approximate substitution matrix (`p_3 = 1`). -/
theorem validCount_three (S : List Int) :
    validCount S 3 = S.length ^ 3 := by
  have hall : ∀ (M : Mat 3), M ∈ allUnipotent S 3 → isApproxSubCheck 3 M = true := by
    intro M hM
    have hU : IsUnipotent 3 M := ((mem_allUnipotent_iff S 3 M).mp hM).1
    rw [isApproxSubCheck_eq_true_iff]
    let g : Seq := fun i =>
      if i = 0 then 1
      else if i = 1 then M ⟨1, by omega⟩ ⟨0, by omega⟩
      else if i = 2 then M ⟨2, by omega⟩ ⟨0, by omega⟩
      else 0
    let phi : Seq := fun i =>
      if i = 0 then 0
      else if i = 1 then 1
      else if i = 2 then M ⟨2, by omega⟩ ⟨1, by omega⟩ - 2 * M ⟨1, by omega⟩ ⟨0, by omega⟩
      else 0
    refine ⟨g, phi, rfl, rfl, rfl, ?_⟩
    intro i k
    rcases i with ⟨i, hi⟩
    rcases k with ⟨k, hk⟩
    have hm00 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := hU.1 ⟨0, by omega⟩
    have hm11 : M ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := hU.1 ⟨1, by omega⟩
    have hm22 : M ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := hU.1 ⟨2, by omega⟩
    have hm01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := hU.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega)
    have hm02 : M ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := hU.2 ⟨0, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega)
    have hm12 : M ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 := hU.2 ⟨1, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega)
    have hP00 : P_phi phi 0 0 = 1 := rfl
    have hP10 : P_phi phi 1 0 = 0 := rfl
    have hP20 : P_phi phi 2 0 = 0 := rfl
    have hP01 : P_phi phi 0 1 = 0 := rfl
    have hP11 : P_phi phi 1 1 = 1 := by
      have hh := divPow_one_col phi rfl 1
      rw [hh]
      rfl
    have hP21 : P_phi phi 2 1 = M ⟨2, by omega⟩ ⟨1, by omega⟩ - 2 * M ⟨1, by omega⟩ ⟨0, by omega⟩ := by
      have hh := divPow_one_col phi rfl 2
      rw [hh]
      rfl
    have hP02 : P_phi phi 0 2 = 0 := rfl
    have hP12 : P_phi phi 1 2 = 0 := divPow_lt phi 2 1 (by decide)
    have hP22 : P_phi phi 2 2 = 1 := divPow_diag phi rfl 2
    have hb00 : binom 0 0 = 1 := rfl
    have hb10 : binom 1 0 = 1 := rfl
    have hb11 : binom 1 1 = 1 := rfl
    have hb20 : binom 2 0 = 1 := rfl
    have hb21 : binom 2 1 = 2 := rfl
    have hb22 : binom 2 2 = 1 := rfl
    have hg0 : g 0 = 1 := rfl
    have hg1 : g 1 = M ⟨1, by omega⟩ ⟨0, by omega⟩ := rfl
    have hg2 : g 2 = M ⟨2, by omega⟩ ⟨0, by omega⟩ := rfl
    have h1c : ((1 : Nat) : Int) = 1 := by omega
    have h2c : ((2 : Nat) : Int) = 2 := by omega
    cases i with
    | zero =>
      cases k with
      | zero =>
        rw [hm00]
        unfold hurwitzMul
        simp only [sumNat, hb00, hP00, hg0]
        rw [h1c]
        omega
      | succ k1 =>
        cases k1 with
        | zero =>
          rw [hm01]
          unfold hurwitzMul
          simp only [sumNat, hb00, hP01]
          rw [Int.mul_zero, int_zero_mul]
          omega
        | succ k2 =>
          cases k2 with
          | zero =>
            rw [hm02]
            unfold hurwitzMul
            simp only [sumNat, hb00, hP02]
            rw [Int.mul_zero, int_zero_mul]
            omega
          | succ _ => omega
    | succ i1 =>
      cases i1 with
      | zero =>
        cases k with
        | zero =>
          change M ⟨1, by omega⟩ ⟨0, by omega⟩ = _
          unfold hurwitzMul
          simp only [sumNat, hb10, hb11, hP00, hP10, hg1]
          rw [h1c, Int.mul_zero, int_zero_mul]
          omega
        | succ k1 =>
          cases k1 with
          | zero =>
            rw [hm11]
            unfold hurwitzMul
            simp only [sumNat, hb10, hb11, hP01, hP11, hg0]
            rw [h1c, Int.mul_zero, int_zero_mul]
            omega
          | succ k2 =>
            cases k2 with
            | zero =>
              rw [hm12]
              unfold hurwitzMul
              simp only [sumNat, hb10, hb11, hP02, hP12]
              rw [Int.mul_zero, int_zero_mul]
              omega
            | succ _ => omega
      | succ i2 =>
        cases i2 with
        | zero =>
          cases k with
          | zero =>
            change M ⟨2, by omega⟩ ⟨0, by omega⟩ = _
            unfold hurwitzMul
            simp only [sumNat, hb20, hb21, hb22, hP00, hP10, hP20, hg2]
            rw [h1c, Int.mul_zero, int_zero_mul]
            omega
          | succ k1 =>
            cases k1 with
            | zero =>
              change M ⟨2, by omega⟩ ⟨1, by omega⟩ = _
              unfold hurwitzMul
              simp only [sumNat, hb20, hb21, hb22, hP01, hP11, hP21, hg1, hg0]
              rw [h1c, h2c, Int.mul_zero, int_zero_mul]
              omega
            | succ k2 =>
              cases k2 with
              | zero =>
                rw [hm22]
                unfold hurwitzMul
                simp only [sumNat, hb20, hb21, hb22, hP02, hP12, hP22, hg0]
                rw [h1c, Int.mul_zero, int_zero_mul]
                omega
              | succ _ => omega
        | succ _ => omega
  unfold validCount validMatrices
  rw [filterB_eq_self_of_forall _ _ hall, length_allUnipotent]
  rfl

-- ============================================================================
-- Section 7: Refutation Part (A) — Exact Vanishing on `[1..r]` for `n ≥ r + 3`
-- ============================================================================

/-- The integer interval `[1, 2, ..., r]` (in `List Int`). -/
def range1 : Nat → List Int
  | 0 => []
  | r + 1 => range1 r ++ [(r : Int) + 1]

theorem mem_range1_iff (r : Nat) (x : Int) :
    x ∈ range1 r ↔ 1 ≤ x ∧ x ≤ (r : Int) := by
  induction r with
  | zero =>
    simp only [range1, not_mem_nil']
    constructor
    · intro h; exact False.elim h
    · intro ⟨h1, h2⟩; omega
  | succ r' ih =>
    simp only [range1, List.mem_append, List.mem_cons, not_mem_nil']
    constructor
    · intro h
      cases h with
      | inl hl =>
        have h' := (ih).mp hl
        omega
      | inr hr =>
        cases hr with
        | inl heq => omega
        | inr hf => exact False.elim hf
    · intro ⟨h1, h2⟩
      by_cases hxr : x = (r' : Int) + 1
      · exact Or.inr (Or.inl hxr)
      · exact Or.inl ((ih).mpr ⟨h1, by omega⟩)

theorem length_range1 (r : Nat) : (range1 r).length = r := by
  induction r with
  | zero => rfl
  | succ r' ih =>
    simp only [range1, List.length_append, List.length, ih]

theorem nodup_range1 (r : Nat) : (range1 r).Nodup := by
  induction r with
  | zero => exact nodup_nil'
  | succ r' ih =>
    simp only [range1]
    refine nodup_append ih (nodup_cons_of (fun h => (not_mem_nil' _).mp h) nodup_nil') ?_
    intro x hx hmem
    simp only [List.mem_cons, not_mem_nil'] at hmem
    have hle := ((mem_range1_iff r' x).mp hx).2
    cases hmem with
    | inl heq => omega
    | inr hf => exact hf

private theorem no_approxSub_range1 (r n : Nat) (hr : 1 ≤ r) (hn : r + 3 ≤ n)
    (M : Mat n) (hS : SubdiagIn n (range1 r) M) (hA : IsApproxSub n M) : False := by
  have hn3 : 3 ≤ n := by omega
  let a := M ⟨1, by omega⟩ ⟨0, by omega⟩
  let b := M ⟨2, by omega⟩ ⟨1, by omega⟩
  let d := b - 2 * a
  have ha : 1 ≤ a ∧ a ≤ (r : Int) := (mem_range1_iff r a).mp (hS ⟨1, by omega⟩ ⟨0, by omega⟩ (by dsimp only; omega))
  have hb : 1 ≤ b ∧ b ≤ (r : Int) := (mem_range1_iff r b).mp (hS ⟨2, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega))
  by_cases hd : 0 ≤ d
  · have hf := subdiag_formula_double n M hA hn3 r (by omega)
    have hr_mem : 1 ≤ M ⟨r + 1, by omega⟩ ⟨r, by omega⟩ ∧
        M ⟨r + 1, by omega⟩ ⟨r, by omega⟩ ≤ (r : Int) :=
      (mem_range1_iff r _).mp (hS ⟨r + 1, by omega⟩ ⟨r, by omega⟩ (by dsimp only; omega))
    have hprod_nonneg : 0 ≤ (r : Int) * d := int_mul_nonneg (by omega) hd
    have hinner : 2 ≤ 2 * a + (r : Int) * d := by omega
    have hr_pos : 0 ≤ (r : Int) + 1 := by omega
    have hmul := int_mul_le_mul_of_nonneg_left hr_pos hinner
    have hr2 : ((r : Int) + 1) * 2 = 2 * (r : Int) + 2 := by
      rw [int_add_mul]
      omega
    rw [hr2] at hmul
    change 2 * M ⟨r + 1, by omega⟩ ⟨r, by omega⟩ = ((r : Int) + 1) * (2 * a + (r : Int) * d) at hf
    omega
  · have hd_neg : d ≤ -1 := by omega
    have hf := subdiag_formula_double n M hA hn3 (r + 1) (by omega)
    have hr_mem : 1 ≤ M ⟨r + 2, by omega⟩ ⟨r + 1, by omega⟩ ∧
        M ⟨r + 2, by omega⟩ ⟨r + 1, by omega⟩ ≤ (r : Int) :=
      (mem_range1_iff r _).mp (hS ⟨r + 2, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp only; omega))
    have h_a_bound : 2 * a ≤ (r : Int) - d := by omega
    have hr_nonneg : 0 ≤ (r : Int) := by omega
    have hd1 : d + 1 ≤ 0 := by omega
    have hprod_nonpos : (r : Int) * (d + 1) ≤ 0 := by
      have hp := int_mul_nonneg hr_nonneg (by omega : 0 ≤ -(d + 1))
      rw [int_mul_neg] at hp
      omega
    rw [Int.mul_add, int_mul_one] at hprod_nonpos
    have hmul_expand : ((r + 1 : Nat) : Int) * d = (r : Int) * d + d := by
      have hs : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [hs, int_add_mul, Int.one_mul]
    have hinner : 2 * a + ((r + 1 : Nat) : Int) * d ≤ 0 := by
      rw [hmul_expand]
      omega
    have hmul := int_mul_le_mul_of_nonneg_left (by omega : 0 ≤ ((r + 1 : Nat) : Int) + 1) hinner
    rw [Int.mul_zero] at hmul
    change 2 * M ⟨r + 2, by omega⟩ ⟨r + 1, by omega⟩ =
      (((r + 1 : Nat) : Int) + 1) * (2 * a + ((r + 1 : Nat) : Int) * d) at hf
    omega

/-- **Refutation Part (A) — Exact Vanishing on `[1..r]`**:
    For every `r ≥ 1` and `n ≥ r + 3`, `validCount (range1 r) n = 0` (`p_n = 0`),
    refuting `p_n ~ r^(2n-3) / r^(n(n-1)/2) > 0`. -/
theorem refutation_exact_vanishing (r n : Nat) (hr : 1 ≤ r) (hn : r + 3 ≤ n) :
    validCount (range1 r) n = 0 := by
  unfold validCount validMatrices
  have hnil : filterB (fun M => isApproxSubCheck n M) (allUnipotent (range1 r) n) = [] := by
    apply filterB_eq_nil_of_forall_false
    intro M hM hchk
    have hmem := (mem_allUnipotent_iff (range1 r) n M).mp hM
    have hA := (isApproxSubCheck_eq_true_iff n M).mp hchk
    exact no_approxSub_range1 r n hr hn M hmem.2 hA
  rw [hnil]
  rfl

private def witnessG5 : Seq := fun i =>
  if i = 0 then 1 else if i = 1 then 2 else if i ≤ 4 then 1 else 0

private def witnessPhi5 : Seq := fun i =>
  if i = 0 then 0
  else if i = 1 then 1
  else if i = 2 then -1
  else if i = 3 then 4
  else if i = 4 then -29
  else 0

private def witnessM5 : Mat 5 := fun i k =>
  hurwitzMul (fun r => P_phi witnessPhi5 r k.val) witnessG5 i.val

/-- Sharpness witness for `n ≥ r + 3`: at `r = 3, n = 5 = r + 2`, `0 < validCount (range1 3) 5`. -/
theorem validCount_r3_n5_pos : 0 < validCount (range1 3) 5 := by
  have hA : IsApproxSub 5 witnessM5 := ⟨witnessG5, witnessPhi5, rfl, rfl, rfl, fun _ _ => rfl⟩
  have hU : IsUnipotent 5 witnessM5 := isApproxSub_isUnipotent 5 witnessM5 hA
  have hchk : allLt 5 (fun i => allLt 5 (fun k =>
    if hki : k < i then
      if hi : i < 5 then
        if hk : k < 5 then
          if 1 ≤ witnessM5 ⟨i, hi⟩ ⟨k, hk⟩ ∧ witnessM5 ⟨i, hi⟩ ⟨k, hk⟩ ≤ 3 then true else false
        else true
      else true
    else true)) = true := rfl
  have hS : SubdiagIn 5 (range1 3) witnessM5 := by
    intro i k hki
    rw [mem_range1_iff]
    have h1 := (allLt_eq_true 5 _).mp hchk i.val i.isLt
    have h2 := (allLt_eq_true 5 _).mp h1 k.val k.isLt
    rw [dite_eq_left hki, dite_eq_left i.isLt, dite_eq_left k.isLt, ite_bool_eq_true] at h2
    exact h2
  have hmem : witnessM5 ∈ validMatrices (range1 3) 5 :=
    (mem_validMatrices_iff (range1 3) 5 witnessM5).mpr ⟨hU, hS, hA⟩
  cases hv : validMatrices (range1 3) 5 with
  | nil =>
    rw [hv] at hmem
    simp only [not_mem_nil'] at hmem
  | cons _ _ =>
    unfold validCount
    rw [hv]
    simp only [List.length]
    omega

-- ============================================================================
-- Section 8: Refutation Part (B) — Uniform Bound `(n - 2) * validCount ≤ 2 r^(2n - 3)`
-- ============================================================================

private def listMin : Int → List Int → Int
  | cur, [] => cur
  | cur, x :: xs => listMin (if x < cur then x else cur) xs

private def listMax : Int → List Int → Int
  | cur, [] => cur
  | cur, x :: xs => listMax (if cur < x then x else cur) xs

private theorem listMin_mem (cur : Int) (xs : List Int) :
    listMin cur xs = cur ∨ listMin cur xs ∈ xs := by
  induction xs generalizing cur with
  | nil => exact Or.inl rfl
  | cons x xs' ih =>
    simp only [listMin]
    by_cases h : x < cur
    · rw [ite_eq_left h]
      cases ih x with
      | inl heq => exact Or.inr (by simp only [List.mem_cons]; exact Or.inl heq)
      | inr hm => exact Or.inr (by simp only [List.mem_cons]; exact Or.inr hm)
    · rw [ite_eq_right h]
      cases ih cur with
      | inl heq => exact Or.inl heq
      | inr hm => exact Or.inr (by simp only [List.mem_cons]; exact Or.inr hm)

private theorem listMin_le (cur : Int) (xs : List Int) :
    listMin cur xs ≤ cur ∧ ∀ (x : Int), x ∈ xs → listMin cur xs ≤ x := by
  induction xs generalizing cur with
  | nil =>
    exact ⟨int_le_refl cur, fun _ hx => False.elim (by simp only [not_mem_nil'] at hx)⟩
  | cons x xs' ih =>
    simp only [listMin]
    by_cases h : x < cur
    · rw [ite_eq_left h]
      have hrec := ih x
      refine ⟨by omega, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      cases hy with
      | inl heq => subst heq; exact hrec.1
      | inr htl => exact hrec.2 y htl
    · rw [ite_eq_right h]
      have hrec := ih cur
      refine ⟨hrec.1, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      cases hy with
      | inl heq => subst heq; omega
      | inr htl => exact hrec.2 y htl

private theorem listMax_mem (cur : Int) (xs : List Int) :
    listMax cur xs = cur ∨ listMax cur xs ∈ xs := by
  induction xs generalizing cur with
  | nil => exact Or.inl rfl
  | cons x xs' ih =>
    simp only [listMax]
    by_cases h : cur < x
    · rw [ite_eq_left h]
      cases ih x with
      | inl heq => exact Or.inr (by simp only [List.mem_cons]; exact Or.inl heq)
      | inr hm => exact Or.inr (by simp only [List.mem_cons]; exact Or.inr hm)
    · rw [ite_eq_right h]
      cases ih cur with
      | inl heq => exact Or.inl heq
      | inr hm => exact Or.inr (by simp only [List.mem_cons]; exact Or.inr hm)

private theorem le_listMax (cur : Int) (xs : List Int) :
    cur ≤ listMax cur xs ∧ ∀ (x : Int), x ∈ xs → x ≤ listMax cur xs := by
  induction xs generalizing cur with
  | nil =>
    exact ⟨int_le_refl cur, fun _ hx => False.elim (by simp only [not_mem_nil'] at hx)⟩
  | cons x xs' ih =>
    simp only [listMax]
    by_cases h : cur < x
    · rw [ite_eq_left h]
      have hrec := ih x
      refine ⟨by omega, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      cases hy with
      | inl heq => subst heq; exact hrec.1
      | inr htl => exact hrec.2 y htl
    · rw [ite_eq_right h]
      have hrec := ih cur
      refine ⟨hrec.1, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      cases hy with
      | inl heq => subst heq; omega
      | inr htl => exact hrec.2 y htl

private def rangeInt (lo : Int) : Nat → List Int
  | 0 => []
  | k + 1 => lo :: rangeInt (lo + 1) k

private theorem rangeInt_length (lo : Int) (k : Nat) : (rangeInt lo k).length = k := by
  induction k generalizing lo with
  | zero => rfl
  | succ k' ih =>
    simp only [rangeInt, List.length, ih]

private theorem mem_rangeInt (lo : Int) (k : Nat) (x : Int)
    (hlo : lo ≤ x) (hhi : x < lo + (k : Int)) : x ∈ rangeInt lo k := by
  induction k generalizing lo with
  | zero => omega
  | succ k' ih =>
    simp only [rangeInt, List.mem_cons]
    by_cases hx : x = lo
    · exact Or.inl hx
    · exact Or.inr (ih (lo + 1) (by omega) (by omega))

/-- Subdiagonal value `M_{m+1, m}` as a function of `(a, b) = (M_{1,0}, M_{2,1})`. -/
def subdiagVal (a b : Int) (m : Nat) : Int :=
  ((m : Int) + 1) * a + (binom (m + 1) 2 : Int) * (b - 2 * a)

/-- Pairs `(a, b) ∈ [1..r]^2` whose `(n-2)`-th subdiagonal entry stays inside `[1..r]`. -/
def goodPairs (r n : Nat) : List (Int × Int) :=
  flatMapL (range1 r) (fun a =>
    (filterB (fun b =>
      if 1 ≤ subdiagVal a b (n - 2) ∧ subdiagVal a b (n - 2) ≤ (r : Int) then true else false)
      (range1 r)).map (fun b => (a, b)))

private theorem mem_goodPairs_iff (r n : Nat) (p : Int × Int) :
    p ∈ goodPairs r n ↔
      (1 ≤ p.1 ∧ p.1 ≤ (r : Int)) ∧ (1 ≤ p.2 ∧ p.2 ≤ (r : Int)) ∧
        (1 ≤ subdiagVal p.1 p.2 (n - 2) ∧ subdiagVal p.1 p.2 (n - 2) ≤ (r : Int)) := by
  unfold goodPairs
  rw [mem_flatMapL_iff]
  constructor
  · intro ⟨a, ha, hmap⟩
    rcases (mem_map_iff (fun b => (a, b)) _ p).mp hmap with ⟨b, hb, heq⟩
    subst heq
    rw [mem_filterB_iff, ite_bool_eq_true] at hb
    exact ⟨(mem_range1_iff r a).mp ha, (mem_range1_iff r b).mp hb.1, hb.2⟩
  · intro ⟨ha, hb, hsub⟩
    refine ⟨p.1, (mem_range1_iff r p.1).mpr ha, ?_⟩
    refine (mem_map_iff (fun b => (p.1, b)) _ p).mpr ⟨p.2, ?_, by cases p; rfl⟩
    rw [mem_filterB_iff, ite_bool_eq_true]
    exact ⟨(mem_range1_iff r p.2).mpr hb, hsub⟩

private theorem goodPairs_bound (r n : Nat) (_hr : 1 ≤ r) (hn : 4 ≤ n) (hnr : n ≤ r + 2) :
    (n - 2) * (goodPairs r n).length ≤ 2 * r * r := by
  let m := n - 2
  have hm2 : 2 ≤ m := by omega
  have hmr : m ≤ r := by omega
  have hS_ge : (m : Int) ≤ (binom (m + 1) 2 : Int) := by
    have h := binom_two_ge_of_ge_two m hm2
    omega
  have hrow : ∀ (a : Int), a ∈ range1 r →
      m * ((filterB (fun b =>
        if 1 ≤ subdiagVal a b m ∧ subdiagVal a b m ≤ (r : Int) then true else false)
        (range1 r)).map (fun b => (a, b))).length ≤ 2 * r := by
    intro a _
    rw [length_map']
    let bs := filterB (fun b =>
      if 1 ≤ subdiagVal a b m ∧ subdiagVal a b m ≤ (r : Int) then true else false) (range1 r)
    have hbs_nd : bs.Nodup := filterB_nodup _ _ (nodup_range1 r)
    cases hcases : bs with
    | nil =>
      change m * bs.length ≤ 2 * r
      rw [hcases]
      simp only [List.length, Nat.mul_zero]
      exact Nat.zero_le (2 * r)
    | cons b0 bs' =>
      let bMin := listMin b0 bs'
      let bMax := listMax b0 bs'
      have hbMin_mem : bMin ∈ bs := by
        rw [hcases]
        cases listMin_mem b0 bs' with
        | inl heq => simp only [List.mem_cons]; exact Or.inl heq
        | inr hm => simp only [List.mem_cons]; exact Or.inr hm
      have hbMax_mem : bMax ∈ bs := by
        rw [hcases]
        cases listMax_mem b0 bs' with
        | inl heq => simp only [List.mem_cons]; exact Or.inl heq
        | inr hm => simp only [List.mem_cons]; exact Or.inr hm
      have hbounds : ∀ (b : Int), b ∈ bs → bMin ≤ b ∧ b ≤ bMax := by
        intro b hb
        rw [hcases] at hb
        simp only [List.mem_cons] at hb
        have hmin := listMin_le b0 bs'
        have hmax := le_listMax b0 bs'
        cases hb with
        | inl heq => subst heq; exact ⟨hmin.1, hmax.1⟩
        | inr htl => exact ⟨hmin.2 b htl, hmax.2 b htl⟩
      have hb_le : bMin ≤ bMax := (hbounds bMin hbMin_mem).2
      rcases exists_nat_of_nonneg (bMax - bMin) (by omega) with ⟨d, hd⟩
      have hbs_len : bs.length ≤ d + 1 := by
        have hnd' : (b0 :: bs').Nodup := hcases ▸ hbs_nd
        have hsub' : ∀ (b : Int), b ∈ b0 :: bs' → b ∈ rangeInt bMin (d + 1) := by
          intro b hb
          have hbb := hbounds b (hcases ▸ hb)
          exact mem_rangeInt bMin (d + 1) b hbb.1 (by omega)
        have hle := nodup_length_le_of_subset (b0 :: bs') (rangeInt bMin (d + 1)) hnd' hsub'
        rw [rangeInt_length] at hle
        rw [← hcases] at hle
        exact hle
      have hsub_min := ((mem_filterB_iff _ _ bMin).mp hbMin_mem).2
      have hsub_max := ((mem_filterB_iff _ _ bMax).mp hbMax_mem).2
      rw [ite_bool_eq_true] at hsub_min hsub_max
      have hdiff : subdiagVal a bMax m - subdiagVal a bMin m =
          (binom (m + 1) 2 : Int) * (bMax - bMin) := by
        unfold subdiagVal
        rw [int_mul_sub, int_mul_sub, int_mul_sub]
        omega
      have hS_bound : (binom (m + 1) 2 : Int) * (d : Int) ≤ (r : Int) - 1 := by
        rw [hd, ← hdiff]
        omega
      have hm_bound : (m : Int) * (d : Int) ≤ (binom (m + 1) 2 : Int) * (d : Int) := by
        rw [Int.mul_comm (m : Int), Int.mul_comm (binom (m + 1) 2 : Int)]
        exact int_mul_le_mul_of_nonneg_left (by omega : 0 ≤ (d : Int)) hS_ge
      have hmd_nat : m * d ≤ r := by
        have hcast : ((m * d : Nat) : Int) = (m : Int) * (d : Int) := natCast_mul m d
        omega
      have hlen_le : m * bs.length ≤ m * (d + 1) := nat_mul_le_mul_left m bs.length (d + 1) hbs_len
      rw [Nat.mul_succ] at hlen_le
      have hm_r : m * d + m ≤ 2 * r := by omega
      exact Nat.le_trans hlen_le hm_r
  unfold goodPairs
  have hle := mul_length_flatMapL_le (range1 r) _ m (2 * r) hrow
  rw [length_range1] at hle
  rw [← Nat.mul_assoc, Nat.mul_comm r 2] at hle
  exact hle

/-- Split injection `M ↦ ((M_{1,0}, M_{2,1}), col0[2..n-1] ++ col1[3..n-1])`. -/
def cols01Split (n : Nat) (M : Mat n) : (Int × Int) × List Int :=
  let a := if h1 : 1 < n then M ⟨1, h1⟩ ⟨0, by omega⟩ else 0
  let b := if h2 : 2 < n then M ⟨2, h2⟩ ⟨1, by omega⟩ else 0
  ((a, b), colSlice n M 0 2 (n - 2) ++ colSlice n M 1 3 (n - 3))

private theorem cols01Tail2_eq_of_eq (n : Nat) (hn : 4 ≤ n) (M₁ M₂ : Mat n)
    (h₁ : IsApproxSub n M₁) (h₂ : IsApproxSub n M₂)
    (ha : M₁ ⟨1, by omega⟩ ⟨0, by omega⟩ = M₂ ⟨1, by omega⟩ ⟨0, by omega⟩)
    (hb : M₁ ⟨2, by omega⟩ ⟨1, by omega⟩ = M₂ ⟨2, by omega⟩ ⟨1, by omega⟩)
    (htail : colSlice n M₁ 0 2 (n - 2) ++ colSlice n M₁ 1 3 (n - 3) =
             colSlice n M₂ 0 2 (n - 2) ++ colSlice n M₂ 1 3 (n - 3)) :
    M₁ = M₂ := by
  have hlen : (colSlice n M₁ 0 2 (n - 2)).length = (colSlice n M₂ 0 2 (n - 2)).length := by
    rw [colSlice_length, colSlice_length]
  have hsplit := append_eq_append_of_length_eq hlen htail
  have hU1 := isApproxSub_isUnipotent n M₁ h₁
  have hU2 := isApproxSub_isUnipotent n M₂ h₂
  have hc0 : ∀ (i : Fin n) (h0 : 0 < n), M₁ i ⟨0, h0⟩ = M₂ i ⟨0, h0⟩ := by
    intro i h0
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, h0⟩ := Fin.ext hi0
      rw [hi_eq, hU1.1 ⟨0, h0⟩, hU2.1 ⟨0, h0⟩]
    · by_cases hi1 : i.val = 1
      · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        have h0_eq : (⟨0, h0⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext rfl
        rw [hi_eq, h0_eq, ha]
      · have hsub := colSlice_ext_eq n M₁ M₂ 0 2 (n - 2) h0 (by omega) hsplit.1 i.val (by omega) (by omega) i.isLt
        have hi_eq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
        rw [hi_eq] at hsub
        exact hsub
  have hc1 : ∀ (i : Fin n) (h1 : 1 < n), M₁ i ⟨1, h1⟩ = M₂ i ⟨1, h1⟩ := by
    intro i h1
    by_cases hi0 : i.val = 0
    · rw [hU1.2 i ⟨1, h1⟩ (by dsimp only; omega), hU2.2 i ⟨1, h1⟩ (by dsimp only; omega)]
    · by_cases hi1 : i.val = 1
      · have hi_eq : i = ⟨1, h1⟩ := Fin.ext hi1
        rw [hi_eq, hU1.1 ⟨1, h1⟩, hU2.1 ⟨1, h1⟩]
      · by_cases hi2 : i.val = 2
        · have hi_eq : i = ⟨2, by omega⟩ := Fin.ext hi2
          have h1_eq : (⟨1, h1⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext rfl
          rw [hi_eq, h1_eq, hb]
        · have hsub := colSlice_ext_eq n M₁ M₂ 1 3 (n - 3) h1 (by omega) hsplit.2 i.val (by omega) (by omega) i.isLt
          have hi_eq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
          rw [hi_eq] at hsub
          exact hsub
  exact approxSub_unique_of_cols01 n M₁ M₂ h₁ h₂ hc0 hc1

private theorem cols01Split_inj (n : Nat) (hn : 4 ≤ n) (M₁ M₂ : Mat n)
    (h₁ : IsApproxSub n M₁) (h₂ : IsApproxSub n M₂)
    (heq : cols01Split n M₁ = cols01Split n M₂) : M₁ = M₂ := by
  unfold cols01Split at heq
  have h1 : 1 < n := by omega
  have h2 : 2 < n := by omega
  rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h1, dite_eq_left h2] at heq
  have hab := congrArg Prod.fst heq
  have htail := congrArg Prod.snd heq
  exact cols01Tail2_eq_of_eq n hn M₁ M₂ h₁ h₂ (congrArg Prod.fst hab) (congrArg Prod.snd hab) htail

/-- **Refutation Part (B) — Uniform Decay Bound**:
    For all `n ≥ 4` and all `r ≥ 1` (even when `r = r(n) → ∞`),
    `(n - 2) * validCount (range1 r) n ≤ 2 * r ^ (2 * n - 3)`. -/
theorem refutation_uniform_bound (n r : Nat) (hn : 4 ≤ n) (hr : 1 ≤ r) :
    (n - 2) * validCount (range1 r) n ≤ 2 * r ^ (2 * n - 3) := by
  by_cases hnr : n ≤ r + 2
  · let target := prodLists (goodPairs r n) (allLists (range1 r) (2 * n - 5))
    let mapped := (validMatrices (range1 r) n).map (cols01Split n)
    have hnd : mapped.Nodup := by
      refine map_nodup (cols01Split n) (validMatrices (range1 r) n)
        (nodup_validMatrices (range1 r) (nodup_range1 r) n) ?_
      intro M₁ M₂ hM₁ hM₂ heq
      have hA1 := ((mem_validMatrices_iff (range1 r) n M₁).mp hM₁).2.2
      have hA2 := ((mem_validMatrices_iff (range1 r) n M₂).mp hM₂).2.2
      exact cols01Split_inj n hn M₁ M₂ hA1 hA2 heq
    have hsub : ∀ (p : (Int × Int) × List Int), p ∈ mapped → p ∈ target := by
      intro p hp
      rcases (mem_map_iff (cols01Split n) (validMatrices (range1 r) n) p).mp hp with ⟨M, hM, heq⟩
      subst heq
      have hspec := (mem_validMatrices_iff (range1 r) n M).mp hM
      have hSub := hspec.2.1
      have hA := hspec.2.2
      unfold cols01Split
      have h1 : 1 < n := by omega
      have h2 : 2 < n := by omega
      rw [dite_eq_left h1, dite_eq_left h2]
      rw [mem_prodLists_iff]
      constructor
      · rw [mem_goodPairs_iff]
        have ha := (mem_range1_iff r _).mp (hSub ⟨1, h1⟩ ⟨0, by omega⟩ (by dsimp only; omega))
        have hb := (mem_range1_iff r _).mp (hSub ⟨2, h2⟩ ⟨1, h1⟩ (by dsimp only; omega))
        have hf := subdiag_formula n M hA (by omega) (n - 2) (by omega)
        have hlast := (mem_range1_iff r _).mp (hSub ⟨n - 2 + 1, by omega⟩ ⟨n - 2, by omega⟩ (by dsimp only; omega))
        have hval_eq : M ⟨n - 2 + 1, by omega⟩ ⟨n - 2, by omega⟩ =
            subdiagVal (M ⟨1, h1⟩ ⟨0, by omega⟩) (M ⟨2, h2⟩ ⟨1, h1⟩) (n - 2) := hf
        rw [hval_eq] at hlast
        exact ⟨ha, hb, hlast⟩
      · refine (mem_allLists_iff (range1 r) (2 * n - 5) _).mpr ⟨?_, ?_⟩
        · rw [List.length_append, colSlice_length, colSlice_length]
          omega
        · intro x hx
          simp only [List.mem_append] at hx
          cases hx with
          | inl hx0 => exact mem_colSlice_subdiagIn (range1 r) n M hSub 0 2 (n - 2) (by omega) (by omega) x hx0
          | inr hx1 => exact mem_colSlice_subdiagIn (range1 r) n M hSub 1 3 (n - 3) (by omega) (by omega) x hx1
    have hle := nodup_length_le_of_subset mapped target hnd hsub
    have hlen_m : mapped.length = validCount (range1 r) n :=
      length_map' (cols01Split n) (validMatrices (range1 r) n)
    rw [hlen_m] at hle
    have hlen_t : target.length = (goodPairs r n).length * r ^ (2 * n - 5) := by
      unfold target
      rw [length_prodLists, length_allLists, length_range1]
    rw [hlen_t] at hle
    have hmul := nat_mul_le_mul_left (n - 2) _ _ hle
    rw [← Nat.mul_assoc] at hmul
    have hgp := goodPairs_bound r n hr hn hnr
    have hmul2 := nat_mul_le_mul_right ((n - 2) * (goodPairs r n).length) (2 * r * r) (r ^ (2 * n - 5)) hgp
    have hfin := Nat.le_trans hmul hmul2
    have hpow : 2 * r * r * r ^ (2 * n - 5) = 2 * r ^ (2 * n - 3) := by
      have hexp : 2 * n - 3 = (2 * n - 5) + 2 := by omega
      rw [hexp, pow_add', pow_succ', pow_succ', pow_zero', Nat.one_mul]
      rw [Nat.mul_assoc 2 r r, Nat.mul_assoc 2 (r * r) (r ^ (2 * n - 5)),
          Nat.mul_comm (r * r) (r ^ (2 * n - 5)), ← Nat.mul_assoc 2]
    exact Nat.le_trans hfin (nat_le_of_eq hpow)
  · have hvan : validCount (range1 r) n = 0 := refutation_exact_vanishing r n hr (by omega)
    rw [hvan, Nat.mul_zero]
    exact Nat.zero_le _

-- ============================================================================
-- Section 9: Refutation Part (C) — Arbitrary Finite Subset `S ⊂ Z`
-- ============================================================================

private theorem quad_diff (a d x y : Int) :
    (x + 1) * (2 * a + x * d) - (y + 1) * (2 * a + y * d) =
      (x - y) * (2 * a + (x + y + 1) * d) := by
  have h1 : (x + 1) * (2 * a + x * d) = x * (2 * a) + x * (x * d) + 2 * a + x * d := by
    rw [int_add_mul, Int.mul_add, Int.one_mul]
    omega
  have h2 : (y + 1) * (2 * a + y * d) = y * (2 * a) + y * (y * d) + 2 * a + y * d := by
    rw [int_add_mul, Int.mul_add, Int.one_mul]
    omega
  have h3 : (x - y) * (2 * a + (x + y + 1) * d) =
      x * (2 * a) - y * (2 * a) + (x * (x * d) - y * (y * d) + x * d - y * d) := by
    rw [int_sub_mul, Int.mul_add, Int.mul_add]
    have hx : x * ((x + y + 1) * d) = x * (x * d) + x * (y * d) + x * d := by
      rw [int_add_mul, int_add_mul, Int.one_mul, Int.mul_add, Int.mul_add]
    have hy : y * ((x + y + 1) * d) = y * (x * d) + y * (y * d) + y * d := by
      rw [int_add_mul, int_add_mul, Int.one_mul, Int.mul_add, Int.mul_add]
    have hcomm : x * (y * d) = y * (x * d) := int_mul_left_comm x y d
    rw [hx, hy, hcomm]
    omega
  rw [h1, h2, h3]
  omega

private theorem no_three_roots (a d s : Int) (k₁ k₂ k₃ : Nat)
    (h12 : k₁ < k₂) (h23 : k₂ < k₃)
    (e₁ : ((k₁ : Int) + 1) * (2 * a + (k₁ : Int) * d) = 2 * s)
    (e₂ : ((k₂ : Int) + 1) * (2 * a + (k₂ : Int) * d) = 2 * s)
    (e₃ : ((k₃ : Int) + 1) * (2 * a + (k₃ : Int) * d) = 2 * s) :
    a = 0 ∧ d = 0 := by
  have q12 : ((k₂ : Int) - (k₁ : Int)) * (2 * a + ((k₂ : Int) + (k₁ : Int) + 1) * d) = 0 := by
    rw [← quad_diff a d (k₂ : Int) (k₁ : Int), e₂, e₁]
    omega
  have q13 : ((k₃ : Int) - (k₁ : Int)) * (2 * a + ((k₃ : Int) + (k₁ : Int) + 1) * d) = 0 := by
    rw [← quad_diff a d (k₃ : Int) (k₁ : Int), e₃, e₁]
    omega
  have r12 : 2 * a + ((k₂ : Int) + (k₁ : Int) + 1) * d = 0 :=
    int_mul_eq_zero (by omega) q12
  have r13 : 2 * a + ((k₃ : Int) + (k₁ : Int) + 1) * d = 0 :=
    int_mul_eq_zero (by omega) q13
  have hd_mul : ((k₃ : Int) - (k₂ : Int)) * d = 0 := by
    have hs : ((k₃ : Int) - (k₂ : Int)) * d =
        ((k₃ : Int) + (k₁ : Int) + 1) * d - ((k₂ : Int) + (k₁ : Int) + 1) * d := by
      rw [← int_sub_mul]
      have hlin : (k₃ : Int) - (k₂ : Int) = ((k₃ : Int) + (k₁ : Int) + 1) - ((k₂ : Int) + (k₁ : Int) + 1) := by
        omega
      rw [hlin]
    rw [hs]
    omega
  have hd : d = 0 := int_mul_eq_zero (by omega) hd_mul
  rw [hd, Int.mul_zero] at r12
  have ha : a = 0 := by omega
  exact ⟨ha, hd⟩

private theorem nodup_at_most_two (xs : List Nat) (hnd : xs.Nodup)
    (hno3 : ¬ ∃ (k₁ k₂ k₃ : Nat), k₁ ∈ xs ∧ k₂ ∈ xs ∧ k₃ ∈ xs ∧ k₁ < k₂ ∧ k₂ < k₃) :
    xs.length ≤ 2 := by
  cases xs with
  | nil => simp only [List.length]; omega
  | cons x xs1 =>
    cases xs1 with
    | nil => simp only [List.length]; omega
    | cons y xs2 =>
      cases xs2 with
      | nil => simp only [List.length]; omega
      | cons z xs3 =>
        exfalso
        rcases nodup_cons_inv hnd with ⟨hx, hnd1⟩
        rcases nodup_cons_inv hnd1 with ⟨hy, hnd2⟩
        have hxy : x ≠ y := fun h => hx (by simp only [List.mem_cons]; exact Or.inl h)
        have hxz : x ≠ z := fun h => hx (by simp only [List.mem_cons]; exact Or.inr (Or.inl h))
        have hyz : y ≠ z := fun h => hy (by simp only [List.mem_cons]; exact Or.inl h)
        have mx : x ∈ x :: y :: z :: xs3 := List.Mem.head _
        have my : y ∈ x :: y :: z :: xs3 := List.Mem.tail _ (List.Mem.head _)
        have mz : z ∈ x :: y :: z :: xs3 := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        by_cases c1 : x < y
        · by_cases c2 : y < z
          · exact hno3 ⟨x, y, z, mx, my, mz, c1, c2⟩
          · by_cases c3 : x < z
            · exact hno3 ⟨x, z, y, mx, mz, my, c3, by omega⟩
            · exact hno3 ⟨z, x, y, mz, mx, my, by omega, c1⟩
        · by_cases c2 : x < z
          · exact hno3 ⟨y, x, z, my, mx, mz, by omega, c2⟩
          · by_cases c3 : y < z
            · exact hno3 ⟨y, z, x, my, mz, mx, c3, by omega⟩
            · exact hno3 ⟨z, y, x, mz, my, mx, by omega, by omega⟩

private def rangeNat : Nat → List Nat
  | 0 => []
  | m + 1 => rangeNat m ++ [m]

private theorem mem_rangeNat_iff (m k : Nat) : k ∈ rangeNat m ↔ k < m := by
  induction m with
  | zero =>
    simp only [rangeNat, not_mem_nil']
    constructor
    · intro h; exact False.elim h
    · intro h; omega
  | succ m' ih =>
    simp only [rangeNat, List.mem_append, List.mem_cons, not_mem_nil']
    constructor
    · intro h
      cases h with
      | inl hl => exact Nat.lt_trans (ih.mp hl) (by omega)
      | inr hr =>
        cases hr with
        | inl heq => omega
        | inr hf => exact False.elim hf
    · intro hk
      by_cases hkm : k = m'
      · exact Or.inr (Or.inl hkm)
      · exact Or.inl (ih.mpr (by omega))

private theorem length_rangeNat (m : Nat) : (rangeNat m).length = m := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [rangeNat, List.length_append, List.length, ih]

private theorem nodup_rangeNat (m : Nat) : (rangeNat m).Nodup := by
  induction m with
  | zero => exact nodup_nil'
  | succ m' ih =>
    simp only [rangeNat]
    refine nodup_append ih (nodup_cons_of (fun h => (not_mem_nil' _).mp h) nodup_nil') ?_
    intro x hx hmem
    simp only [List.mem_cons, not_mem_nil'] at hmem
    have hlt := (mem_rangeNat_iff m' x).mp hx
    cases hmem with
    | inl heq => omega
    | inr hf => exact hf

private theorem approxSub_subdiag_zero_of_large (S : List Int) (n : Nat)
    (hn : 2 * S.length + 2 ≤ n) (hn3 : 3 ≤ n)
    (M : Mat n) (hS : SubdiagIn n S M) (hA : IsApproxSub n M) :
    M ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 ∧ M ⟨2, by omega⟩ ⟨1, by omega⟩ = 0 := by
  let a := M ⟨1, by omega⟩ ⟨0, by omega⟩
  let b := M ⟨2, by omega⟩ ⟨1, by omega⟩
  let d := b - 2 * a
  have hzero : a = 0 ∧ d = 0 := by
    apply Classical.byContradiction
    intro hne
    let ks := rangeNat (2 * S.length + 1)
    let hits (s : Int) : List Nat :=
      filterB (fun k => if ((k : Int) + 1) * (2 * a + (k : Int) * d) = 2 * s then true else false) ks
    have hhits_le : ∀ (s : Int), s ∈ S → (hits s).length ≤ 2 := by
      intro s _
      apply nodup_at_most_two (hits s) (filterB_nodup _ ks (nodup_rangeNat _))
      intro ⟨k₁, k₂, k₃, hk₁, hk₂, hk₃, h12, h23⟩
      rw [mem_filterB_iff, ite_bool_eq_true] at hk₁ hk₂ hk₃
      exact hne (no_three_roots a d s k₁ k₂ k₃ h12 h23 hk₁.2 hk₂.2 hk₃.2)
    have hsub : ∀ (k : Nat), k ∈ ks → k ∈ flatMapL S hits := by
      intro k hk
      have hk_lt : k < 2 * S.length + 1 := (mem_rangeNat_iff _ k).mp hk
      have hk1 : k + 1 < n := by omega
      have hf := subdiag_formula_double n M hA hn3 k hk1
      have hs_mem : M ⟨k + 1, hk1⟩ ⟨k, by omega⟩ ∈ S :=
        hS ⟨k + 1, hk1⟩ ⟨k, by omega⟩ (by dsimp only; omega)
      rw [mem_flatMapL_iff]
      refine ⟨M ⟨k + 1, hk1⟩ ⟨k, by omega⟩, hs_mem, ?_⟩
      rw [mem_filterB_iff, ite_bool_eq_true]
      refine ⟨hk, ?_⟩
      change ((k : Int) + 1) * (2 * a + (k : Int) * d) = 2 * M ⟨k + 1, hk1⟩ ⟨k, by omega⟩
      exact hf.symm
    have hlen1 : ks.length ≤ (flatMapL S hits).length :=
      nodup_length_le_of_subset ks (flatMapL S hits) (nodup_rangeNat _) hsub
    have hlen2 : 1 * (flatMapL S hits).length ≤ S.length * 2 :=
      mul_length_flatMapL_le S hits 1 2 (fun s hs => by rw [Nat.one_mul]; exact hhits_le s hs)
    rw [length_rangeNat] at hlen1
    omega
  rcases hzero with ⟨ha0, hd0⟩
  have hb0 : b = 0 := by
    change b - 2 * a = 0 at hd0
    omega
  exact ⟨ha0, hb0⟩

/-- Tail of columns 0 and 1 (`col0[2..n-1] ++ col1[3..n-1]`, length `2n - 5`). -/
def cols01Tail2 (n : Nat) (M : Mat n) : List Int :=
  colSlice n M 0 2 (n - 2) ++ colSlice n M 1 3 (n - 3)

/-- **Refutation Part (C) — Arbitrary Finite Subset `S ⊂ Z`**:
    For EVERY finite `S : List Int` (`S.Nodup`, `r = S.length ≥ 2`, e.g. containing `0`)
    and every `n ≥ 2 * r + 2`, `validCount S n ≤ r ^ (2 * n - 5)`. -/
theorem refutation_arbitrary_range (S : List Int) (hS : S.Nodup) (n : Nat)
    (hr : 2 ≤ S.length) (hn : 2 * S.length + 2 ≤ n) :
    validCount S n ≤ S.length ^ (2 * n - 5) := by
  have hn4 : 4 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  let mapped := (validMatrices S n).map (cols01Tail2 n)
  have hnd : mapped.Nodup := by
    refine map_nodup (cols01Tail2 n) (validMatrices S n) (nodup_validMatrices S hS n) ?_
    intro M₁ M₂ hM₁ hM₂ heq
    have hspec1 := (mem_validMatrices_iff S n M₁).mp hM₁
    have hspec2 := (mem_validMatrices_iff S n M₂).mp hM₂
    have hz1 := approxSub_subdiag_zero_of_large S n hn hn3 M₁ hspec1.2.1 hspec1.2.2
    have hz2 := approxSub_subdiag_zero_of_large S n hn hn3 M₂ hspec2.2.1 hspec2.2.2
    exact cols01Tail2_eq_of_eq n hn4 M₁ M₂ hspec1.2.2 hspec2.2.2
      (hz1.1.trans hz2.1.symm) (hz1.2.trans hz2.2.symm) heq
  have hsub : ∀ (xs : List Int), xs ∈ mapped → xs ∈ allLists S (2 * n - 5) := by
    intro xs hxs
    rcases (mem_map_iff (cols01Tail2 n) (validMatrices S n) xs).mp hxs with ⟨M, hM, heq⟩
    subst heq
    have hSub := ((mem_validMatrices_iff S n M).mp hM).2.1
    refine (mem_allLists_iff S (2 * n - 5) (cols01Tail2 n M)).mpr ⟨?_, ?_⟩
    · unfold cols01Tail2
      rw [List.length_append, colSlice_length, colSlice_length]
      omega
    · intro x hx
      unfold cols01Tail2 at hx
      simp only [List.mem_append] at hx
      cases hx with
      | inl hx0 => exact mem_colSlice_subdiagIn S n M hSub 0 2 (n - 2) (by omega) (by omega) x hx0
      | inr hx1 => exact mem_colSlice_subdiagIn S n M hSub 1 3 (n - 3) (by omega) (by omega) x hx1
  have hle := nodup_length_le_of_subset mapped (allLists S (2 * n - 5)) hnd hsub
  have hlen_m : mapped.length = validCount S n := length_map' (cols01Tail2 n) (validMatrices S n)
  rw [hlen_m, length_allLists] at hle
  exact hle

/-- Corollary of Part (C): for `|S| = r ≥ 2` and `n ≥ 2r + 2`,
    `validCount S n` is at most `(1 / r^2) ≤ 1 / 4` of `r^(2n - 3)`. -/
theorem refutation_arbitrary_range_quarter (S : List Int) (hS : S.Nodup) (n : Nat)
    (hr : 2 ≤ S.length) (hn : 2 * S.length + 2 ≤ n) :
    4 * validCount S n ≤ S.length ^ (2 * n - 3) := by
  have hle := refutation_arbitrary_range S hS n hr hn
  have hr2 : 4 ≤ S.length * S.length := nat_mul_le_mul hr hr
  have hmul1 := nat_mul_le_mul_left 4 _ _ hle
  have hmul2 := nat_mul_le_mul_right 4 (S.length * S.length) (S.length ^ (2 * n - 5)) hr2
  have hpow : S.length * S.length * S.length ^ (2 * n - 5) = S.length ^ (2 * n - 3) := by
    have hexp : 2 * n - 3 = (2 * n - 5) + 2 := by omega
    rw [hexp, pow_add', pow_succ', pow_succ', pow_zero', Nat.one_mul]
    rw [Nat.mul_comm (S.length * S.length)]
  exact Nat.le_trans (Nat.le_trans hmul1 hmul2) (nat_le_of_eq hpow)

-- ============================================================================
-- Section 10: Exact Closed Form at `n = 4` on `[1..r]` (`5/18` Constant)
-- ============================================================================

def pairs4 (r : Nat) : List (Int × Int) :=
  filterB (fun p => if 1 ≤ 3 * (p.2 - p.1) ∧ 3 * (p.2 - p.1) ≤ (r : Int) then true else false)
    (prodLists (range1 r) (range1 r))

private theorem mem_pairs4_iff (r : Nat) (p : Int × Int) :
    p ∈ pairs4 r ↔
      (1 ≤ p.1 ∧ p.1 ≤ (r : Int)) ∧ (1 ≤ p.2 ∧ p.2 ≤ (r : Int)) ∧
        (1 ≤ 3 * (p.2 - p.1) ∧ 3 * (p.2 - p.1) ≤ (r : Int)) := by
  unfold pairs4
  rw [mem_filterB_iff, mem_prodLists_iff, ite_bool_eq_true, mem_range1_iff, mem_range1_iff]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

private theorem nodup_pairs4 (r : Nat) : (pairs4 r).Nodup :=
  filterB_nodup _ _ (nodup_prodLists _ _ (nodup_range1 r) (nodup_range1 r))

private def triPairs (r : Nat) : List (Nat × Nat) :=
  flatMapL (rangeNat (r / 3)) (fun d0 =>
    (rangeNat (r - (d0 + 1))).map (fun a0 => (d0 + 1, a0 + 1)))

private theorem mem_triPairs_iff (r : Nat) (p : Nat × Nat) :
    p ∈ triPairs r ↔ 1 ≤ p.1 ∧ p.1 ≤ r / 3 ∧ 1 ≤ p.2 ∧ p.2 + p.1 ≤ r := by
  unfold triPairs
  rw [mem_flatMapL_iff]
  constructor
  · intro ⟨d0, hd0, hmap⟩
    rcases (mem_map_iff (fun a0 => (d0 + 1, a0 + 1)) _ p).mp hmap with ⟨a0, ha0, heq⟩
    subst heq
    rw [mem_rangeNat_iff] at hd0 ha0
    omega
  · intro ⟨hd1, hdr, ha1, had⟩
    refine ⟨p.1 - 1, (mem_rangeNat_iff _ _).mpr (by omega), ?_⟩
    refine (mem_map_iff (fun a0 => (p.1 - 1 + 1, a0 + 1)) _ p).mpr ⟨p.2 - 1, ?_, ?_⟩
    · exact (mem_rangeNat_iff _ _).mpr (by omega)
    · cases p with
      | mk d a =>
        have hd_eq : d - 1 + 1 = d := by omega
        have ha_eq : a - 1 + 1 = a := by omega
        rw [hd_eq, ha_eq]

private theorem nodup_triPairs (r : Nat) : (triPairs r).Nodup := by
  unfold triPairs
  refine nodup_flatMapL _ _ (nodup_rangeNat _) ?_ ?_
  · intro d0 _
    refine map_nodup (fun a0 => (d0 + 1, a0 + 1)) _ (nodup_rangeNat _) ?_
    intro a₁ a₂ _ _ heq
    have ha : a₁ + 1 = a₂ + 1 := congrArg Prod.snd heq
    omega
  · intro d₁ d₂ p _ _ hp₁ hp₂
    rcases (mem_map_iff (fun a0 => (d₁ + 1, a0 + 1)) _ p).mp hp₁ with ⟨_, _, h₁⟩
    rcases (mem_map_iff (fun a0 => (d₂ + 1, a0 + 1)) _ p).mp hp₂ with ⟨_, _, h₂⟩
    have hpair := h₁.trans h₂.symm
    have hd : d₁ + 1 = d₂ + 1 := congrArg Prod.fst hpair
    omega

private theorem flatMapL_append {α β : Type} (xs ys : List α) (f : α → List β) :
    flatMapL (xs ++ ys) f = flatMapL xs f ++ flatMapL ys f := by
  induction xs with
  | nil =>
    simp only [List.nil_append, flatMapL]
  | cons x xs' ih =>
    simp only [List.cons_append, flatMapL, ih, List.append_assoc]

private theorem length_triPairsAux (r m : Nat) (hm : m ≤ r) :
    (flatMapL (rangeNat m) (fun d0 =>
      (rangeNat (r - (d0 + 1))).map (fun a0 => (d0 + 1, a0 + 1)))).length =
      m * r - triNum (m + 1) := by
  induction m with
  | zero =>
    simp only [rangeNat, flatMapL, List.length, Nat.zero_mul]
    rfl
  | succ m' ih =>
    have ih' := ih (by omega)
    simp only [rangeNat]
    rw [flatMapL_append]
    simp only [flatMapL, List.append_nil, List.length_append, length_map', length_rangeNat]
    rw [ih']
    have h2 : 2 * triNum (m' + 1) = (m' + 1) * m' := by
      have ht := two_mul_triNum (m' + 1)
      have hs : m' + 1 - 1 = m' := by omega
      rw [hs] at ht
      exact ht
    have hm1_le_r : m' + 1 ≤ r := hm
    have hmul_le : (m' + 1) * m' ≤ r * m' := nat_mul_le_mul_right (m' + 1) r m' hm1_le_r
    rw [Nat.mul_comm r m'] at hmul_le
    have htri_le : triNum (m' + 1) ≤ m' * r := by omega
    have htri_succ : triNum (m' + 2) = triNum (m' + 1) + (m' + 1) := rfl
    rw [htri_succ, Nat.succ_mul]
    omega

theorem length_pairs4 (r : Nat) :
    (pairs4 r).length = (r / 3) * r - triNum (r / 3 + 1) := by
  let f : Nat × Nat → Int × Int := fun p => ((p.2 : Int), (p.2 : Int) + (p.1 : Int))
  have hdiv := Nat.div_add_mod r 3
  have hmod := Nat.mod_lt r (by decide : 0 < 3)
  have hr3 : 3 * (r / 3) ≤ r := by omega
  have hle_r : r / 3 ≤ r := by omega
  have htri_len : (triPairs r).length = (r / 3) * r - triNum (r / 3 + 1) := by
    unfold triPairs
    exact length_triPairsAux r (r / 3) hle_r
  have hinj : ∀ (p₁ p₂ : Nat × Nat), p₁ ∈ triPairs r → p₂ ∈ triPairs r → f p₁ = f p₂ → p₁ = p₂ := by
    intro p₁ p₂ _ _ heq
    cases p₁ with
    | mk a₁ b₁ =>
      cases p₂ with
      | mk a₂ b₂ =>
        have ha : (b₁ : Int) = (b₂ : Int) := congrArg Prod.fst heq
        have hab : (b₁ : Int) + (a₁ : Int) = (b₂ : Int) + (a₂ : Int) := congrArg Prod.snd heq
        have h1 : a₁ = a₂ := by omega
        have h2 : b₁ = b₂ := by omega
        rw [h1, h2]
  have hnd_map : ((triPairs r).map f).Nodup := map_nodup f (triPairs r) (nodup_triPairs r) hinj
  have hsub1 : ∀ (q : Int × Int), q ∈ (triPairs r).map f → q ∈ pairs4 r := by
    intro q hq
    rcases (mem_map_iff f (triPairs r) q).mp hq with ⟨p, hp, heq⟩
    subst heq
    rw [mem_triPairs_iff] at hp
    rw [mem_pairs4_iff]
    dsimp only [f]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    have hsub_eq : ((p.2 : Int) + (p.1 : Int)) - (p.2 : Int) = (p.1 : Int) := by omega
    change 1 ≤ 3 * (((p.2 : Int) + (p.1 : Int)) - (p.2 : Int)) ∧
      3 * (((p.2 : Int) + (p.1 : Int)) - (p.2 : Int)) ≤ (r : Int)
    rw [hsub_eq]
    omega
  have hsub2 : ∀ (q : Int × Int), q ∈ pairs4 r → q ∈ (triPairs r).map f := by
    intro q hq
    rw [mem_pairs4_iff] at hq
    rcases hq with ⟨⟨ha1, har⟩, ⟨hb1, hbr⟩, ⟨hd1, hdr⟩⟩
    rcases exists_nat_of_nonneg q.1 (by omega) with ⟨a, ha⟩
    rcases exists_nat_of_nonneg (q.2 - q.1) (by omega) with ⟨d, hd⟩
    have hd_pos : 1 ≤ d := by omega
    have hd_div : d ≤ r / 3 := by omega
    have had_r : a + d ≤ r := by omega
    have hp_mem : (d, a) ∈ triPairs r := by
      rw [mem_triPairs_iff]
      exact ⟨hd_pos, hd_div, by omega, had_r⟩
    refine (mem_map_iff f (triPairs r) q).mpr ⟨(d, a), hp_mem, ?_⟩
    cases q with
    | mk q1 q2 =>
      have h1 : (a : Int) = q1 := ha
      have h2 : (a : Int) + (d : Int) = q2 := by omega
      change ((a : Int), (a : Int) + (d : Int)) = (q1, q2)
      rw [h2, h1]
  have hle1 : ((triPairs r).map f).length ≤ (pairs4 r).length :=
    nodup_length_le_of_subset ((triPairs r).map f) (pairs4 r) hnd_map hsub1
  have hle2 : (pairs4 r).length ≤ ((triPairs r).map f).length :=
    nodup_length_le_of_subset (pairs4 r) ((triPairs r).map f) (nodup_pairs4 r) hsub2
  rw [length_map', htri_len] at hle1 hle2
  omega

private def g4Of (q : (Int × Int) × List Int) : Seq :=
  fun i =>
    if i = 0 then 1
    else if i = 1 then q.1.1
    else if i = 2 then nthInt q.2 0
    else if i = 3 then nthInt q.2 1
    else 0

private def phi4Of (q : (Int × Int) × List Int) : Seq :=
  let a := q.1.1
  let b := q.1.2
  let g2 := nthInt q.2 0
  let m31 := nthInt q.2 2
  fun i =>
    if i = 0 then 0
    else if i = 1 then 1
    else if i = 2 then b - 2 * a
    else if i = 3 then m31 - 3 * g2 - 3 * a * (b - 2 * a)
    else 0

private def mkMat4 (q : (Int × Int) × List Int) : Mat 4 :=
  fun i k => hurwitzMul (fun r => P_phi (phi4Of q) r k.val) (g4Of q) i.val

private theorem mkMat4_spec (q : (Int × Int) × List Int) :
    IsApproxSub 4 (mkMat4 q) ∧
      mkMat4 q ⟨1, by decide⟩ ⟨0, by decide⟩ = q.1.1 ∧
      mkMat4 q ⟨2, by decide⟩ ⟨0, by decide⟩ = nthInt q.2 0 ∧
      mkMat4 q ⟨3, by decide⟩ ⟨0, by decide⟩ = nthInt q.2 1 ∧
      mkMat4 q ⟨2, by decide⟩ ⟨1, by decide⟩ = q.1.2 ∧
      mkMat4 q ⟨3, by decide⟩ ⟨1, by decide⟩ = nthInt q.2 2 ∧
      mkMat4 q ⟨3, by decide⟩ ⟨2, by decide⟩ = 3 * (q.1.2 - q.1.1) := by
  have hA : IsApproxSub 4 (mkMat4 q) := ⟨g4Of q, phi4Of q, rfl, rfl, rfl, fun _ _ => rfl⟩
  have h10 : mkMat4 q ⟨1, by decide⟩ ⟨0, by decide⟩ = q.1.1 := by
    unfold mkMat4 hurwitzMul
    have hb10 : binom 1 0 = 1 := rfl
    have hb11 : binom 1 1 = 1 := rfl
    have hP00 : P_phi (phi4Of q) 0 0 = 1 := rfl
    have hP10 : P_phi (phi4Of q) 1 0 = 0 := rfl
    have hg1 : g4Of q 1 = q.1.1 := rfl
    simp only [sumNat, hb10, hb11, hP00, hP10, hg1]
    have h1 : ((1 : Nat) : Int) = 1 := by omega
    rw [h1, Int.mul_zero, int_zero_mul]
    omega
  have h20 : mkMat4 q ⟨2, by decide⟩ ⟨0, by decide⟩ = nthInt q.2 0 := by
    unfold mkMat4 hurwitzMul
    have hb20 : binom 2 0 = 1 := rfl
    have hb21 : binom 2 1 = 2 := rfl
    have hb22 : binom 2 2 = 1 := rfl
    have hP00 : P_phi (phi4Of q) 0 0 = 1 := rfl
    have hP10 : P_phi (phi4Of q) 1 0 = 0 := rfl
    have hP20 : P_phi (phi4Of q) 2 0 = 0 := rfl
    have hg2 : g4Of q 2 = nthInt q.2 0 := rfl
    simp only [sumNat, hb20, hb21, hb22, hP00, hP10, hP20, hg2]
    have h1 : ((1 : Nat) : Int) = 1 := by omega
    rw [h1, Int.mul_zero, int_zero_mul]
    omega
  have h30 : mkMat4 q ⟨3, by decide⟩ ⟨0, by decide⟩ = nthInt q.2 1 := by
    unfold mkMat4 hurwitzMul
    have hb30 : binom 3 0 = 1 := rfl
    have hb31 : binom 3 1 = 3 := rfl
    have hb32 : binom 3 2 = 3 := rfl
    have hb33 : binom 3 3 = 1 := rfl
    have hP00 : P_phi (phi4Of q) 0 0 = 1 := rfl
    have hP10 : P_phi (phi4Of q) 1 0 = 0 := rfl
    have hP20 : P_phi (phi4Of q) 2 0 = 0 := rfl
    have hP30 : P_phi (phi4Of q) 3 0 = 0 := rfl
    have hg3 : g4Of q 3 = nthInt q.2 1 := rfl
    simp only [sumNat, hb30, hb31, hb32, hb33, hP00, hP10, hP20, hP30, hg3]
    have h1 : ((1 : Nat) : Int) = 1 := by omega
    rw [h1, Int.mul_zero, int_zero_mul]
    omega
  have h21 : mkMat4 q ⟨2, by decide⟩ ⟨1, by decide⟩ = q.1.2 := by
    unfold mkMat4 hurwitzMul
    have hb20 : binom 2 0 = 1 := rfl
    have hb21 : binom 2 1 = 2 := rfl
    have hb22 : binom 2 2 = 1 := rfl
    have hP01 : P_phi (phi4Of q) 0 1 = 0 := rfl
    have hP11 : P_phi (phi4Of q) 1 1 = 1 := divPow_one_col (phi4Of q) rfl 1
    have hP21 : P_phi (phi4Of q) 2 1 = q.1.2 - 2 * q.1.1 := divPow_one_col (phi4Of q) rfl 2
    have hg0 : g4Of q 0 = 1 := rfl
    have hg1 : g4Of q 1 = q.1.1 := rfl
    simp only [sumNat, hb20, hb21, hb22, hP01, hP11, hP21, hg0, hg1]
    have h1 : ((1 : Nat) : Int) = 1 := by omega
    have h2 : ((2 : Nat) : Int) = 2 := by omega
    rw [h1, h2, Int.mul_zero, int_zero_mul]
    omega
  have h31 : mkMat4 q ⟨3, by decide⟩ ⟨1, by decide⟩ = nthInt q.2 2 := by
    unfold mkMat4 hurwitzMul
    have hb30 : binom 3 0 = 1 := rfl
    have hb31 : binom 3 1 = 3 := rfl
    have hb32 : binom 3 2 = 3 := rfl
    have hb33 : binom 3 3 = 1 := rfl
    have hP01 : P_phi (phi4Of q) 0 1 = 0 := rfl
    have hP11 : P_phi (phi4Of q) 1 1 = 1 := divPow_one_col (phi4Of q) rfl 1
    have hP21 : P_phi (phi4Of q) 2 1 = q.1.2 - 2 * q.1.1 := divPow_one_col (phi4Of q) rfl 2
    have hP31 : P_phi (phi4Of q) 3 1 = nthInt q.2 2 - 3 * nthInt q.2 0 - 3 * q.1.1 * (q.1.2 - 2 * q.1.1) :=
      divPow_one_col (phi4Of q) rfl 3
    have hg0 : g4Of q 0 = 1 := rfl
    have hg1 : g4Of q 1 = q.1.1 := rfl
    have hg2 : g4Of q 2 = nthInt q.2 0 := rfl
    simp only [sumNat, hb30, hb31, hb32, hb33, hP01, hP11, hP21, hP31, hg0, hg1, hg2]
    have h1 : ((1 : Nat) : Int) = 1 := by omega
    have h3 : ((3 : Nat) : Int) = 3 := by omega
    rw [h1, h3]
    have hcomm : 3 * (q.1.2 - 2 * q.1.1) * q.1.1 = 3 * q.1.1 * (q.1.2 - 2 * q.1.1) :=
      int_mul_right_comm 3 (q.1.2 - 2 * q.1.1) q.1.1
    rw [int_mul_one, Int.one_mul, int_zero_mul, hcomm]
    omega
  have h32 : mkMat4 q ⟨3, by decide⟩ ⟨2, by decide⟩ = 3 * (q.1.2 - q.1.1) := by
    have hf := subdiag_formula 4 (mkMat4 q) hA (by decide) 2 (by decide)
    have hb : binom 3 2 = 3 := by decide
    rw [hb, h10, h21] at hf
    have h3 : ((2 : Nat) : Int) + 1 = 3 := by omega
    have h3' : ((3 : Nat) : Int) = 3 := by omega
    rw [h3, h3', int_mul_sub, ← Int.mul_assoc 3 2] at hf
    have hf' : mkMat4 q ⟨3, by decide⟩ ⟨2, by decide⟩ =
        3 * q.1.1 + (3 * q.1.2 - 6 * q.1.1) := hf
    rw [hf', int_mul_sub]
    omega
  exact ⟨hA, h10, h20, h30, h21, h31, h32⟩

/-- **Exact Closed Form for `n = 4` on `[1..r]`**:
    `validCount (range1 r) 4 = r^3 * ((r / 3) * r - (r / 3) * (r / 3 + 1) / 2)`. -/
theorem validCount_four_range1 (r : Nat) :
    validCount (range1 r) 4 = r ^ 3 * ((r / 3) * r - triNum (r / 3 + 1)) := by
  let target := prodLists (pairs4 r) (allLists (range1 r) 3)
  let mapped := (validMatrices (range1 r) 4).map (cols01Split 4)
  have hnd_m : mapped.Nodup := by
    refine map_nodup (cols01Split 4) (validMatrices (range1 r) 4)
      (nodup_validMatrices (range1 r) (nodup_range1 r) 4) ?_
    intro M₁ M₂ hM₁ hM₂ heq
    have hA1 := ((mem_validMatrices_iff (range1 r) 4 M₁).mp hM₁).2.2
    have hA2 := ((mem_validMatrices_iff (range1 r) 4 M₂).mp hM₂).2.2
    exact cols01Split_inj 4 (by decide) M₁ M₂ hA1 hA2 heq
  have hnd_t : target.Nodup :=
    nodup_prodLists (pairs4 r) (allLists (range1 r) 3) (nodup_pairs4 r) (nodup_allLists _ (nodup_range1 r) 3)
  have hsub1 : ∀ (q : (Int × Int) × List Int), q ∈ mapped → q ∈ target := by
    intro q hq
    rcases (mem_map_iff (cols01Split 4) (validMatrices (range1 r) 4) q).mp hq with ⟨M, hM, heq⟩
    subst heq
    have hspec := (mem_validMatrices_iff (range1 r) 4 M).mp hM
    have hSub := hspec.2.1
    have hA := hspec.2.2
    unfold cols01Split
    rw [dite_eq_left (by decide : 1 < 4), dite_eq_left (by decide : 2 < 4)]
    rw [mem_prodLists_iff]
    constructor
    · rw [mem_pairs4_iff]
      have ha := (mem_range1_iff r _).mp (hSub ⟨1, by decide⟩ ⟨0, by decide⟩ (by dsimp only; omega))
      have hb := (mem_range1_iff r _).mp (hSub ⟨2, by decide⟩ ⟨1, by decide⟩ (by dsimp only; omega))
      have hf := subdiag_formula 4 M hA (by decide) 2 (by decide)
      have hb32 : binom 3 2 = 3 := by decide
      rw [hb32] at hf
      have h3 : ((2 : Nat) : Int) + 1 = 3 := by omega
      have h3' : ((3 : Nat) : Int) = 3 := by omega
      rw [h3, h3', int_mul_sub, ← Int.mul_assoc 3 2] at hf
      have hf' : M ⟨3, by decide⟩ ⟨2, by decide⟩ =
          3 * M ⟨1, by decide⟩ ⟨0, by decide⟩ +
            (3 * M ⟨2, by decide⟩ ⟨1, by decide⟩ - 6 * M ⟨1, by decide⟩ ⟨0, by decide⟩) := hf
      have hm32 := (mem_range1_iff r _).mp (hSub ⟨3, by decide⟩ ⟨2, by decide⟩ (by dsimp only; omega))
      have heq32 : M ⟨3, by decide⟩ ⟨2, by decide⟩ =
          3 * (M ⟨2, by decide⟩ ⟨1, by decide⟩ - M ⟨1, by decide⟩ ⟨0, by decide⟩) := by
        rw [hf', int_mul_sub]
        omega
      rw [heq32] at hm32
      exact ⟨ha, hb, hm32⟩
    · refine (mem_allLists_iff (range1 r) 3 _).mpr ⟨?_, ?_⟩
      · rw [List.length_append, colSlice_length, colSlice_length]
      · intro x hx
        simp only [List.mem_append] at hx
        cases hx with
        | inl hx0 => exact mem_colSlice_subdiagIn (range1 r) 4 M hSub 0 2 2 (by decide) (by decide) x hx0
        | inr hx1 => exact mem_colSlice_subdiagIn (range1 r) 4 M hSub 1 3 1 (by decide) (by decide) x hx1
  have hsub2 : ∀ (q : (Int × Int) × List Int), q ∈ target → q ∈ mapped := by
    intro q hq
    have hq' := (mem_prodLists_iff (pairs4 r) (allLists (range1 r) 3) q).mp hq
    have hp := (mem_pairs4_iff r q.1).mp hq'.1
    have hxs := (mem_allLists_iff (range1 r) 3 q.2).mp hq'.2
    have hspec := mkMat4_spec q
    have hA := hspec.1
    have hU := isApproxSub_isUnipotent 4 (mkMat4 q) hA
    have hSub : SubdiagIn 4 (range1 r) (mkMat4 q) := by
      intro i k hki
      rcases i with ⟨i, hi⟩
      rcases k with ⟨k, hk⟩
      dsimp only at hki
      have hn0 : nthInt q.2 0 ∈ range1 r := hxs.2 _ (nthInt_mem_of_lt q.2 0 (by omega))
      have hn1 : nthInt q.2 1 ∈ range1 r := hxs.2 _ (nthInt_mem_of_lt q.2 1 (by omega))
      have hn2 : nthInt q.2 2 ∈ range1 r := hxs.2 _ (nthInt_mem_of_lt q.2 2 (by omega))
      cases i with
      | zero => omega
      | succ i1 =>
        cases i1 with
        | zero =>
          cases k with
          | zero => rw [hspec.2.1]; exact (mem_range1_iff r _).mpr hp.1
          | succ _ => omega
        | succ i2 =>
          cases i2 with
          | zero =>
            cases k with
            | zero => rw [hspec.2.2.1]; exact hn0
            | succ k1 =>
              cases k1 with
              | zero => rw [hspec.2.2.2.2.1]; exact (mem_range1_iff r _).mpr hp.2.1
              | succ _ => omega
          | succ i3 =>
            cases i3 with
            | zero =>
              cases k with
              | zero => rw [hspec.2.2.2.1]; exact hn1
              | succ k1 =>
                cases k1 with
                | zero => rw [hspec.2.2.2.2.2.1]; exact hn2
                | succ k2 =>
                  cases k2 with
                  | zero => rw [hspec.2.2.2.2.2.2]; exact (mem_range1_iff r _).mpr hp.2.2
                  | succ _ => omega
            | succ _ => omega
    have hM_mem : mkMat4 q ∈ validMatrices (range1 r) 4 :=
      (mem_validMatrices_iff (range1 r) 4 (mkMat4 q)).mpr ⟨hU, hSub, hA⟩
    have hsplit_eq : cols01Split 4 (mkMat4 q) = q := by
      unfold cols01Split
      rw [dite_eq_left (by decide : 1 < 4), dite_eq_left (by decide : 2 < 4)]
      change ((mkMat4 q ⟨1, by decide⟩ ⟨0, by decide⟩, mkMat4 q ⟨2, by decide⟩ ⟨1, by decide⟩),
        colSlice 4 (mkMat4 q) 0 2 2 ++ colSlice 4 (mkMat4 q) 1 3 1) = q
      have h12 : (mkMat4 q ⟨1, by decide⟩ ⟨0, by decide⟩, mkMat4 q ⟨2, by decide⟩ ⟨1, by decide⟩) = q.1 := by
        rw [hspec.2.1, hspec.2.2.2.2.1]
      have htail : colSlice 4 (mkMat4 q) 0 2 2 ++ colSlice 4 (mkMat4 q) 1 3 1 = q.2 := by
        apply list_eq_of_nthInt
        · rw [List.length_append, colSlice_length, colSlice_length, hxs.1]
        · intro k hk
          rw [List.length_append, colSlice_length, colSlice_length] at hk
          cases k with
          | zero =>
            rw [nthInt_append_lt _ _ 0 (by rw [colSlice_length]; decide)]
            rw [nthInt_colSlice 4 (mkMat4 q) 0 2 2 0 (by decide) (by decide) (by decide)]
            exact hspec.2.2.1
          | succ k1 =>
            cases k1 with
            | zero =>
              rw [nthInt_append_lt _ _ 1 (by rw [colSlice_length]; decide)]
              rw [nthInt_colSlice 4 (mkMat4 q) 0 2 2 1 (by decide) (by decide) (by decide)]
              exact hspec.2.2.2.1
            | succ k2 =>
              cases k2 with
              | zero =>
                rw [nthInt_append_ge _ _ 2 (by rw [colSlice_length]; decide)]
                rw [colSlice_length]
                rw [nthInt_colSlice 4 (mkMat4 q) 1 3 1 0 (by decide) (by decide) (by decide)]
                exact hspec.2.2.2.2.2.1
              | succ _ => omega
      exact congr (congrArg Prod.mk h12) htail
    exact (mem_map_iff (cols01Split 4) (validMatrices (range1 r) 4) q).mpr ⟨mkMat4 q, hM_mem, hsplit_eq⟩
  have hle1 := nodup_length_le_of_subset mapped target hnd_m hsub1
  have hle2 := nodup_length_le_of_subset target mapped hnd_t hsub2
  have hlen_m : mapped.length = validCount (range1 r) 4 :=
    length_map' (cols01Split 4) (validMatrices (range1 r) 4)
  have hlen_t : target.length = (pairs4 r).length * r ^ 3 := by
    unfold target
    rw [length_prodLists, length_allLists, length_range1]
  rw [hlen_m, hlen_t] at hle1 hle2
  rw [Nat.mul_comm _ (r ^ 3), length_pairs4] at hle1 hle2
  omega

/-- Exact `5/18` upper bound for `n = 4` on `[1..r]` (asymptotically tight as `r → ∞`). -/
theorem validCount_four_ratio_le (r : Nat) :
    18 * validCount (range1 r) 4 ≤ 5 * r ^ 5 := by
  rw [validCount_four_range1]
  have hdiv := Nat.div_add_mod r 3
  have hmod := Nat.mod_lt r (by decide : 0 < 3)
  let m := r / 3
  let q := r % 3
  have hr : r = 3 * m + q := hdiv.symm
  have h2tri : 2 * triNum (m + 1) = (m + 1) * m := by
    have ht := two_mul_triNum (m + 1)
    have hs : m + 1 - 1 = m := by omega
    rw [hs] at ht
    exact ht
  have htri_le : triNum (m + 1) ≤ m * r := by
    have hm_le : m + 1 ≤ r ∨ m = 0 := by omega
    cases hm_le with
    | inl hmr =>
      have hmul := nat_mul_le_mul_right (m + 1) r m hmr
      rw [Nat.mul_comm r m] at hmul
      omega
    | inr hm0 =>
      change m = 0 at hm0
      rw [hm0, Nat.zero_mul]
      exact Nat.le_refl 0
  let c := m * r - triNum (m + 1)
  have hc_sum : 2 * c + (m + 1) * m = 2 * (m * r) := by
    omega
  have hr_sq : r * r = 9 * (m * m) + 6 * (m * q) + q * q := by
    rw [hr, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    have h1 : 3 * m * (3 * m) = 9 * (m * m) := by
      rw [Nat.mul_assoc 3 m (3 * m), Nat.mul_left_comm m 3 m, ← Nat.mul_assoc 3 3 (m * m)]
    have h2 : 3 * m * q = 3 * (m * q) := Nat.mul_assoc 3 m q
    have h3 : q * (3 * m) = 3 * (m * q) := by
      rw [Nat.mul_comm q (3 * m), Nat.mul_assoc 3 m q]
    rw [h1, h2, h3]
    omega
  have hmr_eq : m * r = 3 * (m * m) + m * q := by
    rw [hr, Nat.mul_add]
    have h1 : m * (3 * m) = 3 * (m * m) := Nat.mul_left_comm m 3 m
    rw [h1]
  have hm1_eq : (m + 1) * m = m * m + m := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hm1_eq, hmr_eq] at hc_sum
  have h18c : 18 * c ≤ 5 * (r * r) := by
    rw [hr_sq]
    omega
  have hmul := nat_mul_le_mul_left (r ^ 3) (18 * c) (5 * (r * r)) h18c
  have hL : r ^ 3 * (18 * c) = 18 * (r ^ 3 * c) := Nat.mul_left_comm (r ^ 3) 18 c
  have hR : r ^ 3 * (5 * (r * r)) = 5 * r ^ 5 := by
    have hp : r ^ 5 = r ^ 3 * (r * r) := by
      have hexp : 5 = 3 + 2 := by decide
      have hp2 : r ^ 2 = r * r := by
        rw [pow_succ', pow_succ', pow_zero', Nat.one_mul]
      rw [hexp, pow_add', hp2]
    rw [hp, Nat.mul_left_comm (r ^ 3) 5 (r * r)]
  rw [hL, hR] at hmul
  exact hmul

end ARXP30012

