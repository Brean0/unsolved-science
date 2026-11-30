/-
  FORM-21546 · Refutation of the Liu-Li Degree-Sequence Conjecture at (n, Delta) = (8, 5)
  Source: Lele Liu and Bo Ning, "Unsolved Problems in Spectral Graph Theory",
          arXiv:2305.10290 (Section 10, lines 610-619 of tex/main.tex).

  Verbatim Conjecture ([Liu-Li2008], Sec. 10):
    Let G(n, Delta) denote the set of graphs attaining the maximum spectral radius
    among all connected nonregular graphs with n vertices and maximum degree Delta.
    "Let 3 <= Delta <= n - 2 and G in G(n, Delta). Then G has degree sequence
     (Delta, ..., Delta, delta), where
       delta = Delta - 1  if n * Delta is odd,
       delta = Delta - 2  if n * Delta is even."

  Formalized Refutation at the minimal Delta = 5 case (n, Delta) = (8, 5):
    - Here 3 <= 5 <= 8 - 2 = 6 and n * Delta = 40 is even, so Liu-Li predicts
      degree sequence (5, 5, 5, 5, 5, 5, 5, 3), denoted HasDegSeq573.
    - Over any LinearOrderedField F (plus concrete witness instance RatQ):
      1. Every simple 8-vertex graph H with HasDegSeq573 H satisfies the Schur test
         with weights (570, 931, 980), giving 10 * quadForm H y <= 49 * normSq y
         for all y : Fin 8 -> F (so every eigenvalue mu of H satisfies mu <= 49/10).
      2. Explicit graph A571 on Fin 8 is connected, nonregular, has Delta = 5 and
         degree sequence (1, 5, 5, 5, 5, 5, 5, 5), and witness vector
         v571 = (10, 59, 59, 58, 58, 58, 58, 49) gives normSq v571 = 22919,
         quadForm A571 v571 = 112342, and 49/10 < 112342/22919.
      3. For any spectral radius functional lam : SimpleGraph 8 -> F satisfying the
         Rayleigh characterization, the candidate class InClass 8 5 is finite and
         nonempty, so G(8, 5) is nonempty, and every G in G(8, 5) satisfies
         49/10 < lam A571 <= lam G, hence cannot have degree sequence (5^7, 3).

  Scope:
    This file settles ONLY the refutation of the Liu-Li Degree-Sequence Conjecture
    ([Liu-Li2008], Sec. 10) at (n, Delta) = (8, 5). It makes no claim regarding
    Conjecture 3 (Liu [Liu2022]), Gregory's Conjecture, or any other Conjectures 1-24
    and Problems 1-11 in arXiv:2305.10290.
-/

namespace UnsolvedScience.FORM21546

/-! ## 1. Classical Indicators & Ordered Fields -/

noncomputable def cind {α : Type} (p : Prop) (a b : α) : α :=
  @ite α p (Classical.propDecidable p) a b

private theorem ite_true_inst {α : Type} {p : Prop} (inst : Decidable p) (h : p) (a b : α) :
    @ite α p inst a b = a := by
  cases inst with
  | isFalse hn => exact False.elim (hn h)
  | isTrue _ => rfl

private theorem ite_false_inst {α : Type} {p : Prop} (inst : Decidable p) (h : ¬ p) (a b : α) :
    @ite α p inst a b = b := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact False.elim (h hp)

private theorem dite_true_inst {α : Type} {p : Prop} (inst : Decidable p) (h : p)
    (t : p → α) (e : ¬ p → α) : @dite α p inst t e = t h := by
  cases inst with
  | isFalse hn => exact False.elim (hn h)
  | isTrue _ => rfl

theorem cind_true {α : Type} {p : Prop} (h : p) (a b : α) : cind p a b = a :=
  ite_true_inst (Classical.propDecidable p) h a b

theorem cind_false {α : Type} {p : Prop} (h : ¬ p) (a b : α) : cind p a b = b :=
  ite_false_inst (Classical.propDecidable p) h a b

theorem cind_iff {α : Type} {p q : Prop} (h : p ↔ q) (a b : α) :
    cind p a b = cind q a b := by
  by_cases hp : p
  · rw [cind_true hp, cind_true (h.mp hp)]
  · rw [cind_false hp, cind_false (fun (hq : q) => hp (h.mpr hq))]

theorem cind_bool {α : Type} (b : Bool) (x y : α) :
    cind (b = true) x y = match b with | true => x | false => y := by
  cases b with
  | true => exact cind_true rfl x y
  | false => exact cind_false (fun (h : false = true) => Bool.noConfusion h) x y

class LinearOrderedField (F : Type) extends
    Zero F, One F, Add F, Sub F, Neg F, Mul F, Div F, LT F, LE F where
  add_assoc : ∀ (a b c : F), (a + b) + c = a + (b + c)
  add_comm : ∀ (a b : F), a + b = b + a
  zero_add : ∀ (a : F), 0 + a = a
  add_left_neg : ∀ (a : F), -a + a = 0
  sub_eq_add_neg : ∀ (a b : F), a - b = a + -b
  mul_assoc : ∀ (a b c : F), (a * b) * c = a * (b * c)
  mul_comm : ∀ (a b : F), a * b = b * a
  one_mul : ∀ (a : F), 1 * a = a
  left_distrib : ∀ (a b c : F), a * (b + c) = a * b + a * c
  div_mul_cancel : ∀ (a b : F), b ≠ 0 → (a / b) * b = a
  mul_div_cancel : ∀ (a b : F), b ≠ 0 → (a * b) / b = a
  le_refl : ∀ (a : F), a ≤ a
  le_trans : ∀ (a b c : F), a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ (a b : F), a ≤ b → b ≤ a → a = b
  le_total : ∀ (a b : F), a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ (a b : F), a < b ↔ (a ≤ b ∧ ¬ b ≤ a)
  add_le_add_left : ∀ (a b : F), a ≤ b → ∀ (c : F), c + a ≤ c + b
  mul_nonneg : ∀ (a b : F), 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  zero_lt_one : (0 : F) < 1

namespace LOF

theorem add_zero {F : Type} [LinearOrderedField F] (a : F) : a + 0 = a := by
  rw [LinearOrderedField.add_comm, LinearOrderedField.zero_add]

theorem add_right_neg {F : Type} [LinearOrderedField F] (a : F) : a + -a = 0 := by
  rw [LinearOrderedField.add_comm, LinearOrderedField.add_left_neg]

theorem add_left_comm {F : Type} [LinearOrderedField F] (a b c : F) :
    a + (b + c) = b + (a + c) := by
  rw [← LinearOrderedField.add_assoc, LinearOrderedField.add_comm a b,
    LinearOrderedField.add_assoc]

theorem add_right_comm {F : Type} [LinearOrderedField F] (a b c : F) :
    (a + b) + c = (a + c) + b := by
  rw [LinearOrderedField.add_assoc, LinearOrderedField.add_comm b c,
    ← LinearOrderedField.add_assoc]

theorem add_add_add_comm {F : Type} [LinearOrderedField F] (a b c d : F) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [LinearOrderedField.add_assoc, add_left_comm b c d, ← LinearOrderedField.add_assoc]

theorem neg_add_cancel_left {F : Type} [LinearOrderedField F] (a b : F) :
    -a + (a + b) = b := by
  rw [← LinearOrderedField.add_assoc, LinearOrderedField.add_left_neg,
    LinearOrderedField.zero_add]

theorem add_left_cancel {F : Type} [LinearOrderedField F] {a b c : F}
    (h : c + a = c + b) : a = b := by
  have h1 : -c + (c + a) = -c + (c + b) := congrArg (fun (x : F) => -c + x) h
  rw [neg_add_cancel_left, neg_add_cancel_left] at h1
  exact h1

theorem mul_one {F : Type} [LinearOrderedField F] (a : F) : a * 1 = a := by
  rw [LinearOrderedField.mul_comm, LinearOrderedField.one_mul]

theorem right_distrib {F : Type} [LinearOrderedField F] (a b c : F) :
    (a + b) * c = a * c + b * c := by
  rw [LinearOrderedField.mul_comm, LinearOrderedField.left_distrib,
    LinearOrderedField.mul_comm c a, LinearOrderedField.mul_comm c b]

theorem mul_left_comm {F : Type} [LinearOrderedField F] (a b c : F) :
    a * (b * c) = b * (a * c) := by
  rw [← LinearOrderedField.mul_assoc, LinearOrderedField.mul_comm a b,
    LinearOrderedField.mul_assoc]

theorem mul_right_comm {F : Type} [LinearOrderedField F] (a b c : F) :
    (a * b) * c = (a * c) * b := by
  rw [LinearOrderedField.mul_assoc, LinearOrderedField.mul_comm b c,
    ← LinearOrderedField.mul_assoc]

theorem zero_mul {F : Type} [LinearOrderedField F] (a : F) : 0 * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a + 0 := by
    calc 0 * a + 0 * a = (0 + 0) * a := (right_distrib 0 0 a).symm
      _ = 0 * a := by rw [LinearOrderedField.zero_add]
      _ = 0 * a + 0 := (add_zero (0 * a)).symm
  exact add_left_cancel h

theorem mul_zero {F : Type} [LinearOrderedField F] (a : F) : a * 0 = 0 := by
  rw [LinearOrderedField.mul_comm, zero_mul]

theorem neg_mul {F : Type} [LinearOrderedField F] (a b : F) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = a * b + -(a * b) := by
    calc a * b + (-a) * b = (a + -a) * b := (right_distrib a (-a) b).symm
      _ = 0 * b := by rw [add_right_neg]
      _ = 0 := zero_mul b
      _ = a * b + -(a * b) := (add_right_neg (a * b)).symm
  exact add_left_cancel h

theorem mul_neg {F : Type} [LinearOrderedField F] (a b : F) : a * (-b) = -(a * b) := by
  rw [LinearOrderedField.mul_comm, neg_mul, LinearOrderedField.mul_comm]

theorem neg_neg {F : Type} [LinearOrderedField F] (a : F) : -(-a) = a := by
  have h : -a + -(-a) = -a + a := by
    rw [add_right_neg, LinearOrderedField.add_left_neg]
  exact add_left_cancel h

theorem neg_zero {F : Type} [LinearOrderedField F] : -(0 : F) = 0 := by
  have h : (0 : F) + -(0 : F) = 0 + 0 := by
    rw [add_right_neg, LinearOrderedField.zero_add]
  exact add_left_cancel h

theorem neg_add {F : Type} [LinearOrderedField F] (a b : F) : -(a + b) = -a + -b := by
  have h : (a + b) + -(a + b) = (a + b) + (-a + -b) := by
    calc (a + b) + -(a + b) = 0 := add_right_neg (a + b)
      _ = (a + -a) + (b + -b) := by rw [add_right_neg, add_right_neg, add_zero]
      _ = (a + b) + (-a + -b) := add_add_add_comm a (-a) b (-b)
  exact add_left_cancel h

theorem sub_mul {F : Type} [LinearOrderedField F] (a b c : F) :
    (a - b) * c = a * c - b * c := by
  rw [LinearOrderedField.sub_eq_add_neg, right_distrib, neg_mul,
    ← LinearOrderedField.sub_eq_add_neg]

theorem mul_sub {F : Type} [LinearOrderedField F] (a b c : F) :
    a * (b - c) = a * b - a * c := by
  rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.left_distrib, mul_neg,
    ← LinearOrderedField.sub_eq_add_neg]

theorem sub_add_sub_cancel {F : Type} [LinearOrderedField F] (a b c : F) :
    (a - b) + (b - c) = a - c := by
  rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.sub_eq_add_neg,
    LinearOrderedField.sub_eq_add_neg, LinearOrderedField.add_assoc,
    neg_add_cancel_left]

theorem mul_right_cancel {F : Type} [LinearOrderedField F] {a b c : F}
    (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  calc a = (a * c) / c := (LinearOrderedField.mul_div_cancel a c hc).symm
    _ = (b * c) / c := congrArg (fun (x : F) => x / c) h
    _ = b := LinearOrderedField.mul_div_cancel b c hc

theorem mul_div_assoc' {F : Type} [LinearOrderedField F] (a b c : F) (hc : c ≠ 0) :
    (a * b) / c = a * (b / c) := by
  apply mul_right_cancel hc
  rw [LinearOrderedField.div_mul_cancel (a * b) c hc,
    LinearOrderedField.mul_assoc, LinearOrderedField.div_mul_cancel b c hc]

theorem div_mul_comm' {F : Type} [LinearOrderedField F] (a b c : F) (hc : c ≠ 0) :
    (a / c) * b = a * (b / c) := by
  apply mul_right_cancel hc
  rw [LinearOrderedField.mul_comm (a / c) b, LinearOrderedField.mul_assoc,
    LinearOrderedField.div_mul_cancel a c hc, LinearOrderedField.mul_assoc,
    LinearOrderedField.div_mul_cancel b c hc, LinearOrderedField.mul_comm b a]

theorem zero_div {F : Type} [LinearOrderedField F] (b : F) (hb : b ≠ 0) :
    (0 : F) / b = 0 := by
  calc (0 : F) / b = (0 * b) / b := by rw [zero_mul]
    _ = 0 := LinearOrderedField.mul_div_cancel 0 b hb

theorem le_of_lt {F : Type} [LinearOrderedField F] {a b : F} (h : a < b) : a ≤ b :=
  ((LinearOrderedField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {F : Type} [LinearOrderedField F] {a b : F} (h : a < b) : ¬ b ≤ a :=
  ((LinearOrderedField.lt_iff_le_not_le a b).mp h).2

theorem ne_of_gt {F : Type} [LinearOrderedField F] {a b : F} (h : a < b) : b ≠ a := by
  intro heq
  apply not_le_of_lt h
  rw [heq]
  exact LinearOrderedField.le_refl a

theorem lt_of_lt_of_le {F : Type} [LinearOrderedField F] {a b c : F}
    (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [LinearOrderedField.lt_iff_le_not_le]
  constructor
  · exact LinearOrderedField.le_trans a b c (le_of_lt hab) hbc
  · intro hca
    exact not_le_of_lt hab (LinearOrderedField.le_trans b c a hbc hca)

theorem lt_of_le_of_lt {F : Type} [LinearOrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [LinearOrderedField.lt_iff_le_not_le]
  constructor
  · exact LinearOrderedField.le_trans a b c hab (le_of_lt hbc)
  · intro hca
    exact not_le_of_lt hbc (LinearOrderedField.le_trans c a b hca hab)

theorem add_le_add_right {F : Type} [LinearOrderedField F] {a b : F}
    (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [LinearOrderedField.add_comm a c, LinearOrderedField.add_comm b c]
  exact LinearOrderedField.add_le_add_left a b h c

theorem add_le_add {F : Type} [LinearOrderedField F] {a b c d : F}
    (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  LinearOrderedField.le_trans (a + c) (b + c) (b + d)
    (add_le_add_right h1 c) (LinearOrderedField.add_le_add_left c d h2 b)

theorem add_lt_add_left {F : Type} [LinearOrderedField F] {a b : F}
    (h : a < b) (c : F) : c + a < c + b := by
  rw [LinearOrderedField.lt_iff_le_not_le]
  constructor
  · exact LinearOrderedField.add_le_add_left a b (le_of_lt h) c
  · intro hba
    apply not_le_of_lt h
    have h1 : -c + (c + b) ≤ -c + (c + a) :=
      LinearOrderedField.add_le_add_left (c + b) (c + a) hba (-c)
    rw [neg_add_cancel_left, neg_add_cancel_left] at h1
    exact h1

theorem add_lt_add_of_le_of_lt {F : Type} [LinearOrderedField F] {a b c d : F}
    (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_lt_of_le {F : Type} [LinearOrderedField F] {a b c d : F}
    (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  rw [LinearOrderedField.add_comm a c, LinearOrderedField.add_comm b d]
  exact add_lt_add_of_le_of_lt h2 h1

theorem sub_nonneg_of_le {F : Type} [LinearOrderedField F] {a b : F} (h : a ≤ b) :
    0 ≤ b - a := by
  have h1 : a + -a ≤ b + -a := add_le_add_right h (-a)
  rw [add_right_neg, ← LinearOrderedField.sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {F : Type} [LinearOrderedField F] {a b : F} (h : 0 ≤ b - a) :
    a ≤ b := by
  have h1 : 0 + a ≤ (b - a) + a := add_le_add_right h a
  rw [LinearOrderedField.zero_add, LinearOrderedField.sub_eq_add_neg,
    LinearOrderedField.add_assoc, LinearOrderedField.add_left_neg, add_zero] at h1
  exact h1

theorem sq_nonneg {F : Type} [LinearOrderedField F] (a : F) : 0 ≤ a * a := by
  cases LinearOrderedField.le_total 0 a with
  | inl ha => exact LinearOrderedField.mul_nonneg a a ha ha
  | inr ha =>
    have hna : 0 ≤ -a := by
      have h1 : a + -a ≤ 0 + -a := add_le_add_right ha (-a)
      rw [add_right_neg, LinearOrderedField.zero_add] at h1
      exact h1
    have hsq : 0 ≤ (-a) * (-a) := LinearOrderedField.mul_nonneg (-a) (-a) hna hna
    rw [neg_mul, mul_neg, neg_neg] at hsq
    exact hsq

theorem mul_pos {F : Type} [LinearOrderedField F] {a b : F}
    (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [LinearOrderedField.lt_iff_le_not_le]
  constructor
  · exact LinearOrderedField.mul_nonneg a b (le_of_lt ha) (le_of_lt hb)
  · intro hab
    have h0 : a * b = 0 :=
      LinearOrderedField.le_antisymm (a * b) 0 hab
        (LinearOrderedField.mul_nonneg a b (le_of_lt ha) (le_of_lt hb))
    have ha0 : a = 0 := by
      calc a = (a * b) / b := (LinearOrderedField.mul_div_cancel a b (ne_of_gt hb)).symm
        _ = 0 / b := by rw [h0]
        _ = 0 := zero_div b (ne_of_gt hb)
    exact ne_of_gt ha ha0

theorem mul_le_mul_of_nonneg_right {F : Type} [LinearOrderedField F] {a b c : F}
    (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  apply le_of_sub_nonneg
  rw [← sub_mul]
  exact LinearOrderedField.mul_nonneg (b - a) c (sub_nonneg_of_le hab) hc

theorem mul_lt_mul_of_pos_right {F : Type} [LinearOrderedField F] {a b c : F}
    (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [LinearOrderedField.lt_iff_le_not_le]
  constructor
  · exact mul_le_mul_of_nonneg_right (le_of_lt hab) (le_of_lt hc)
  · intro hba
    apply not_le_of_lt hab
    have hsubp : 0 < b - a := by
      rw [LinearOrderedField.lt_iff_le_not_le]
      exact ⟨sub_nonneg_of_le (le_of_lt hab), fun (hz : b - a ≤ 0) =>
        not_le_of_lt hab (by
          have h1 : (b - a) + a ≤ 0 + a := add_le_add_right hz a
          rw [LinearOrderedField.zero_add, LinearOrderedField.sub_eq_add_neg,
            LinearOrderedField.add_assoc, LinearOrderedField.add_left_neg, add_zero] at h1
          exact h1)⟩
    have hp : 0 < (b - a) * c := mul_pos hsubp hc
    rw [sub_mul] at hp
    have h0 : b * c - a * c ≤ 0 := by
      have h1 := add_le_add_right hba (-(a * c))
      rw [add_right_neg, ← LinearOrderedField.sub_eq_add_neg] at h1
      exact h1
    exact False.elim (not_le_of_lt hp h0)

theorem le_of_mul_le_mul_right {F : Type} [LinearOrderedField F] {a b c : F}
    (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  cases LinearOrderedField.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases heq : a = b
    · rw [heq]; exact LinearOrderedField.le_refl b
    · have hlt : b < a := by
        rw [LinearOrderedField.lt_iff_le_not_le]
        exact ⟨hba, fun (hab : a ≤ b) => heq (LinearOrderedField.le_antisymm a b hab hba)⟩
      exact False.elim (not_le_of_lt (mul_lt_mul_of_pos_right hlt hc) h)

theorem lt_of_mul_lt_mul_right {F : Type} [LinearOrderedField F] {a b c : F}
    (h : a * c < b * c) (hc : 0 < c) : a < b := by
  rw [LinearOrderedField.lt_iff_le_not_le]
  constructor
  · exact le_of_mul_le_mul_right (le_of_lt h) hc
  · intro hba
    exact not_le_of_lt h (mul_le_mul_of_nonneg_right hba (le_of_lt hc))

theorem div_nonneg {F : Type} [LinearOrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  apply le_of_mul_le_mul_right _ hb
  rw [zero_mul, LinearOrderedField.div_mul_cancel a b (ne_of_gt hb)]
  exact ha

theorem div_le_iff {F : Type} [LinearOrderedField F] {a b c : F} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [LinearOrderedField.div_mul_cancel a c (ne_of_gt hc)] at h1
    exact h1
  · intro h
    apply le_of_mul_le_mul_right _ hc
    rw [LinearOrderedField.div_mul_cancel a c (ne_of_gt hc)]
    exact h

theorem lt_div_iff {F : Type} [LinearOrderedField F] {a b c : F} (hc : 0 < c) :
    a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [LinearOrderedField.div_mul_cancel b c (ne_of_gt hc)] at h1
    exact h1
  · intro h
    apply lt_of_mul_lt_mul_right _ hc
    rw [LinearOrderedField.div_mul_cancel b c (ne_of_gt hc)]
    exact h

def natCast {F : Type} [LinearOrderedField F] : Nat → F
  | 0 => 0
  | n + 1 => natCast n + 1

theorem natCast_zero {F : Type} [LinearOrderedField F] : (natCast 0 : F) = 0 := rfl

theorem natCast_one {F : Type} [LinearOrderedField F] : (natCast 1 : F) = 1 :=
  LinearOrderedField.zero_add (1 : F)

theorem natCast_add {F : Type} [LinearOrderedField F] (a b : Nat) :
    (natCast (a + b) : F) = natCast a + natCast b := by
  induction b with
  | zero => rw [Nat.add_zero, natCast_zero, add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc]
    dsimp only [natCast]
    rw [ih, LinearOrderedField.add_assoc]

theorem natCast_mul {F : Type} [LinearOrderedField F] (a b : Nat) :
    (natCast (a * b) : F) = natCast a * natCast b := by
  induction b with
  | zero => rw [Nat.mul_zero, natCast_zero, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih]
    dsimp only [natCast]
    rw [LinearOrderedField.left_distrib, mul_one]

theorem natCast_nonneg {F : Type} [LinearOrderedField F] (n : Nat) :
    (0 : F) ≤ natCast n := by
  induction n with
  | zero => exact LinearOrderedField.le_refl 0
  | succ k ih =>
    exact LinearOrderedField.le_trans 0 (natCast k) (natCast k + 1) ih
      (le_of_lt (by
        have h : (natCast k : F) + 0 < natCast k + 1 :=
          add_lt_add_left LinearOrderedField.zero_lt_one (natCast k)
        rw [add_zero] at h
        exact h))

theorem natCast_pos_of_pos {F : Type} [LinearOrderedField F] {n : Nat} (hn : 0 < n) :
    (0 : F) < natCast n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 hn)
  | succ k =>
    have h : (0 : F) + 0 < natCast k + 1 :=
      add_lt_add_of_le_of_lt (natCast_nonneg (F := F) k) LinearOrderedField.zero_lt_one
    rw [LinearOrderedField.zero_add] at h
    exact h

theorem natCast_strictMono {F : Type} [LinearOrderedField F] {a b : Nat} (h : a < b) :
    (natCast a : F) < natCast b := by
  have hk : ∃ (k : Nat), a + (k + 1) = b := ⟨b - a - 1, by omega⟩
  cases hk with
  | intro k hk =>
    rw [← hk, natCast_add]
    have hpos : (0 : F) < natCast (k + 1) := natCast_pos_of_pos (Nat.zero_lt_succ k)
    have h0 : (natCast a : F) + 0 < natCast a + natCast (k + 1) :=
      add_lt_add_left hpos (natCast a)
    rw [add_zero] at h0
    exact h0

end LOF

/-! ## 2. Concrete LinearOrderedField Witness: RatQ -/

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      cases m with
      | zero =>
        change (0 : Int) < 0 at ha
        omega
      | succ m' =>
        cases n with
        | zero =>
          change (0 : Int) < 0 at hb
          omega
        | succ n' =>
          have hpos : 0 < (m' + 1) * (n' + 1) := Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos n')
          change (0 : Int) < (((m' + 1) * (n' + 1) : Nat) : Int)
          omega
    | negSucc _ => omega
  | negSucc _ => omega

private theorem int_mul_lt_mul_of_pos_right {a b c : Int} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have hdiff : 0 < b + -a := by omega
  have hp : 0 < (b + -a) * c := int_mul_pos hdiff hc
  rw [Int.add_mul, Int.neg_mul] at hp
  omega

private theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  by_cases hc0 : c = 0
  · rw [hc0, Int.mul_zero, Int.mul_zero]; omega
  · have hcpos : 0 < c := by omega
    by_cases hab0 : a = b
    · rw [hab0]; omega
    · have hlt : a < b := by omega
      have hltm := int_mul_lt_mul_of_pos_right hlt hcpos
      omega

private theorem int_mul_right_cancel_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) :
    a = b := by
  by_cases hab : a < b
  · exact False.elim (by have hlt := int_mul_lt_mul_of_pos_right hab hc; omega)
  · by_cases hba : b < a
    · exact False.elim (by have hlt := int_mul_lt_mul_of_pos_right hba hc; omega)
    · omega

private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem int_mul_right_comm (a b c : Int) : (a * b) * c = (a * c) * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

private theorem int_mul_four (x y z w : Int) : (x * y) * (z * w) = (x * z) * (y * w) := by
  rw [Int.mul_assoc, int_mul_left_comm y z w, ← Int.mul_assoc]

structure RawRat where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RawRat

def equiv (a b : RawRat) : Prop := a.num * b.den = b.num * a.den

theorem equiv_refl (a : RawRat) : equiv a a := rfl

theorem equiv_of_eq {a b : RawRat} (hn : a.num = b.num) (hd : a.den = b.den) : equiv a b := by
  unfold equiv
  rw [hn, hd]

theorem equiv_trans {a b c : RawRat} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  apply int_mul_right_cancel_pos b.den_pos
  calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := int_mul_right_comm a.num c.den b.den
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := int_mul_right_comm b.num a.den c.den
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = (c.num * a.den) * b.den := int_mul_right_comm c.num b.den a.den

def zero : RawRat := ⟨0, 1, by omega⟩
def one : RawRat := ⟨1, 1, by omega⟩

def add (a b : RawRat) : RawRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, int_mul_pos a.den_pos b.den_pos⟩

def neg (a : RawRat) : RawRat := ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, int_mul_pos a.den_pos b.den_pos⟩

private theorem int_ofNat_succ_pos (k : Nat) : (0 : Int) < Int.ofNat (k + 1) := by
  change (0 : Int) < ((k + 1 : Nat) : Int)
  omega

def inv (a : RawRat) : RawRat :=
  match a.num with
  | Int.ofNat 0 => ⟨0, 1, by omega⟩
  | Int.ofNat (k + 1) => ⟨a.den, Int.ofNat (k + 1), int_ofNat_succ_pos k⟩
  | Int.negSucc k => ⟨-a.den, -(Int.negSucc k), by omega⟩

def le (a b : RawRat) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : RawRat) : Prop := a.num * b.den < b.num * a.den

theorem add_equiv {a₁ a₂ b₁ b₂ : RawRat} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (add a₁ b₁) (add a₂ b₂) := by
  unfold equiv add
  dsimp only []
  rw [Int.add_mul, Int.add_mul]
  have h1 : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
    rw [int_mul_four a₁.num b₁.den a₂.den b₂.den, ha, Int.mul_comm b₁.den b₂.den,
      int_mul_four a₂.num a₁.den b₂.den b₁.den]
  have h2 : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
    rw [Int.mul_comm a₂.den b₂.den, int_mul_four b₁.num a₁.den b₂.den a₂.den, hb,
      Int.mul_comm a₁.den a₂.den, int_mul_four b₂.num b₁.den a₂.den a₁.den,
      Int.mul_comm b₁.den a₁.den]
  rw [h1, h2]

theorem neg_equiv {a b : RawRat} (h : equiv a b) : equiv (neg a) (neg b) := by
  unfold equiv neg
  dsimp only []
  rw [Int.neg_mul, Int.neg_mul, h]

theorem mul_equiv {a₁ a₂ b₁ b₂ : RawRat} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (mul a₁ b₁) (mul a₂ b₂) := by
  unfold equiv mul
  dsimp only []
  rw [int_mul_four a₁.num b₁.num a₂.den b₂.den, ha, hb,
    int_mul_four a₂.num a₁.den b₂.num b₁.den]

theorem inv_equiv {a b : RawRat} (h : equiv a b) : equiv (inv a) (inv b) := by
  unfold equiv at h
  unfold inv equiv
  cases ha : a.num with
  | ofNat m =>
    cases m with
    | zero =>
      have ha0 : a.num = 0 := ha
      rw [ha0, Int.zero_mul] at h
      have hb0 : b.num = 0 := int_mul_right_cancel_pos a.den_pos (by rw [← h, Int.zero_mul])
      rw [hb0]
    | succ k =>
      have hap : 0 < b.num * a.den := by
        have hak : a.num = ((k + 1 : Nat) : Int) := ha
        rw [← h]; exact int_mul_pos (by rw [hak]; omega) b.den_pos
      cases hb : b.num with
      | ofNat n =>
        cases n with
        | zero =>
          have hb0 : b.num = 0 := hb
          rw [hb0, Int.zero_mul] at hap; omega
        | succ l =>
          dsimp only []
          rw [← ha, ← hb, Int.mul_comm a.den b.num, Int.mul_comm b.den a.num]
          exact h.symm
      | negSucc l =>
        have hneg : 0 < (-b.num) * a.den := int_mul_pos (by rw [hb]; omega) a.den_pos
        rw [Int.neg_mul] at hneg
        omega
  | negSucc k =>
    have han : b.num * a.den < 0 := by
      have hp : 0 < (-a.num) * b.den := int_mul_pos (by rw [ha]; omega) b.den_pos
      rw [Int.neg_mul, h] at hp
      omega
    cases hb : b.num with
    | ofNat n =>
      have hnn : 0 ≤ b.num * a.den := by
        cases n with
        | zero =>
          have hb0 : b.num = 0 := hb
          rw [hb0, Int.zero_mul]; omega
        | succ l =>
          have hbl : b.num = ((l + 1 : Nat) : Int) := hb
          exact Int.le_of_lt (int_mul_pos (by rw [hbl]; omega) a.den_pos)
      omega
    | negSucc l =>
      dsimp only []
      rw [← ha, ← hb]
      have hneg : (-a.den) * (-b.num) = a.den * b.num := by
        rw [Int.neg_mul, Int.mul_neg]; omega
      have hneg2 : (-b.den) * (-a.num) = b.den * a.num := by
        rw [Int.neg_mul, Int.mul_neg]; omega
      rw [hneg, hneg2, Int.mul_comm a.den b.num, Int.mul_comm b.den a.num]
      exact h.symm

theorem le_equiv {a₁ a₂ b₁ b₂ : RawRat} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    le a₁ b₁ ↔ le a₂ b₂ := by
  unfold le
  have hd1 : 0 < a₁.den * b₁.den := int_mul_pos a₁.den_pos b₁.den_pos
  have hd2 : 0 < a₂.den * b₂.den := int_mul_pos a₂.den_pos b₂.den_pos
  have lhs_eq : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
    rw [int_mul_four a₁.num b₁.den a₂.den b₂.den, ha, Int.mul_comm b₁.den b₂.den,
      int_mul_four a₂.num a₁.den b₂.den b₁.den]
  have rhs_eq : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
    rw [Int.mul_comm a₂.den b₂.den, int_mul_four b₁.num a₁.den b₂.den a₂.den, hb,
      Int.mul_comm a₁.den a₂.den, int_mul_four b₂.num b₁.den a₂.den a₁.den,
      Int.mul_comm b₁.den a₁.den]
  constructor
  · intro h
    have hmul := int_mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
    rw [lhs_eq, rhs_eq] at hmul
    by_cases hbad : b₂.num * a₂.den < a₂.num * b₂.den
    · exact False.elim (by have hlt := int_mul_lt_mul_of_pos_right hbad hd1; omega)
    · omega
  · intro h
    have hmul := int_mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)
    rw [← lhs_eq, ← rhs_eq] at hmul
    by_cases hbad : b₁.num * a₁.den < a₁.num * b₁.den
    · exact False.elim (by have hlt := int_mul_lt_mul_of_pos_right hbad hd2; omega)
    · omega

theorem lt_equiv {a₁ a₂ b₁ b₂ : RawRat} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    lt a₁ b₁ ↔ lt a₂ b₂ := by
  have heq := le_equiv hb ha
  unfold lt
  unfold le at heq
  omega

end RawRat

abbrev RatQ : Type := Quot RawRat.equiv

private def liftQ1 (f : RawRat → RawRat)
    (hf : ∀ (a b : RawRat), RawRat.equiv a b → RawRat.equiv (f a) (f b)) : RatQ → RatQ :=
  Quot.lift (fun (a : RawRat) => Quot.mk RawRat.equiv (f a))
    (fun (a b : RawRat) (h : RawRat.equiv a b) => Quot.sound (hf a b h))

private def liftQ2 (g : RawRat → RawRat → RawRat)
    (hg : ∀ (a₁ a₂ b₁ b₂ : RawRat), RawRat.equiv a₁ a₂ → RawRat.equiv b₁ b₂ →
      RawRat.equiv (g a₁ b₁) (g a₂ b₂)) : RatQ → RatQ → RatQ :=
  Quot.lift
    (fun (a : RawRat) => Quot.lift (fun (b : RawRat) => Quot.mk RawRat.equiv (g a b))
      (fun (b₁ b₂ : RawRat) (hb : RawRat.equiv b₁ b₂) =>
        Quot.sound (hg a a b₁ b₂ (RawRat.equiv_refl a) hb)))
    (fun (a₁ a₂ : RawRat) (ha : RawRat.equiv a₁ a₂) =>
      funext (Quot.ind
        (fun (b : RawRat) => Quot.sound (hg a₁ a₂ b b ha (RawRat.equiv_refl b)))))

private def liftRelQ2 (r : RawRat → RawRat → Prop)
    (hr : ∀ (a₁ a₂ b₁ b₂ : RawRat), RawRat.equiv a₁ a₂ → RawRat.equiv b₁ b₂ →
      (r a₁ b₁ ↔ r a₂ b₂)) : RatQ → RatQ → Prop :=
  Quot.lift
    (fun (a : RawRat) => Quot.lift (fun (b : RawRat) => r a b)
      (fun (b₁ b₂ : RawRat) (hb : RawRat.equiv b₁ b₂) =>
        propext (hr a a b₁ b₂ (RawRat.equiv_refl a) hb)))
    (fun (a₁ a₂ : RawRat) (ha : RawRat.equiv a₁ a₂) =>
      funext (Quot.ind
        (fun (b : RawRat) => propext (hr a₁ a₂ b b ha (RawRat.equiv_refl b)))))

instance : Zero RatQ := ⟨Quot.mk RawRat.equiv RawRat.zero⟩
instance : One RatQ := ⟨Quot.mk RawRat.equiv RawRat.one⟩
instance : Add RatQ := ⟨liftQ2 RawRat.add (fun _ _ _ _ ha hb => RawRat.add_equiv ha hb)⟩
instance : Neg RatQ := ⟨liftQ1 RawRat.neg (fun _ _ h => RawRat.neg_equiv h)⟩
instance : Sub RatQ := ⟨fun (x y : RatQ) => x + -y⟩
instance : Mul RatQ := ⟨liftQ2 RawRat.mul (fun _ _ _ _ ha hb => RawRat.mul_equiv ha hb)⟩
private def invQ : RatQ → RatQ := liftQ1 RawRat.inv (fun _ _ h => RawRat.inv_equiv h)
instance : Div RatQ := ⟨fun (x y : RatQ) => x * invQ y⟩
instance : LE RatQ := ⟨liftRelQ2 RawRat.le (fun _ _ _ _ ha hb => RawRat.le_equiv ha hb)⟩
instance : LT RatQ := ⟨liftRelQ2 RawRat.lt (fun _ _ _ _ ha hb => RawRat.lt_equiv ha hb)⟩

private theorem raw_mul_inv_cancel (a : RawRat) (ha : a.num ≠ 0) :
    RawRat.equiv (RawRat.mul (RawRat.inv a) a) RawRat.one := by
  unfold RawRat.inv RawRat.mul RawRat.equiv RawRat.one
  cases hnum : a.num with
  | ofNat m =>
    cases m with
    | zero => exact False.elim (ha hnum)
    | succ k =>
      dsimp only []
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
  | negSucc k =>
    dsimp only []
    rw [Int.mul_one, Int.one_mul, ← hnum, Int.neg_mul, Int.neg_mul, Int.mul_comm a.den a.num]

private theorem raw_distrib_term (a_num b_num a_den b_den c_den : Int) :
    (a_num * (b_num * c_den)) * ((a_den * b_den) * (a_den * c_den)) =
      ((a_num * b_num) * (a_den * c_den)) * (a_den * (b_den * c_den)) := by
  have hden : (a_den * b_den) * (a_den * c_den) = a_den * (a_den * (b_den * c_den)) := by
    rw [int_mul_four a_den b_den a_den c_den, Int.mul_assoc]
  rw [hden, ← Int.mul_assoc (a_num * (b_num * c_den)) a_den (a_den * (b_den * c_den))]
  congr 1
  rw [← Int.mul_assoc a_num b_num c_den, Int.mul_assoc (a_num * b_num) c_den a_den,
    Int.mul_comm c_den a_den]

private theorem ratQ_zero_eq : (0 : RatQ) = Quot.mk RawRat.equiv RawRat.zero := rfl
private theorem ratQ_one_eq : (1 : RatQ) = Quot.mk RawRat.equiv RawRat.one := rfl
private theorem ratQ_add_mk (a b : RawRat) :
    Quot.mk RawRat.equiv a + Quot.mk RawRat.equiv b = Quot.mk RawRat.equiv (RawRat.add a b) := rfl
private theorem ratQ_neg_mk (a : RawRat) :
    -(Quot.mk RawRat.equiv a) = Quot.mk RawRat.equiv (RawRat.neg a) := rfl
private theorem ratQ_mul_mk (a b : RawRat) :
    Quot.mk RawRat.equiv a * Quot.mk RawRat.equiv b = Quot.mk RawRat.equiv (RawRat.mul a b) := rfl
private theorem ratQ_div_mk (a b : RawRat) :
    Quot.mk RawRat.equiv a / Quot.mk RawRat.equiv b =
      Quot.mk RawRat.equiv (RawRat.mul a (RawRat.inv b)) := rfl
private theorem ratQ_le_mk (a b : RawRat) :
    (Quot.mk RawRat.equiv a ≤ Quot.mk RawRat.equiv b) = RawRat.le a b := rfl
private theorem ratQ_lt_mk (a b : RawRat) :
    (Quot.mk RawRat.equiv a < Quot.mk RawRat.equiv b) = RawRat.lt a b := rfl

private theorem ratQ_add_assoc : ∀ (x y z : RatQ), (x + y) + z = x + (y + z) :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => Quot.ind (fun (c : RawRat) => by
    rw [ratQ_add_mk, ratQ_add_mk, ratQ_add_mk, ratQ_add_mk]
    apply Quot.sound
    apply RawRat.equiv_of_eq
    · dsimp only [RawRat.add]
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc a.num b.den c.den,
        int_mul_right_comm b.num a.den c.den, Int.mul_comm a.den b.den,
        ← Int.mul_assoc c.num b.den a.den]
      omega
    · exact Int.mul_assoc a.den b.den c.den)))

private theorem ratQ_add_comm : ∀ (x y : RatQ), x + y = y + x :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => by
    rw [ratQ_add_mk, ratQ_add_mk]
    apply Quot.sound
    apply RawRat.equiv_of_eq
    · dsimp only [RawRat.add]; omega
    · exact Int.mul_comm a.den b.den))

private theorem ratQ_zero_add : ∀ (x : RatQ), (0 : RatQ) + x = x :=
  Quot.ind (fun (a : RawRat) => by
    rw [ratQ_zero_eq, ratQ_add_mk]
    apply Quot.sound
    apply RawRat.equiv_of_eq
    · dsimp only [RawRat.add, RawRat.zero]
      rw [Int.zero_mul, Int.mul_one]; omega
    · dsimp only [RawRat.add, RawRat.zero]; exact Int.one_mul a.den)

private theorem ratQ_add_left_neg : ∀ (x : RatQ), -x + x = 0 :=
  Quot.ind (fun (a : RawRat) => by
    rw [ratQ_neg_mk, ratQ_add_mk, ratQ_zero_eq]
    apply Quot.sound
    unfold RawRat.equiv RawRat.add RawRat.neg RawRat.zero
    dsimp only []
    rw [Int.neg_mul, Int.mul_one, Int.zero_mul]; omega)

private theorem ratQ_mul_assoc : ∀ (x y z : RatQ), (x * y) * z = x * (y * z) :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => Quot.ind (fun (c : RawRat) => by
    rw [ratQ_mul_mk, ratQ_mul_mk, ratQ_mul_mk, ratQ_mul_mk]
    apply Quot.sound
    exact RawRat.equiv_of_eq (Int.mul_assoc a.num b.num c.num) (Int.mul_assoc a.den b.den c.den))))

private theorem ratQ_mul_comm : ∀ (x y : RatQ), x * y = y * x :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => by
    rw [ratQ_mul_mk, ratQ_mul_mk]
    apply Quot.sound
    exact RawRat.equiv_of_eq (Int.mul_comm a.num b.num) (Int.mul_comm a.den b.den)))

private theorem ratQ_one_mul : ∀ (x : RatQ), (1 : RatQ) * x = x :=
  Quot.ind (fun (a : RawRat) => by
    rw [ratQ_one_eq, ratQ_mul_mk]
    apply Quot.sound
    exact RawRat.equiv_of_eq (Int.one_mul a.num) (Int.one_mul a.den))

private theorem ratQ_left_distrib : ∀ (x y z : RatQ), x * (y + z) = x * y + x * z :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => Quot.ind (fun (c : RawRat) => by
    rw [ratQ_add_mk, ratQ_mul_mk, ratQ_mul_mk, ratQ_mul_mk, ratQ_add_mk]
    apply Quot.sound
    unfold RawRat.equiv RawRat.mul RawRat.add
    dsimp only []
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    rw [raw_distrib_term a.num b.num a.den b.den c.den]
    have h2 := raw_distrib_term a.num c.num a.den c.den b.den
    rw [Int.mul_comm (a.den * c.den) (a.den * b.den), Int.mul_comm c.den b.den] at h2
    rw [h2])))

private theorem ratQ_div_mul_cancel : ∀ (x y : RatQ), y ≠ 0 → (x / y) * y = x :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => by
    intro hb
    rw [ratQ_div_mk, ratQ_mul_mk]
    have hbn : b.num ≠ 0 := by
      intro h0
      apply hb
      rw [ratQ_zero_eq]
      apply Quot.sound
      unfold RawRat.equiv RawRat.zero
      rw [h0, Int.zero_mul, Int.zero_mul]
    apply Quot.sound
    have h1 : RawRat.equiv (RawRat.mul (RawRat.mul a (RawRat.inv b)) b)
        (RawRat.mul a (RawRat.mul (RawRat.inv b) b)) :=
      RawRat.equiv_of_eq (Int.mul_assoc a.num (RawRat.inv b).num b.num)
        (Int.mul_assoc a.den (RawRat.inv b).den b.den)
    have h2 : RawRat.equiv (RawRat.mul a (RawRat.mul (RawRat.inv b) b))
        (RawRat.mul a RawRat.one) :=
      RawRat.mul_equiv (RawRat.equiv_refl a) (raw_mul_inv_cancel b hbn)
    have h3 : RawRat.equiv (RawRat.mul a RawRat.one) a :=
      RawRat.equiv_of_eq (Int.mul_one a.num) (Int.mul_one a.den)
    exact RawRat.equiv_trans h1 (RawRat.equiv_trans h2 h3)))

private theorem ratQ_mul_div_cancel : ∀ (x y : RatQ), y ≠ 0 → (x * y) / y = x :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => by
    intro hb
    rw [ratQ_mul_mk, ratQ_div_mk]
    have hbn : b.num ≠ 0 := by
      intro h0
      apply hb
      rw [ratQ_zero_eq]
      apply Quot.sound
      unfold RawRat.equiv RawRat.zero
      rw [h0, Int.zero_mul, Int.zero_mul]
    apply Quot.sound
    have h1 : RawRat.equiv (RawRat.mul (RawRat.mul a b) (RawRat.inv b))
        (RawRat.mul a (RawRat.mul b (RawRat.inv b))) :=
      RawRat.equiv_of_eq (Int.mul_assoc a.num b.num (RawRat.inv b).num)
        (Int.mul_assoc a.den b.den (RawRat.inv b).den)
    have h2 : RawRat.equiv (RawRat.mul b (RawRat.inv b)) (RawRat.mul (RawRat.inv b) b) :=
      RawRat.equiv_of_eq (Int.mul_comm b.num (RawRat.inv b).num)
        (Int.mul_comm b.den (RawRat.inv b).den)
    have h3 : RawRat.equiv (RawRat.mul a (RawRat.mul b (RawRat.inv b)))
        (RawRat.mul a RawRat.one) :=
      RawRat.mul_equiv (RawRat.equiv_refl a) (RawRat.equiv_trans h2 (raw_mul_inv_cancel b hbn))
    have h4 : RawRat.equiv (RawRat.mul a RawRat.one) a :=
      RawRat.equiv_of_eq (Int.mul_one a.num) (Int.mul_one a.den)
    exact RawRat.equiv_trans h1 (RawRat.equiv_trans h3 h4)))

private theorem ratQ_le_refl : ∀ (x : RatQ), x ≤ x :=
  Quot.ind (fun (a : RawRat) => by
    rw [ratQ_le_mk]
    unfold RawRat.le; omega)

private theorem ratQ_le_trans : ∀ (x y z : RatQ), x ≤ y → y ≤ z → x ≤ z :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => Quot.ind (fun (c : RawRat) => by
    intro hab hbc
    rw [ratQ_le_mk] at hab hbc ⊢
    unfold RawRat.le at hab hbc ⊢
    have h1 := int_mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
    have h2 := int_mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)
    rw [int_mul_right_comm a.num b.den c.den] at h1
    rw [int_mul_right_comm b.num c.den a.den] at h2
    rw [int_mul_right_comm c.num b.den a.den] at h2
    have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := Int.le_trans h1 h2
    by_cases hbad : c.num * a.den < a.num * c.den
    · exact False.elim (by have hlt := int_mul_lt_mul_of_pos_right hbad b.den_pos; omega)
    · omega)))

private theorem ratQ_le_antisymm : ∀ (x y : RatQ), x ≤ y → y ≤ x → x = y :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => by
    intro hab hba
    rw [ratQ_le_mk] at hab hba
    apply Quot.sound
    unfold RawRat.le at hab hba
    unfold RawRat.equiv
    omega))

private theorem ratQ_le_total : ∀ (x y : RatQ), x ≤ y ∨ y ≤ x :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => by
    rw [ratQ_le_mk, ratQ_le_mk]
    unfold RawRat.le
    omega))

private theorem ratQ_lt_iff_le_not_le : ∀ (x y : RatQ), x < y ↔ (x ≤ y ∧ ¬ y ≤ x) :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => by
    rw [ratQ_lt_mk, ratQ_le_mk, ratQ_le_mk]
    unfold RawRat.lt RawRat.le
    omega))

private theorem ratQ_add_le_add_left :
    ∀ (x y : RatQ), x ≤ y → ∀ (z : RatQ), z + x ≤ z + y :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => by
    intro hab
    rw [ratQ_le_mk] at hab
    exact Quot.ind (fun (c : RawRat) => by
      rw [ratQ_add_mk, ratQ_add_mk, ratQ_le_mk]
      unfold RawRat.le at hab ⊢
      unfold RawRat.add
      dsimp only []
      rw [Int.add_mul, Int.add_mul]
      rw [int_mul_four c.num a.den c.den b.den,
        int_mul_four c.num b.den c.den a.den, Int.mul_comm b.den a.den]
      rw [Int.mul_comm c.den b.den, int_mul_four a.num c.den b.den c.den,
        Int.mul_comm c.den a.den, int_mul_four b.num c.den a.den c.den]
      have hcc : 0 ≤ c.den * c.den := Int.le_of_lt (int_mul_pos c.den_pos c.den_pos)
      have hmul := int_mul_le_mul_of_nonneg_right hab hcc
      omega)))

private theorem ratQ_mul_nonneg : ∀ (x y : RatQ), (0 : RatQ) ≤ x → 0 ≤ y → 0 ≤ x * y :=
  Quot.ind (fun (a : RawRat) => Quot.ind (fun (b : RawRat) => by
    intro ha hb
    rw [ratQ_zero_eq, ratQ_le_mk] at ha hb
    rw [ratQ_zero_eq, ratQ_mul_mk, ratQ_le_mk]
    unfold RawRat.le RawRat.zero at ha hb ⊢
    unfold RawRat.mul
    dsimp only [] at ha hb ⊢
    rw [Int.zero_mul, Int.mul_one] at ha hb ⊢
    have hmul := int_mul_le_mul_of_nonneg_right ha hb
    rw [Int.zero_mul] at hmul
    exact hmul))

private theorem ratQ_zero_lt_one : (0 : RatQ) < 1 := by
  rw [ratQ_zero_eq, ratQ_one_eq, ratQ_lt_mk]
  unfold RawRat.lt RawRat.zero RawRat.one
  dsimp only []
  rw [Int.zero_mul, Int.mul_one]
  omega

instance : LinearOrderedField RatQ where
  add_assoc := ratQ_add_assoc
  add_comm := ratQ_add_comm
  zero_add := ratQ_zero_add
  add_left_neg := ratQ_add_left_neg
  sub_eq_add_neg := fun (_ _ : RatQ) => rfl
  mul_assoc := ratQ_mul_assoc
  mul_comm := ratQ_mul_comm
  one_mul := ratQ_one_mul
  left_distrib := ratQ_left_distrib
  div_mul_cancel := ratQ_div_mul_cancel
  mul_div_cancel := ratQ_mul_div_cancel
  le_refl := ratQ_le_refl
  le_trans := ratQ_le_trans
  le_antisymm := ratQ_le_antisymm
  le_total := ratQ_le_total
  lt_iff_le_not_le := ratQ_lt_iff_le_not_le
  add_le_add_left := ratQ_add_le_add_left
  mul_nonneg := ratQ_mul_nonneg
  zero_lt_one := ratQ_zero_lt_one

/-! ## 3. Finite Sums over Fin n -/

def sumFin {α : Type} [Add α] [Zero α] : ∀ (n : Nat), (Fin n → α) → α
  | 0, _ => 0
  | n + 1, f => sumFin n (fun (i : Fin n) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

private theorem sumFin_nat_zero (n : Nat) : sumFin n (fun (_ : Fin n) => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp only [sumFin]; rw [ih]

theorem sumFin_nat_congr {n : Nat} {f g : Fin n → Nat}
    (h : ∀ (i : Fin n), f i = g i) : sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun (i : Fin k) => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFin_nat_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun (i : Fin n) => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun (i : Fin k) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun (i : Fin k) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem sumFin_nat_le {n : Nat} {f g : Fin n → Nat}
    (h : ∀ (i : Fin n), f i ≤ g i) : sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    dsimp only [sumFin]
    have h1 : sumFin k (fun (i : Fin k) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
        sumFin k (fun (i : Fin k) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      ih (fun (i : Fin k) => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 : f ⟨k, Nat.lt_succ_self k⟩ ≤ g ⟨k, Nat.lt_succ_self k⟩ :=
      h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFin_nat_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFin n (fun (i : Fin n) => f i * c) = sumFin n f * c := by
  induction n with
  | zero => exact (Nat.zero_mul c).symm
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun (i : Fin k) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Nat.add_mul]

theorem sumFin_nat_const_one (n : Nat) : sumFin n (fun (_ : Fin n) => 1) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih]

theorem sumFin_nat_eq_indicator {n : Nat} (u0 : Fin n) :
    sumFin n (fun (j : Fin n) => cind (j = u0) 1 0) = 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero u0.val u0.isLt)
  | succ k ih =>
    dsimp only [sumFin]
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    by_cases hu : u0 = last
    · have hzero : sumFin k (fun (i : Fin k) =>
          cind (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = u0) 1 0) = 0 := by
        have h0 : sumFin k (fun (i : Fin k) =>
            cind (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = u0) 1 0) = sumFin k (fun (_ : Fin k) => 0) := by
          apply sumFin_nat_congr
          intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ u0 := by
            intro heq
            have hlt : i.val < k := i.isLt
            have hval : i.val = u0.val := congrArg Fin.val heq
            have huval : u0.val = k := congrArg Fin.val hu
            omega
          exact cind_false hne 1 0
        rw [h0, sumFin_nat_zero k]
      have hlast : cind (last = u0) 1 0 = 1 := cind_true hu.symm 1 0
      rw [hzero, hlast]
    · have huval : u0.val < k := by
        have hlt : u0.val < k + 1 := u0.isLt
        have hne : u0.val ≠ k := fun (hv : u0.val = k) => hu (Fin.ext hv)
        omega
      let u0' : Fin k := ⟨u0.val, huval⟩
      have hrec : sumFin k (fun (i : Fin k) =>
          cind (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = u0) 1 0) = 1 := by
        have hcongr : sumFin k (fun (i : Fin k) =>
            cind (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = u0) 1 0) =
            sumFin k (fun (i : Fin k) => cind (i = u0') 1 0) := by
          apply sumFin_nat_congr
          intro i
          apply cind_iff
          constructor
          · intro h; exact Fin.ext (congrArg (@Fin.val (k + 1)) h)
          · intro h; exact Fin.ext (congrArg (@Fin.val k) h)
        rw [hcongr]
        exact ih u0'
      have hlast : cind (last = u0) 1 0 = 0 :=
        cind_false (fun (h : last = u0) => hu h.symm) 1 0
      rw [hrec, hlast]

section FieldSums

theorem sumFin_congr {F : Type} [LinearOrderedField F] {n : Nat} {f g : Fin n → F}
    (h : ∀ (i : Fin n), f i = g i) : sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun (i : Fin k) => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFin_zero {F : Type} [LinearOrderedField F] (n : Nat) :
    sumFin n (fun (_ : Fin n) => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih, LinearOrderedField.zero_add]

theorem sumFin_add {F : Type} [LinearOrderedField F] {n : Nat} (f g : Fin n → F) :
    sumFin n (fun (i : Fin n) => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => exact (LinearOrderedField.zero_add (0 : F)).symm
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun (i : Fin k) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun (i : Fin k) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    exact LOF.add_add_add_comm _ _ _ _

theorem sumFin_sub {F : Type} [LinearOrderedField F] {n : Nat} (f g : Fin n → F) :
    sumFin n (fun (i : Fin n) => f i - g i) = sumFin n f - sumFin n g := by
  have h : sumFin n (fun (i : Fin n) => f i - g i) + sumFin n g = sumFin n f := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro i
    rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.add_assoc,
      LinearOrderedField.add_left_neg, LOF.add_zero]
  have h1 := congrArg (fun (x : F) => x - sumFin n g) h
  rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.add_assoc,
    LOF.add_right_neg, LOF.add_zero] at h1
  exact h1

theorem sumFin_nonneg {F : Type} [LinearOrderedField F] {n : Nat} {f : Fin n → F}
    (h : ∀ (i : Fin n), 0 ≤ f i) : 0 ≤ sumFin n f := by
  induction n with
  | zero => exact LinearOrderedField.le_refl 0
  | succ k ih =>
    dsimp only [sumFin]
    have h1 := ih (fun (i : Fin k) => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    have hadd := LOF.add_le_add h1 h2
    rw [LinearOrderedField.zero_add] at hadd
    exact hadd

theorem sumFin_mul_left {F : Type} [LinearOrderedField F] {n : Nat} (c : F) (f : Fin n → F) :
    sumFin n (fun (i : Fin n) => c * f i) = c * sumFin n f := by
  induction n with
  | zero => exact (LOF.mul_zero c).symm
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun (i : Fin k) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      LinearOrderedField.left_distrib]

theorem sumFin_mul_right {F : Type} [LinearOrderedField F] {n : Nat} (f : Fin n → F) (c : F) :
    sumFin n (fun (i : Fin n) => f i * c) = sumFin n f * c := by
  induction n with
  | zero => exact (LOF.zero_mul c).symm
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun (i : Fin k) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), LOF.right_distrib]

theorem sumFin_swap {F : Type} [LinearOrderedField F] {n m : Nat} (h : Fin n → Fin m → F) :
    sumFin n (fun (i : Fin n) => sumFin m (fun (j : Fin m) => h i j)) =
      sumFin m (fun (j : Fin m) => sumFin n (fun (i : Fin n) => h i j)) := by
  induction n with
  | zero =>
    dsimp only [sumFin]
    exact (sumFin_zero m).symm
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun (i : Fin k) (j : Fin m) => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFin_add]

theorem sumFin_natCast_eq {F : Type} [LinearOrderedField F] {n : Nat} (f : Fin n → Nat) :
    sumFin n (fun (i : Fin n) => (LOF.natCast (f i) : F)) = LOF.natCast (sumFin n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun (i : Fin k) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), LOF.natCast_add]

theorem sumFin_pos_of_nonneg_of_pos_at {F : Type} [LinearOrderedField F] {n : Nat}
    {f : Fin n → F} (hnn : ∀ (i : Fin n), 0 ≤ f i) (k : Fin n) (hk : 0 < f k) :
    0 < sumFin n f := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k.val k.isLt)
  | succ m ih =>
    dsimp only [sumFin]
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    by_cases hkl : k = last
    · have h1 : 0 ≤ sumFin m (fun (i : Fin m) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        sumFin_nonneg (fun (i : Fin m) => hnn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have h2 : 0 < f last := by rw [← hkl]; exact hk
      have hsum := LOF.add_lt_add_of_le_of_lt h1 h2
      rw [LinearOrderedField.zero_add] at hsum
      exact hsum
    · have hkval : k.val < m := by
        have hlt : k.val < m + 1 := k.isLt
        have hne : k.val ≠ m := fun (hv : k.val = m) => hkl (Fin.ext hv)
        omega
      let k' : Fin m := ⟨k.val, hkval⟩
      have h1 : 0 < sumFin m (fun (i : Fin m) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        ih (fun (i : Fin m) => hnn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) k' hk
      have h2 : 0 ≤ f last := hnn last
      have hsum := LOF.add_lt_add_of_lt_of_le h1 h2
      rw [LinearOrderedField.zero_add] at hsum
      exact hsum

end FieldSums

/-! ## 4. Graphs, Spectral Bounds, Schur Test, and (5^7, 3) Upper Bound -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ (i j : Fin n), adj i j → adj j i
  loopless : ∀ (i : Fin n), ¬ adj i i

theorem SimpleGraph.ext {n : Nat} {G₁ G₂ : SimpleGraph n}
    (h : ∀ (i j : Fin n), G₁.adj i j ↔ G₂.adj i j) : G₁ = G₂ := by
  have hadj : G₁.adj = G₂.adj :=
    funext (fun (i : Fin n) => funext (fun (j : Fin n) => propext (h i j)))
  cases G₁ with
  | mk _ _ _ =>
    cases G₂ with
    | mk _ _ _ =>
      dsimp only [] at hadj
      subst hadj
      rfl

inductive Reach {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reach G u u
  | step {u v w : Fin n} : Reach G u v → G.adj v w → Reach G u w

theorem reach_trans {n : Nat} (G : SimpleGraph n) {u v w : Fin n}
    (huv : Reach G u v) (hvw : Reach G v w) : Reach G u w := by
  induction hvw with
  | refl => exact huv
  | step _ hadj ih => exact Reach.step ih hadj

theorem reach_symm {n : Nat} (G : SimpleGraph n) {u v : Fin n}
    (huv : Reach G u v) : Reach G v u := by
  induction huv with
  | refl => exact Reach.refl u
  | step _ hadj ih => exact reach_trans G (Reach.step (Reach.refl _) (G.symm _ _ hadj)) ih

def Connected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ (u v : Fin n), Reach G u v

noncomputable def deg {n : Nat} (G : SimpleGraph n) (i : Fin n) : Nat :=
  sumFin n (fun (j : Fin n) => cind (G.adj i j) 1 0)

def HasMaxDegree {n : Nat} (G : SimpleGraph n) (delta : Nat) : Prop :=
  (∀ (v : Fin n), deg G v ≤ delta) ∧ (∃ (v : Fin n), deg G v = delta)

def Nonregular {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ (u v : Fin n), deg G u ≠ deg G v

def InClass (n delta : Nat) (G : SimpleGraph n) : Prop :=
  Connected G ∧ Nonregular G ∧ HasMaxDegree G delta

def HasDegSeq573 (G : SimpleGraph 8) : Prop :=
  ∃ (u0 : Fin 8), deg G u0 = 3 ∧ ∀ (v : Fin 8), v ≠ u0 → deg G v = 5

def HasDegSeq571 (G : SimpleGraph 8) : Prop :=
  ∃ (u0 : Fin 8), deg G u0 = 1 ∧ ∀ (v : Fin 8), v ≠ u0 → deg G v = 5

noncomputable def quadForm {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (y : Fin n → F) : F :=
  sumFin n (fun (i : Fin n) => sumFin n (fun (j : Fin n) => cind (G.adj i j) (y i * y j) 0))

def normSq {n : Nat} {F : Type} [LinearOrderedField F] (y : Fin n → F) : F :=
  sumFin n (fun (i : Fin n) => y i * y i)

noncomputable def matVec {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (y : Fin n → F) (i : Fin n) : F :=
  sumFin n (fun (j : Fin n) => cind (G.adj i j) (y j) 0)

def isEigenpair {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (mu : F) (y : Fin n → F) : Prop :=
  (∃ (i : Fin n), y i ≠ 0) ∧ ∀ (i : Fin n), matVec G y i = mu * y i

def SpectralBoundLe {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (B : F) : Prop :=
  ∀ (y : Fin n → F), quadForm G y ≤ B * normSq y

def SpectralExceeds {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (B : F) : Prop :=
  ∃ (v : Fin n → F), (∃ (i : Fin n), v i ≠ 0) ∧ B * normSq v < quadForm G v

theorem normSq_pos {n : Nat} {F : Type} [LinearOrderedField F]
    (y : Fin n → F) (hy : ∃ (i : Fin n), y i ≠ 0) : 0 < normSq y := by
  cases hy with
  | intro k hk =>
    apply sumFin_pos_of_nonneg_of_pos_at (fun (i : Fin n) => LOF.sq_nonneg (y i)) k
    rw [LinearOrderedField.lt_iff_le_not_le]
    constructor
    · exact LOF.sq_nonneg (y k)
    · intro hle
      have h0 : y k * y k = 0 := LinearOrderedField.le_antisymm (y k * y k) 0 hle (LOF.sq_nonneg (y k))
      apply hk
      calc y k = (y k * y k) / y k := (LinearOrderedField.mul_div_cancel (y k) (y k) hk).symm
        _ = 0 / y k := by rw [h0]
        _ = 0 := LOF.zero_div (y k) hk

theorem spectralBoundLe_iff_quot {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (B : F) :
    SpectralBoundLe G B ↔
      ∀ (y : Fin n → F), (∃ (i : Fin n), y i ≠ 0) → quadForm G y / normSq y ≤ B := by
  constructor
  · intro h y hy
    rw [LOF.div_le_iff (normSq_pos y hy)]
    exact h y
  · intro h y
    by_cases hy : ∃ (i : Fin n), y i ≠ 0
    · rw [← LOF.div_le_iff (normSq_pos y hy)]
      exact h y hy
    · have hy0 : ∀ (i : Fin n), y i = 0 := by
        intro i
        apply Classical.byContradiction
        intro hne
        exact hy ⟨i, hne⟩
      have hq : quadForm G y = 0 := by
        unfold quadForm
        have h1 : ∀ (i : Fin n),
            sumFin n (fun (j : Fin n) => cind (G.adj i j) (y i * y j) 0) = 0 := by
          intro i
          have h2 : ∀ (j : Fin n), cind (G.adj i j) (y i * y j) 0 = 0 := by
            intro j
            rw [hy0 i, LOF.zero_mul]
            by_cases hadj : G.adj i j
            · exact cind_true hadj 0 0
            · exact cind_false hadj 0 0
          rw [sumFin_congr h2]
          exact sumFin_zero n
        rw [sumFin_congr h1]
        exact sumFin_zero n
      have hns : normSq y = 0 := by
        unfold normSq
        have hns1 : ∀ (i : Fin n), y i * y i = 0 := by
          intro i
          rw [hy0 i, LOF.zero_mul]
        rw [sumFin_congr hns1]
        exact sumFin_zero n
      rw [hq, hns, LOF.mul_zero]
      exact LinearOrderedField.le_refl 0

theorem spectralExceeds_iff_quot {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (B : F) :
    SpectralExceeds G B ↔
      ∃ (v : Fin n → F), (∃ (i : Fin n), v i ≠ 0) ∧ B < quadForm G v / normSq v := by
  constructor
  · intro h
    cases h with
    | intro v hv =>
      exact ⟨v, hv.1, (LOF.lt_div_iff (normSq_pos v hv.1)).mpr hv.2⟩
  · intro h
    cases h with
    | intro v hv =>
      exact ⟨v, hv.1, (LOF.lt_div_iff (normSq_pos v hv.1)).mp hv.2⟩

private theorem schur_cell_id {F : Type} [LinearOrderedField F]
    (xi xj yi yj : F) (hxi : xi ≠ 0) (hxj : xj ≠ 0) :
    ((xj * yi - xi * yj) * (xj * yi - xi * yj)) / (xi * xj) =
      (xj / xi) * (yi * yi) + (xi / xj) * (yj * yj) - LOF.natCast 2 * (yi * yj) := by
  have hprod : xi * xj ≠ 0 := by
    intro h0
    have hxi0 : xi = 0 := by
      calc xi = (xi * xj) / xj := (LinearOrderedField.mul_div_cancel xi xj hxj).symm
        _ = 0 / xj := by rw [h0]
        _ = 0 := LOF.zero_div xj hxj
    exact hxi hxi0
  apply LOF.mul_right_cancel hprod
  rw [LinearOrderedField.div_mul_cancel _ _ hprod]
  have htwo : (LOF.natCast 2 : F) = 1 + 1 := by
    dsimp only [LOF.natCast]
    rw [LinearOrderedField.zero_add]
  have t1 : ((xj / xi) * (yi * yi)) * (xi * xj) = (xj * yi) * (xj * yi) := by
    calc ((xj / xi) * (yi * yi)) * (xi * xj)
        = ((xj / xi) * xi) * (xj * (yi * yi)) := by
            rw [LinearOrderedField.mul_assoc, LOF.mul_left_comm (yi * yi) xi xj,
              ← LinearOrderedField.mul_assoc, LinearOrderedField.mul_comm (yi * yi) xj]
      _ = xj * (xj * (yi * yi)) := by rw [LinearOrderedField.div_mul_cancel xj xi hxi]
      _ = (xj * yi) * (xj * yi) := by
            rw [LOF.mul_left_comm xj yi yi, ← LinearOrderedField.mul_assoc]
  have t2 : ((xi / xj) * (yj * yj)) * (xi * xj) = (xi * yj) * (xi * yj) := by
    calc ((xi / xj) * (yj * yj)) * (xi * xj)
        = ((xi / xj) * xj) * (xi * (yj * yj)) := by
            rw [LinearOrderedField.mul_assoc, LinearOrderedField.mul_comm xi xj,
              LOF.mul_left_comm (yj * yj) xj xi, ← LinearOrderedField.mul_assoc,
              LinearOrderedField.mul_comm (yj * yj) xi]
      _ = xi * (xi * (yj * yj)) := by rw [LinearOrderedField.div_mul_cancel xi xj hxj]
      _ = (xi * yj) * (xi * yj) := by
            rw [LOF.mul_left_comm xi yj yj, ← LinearOrderedField.mul_assoc]
  have t3 : (yi * yj) * (xi * xj) = (xj * yi) * (xi * yj) := by
    calc (yi * yj) * (xi * xj)
        = (xi * xj) * (yi * yj) := LinearOrderedField.mul_comm _ _
      _ = (xj * xi) * (yi * yj) := by rw [LinearOrderedField.mul_comm xi xj]
      _ = xj * (xi * (yi * yj)) := LinearOrderedField.mul_assoc _ _ _
      _ = xj * (yi * (xi * yj)) := by rw [LOF.mul_left_comm xi yi yj]
      _ = (xj * yi) * (xi * yj) := (LinearOrderedField.mul_assoc _ _ _).symm
  have t4 : (yi * yj) * (xi * xj) = (xi * yj) * (xj * yi) := by
    rw [t3, LinearOrderedField.mul_comm]
  have hrhs : ((xj / xi) * (yi * yi) + (xi / xj) * (yj * yj) - LOF.natCast 2 * (yi * yj)) * (xi * xj) =
      (xj * yi) * (xj * yi) + (xi * yj) * (xi * yj) -
        ((yi * yj) * (xi * xj) + (yi * yj) * (xi * xj)) := by
    rw [LOF.sub_mul, LOF.right_distrib, htwo, LOF.right_distrib, LinearOrderedField.one_mul,
      LOF.right_distrib, t1, t2]
  rw [hrhs]
  calc (xj * yi - xi * yj) * (xj * yi - xi * yj)
      = (xj * yi) * (xj * yi) - (xj * yi) * (xi * yj) -
          ((xi * yj) * (xj * yi) - (xi * yj) * (xi * yj)) := by
          rw [LOF.sub_mul, LOF.mul_sub, LOF.mul_sub]
    _ = (xj * yi) * (xj * yi) + (xi * yj) * (xi * yj) -
          ((yi * yj) * (xi * xj) + (yi * yj) * (xi * xj)) := by
          rw [← t3, ← t4]
          rw [LinearOrderedField.sub_eq_add_neg, LinearOrderedField.sub_eq_add_neg,
            LinearOrderedField.sub_eq_add_neg, LinearOrderedField.sub_eq_add_neg,
            LOF.neg_add, LOF.neg_neg, LOF.neg_add]
          rw [LinearOrderedField.add_comm (-((yi * yj) * (xi * xj))) ((xi * yj) * (xi * yj)),
            LOF.add_add_add_comm]

theorem schur_test_bound {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (x : Fin n → F) (hx : ∀ (i : Fin n), 0 < x i)
    (B : F) (hBx : ∀ (i : Fin n), matVec G x i ≤ B * x i) (y : Fin n → F) :
    quadForm G y ≤ B * normSq y := by
  let two : F := LOF.natCast 2
  have htwo_pos : 0 < two := LOF.natCast_pos_of_pos (by omega)
  let T1 : F := sumFin n (fun (i : Fin n) => (B - matVec G x i / x i) * (y i * y i))
  let cell (i j : Fin n) : F :=
    cind (G.adj i j) (((x j * y i - x i * y j) * (x j * y i - x i * y j)) / (x i * x j)) 0
  let T2 : F := sumFin n (fun (i : Fin n) => sumFin n (fun (j : Fin n) => cell i j))
  have hT1_nn : 0 ≤ T1 := by
    apply sumFin_nonneg
    intro i
    apply LinearOrderedField.mul_nonneg _ _ _ (LOF.sq_nonneg (y i))
    apply LOF.sub_nonneg_of_le
    exact (LOF.div_le_iff (hx i)).mpr (hBx i)
  have hT2_nn : 0 ≤ T2 := by
    apply sumFin_nonneg
    intro i
    apply sumFin_nonneg
    intro j
    by_cases hadj : G.adj i j
    · dsimp only [cell]
      rw [cind_true hadj]
      exact LOF.div_nonneg (LOF.sq_nonneg _) (LOF.mul_pos (hx i) (hx j))
    · dsimp only [cell]
      rw [cind_false hadj]
      exact LinearOrderedField.le_refl 0
  have hT2_eq : T2 = two * sumFin n (fun (i : Fin n) => (matVec G x i / x i) * (y i * y i)) -
      two * quadForm G y := by
    have hsplit : ∀ (i j : Fin n),
        cell i j = cind (G.adj i j) ((x j / x i) * (y i * y i)) 0 +
          cind (G.adj i j) ((x i / x j) * (y j * y j)) 0 -
          cind (G.adj i j) (two * (y i * y j)) 0 := by
      intro i j
      by_cases hadj : G.adj i j
      · dsimp only [cell]
        rw [cind_true hadj, cind_true hadj, cind_true hadj, cind_true hadj]
        exact schur_cell_id (x i) (x j) (y i) (y j) (LOF.ne_of_gt (hx i)) (LOF.ne_of_gt (hx j))
      · dsimp only [cell]
        rw [cind_false hadj, cind_false hadj, cind_false hadj, cind_false hadj,
          LOF.add_zero, LinearOrderedField.sub_eq_add_neg, LinearOrderedField.zero_add,
          LOF.neg_zero]
    have hsum1 : sumFin n (fun (i : Fin n) =>
        sumFin n (fun (j : Fin n) => cind (G.adj i j) ((x j / x i) * (y i * y i)) 0)) =
        sumFin n (fun (i : Fin n) => (matVec G x i / x i) * (y i * y i)) := by
      apply sumFin_congr
      intro i
      have hxi : x i ≠ 0 := LOF.ne_of_gt (hx i)
      have hrow : sumFin n (fun (j : Fin n) => cind (G.adj i j) ((x j / x i) * (y i * y i)) 0) =
          sumFin n (fun (j : Fin n) => cind (G.adj i j) (x j) 0 * ((y i * y i) / x i)) := by
        apply sumFin_congr
        intro j
        by_cases hadj : G.adj i j
        · rw [cind_true hadj, cind_true hadj]
          exact LOF.div_mul_comm' (x j) (y i * y i) (x i) hxi
        · rw [cind_false hadj, cind_false hadj, LOF.zero_mul]
      rw [hrow, sumFin_mul_right]
      change matVec G x i * ((y i * y i) / x i) = (matVec G x i / x i) * (y i * y i)
      exact (LOF.div_mul_comm' (matVec G x i) (y i * y i) (x i) hxi).symm
    have hsum2 : sumFin n (fun (i : Fin n) =>
        sumFin n (fun (j : Fin n) => cind (G.adj i j) ((x i / x j) * (y j * y j)) 0)) =
        sumFin n (fun (j : Fin n) => (matVec G x j / x j) * (y j * y j)) := by
      rw [sumFin_swap (fun (i j : Fin n) => cind (G.adj i j) ((x i / x j) * (y j * y j)) 0)]
      have hsym : sumFin n (fun (j : Fin n) =>
          sumFin n (fun (i : Fin n) => cind (G.adj i j) ((x i / x j) * (y j * y j)) 0)) =
          sumFin n (fun (j : Fin n) =>
          sumFin n (fun (i : Fin n) => cind (G.adj j i) ((x i / x j) * (y j * y j)) 0)) := by
        apply sumFin_congr
        intro j
        apply sumFin_congr
        intro i
        exact cind_iff ⟨G.symm i j, G.symm j i⟩ _ _
      rw [hsym]
      exact hsum1
    have hsum3 : sumFin n (fun (i : Fin n) =>
        sumFin n (fun (j : Fin n) => cind (G.adj i j) (two * (y i * y j)) 0)) =
        two * quadForm G y := by
      unfold quadForm
      rw [← sumFin_mul_left two]
      apply sumFin_congr
      intro i
      rw [← sumFin_mul_left two]
      apply sumFin_congr
      intro j
      by_cases hadj : G.adj i j
      · rw [cind_true hadj, cind_true hadj]
      · rw [cind_false hadj, cind_false hadj, LOF.mul_zero]
    unfold T2
    rw [sumFin_congr (fun (i : Fin n) => sumFin_congr (fun (j : Fin n) => hsplit i j))]
    rw [sumFin_congr (fun (i : Fin n) => by rw [sumFin_sub, sumFin_add])]
    rw [sumFin_sub, sumFin_add, hsum1, hsum2, hsum3]
    have htwo_eq : two = 1 + 1 := by dsimp only [two, LOF.natCast]; rw [LinearOrderedField.zero_add]
    have hdouble : sumFin n (fun (i : Fin n) => (matVec G x i / x i) * (y i * y i)) +
        sumFin n (fun (j : Fin n) => (matVec G x j / x j) * (y j * y j)) =
        two * sumFin n (fun (i : Fin n) => (matVec G x i / x i) * (y i * y i)) := by
      rw [htwo_eq, LOF.right_distrib, LinearOrderedField.one_mul]
    rw [hdouble]
  have hT1_eq : two * T1 = two * (B * normSq y) -
      two * sumFin n (fun (i : Fin n) => (matVec G x i / x i) * (y i * y i)) := by
    unfold T1 normSq
    rw [sumFin_congr (fun (i : Fin n) => LOF.sub_mul B (matVec G x i / x i) (y i * y i))]
    rw [sumFin_sub, sumFin_mul_left B, LOF.mul_sub]
  have hcomb : two * (B * normSq y - quadForm G y) = two * T1 + T2 := by
    rw [hT1_eq, hT2_eq, LOF.sub_add_sub_cancel, LOF.mul_sub]
  have hnonneg : 0 ≤ two * (B * normSq y - quadForm G y) := by
    rw [hcomb]
    have h1 := LOF.mul_le_mul_of_nonneg_right hT1_nn (LOF.le_of_lt htwo_pos)
    rw [LOF.zero_mul, LinearOrderedField.mul_comm] at h1
    have h2 := LOF.add_le_add h1 hT2_nn
    rw [LOF.add_zero] at h2
    exact h2
  apply LOF.le_of_sub_nonneg
  apply LOF.le_of_mul_le_mul_right _ htwo_pos
  rw [LOF.zero_mul, LinearOrderedField.mul_comm]
  exact hnonneg

theorem eigenpair_rayleigh {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (mu : F) (y : Fin n → F) (hy : isEigenpair G mu y) :
    quadForm G y = mu * normSq y := by
  unfold quadForm normSq
  have hrow : ∀ (i : Fin n),
      sumFin n (fun (j : Fin n) => cind (G.adj i j) (y i * y j) 0) = y i * matVec G y i := by
    intro i
    unfold matVec
    rw [← sumFin_mul_left (y i)]
    apply sumFin_congr
    intro j
    by_cases hadj : G.adj i j
    · rw [cind_true hadj, cind_true hadj]
    · rw [cind_false hadj, cind_false hadj, LOF.mul_zero]
  rw [sumFin_congr hrow]
  rw [sumFin_congr (fun (i : Fin n) => by rw [hy.2 i, LOF.mul_left_comm (y i) mu (y i)])]
  exact sumFin_mul_left mu (fun (i : Fin n) => y i * y i)

theorem eigenvalue_le_of_spectralBoundLe {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (B mu : F) (y : Fin n → F)
    (hB : SpectralBoundLe G B) (hy : isEigenpair G mu y) : mu ≤ B := by
  have hns : 0 < normSq y := normSq_pos y hy.1
  have hq : quadForm G y = mu * normSq y := eigenpair_rayleigh G mu y hy
  have hle : mu * normSq y ≤ B * normSq y := by rw [← hq]; exact hB y
  exact LOF.le_of_mul_le_mul_right hle hns

private theorem cind_nat_mul_right (p : Prop) (a : Nat) :
    cind p a 0 = cind p 1 0 * a := by
  by_cases hp : p
  · rw [cind_true hp, cind_true hp, Nat.one_mul]
  · rw [cind_false hp, cind_false hp, Nat.zero_mul]

theorem deg573_schur_nat (H : SimpleGraph 8) (hH : HasDegSeq573 H) :
    ∃ (w : Fin 8 → Nat), (∀ (i : Fin 8), 0 < w i) ∧
      ∀ (i : Fin 8), 10 * sumFin 8 (fun (j : Fin 8) => cind (H.adj i j) (w j) 0) ≤ 49 * w i := by
  cases hH with
  | intro u0 hu =>
    have hu0 : deg H u0 = 3 := hu.1
    have h5 : ∀ (v : Fin 8), v ≠ u0 → deg H v = 5 := hu.2
    let w : Fin 8 → Nat := fun (j : Fin 8) => cind (j = u0) 570 (cind (H.adj u0 j) 931 980)
    refine ⟨w, ?_, ?_⟩
    · intro i
      dsimp only [w]
      by_cases hi : i = u0
      · rw [cind_true hi]; omega
      · rw [cind_false hi]
        by_cases hadj : H.adj u0 i
        · rw [cind_true hadj]; omega
        · rw [cind_false hadj]; omega
    · intro i
      by_cases hi0 : i = u0
      · have hwi : w i = 570 := by dsimp only [w]; rw [cind_true hi0]
        have hrow : sumFin 8 (fun (j : Fin 8) => cind (H.adj i j) (w j) 0) = deg H u0 * 931 := by
          unfold deg
          rw [← sumFin_nat_mul_right]
          apply sumFin_nat_congr
          intro j
          rw [hi0]
          by_cases haj : H.adj u0 j
          · have hju : j ≠ u0 := fun (hj : j = u0) => H.loopless u0 (by subst hj; exact haj)
            have hwj : w j = 931 := by dsimp only [w]; rw [cind_false hju, cind_true haj]
            rw [cind_true haj, cind_true haj, hwj, Nat.one_mul]
          · rw [cind_false haj, cind_false haj, Nat.zero_mul]
        rw [hrow, hwi, hu0]
        omega
      · have hdi : deg H i = 5 := h5 i hi0
        by_cases hiu : H.adj u0 i
        · have hwi : w i = 931 := by dsimp only [w]; rw [cind_false hi0, cind_true hiu]
          have hiu' : H.adj i u0 := H.symm u0 i hiu
          have hpt : ∀ (j : Fin 8),
              cind (H.adj i j) (w j) 0 + cind (j = u0) 410 0 ≤ cind (H.adj i j) 980 0 := by
            intro j
            by_cases hj0 : j = u0
            · have hij : H.adj i j := by rw [hj0]; exact hiu'
              have hwj : w j = 570 := by dsimp only [w]; rw [cind_true hj0]
              rw [cind_true hij, cind_true hij, cind_true hj0, hwj]
              omega
            · rw [cind_false hj0, Nat.add_zero]
              by_cases hij : H.adj i j
              · rw [cind_true hij, cind_true hij]
                dsimp only [w]
                rw [cind_false hj0]
                by_cases h0j : H.adj u0 j
                · rw [cind_true h0j]; omega
                · rw [cind_false h0j]; omega
              · rw [cind_false hij, cind_false hij]; omega
          have hsum := sumFin_nat_le hpt
          rw [sumFin_nat_add] at hsum
          have h410 : sumFin 8 (fun (j : Fin 8) => cind (j = u0) 410 0) = 410 := by
            have h1 : sumFin 8 (fun (j : Fin 8) => cind (j = u0) 410 0) =
                sumFin 8 (fun (j : Fin 8) => cind (j = u0) 1 0 * 410) :=
              sumFin_nat_congr (fun (j : Fin 8) => cind_nat_mul_right (j = u0) 410)
            rw [h1, sumFin_nat_mul_right, sumFin_nat_eq_indicator u0, Nat.one_mul]
          have h980 : sumFin 8 (fun (j : Fin 8) => cind (H.adj i j) 980 0) = deg H i * 980 := by
            unfold deg
            rw [← sumFin_nat_mul_right]
            exact sumFin_nat_congr (fun (j : Fin 8) => cind_nat_mul_right (H.adj i j) 980)
          rw [h410, h980, hdi] at hsum
          rw [hwi]
          omega
        · have hwi : w i = 980 := by dsimp only [w]; rw [cind_false hi0, cind_false hiu]
          have hni : ¬ H.adj i u0 := fun (h : H.adj i u0) => hiu (H.symm i u0 h)
          let inW (j : Fin 8) : Prop := j ≠ u0 ∧ ¬ H.adj u0 j
          have hpart : ∀ (j : Fin 8),
              cind (j = u0) 1 0 + cind (H.adj u0 j) 1 0 + cind (inW j) 1 0 = 1 := by
            intro j
            by_cases hj0 : j = u0
            · have hna : ¬ H.adj u0 j := by rw [hj0]; exact H.loopless u0
              have hnw : ¬ inW j := fun (hw : inW j) => hw.1 hj0
              rw [cind_true hj0, cind_false hna, cind_false hnw]
            · rw [cind_false hj0, Nat.zero_add]
              by_cases h0j : H.adj u0 j
              · have hnw : ¬ inW j := fun (hw : inW j) => hw.2 h0j
                rw [cind_true h0j, cind_false hnw]
              · have hw : inW j := ⟨hj0, h0j⟩
                rw [cind_false h0j, cind_true hw]
          have hcardW : sumFin 8 (fun (j : Fin 8) => cind (inW j) 1 0) = 4 := by
            have hsum := sumFin_nat_congr hpart
            rw [sumFin_nat_add, sumFin_nat_add, sumFin_nat_eq_indicator u0,
              sumFin_nat_const_one 8] at hsum
            change 1 + deg H u0 + sumFin 8 (fun (j : Fin 8) => cind (inW j) 1 0) = 8 at hsum
            rw [hu0] at hsum
            omega
          have hsplitW : ∀ (j : Fin 8),
              cind (inW j ∧ j ≠ i) 1 0 + cind (j = i) 1 0 = cind (inW j) 1 0 := by
            intro j
            by_cases hji : j = i
            · have hw : inW j := by rw [hji]; exact ⟨hi0, hiu⟩
              have hnw : ¬ (inW j ∧ j ≠ i) := fun (h : inW j ∧ j ≠ i) => h.2 hji
              rw [cind_false hnw, cind_true hji, cind_true hw]
            · rw [cind_false hji, Nat.add_zero]
              apply cind_iff
              exact ⟨fun (h : inW j ∧ j ≠ i) => h.1, fun (hw : inW j) => ⟨hw, hji⟩⟩
          have hcardW_ne : sumFin 8 (fun (j : Fin 8) => cind (inW j ∧ j ≠ i) 1 0) = 3 := by
            have hsum := sumFin_nat_congr hsplitW
            rw [sumFin_nat_add, sumFin_nat_eq_indicator i, hcardW] at hsum
            omega
          have hptW : ∀ (j : Fin 8),
              cind (H.adj i j) (w j) 0 ≤
                cind (H.adj i j) 931 0 + cind (inW j ∧ j ≠ i) 49 0 := by
            intro j
            by_cases hij : H.adj i j
            · have hj0 : j ≠ u0 := fun (hj : j = u0) => hni (by subst hj; exact hij)
              have hji : j ≠ i := fun (hj : j = i) => H.loopless i (by subst hj; exact hij)
              rw [cind_true hij, cind_true hij]
              dsimp only [w]
              rw [cind_false hj0]
              by_cases h0j : H.adj u0 j
              · rw [cind_true h0j]; omega
              · have hw : inW j ∧ j ≠ i := ⟨⟨hj0, h0j⟩, hji⟩
                rw [cind_false h0j, cind_true hw]; omega
            · rw [cind_false hij, cind_false hij]; omega
          have hsumW := sumFin_nat_le hptW
          rw [sumFin_nat_add] at hsumW
          have h931 : sumFin 8 (fun (j : Fin 8) => cind (H.adj i j) 931 0) = deg H i * 931 := by
            unfold deg
            rw [← sumFin_nat_mul_right]
            exact sumFin_nat_congr (fun (j : Fin 8) => cind_nat_mul_right (H.adj i j) 931)
          have h49 : sumFin 8 (fun (j : Fin 8) => cind (inW j ∧ j ≠ i) 49 0) = 3 * 49 := by
            have h1 : sumFin 8 (fun (j : Fin 8) => cind (inW j ∧ j ≠ i) 49 0) =
                sumFin 8 (fun (j : Fin 8) => cind (inW j ∧ j ≠ i) 1 0 * 49) :=
              sumFin_nat_congr (fun (j : Fin 8) => cind_nat_mul_right (inW j ∧ j ≠ i) 49)
            rw [h1, sumFin_nat_mul_right, hcardW_ne]
          rw [h931, h49, hdi] at hsumW
          rw [hwi]
          omega

theorem deg573_spectral_le {F : Type} [LinearOrderedField F]
    (H : SimpleGraph 8) (hH : HasDegSeq573 H) :
    SpectralBoundLe H ((LOF.natCast 49 : F) / (LOF.natCast 10 : F)) := by
  cases deg573_schur_nat H hH with
  | intro w hw =>
    let x : Fin 8 → F := fun (i : Fin 8) => LOF.natCast (w i)
    have hx : ∀ (i : Fin 8), 0 < x i := fun (i : Fin 8) => LOF.natCast_pos_of_pos (hw.1 i)
    have h10 : (0 : F) < LOF.natCast 10 := LOF.natCast_pos_of_pos (by omega)
    have hBx : ∀ (i : Fin 8),
        matVec H x i ≤ ((LOF.natCast 49 : F) / (LOF.natCast 10 : F)) * x i := by
      intro i
      rw [LinearOrderedField.mul_comm ((LOF.natCast 49 : F) / (LOF.natCast 10 : F)) (x i),
        ← LOF.mul_div_assoc' (x i) (LOF.natCast 49 : F) (LOF.natCast 10 : F) (LOF.ne_of_gt h10)]
      apply LOF.le_of_mul_le_mul_right _ h10
      rw [LinearOrderedField.div_mul_cancel _ _ (LOF.ne_of_gt h10)]
      have hmat : matVec H x i =
          LOF.natCast (sumFin 8 (fun (j : Fin 8) => cind (H.adj i j) (w j) 0)) := by
        unfold matVec
        rw [← sumFin_natCast_eq]
        apply sumFin_congr
        intro j
        by_cases hadj : H.adj i j
        · rw [cind_true hadj, cind_true hadj]
        · rw [cind_false hadj, cind_false hadj, LOF.natCast_zero]
      rw [hmat, LinearOrderedField.mul_comm _ (LOF.natCast 10 : F), ← LOF.natCast_mul 10 _]
      have hnat : 10 * sumFin 8 (fun (j : Fin 8) => cind (H.adj i j) (w j) 0) ≤ 49 * w i :=
        hw.2 i
      rw [LinearOrderedField.mul_comm (x i) (LOF.natCast 49 : F)]
      change (LOF.natCast (10 * sumFin 8 (fun (j : Fin 8) => cind (H.adj i j) (w j) 0)) : F) ≤
        (LOF.natCast 49 : F) * LOF.natCast (w i)
      rw [← LOF.natCast_mul 49 (w i)]
      by_cases heq : 10 * sumFin 8 (fun (j : Fin 8) => cind (H.adj i j) (w j) 0) = 49 * w i
      · rw [heq]
        exact LinearOrderedField.le_refl _
      · exact LOF.le_of_lt (LOF.natCast_strictMono (F := F) (by omega :
          10 * sumFin 8 (fun (j : Fin 8) => cind (H.adj i j) (w j) 0) < 49 * w i))
    exact schur_test_bound H x hx ((LOF.natCast 49 : F) / (LOF.natCast 10 : F)) hBx

theorem deg573_eigenvalue_le {F : Type} [LinearOrderedField F]
    (H : SimpleGraph 8) (hH : HasDegSeq573 H) (mu : F) (y : Fin 8 → F)
    (hy : isEigenpair H mu y) : mu ≤ (LOF.natCast 49 : F) / (LOF.natCast 10 : F) :=
  eigenvalue_le_of_spectralBoundLe H ((LOF.natCast 49 : F) / (LOF.natCast 10 : F)) mu y
    (deg573_spectral_le H hH) hy

theorem deg573_no_rayleigh_above {F : Type} [LinearOrderedField F]
    (H : SimpleGraph 8) (hH : HasDegSeq573 H) :
    ¬ SpectralExceeds H ((LOF.natCast 49 : F) / (LOF.natCast 10 : F)) := by
  intro hex
  cases hex with
  | intro v hv =>
    exact LOF.not_le_of_lt hv.2 (deg573_spectral_le H hH v)

/-! ## 5. Counterexample A571, Nonemptiness of G(8, 5), and Disproof -/

private theorem fin8_cases {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i := by
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5
  | ⟨6, _⟩ => exact h6
  | ⟨7, _⟩ => exact h7
  | ⟨k + 8, h⟩ => exact False.elim (by omega)

def a571Upper (a b : Nat) : Bool :=
  match a, b with
  | 0, 7 => true
  | 1, 2 => true | 1, 3 => true | 1, 4 => true | 1, 5 => true | 1, 6 => true
  | 2, 3 => true | 2, 4 => true | 2, 5 => true | 2, 6 => true
  | 3, 5 => true | 3, 6 => true | 3, 7 => true
  | 4, 5 => true | 4, 6 => true | 4, 7 => true
  | 5, 7 => true
  | 6, 7 => true
  | _, _ => false

def a571Adj (i j : Fin 8) : Bool :=
  a571Upper i.val j.val || a571Upper j.val i.val

theorem a571Adj_symm (i j : Fin 8) : a571Adj i j = a571Adj j i := by
  unfold a571Adj
  cases a571Upper i.val j.val <;> cases a571Upper j.val i.val <;> rfl

theorem a571Adj_loopless (i : Fin 8) : a571Adj i i = false :=
  fin8_cases (P := fun (x : Fin 8) => a571Adj x x = false) rfl rfl rfl rfl rfl rfl rfl rfl i

def A571 : SimpleGraph 8 where
  adj := fun (i j : Fin 8) => a571Adj i j = true
  symm := fun (i j : Fin 8) (h : a571Adj i j = true) => by rw [a571Adj_symm]; exact h
  loopless := fun (i : Fin 8) (h : a571Adj i i = true) => by
    rw [a571Adj_loopless i] at h; exact Bool.noConfusion h

private theorem a571_reach_zero (v : Fin 8) : Reach A571 0 v := by
  refine fin8_cases (P := fun (x : Fin 8) => Reach A571 0 x) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · exact Reach.refl 0
  · exact Reach.step (v := 3) (Reach.step (v := 7) (Reach.step (Reach.refl 0) rfl) rfl) rfl
  · exact Reach.step (v := 3) (Reach.step (v := 7) (Reach.step (Reach.refl 0) rfl) rfl) rfl
  · exact Reach.step (v := 7) (Reach.step (Reach.refl 0) rfl) rfl
  · exact Reach.step (v := 7) (Reach.step (Reach.refl 0) rfl) rfl
  · exact Reach.step (v := 7) (Reach.step (Reach.refl 0) rfl) rfl
  · exact Reach.step (v := 7) (Reach.step (Reach.refl 0) rfl) rfl
  · exact Reach.step (Reach.refl 0) rfl

theorem a571_connected : Connected A571 := by
  intro u v
  exact reach_trans A571 (reach_symm A571 (a571_reach_zero u)) (a571_reach_zero v)

private theorem a571_deg_eq (i : Fin 8) :
    deg A571 i = sumFin 8 (fun (j : Fin 8) => match a571Adj i j with | true => 1 | false => 0) := by
  unfold deg
  apply sumFin_nat_congr
  intro j
  exact cind_bool (a571Adj i j) 1 0

theorem a571_deg_0 : deg A571 0 = 1 := by rw [a571_deg_eq]; rfl
theorem a571_deg_1 : deg A571 1 = 5 := by rw [a571_deg_eq]; rfl
theorem a571_deg_2 : deg A571 2 = 5 := by rw [a571_deg_eq]; rfl
theorem a571_deg_3 : deg A571 3 = 5 := by rw [a571_deg_eq]; rfl
theorem a571_deg_4 : deg A571 4 = 5 := by rw [a571_deg_eq]; rfl
theorem a571_deg_5 : deg A571 5 = 5 := by rw [a571_deg_eq]; rfl
theorem a571_deg_6 : deg A571 6 = 5 := by rw [a571_deg_eq]; rfl
theorem a571_deg_7 : deg A571 7 = 5 := by rw [a571_deg_eq]; rfl

theorem a571_hasDegSeq571 : HasDegSeq571 A571 := by
  refine ⟨0, a571_deg_0, ?_⟩
  intro v
  refine fin8_cases (P := fun (x : Fin 8) => x ≠ 0 → deg A571 x = 5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro hv; exact False.elim (hv rfl)
  · intro _; exact a571_deg_1
  · intro _; exact a571_deg_2
  · intro _; exact a571_deg_3
  · intro _; exact a571_deg_4
  · intro _; exact a571_deg_5
  · intro _; exact a571_deg_6
  · intro _; exact a571_deg_7

theorem a571_inClass : InClass 8 5 A571 := by
  refine ⟨a571_connected, ?_, ?_⟩
  · refine ⟨0, 1, ?_⟩
    rw [a571_deg_0, a571_deg_1]
    omega
  · constructor
    · intro v
      refine fin8_cases (P := fun (x : Fin 8) => deg A571 x ≤ 5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
      · rw [a571_deg_0]; omega
      · rw [a571_deg_1]; omega
      · rw [a571_deg_2]; omega
      · rw [a571_deg_3]; omega
      · rw [a571_deg_4]; omega
      · rw [a571_deg_5]; omega
      · rw [a571_deg_6]; omega
      · rw [a571_deg_7]; omega
    · exact ⟨1, a571_deg_1⟩

def v571Nat (i : Fin 8) : Nat :=
  match i.val with
  | 0 => 10
  | 1 => 59
  | 2 => 59
  | 3 => 58
  | 4 => 58
  | 5 => 58
  | 6 => 58
  | _ => 49

def v571 {F : Type} [LinearOrderedField F] (i : Fin 8) : F :=
  LOF.natCast (v571Nat i)

private theorem v571_normSq_nat :
    sumFin 8 (fun (i : Fin 8) => v571Nat i * v571Nat i) = 22919 := by
  rfl

private theorem a571_quadForm_nat :
    sumFin 8 (fun (i : Fin 8) => sumFin 8 (fun (j : Fin 8) =>
      match a571Adj i j with | true => v571Nat i * v571Nat j | false => 0)) = 112342 := by
  rfl

theorem a571_v571_normSq {F : Type} [LinearOrderedField F] :
    normSq (v571 (F := F)) = LOF.natCast 22919 := by
  unfold normSq v571
  rw [← v571_normSq_nat, ← sumFin_natCast_eq]
  exact sumFin_congr (fun (i : Fin 8) => (LOF.natCast_mul (v571Nat i) (v571Nat i)).symm)

theorem a571_v571_quadForm {F : Type} [LinearOrderedField F] :
    quadForm A571 (v571 (F := F)) = LOF.natCast 112342 := by
  unfold quadForm v571
  rw [← a571_quadForm_nat, ← sumFin_natCast_eq]
  apply sumFin_congr
  intro i
  rw [← sumFin_natCast_eq]
  apply sumFin_congr
  intro j
  dsimp only [A571]
  rw [cind_bool (a571Adj i j)]
  cases a571Adj i j with
  | true => exact (LOF.natCast_mul (v571Nat i) (v571Nat j)).symm
  | false => rfl

theorem a571_rayleigh_gt_bound {F : Type} [LinearOrderedField F] :
    (LOF.natCast 49 : F) / (LOF.natCast 10 : F) <
      quadForm A571 (v571 (F := F)) / normSq (v571 (F := F)) := by
  have hne : (v571 (F := F)) 0 ≠ 0 :=
    LOF.ne_of_gt (LOF.natCast_pos_of_pos (by decide : 0 < v571Nat 0))
  have hns : 0 < normSq (v571 (F := F)) := normSq_pos _ ⟨0, hne⟩
  rw [LOF.lt_div_iff hns]
  have h10 : (0 : F) < LOF.natCast 10 := LOF.natCast_pos_of_pos (by omega)
  rw [a571_v571_normSq, a571_v571_quadForm,
    LinearOrderedField.mul_comm ((LOF.natCast 49 : F) / (LOF.natCast 10 : F)) (LOF.natCast 22919 : F),
    ← LOF.mul_div_assoc' (LOF.natCast 22919 : F) (LOF.natCast 49 : F) (LOF.natCast 10 : F) (LOF.ne_of_gt h10)]
  apply LOF.lt_of_mul_lt_mul_right _ h10
  rw [LinearOrderedField.div_mul_cancel _ _ (LOF.ne_of_gt h10),
    LinearOrderedField.mul_comm (LOF.natCast 22919 : F) (LOF.natCast 49 : F),
    LinearOrderedField.mul_comm (LOF.natCast 112342 : F) (LOF.natCast 10 : F),
    ← LOF.natCast_mul, ← LOF.natCast_mul]
  exact LOF.natCast_strictMono (by decide : 49 * 22919 < 10 * 112342)

theorem a571_spectral_exceeds {F : Type} [LinearOrderedField F] :
    SpectralExceeds A571 ((LOF.natCast 49 : F) / (LOF.natCast 10 : F)) := by
  have hne : (v571 (F := F)) 0 ≠ 0 :=
    LOF.ne_of_gt (LOF.natCast_pos_of_pos (by decide : 0 < v571Nat 0))
  have hns : 0 < normSq (v571 (F := F)) := normSq_pos _ ⟨0, hne⟩
  exact ⟨v571 (F := F), ⟨0, hne⟩, (LOF.lt_div_iff hns).mp a571_rayleigh_gt_bound⟩

theorem a571_beats_all_573 {F : Type} [LinearOrderedField F]
    (H : SimpleGraph 8) (hH : HasDegSeq573 H)
    (y : Fin 8 → F) (hy : ∃ (i : Fin 8), y i ≠ 0) :
    quadForm H y / normSq y ≤ (LOF.natCast 49 : F) / (LOF.natCast 10 : F) ∧
      (LOF.natCast 49 : F) / (LOF.natCast 10 : F) <
        quadForm A571 (v571 (F := F)) / normSq (v571 (F := F)) :=
  ⟨(spectralBoundLe_iff_quot H ((LOF.natCast 49 : F) / (LOF.natCast 10 : F))).mp
    (deg573_spectral_le H hH) y hy, a571_rayleigh_gt_bound⟩

def IsSpectralRadius {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (lam : F) : Prop :=
  SpectralBoundLe G lam ∧ ∀ (B : F), SpectralBoundLe G B → lam ≤ B

theorem isSpectralRadius_of_eigenpair {n : Nat} {F : Type} [LinearOrderedField F]
    (G : SimpleGraph n) (lam : F) (y : Fin n → F)
    (hup : SpectralBoundLe G lam) (heig : isEigenpair G lam y) :
    IsSpectralRadius G lam :=
  ⟨hup, fun (B : F) (hB : SpectralBoundLe G B) => eigenvalue_le_of_spectralBoundLe G B lam y hB heig⟩

private def consBool {k : Nat} (b : Bool) (f : Fin k → Bool) : Fin (k + 1) → Bool :=
  fun (i : Fin (k + 1)) =>
    match i with
    | ⟨0, _⟩ => b
    | ⟨m + 1, h⟩ => f ⟨m, by have hi : m + 1 < k + 1 := h; omega⟩

private def tailBool {k : Nat} (g : Fin (k + 1) → Bool) : Fin k → Bool :=
  fun (m : Fin k) => g ⟨m.val + 1, by have hm : m.val < k := m.isLt; omega⟩

private theorem consBool_tail {k : Nat} (g : Fin (k + 1) → Bool) :
    consBool (g ⟨0, Nat.zero_lt_succ k⟩) (tailBool g) = g := by
  apply funext
  intro i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨m + 1, _⟩ => rfl

private theorem consBool_tail_eq {k : Nat} (b : Bool) (g : Fin (k + 1) → Bool)
    (h : g ⟨0, Nat.zero_lt_succ k⟩ = b) : consBool b (tailBool g) = g := by
  rw [← h]
  exact consBool_tail g

private theorem exists_max_on_fin_fun {F : Type} [LinearOrderedField F] :
    ∀ (k : Nat) (P : (Fin k → Bool) → Prop) (f : (Fin k → Bool) → F),
      (∃ (x : Fin k → Bool), P x) →
      ∃ (xm : Fin k → Bool), P xm ∧ ∀ (x : Fin k → Bool), P x → f x ≤ f xm
  | 0, P, f, hx => by
    cases hx with
    | intro x0 hx0 =>
      refine ⟨x0, hx0, ?_⟩
      intro x _
      have heq : x = x0 := funext (fun (i : Fin 0) => False.elim (Nat.not_lt_zero i.val i.isLt))
      rw [heq]
      exact LinearOrderedField.le_refl (f x0)
  | k + 1, P, f, hx => by
    let Ptrue (t : Fin k → Bool) : Prop := P (consBool true t)
    let Pfalse (t : Fin k → Bool) : Prop := P (consBool false t)
    let ftrue (t : Fin k → Bool) : F := f (consBool true t)
    let ffalse (t : Fin k → Bool) : F := f (consBool false t)
    by_cases hT : ∃ (t : Fin k → Bool), Ptrue t
    · cases exists_max_on_fin_fun k Ptrue ftrue hT with
      | intro tT htT =>
        by_cases hF : ∃ (t : Fin k → Bool), Pfalse t
        · cases exists_max_on_fin_fun k Pfalse ffalse hF with
          | intro tF htF =>
            cases LinearOrderedField.le_total (ftrue tT) (ffalse tF) with
            | inl hTF =>
              refine ⟨consBool false tF, htF.1, ?_⟩
              intro x hPx
              cases h0 : x ⟨0, Nat.zero_lt_succ k⟩ with
              | true =>
                rw [← consBool_tail_eq true x h0] at hPx ⊢
                exact LinearOrderedField.le_trans (ftrue (tailBool x)) (ftrue tT) (ffalse tF)
                  (htT.2 (tailBool x) hPx) hTF
              | false =>
                rw [← consBool_tail_eq false x h0] at hPx ⊢
                exact htF.2 (tailBool x) hPx
            | inr hFT =>
              refine ⟨consBool true tT, htT.1, ?_⟩
              intro x hPx
              cases h0 : x ⟨0, Nat.zero_lt_succ k⟩ with
              | true =>
                rw [← consBool_tail_eq true x h0] at hPx ⊢
                exact htT.2 (tailBool x) hPx
              | false =>
                rw [← consBool_tail_eq false x h0] at hPx ⊢
                exact LinearOrderedField.le_trans (ffalse (tailBool x)) (ffalse tF) (ftrue tT)
                  (htF.2 (tailBool x) hPx) hFT
        · refine ⟨consBool true tT, htT.1, ?_⟩
          intro x hPx
          cases h0 : x ⟨0, Nat.zero_lt_succ k⟩ with
          | true =>
            rw [← consBool_tail_eq true x h0] at hPx ⊢
            exact htT.2 (tailBool x) hPx
          | false =>
            rw [← consBool_tail_eq false x h0] at hPx
            exact False.elim (hF ⟨tailBool x, hPx⟩)
    · have hF : ∃ (t : Fin k → Bool), Pfalse t := by
        cases hx with
        | intro x hPx =>
          cases h0 : x ⟨0, Nat.zero_lt_succ k⟩ with
          | true =>
            rw [← consBool_tail_eq true x h0] at hPx
            exact False.elim (hT ⟨tailBool x, hPx⟩)
          | false =>
            rw [← consBool_tail_eq false x h0] at hPx
            exact ⟨tailBool x, hPx⟩
      cases exists_max_on_fin_fun k Pfalse ffalse hF with
      | intro tF htF =>
        refine ⟨consBool false tF, htF.1, ?_⟩
        intro x hPx
        cases h0 : x ⟨0, Nat.zero_lt_succ k⟩ with
        | true =>
          rw [← consBool_tail_eq true x h0] at hPx
          exact False.elim (hT ⟨tailBool x, hPx⟩)
        | false =>
          rw [← consBool_tail_eq false x h0] at hPx ⊢
          exact htF.2 (tailBool x) hPx

private noncomputable def encodeGraph8 (G : SimpleGraph 8) : Fin 64 → Bool :=
  fun (idx : Fin 64) =>
    cind (G.adj ⟨idx.val / 8, by have hi : idx.val < 64 := idx.isLt; omega⟩
      ⟨idx.val % 8, by have hi : idx.val < 64 := idx.isLt; omega⟩) true false

private theorem encodeGraph8_inj {G₁ G₂ : SimpleGraph 8}
    (h : encodeGraph8 G₁ = encodeGraph8 G₂) : G₁ = G₂ := by
  apply SimpleGraph.ext
  intro i j
  let idx : Fin 64 := ⟨i.val * 8 + j.val, by
    have hi : i.val < 8 := i.isLt
    have hj : j.val < 8 := j.isLt
    omega⟩
  have hdiv : (⟨idx.val / 8, by have h0 : idx.val < 64 := idx.isLt; omega⟩ : Fin 8) = i :=
    Fin.ext (by
      have hi : i.val < 8 := i.isLt
      have hj : j.val < 8 := j.isLt
      change (i.val * 8 + j.val) / 8 = i.val
      omega)
  have hmod : (⟨idx.val % 8, by have h0 : idx.val < 64 := idx.isLt; omega⟩ : Fin 8) = j :=
    Fin.ext (by
      have hi : i.val < 8 := i.isLt
      have hj : j.val < 8 := j.isLt
      change (i.val * 8 + j.val) % 8 = j.val
      omega)
  have he : encodeGraph8 G₁ idx = encodeGraph8 G₂ idx := congrFun h idx
  unfold encodeGraph8 at he
  rw [hdiv, hmod] at he
  constructor
  · intro h1
    rw [cind_true h1] at he
    by_cases h2 : G₂.adj i j
    · exact h2
    · rw [cind_false h2] at he; exact False.elim (Bool.noConfusion he)
  · intro h2
    rw [cind_true h2] at he
    by_cases h1 : G₁.adj i j
    · exact h1
    · rw [cind_false h1] at he; exact False.elim (Bool.noConfusion he)

theorem exists_extremal_in_class {F : Type} [LinearOrderedField F] (lam : SimpleGraph 8 → F) :
    ∃ (Gmax : SimpleGraph 8), InClass 8 5 Gmax ∧
      ∀ (G : SimpleGraph 8), InClass 8 5 G → lam G ≤ lam Gmax := by
  let Q (b : Fin 64 → Bool) : Prop := ∃ (G : SimpleGraph 8), InClass 8 5 G ∧ encodeGraph8 G = b
  let val (b : Fin 64 → Bool) : F :=
    @dite F (Q b) (Classical.propDecidable (Q b))
      (fun (h : Q b) => lam (Classical.choose h)) (fun _ => 0)
  have hQne : ∃ (b : Fin 64 → Bool), Q b := ⟨encodeGraph8 A571, A571, a571_inClass, rfl⟩
  cases exists_max_on_fin_fun 64 Q val hQne with
  | intro bm hbm =>
    have hG : Q bm := hbm.1
    let Gmax : SimpleGraph 8 := Classical.choose hG
    have hGspec : InClass 8 5 Gmax ∧ encodeGraph8 Gmax = bm := Classical.choose_spec hG
    have hval_bm : val bm = lam Gmax := by
      dsimp only [val]
      exact dite_true_inst (Classical.propDecidable (Q bm)) hG
        (fun (h : Q bm) => lam (Classical.choose h)) (fun _ => 0)
    refine ⟨Gmax, hGspec.1, ?_⟩
    intro G hGC
    have hQG : Q (encodeGraph8 G) := ⟨G, hGC, rfl⟩
    have hvalG : val (encodeGraph8 G) = lam G := by
      dsimp only [val]
      rw [dite_true_inst (Classical.propDecidable (Q (encodeGraph8 G))) hQG
        (fun (h : Q (encodeGraph8 G)) => lam (Classical.choose h)) (fun _ => 0)]
      have hspecG : InClass 8 5 (Classical.choose hQG) ∧
          encodeGraph8 (Classical.choose hQG) = encodeGraph8 G := Classical.choose_spec hQG
      exact congrArg lam (encodeGraph8_inj hspecG.2)
    have hle := hbm.2 (encodeGraph8 G) hQG
    rw [hvalG, hval_bm] at hle
    exact hle

theorem liu_li_disproved_at_8_5 {F : Type} [LinearOrderedField F]
    (lam : SimpleGraph 8 → F) (hlam : ∀ (G : SimpleGraph 8), IsSpectralRadius G (lam G)) :
    (3 ≤ 5 ∧ 5 ≤ 8 - 2 ∧ (8 * 5) % 2 = 0) ∧
      (∀ (H : SimpleGraph 8), HasDegSeq573 H →
        lam H ≤ (LOF.natCast 49 : F) / (LOF.natCast 10 : F) ∧
        (LOF.natCast 49 : F) / (LOF.natCast 10 : F) < lam A571) ∧
      (∃ (Gmax : SimpleGraph 8), InClass 8 5 Gmax ∧
        (∀ (G : SimpleGraph 8), InClass 8 5 G → lam G ≤ lam Gmax) ∧
        ¬ HasDegSeq573 Gmax) := by
  have hbound : ∀ (H : SimpleGraph 8), HasDegSeq573 H →
      lam H ≤ (LOF.natCast 49 : F) / (LOF.natCast 10 : F) ∧
      (LOF.natCast 49 : F) / (LOF.natCast 10 : F) < lam A571 := by
    intro H hH
    have hHle : lam H ≤ (LOF.natCast 49 : F) / (LOF.natCast 10 : F) :=
      (hlam H).2 ((LOF.natCast 49 : F) / (LOF.natCast 10 : F)) (deg573_spectral_le H hH)
    have hAgt : (LOF.natCast 49 : F) / (LOF.natCast 10 : F) < lam A571 := by
      cases a571_spectral_exceeds (F := F) with
      | intro v hv =>
        have hns : 0 < normSq v := normSq_pos v hv.1
        have hvle : quadForm A571 v ≤ lam A571 * normSq v := (hlam A571).1 v
        have hlt : ((LOF.natCast 49 : F) / (LOF.natCast 10 : F)) * normSq v < lam A571 * normSq v :=
          LOF.lt_of_lt_of_le hv.2 hvle
        exact LOF.lt_of_mul_lt_mul_right hlt hns
    exact ⟨hHle, hAgt⟩
  refine ⟨⟨by omega, by omega, by decide⟩, hbound, ?_⟩
  cases exists_extremal_in_class lam with
  | intro Gmax hGmax =>
    refine ⟨Gmax, hGmax.1, hGmax.2, ?_⟩
    intro h573
    have hA_le : lam A571 ≤ lam Gmax := hGmax.2 A571 a571_inClass
    have hpair := hbound Gmax h573
    have hlt : lam Gmax < lam A571 := LOF.lt_of_le_of_lt hpair.1 hpair.2
    exact LOF.not_le_of_lt hlt hA_le

theorem liu_li_counterexample_ratQ :
    InClass 8 5 A571 ∧ HasDegSeq571 A571 ∧
      SpectralExceeds A571 ((LOF.natCast 49 : RatQ) / (LOF.natCast 10 : RatQ)) ∧
      ((LOF.natCast 49 : RatQ) / (LOF.natCast 10 : RatQ)) <
        quadForm A571 (v571 (F := RatQ)) / normSq (v571 (F := RatQ)) ∧
      (∀ (H : SimpleGraph 8), HasDegSeq573 H →
        SpectralBoundLe H ((LOF.natCast 49 : RatQ) / (LOF.natCast 10 : RatQ)) ∧
        (∀ (mu : RatQ) (y : Fin 8 → RatQ), isEigenpair H mu y →
          mu ≤ ((LOF.natCast 49 : RatQ) / (LOF.natCast 10 : RatQ))) ∧
        (∀ (y : Fin 8 → RatQ), (∃ (i : Fin 8), y i ≠ 0) →
          quadForm H y / normSq y <
            quadForm A571 (v571 (F := RatQ)) / normSq (v571 (F := RatQ)))) := by
  refine ⟨a571_inClass, a571_hasDegSeq571, a571_spectral_exceeds, a571_rayleigh_gt_bound, ?_⟩
  intro H hH
  refine ⟨deg573_spectral_le H hH, fun (mu : RatQ) (y : Fin 8 → RatQ) (hy : isEigenpair H mu y) =>
    deg573_eigenvalue_le H hH mu y hy, ?_⟩
  intro y hy
  have h := a571_beats_all_573 (F := RatQ) H hH y hy
  exact LOF.lt_of_le_of_lt h.1 h.2

end UnsolvedScience.FORM21546
