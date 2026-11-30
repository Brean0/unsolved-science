/-!
# FORM-20709: Refutation of Geno Nikolov's Conjecture (G.N.)

Paper: Liudmyla Kryvonos (ed.), "Open problems on polynomials, their zero
distribution and related questions: 2023", arXiv:2312.07754 (2023), Section IV
("Snake polynomials with positive Chebyshev expansions", Geno Nikolov), lines 646-648.

Verbatim Problem Statement (`Sofia_Open_problems.tex`, Conjecture (G.N.), lines 646-648):
  "If \mu >= 0 is a continuous even convex function in [-1,1], then the associated
   with \mu snake polynomials have non-negative expansion in the Chebyshev polynomials
   of the first kind."

Context (`Sofia_Open_problems.tex`, lines 595-617):
  Let P_m denote algebraic polynomials of degree at most m. For a continuous majorant
  \mu >= 0 on [-1,1] for which there exists a nonzero P in P_n with -\mu(x) <= P(x) <= \mu(x)
  on [-1,1], the n-th snake polynomial \omega_\mu in P_n is uniquely determined
  (up to orientation) by:
    a) |\omega_\mu(x)| <= \mu(x) for x in [-1,1];
    b) there exist 1 >= \tau_0^* > ... > \tau_n^* >= -1 with
       \omega_\mu(\tau_i^*) = (-1)^i \mu(\tau_i^*), i = 0, ..., n.

Counterexample (over any `LinearOrderedField F`, instantiated unconditionally by
`abbrev RatQ : Type := Quot QRel`):
  \mu(x) = 2401 + 240 x^2 - 40 x^4
  Q4(x)  = 2401 - 19840 x^2 + 20040 x^4 = 2505 T_4(x) + 100 T_2(x) - 4 T_0(x).

Formalized Results:
  1. Pure Lean 4 core (`Init` only, no Mathlib, only standard foundational declarations)
     `Ring` and `LinearOrderedField` hierarchy plus constructive `RatQ` instance.
  2. Majorant properties of \mu on [-1,1]_F:
     evenness (`mu_even`), positivity \mu(x) >= 2401 (`mu_ge_2401`), nonzero
     dominated polynomial P_0(x) = 1 in P_4 (`one_dominated`), 480-Lipschitz and
     epsilon-delta continuity (`mu_lipschitz`, `mu_continuous`), and Jensen convexity
     (`mu_convex`) via exact ordered-field sum-of-squares identity.
  3. Snake polynomial properties of Q4 (`Q4_isSnakePoly`):
     |\mu| domination via \mu - Q4 = 20080 x^2 (1 - x^2) and
     \mu + Q4 = 2 (100 x^2 - 49)^2, and alternation at 1 > 7/10 > 0 > -7/10 > -1.
  4. Uniqueness of the degree-4 snake polynomial up to sign over ANY
     `LinearOrderedField F` (`snakePoly_unique`, `snakePoly_unique_up_to_sign`),
     proved purely algebraically via degree-4 and degree-2 Taylor shifts without IVT.
  5. Uniqueness of Chebyshev expansion (`chebExpand_unique`) and refutation of
     Conjecture (G.N.) for BOTH orientations +Q4 (a_0 = -4 < 0) and -Q4
     (a_4 = -2505 < 0, a_2 = -100 < 0): `nikolov_conjecture_GN_disproved` and
     `nikolov_conjecture_GN_disproved_ratQ`.

Explicit Scope:
  ONLY Geno Nikolov's Conjecture (G.N.) in Section IV (lines 646-648) of
  arXiv:2312.07754 is addressed and disproved. The Open Problem in Section IV
  (lines 638-644), Problems 1-2 in Section IV (lines 653-686), and all open
  problems/conjectures in Sections I-III, V, and VI remain open and unaddressed.
-/

namespace FORM20709

-- ============================================================================
-- 1. Pure-Core Algebraic Hierarchy (`Ring`, `LinearOrderedField`)
-- ============================================================================

class Ring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  add_assoc : ∀ (a : R) (b : R) (c : R), add (add a b) c = add a (add b c)
  add_comm : ∀ (a : R) (b : R), add a b = add b a
  zero_add : ∀ (a : R), add zero a = a
  neg_add : ∀ (a : R), add (neg a) a = zero
  sub_eq_add_neg : ∀ (a : R) (b : R), sub a b = add a (neg b)
  mul_assoc : ∀ (a : R) (b : R) (c : R), mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ (a : R) (b : R), mul a b = mul b a
  one_mul : ∀ (a : R), mul one a = a
  mul_add : ∀ (a : R) (b : R) (c : R), mul a (add b c) = add (mul a b) (mul a c)

instance {R : Type} [Ring R] : Add R := ⟨Ring.add⟩
instance {R : Type} [Ring R] : Neg R := ⟨Ring.neg⟩
instance {R : Type} [Ring R] : Sub R := ⟨Ring.sub⟩
instance {R : Type} [Ring R] : Mul R := ⟨Ring.mul⟩
instance {R : Type} [Ring R] : OfNat R 0 := ⟨Ring.zero⟩
instance {R : Type} [Ring R] : OfNat R 1 := ⟨Ring.one⟩

class LinearOrderedField (F : Type) extends Ring F, LT F, LE F where
  inv : F → F
  one_ne_zero : (1 : F) ≠ 0
  mul_inv_cancel : ∀ (a : F), a ≠ 0 → a * inv a = 1
  le_iff_lt_or_eq : ∀ (a : F) (b : F), a ≤ b ↔ a < b ∨ a = b
  lt_irrefl : ∀ (a : F), ¬ (a < a)
  lt_trans : ∀ (a : F) (b : F) (c : F), a < b → b < c → a < c
  lt_total : ∀ (a : F) (b : F), a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ (a : F) (b : F) (c : F), a < b → c + a < c + b
  mul_pos : ∀ (a : F) (b : F), 0 < a → 0 < b → 0 < a * b

namespace Alg

theorem add_assoc {R : Type} [Ring R] (a b c : R) : (a + b) + c = a + (b + c) := Ring.add_assoc a b c
theorem add_comm {R : Type} [Ring R] (a b : R) : a + b = b + a := Ring.add_comm a b
theorem zero_add {R : Type} [Ring R] (a : R) : (0 : R) + a = a := Ring.zero_add a
theorem neg_add {R : Type} [Ring R] (a : R) : -a + a = 0 := Ring.neg_add a
theorem sub_eq_add_neg {R : Type} [Ring R] (a b : R) : a - b = a + -b := Ring.sub_eq_add_neg a b
theorem mul_assoc {R : Type} [Ring R] (a b c : R) : (a * b) * c = a * (b * c) := Ring.mul_assoc a b c
theorem mul_comm {R : Type} [Ring R] (a b : R) : a * b = b * a := Ring.mul_comm a b
theorem one_mul {R : Type} [Ring R] (a : R) : (1 : R) * a = a := Ring.one_mul a
theorem mul_add {R : Type} [Ring R] (a b c : R) : a * (b + c) = a * b + a * c := Ring.mul_add a b c

theorem add_zero {R : Type} [Ring R] (a : R) : a + 0 = a := by rw [add_comm, zero_add]
theorem add_neg {R : Type} [Ring R] (a : R) : a + -a = 0 := by rw [add_comm, neg_add]
theorem mul_one {R : Type} [Ring R] (a : R) : a * 1 = a := by rw [mul_comm, one_mul]
theorem add_mul {R : Type} [Ring R] (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem mul_left_comm {R : Type} [Ring R] (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem mul_right_comm {R : Type} [Ring R] (a b c : R) : (a * b) * c = (a * c) * b := by
  rw [mul_assoc, mul_comm b c, ← mul_assoc]
theorem add_left_comm {R : Type} [Ring R] (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem add_right_comm {R : Type} [Ring R] (a b c : R) : (a + b) + c = (a + c) + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]
theorem add_add_add_comm {R : Type} [Ring R] (a b c d : R) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, add_left_comm b c d, ← add_assoc]
theorem mul_mul_mul_comm {R : Type} [Ring R] (a b c d : R) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc, mul_left_comm b c d, ← mul_assoc]

theorem add_left_cancel {R : Type} [Ring R] {a b c : R} (h : c + a = c + b) : a = b := by
  have h1 : (-c) + (c + a) = (-c) + (c + b) := by rw [h]
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
theorem add_right_cancel {R : Type} [Ring R] {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h; exact add_left_cancel h

theorem zero_mul {R : Type} [Ring R] (a : R) : (0 : R) * a = 0 := by
  have h : (0 : R) * a + (0 : R) * a = (0 : R) * a + 0 := by
    calc (0 : R) * a + (0 : R) * a = ((0 : R) + 0) * a := (add_mul 0 0 a).symm
      _ = (0 : R) * a := by rw [zero_add]
      _ = (0 : R) * a + 0 := (add_zero ((0 : R) * a)).symm
  exact add_left_cancel h
theorem mul_zero {R : Type} [Ring R] (a : R) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem eq_neg_of_add_eq_zero {R : Type} [Ring R] {a b : R} (h : a + b = 0) : a = -b := by
  have h1 : a + b = -b + b := by rw [h, neg_add]
  exact add_right_cancel h1
theorem neg_mul {R : Type} [Ring R] (a b : R) : (-a) * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero; rw [← add_mul, neg_add, zero_mul]
theorem mul_neg {R : Type} [Ring R] (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]
theorem neg_neg {R : Type} [Ring R] (a : R) : -(-a) = a :=
  (eq_neg_of_add_eq_zero (add_neg a)).symm
theorem neg_zero {R : Type} [Ring R] : -(0 : R) = 0 :=
  (eq_neg_of_add_eq_zero (add_zero (0 : R))).symm
theorem neg_add_distrib {R : Type} [Ring R] (a b : R) : -(a + b) = -a + -b := by
  apply Eq.symm; apply eq_neg_of_add_eq_zero
  rw [add_add_add_comm, neg_add, neg_add, add_zero]

theorem sub_self {R : Type} [Ring R] (a : R) : a - a = 0 := by rw [sub_eq_add_neg, add_neg]
theorem sub_zero {R : Type} [Ring R] (a : R) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
theorem zero_sub {R : Type} [Ring R] (a : R) : (0 : R) - a = -a := by rw [sub_eq_add_neg, zero_add]
theorem mul_sub {R : Type} [Ring R] (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]
theorem sub_mul {R : Type} [Ring R] (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]
theorem sub_eq_zero_iff {R : Type} [Ring R] (a b : R) : a - b = 0 ↔ a = b := by
  constructor
  · intro h; rw [sub_eq_add_neg] at h
    have h1 : a = -(-b) := eq_neg_of_add_eq_zero h; rw [neg_neg] at h1; exact h1
  · intro h; rw [h, sub_self]
theorem neg_sub {R : Type} [Ring R] (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add_distrib, neg_neg, add_comm, ← sub_eq_add_neg]
theorem sub_add_cancel {R : Type} [Ring R] (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add, add_zero]
theorem add_sub_cancel {R : Type} [Ring R] (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg, add_zero]
theorem sub_add_sub_cancel {R : Type} [Ring R] (a b c : R) : (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc a (-b) (b + -c),
      ← add_assoc (-b) b (-c), neg_add, zero_add, ← sub_eq_add_neg]
theorem sq_neg {R : Type} [Ring R] (a : R) : (-a) * (-a) = a * a := by rw [neg_mul, mul_neg, neg_neg]

def ofNat {R : Type} [Ring R] : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 2 => ofNat (n + 1) + 1

theorem ofNat_zero {R : Type} [Ring R] : (ofNat 0 : R) = 0 := rfl
theorem ofNat_one {R : Type} [Ring R] : (ofNat 1 : R) = 1 := rfl
theorem ofNat_succ {R : Type} [Ring R] (n : Nat) : (ofNat (n + 1) : R) = ofNat n + 1 := by
  cases n with | zero => simp only [ofNat, zero_add] | succ k => rfl
theorem ofNat_add {R : Type} [Ring R] (a b : Nat) : (ofNat (a + b) : R) = ofNat a + ofNat b := by
  induction b with
  | zero => simp only [Nat.add_zero, ofNat_zero, add_zero]
  | succ k ih => have h1 : a + (k + 1) = (a + k) + 1 := rfl; rw [h1, ofNat_succ, ih, ofNat_succ, add_assoc]
theorem ofNat_mul {R : Type} [Ring R] (a b : Nat) : (ofNat (a * b) : R) = ofNat a * ofNat b := by
  induction b with
  | zero => simp only [Nat.mul_zero, ofNat_zero, mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNat_add, ih, ofNat_succ, mul_add, mul_one]
theorem ofNat_add_eq {R : Type} [Ring R] (c a b : Nat) (h : c = a + b) :
    (ofNat c : R) = ofNat a + ofNat b := by rw [h, ofNat_add]
theorem ofNat_mul_eq {R : Type} [Ring R] (c a b : Nat) (h : c = a * b) :
    (ofNat c : R) = ofNat a * ofNat b := by rw [h, ofNat_mul]
theorem two_mul {R : Type} [Ring R] (a : R) : ofNat 2 * a = a + a := by
  rw [ofNat_succ, ofNat_one, add_mul, one_mul]
theorem one_add_one {R : Type} [Ring R] : (1 : R) + 1 = ofNat 2 := by
  rw [← ofNat_one (R := R), ← ofNat_add_eq 2 1 1 rfl]
theorem one_add_two {R : Type} [Ring R] : (1 : R) + ofNat 2 = ofNat 3 := by
  rw [← ofNat_one (R := R), ← ofNat_add_eq 3 1 2 rfl]
theorem two_add_one {R : Type} [Ring R] : (ofNat 2 : R) + 1 = ofNat 3 := by
  rw [← ofNat_succ 2]

theorem lt_irrefl {F : Type} [LinearOrderedField F] (a : F) : ¬ (a < a) := LinearOrderedField.lt_irrefl a
theorem lt_trans {F : Type} [LinearOrderedField F] {a b c : F} (h1 : a < b) (h2 : b < c) : a < c :=
  LinearOrderedField.lt_trans a b c h1 h2
theorem lt_total {F : Type} [LinearOrderedField F] (a b : F) : a < b ∨ a = b ∨ b < a :=
  LinearOrderedField.lt_total a b
theorem le_iff_lt_or_eq {F : Type} [LinearOrderedField F] (a b : F) : a ≤ b ↔ a < b ∨ a = b :=
  LinearOrderedField.le_iff_lt_or_eq a b
theorem add_lt_add_left {F : Type} [LinearOrderedField F] {a b : F} (h : a < b) (c : F) :
    c + a < c + b := LinearOrderedField.add_lt_add_left a b c h
theorem mul_pos {F : Type} [LinearOrderedField F] {a b : F} (ha : 0 < a) (hb : 0 < b) :
    0 < a * b := LinearOrderedField.mul_pos a b ha hb
theorem mul_inv_cancel {F : Type} [LinearOrderedField F] {a : F} (ha : a ≠ 0) :
    a * LinearOrderedField.inv a = 1 := LinearOrderedField.mul_inv_cancel a ha
theorem inv_mul_cancel {F : Type} [LinearOrderedField F] {a : F} (ha : a ≠ 0) :
    LinearOrderedField.inv a * a = 1 := by rw [mul_comm]; exact mul_inv_cancel ha

theorem mul_eq_zero {F : Type} [LinearOrderedField F] {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc b = (1 : F) * b := (one_mul b).symm
      _ = (LinearOrderedField.inv a * a) * b := by rw [inv_mul_cancel ha]
      _ = LinearOrderedField.inv a * (a * b) := mul_assoc _ _ _
      _ = LinearOrderedField.inv a * 0 := by rw [h]
      _ = 0 := mul_zero _

theorem ne_of_lt {F : Type} [LinearOrderedField F] {a b : F} (h : a < b) : a ≠ b := by
  intro hab; rw [hab] at h; exact lt_irrefl b h
theorem ne_of_gt {F : Type} [LinearOrderedField F] {a b : F} (h : b < a) : a ≠ b :=
  fun hab => ne_of_lt h hab.symm
theorem le_refl {F : Type} [LinearOrderedField F] (a : F) : a ≤ a :=
  (le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt {F : Type} [LinearOrderedField F] {a b : F} (h : a < b) : a ≤ b :=
  (le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem le_trans {F : Type} [LinearOrderedField F] {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (le_iff_lt_or_eq a b).mp h1 with hlt1 | rfl
  · rcases (le_iff_lt_or_eq b c).mp h2 with hlt2 | rfl
    · exact le_of_lt (lt_trans hlt1 hlt2)
    · exact le_of_lt hlt1
  · exact h2
theorem lt_of_le_of_lt {F : Type} [LinearOrderedField F] {a b c : F}
    (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (le_iff_lt_or_eq a b).mp h1 with hlt | rfl; exact lt_trans hlt h2; exact h2
theorem lt_of_lt_of_le {F : Type} [LinearOrderedField F] {a b c : F}
    (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (le_iff_lt_or_eq b c).mp h2 with hlt | rfl; exact lt_trans h1 hlt; exact h1
theorem not_lt_of_le {F : Type} [LinearOrderedField F] {a b : F} (h : a ≤ b) : ¬ (b < a) :=
  fun hba => lt_irrefl a (lt_of_le_of_lt h hba)
theorem not_le_of_lt {F : Type} [LinearOrderedField F] {a b : F} (h : a < b) : ¬ (b ≤ a) :=
  fun hba => not_lt_of_le hba h
theorem le_antisymm {F : Type} [LinearOrderedField F] {a b : F} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases (le_iff_lt_or_eq a b).mp h1 with hlt | heq
  · exact absurd hlt (not_lt_of_le h2)
  · exact heq
theorem le_total {F : Type} [LinearOrderedField F] (a b : F) : a ≤ b ∨ b ≤ a := by
  rcases lt_total a b with h | h | h
  · exact Or.inl (le_of_lt h)
  · rw [h]; exact Or.inl (le_refl b)
  · exact Or.inr (le_of_lt h)

theorem add_lt_add_right {F : Type} [LinearOrderedField F] {a b : F} (h : a < b) (c : F) :
    a + c < b + c := by rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c
theorem add_le_add_left {F : Type} [LinearOrderedField F] {a b : F} (h : a ≤ b) (c : F) :
    c + a ≤ c + b := by
  rcases (le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt (add_lt_add_left hlt c)
  · exact le_refl (c + a)
theorem add_le_add_right {F : Type} [LinearOrderedField F] {a b : F} (h : a ≤ b) (c : F) :
    a + c ≤ b + c := by rw [add_comm a c, add_comm b c]; exact add_le_add_left h c
theorem add_le_add {F : Type} [LinearOrderedField F] {a b c d : F}
    (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
theorem add_nonneg {F : Type} [LinearOrderedField F] {a b : F}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rw [add_zero] at h
  exact h

theorem sub_pos_iff {F : Type} [LinearOrderedField F] (a b : F) : 0 < b - a ↔ a < b := by
  constructor
  · intro h; have h1 : 0 + a < (b - a) + a := add_lt_add_right h a
    rw [zero_add, sub_add_cancel] at h1; exact h1
  · intro h; have h1 : a + (-a) < b + (-a) := add_lt_add_right h (-a)
    rw [add_neg, ← sub_eq_add_neg] at h1; exact h1
theorem sub_nonneg_iff {F : Type} [LinearOrderedField F] (a b : F) : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h; have h1 : 0 + a ≤ (b - a) + a := add_le_add_right h a
    rw [zero_add, sub_add_cancel] at h1; exact h1
  · intro h; have h1 : a + (-a) ≤ b + (-a) := add_le_add_right h (-a)
    rw [add_neg, ← sub_eq_add_neg] at h1; exact h1

theorem neg_pos_of_neg {F : Type} [LinearOrderedField F] {a : F} (h : a < 0) : 0 < -a := by
  have h1 : a + (-a) < 0 + (-a) := add_lt_add_right h (-a); rw [add_neg, zero_add] at h1; exact h1
theorem neg_lt_zero_of_pos {F : Type} [LinearOrderedField F] {a : F} (h : 0 < a) : -a < 0 := by
  have h1 : 0 + (-a) < a + (-a) := add_lt_add_right h (-a); rw [zero_add, add_neg] at h1; exact h1
theorem neg_nonneg_of_nonpos {F : Type} [LinearOrderedField F] {a : F} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 : a + (-a) ≤ 0 + (-a) := add_le_add_right h (-a); rw [add_neg, zero_add] at h1; exact h1
theorem neg_nonpos_of_nonneg {F : Type} [LinearOrderedField F] {a : F} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 : 0 + (-a) ≤ a + (-a) := add_le_add_right h (-a); rw [zero_add, add_neg] at h1; exact h1
theorem neg_lt_neg {F : Type} [LinearOrderedField F] {a b : F} (h : a < b) : -b < -a := by
  apply (sub_pos_iff (-b) (-a)).mp
  rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]; exact (sub_pos_iff a b).mpr h
theorem neg_le_neg {F : Type} [LinearOrderedField F] {a b : F} (h : a ≤ b) : -b ≤ -a := by
  apply (sub_nonneg_iff (-b) (-a)).mp
  rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]; exact (sub_nonneg_iff a b).mpr h

theorem zero_lt_one {F : Type} [LinearOrderedField F] : (0 : F) < 1 := by
  rcases lt_total (0 : F) 1 with h | h | h
  · exact h
  · exact absurd h.symm LinearOrderedField.one_ne_zero
  · have hneg : (0 : F) < -1 := neg_pos_of_neg h
    have hmul : (0 : F) < (-1 : F) * (-1) := mul_pos hneg hneg
    rw [sq_neg, one_mul] at hmul; exact absurd (lt_trans hmul h) (lt_irrefl 0)

theorem mul_lt_mul_of_pos_left {F : Type} [LinearOrderedField F] {a b c : F}
    (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply (sub_pos_iff (c * a) (c * b)).mp; rw [← mul_sub]; exact mul_pos hc ((sub_pos_iff a b).mpr h)
theorem mul_lt_mul_of_pos_right {F : Type} [LinearOrderedField F] {a b c : F}
    (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc
theorem mul_le_mul_of_nonneg_left {F : Type} [LinearOrderedField F] {a b c : F}
    (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rcases (le_iff_lt_or_eq 0 c).mp hc with hcp | hcz
  · rcases (le_iff_lt_or_eq a b).mp h with hlt | rfl
    · exact le_of_lt (mul_lt_mul_of_pos_left hlt hcp)
    · exact le_refl (c * a)
  · rw [← hcz, zero_mul, zero_mul]; exact le_refl 0
theorem mul_le_mul_of_nonneg_right {F : Type} [LinearOrderedField F] {a b c : F}
    (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc
theorem mul_nonneg {F : Type} [LinearOrderedField F] {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h1 : a * 0 ≤ a * b := mul_le_mul_of_nonneg_left hb ha; rw [mul_zero] at h1; exact h1

theorem sq_nonneg {F : Type} [LinearOrderedField F] (a : F) : 0 ≤ a * a := by
  rcases le_total (0 : F) a with ha | ha
  · exact mul_nonneg ha ha
  · rw [← sq_neg a]; exact mul_nonneg (neg_nonneg_of_nonpos ha) (neg_nonneg_of_nonpos ha)
theorem sq_pos_of_ne_zero {F : Type} [LinearOrderedField F] {a : F} (ha : a ≠ 0) : 0 < a * a := by
  rcases lt_total (0 : F) a with hp | hz | hn
  · exact mul_pos hp hp
  · exact absurd hz.symm ha
  · rw [← sq_neg a]; exact mul_pos (neg_pos_of_neg hn) (neg_pos_of_neg hn)

theorem mul_neg_of_pos_of_neg {F : Type} [LinearOrderedField F] {a b : F}
    (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h1 : 0 < a * (-b) := mul_pos ha (neg_pos_of_neg hb)
  have h2 : -(a * (-b)) < -0 := neg_lt_neg h1
  rw [mul_neg, neg_neg, neg_zero] at h2; exact h2
theorem mul_neg_of_neg_of_pos {F : Type} [LinearOrderedField F] {a b : F}
    (ha : a < 0) (hb : 0 < b) : a * b < 0 := by rw [mul_comm]; exact mul_neg_of_pos_of_neg hb ha

theorem pos_of_mul_pos_left {F : Type} [LinearOrderedField F] {a b : F}
    (h : 0 < a * b) (hb : 0 < b) : 0 < a := by
  rcases lt_total (0 : F) a with ha | ha | ha
  · exact ha
  · rw [← ha, zero_mul] at h; exact absurd h (lt_irrefl 0)
  · exact absurd (lt_trans h (mul_neg_of_neg_of_pos ha hb)) (lt_irrefl 0)
theorem neg_of_mul_pos_neg {F : Type} [LinearOrderedField F] {a b : F}
    (h : 0 < a * b) (hb : b < 0) : a < 0 := by
  rcases lt_total (0 : F) a with ha | ha | ha
  · exact absurd (lt_trans h (mul_neg_of_pos_of_neg ha hb)) (lt_irrefl 0)
  · rw [← ha, zero_mul] at h; exact absurd h (lt_irrefl 0)
  · exact ha

theorem inv_pos {F : Type} [LinearOrderedField F] {a : F} (ha : 0 < a) :
    0 < LinearOrderedField.inv a := by
  have hpos : 0 < LinearOrderedField.inv a * a := by
    rw [inv_mul_cancel (ne_of_gt ha)]; exact zero_lt_one
  exact pos_of_mul_pos_left hpos ha

theorem ofNat_nonneg {F : Type} [LinearOrderedField F] (n : Nat) : (0 : F) ≤ ofNat n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [ofNat_succ]
    have h0 : (0 : F) + 0 ≤ ofNat k + 1 := add_le_add ih (le_of_lt (zero_lt_one (F := F)))
    rw [add_zero] at h0; exact h0
theorem ofNat_pos {F : Type} [LinearOrderedField F] {n : Nat} (hn : 0 < n) : (0 : F) < ofNat n := by
  cases n with
  | zero => exfalso; omega
  | succ k =>
    rw [ofNat_succ]
    have h1 : (0 : F) + 1 ≤ ofNat k + 1 := add_le_add_right (ofNat_nonneg (F := F) k) 1
    rw [zero_add] at h1; exact lt_of_lt_of_le zero_lt_one h1
theorem ofNat_ne_zero {F : Type} [LinearOrderedField F] {n : Nat} (hn : 0 < n) :
    (ofNat n : F) ≠ 0 := ne_of_gt (ofNat_pos hn)
theorem ofNat_lt_ofNat {F : Type} [LinearOrderedField F] {a b : Nat} (h : a < b) :
    (ofNat a : F) < ofNat b := by
  have hd : b = a + (b - a) := by omega
  have hpos : 0 < b - a := by omega
  rw [hd, ofNat_add]
  have hlt : (ofNat a : F) + 0 < ofNat a + ofNat (b - a) :=
    add_lt_add_left (ofNat_pos (F := F) hpos) (ofNat a)
  rw [add_zero] at hlt; exact hlt

theorem exists_pos_le_two {F : Type} [LinearOrderedField F] {a b : F}
    (ha : 0 < a) (hb : 0 < b) : ∃ (d : F), 0 < d ∧ d ≤ a ∧ d ≤ b := by
  rcases lt_total a b with h | h | h
  · exact ⟨a, ha, le_refl a, le_of_lt h⟩
  · exact ⟨a, ha, le_refl a, by rw [h]; exact le_refl b⟩
  · exact ⟨b, hb, le_of_lt h, le_refl b⟩

theorem nonneg_of_two_mul_nonneg {F : Type} [LinearOrderedField F] {a : F}
    (h : 0 ≤ ofNat 2 * a) : 0 ≤ a := by
  have h2 : (0 : F) < ofNat 2 := ofNat_pos (by omega)
  have hm : (0 : F) ≤ LinearOrderedField.inv (ofNat 2) * (ofNat 2 * a) :=
    mul_nonneg (le_of_lt (inv_pos h2)) h
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt h2), one_mul] at hm; exact hm

end Alg

-- ============================================================================
-- 2. Constructive LinearOrderedField Instance `RatQ := Quot QRel`
-- ============================================================================

private theorem int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [Int.mul_comm, Int.mul_add, Int.mul_comm c a, Int.mul_comm c b]
private theorem int_mul_one (a : Int) : a * 1 = a := by rw [Int.mul_comm, Int.one_mul]
private theorem int_zero_mul (a : Int) : 0 * a = 0 := by rw [Int.mul_comm, Int.mul_zero]
private theorem int_mul_right_comm (a b c : Int) : (a * b) * c = (a * c) * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]
private theorem int_mul4_swap24 (a b c d : Int) : (a * b) * (c * d) = (a * d) * (c * b) := by
  calc (a * b) * (c * d) = a * (b * (c * d)) := Int.mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [← Int.mul_assoc b c d]
    _ = a * (d * (b * c)) := by rw [Int.mul_comm (b * c) d]
    _ = (a * d) * (b * c) := (Int.mul_assoc a d (b * c)).symm
    _ = (a * d) * (c * b) := by rw [Int.mul_comm b c]
private theorem int_mul4_mid (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_comm c d, int_mul4_swap24 a b d c, Int.mul_comm d b]
private theorem int_neg_mul (a b : Int) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← int_add_mul]
    have h0 : a + -a = 0 := by omega
    rw [h0, int_zero_mul]
  omega
private theorem int_mul_neg (a b : Int) : a * (-b) = -(a * b) := by
  rw [Int.mul_comm, int_neg_mul, Int.mul_comm]
private theorem int_ofNat_mul (m n : Nat) : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := by
  change (m : Int) * (n : Int) = ((m * n : Nat) : Int)
  induction m with
  | zero =>
    have h0 : ((0 : Nat) : Int) = 0 := by omega
    rw [h0, Nat.zero_mul, h0, int_zero_mul]
  | succ k ih =>
    have hs : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hm : (k + 1) * n = k * n + n := Nat.succ_mul k n
    have ha : ((k * n + n : Nat) : Int) = ((k * n : Nat) : Int) + (n : Int) := by omega
    rw [hs, int_add_mul, ih, Int.one_mul, hm, ha]

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change 0 < (m : Int) at ha; change 0 < (n : Int) at hb
      have hmn : 0 < m * n := Nat.mul_pos (by omega) (by omega)
      rw [int_ofNat_mul]; change 0 < ((m * n : Nat) : Int); omega
    | negSucc _ => exfalso; omega
  | negSucc _ => exfalso; omega

private theorem int_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · by_cases hb : b = 0
    · exact Or.inr hb
    · exfalso
      by_cases hap : 0 < a
      · by_cases hbp : 0 < b
        · have hp : 0 < a * b := int_mul_pos hap hbp; omega
        · have hp : 0 < a * (-b) := int_mul_pos hap (by omega); rw [int_mul_neg] at hp; omega
      · by_cases hbp : 0 < b
        · have hp : 0 < (-a) * b := int_mul_pos (by omega) hbp; rw [int_neg_mul] at hp; omega
        · have hp : 0 < (-a) * (-b) := int_mul_pos (by omega) (by omega)
          rw [int_neg_mul, int_mul_neg] at hp; omega

private theorem int_mul_cancel_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := by
    have hs : a - b = a + -b := by omega
    rw [hs, int_add_mul, int_neg_mul]; omega
  rcases int_mul_eq_zero h0 with hab | _
  · omega
  · exfalso; omega

private theorem int_mul_lt_mul_pos {a b c : Int} (hc : 0 < c) (h : a < b) : a * c < b * c := by
  have hp : 0 < (b - a) * c := int_mul_pos (by omega) hc
  have hs : b - a = b + -a := by omega
  rw [hs, int_add_mul, int_neg_mul] at hp; omega

private theorem int_lt_of_mul_lt_pos {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso; by_cases heq : a = b
    · rw [heq] at h; omega
    · have hp : 0 < (a - b) * c := int_mul_pos (by omega) hc
      have hs : a - b = a + -b := by omega
      rw [hs, int_add_mul, int_neg_mul] at hp; omega

structure QRaw where
  num : Int
  denPred : Nat

def QRaw.den (a : QRaw) : Int := (a.denPred : Int) + 1
private theorem qraw_den_pos (a : QRaw) : 0 < a.den := by unfold QRaw.den; omega
def QRel (a b : QRaw) : Prop := a.num * b.den = b.num * a.den
private theorem qrel_symm {a b : QRaw} (h : QRel a b) : QRel b a := h.symm
private theorem qrel_trans {a b c : QRaw} (hab : QRel a b) (hbc : QRel b c) : QRel a c := by
  unfold QRel at *; apply int_mul_cancel_pos (qraw_den_pos b)
  calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := int_mul_right_comm _ _ _
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := int_mul_right_comm _ _ _
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = (c.num * a.den) * b.den := int_mul_right_comm _ _ _

abbrev RatQ : Type := Quot QRel

private theorem q_rep (x : RatQ) : ∃ (a : QRaw), Quot.mk QRel a = x :=
  @Quot.ind QRaw QRel (fun q => ∃ (a : QRaw), Quot.mk QRel a = q) (fun a => ⟨a, rfl⟩) x

private def liftQ2 {β : Sort u} (f : QRaw → QRaw → β)
    (h1 : ∀ (a₁ : QRaw) (a₂ : QRaw) (b : QRaw), QRel a₁ a₂ → f a₁ b = f a₂ b)
    (h2 : ∀ (a : QRaw) (b₁ : QRaw) (b₂ : QRaw), QRel b₁ b₂ → f a b₁ = f a b₂) :
    RatQ → RatQ → β :=
  Quot.lift (fun a => Quot.lift (f a) (fun b₁ b₂ hb => h2 a b₁ b₂ hb))
    (fun a₁ a₂ ha => funext (fun q =>
      @Quot.ind QRaw QRel
        (fun q => Quot.lift (f a₁) (fun b₁ b₂ hb => h2 a₁ b₁ b₂ hb) q =
                  Quot.lift (f a₂) (fun b₁ b₂ hb => h2 a₂ b₁ b₂ hb) q)
        (fun b => h1 a₁ a₂ b ha) q))

private def qZeroRaw : QRaw := ⟨0, 0⟩
private def qOneRaw : QRaw := ⟨1, 0⟩
private def qAddRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.denPred * b.denPred + a.denPred + b.denPred⟩
private def qNegRaw (a : QRaw) : QRaw := ⟨-a.num, a.denPred⟩
private def qMulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.denPred * b.denPred + a.denPred + b.denPred⟩
private def qInvRaw (a : QRaw) : QRaw :=
  match a.num with
  | Int.ofNat 0 => ⟨0, 0⟩
  | Int.ofNat (k + 1) => ⟨a.den, k⟩
  | Int.negSucc k => ⟨-a.den, k⟩

private theorem qAddRaw_den (a b : QRaw) : (qAddRaw a b).den = a.den * b.den := by
  unfold qAddRaw QRaw.den
  have h1 : ((a.denPred * b.denPred + a.denPred + b.denPred : Nat) : Int) + 1 =
      ((a.denPred * b.denPred : Nat) : Int) + (a.denPred : Int) + (b.denPred : Int) + 1 := by omega
  have h2 : ((a.denPred * b.denPred : Nat) : Int) = (a.denPred : Int) * (b.denPred : Int) :=
    (int_ofNat_mul a.denPred b.denPred).symm
  rw [h1, h2, Int.mul_add, int_add_mul, int_add_mul, Int.one_mul, int_mul_one]; omega

private theorem qMulRaw_den (a b : QRaw) : (qMulRaw a b).den = a.den * b.den := qAddRaw_den a b

private theorem qAddRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) :
    QRel (qAddRaw a₁ b) (qAddRaw a₂ b) := by
  unfold QRel at *; rw [qAddRaw_den, qAddRaw_den]
  change (a₁.num * b.den + b.num * a₁.den) * (a₂.den * b.den) =
         (a₂.num * b.den + b.num * a₂.den) * (a₁.den * b.den)
  rw [int_add_mul, int_add_mul,
      int_mul4_mid a₁.num b.den a₂.den b.den, int_mul4_mid a₂.num b.den a₁.den b.den, h,
      int_mul4_swap24 b.num a₁.den a₂.den b.den, int_mul4_swap24 b.num a₂.den a₁.den b.den,
      Int.mul_comm a₂.den a₁.den]

private theorem qAddRaw_comm_rel (a b : QRaw) : QRel (qAddRaw a b) (qAddRaw b a) := by
  unfold QRel; rw [qAddRaw_den, qAddRaw_den, Int.mul_comm b.den a.den]
  change (a.num * b.den + b.num * a.den) * (a.den * b.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den); rw [Int.add_comm]

private theorem qAddRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) :
    QRel (qAddRaw a b₁) (qAddRaw a b₂) :=
  qrel_trans (qAddRaw_comm_rel a b₁) (qrel_trans (qAddRaw_wd1 b₁ b₂ a h) (qAddRaw_comm_rel b₂ a))

private theorem qNegRaw_wd (a b : QRaw) (h : QRel a b) : QRel (qNegRaw a) (qNegRaw b) := by
  unfold QRel at *; change (-a.num) * b.den = (-b.num) * a.den; rw [int_neg_mul, int_neg_mul, h]

private theorem qMulRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) :
    QRel (qMulRaw a₁ b) (qMulRaw a₂ b) := by
  unfold QRel at *; rw [qMulRaw_den, qMulRaw_den]
  change (a₁.num * b.num) * (a₂.den * b.den) = (a₂.num * b.num) * (a₁.den * b.den)
  rw [int_mul4_mid a₁.num b.num a₂.den b.den, int_mul4_mid a₂.num b.num a₁.den b.den, h]

private theorem qMulRaw_comm_rel (a b : QRaw) : QRel (qMulRaw a b) (qMulRaw b a) := by
  unfold QRel; rw [qMulRaw_den, qMulRaw_den, Int.mul_comm b.den a.den]
  change (a.num * b.num) * (a.den * b.den) = (b.num * a.num) * (a.den * b.den); rw [Int.mul_comm a.num b.num]

private theorem qMulRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) :
    QRel (qMulRaw a b₁) (qMulRaw a b₂) :=
  qrel_trans (qMulRaw_comm_rel a b₁) (qrel_trans (qMulRaw_wd1 b₁ b₂ a h) (qMulRaw_comm_rel b₂ a))

private theorem qAddRaw_assoc_rel (a b c : QRaw) :
    QRel (qAddRaw (qAddRaw a b) c) (qAddRaw a (qAddRaw b c)) := by
  unfold QRel; rw [qAddRaw_den, qAddRaw_den, qAddRaw_den, qAddRaw_den]
  have hden : (a.den * b.den) * c.den = a.den * (b.den * c.den) := Int.mul_assoc _ _ _
  have hnum : (qAddRaw (qAddRaw a b) c).num = (qAddRaw a (qAddRaw b c)).num := by
    change (a.num * b.den + b.num * a.den) * c.den + c.num * (qAddRaw a b).den =
           a.num * (qAddRaw b c).den + (b.num * c.den + c.num * b.den) * a.den
    rw [qAddRaw_den, qAddRaw_den, int_add_mul, int_add_mul,
        Int.mul_assoc a.num b.den c.den, int_mul_right_comm b.num a.den c.den,
        Int.mul_comm a.den b.den, ← Int.mul_assoc c.num b.den a.den, Int.add_assoc]
  rw [hden, hnum]

private theorem qZeroRaw_add_rel (a : QRaw) : QRel (qAddRaw qZeroRaw a) a := by
  unfold QRel; rw [qAddRaw_den]
  change (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
  rw [int_zero_mul, int_mul_one, Int.one_mul]
  have hz : (0 : Int) + a.num = a.num := by omega
  rw [hz]

private theorem qNegRaw_add_rel (a : QRaw) : QRel (qAddRaw (qNegRaw a) a) qZeroRaw := by
  unfold QRel; rw [qAddRaw_den]
  change (-a.num * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
  rw [int_neg_mul, int_mul_one, int_zero_mul]; omega

private theorem qMulRaw_assoc_rel (a b c : QRaw) :
    QRel (qMulRaw (qMulRaw a b) c) (qMulRaw a (qMulRaw b c)) := by
  unfold QRel; rw [qMulRaw_den, qMulRaw_den, qMulRaw_den, qMulRaw_den]
  change (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

private theorem qOneRaw_mul_rel (a : QRaw) : QRel (qMulRaw qOneRaw a) a := by
  unfold QRel; rw [qMulRaw_den]; change (1 * a.num) * a.den = a.num * (1 * a.den)
  rw [Int.one_mul, Int.one_mul]

private theorem qMulRaw_addRaw_rel (a b c : QRaw) :
    QRel (qMulRaw a (qAddRaw b c)) (qAddRaw (qMulRaw a b) (qMulRaw a c)) := by
  unfold QRel; rw [qMulRaw_den, qAddRaw_den, qAddRaw_den, qMulRaw_den, qMulRaw_den]
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (qMulRaw a c).den + (a.num * c.num) * (qMulRaw a b).den) *
           (a.den * (b.den * c.den))
  rw [qMulRaw_den, qMulRaw_den]
  have hn : (a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den) =
      a.den * (a.num * (b.num * c.den + c.num * b.den)) := by
    rw [int_mul4_mid a.num b.num a.den c.den, int_mul4_mid a.num c.num a.den b.den,
        Int.mul_comm a.num a.den, ← Int.mul_add,
        Int.mul_assoc a.den a.num (b.num * c.den + c.num * b.den)]
  have hd : (a.den * b.den) * (a.den * c.den) = a.den * (a.den * (b.den * c.den)) := by
    rw [int_mul4_mid a.den b.den a.den c.den, Int.mul_assoc a.den a.den (b.den * c.den)]
  rw [hn, hd]
  calc (a.num * (b.num * c.den + c.num * b.den)) * (a.den * (a.den * (b.den * c.den)))
      = ((a.num * (b.num * c.den + c.num * b.den)) * a.den) * (a.den * (b.den * c.den)) :=
        (Int.mul_assoc (a.num * (b.num * c.den + c.num * b.den)) a.den (a.den * (b.den * c.den))).symm
    _ = (a.den * (a.num * (b.num * c.den + c.num * b.den))) * (a.den * (b.den * c.den)) := by
        rw [Int.mul_comm (a.num * (b.num * c.den + c.num * b.den)) a.den]

private theorem qMulRaw_qInvRaw_rel (a : QRaw) (ha : a.num ≠ 0) :
    QRel (qMulRaw a (qInvRaw a)) qOneRaw := by
  unfold QRel; rw [qMulRaw_den]
  change (a.num * (qInvRaw a).num) * 1 = 1 * (a.den * (qInvRaw a).den)
  rw [int_mul_one, Int.one_mul]
  cases hnum : a.num with
  | ofNat m =>
    cases m with
    | zero => exfalso; exact ha hnum
    | succ k =>
      have hinv : qInvRaw a = ⟨a.den, k⟩ := by unfold qInvRaw; rw [hnum]
      rw [hinv]; change Int.ofNat (k + 1) * a.den = a.den * ((k : Int) + 1)
      have hcoe : Int.ofNat (k + 1) = (k : Int) + 1 := by
        change ((k + 1 : Nat) : Int) = (k : Int) + 1; omega
      rw [hcoe, Int.mul_comm]
  | negSucc k =>
    have hinv : qInvRaw a = ⟨-a.den, k⟩ := by unfold qInvRaw; rw [hnum]
    rw [hinv]; change Int.negSucc k * (-a.den) = a.den * ((k : Int) + 1)
    have hns : Int.negSucc k = -((k : Int) + 1) := by omega
    rw [hns, int_neg_mul, int_mul_neg, Int.mul_comm ((k : Int) + 1) a.den]; omega

private theorem qInvRaw_wd (a b : QRaw) (hab : QRel a b) : QRel (qInvRaw a) (qInvRaw b) := by
  by_cases ha : a.num = 0
  · have hb : b.num = 0 := by
      unfold QRel at hab; rw [ha, int_zero_mul] at hab
      rcases int_mul_eq_zero hab.symm with hbn | _
      · exact hbn
      · exfalso; have hp : 0 < a.den := qraw_den_pos a; omega
    have hia : qInvRaw a = ⟨0, 0⟩ := by unfold qInvRaw; rw [ha]
    have hib : qInvRaw b = ⟨0, 0⟩ := by unfold qInvRaw; rw [hb]
    rw [hia, hib]; rfl
  · have hb : b.num ≠ 0 := by
      intro hbn; unfold QRel at hab; rw [hbn, int_zero_mul] at hab
      rcases int_mul_eq_zero hab with han | _
      · exact ha han
      · exfalso; have hp : 0 < b.den := qraw_den_pos b; omega
    have s1 : QRel (qInvRaw a) (qMulRaw qOneRaw (qInvRaw a)) := qrel_symm (qOneRaw_mul_rel (qInvRaw a))
    have s2 : QRel (qMulRaw qOneRaw (qInvRaw a)) (qMulRaw (qMulRaw (qInvRaw b) b) (qInvRaw a)) :=
      qMulRaw_wd1 _ _ _ (qrel_trans (qrel_symm (qMulRaw_qInvRaw_rel b hb)) (qMulRaw_comm_rel b (qInvRaw b)))
    have s3 : QRel (qMulRaw (qMulRaw (qInvRaw b) b) (qInvRaw a)) (qMulRaw (qInvRaw b) (qMulRaw b (qInvRaw a))) :=
      qMulRaw_assoc_rel _ _ _
    have s4 : QRel (qMulRaw (qInvRaw b) (qMulRaw b (qInvRaw a))) (qMulRaw (qInvRaw b) (qMulRaw a (qInvRaw a))) :=
      qMulRaw_wd2 _ _ _ (qMulRaw_wd1 _ _ _ (qrel_symm hab))
    have s5 : QRel (qMulRaw (qInvRaw b) (qMulRaw a (qInvRaw a))) (qMulRaw (qInvRaw b) qOneRaw) :=
      qMulRaw_wd2 _ _ _ (qMulRaw_qInvRaw_rel a ha)
    have s6 : QRel (qMulRaw (qInvRaw b) qOneRaw) (qInvRaw b) :=
      qrel_trans (qMulRaw_comm_rel _ _) (qOneRaw_mul_rel _)
    exact qrel_trans s1 (qrel_trans s2 (qrel_trans s3 (qrel_trans s4 (qrel_trans s5 s6))))

private def qLtRaw (a b : QRaw) : Prop := a.num * b.den < b.num * a.den
private def qLeRaw (a b : QRaw) : Prop := a.num * b.den ≤ b.num * a.den

private theorem qLtRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) : qLtRaw a₁ b = qLtRaw a₂ b := by
  apply propext; unfold qLtRaw QRel at *; constructor
  · intro hlt; apply int_lt_of_mul_lt_pos (qraw_den_pos a₁)
    have hm : (a₁.num * b.den) * a₂.den < (b.num * a₁.den) * a₂.den := int_mul_lt_mul_pos (qraw_den_pos a₂) hlt
    rw [int_mul_right_comm a₁.num b.den a₂.den, h, int_mul_right_comm a₂.num a₁.den b.den,
        int_mul_right_comm b.num a₁.den a₂.den] at hm; exact hm
  · intro hlt; apply int_lt_of_mul_lt_pos (qraw_den_pos a₂)
    have hm : (a₂.num * b.den) * a₁.den < (b.num * a₂.den) * a₁.den := int_mul_lt_mul_pos (qraw_den_pos a₁) hlt
    rw [int_mul_right_comm a₂.num b.den a₁.den, ← h, int_mul_right_comm a₁.num a₂.den b.den,
        int_mul_right_comm b.num a₂.den a₁.den] at hm; exact hm

private theorem qLtRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) : qLtRaw a b₁ = qLtRaw a b₂ := by
  apply propext; unfold qLtRaw QRel at *; constructor
  · intro hlt; apply int_lt_of_mul_lt_pos (qraw_den_pos b₁)
    have hm : (a.num * b₁.den) * b₂.den < (b₁.num * a.den) * b₂.den := int_mul_lt_mul_pos (qraw_den_pos b₂) hlt
    rw [int_mul_right_comm a.num b₁.den b₂.den, int_mul_right_comm b₁.num a.den b₂.den, h,
        int_mul_right_comm b₂.num b₁.den a.den] at hm; exact hm
  · intro hlt; apply int_lt_of_mul_lt_pos (qraw_den_pos b₂)
    have hm : (a.num * b₂.den) * b₁.den < (b₂.num * a.den) * b₁.den := int_mul_lt_mul_pos (qraw_den_pos b₁) hlt
    rw [int_mul_right_comm a.num b₂.den b₁.den, int_mul_right_comm b₂.num a.den b₁.den, ← h,
        int_mul_right_comm b₁.num b₂.den a.den] at hm; exact hm

private theorem qLeRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) : qLeRaw a₁ b = qLeRaw a₂ b := by
  apply propext; have hlt := qLtRaw_wd1 a₁ a₂ b h
  have hrel : QRel a₁ b = QRel a₂ b := propext ⟨fun hb => qrel_trans (qrel_symm h) hb, fun hb => qrel_trans h hb⟩
  unfold qLeRaw
  have e1 : a₁.num * b.den ≤ b.num * a₁.den ↔ qLtRaw a₁ b ∨ QRel a₁ b := by unfold qLtRaw QRel; omega
  have e2 : a₂.num * b.den ≤ b.num * a₂.den ↔ qLtRaw a₂ b ∨ QRel a₂ b := by unfold qLtRaw QRel; omega
  rw [e1, e2, hlt, hrel]

private theorem qLeRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) : qLeRaw a b₁ = qLeRaw a b₂ := by
  apply propext; have hlt := qLtRaw_wd2 a b₁ b₂ h
  have hrel : QRel a b₁ = QRel a b₂ := propext ⟨fun hb => qrel_trans hb h, fun hb => qrel_trans hb (qrel_symm h)⟩
  unfold qLeRaw
  have e1 : a.num * b₁.den ≤ b₁.num * a.den ↔ qLtRaw a b₁ ∨ QRel a b₁ := by unfold qLtRaw QRel; omega
  have e2 : a.num * b₂.den ≤ b₂.num * a.den ↔ qLtRaw a b₂ ∨ QRel a b₂ := by unfold qLtRaw QRel; omega
  rw [e1, e2, hlt, hrel]

private def qZero : RatQ := Quot.mk QRel qZeroRaw
private def qOne : RatQ := Quot.mk QRel qOneRaw
private def qAdd : RatQ → RatQ → RatQ :=
  liftQ2 (fun a b => Quot.mk QRel (qAddRaw a b))
    (fun _ _ _ h => Quot.sound (qAddRaw_wd1 _ _ _ h))
    (fun _ _ _ h => Quot.sound (qAddRaw_wd2 _ _ _ h))
private def qNeg : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk QRel (qNegRaw a)) (fun _ _ h => Quot.sound (qNegRaw_wd _ _ h))
private def qSub (x y : RatQ) : RatQ := qAdd x (qNeg y)
private def qMul : RatQ → RatQ → RatQ :=
  liftQ2 (fun a b => Quot.mk QRel (qMulRaw a b))
    (fun _ _ _ h => Quot.sound (qMulRaw_wd1 _ _ _ h))
    (fun _ _ _ h => Quot.sound (qMulRaw_wd2 _ _ _ h))
private def qInv : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk QRel (qInvRaw a)) (fun _ _ h => Quot.sound (qInvRaw_wd _ _ h))
private def qLt : RatQ → RatQ → Prop := liftQ2 qLtRaw qLtRaw_wd1 qLtRaw_wd2
private def qLe : RatQ → RatQ → Prop := liftQ2 qLeRaw qLeRaw_wd1 qLeRaw_wd2

instance : LinearOrderedField RatQ where
  zero := qZero; one := qOne; add := qAdd; neg := qNeg; sub := qSub
  mul := qMul; inv := qInv; lt := qLt; le := qLe
  add_assoc := fun x y z => by
    obtain ⟨a, rfl⟩ := q_rep x; obtain ⟨b, rfl⟩ := q_rep y; obtain ⟨c, rfl⟩ := q_rep z
    exact Quot.sound (qAddRaw_assoc_rel a b c)
  add_comm := fun x y => by
    obtain ⟨a, rfl⟩ := q_rep x; obtain ⟨b, rfl⟩ := q_rep y; exact Quot.sound (qAddRaw_comm_rel a b)
  zero_add := fun x => by obtain ⟨a, rfl⟩ := q_rep x; exact Quot.sound (qZeroRaw_add_rel a)
  neg_add := fun x => by obtain ⟨a, rfl⟩ := q_rep x; exact Quot.sound (qNegRaw_add_rel a)
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := fun x y z => by
    obtain ⟨a, rfl⟩ := q_rep x; obtain ⟨b, rfl⟩ := q_rep y; obtain ⟨c, rfl⟩ := q_rep z
    exact Quot.sound (qMulRaw_assoc_rel a b c)
  mul_comm := fun x y => by
    obtain ⟨a, rfl⟩ := q_rep x; obtain ⟨b, rfl⟩ := q_rep y; exact Quot.sound (qMulRaw_comm_rel a b)
  one_mul := fun x => by obtain ⟨a, rfl⟩ := q_rep x; exact Quot.sound (qOneRaw_mul_rel a)
  mul_add := fun x y z => by
    obtain ⟨a, rfl⟩ := q_rep x; obtain ⟨b, rfl⟩ := q_rep y; obtain ⟨c, rfl⟩ := q_rep z
    exact Quot.sound (qMulRaw_addRaw_rel a b c)
  one_ne_zero := by
    intro h
    have hlt : qLt qZero qOne := by
      change qLtRaw qZeroRaw qOneRaw; unfold qLtRaw qZeroRaw qOneRaw QRaw.den; dsimp only; omega
    have h0 : qLt qZero qZero := by have h0' : qOne = qZero := h; rw [h0'] at hlt; exact hlt
    change qLtRaw qZeroRaw qZeroRaw at h0; unfold qLtRaw at h0; omega
  mul_inv_cancel := fun x hx => by
    obtain ⟨a, rfl⟩ := q_rep x
    have hne : a.num ≠ 0 := by
      intro han; apply hx; exact Quot.sound (by unfold QRel qZeroRaw; rw [han, int_zero_mul, int_zero_mul])
    exact Quot.sound (qMulRaw_qInvRaw_rel a hne)
  le_iff_lt_or_eq := fun x y => by
    obtain ⟨a, rfl⟩ := q_rep x; obtain ⟨b, rfl⟩ := q_rep y; constructor
    · intro hle; change qLeRaw a b at hle; unfold qLeRaw at hle
      by_cases hlt : a.num * b.den < b.num * a.den
      · exact Or.inl hlt
      · right; exact Quot.sound (by unfold QRel; omega)
    · intro h; rcases h with hlt | heq
      · change qLtRaw a b at hlt; change qLeRaw a b; unfold qLtRaw at hlt; unfold qLeRaw; omega
      · rw [heq]; change qLeRaw b b; unfold qLeRaw; omega
  lt_irrefl := fun x h => by obtain ⟨a, rfl⟩ := q_rep x; change qLtRaw a a at h; unfold qLtRaw at h; omega
  lt_trans := fun x y z h1 h2 => by
    obtain ⟨a, rfl⟩ := q_rep x; obtain ⟨b, rfl⟩ := q_rep y; obtain ⟨c, rfl⟩ := q_rep z
    change qLtRaw a b at h1; change qLtRaw b c at h2; change qLtRaw a c; unfold qLtRaw at *
    apply int_lt_of_mul_lt_pos (qraw_den_pos b)
    have m1 : (a.num * b.den) * c.den < (b.num * a.den) * c.den := int_mul_lt_mul_pos (qraw_den_pos c) h1
    have m2 : (b.num * c.den) * a.den < (c.num * b.den) * a.den := int_mul_lt_mul_pos (qraw_den_pos a) h2
    rw [int_mul_right_comm a.num b.den c.den] at m1
    rw [int_mul_right_comm b.num c.den a.den, int_mul_right_comm c.num b.den a.den] at m2; omega
  lt_total := fun x y => by
    obtain ⟨a, rfl⟩ := q_rep x; obtain ⟨b, rfl⟩ := q_rep y
    change qLtRaw a b ∨ Quot.mk QRel a = Quot.mk QRel b ∨ qLtRaw b a; unfold qLtRaw
    by_cases h1 : a.num * b.den < b.num * a.den
    · exact Or.inl h1
    · by_cases h2 : b.num * a.den < a.num * b.den
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (Quot.sound (by unfold QRel; omega)))
  add_lt_add_left := fun x y z h => by
    obtain ⟨a, rfl⟩ := q_rep x; obtain ⟨b, rfl⟩ := q_rep y; obtain ⟨c, rfl⟩ := q_rep z
    change qLtRaw a b at h; change qLtRaw (qAddRaw c a) (qAddRaw c b); unfold qLtRaw at *
    rw [qAddRaw_den, qAddRaw_den]; unfold qAddRaw; dsimp only
    rw [int_add_mul, int_add_mul,
        int_mul4_mid c.num a.den c.den b.den,
        int_mul4_mid c.num b.den c.den a.den, Int.mul_comm b.den a.den,
        int_mul4_swap24 a.num c.den c.den b.den,
        int_mul4_swap24 b.num c.den c.den a.den]
    have hc2 : 0 < c.den * c.den := int_mul_pos (qraw_den_pos c) (qraw_den_pos c)
    have hmul : (a.num * b.den) * (c.den * c.den) < (b.num * a.den) * (c.den * c.den) :=
      int_mul_lt_mul_pos hc2 h
    omega
  mul_pos := fun x y ha hb => by
    obtain ⟨a, rfl⟩ := q_rep x; obtain ⟨b, rfl⟩ := q_rep y
    change qLtRaw qZeroRaw a at ha; change qLtRaw qZeroRaw b at hb
    change qLtRaw qZeroRaw (qMulRaw a b); unfold qLtRaw; rw [qMulRaw_den]
    change qZeroRaw.num * a.den < a.num * qZeroRaw.den at ha
    change qZeroRaw.num * b.den < b.num * qZeroRaw.den at hb
    change qZeroRaw.num * (a.den * b.den) < (qMulRaw a b).num * qZeroRaw.den
    have hz : qZeroRaw.num = 0 := rfl
    have hzd : qZeroRaw.den = 1 := rfl
    rw [hz, hzd, int_zero_mul, int_mul_one] at ha hb
    rw [hz, hzd, int_zero_mul, int_mul_one]
    exact int_mul_pos ha hb

-- ============================================================================
-- 3. Intervals, `Poly4`, Chebyshev Basis, `muPoly`, `Q4Poly`
-- ============================================================================

section Counterexample

open Alg

def InUnitInterval (F : Type) [LinearOrderedField F] (x : F) : Prop := -(1 : F) ≤ x ∧ x ≤ 1
def InOpenUnitInterval (F : Type) [LinearOrderedField F] (x : F) : Prop := -(1 : F) < x ∧ x < 1
def ZeroOne (F : Type) [LinearOrderedField F] (t : F) : Prop := (0 : F) ≤ t ∧ t ≤ 1
def AbsLe (F : Type) [LinearOrderedField F] (x b : F) : Prop := -b ≤ x ∧ x ≤ b
def AbsLt (F : Type) [LinearOrderedField F] (x b : F) : Prop := -b < x ∧ x < b

theorem absLe_add {F : Type} [LinearOrderedField F] {x y a b : F}
    (hx : AbsLe F x a) (hy : AbsLe F y b) : AbsLe F (x + y) (a + b) :=
  ⟨by rw [neg_add_distrib]; exact add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem absLe_neg {F : Type} [LinearOrderedField F] {x b : F} (h : AbsLe F x b) :
    AbsLe F (-x) b := by
  refine ⟨neg_le_neg h.2, ?_⟩
  have h1 : -x ≤ -(-b) := neg_le_neg h.1; rw [neg_neg] at h1; exact h1

private theorem absLe_mul_nonneg {F : Type} [LinearOrderedField F] {u v a b : F}
    (hu0 : 0 ≤ u) (hua : u ≤ a) (hv0 : 0 ≤ v) (hvb : v ≤ b) : AbsLe F (u * v) (a * b) := by
  have ha0 : 0 ≤ a := le_trans hu0 hua
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 (le_trans hv0 hvb)
  exact ⟨le_trans (neg_nonpos_of_nonneg hab0) (mul_nonneg hu0 hv0),
         le_trans (mul_le_mul_of_nonneg_right hua hv0) (mul_le_mul_of_nonneg_left hvb ha0)⟩

theorem absLe_mul {F : Type} [LinearOrderedField F] {u v a b : F}
    (hu : AbsLe F u a) (hv : AbsLe F v b) : AbsLe F (u * v) (a * b) := by
  rcases le_total (0 : F) u with hu0 | hu0
  · rcases le_total (0 : F) v with hv0 | hv0
    · exact absLe_mul_nonneg hu0 hu.2 hv0 hv.2
    · have h1 : AbsLe F (u * (-v)) (a * b) :=
        absLe_mul_nonneg hu0 hu.2 (neg_nonneg_of_nonpos hv0) (absLe_neg hv).2
      rw [mul_neg] at h1; have h2 : AbsLe F (-(-(u * v))) (a * b) := absLe_neg h1
      rw [neg_neg] at h2; exact h2
  · rcases le_total (0 : F) v with hv0 | hv0
    · have h1 : AbsLe F ((-u) * v) (a * b) :=
        absLe_mul_nonneg (neg_nonneg_of_nonpos hu0) (absLe_neg hu).2 hv0 hv.2
      rw [neg_mul] at h1; have h2 : AbsLe F (-(-(u * v))) (a * b) := absLe_neg h1
      rw [neg_neg] at h2; exact h2
    · have h1 : AbsLe F ((-u) * (-v)) (a * b) :=
        absLe_mul_nonneg (neg_nonneg_of_nonpos hu0) (absLe_neg hu).2
          (neg_nonneg_of_nonpos hv0) (absLe_neg hv).2
      rw [neg_mul, mul_neg, neg_neg] at h1; exact h1

theorem exists_abs {F : Type} [LinearOrderedField F] (u : F) :
    ∃ (a : F), 0 ≤ a ∧ AbsLe F u a := by
  rcases le_total (0 : F) u with hu | hu
  · exact ⟨u, hu, le_trans (neg_nonpos_of_nonneg hu) hu, le_refl u⟩
  · refine ⟨-u, neg_nonneg_of_nonpos hu, ?_, le_trans hu (neg_nonneg_of_nonpos hu)⟩
    rw [neg_neg]; exact le_refl u

structure Poly4 (F : Type) where
  c0 : F
  c1 : F
  c2 : F
  c3 : F
  c4 : F

def Poly4.eval {F : Type} [Ring F] (p : Poly4 F) (x : F) : F :=
  p.c0 + p.c1 * x + p.c2 * (x * x) + p.c3 * (x * x * x) + p.c4 * (x * x * x * x)
def Poly4.add {F : Type} [Ring F] (p q : Poly4 F) : Poly4 F :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3, p.c4 + q.c4⟩
def Poly4.neg {F : Type} [Ring F] (p : Poly4 F) : Poly4 F := ⟨-p.c0, -p.c1, -p.c2, -p.c3, -p.c4⟩
def Poly4.sub {F : Type} [Ring F] (p q : Poly4 F) : Poly4 F := Poly4.add p (Poly4.neg q)
def Poly4.smul {F : Type} [Ring F] (s : F) (p : Poly4 F) : Poly4 F :=
  ⟨s * p.c0, s * p.c1, s * p.c2, s * p.c3, s * p.c4⟩
def Poly4.mulX {F : Type} [Ring F] (p : Poly4 F) : Poly4 F := ⟨0, p.c0, p.c1, p.c2, p.c3⟩
def Poly4.mul2 {F : Type} [Ring F] (a0 a1 a2 b0 b1 b2 : F) : Poly4 F :=
  ⟨a0 * b0, a1 * b0 + a0 * b1, a2 * b0 + a1 * b1 + a0 * b2, a2 * b1 + a1 * b2, a2 * b2⟩

private theorem poly4_ext {R : Type} (p q : Poly4 R)
    (h0 : p.c0 = q.c0) (h1 : p.c1 = q.c1) (h2 : p.c2 = q.c2)
    (h3 : p.c3 = q.c3) (h4 : p.c4 = q.c4) : p = q := by
  cases p; cases q; dsimp only at h0 h1 h2 h3 h4
  subst h0; subst h1; subst h2; subst h3; subst h4; rfl

private theorem poly4_eq_c0 {R : Type} {p q : Poly4 R} (h : p = q) : p.c0 = q.c0 := by rw [h]
private theorem poly4_eq_c1 {R : Type} {p q : Poly4 R} (h : p = q) : p.c1 = q.c1 := by rw [h]
private theorem poly4_eq_c2 {R : Type} {p q : Poly4 R} (h : p = q) : p.c2 = q.c2 := by rw [h]
private theorem poly4_eq_c3 {R : Type} {p q : Poly4 R} (h : p = q) : p.c3 = q.c3 := by rw [h]
private theorem poly4_eq_c4 {R : Type} {p q : Poly4 R} (h : p = q) : p.c4 = q.c4 := by rw [h]

private theorem constPoly_eval {R : Type} [Ring R] (c x : R) :
    (⟨c, 0, 0, 0, 0⟩ : Poly4 R).eval x = c := by
  unfold Poly4.eval; dsimp only
  have z1 : (0 : R) * x = 0 := zero_mul x
  have z2 : (0 : R) * (x * x) = 0 := zero_mul _
  have z3 : (0 : R) * (x * x * x) = 0 := zero_mul _
  have z4 : (0 : R) * (x * x * x * x) = 0 := zero_mul _
  rw [z1, z2, z3, z4, add_zero, add_zero, add_zero, add_zero]

private theorem quadPoly_eval {R : Type} [Ring R] (a0 a1 a2 x : R) :
    (⟨a0, a1, a2, 0, 0⟩ : Poly4 R).eval x = a0 + a1 * x + a2 * (x * x) := by
  unfold Poly4.eval; dsimp only
  have z3 : (0 : R) * (x * x * x) = 0 := zero_mul _
  have z4 : (0 : R) * (x * x * x * x) = 0 := zero_mul _
  rw [z3, z4, add_zero, add_zero]

theorem poly4_eval_zero {R : Type} [Ring R] (p : Poly4 R) : p.eval 0 = p.c0 := by
  unfold Poly4.eval
  have m2 : (0 : R) * 0 = 0 := zero_mul 0
  have m3 : (0 : R) * 0 * 0 = 0 := by rw [m2, zero_mul]
  have m4 : (0 : R) * 0 * 0 * 0 = 0 := by rw [m3, zero_mul]
  rw [m4, m3, m2, mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, add_zero]

theorem poly4_eval_one {R : Type} [Ring R] (p : Poly4 R) :
    p.eval 1 = p.c0 + p.c1 + p.c2 + p.c3 + p.c4 := by
  unfold Poly4.eval
  have m2 : (1 : R) * 1 = 1 := one_mul 1
  have m3 : (1 : R) * 1 * 1 = 1 := by rw [m2, one_mul]
  have m4 : (1 : R) * 1 * 1 * 1 = 1 := by rw [m3, one_mul]
  rw [m4, m3, m2, mul_one, mul_one, mul_one, mul_one]

theorem poly4_eval_neg_one {R : Type} [Ring R] (p : Poly4 R) :
    p.eval (-(1 : R)) = p.c0 + -p.c1 + p.c2 + -p.c3 + p.c4 := by
  unfold Poly4.eval
  have m2 : (-(1 : R)) * (-1) = 1 := by rw [sq_neg, one_mul]
  have m3 : (-(1 : R)) * (-1) * (-1) = -1 := by rw [m2, one_mul]
  have m4 : (-(1 : R)) * (-1) * (-1) * (-1) = 1 := by rw [m3, m2]
  have hn : ∀ (a : R), a * (-(1 : R)) = -a := fun a => by rw [mul_neg, mul_one]
  rw [m4, m3, m2, hn p.c1, mul_one, hn p.c3, mul_one]

private theorem add3_pair {R : Type} [Ring R] (a0 a1 a2 b0 b1 b2 : R) :
    (a0 + b0) + (a1 + b1) + (a2 + b2) = (a0 + a1 + a2) + (b0 + b1 + b2) := by
  rw [add_add_add_comm a0 b0 a1 b1, add_add_add_comm (a0 + a1) (b0 + b1) a2 b2]
private theorem add4_pair {R : Type} [Ring R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) = (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) := by
  rw [add3_pair a0 a1 a2 b0 b1 b2, add_add_add_comm]
private theorem add5_pair {R : Type} [Ring R] (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : R) :
    (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) =
      (a0 + a1 + a2 + a3 + a4) + (b0 + b1 + b2 + b3 + b4) := by
  rw [add4_pair a0 a1 a2 a3 b0 b1 b2 b3, add_add_add_comm]

theorem poly4_eval_add {R : Type} [Ring R] (p q : Poly4 R) (x : R) :
    (Poly4.add p q).eval x = p.eval x + q.eval x := by
  unfold Poly4.add Poly4.eval; dsimp only
  rw [add_mul p.c1 q.c1 x, add_mul p.c2 q.c2 (x * x),
      add_mul p.c3 q.c3 (x * x * x), add_mul p.c4 q.c4 (x * x * x * x)]
  exact add5_pair _ _ _ _ _ _ _ _ _ _

theorem poly4_eval_neg {R : Type} [Ring R] (p : Poly4 R) (x : R) :
    (Poly4.neg p).eval x = -(p.eval x) := by
  unfold Poly4.neg Poly4.eval; dsimp only
  rw [neg_mul p.c1 x, neg_mul p.c2 (x * x), neg_mul p.c3 (x * x * x), neg_mul p.c4 (x * x * x * x)]
  rw [← neg_add_distrib, ← neg_add_distrib, ← neg_add_distrib, ← neg_add_distrib]

theorem poly4_eval_sub {R : Type} [Ring R] (p q : Poly4 R) (x : R) :
    (Poly4.sub p q).eval x = p.eval x - q.eval x := by
  unfold Poly4.sub; rw [poly4_eval_add, poly4_eval_neg, sub_eq_add_neg]

theorem poly4_eval_smul {R : Type} [Ring R] (s : R) (p : Poly4 R) (x : R) :
    (Poly4.smul s p).eval x = s * p.eval x := by
  unfold Poly4.smul Poly4.eval; dsimp only
  calc s * p.c0 + (s * p.c1) * x + (s * p.c2) * (x * x) +
          (s * p.c3) * (x * x * x) + (s * p.c4) * (x * x * x * x)
      = s * p.c0 + s * (p.c1 * x) + s * (p.c2 * (x * x)) +
          s * (p.c3 * (x * x * x)) + s * (p.c4 * (x * x * x * x)) := by
        rw [mul_assoc s p.c1 x, mul_assoc s p.c2 (x * x),
            mul_assoc s p.c3 (x * x * x), mul_assoc s p.c4 (x * x * x * x)]
    _ = s * (p.c0 + p.c1 * x + p.c2 * (x * x) + p.c3 * (x * x * x) + p.c4 * (x * x * x * x)) := by
        rw [← mul_add, ← mul_add, ← mul_add, ← mul_add]

theorem poly4_eval_mulX {R : Type} [Ring R] (p : Poly4 R) (hp : p.c4 = 0) (x : R) :
    (Poly4.mulX p).eval x = x * p.eval x := by
  have t0 : x * p.c0 = p.c0 * x := mul_comm x p.c0
  have t1 : x * (p.c1 * x) = p.c1 * (x * x) := mul_left_comm x p.c1 x
  have t2 : x * (p.c2 * (x * x)) = p.c2 * (x * x * x) := by
    rw [mul_left_comm x p.c2 (x * x), mul_comm x (x * x)]
  have t3 : x * (p.c3 * (x * x * x)) = p.c3 * (x * x * x * x) := by
    rw [mul_left_comm x p.c3 (x * x * x), mul_comm x (x * x * x)]
  unfold Poly4.mulX Poly4.eval; dsimp only
  rw [hp, zero_mul, add_zero, zero_add, mul_add x, mul_add x, mul_add x, t0, t1, t2, t3]

theorem poly4_eval_mul2 {R : Type} [Ring R] (a0 a1 a2 b0 b1 b2 x : R) :
    (Poly4.mul2 a0 a1 a2 b0 b1 b2).eval x =
      (a0 + a1 * x + a2 * (x * x)) * (b0 + b1 * x + b2 * (x * x)) := by
  let p0 : Poly4 R := ⟨a0 * b0, a1 * b0, a2 * b0, 0, 0⟩
  let p1 : Poly4 R := ⟨0, a0 * b1, a1 * b1, a2 * b1, 0⟩
  let p2 : Poly4 R := ⟨0, 0, a0 * b2, a1 * b2, a2 * b2⟩
  have hp : Poly4.mul2 a0 a1 a2 b0 b1 b2 = Poly4.add (Poly4.add p0 p1) p2 := by
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [p0, p1, p2, Poly4.mul2, Poly4.add]; rw [add_zero, add_zero]
    · dsimp only [p0, p1, p2, Poly4.mul2, Poly4.add]; rw [add_zero]
    · dsimp only [p0, p1, p2, Poly4.mul2, Poly4.add]
    · dsimp only [p0, p1, p2, Poly4.mul2, Poly4.add]; rw [zero_add]
    · dsimp only [p0, p1, p2, Poly4.mul2, Poly4.add]; rw [zero_add, zero_add]
  have e0 : p0.eval x = (a0 + a1 * x + a2 * (x * x)) * b0 := by
    dsimp only [Poly4.eval, p0]
    rw [zero_mul, zero_mul, add_zero, add_zero, add_mul, add_mul,
        mul_right_comm a1 x b0, mul_right_comm a2 (x * x) b0]
  have e1 : p1.eval x = (a0 + a1 * x + a2 * (x * x)) * (b1 * x) := by
    have s0 : (a0 * b1) * x = a0 * (b1 * x) := mul_assoc a0 b1 x
    have s1 : (a1 * b1) * (x * x) = (a1 * x) * (b1 * x) := mul_mul_mul_comm a1 b1 x x
    have s2 : (a2 * b1) * (x * x * x) = (a2 * (x * x)) * (b1 * x) :=
      mul_mul_mul_comm a2 b1 (x * x) x
    dsimp only [Poly4.eval, p1]; rw [zero_add, zero_mul, add_zero, s0, s1, s2, ← add_mul, ← add_mul]
  have e2 : p2.eval x = (a0 + a1 * x + a2 * (x * x)) * (b2 * (x * x)) := by
    have s0 : (a0 * b2) * (x * x) = a0 * (b2 * (x * x)) := mul_assoc a0 b2 (x * x)
    have s1 : (a1 * b2) * (x * x * x) = (a1 * x) * (b2 * (x * x)) := by
      rw [mul_comm (x * x) x, mul_mul_mul_comm a1 b2 x (x * x)]
    have s2 : (a2 * b2) * (x * x * x * x) = (a2 * (x * x)) * (b2 * (x * x)) := by
      rw [mul_assoc (x * x) x x, mul_mul_mul_comm a2 b2 (x * x) (x * x)]
    dsimp only [Poly4.eval, p2]; rw [zero_add, zero_mul, zero_add, s0, s1, s2, ← add_mul, ← add_mul]
  rw [hp, poly4_eval_add, poly4_eval_add, e0, e1, e2, ← mul_add, ← mul_add]

private theorem add_cancel_mid {R : Type} [Ring R] (a b c d : R) :
    (a + b) + (-a + c) + (-b + d) = c + d := by
  rw [add_add_add_comm a b (-a) c, add_neg, zero_add, add_add_add_comm b c (-b) d, add_neg, zero_add]

private theorem add_cancel_mid_neg {R : Type} [Ring R] (a b c d : R) :
    (-a + b) + (a + c) + (-b + d) = c + d := by
  rw [add_add_add_comm (-a) b a c, neg_add, zero_add, add_add_add_comm b c (-b) d, add_neg, zero_add]

theorem poly4_coeff_eq_of_eval_eq {F : Type} [LinearOrderedField F] (p q : Poly4 F)
    (h : ∀ (x : F), p.eval x = q.eval x) : p = q := by
  let r : Poly4 F := Poly4.sub p q
  have hr : ∀ (x : F), r.eval x = 0 := fun x => by
    have hx : r.eval x = p.eval x - q.eval x := poly4_eval_sub p q x
    rw [hx, h x, sub_self]
  have hc0 : r.c0 = 0 := by
    have h0 : r.eval 0 = 0 := hr 0; rw [poly4_eval_zero] at h0; exact h0
  have hr1 : r.c1 + r.c2 + r.c3 + r.c4 = 0 := by
    have h1 : r.eval 1 = 0 := hr 1; rw [poly4_eval_one, hc0, zero_add] at h1; exact h1
  have hrm1 : -r.c1 + r.c2 + -r.c3 + r.c4 = 0 := by
    have hm1 : r.eval (-(1 : F)) = 0 := hr (-(1 : F))
    rw [poly4_eval_neg_one, hc0, zero_add] at hm1; exact hm1
  have heven : r.c2 + r.c4 = 0 := by
    have hsum : (r.c1 + r.c2 + r.c3 + r.c4) + (-r.c1 + r.c2 + -r.c3 + r.c4) = 0 := by
      rw [hr1, hrm1, add_zero]
    have h2 : ofNat 2 * (r.c2 + r.c4) = 0 := by
      calc ofNat 2 * (r.c2 + r.c4) = (r.c2 + r.c4) + (r.c2 + r.c4) := two_mul (r.c2 + r.c4)
        _ = (r.c2 + r.c2) + (r.c4 + r.c4) := add_add_add_comm r.c2 r.c4 r.c2 r.c4
        _ = ((r.c1 + r.c2) + (-r.c1 + r.c2)) + ((r.c3 + r.c4) + (-r.c3 + r.c4)) := by
          rw [add_add_add_comm r.c1 r.c2 (-r.c1) r.c2, add_neg, zero_add,
              add_add_add_comm r.c3 r.c4 (-r.c3) r.c4, add_neg, zero_add]
        _ = ((r.c1 + r.c2) + (r.c3 + r.c4)) + ((-r.c1 + r.c2) + (-r.c3 + r.c4)) :=
          add_add_add_comm (r.c1 + r.c2) (-r.c1 + r.c2) (r.c3 + r.c4) (-r.c3 + r.c4)
        _ = (r.c1 + r.c2 + r.c3 + r.c4) + (-r.c1 + r.c2 + -r.c3 + r.c4) := by
          rw [add_assoc (r.c1 + r.c2) r.c3 r.c4, add_assoc (-r.c1 + r.c2) (-r.c3) r.c4]
        _ = 0 := hsum
    rcases mul_eq_zero h2 with hz | hz; exact absurd hz (ofNat_ne_zero (by omega)); exact hz
  have hodd : r.c1 + r.c3 = 0 := by
    have hsum : (r.c1 + r.c2 + r.c3 + r.c4) + -(-r.c1 + r.c2 + -r.c3 + r.c4) = 0 := by
      rw [hr1, hrm1, neg_zero, add_zero]
    rw [neg_add_distrib, neg_add_distrib, neg_add_distrib, neg_neg, neg_neg] at hsum
    have h2 : ofNat 2 * (r.c1 + r.c3) = 0 := by
      calc ofNat 2 * (r.c1 + r.c3) = (r.c1 + r.c3) + (r.c1 + r.c3) := two_mul (r.c1 + r.c3)
        _ = (r.c1 + r.c1) + (r.c3 + r.c3) := add_add_add_comm r.c1 r.c3 r.c1 r.c3
        _ = ((r.c1 + r.c2) + (r.c1 + -r.c2)) + ((r.c3 + r.c4) + (r.c3 + -r.c4)) := by
          rw [add_add_add_comm r.c1 r.c2 r.c1 (-r.c2), add_neg, add_zero,
              add_add_add_comm r.c3 r.c4 r.c3 (-r.c4), add_neg, add_zero]
        _ = ((r.c1 + r.c2) + (r.c3 + r.c4)) + ((r.c1 + -r.c2) + (r.c3 + -r.c4)) :=
          add_add_add_comm (r.c1 + r.c2) (r.c1 + -r.c2) (r.c3 + r.c4) (r.c3 + -r.c4)
        _ = (r.c1 + r.c2 + r.c3 + r.c4) + (r.c1 + -r.c2 + r.c3 + -r.c4) := by
          rw [add_assoc (r.c1 + r.c2) r.c3 r.c4, add_assoc (r.c1 + -r.c2) r.c3 (-r.c4)]
        _ = 0 := hsum
    rcases mul_eq_zero h2 with hz | hz; exact absurd hz (ofNat_ne_zero (by omega)); exact hz
  have hc4 : r.c4 = -r.c2 := by rw [add_comm] at heven; exact eq_neg_of_add_eq_zero heven
  have hc3 : r.c3 = -r.c1 := by rw [add_comm] at hodd; exact eq_neg_of_add_eq_zero hodd
  have p2_2 : (ofNat 2 : F) * ofNat 2 = ofNat 4 := (ofNat_mul_eq 4 2 2 rfl).symm
  have p2_3 : (ofNat 2 : F) * ofNat 2 * ofNat 2 = ofNat 8 := by
    rw [p2_2]; exact (ofNat_mul_eq 8 4 2 rfl).symm
  have p2_4 : (ofNat 2 : F) * ofNat 2 * ofNat 2 * ofNat 2 = ofNat 16 := by
    rw [p2_3]; exact (ofNat_mul_eq 16 8 2 rfl).symm
  have o8 : (ofNat 8 : F) = ofNat 2 + ofNat 6 := ofNat_add_eq 8 2 6 rfl
  have o16 : (ofNat 16 : F) = ofNat 4 + ofNat 12 := ofNat_add_eq 16 4 12 rfl
  have hr2 : -(ofNat 6 * r.c1) + -(ofNat 12 * r.c2) = 0 := by
    have h2 : r.eval (ofNat 2) = 0 := hr (ofNat 2); unfold Poly4.eval at h2
    rw [hc0, zero_add, p2_4, p2_3, p2_2, hc3, hc4, neg_mul r.c1 (ofNat 8), neg_mul r.c2 (ofNat 16),
        o8, o16, mul_add r.c1, mul_add r.c2, neg_add_distrib, neg_add_distrib] at h2
    rw [add_cancel_mid, mul_comm r.c1 (ofNat 6), mul_comm r.c2 (ofNat 12)] at h2; exact h2
  have hrm2 : (ofNat 6 * r.c1) + -(ofNat 12 * r.c2) = 0 := by
    have hm2 : r.eval (-(ofNat 2 : F)) = 0 := hr (-(ofNat 2 : F)); unfold Poly4.eval at hm2
    have n2_3 : (-(ofNat 2 : F)) * (-(ofNat 2)) * (-(ofNat 2)) = -(ofNat 8) := by
      rw [sq_neg, p2_2, mul_neg, (ofNat_mul_eq 8 4 2 rfl).symm]
    have n2_4 : (-(ofNat 2 : F)) * (-(ofNat 2)) * (-(ofNat 2)) * (-(ofNat 2)) = ofNat 16 := by
      rw [n2_3, neg_mul, mul_neg, neg_neg, (ofNat_mul_eq 16 8 2 rfl).symm]
    rw [hc0, zero_add, n2_4, n2_3, sq_neg, p2_2, hc3, hc4,
        mul_neg r.c1 (ofNat 2), neg_mul r.c1 (-(ofNat 8)), mul_neg r.c1 (ofNat 8), neg_neg,
        neg_mul r.c2 (ofNat 16), o8, o16, mul_add r.c1, mul_add r.c2, neg_add_distrib] at hm2
    rw [add_cancel_mid_neg, mul_comm r.c1 (ofNat 6), mul_comm r.c2 (ofNat 12)] at hm2; exact hm2
  have hc2 : r.c2 = 0 := by
    have hsum : (-(ofNat 6 * r.c1) + -(ofNat 12 * r.c2)) + (ofNat 6 * r.c1 + -(ofNat 12 * r.c2)) = 0 := by
      rw [hr2, hrm2, add_zero]
    rw [add_add_add_comm, neg_add, zero_add, ← neg_add_distrib, ← two_mul,
        ← mul_assoc, ← ofNat_mul_eq 24 2 12 rfl] at hsum
    have h24 : ofNat 24 * r.c2 = 0 := by
      rw [← neg_neg (ofNat 24 * r.c2), hsum, neg_zero]
    rcases mul_eq_zero h24 with hz | hz; exact absurd hz (ofNat_ne_zero (by omega)); exact hz
  have hc1 : r.c1 = 0 := by
    rw [hc2, mul_zero, neg_zero, add_zero] at hrm2
    rcases mul_eq_zero hrm2 with hz | hz; exact absurd hz (ofNat_ne_zero (by omega)); exact hz
  rw [hc2, neg_zero] at hc4; rw [hc1, neg_zero] at hc3
  dsimp only [r, Poly4.sub, Poly4.add, Poly4.neg] at hc0 hc1 hc2 hc3 hc4
  rw [← sub_eq_add_neg] at hc0 hc1 hc2 hc3 hc4
  exact poly4_ext p q
    ((sub_eq_zero_iff p.c0 q.c0).mp hc0)
    ((sub_eq_zero_iff p.c1 q.c1).mp hc1)
    ((sub_eq_zero_iff p.c2 q.c2).mp hc2)
    ((sub_eq_zero_iff p.c3 q.c3).mp hc3)
    ((sub_eq_zero_iff p.c4 q.c4).mp hc4)

def chebT {F : Type} [Ring F] : Nat → Poly4 F
  | 0 => ⟨1, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0⟩
  | 2 => ⟨-1, 0, ofNat 2, 0, 0⟩
  | 3 => ⟨0, -(ofNat 3), 0, ofNat 4, 0⟩
  | _ => ⟨1, 0, -(ofNat 8), 0, ofNat 8⟩

private theorem chebT_0 {R : Type} [Ring R] : (chebT 0 : Poly4 R) = ⟨1, 0, 0, 0, 0⟩ := rfl
private theorem chebT_1 {R : Type} [Ring R] : (chebT 1 : Poly4 R) = ⟨0, 1, 0, 0, 0⟩ := rfl
private theorem chebT_2 {R : Type} [Ring R] : (chebT 2 : Poly4 R) = ⟨-1, 0, ofNat 2, 0, 0⟩ := rfl
private theorem chebT_3 {R : Type} [Ring R] : (chebT 3 : Poly4 R) = ⟨0, -(ofNat 3), 0, ofNat 4, 0⟩ := rfl
private theorem chebT_4 {R : Type} [Ring R] : (chebT 4 : Poly4 R) = ⟨1, 0, -(ofNat 8), 0, ofNat 8⟩ := rfl

theorem chebT_rec_2 {R : Type} [Ring R] (x : R) :
    (chebT 2 : Poly4 R).eval x = ofNat 2 * x * (chebT 1).eval x - (chebT 0).eval x := by
  have hp : (chebT 2 : Poly4 R) = Poly4.sub (Poly4.smul (ofNat 2) (Poly4.mulX (chebT 1))) (chebT 0) := by
    rw [chebT_0, chebT_1, chebT_2]
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]; rw [mul_zero, zero_add]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]; rw [mul_zero, neg_zero, add_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]; rw [mul_one, neg_zero, add_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]; rw [mul_zero, neg_zero, add_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]; rw [mul_zero, neg_zero, add_zero]
  rw [hp, poly4_eval_sub, poly4_eval_smul, poly4_eval_mulX (chebT 1) rfl, mul_assoc]

theorem chebT_rec_3 {R : Type} [Ring R] (x : R) :
    (chebT 3 : Poly4 R).eval x = ofNat 2 * x * (chebT 2).eval x - (chebT 1).eval x := by
  have hp : (chebT 3 : Poly4 R) = Poly4.sub (Poly4.smul (ofNat 2) (Poly4.mulX (chebT 2))) (chebT 1) := by
    rw [chebT_1, chebT_2, chebT_3]
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]; rw [mul_zero, neg_zero, add_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]
      rw [mul_neg, mul_one, ← neg_add_distrib, two_add_one]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]; rw [mul_zero, neg_zero, add_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]
      rw [neg_zero, add_zero, ← ofNat_mul_eq 4 2 2 rfl]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]; rw [mul_zero, neg_zero, add_zero]
  rw [hp, poly4_eval_sub, poly4_eval_smul, poly4_eval_mulX (chebT 2) rfl, mul_assoc]

theorem chebT_rec_4 {R : Type} [Ring R] (x : R) :
    (chebT 4 : Poly4 R).eval x = ofNat 2 * x * (chebT 3).eval x - (chebT 2).eval x := by
  have hp : (chebT 4 : Poly4 R) = Poly4.sub (Poly4.smul (ofNat 2) (Poly4.mulX (chebT 3))) (chebT 2) := by
    rw [chebT_2, chebT_3, chebT_4]
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]; rw [mul_zero, neg_neg, zero_add]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]; rw [mul_zero, neg_zero, add_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]
      rw [mul_neg, ← ofNat_mul_eq 6 2 3 rfl, ← neg_add_distrib, ← ofNat_add_eq 8 6 2 rfl]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]; rw [mul_zero, neg_zero, add_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mulX]
      rw [neg_zero, add_zero, ← ofNat_mul_eq 8 2 4 rfl]
  rw [hp, poly4_eval_sub, poly4_eval_smul, poly4_eval_mulX (chebT 3) rfl, mul_assoc]

def chebExpand {F : Type} [Ring F] (a0 a1 a2 a3 a4 : F) : Poly4 F :=
  Poly4.add (Poly4.smul a0 (chebT 0))
    (Poly4.add (Poly4.smul a1 (chebT 1))
      (Poly4.add (Poly4.smul a2 (chebT 2))
        (Poly4.add (Poly4.smul a3 (chebT 3)) (Poly4.smul a4 (chebT 4)))))

theorem chebExpand_coeffs {R : Type} [Ring R] (a0 a1 a2 a3 a4 : R) :
    chebExpand a0 a1 a2 a3 a4 =
      ⟨a0 - a2 + a4, a1 - ofNat 3 * a3, ofNat 2 * a2 - ofNat 8 * a4, ofNat 4 * a3, ofNat 8 * a4⟩ := by
  refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
  · dsimp only [chebExpand, Poly4.add, Poly4.smul]; rw [chebT_0, chebT_1, chebT_2, chebT_3, chebT_4]; dsimp only
    have z1 : a1 * 0 = 0 := mul_zero a1
    have z3 : a3 * 0 = 0 := mul_zero a3
    rw [z1, z3, mul_neg, mul_one, mul_one, mul_one, zero_add, zero_add, ← add_assoc, ← sub_eq_add_neg]
  · dsimp only [chebExpand, Poly4.add, Poly4.smul]; rw [chebT_0, chebT_1, chebT_2, chebT_3, chebT_4]; dsimp only
    have z0 : a0 * 0 = 0 := mul_zero a0
    have z2 : a2 * 0 = 0 := mul_zero a2
    have z4 : a4 * 0 = 0 := mul_zero a4
    rw [z0, mul_one, z2, mul_neg, z4, add_zero, zero_add, zero_add,
        mul_comm a3 (ofNat 3), ← sub_eq_add_neg]
  · dsimp only [chebExpand, Poly4.add, Poly4.smul]; rw [chebT_0, chebT_1, chebT_2, chebT_3, chebT_4]; dsimp only
    have z0 : a0 * 0 = 0 := mul_zero a0
    have z1 : a1 * 0 = 0 := mul_zero a1
    have z3 : a3 * 0 = 0 := mul_zero a3
    rw [z0, z1, z3, mul_neg, zero_add, zero_add, zero_add,
        mul_comm a2 (ofNat 2), mul_comm a4 (ofNat 8), ← sub_eq_add_neg]
  · dsimp only [chebExpand, Poly4.add, Poly4.smul]; rw [chebT_0, chebT_1, chebT_2, chebT_3, chebT_4]; dsimp only
    have z0 : a0 * 0 = 0 := mul_zero a0
    have z1 : a1 * 0 = 0 := mul_zero a1
    have z2 : a2 * 0 = 0 := mul_zero a2
    have z4 : a4 * 0 = 0 := mul_zero a4
    rw [z0, z1, z2, z4, add_zero, zero_add, zero_add, zero_add, mul_comm]
  · dsimp only [chebExpand, Poly4.add, Poly4.smul]; rw [chebT_0, chebT_1, chebT_2, chebT_3, chebT_4]; dsimp only
    have z0 : a0 * 0 = 0 := mul_zero a0
    have z1 : a1 * 0 = 0 := mul_zero a1
    have z2 : a2 * 0 = 0 := mul_zero a2
    have z3 : a3 * 0 = 0 := mul_zero a3
    rw [z0, z1, z2, z3, zero_add, zero_add, zero_add, zero_add, mul_comm]

theorem chebExpand_unique {F : Type} [LinearOrderedField F] (P : Poly4 F) (a0 a1 a2 a3 a4 : F)
    (h : ∀ (x : F), (chebExpand a0 a1 a2 a3 a4).eval x = P.eval x) :
    ofNat 8 * a4 = P.c4 ∧ ofNat 4 * a3 = P.c3 ∧
    ofNat 2 * a2 - ofNat 8 * a4 = P.c2 ∧ a1 - ofNat 3 * a3 = P.c1 ∧ a0 - a2 + a4 = P.c0 := by
  have heq : chebExpand a0 a1 a2 a3 a4 = P := poly4_coeff_eq_of_eval_eq _ _ h
  rw [chebExpand_coeffs] at heq
  have e0 : a0 - a2 + a4 = P.c0 := by rw [← heq]
  have e1 : a1 - ofNat 3 * a3 = P.c1 := by rw [← heq]
  have e2 : ofNat 2 * a2 - ofNat 8 * a4 = P.c2 := by rw [← heq]
  have e3 : ofNat 4 * a3 = P.c3 := by rw [← heq]
  have e4 : ofNat 8 * a4 = P.c4 := by rw [← heq]
  exact ⟨e4, e3, e2, e1, e0⟩

def muPoly {F : Type} [Ring F] : Poly4 F := ⟨ofNat 2401, 0, ofNat 240, 0, -(ofNat 40)⟩
def Q4Poly {F : Type} [Ring F] : Poly4 F := ⟨ofNat 2401, 0, -(ofNat 19840), 0, ofNat 20040⟩

theorem Q4_cheb_identity {F : Type} [Ring F] :
    (Q4Poly : Poly4 F) = chebExpand (-(ofNat 4)) 0 (ofNat 100) 0 (ofNat 2505) := by
  rw [chebExpand_coeffs]
  refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
  · dsimp only [Q4Poly]
    have h104 : (ofNat 4 : F) + ofNat 100 = ofNat 104 := (ofNat_add_eq 104 4 100 rfl).symm
    have h2505 : (ofNat 2505 : F) = ofNat 104 + ofNat 2401 := ofNat_add_eq 2505 104 2401 rfl
    rw [sub_eq_add_neg, ← neg_add_distrib, h104, h2505, ← add_assoc, neg_add, zero_add]
  · dsimp only [Q4Poly]; rw [mul_zero, sub_self]
  · dsimp only [Q4Poly]
    have hc4 : (ofNat 8 : F) * ofNat 2505 = ofNat 20040 := (ofNat_mul_eq 20040 8 2505 rfl).symm
    have hsum : (ofNat 20040 : F) = ofNat 200 + ofNat 19840 := ofNat_add_eq 20040 200 19840 rfl
    rw [hc4, ← ofNat_mul_eq 200 2 100 rfl, hsum, sub_eq_add_neg, neg_add_distrib, ← add_assoc, add_neg, zero_add]
  · dsimp only [Q4Poly]; rw [mul_zero]
  · dsimp only [Q4Poly]; exact ofNat_mul_eq 20040 8 2505 rfl

theorem Q4_cheb_not_nonneg {F : Type} [LinearOrderedField F] (a0 a1 a2 a3 a4 : F)
    (h : ∀ (x : F), (chebExpand a0 a1 a2 a3 a4).eval x = (Q4Poly : Poly4 F).eval x) :
    ¬ (0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ 0 ≤ a4) := by
  intro hnn
  have hc := chebExpand_unique (Q4Poly : Poly4 F) a0 a1 a2 a3 a4 h
  unfold Q4Poly at hc; dsimp only at hc
  rcases hc with ⟨e4, _, e2, _, e0⟩
  have ha4 : a4 = ofNat 2505 := by
    have hsub : ofNat 8 * (a4 - ofNat 2505) = 0 := by
      rw [mul_sub, e4, ← ofNat_mul_eq 20040 8 2505 rfl, sub_self]
    rcases mul_eq_zero hsub with h8z | hd
    · exact absurd h8z (ofNat_ne_zero (by omega))
    · exact (sub_eq_zero_iff a4 (ofNat 2505)).mp hd
  rw [ha4, ← ofNat_mul_eq 20040 8 2505 rfl] at e2
  have ha2 : a2 = ofNat 100 := by
    have e2' : ofNat 2 * a2 = ofNat 200 := by
      have h1 : ofNat 2 * a2 - ofNat 20040 + ofNat 20040 = -(ofNat 19840) + ofNat 20040 := by rw [e2]
      rw [sub_add_cancel] at h1
      have hsum : (ofNat 20040 : F) = ofNat 19840 + ofNat 200 := ofNat_add_eq 20040 19840 200 rfl
      rw [h1, hsum, ← add_assoc, neg_add, zero_add]
    have hsub : ofNat 2 * (a2 - ofNat 100) = 0 := by
      rw [mul_sub, e2', ← ofNat_mul_eq 200 2 100 rfl, sub_self]
    rcases mul_eq_zero hsub with h2z | hd
    · exact absurd h2z (ofNat_ne_zero (by omega))
    · exact (sub_eq_zero_iff a2 (ofNat 100)).mp hd
  rw [ha2, ha4] at e0
  have ha0 : a0 = -(ofNat 4) := by
    have h2505 : (ofNat 2505 : F) = ofNat 104 + ofNat 2401 := ofNat_add_eq 2505 104 2401 rfl
    have h104 : (ofNat 104 : F) = ofNat 100 + ofNat 4 := ofNat_add_eq 104 100 4 rfl
    have hstep : a0 - ofNat 100 + ofNat 2505 = (a0 + ofNat 4) + ofNat 2401 := by
      rw [h2505, h104, sub_eq_add_neg, add_assoc a0 (-(ofNat 100)),
          ← add_assoc (-(ofNat 100)) (ofNat 100 + ofNat 4),
          ← add_assoc (-(ofNat 100)) (ofNat 100) (ofNat 4),
          neg_add, zero_add, ← add_assoc]
    rw [hstep] at e0
    have h0 : a0 + ofNat 4 = 0 := by apply add_right_cancel (c := ofNat 2401); rw [zero_add]; exact e0
    exact eq_neg_of_add_eq_zero h0
  exact not_le_of_lt (by rw [ha0]; exact neg_lt_zero_of_pos (ofNat_pos (by omega))) hnn.1

theorem negQ4_cheb_not_nonneg {F : Type} [LinearOrderedField F] (a0 a1 a2 a3 a4 : F)
    (h : ∀ (x : F), (chebExpand a0 a1 a2 a3 a4).eval x = (Poly4.neg (Q4Poly : Poly4 F)).eval x) :
    ¬ (0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ 0 ≤ a4) := by
  intro hnn
  have hc := chebExpand_unique (Poly4.neg (Q4Poly : Poly4 F)) a0 a1 a2 a3 a4 h
  unfold Poly4.neg Q4Poly at hc; dsimp only at hc
  have hneg : ofNat 8 * a4 < 0 := by rw [hc.1]; exact neg_lt_zero_of_pos (ofNat_pos (by omega))
  exact not_le_of_lt hneg (mul_nonneg (le_of_lt (ofNat_pos (by omega))) hnn.2.2.2.2)

-- ============================================================================
-- 4. Hypotheses for `muPoly` and Snake Polynomial Properties of `Q4Poly`
-- ============================================================================

private theorem mu_eval_formula {R : Type} [Ring R] (x : R) :
    (muPoly : Poly4 R).eval x = ofNat 2401 + ofNat 240 * (x * x) - ofNat 40 * (x * x * x * x) := by
  unfold muPoly Poly4.eval; dsimp only
  have z1 : (0 : R) * x = 0 := zero_mul x
  have z3 : (0 : R) * (x * x * x) = 0 := zero_mul _
  rw [z1, z3, add_zero, add_zero, neg_mul, ← sub_eq_add_neg]

theorem mu_even {F : Type} [Ring F] (x : F) :
    (muPoly : Poly4 F).eval (-x) = (muPoly : Poly4 F).eval x := by
  have hx4 : (-x) * (-x) * (-x) * (-x) = x * x * x * x := by
    rw [mul_assoc ((-x) * (-x)) (-x) (-x), sq_neg, ← mul_assoc (x * x) x x]
  rw [mu_eval_formula, mu_eval_formula, hx4, sq_neg]

theorem mu_ge_2401 {F : Type} [LinearOrderedField F] (x : F) (hx : InUnitInterval F x) :
    ofNat 2401 ≤ (muPoly : Poly4 F).eval x := by
  have hx2 : x * x ≤ 1 := by
    have h1 : AbsLe F (x * x) (1 * 1) := absLe_mul hx hx
    rw [one_mul] at h1; exact h1.2
  have h1x2 : 0 ≤ 1 - x * x := (sub_nonneg_iff (x * x) 1).mpr hx2
  have hp : (muPoly : Poly4 F) =
      Poly4.add ⟨ofNat 2401, 0, ofNat 200, 0, 0⟩ (Poly4.smul (ofNat 40) (Poly4.mul2 0 0 1 1 0 (-1))) := by
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [muPoly, Poly4.add, Poly4.smul, Poly4.mul2]
      have z : (0 : F) * 1 = 0 := zero_mul _; rw [z, mul_zero, add_zero]
    · dsimp only [muPoly, Poly4.add, Poly4.smul, Poly4.mul2]
      have z1 : (0 : F) * 1 = 0 := zero_mul _; have z2 : (0 : F) * 0 = 0 := zero_mul _
      rw [z1, z2, add_zero, mul_zero, add_zero]
    · dsimp only [muPoly, Poly4.add, Poly4.smul, Poly4.mul2]
      have z1 : (0 : F) * 0 = 0 := zero_mul _; have z2 : (0 : F) * (-1) = 0 := zero_mul _
      rw [one_mul, z1, z2, add_zero, add_zero, mul_one, ← ofNat_add_eq 240 200 40 rfl]
    · dsimp only [muPoly, Poly4.add, Poly4.smul, Poly4.mul2]
      have z1 : (1 : F) * 0 = 0 := mul_zero _; have z2 : (0 : F) * (-1) = 0 := zero_mul _
      rw [z1, z2, add_zero, mul_zero, add_zero]
    · dsimp only [muPoly, Poly4.add, Poly4.smul, Poly4.mul2]
      rw [zero_add, one_mul, mul_neg, mul_one]
  have hform : (muPoly : Poly4 F).eval x =
      ofNat 2401 + ofNat 200 * (x * x) + ofNat 40 * ((x * x) * (1 - x * x)) := by
    rw [hp, poly4_eval_add, poly4_eval_smul, poly4_eval_mul2, quadPoly_eval]
    have zx : (0 : F) * x = 0 := zero_mul x
    have z0 : (0 : F) + 0 = 0 := add_zero 0
    have z1 : (1 : F) + 0 = 1 := add_zero 1
    have z2401 : (ofNat 2401 : F) + 0 = ofNat 2401 := add_zero (ofNat 2401)
    rw [zx, z0, z1, zero_add, z2401, one_mul, neg_mul, one_mul, ← sub_eq_add_neg]
  rw [hform]
  have hpos1 : (0 : F) ≤ ofNat 200 * (x * x) := mul_nonneg (ofNat_nonneg 200) (sq_nonneg x)
  have hpos2 : (0 : F) ≤ ofNat 40 * ((x * x) * (1 - x * x)) :=
    mul_nonneg (ofNat_nonneg 40) (mul_nonneg (sq_nonneg x) h1x2)
  have hadd : (ofNat 2401 : F) + 0 + 0 ≤
      ofNat 2401 + ofNat 200 * (x * x) + ofNat 40 * ((x * x) * (1 - x * x)) :=
    add_le_add (add_le_add_left hpos1 (ofNat 2401)) hpos2
  rw [add_zero, add_zero] at hadd; exact hadd

theorem mu_nonneg_on_unit {F : Type} [LinearOrderedField F] (x : F) (hx : InUnitInterval F x) :
    0 ≤ (muPoly : Poly4 F).eval x := le_trans (ofNat_nonneg 2401) (mu_ge_2401 x hx)

theorem mu_pos_on_unit {F : Type} [LinearOrderedField F] (x : F) (hx : InUnitInterval F x) :
    0 < (muPoly : Poly4 F).eval x := lt_of_lt_of_le (ofNat_pos (by omega)) (mu_ge_2401 x hx)

def onePoly {F : Type} [Ring F] : Poly4 F := ⟨1, 0, 0, 0, 0⟩

theorem one_dominated {F : Type} [LinearOrderedField F] :
    (onePoly : Poly4 F).eval 0 ≠ 0 ∧
    ∀ (x : F), InUnitInterval F x → AbsLe F ((onePoly : Poly4 F).eval x) ((muPoly : Poly4 F).eval x) := by
  have hev : ∀ (x : F), (onePoly : Poly4 F).eval x = 1 := fun x => by
    unfold onePoly; exact constPoly_eval 1 x
  refine ⟨by rw [hev 0]; exact LinearOrderedField.one_ne_zero, fun x hx => ?_⟩
  rw [hev x]
  have h1le : (1 : F) ≤ (muPoly : Poly4 F).eval x :=
    le_trans (le_of_lt (ofNat_lt_ofNat (F := F) (a := 1) (b := 2401) (by omega))) (mu_ge_2401 x hx)
  exact ⟨le_trans (neg_le_neg h1le) (le_of_lt (lt_trans (neg_lt_zero_of_pos zero_lt_one) zero_lt_one)), h1le⟩

private theorem sq_add {R : Type} [Ring R] (a b : R) :
    (a + b) * (a + b) = a * a + ofNat 2 * (a * b) + b * b := by
  calc (a + b) * (a + b) = (a * a + a * b) + (a * b + b * b) := by
        rw [add_mul, mul_add, mul_add, mul_comm b a]
    _ = a * a + (a * b + (a * b + b * b)) := add_assoc _ _ _
    _ = a * a + ((a * b + a * b) + b * b) := by rw [← add_assoc (a * b) (a * b) (b * b)]
    _ = a * a + (ofNat 2 * (a * b) + b * b) := by rw [← two_mul]
    _ = a * a + ofNat 2 * (a * b) + b * b := (add_assoc _ _ _).symm

private theorem diff_sq {R : Type} [Ring R] (a b : R) : a * a - b * b = (a - b) * (a + b) := by
  symm
  calc (a - b) * (a + b) = a * a + a * b - (b * a + b * b) := by rw [sub_mul, mul_add, mul_add]
    _ = (a * a + a * b) + (-(b * b) + -(a * b)) := by
        rw [sub_eq_add_neg, neg_add_distrib, mul_comm b a, add_comm (-(a * b)) (-(b * b))]
    _ = (a * a + -(b * b)) + (a * b + -(a * b)) := add_add_add_comm _ _ _ _
    _ = a * a - b * b := by rw [add_neg, add_zero, ← sub_eq_add_neg]

private theorem one_sub_add_self {R : Type} [Ring R] (t : R) : t + (1 - t) = 1 := by
  rw [sub_eq_add_neg, add_comm 1 (-t), ← add_assoc, add_neg, zero_add]

private theorem add_sub_add_cancel_left {R : Type} [Ring R] (x a b : R) : (x + a) - (x + b) = a - b := by
  rw [sub_eq_add_neg, neg_add_distrib, add_add_add_comm, add_neg, zero_add, ← sub_eq_add_neg]

private theorem triple_add {R : Type} [Ring R] (a1 b1 c1 a2 b2 c2 : R) :
    (a1 + b1 - c1) + (a2 + b2 - c2) = (a1 + a2) + (b1 + b2) - (c1 + c2) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← add3_pair a1 b1 (-c1) a2 b2 (-c2), ← neg_add_distrib, ← sub_eq_add_neg]

private theorem triple_sub {R : Type} [Ring R] (a1 b1 c1 a2 b2 c2 : R) :
    (a1 + b1 - c1) - (a2 + b2 - c2) = (a1 - a2) + (b1 - b2) - (c1 - c2) := by
  rw [sub_eq_add_neg (a1 + b1 - c1), sub_eq_add_neg (a2 + b2) c2, neg_add_distrib, neg_add_distrib,
      sub_eq_add_neg (a1 + b1) c1, ← add3_pair a1 b1 (-c1) (-a2) (-b2) (-(-c2)),
      ← neg_add_distrib c1 (-c2), ← sub_eq_add_neg c1 c2,
      ← sub_eq_add_neg a1 a2, ← sub_eq_add_neg b1 b2, ← sub_eq_add_neg (a1 - a2 + (b1 - b2)) (c1 - c2)]

private theorem lin_comb_3 {R : Type} [Ring R] (t c u1 u2 u3 v1 v2 v3 : R) :
    t * (c + u1 - v1) + (1 - t) * (c + u2 - v2) - (c + u3 - v3) =
      (t * u1 + (1 - t) * u2 - u3) - (t * v1 + (1 - t) * v2 - v3) := by
  have hc : t * c + (1 - t) * c - c = 0 := by rw [← add_mul, one_sub_add_self, one_mul, sub_self]
  rw [mul_sub, mul_add, mul_sub, mul_add, triple_add, triple_sub, hc, zero_add]

private theorem jensen_sq {R : Type} [Ring R] (u v t : R) :
    t * (u * u) + (1 - t) * (v * v) - (t * u + (1 - t) * v) * (t * u + (1 - t) * v) =
      t * (1 - t) * ((u - v) * (u - v)) := by
  let d : R := u - v
  have hu : u = v + d := by rw [add_comm, sub_add_cancel]
  have hz : t * u + (1 - t) * v = v + t * d := by
    calc t * u + (1 - t) * v = (t * v + t * d) + (1 - t) * v := by rw [hu, mul_add]
      _ = (t * v + (1 - t) * v) + t * d := add_right_comm _ _ _
      _ = (t + (1 - t)) * v + t * d := by rw [← add_mul]
      _ = v + t * d := by rw [one_sub_add_self, one_mul]
  have h1 : t * (u * u) + (1 - t) * (v * v) = (v * v + ofNat 2 * (v * (t * d))) + t * (d * d) := by
    calc t * (u * u) + (1 - t) * (v * v)
        = (t * (v * v) + t * (ofNat 2 * (v * d)) + t * (d * d)) + (1 - t) * (v * v) := by
          rw [hu, sq_add, mul_add t, mul_add t]
      _ = (t * (v * v) + (1 - t) * (v * v)) + (t * (ofNat 2 * (v * d)) + t * (d * d)) := by
          rw [add_assoc (t * (v * v)) (t * (ofNat 2 * (v * d))) (t * (d * d)),
              add_right_comm (t * (v * v)) _ ((1 - t) * (v * v))]
      _ = (v * v + ofNat 2 * (v * (t * d))) + t * (d * d) := by
          rw [← add_mul t (1 - t) (v * v), one_sub_add_self, one_mul,
              mul_left_comm t (ofNat 2) (v * d), mul_left_comm t v d, ← add_assoc]
  have h2 : (t * u + (1 - t) * v) * (t * u + (1 - t) * v) =
      (v * v + ofNat 2 * (v * (t * d))) + (t * t) * (d * d) := by
    rw [hz, sq_add v (t * d), mul_mul_mul_comm t d t d]
  have ht : t - t * t = t * (1 - t) := by rw [mul_sub, mul_one]
  rw [h1, h2, add_sub_add_cancel_left, ← sub_mul, ht]

private def Q2Eval {R : Type} [Ring R] (c cxx cxy cyy x y : R) : R :=
  c + cxx * (x * x) + cxy * (x * y) + cyy * (y * y)
private theorem q2_add {R : Type} [Ring R] (c1 x1 y1 z1 c2 x2 y2 z2 x y : R) :
    Q2Eval c1 x1 y1 z1 x y + Q2Eval c2 x2 y2 z2 x y =
      Q2Eval (c1 + c2) (x1 + x2) (y1 + y2) (z1 + z2) x y := by
  unfold Q2Eval; rw [add_mul x1 x2 (x * x), add_mul y1 y2 (x * y), add_mul z1 z2 (y * y)]
  exact (add4_pair _ _ _ _ _ _ _ _).symm
private theorem q2_neg {R : Type} [Ring R] (c cxx cxy cyy x y : R) :
    -(Q2Eval c cxx cxy cyy x y) = Q2Eval (-c) (-cxx) (-cxy) (-cyy) x y := by
  unfold Q2Eval; rw [neg_add_distrib, neg_add_distrib, neg_add_distrib, neg_mul, neg_mul, neg_mul]
private theorem q2_sub {R : Type} [Ring R] (c1 x1 y1 z1 c2 x2 y2 z2 x y : R) :
    Q2Eval c1 x1 y1 z1 x y - Q2Eval c2 x2 y2 z2 x y =
      Q2Eval (c1 - c2) (x1 - x2) (y1 - y2) (z1 - z2) x y := by
  rw [sub_eq_add_neg, q2_neg, q2_add, ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
private theorem zero_sub3 {R : Type} [Ring R] (u v w : R) : (0 : R) - u - v - w = -(u + v + w) := by
  rw [zero_sub, sub_eq_add_neg, sub_eq_add_neg, ← neg_add_distrib, ← neg_add_distrib]

private theorem convex_bracket_eq {R : Type} [Ring R] (x y t : R) :
    ofNat 6 - (x + y) * (x + y) - (t * (x * x) + (1 - t) * (y * y)) -
        (t * x + (1 - t) * y) * (t * x + (1 - t) * y) =
      (1 + t + t * t) * (1 - x * x) +
      (ofNat 2 + ofNat 2 * t * (1 - t)) * (1 - x * y) +
      (ofNat 3 * (1 - t) + t * t) * (1 - y * y) := by
  let a : R := 1 + t + t * t
  let b : R := ofNat 2 + ofNat 2 * t * (1 - t)
  let c : R := ofNat 3 * (1 - t) + t * t
  have hL0 : ofNat 6 = Q2Eval (ofNat 6) 0 0 0 x y := by
    unfold Q2Eval; rw [zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
  have hL1 : (x + y) * (x + y) = Q2Eval 0 1 (ofNat 2) 1 x y := by
    unfold Q2Eval; rw [zero_add, one_mul, one_mul, sq_add]
  have hL2 : t * (x * x) + (1 - t) * (y * y) = Q2Eval 0 t 0 (1 - t) x y := by
    unfold Q2Eval; rw [zero_add, zero_mul, add_zero]
  have hL3 : (t * x + (1 - t) * y) * (t * x + (1 - t) * y) =
      Q2Eval 0 (t * t) (ofNat 2 * t * (1 - t)) ((1 - t) * (1 - t)) x y := by
    unfold Q2Eval
    rw [zero_add, sq_add (t * x) ((1 - t) * y), mul_mul_mul_comm t x t x,
        mul_mul_mul_comm (1 - t) y (1 - t) y, mul_mul_mul_comm t x (1 - t) y,
        ← mul_assoc (ofNat 2) (t * (1 - t)) (x * y), ← mul_assoc (ofNat 2) t (1 - t)]
  have hR1 : a * (1 - x * x) = Q2Eval a (-a) 0 0 x y := by
    unfold Q2Eval; rw [mul_sub, mul_one, neg_mul, zero_mul, zero_mul, add_zero, add_zero, sub_eq_add_neg]
  have hR2 : b * (1 - x * y) = Q2Eval b 0 (-b) 0 x y := by
    unfold Q2Eval; rw [mul_sub, mul_one, zero_mul, add_zero, neg_mul, zero_mul, add_zero, sub_eq_add_neg]
  have hR3 : c * (1 - y * y) = Q2Eval c 0 0 (-c) x y := by
    unfold Q2Eval; rw [mul_sub, mul_one, zero_mul, zero_mul, add_zero, add_zero, neg_mul, sub_eq_add_neg]
  let pA : Poly4 R := ⟨1, 1, 1, 0, 0⟩
  let pB : Poly4 R := ⟨ofNat 2, ofNat 2, -(ofNat 2), 0, 0⟩
  let pC : Poly4 R := ⟨ofNat 3, -(ofNat 3), 1, 0, 0⟩
  have ha_ev : a = pA.eval t := by
    dsimp only [a, pA]; rw [quadPoly_eval, one_mul, one_mul]
  have hb_ev : b = pB.eval t := by
    dsimp only [b, pB]
    rw [quadPoly_eval, neg_mul, mul_assoc (ofNat 2) t (1 - t), mul_sub t 1 t, mul_one,
        mul_sub (ofNat 2) t (t * t), sub_eq_add_neg (ofNat 2 * t), ← add_assoc]
  have hc_ev : c = pC.eval t := by
    dsimp only [c, pC]
    rw [quadPoly_eval, one_mul, mul_sub (ofNat 3) 1 t, mul_one, sub_eq_add_neg, neg_mul]
  have hc_sum : a + b + c = ofNat 6 := by
    have hpoly : Poly4.add (Poly4.add pA pB) pC = ⟨ofNat 6, 0, 0, 0, 0⟩ := by
      refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
      · dsimp only [Poly4.add, pA, pB, pC]; rw [one_add_two, ← ofNat_add_eq 6 3 3 rfl]
      · dsimp only [Poly4.add, pA, pB, pC]; rw [one_add_two, add_neg]
      · dsimp only [Poly4.add, pA, pB, pC]; rw [add_right_comm 1 (-(ofNat 2)) 1, one_add_one, add_neg]
      · dsimp only [Poly4.add, pA, pB, pC]; rw [add_zero, add_zero]
      · dsimp only [Poly4.add, pA, pB, pC]; rw [add_zero, add_zero]
    rw [ha_ev, hb_ev, hc_ev, ← poly4_eval_add, ← poly4_eval_add, hpoly, constPoly_eval]
  have h_yy : 1 + (1 - t) + (1 - t) * (1 - t) = c := by
    let p1 : Poly4 R := ⟨1, 0, 0, 0, 0⟩
    let p2 : Poly4 R := ⟨1, -1, 0, 0, 0⟩
    let p3 : Poly4 R := Poly4.mul2 1 (-1) 0 1 (-1) 0
    have e1 : (1 : R) = p1.eval t := (constPoly_eval 1 t).symm
    have e2 : 1 - t = p2.eval t := by
      dsimp only [p2]; rw [quadPoly_eval, zero_mul, add_zero, neg_mul, one_mul, ← sub_eq_add_neg]
    have e3 : (1 - t) * (1 - t) = p3.eval t := by
      dsimp only [p3]; rw [poly4_eval_mul2, zero_mul, add_zero, neg_mul, one_mul, ← sub_eq_add_neg]
    have hp3 : p3 = ⟨1, -(ofNat 2), 1, 0, 0⟩ := by
      refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
      · dsimp only [p3, Poly4.mul2]; rw [mul_one]
      · dsimp only [p3, Poly4.mul2]; rw [neg_mul, one_mul, mul_neg, mul_one, ← neg_add_distrib, one_add_one]
      · dsimp only [p3, Poly4.mul2]
        have z1 : (0 : R) * 1 = 0 := zero_mul _; have z2 : (1 : R) * 0 = 0 := mul_zero _
        rw [z1, sq_neg, one_mul, z2, zero_add, add_zero]
      · dsimp only [p3, Poly4.mul2]
        have z1 : (0 : R) * (-1) = 0 := zero_mul _; have z2 : (-(1 : R)) * 0 = 0 := mul_zero _
        rw [z1, z2, add_zero]
      · dsimp only [p3, Poly4.mul2]; exact zero_mul 0
    have hpoly : Poly4.add (Poly4.add p1 p2) p3 = pC := by
      rw [hp3]
      refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
      · dsimp only [Poly4.add, p1, p2, pC]; rw [one_add_one, two_add_one]
      · dsimp only [Poly4.add, p1, p2, pC]; rw [zero_add, ← neg_add_distrib, one_add_two]
      · dsimp only [Poly4.add, p1, p2, pC]; rw [add_zero, zero_add]
      · dsimp only [Poly4.add, p1, p2, pC]; rw [add_zero, add_zero]
      · dsimp only [Poly4.add, p1, p2, pC]; rw [add_zero, add_zero]
    calc 1 + (1 - t) + (1 - t) * (1 - t)
        = p1.eval t + p2.eval t + p3.eval t := by rw [e3, e2, e1]
      _ = (Poly4.add (Poly4.add p1 p2) p3).eval t := by rw [← poly4_eval_add, ← poly4_eval_add]
      _ = pC.eval t := by rw [hpoly]
      _ = c := hc_ev.symm
  have hz1 : (-a + 0) + 0 = -a := by rw [add_zero, add_zero]
  have hz2 : (0 + -b) + 0 = -b := by rw [zero_add, add_zero]
  have hz3 : (0 + 0) + -c = -c := by rw [add_zero, zero_add]
  rw [hL0, hL1, hL2, hL3, q2_sub, q2_sub, q2_sub,
      hR1, hR2, hR3, q2_add, q2_add,
      sub_zero, sub_zero, sub_zero, hc_sum,
      zero_sub3, zero_sub3, zero_sub3, add_zero (ofNat 2), h_yy, hz1, hz2, hz3]

private theorem jensen_pow4 {R : Type} [Ring R] (x y t : R) :
    t * (x * x * x * x) + (1 - t) * (y * y * y * y) -
        ((t * x + (1 - t) * y) * (t * x + (1 - t) * y)) *
          ((t * x + (1 - t) * y) * (t * x + (1 - t) * y)) =
      t * (1 - t) * ((x - y) * (x - y)) *
        ((x + y) * (x + y) + (t * (x * x) + (1 - t) * (y * y)) +
          (t * x + (1 - t) * y) * (t * x + (1 - t) * y)) := by
  let X : R := x * x
  let Y : R := y * y
  let Z : R := t * x + (1 - t) * y
  let A : R := t * X + (1 - t) * Y
  let B : R := Z * Z
  have hX : X * X = x * x * x * x := (mul_assoc (x * x) x x).symm
  have hY : Y * Y = y * y * y * y := (mul_assoc (y * y) y y).symm
  have h1 : t * (X * X) + (1 - t) * (Y * Y) - A * A = t * (1 - t) * ((X - Y) * (X - Y)) :=
    jensen_sq X Y t
  have hxy : (X - Y) * (X - Y) = ((x - y) * (x - y)) * ((x + y) * (x + y)) := by
    have hd : X - Y = (x - y) * (x + y) := diff_sq x y
    rw [hd, mul_mul_mul_comm]
  have h2 : A * A - B * B = t * (1 - t) * ((x - y) * (x - y)) * (A + B) := by
    rw [diff_sq A B, jensen_sq x y t]
  rw [← hX, ← hY, ← sub_add_sub_cancel (t * (X * X) + (1 - t) * (Y * Y)) (A * A) (B * B),
      h1, hxy, h2, ← mul_assoc (t * (1 - t)) ((x - y) * (x - y)) ((x + y) * (x + y)),
      ← mul_add, ← add_assoc]

theorem mu_convex_identity {R : Type} [Ring R] (x y t : R) :
    t * (muPoly : Poly4 R).eval x + (1 - t) * (muPoly : Poly4 R).eval y -
        (muPoly : Poly4 R).eval (t * x + (1 - t) * y) =
      ofNat 40 * t * (1 - t) * ((x - y) * (x - y)) *
        ((1 + t + t * t) * (1 - x * x) +
         (ofNat 2 + ofNat 2 * t * (1 - t)) * (1 - x * y) +
         (ofNat 3 * (1 - t) + t * t) * (1 - y * y)) := by
  let z : R := t * x + (1 - t) * y
  rw [mu_eval_formula x, mu_eval_formula y, mu_eval_formula z, lin_comb_3]
  have hq : t * (ofNat 240 * (x * x)) + (1 - t) * (ofNat 240 * (y * y)) - ofNat 240 * (z * z) =
      ofNat 40 * (t * (1 - t) * ((x - y) * (x - y)) * ofNat 6) := by
    rw [mul_left_comm t (ofNat 240) (x * x), mul_left_comm (1 - t) (ofNat 240) (y * y),
        ← mul_add (ofNat 240), ← mul_sub (ofNat 240), jensen_sq x y t,
        ofNat_mul_eq 240 40 6 rfl, mul_assoc (ofNat 40) (ofNat 6),
        mul_comm (ofNat 6) (t * (1 - t) * ((x - y) * (x - y)))]
  have hp : t * (ofNat 40 * (x * x * x * x)) + (1 - t) * (ofNat 40 * (y * y * y * y)) -
        ofNat 40 * (z * z * z * z) =
      ofNat 40 * (t * (1 - t) * ((x - y) * (x - y)) *
        ((x + y) * (x + y) + (t * (x * x) + (1 - t) * (y * y)) + z * z)) := by
    have hz4 : z * z * z * z = (z * z) * (z * z) := mul_assoc (z * z) z z
    rw [mul_left_comm t (ofNat 40), mul_left_comm (1 - t) (ofNat 40),
        ← mul_add (ofNat 40), ← mul_sub (ofNat 40), hz4, jensen_pow4 x y t]
  rw [hq, hp, ← mul_sub (ofNat 40), ← mul_sub (t * (1 - t) * ((x - y) * (x - y)))]
  have hbr : ofNat 6 - ((x + y) * (x + y) + (t * (x * x) + (1 - t) * (y * y)) + z * z) =
      ofNat 6 - (x + y) * (x + y) - (t * (x * x) + (1 - t) * (y * y)) - z * z := by
    rw [sub_eq_add_neg, neg_add_distrib, neg_add_distrib, ← add_assoc, ← add_assoc,
        ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
  rw [hbr, convex_bracket_eq x y t,
      ← mul_assoc (ofNat 40) (t * (1 - t) * ((x - y) * (x - y))),
      ← mul_assoc (ofNat 40) (t * (1 - t)) ((x - y) * (x - y)),
      ← mul_assoc (ofNat 40) t (1 - t)]

theorem mu_convex {F : Type} [LinearOrderedField F] (x y t : F)
    (hx : InUnitInterval F x) (hy : InUnitInterval F y) (ht : ZeroOne F t) :
    (muPoly : Poly4 F).eval (t * x + (1 - t) * y) ≤
      t * (muPoly : Poly4 F).eval x + (1 - t) * (muPoly : Poly4 F).eval y := by
  apply (sub_nonneg_iff _ _).mp
  rw [mu_convex_identity]
  have hx2 : 0 ≤ 1 - x * x := by
    have h1 : AbsLe F (x * x) (1 * 1) := absLe_mul hx hx
    rw [one_mul] at h1; exact (sub_nonneg_iff (x * x) 1).mpr h1.2
  have hy2 : 0 ≤ 1 - y * y := by
    have h1 : AbsLe F (y * y) (1 * 1) := absLe_mul hy hy
    rw [one_mul] at h1; exact (sub_nonneg_iff (y * y) 1).mpr h1.2
  have hxy : 0 ≤ 1 - x * y := by
    have h1 : AbsLe F (x * y) (1 * 1) := absLe_mul hx hy
    rw [one_mul] at h1; exact (sub_nonneg_iff (x * y) 1).mpr h1.2
  have h1t : 0 ≤ 1 - t := (sub_nonneg_iff t 1).mpr ht.2
  have hc1 : 0 ≤ 1 + t + t * t :=
    add_nonneg (add_nonneg (le_of_lt zero_lt_one) ht.1) (sq_nonneg t)
  have hc2 : 0 ≤ ofNat 2 + ofNat 2 * t * (1 - t) :=
    add_nonneg (ofNat_nonneg 2) (mul_nonneg (mul_nonneg (ofNat_nonneg 2) ht.1) h1t)
  have hc3 : 0 ≤ ofNat 3 * (1 - t) + t * t :=
    add_nonneg (mul_nonneg (ofNat_nonneg 3) h1t) (sq_nonneg t)
  have hbr : 0 ≤ (1 + t + t * t) * (1 - x * x) +
      (ofNat 2 + ofNat 2 * t * (1 - t)) * (1 - x * y) +
      (ofNat 3 * (1 - t) + t * t) * (1 - y * y) :=
    add_nonneg (add_nonneg (mul_nonneg hc1 hx2) (mul_nonneg hc2 hxy)) (mul_nonneg hc3 hy2)
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg 40) ht.1) h1t) (sq_nonneg (x - y))) hbr

-- Lipschitz continuity and epsilon-delta continuity on [-1,1]

theorem mu_lipschitz {F : Type} [LinearOrderedField F] (x y d : F)
    (hx : InUnitInterval F x) (hy : InUnitInterval F y) (hd : AbsLe F (x - y) d) :
    AbsLe F ((muPoly : Poly4 F).eval x - (muPoly : Poly4 F).eval y) (ofNat 480 * d) := by
  have hid : (muPoly : Poly4 F).eval x - (muPoly : Poly4 F).eval y =
      ofNat 40 * (x - y) * (x + y) * (ofNat 6 - (x * x + y * y)) := by
    rw [mu_eval_formula x, mu_eval_formula y]
    have h24 : (ofNat 2401 + ofNat 240 * (x * x) - ofNat 40 * (x * x * x * x)) -
          (ofNat 2401 + ofNat 240 * (y * y) - ofNat 40 * (y * y * y * y)) =
        ofNat 240 * (x * x - y * y) - ofNat 40 * ((x * x) * (x * x) - (y * y) * (y * y)) := by
      rw [triple_sub, sub_self, zero_add, mul_sub (ofNat 240), mul_sub (ofNat 40),
          ← mul_assoc (x * x) x x, ← mul_assoc (y * y) y y]
    rw [h24, diff_sq (x * x) (y * y), ofNat_mul_eq 240 40 6 rfl,
        mul_assoc (ofNat 40) (ofNat 6) (x * x - y * y),
        mul_comm (ofNat 6) (x * x - y * y),
        ← mul_sub (ofNat 40), ← mul_sub (x * x - y * y), diff_sq x y,
        ← mul_assoc (ofNat 40) ((x - y) * (x + y)) (ofNat 6 - (x * x + y * y)),
        ← mul_assoc (ofNat 40) (x - y) (x + y)]
  have hxy_sum : AbsLe F (x + y) (ofNat 2) := by
    have h := absLe_add hx hy; rw [one_add_one] at h; exact h
  have hx2 : AbsLe F (x * x) 1 := by
    have h := absLe_mul hx hx; rw [one_mul] at h; exact h
  have hy2 : AbsLe F (y * y) 1 := by
    have h := absLe_mul hy hy; rw [one_mul] at h; exact h
  have h2le6 : (ofNat 2 : F) ≤ ofNat 6 := le_of_lt (ofNat_lt_ofNat (by omega))
  have hrem_nn : 0 ≤ ofNat 6 - (x * x + y * y) := by
    have hsum : x * x + y * y ≤ ofNat 2 := by
      have h := add_le_add hx2.2 hy2.2; rw [one_add_one] at h; exact h
    exact (sub_nonneg_iff _ _).mpr (le_trans hsum h2le6)
  have hrem_le : ofNat 6 - (x * x + y * y) ≤ ofNat 6 := by
    have hnn : 0 ≤ x * x + y * y := add_nonneg (sq_nonneg x) (sq_nonneg y)
    have h := add_le_add_left (neg_nonpos_of_nonneg hnn) (ofNat 6)
    rw [add_zero, ← sub_eq_add_neg] at h; exact h
  have hrem : AbsLe F (ofNat 6 - (x * x + y * y)) (ofNat 6) :=
    ⟨le_trans (neg_nonpos_of_nonneg (ofNat_nonneg 6)) hrem_nn, hrem_le⟩
  have h40 : AbsLe F (ofNat 40 : F) (ofNat 40) :=
    ⟨le_trans (neg_nonpos_of_nonneg (ofNat_nonneg 40)) (ofNat_nonneg 40), le_refl _⟩
  have hprod := absLe_mul (absLe_mul (absLe_mul h40 hd) hxy_sum) hrem
  have hconst : ofNat 40 * d * ofNat 2 * ofNat 6 = ofNat 480 * d := by
    rw [mul_right_comm (ofNat 40) d (ofNat 2), mul_right_comm (ofNat 40 * ofNat 2) d (ofNat 6),
        ← ofNat_mul_eq 80 40 2 rfl, ← ofNat_mul_eq 480 80 6 rfl]
  rw [hid, ← hconst]; exact hprod

def ContinuousOnUnit (F : Type) [LinearOrderedField F] (f : F → F) : Prop :=
  ∀ (x : F), InUnitInterval F x → ∀ (eps : F), 0 < eps →
    ∃ (delta : F), 0 < delta ∧ ∀ (y : F), InUnitInterval F y →
      AbsLt F (y - x) delta → AbsLt F (f y - f x) eps

theorem mu_continuous {F : Type} [LinearOrderedField F] :
    ContinuousOnUnit F (fun x => (muPoly : Poly4 F).eval x) := by
  intro x hx eps heps
  have h481 : (0 : F) < ofNat 481 := ofNat_pos (by omega)
  let delta : F := eps * LinearOrderedField.inv (ofNat 481)
  have hdel : 0 < delta := mul_pos heps (inv_pos h481)
  refine ⟨delta, hdel, fun y hy hlt => ?_⟩
  have hle : AbsLe F (x - y) delta := by
    have h1 := absLe_neg ⟨le_of_lt hlt.1, le_of_lt hlt.2⟩
    rw [neg_sub] at h1; exact h1
  have hlip := mu_lipschitz x y delta hx hy hle
  have hsub := absLe_neg hlip
  rw [neg_sub] at hsub
  have hlt_bnd : ofNat 480 * delta < eps := by
    have h480 : (ofNat 480 : F) < ofNat 481 := ofNat_lt_ofNat (by omega)
    calc ofNat 480 * delta < ofNat 481 * delta := mul_lt_mul_of_pos_right h480 hdel
      _ = eps := by
        dsimp only [delta]
        rw [mul_comm eps (LinearOrderedField.inv (ofNat 481)), ← mul_assoc,
            mul_inv_cancel (ne_of_gt h481), one_mul]
  exact ⟨lt_of_lt_of_le (neg_lt_neg hlt_bnd) hsub.1, lt_of_le_of_lt hsub.2 hlt_bnd⟩

-- Snake polynomial identities for Q4

theorem mu_sub_Q4_eq {R : Type} [Ring R] (x : R) :
    (muPoly : Poly4 R).eval x - (Q4Poly : Poly4 R).eval x =
      ofNat 20080 * ((x * x) * (1 - x * x)) := by
  have hp : Poly4.sub (muPoly : Poly4 R) Q4Poly = Poly4.smul (ofNat 20080) (Poly4.mul2 0 0 1 1 0 (-1)) := by
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mul2, muPoly, Q4Poly]
      have z : (0 : R) * 1 = 0 := zero_mul _; rw [add_neg, z, mul_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mul2, muPoly, Q4Poly]
      have z1 : (0 : R) * 1 = 0 := zero_mul _; have z2 : (0 : R) * 0 = 0 := zero_mul _
      rw [neg_zero, add_zero, z1, z2, add_zero, mul_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mul2, muPoly, Q4Poly]
      have z1 : (0 : R) * 0 = 0 := zero_mul _; have z2 : (0 : R) * (-1) = 0 := zero_mul _
      rw [neg_neg, ← ofNat_add_eq 20080 240 19840 rfl, one_mul, z1, z2, add_zero, add_zero, mul_one]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mul2, muPoly, Q4Poly]
      have z1 : (1 : R) * 0 = 0 := mul_zero _; have z2 : (0 : R) * (-1) = 0 := zero_mul _
      rw [neg_zero, add_zero, z1, z2, add_zero, mul_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, Poly4.smul, Poly4.mul2, muPoly, Q4Poly]
      rw [← neg_add_distrib, ← ofNat_add_eq 20080 40 20040 rfl, one_mul, mul_neg, mul_one]
  rw [← poly4_eval_sub, hp, poly4_eval_smul, poly4_eval_mul2]
  have zx : (0 : R) * x = 0 := zero_mul x
  have z0 : (0 : R) + 0 = 0 := add_zero 0
  have z1 : (1 : R) + 0 = 1 := add_zero 1
  rw [zx, z0, z1, zero_add, one_mul, neg_mul, one_mul, ← sub_eq_add_neg]

theorem mu_add_Q4_eq {R : Type} [Ring R] (x : R) :
    (muPoly : Poly4 R).eval x + (Q4Poly : Poly4 R).eval x =
      ofNat 2 * ((ofNat 100 * (x * x) - ofNat 49) * (ofNat 100 * (x * x) - ofNat 49)) := by
  have hp : Poly4.add (muPoly : Poly4 R) Q4Poly =
      Poly4.smul (ofNat 2 : R) (Poly4.mul2 (-(ofNat 49)) 0 (ofNat 100) (-(ofNat 49)) 0 (ofNat 100)) := by
    have h2_lhs : (ofNat 240 : R) + -(ofNat 19840) = -(ofNat 19600) := by
      have h1 : (ofNat 19840 : R) = ofNat 240 + ofNat 19600 := ofNat_add_eq 19840 240 19600 rfl
      rw [h1, neg_add_distrib, ← add_assoc, add_neg, zero_add]
    have h2_rhs : (ofNat 2 : R) * (ofNat 100 * -(ofNat 49) + (0 : R) * 0 + -(ofNat 49) * ofNat 100) = -(ofNat 19600) := by
      have z0 : (0 : R) * 0 = 0 := zero_mul 0
      rw [z0, add_zero, mul_neg, neg_mul, ← ofNat_mul_eq 4900 100 49 rfl,
          ← ofNat_mul_eq 4900 49 100 rfl, ← neg_add_distrib, ← ofNat_add_eq 9800 4900 4900 rfl,
          mul_neg, ← ofNat_mul_eq 19600 2 9800 rfl]
    have h4_lhs : -(ofNat 40 : R) + ofNat 20040 = ofNat 20000 := by
      have h1 : (ofNat 20040 : R) = ofNat 40 + ofNat 20000 := ofNat_add_eq 20040 40 20000 rfl
      rw [h1, ← add_assoc, neg_add, zero_add]
    have h4_rhs : (ofNat 2 : R) * (ofNat 100 * ofNat 100) = ofNat 20000 := by
      rw [← ofNat_mul_eq 10000 100 100 rfl, ← ofNat_mul_eq 20000 2 10000 rfl]
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [Poly4.add, Poly4.smul, Poly4.mul2, muPoly, Q4Poly]
      rw [sq_neg, ← ofNat_mul_eq 2401 49 49 rfl, ← two_mul]
    · dsimp only [Poly4.add, Poly4.smul, Poly4.mul2, muPoly, Q4Poly]
      have z1 : (0 : R) * -(ofNat 49) = 0 := zero_mul _
      have z2 : (-(ofNat 49 : R)) * 0 = 0 := mul_zero _
      rw [add_zero, z1, z2, add_zero, mul_zero]
    · dsimp only [Poly4.add, Poly4.smul, Poly4.mul2, muPoly, Q4Poly]; rw [h2_lhs, h2_rhs]
    · dsimp only [Poly4.add, Poly4.smul, Poly4.mul2, muPoly, Q4Poly]
      have z1 : (ofNat 100 : R) * 0 = 0 := mul_zero _
      have z2 : (0 : R) * ofNat 100 = 0 := zero_mul _
      rw [add_zero, z1, z2, add_zero, mul_zero]
    · dsimp only [Poly4.add, Poly4.smul, Poly4.mul2, muPoly, Q4Poly]; rw [h4_lhs, h4_rhs]
  rw [← poly4_eval_add, hp, poly4_eval_smul, poly4_eval_mul2]
  have zx : (0 : R) * x = 0 := zero_mul x
  rw [zx, add_zero, add_comm (-(ofNat 49)) (ofNat 100 * (x * x)), ← sub_eq_add_neg]

theorem Q4_dominated {F : Type} [LinearOrderedField F] (x : F) (hx : InUnitInterval F x) :
    AbsLe F ((Q4Poly : Poly4 F).eval x) ((muPoly : Poly4 F).eval x) := by
  have hx2 : x * x ≤ 1 := by
    have h1 := absLe_mul hx hx; rw [one_mul] at h1; exact h1.2
  have hup : 0 ≤ (muPoly : Poly4 F).eval x - (Q4Poly : Poly4 F).eval x := by
    rw [mu_sub_Q4_eq]
    exact mul_nonneg (ofNat_nonneg 20080) (mul_nonneg (sq_nonneg x) ((sub_nonneg_iff (x * x) 1).mpr hx2))
  have hlo : 0 ≤ (muPoly : Poly4 F).eval x + (Q4Poly : Poly4 F).eval x := by
    rw [mu_add_Q4_eq]
    exact mul_nonneg (ofNat_nonneg 2) (sq_nonneg _)
  have h1 : -((muPoly : Poly4 F).eval x) ≤ (Q4Poly : Poly4 F).eval x := by
    have h := add_le_add_left hlo (-((muPoly : Poly4 F).eval x))
    rw [add_zero, ← add_assoc, neg_add, zero_add] at h; exact h
  exact ⟨h1, (sub_nonneg_iff _ _).mp hup⟩

def IsSnakePoly4 (F : Type) [LinearOrderedField F] (mu P : Poly4 F) : Prop :=
  (∀ (x : F), InUnitInterval F x → AbsLe F (P.eval x) (mu.eval x)) ∧
  ∃ (t0 : F) (t1 : F) (t2 : F) (t3 : F) (t4 : F),
    t0 ≤ 1 ∧ t1 < t0 ∧ t2 < t1 ∧ t3 < t2 ∧ t4 < t3 ∧ -(1 : F) ≤ t4 ∧
    P.eval t0 = mu.eval t0 ∧
    P.eval t1 = -(mu.eval t1) ∧
    P.eval t2 = mu.eval t2 ∧
    P.eval t3 = -(mu.eval t3) ∧
    P.eval t4 = mu.eval t4

def IsSnakePoly4UpToSign (F : Type) [LinearOrderedField F] (mu P : Poly4 F) : Prop :=
  IsSnakePoly4 F mu P ∨ IsSnakePoly4 F mu (Poly4.neg P)

theorem Q4_isSnakePoly {F : Type} [LinearOrderedField F] :
    IsSnakePoly4 F (muPoly : Poly4 F) (Q4Poly : Poly4 F) := by
  refine ⟨fun x hx => Q4_dominated x hx, ?_⟩
  let t1 : F := ofNat 7 * LinearOrderedField.inv (ofNat 10)
  have h10 : (0 : F) < ofNat 10 := ofNat_pos (by omega)
  have ht1_pos : 0 < t1 := mul_pos (ofNat_pos (by omega)) (inv_pos h10)
  have ht1_lt1 : t1 < 1 := by
    have h7_10 : (ofNat 7 : F) < ofNat 10 := ofNat_lt_ofNat (by omega)
    calc t1 = ofNat 7 * LinearOrderedField.inv (ofNat 10) := rfl
      _ < ofNat 10 * LinearOrderedField.inv (ofNat 10) := mul_lt_mul_of_pos_right h7_10 (inv_pos h10)
      _ = 1 := mul_inv_cancel (ne_of_gt h10)
  have ht3_pos : -t1 < 0 := neg_lt_zero_of_pos ht1_pos
  have ht3_gt : -(1 : F) < -t1 := neg_lt_neg ht1_lt1
  have hsub0 : ∀ (x : F), (x * x) * (1 - x * x) = 0 → (Q4Poly : Poly4 F).eval x = (muPoly : Poly4 F).eval x := by
    intro x hx
    have h := mu_sub_Q4_eq (R := F) x
    rw [hx, mul_zero] at h
    exact ((sub_eq_zero_iff _ _).mp h).symm
  have ht1_sq : ofNat 100 * (t1 * t1) - ofNat 49 = 0 := by
    have h100 : (ofNat 100 : F) = ofNat 10 * ofNat 10 := ofNat_mul_eq 100 10 10 rfl
    have h49 : (ofNat 49 : F) = ofNat 7 * ofNat 7 := ofNat_mul_eq 49 7 7 rfl
    dsimp only [t1]
    rw [mul_mul_mul_comm (ofNat 7) (LinearOrderedField.inv (ofNat 10)),
        mul_left_comm (ofNat 100) (ofNat 7 * ofNat 7),
        h100, mul_mul_mul_comm (ofNat 10) (ofNat 10) (LinearOrderedField.inv (ofNat 10)),
        mul_inv_cancel (ne_of_gt h10), one_mul, mul_one, ← h49, sub_self]
  have hadd0 : ∀ (x : F), ofNat 100 * (x * x) - ofNat 49 = 0 →
      (Q4Poly : Poly4 F).eval x = -((muPoly : Poly4 F).eval x) := by
    intro x hx
    have h := mu_add_Q4_eq (R := F) x
    rw [hx, mul_zero, mul_zero] at h
    exact (eq_neg_of_add_eq_zero (by rw [add_comm]; exact h))
  refine ⟨1, t1, 0, -t1, -1, le_refl 1, ht1_lt1, ht1_pos, ht3_pos, ht3_gt, le_refl (-1), ?_, ?_, ?_, ?_, ?_⟩
  · exact hsub0 1 (by rw [one_mul, sub_self, mul_zero])
  · exact hadd0 t1 ht1_sq
  · exact hsub0 0 (by rw [zero_mul, zero_mul])
  · exact hadd0 (-t1) (by rw [sq_neg]; exact ht1_sq)
  · exact hsub0 (-1) (by rw [sq_neg, one_mul, sub_self, mul_zero])

-- ============================================================================
-- 5. Uniqueness of Degree-4 Snake Polynomial & Refutation of Conjecture (G.N.)
-- ============================================================================

private theorem add_two_mul_self {R : Type} [Ring R] (a : R) :
    a + ofNat 2 * a = ofNat 3 * a := by
  rw [add_comm, ofNat_succ 2, add_mul, one_mul]

private theorem two_mul_add_one {R : Type} [Ring R] (a : R) :
    ofNat 2 * a + a = ofNat 3 * a := by
  rw [ofNat_succ 2, add_mul, one_mul]

private theorem three_mul_add_one {R : Type} [Ring R] (a : R) :
    ofNat 3 * a + a = ofNat 4 * a := by
  rw [ofNat_succ 3, add_mul, one_mul]

private theorem three_mul_add_three_mul {R : Type} [Ring R] (a : R) :
    ofNat 3 * a + ofNat 3 * a = ofNat 6 * a := by
  rw [← add_mul, ← ofNat_add_eq 6 3 3 rfl]

private theorem add_sub_right_comm {R : Type} [Ring R] (a b c : R) : (a + b) - c = (a - c) + b := by
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]

private theorem sub_sub_sub_cancel {R : Type} [Ring R] (x t a : R) :
    (x - t) - (a - t) = x - a := by
  rw [sub_eq_add_neg, neg_sub, sub_add_sub_cancel]

private theorem sub_add_sub_eq_sub {R : Type} [Ring R] (a b c : R) :
    (a - b) - (a - c) = c - b := by
  rw [sub_eq_add_neg, neg_sub, add_comm (a - b) (c - a), sub_add_sub_cancel]

private theorem mul_linear_factors {R : Type} [Ring R] (a b x : R) :
    (x - a) * (x - b) = a * b + (-(a + b)) * x + 1 * (x * x) := by
  have hp : Poly4.mul2 (-a) 1 0 (-b) 1 0 = ⟨a * b, -(a + b), 1, 0, 0⟩ := by
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [Poly4.mul2]; rw [neg_mul, mul_neg, neg_neg]
    · dsimp only [Poly4.mul2]; rw [one_mul, mul_one, ← neg_add_distrib, add_comm b a]
    · dsimp only [Poly4.mul2]
      have z1 : (0 : R) * (-b) = 0 := zero_mul _
      have z2 : (-a) * 0 = 0 := mul_zero _
      rw [z1, one_mul, z2, zero_add, add_zero]
    · dsimp only [Poly4.mul2]
      have z1 : (0 : R) * 1 = 0 := zero_mul _
      have z2 : (1 : R) * 0 = 0 := mul_zero _
      rw [z1, z2, add_zero]
    · dsimp only [Poly4.mul2]; exact zero_mul 0
  have za1 : -a + 1 * x + 0 * (x * x) = x - a := by
    rw [zero_mul, add_zero, one_mul, add_comm (-a) x, ← sub_eq_add_neg]
  have za2 : -b + 1 * x + 0 * (x * x) = x - b := by
    rw [zero_mul, add_zero, one_mul, add_comm (-b) x, ← sub_eq_add_neg]
  calc (x - a) * (x - b)
      = (-a + 1 * x + 0 * (x * x)) * (-b + 1 * x + 0 * (x * x)) := by rw [za1, za2]
    _ = (Poly4.mul2 (-a) 1 0 (-b) 1 0).eval x := (poly4_eval_mul2 (-a) 1 0 (-b) 1 0 x).symm
    _ = a * b + (-(a + b)) * x + 1 * (x * x) := by rw [hp, quadPoly_eval]

private theorem absLe_mono {F : Type} [LinearOrderedField F] {x a b : F}
    (hx : AbsLe F x a) (hab : a ≤ b) : AbsLe F x b :=
  ⟨le_trans (neg_le_neg hab) hx.1, le_trans hx.2 hab⟩

private theorem absLt_one_of_neg {F : Type} [LinearOrderedField F] {x : F}
    (h : AbsLt F (-x) 1) : AbsLt F x 1 := by
  have h1 := neg_lt_neg h.2
  have h2 := neg_lt_neg h.1
  rw [neg_neg] at h1
  rw [neg_neg x, neg_neg (1 : F)] at h2
  exact ⟨h1, h2⟩

private theorem absLt_one_of_nonneg_lt {F : Type} [LinearOrderedField F] {x : F}
    (h0 : 0 ≤ x) (h1 : x < 1) : AbsLt F x 1 :=
  ⟨lt_of_lt_of_le (neg_lt_zero_of_pos zero_lt_one) h0, h1⟩

private theorem mul_lt_one_of_nonneg {F : Type} [LinearOrderedField F] {u v : F}
    (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : u * v < 1 := by
  rcases (le_iff_lt_or_eq 0 v).mp hv0 with hvp | hvz
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hu1 hvp) (by rw [one_mul]; exact hv1)
  · rw [← hvz, mul_zero]; exact zero_lt_one

private theorem absLt_one_mul {F : Type} [LinearOrderedField F] {u v : F}
    (hu : AbsLt F u 1) (hv : AbsLe F v 1) : AbsLt F (u * v) 1 := by
  rcases le_total (0 : F) u with hu0 | hu0
  · rcases le_total (0 : F) v with hv0 | hv0
    · exact absLt_one_of_nonneg_lt (mul_nonneg hu0 hv0) (mul_lt_one_of_nonneg hu.2 hv0 hv.2)
    · apply absLt_one_of_neg
      rw [← mul_neg]
      exact absLt_one_of_nonneg_lt (mul_nonneg hu0 (neg_nonneg_of_nonpos hv0))
        (mul_lt_one_of_nonneg hu.2 (neg_nonneg_of_nonpos hv0) (absLe_neg hv).2)
  · have hnu1 : -u < 1 := by
      have h1 := neg_lt_neg hu.1
      rw [neg_neg] at h1
      exact h1
    rcases le_total (0 : F) v with hv0 | hv0
    · apply absLt_one_of_neg
      rw [← neg_mul]
      exact absLt_one_of_nonneg_lt (mul_nonneg (neg_nonneg_of_nonpos hu0) hv0)
        (mul_lt_one_of_nonneg hnu1 hv0 hv.2)
    · have huv : (-u) * (-v) = u * v := by rw [neg_mul, mul_neg, neg_neg]
      rw [← huv]
      exact absLt_one_of_nonneg_lt
        (mul_nonneg (neg_nonneg_of_nonpos hu0) (neg_nonneg_of_nonpos hv0))
        (mul_lt_one_of_nonneg hnu1 (neg_nonneg_of_nonpos hv0) (absLe_neg hv).2)

private theorem half_pos {F : Type} [LinearOrderedField F] :
    (0 : F) < LinearOrderedField.inv (ofNat 2) :=
  inv_pos (ofNat_pos (by omega))

private theorem sub_half_eq_half {F : Type} [LinearOrderedField F] (c : F) :
    c - c * LinearOrderedField.inv (ofNat 2) = c * LinearOrderedField.inv (ofNat 2) := by
  have h2 : c * LinearOrderedField.inv (ofNat 2) + c * LinearOrderedField.inv (ofNat 2) = c := by
    rw [← two_mul, mul_comm (ofNat 2), mul_assoc, inv_mul_cancel (ofNat_ne_zero (by omega)), mul_one]
  calc c - c * LinearOrderedField.inv (ofNat 2)
      = (c * LinearOrderedField.inv (ofNat 2) + c * LinearOrderedField.inv (ofNat 2)) -
          c * LinearOrderedField.inv (ofNat 2) := by rw [h2]
    _ = c * LinearOrderedField.inv (ofNat 2) := add_sub_cancel _ _

private theorem midpoint_strict {F : Type} [LinearOrderedField F] {a b : F} (h : a < b) :
    a < (a + b) * LinearOrderedField.inv (ofNat 2) ∧
    (a + b) * LinearOrderedField.inv (ofNat 2) < b := by
  have h2 : (0 : F) < LinearOrderedField.inv (ofNat 2) := half_pos
  have ha : ofNat 2 * a = a + a := two_mul a
  have hb : ofNat 2 * b = b + b := two_mul b
  have h1 : ofNat 2 * a < a + b := by rw [ha]; exact add_lt_add_left h a
  have h3 : a + b < ofNat 2 * b := by rw [hb]; exact add_lt_add_right h b
  have m1 := mul_lt_mul_of_pos_right h1 h2
  have m2 := mul_lt_mul_of_pos_right h3 h2
  have ca : (ofNat 2 * a) * LinearOrderedField.inv (ofNat 2) = a := by
    rw [mul_comm (ofNat 2) a, mul_assoc, mul_inv_cancel (ofNat_ne_zero (by omega)), mul_one]
  have cb : (ofNat 2 * b) * LinearOrderedField.inv (ofNat 2) = b := by
    rw [mul_comm (ofNat 2) b, mul_assoc, mul_inv_cancel (ofNat_ne_zero (by omega)), mul_one]
  rw [ca] at m1; rw [cb] at m2; exact ⟨m1, m2⟩

private theorem one_inUnitInterval {F : Type} [LinearOrderedField F] : InUnitInterval F 1 :=
  ⟨le_of_lt (lt_trans (neg_lt_zero_of_pos zero_lt_one) zero_lt_one), le_refl 1⟩

private theorem neg_one_inUnitInterval {F : Type} [LinearOrderedField F] :
    InUnitInterval F (-(1 : F)) :=
  ⟨le_refl (-(1 : F)), le_of_lt (lt_trans (neg_lt_zero_of_pos zero_lt_one) zero_lt_one)⟩

private theorem inUnitInterval_of_inOpenUnitInterval {F : Type} [LinearOrderedField F] {x : F}
    (h : InOpenUnitInterval F x) : InUnitInterval F x :=
  ⟨le_of_lt h.1, le_of_lt h.2⟩

def shift4Poly {R : Type} [Ring R] (f : Poly4 R) (τ : R) : Poly4 R :=
  ⟨f.eval τ,
   f.c1 + ofNat 2 * f.c2 * τ + ofNat 3 * f.c3 * (τ * τ) + ofNat 4 * f.c4 * (τ * τ * τ),
   f.c2 + ofNat 3 * f.c3 * τ + ofNat 6 * f.c4 * (τ * τ),
   f.c3 + ofNat 4 * f.c4 * τ,
   f.c4⟩

theorem shift4_eval_add {R : Type} [Ring R] (f : Poly4 R) (τ h : R) :
    f.eval (τ + h) = (shift4Poly f τ).eval h := by
  let p0 : Poly4 R := ⟨1, 0, 0, 0, 0⟩
  let p1 : Poly4 R := ⟨τ, 1, 0, 0, 0⟩
  let p2 : Poly4 R := ⟨τ * τ, ofNat 2 * τ, 1, 0, 0⟩
  let p3 : Poly4 R := ⟨τ * τ * τ, ofNat 3 * (τ * τ), ofNat 3 * τ, 1, 0⟩
  let p4 : Poly4 R := ⟨τ * τ * τ * τ, ofNat 4 * (τ * τ * τ), ofNat 6 * (τ * τ), ofNat 4 * τ, 1⟩
  have e0 : (1 : R) = p0.eval h := (constPoly_eval 1 h).symm
  have e1 : τ + h = p1.eval h := by
    dsimp only [p1]; rw [quadPoly_eval, zero_mul, add_zero, one_mul]
  have hp2 : p2 = Poly4.mul2 τ 1 0 τ 1 0 := by
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [p2, Poly4.mul2]
    · dsimp only [p2, Poly4.mul2]; rw [one_mul, mul_one, two_mul]
    · dsimp only [p2, Poly4.mul2]; rw [zero_mul, zero_add, one_mul, mul_zero, add_zero]
    · dsimp only [p2, Poly4.mul2]; rw [zero_mul, mul_zero, add_zero]
    · dsimp only [p2, Poly4.mul2]; rw [zero_mul]
  have e2 : (τ + h) * (τ + h) = p2.eval h := by
    rw [hp2, poly4_eval_mul2, zero_mul, add_zero, one_mul]
  have hp3 : p3 = Poly4.add (Poly4.smul τ p2) (Poly4.mulX p2) := by
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [p3, p2, Poly4.add, Poly4.smul, Poly4.mulX]; rw [add_zero, mul_assoc]
    · dsimp only [p3, p2, Poly4.add, Poly4.smul, Poly4.mulX]; rw [mul_left_comm τ (ofNat 2) τ, two_mul_add_one]
    · dsimp only [p3, p2, Poly4.add, Poly4.smul, Poly4.mulX]; rw [mul_one, add_two_mul_self]
    · dsimp only [p3, p2, Poly4.add, Poly4.smul, Poly4.mulX]; rw [mul_zero, zero_add]
    · dsimp only [p3, p2, Poly4.add, Poly4.smul, Poly4.mulX]; rw [mul_zero, add_zero]
  have hp2c4 : p2.c4 = 0 := rfl
  have e3 : (τ + h) * (τ + h) * (τ + h) = p3.eval h := by
    calc (τ + h) * (τ + h) * (τ + h)
        = p2.eval h * (τ + h) := by rw [e2]
      _ = (τ + h) * p2.eval h := mul_comm _ _
      _ = τ * p2.eval h + h * p2.eval h := add_mul τ h (p2.eval h)
      _ = p3.eval h := by rw [hp3, poly4_eval_add, poly4_eval_smul, poly4_eval_mulX p2 hp2c4]
  have hp4 : p4 = Poly4.add (Poly4.smul τ p3) (Poly4.mulX p3) := by
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [p4, p3, Poly4.add, Poly4.smul, Poly4.mulX]; rw [add_zero, mul_comm τ (τ * τ * τ)]
    · dsimp only [p4, p3, Poly4.add, Poly4.smul, Poly4.mulX]
      rw [mul_left_comm τ (ofNat 3) (τ * τ), ← mul_assoc τ τ τ, three_mul_add_one]
    · dsimp only [p4, p3, Poly4.add, Poly4.smul, Poly4.mulX]
      rw [mul_left_comm τ (ofNat 3) τ, three_mul_add_three_mul]
    · dsimp only [p4, p3, Poly4.add, Poly4.smul, Poly4.mulX]
      rw [mul_one, add_comm τ (ofNat 3 * τ), three_mul_add_one]
    · dsimp only [p4, p3, Poly4.add, Poly4.smul, Poly4.mulX]; rw [mul_zero, zero_add]
  have hp3c4 : p3.c4 = 0 := rfl
  have e4 : (τ + h) * (τ + h) * (τ + h) * (τ + h) = p4.eval h := by
    calc (τ + h) * (τ + h) * (τ + h) * (τ + h)
        = p3.eval h * (τ + h) := by rw [e3]
      _ = (τ + h) * p3.eval h := mul_comm _ _
      _ = τ * p3.eval h + h * p3.eval h := add_mul τ h (p3.eval h)
      _ = p4.eval h := by rw [hp4, poly4_eval_add, poly4_eval_smul, poly4_eval_mulX p3 hp3c4]
  let S : Poly4 R :=
    Poly4.add
      (Poly4.add
        (Poly4.add
          (Poly4.add (Poly4.smul f.c0 p0) (Poly4.smul f.c1 p1))
          (Poly4.smul f.c2 p2))
        (Poly4.smul f.c3 p3))
      (Poly4.smul f.c4 p4)
  have hS : shift4Poly f τ = S := by
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [shift4Poly, S, Poly4.add, Poly4.smul, p0, p1, p2, p3, p4, Poly4.eval]; rw [mul_one]
    · dsimp only [shift4Poly, S, Poly4.add, Poly4.smul, p0, p1, p2, p3, p4]
      rw [mul_zero, zero_add, mul_one,
          mul_left_comm f.c2 (ofNat 2) τ, ← mul_assoc (ofNat 2) f.c2 τ,
          mul_left_comm f.c3 (ofNat 3) (τ * τ), ← mul_assoc (ofNat 3) f.c3 (τ * τ),
          mul_left_comm f.c4 (ofNat 4) (τ * τ * τ), ← mul_assoc (ofNat 4) f.c4 (τ * τ * τ)]
    · dsimp only [shift4Poly, S, Poly4.add, Poly4.smul, p0, p1, p2, p3, p4]
      have m1 : f.c0 * 0 = 0 := mul_zero _
      have m2 : f.c1 * 0 = 0 := mul_zero _
      rw [m1, m2, add_zero, zero_add, mul_one,
          mul_left_comm f.c3 (ofNat 3) τ, ← mul_assoc (ofNat 3) f.c3 τ,
          mul_left_comm f.c4 (ofNat 6) (τ * τ), ← mul_assoc (ofNat 6) f.c4 (τ * τ)]
    · dsimp only [shift4Poly, S, Poly4.add, Poly4.smul, p0, p1, p2, p3, p4]
      have m1 : f.c0 * 0 = 0 := mul_zero _
      have m2 : f.c1 * 0 = 0 := mul_zero _
      have m3 : f.c2 * 0 = 0 := mul_zero _
      rw [m1, m2, m3, add_zero, zero_add, zero_add, mul_one,
          mul_left_comm f.c4 (ofNat 4) τ, ← mul_assoc (ofNat 4) f.c4 τ]
    · dsimp only [shift4Poly, S, Poly4.add, Poly4.smul, p0, p1, p2, p3, p4]
      have m1 : f.c0 * 0 = 0 := mul_zero _
      have m2 : f.c1 * 0 = 0 := mul_zero _
      have m3 : f.c2 * 0 = 0 := mul_zero _
      have m4 : f.c3 * 0 = 0 := mul_zero _
      rw [m1, m2, m3, m4, add_zero, add_zero, add_zero, zero_add, mul_one]
  have hlhs : f.eval (τ + h) =
      f.c0 * p0.eval h + f.c1 * p1.eval h + f.c2 * p2.eval h +
        f.c3 * p3.eval h + f.c4 * p4.eval h := by
    calc f.eval (τ + h)
        = f.c0 + f.c1 * (τ + h) + f.c2 * ((τ + h) * (τ + h)) +
            f.c3 * ((τ + h) * (τ + h) * (τ + h)) +
            f.c4 * ((τ + h) * (τ + h) * (τ + h) * (τ + h)) := rfl
      _ = f.c0 * 1 + f.c1 * (τ + h) + f.c2 * ((τ + h) * (τ + h)) +
            f.c3 * ((τ + h) * (τ + h) * (τ + h)) +
            f.c4 * ((τ + h) * (τ + h) * (τ + h) * (τ + h)) := by rw [mul_one f.c0]
      _ = f.c0 * p0.eval h + f.c1 * p1.eval h + f.c2 * p2.eval h +
            f.c3 * p3.eval h + f.c4 * p4.eval h := by rw [e4, e3, e2, e1, e0]
  have hrhs : S.eval h =
      f.c0 * p0.eval h + f.c1 * p1.eval h + f.c2 * p2.eval h +
        f.c3 * p3.eval h + f.c4 * p4.eval h := by
    dsimp only [S]
    rw [poly4_eval_add, poly4_eval_add, poly4_eval_add, poly4_eval_add,
        poly4_eval_smul, poly4_eval_smul, poly4_eval_smul, poly4_eval_smul, poly4_eval_smul]
  rw [hlhs, ← hrhs, ← hS]

theorem shift4_eval {R : Type} [Ring R] (f : Poly4 R) (τ x : R) :
    f.eval x = (shift4Poly f τ).eval (x - τ) := by
  have hx : τ + (x - τ) = x := by rw [add_comm, sub_add_cancel]
  calc f.eval x = f.eval (τ + (x - τ)) := by rw [hx]
    _ = (shift4Poly f τ).eval (x - τ) := shift4_eval_add f τ (x - τ)

private theorem horner4 {R : Type} [Ring R] (c1 c2 c3 c4 h : R) :
    c1 * h + c2 * (h * h) + c3 * (h * h * h) + c4 * (h * h * h * h) =
      h * (c1 + h * (c2 + h * (c3 + c4 * h))) := by
  have a4 : c3 * (h * h * h) + c4 * (h * h * h * h) = (h * h * h) * (c3 + c4 * h) := by
    rw [mul_add, mul_comm (h * h * h) c3, mul_left_comm (h * h * h) c4 h]
  have a3 : c2 * (h * h) + (h * h * h) * (c3 + c4 * h) = (h * h) * (c2 + h * (c3 + c4 * h)) := by
    rw [mul_add (h * h) c2 (h * (c3 + c4 * h)), mul_comm (h * h) c2, ← mul_assoc (h * h) h (c3 + c4 * h)]
  have a2 : c1 * h + (h * h) * (c2 + h * (c3 + c4 * h)) = h * (c1 + h * (c2 + h * (c3 + c4 * h))) := by
    rw [mul_add h c1 (h * (c2 + h * (c3 + c4 * h))), mul_comm h c1, ← mul_assoc h h (c2 + h * (c3 + c4 * h))]
  rw [add_assoc (c1 * h + c2 * (h * h)), a4, add_assoc (c1 * h), a3, a2]

private theorem horner2_mul_sq {R : Type} [Ring R] (c2 c3 c4 h : R) :
    c2 * (h * h) + c3 * (h * h * h) + c4 * (h * h * h * h) =
      (h * h) * (c2 + c3 * h + c4 * (h * h)) := by
  have t3 : c3 * (h * h * h) = (h * h) * (c3 * h) :=
    (mul_left_comm (h * h) c3 h).symm
  have t4 : c4 * (h * h * h * h) = (h * h) * (c4 * (h * h)) := by
    rw [mul_assoc (h * h) h h]
    exact (mul_left_comm (h * h) c4 (h * h)).symm
  rw [t3, t4, mul_comm c2 (h * h), ← mul_add (h * h), ← mul_add (h * h)]

private theorem quartic_tail_small {F : Type} [LinearOrderedField F]
    (τ a b c eps : F) (hτ : InOpenUnitInterval F τ) (heps : 0 < eps) :
    ∃ (delta : F), 0 < delta ∧ delta ≤ 1 ∧ -(1 : F) ≤ τ - delta ∧ τ + delta ≤ 1 ∧
      ∀ (h : F), AbsLe F h delta → AbsLe F (h * (a + h * (b + c * h))) eps := by
  rcases exists_abs a with ⟨Ma, ha0, ha⟩
  rcases exists_abs b with ⟨Mb, hb0, hb⟩
  rcases exists_abs c with ⟨Mc, hc0, hc⟩
  let M : F := Ma + Mb + Mc + 1
  have hM : 0 < M := by
    have hnn : 0 ≤ Ma + Mb + Mc := add_nonneg (add_nonneg ha0 hb0) hc0
    have h1 : (0 : F) + 1 ≤ Ma + Mb + Mc + 1 := add_le_add_right hnn 1
    rw [zero_add] at h1
    exact lt_of_lt_of_le zero_lt_one h1
  have htop : 0 < 1 - τ := (sub_pos_iff τ 1).mpr hτ.2
  have hbot : 0 < τ + 1 := by
    have h1 : -(1 : F) + 1 < τ + 1 := add_lt_add_right hτ.1 1
    rw [neg_add] at h1
    exact h1
  have hepsM : 0 < eps * LinearOrderedField.inv M := mul_pos heps (inv_pos hM)
  rcases exists_pos_le_two (zero_lt_one (F := F)) htop with ⟨d1, hd1_pos, hd1_1, hd1_top⟩
  rcases exists_pos_le_two hd1_pos hbot with ⟨d2, hd2_pos, hd2_d1, hd2_bot⟩
  rcases exists_pos_le_two hd2_pos hepsM with ⟨delta, hdel_pos, hdel_d2, hdel_eps⟩
  have hdel_1 : delta ≤ 1 := le_trans hdel_d2 (le_trans hd2_d1 hd1_1)
  have hdel_top : τ + delta ≤ 1 := by
    have h1 : τ + delta ≤ τ + (1 - τ) := add_le_add_left (le_trans hdel_d2 (le_trans hd2_d1 hd1_top)) τ
    rw [add_comm τ (1 - τ), sub_add_cancel] at h1
    exact h1
  have hdel_bot : -(1 : F) ≤ τ - delta := by
    have h1 : delta ≤ τ + 1 := le_trans hdel_d2 hd2_bot
    have h2 : τ + -(τ + 1) ≤ τ + -delta := add_le_add_left (neg_le_neg h1) τ
    have h3 : τ + -(τ + 1) = -1 := by
      rw [neg_add_distrib, ← add_assoc, add_neg, zero_add]
    rw [h3, ← sub_eq_add_neg] at h2
    exact h2
  refine ⟨delta, hdel_pos, hdel_1, hdel_bot, hdel_top, fun h hh => ?_⟩
  have hh1 : AbsLe F h 1 := absLe_mono hh hdel_1
  have hch : AbsLe F (c * h) Mc := by
    have h1 := absLe_mul hc hh1
    rw [mul_one] at h1
    exact h1
  have hbch : AbsLe F (b + c * h) (Mb + Mc) := absLe_add hb hch
  have hhbch : AbsLe F (h * (b + c * h)) (Mb + Mc) := by
    have h1 := absLe_mul hh1 hbch
    rw [one_mul] at h1
    exact h1
  have hall : AbsLe F (a + h * (b + c * h)) M := by
    have h1 := absLe_add ha hhbch
    have hle : Ma + (Mb + Mc) ≤ M := by
      dsimp only [M]
      rw [← add_assoc Ma Mb Mc]
      have h0 : (Ma + Mb + Mc) + 0 ≤ (Ma + Mb + Mc) + 1 :=
        add_le_add_left (le_of_lt zero_lt_one) (Ma + Mb + Mc)
      rw [add_zero] at h0
      exact h0
    exact absLe_mono h1 hle
  have hprod : AbsLe F (h * (a + h * (b + c * h))) (delta * M) := absLe_mul hh hall
  have hdm : delta * M ≤ eps := by
    have h1 := mul_le_mul_of_nonneg_right hdel_eps (le_of_lt hM)
    rw [mul_assoc, inv_mul_cancel (ne_of_gt hM), mul_one] at h1
    exact h1
  exact absLe_mono hprod hdm

theorem quartic_interior_double_zero {F : Type} [LinearOrderedField F]
    (f : Poly4 F) (τ : F) (hτ : InOpenUnitInterval F τ)
    (hnn : ∀ (x : F), InUnitInterval F x → 0 ≤ f.eval x)
    (h0 : f.eval τ = 0) :
    (shift4Poly f τ).c1 = 0 ∧ 0 ≤ (shift4Poly f τ).c2 := by
  let g : Poly4 F := shift4Poly f τ
  have hg0 : g.c0 = 0 := h0
  have heval_h : ∀ (h : F), f.eval (τ + h) = h * (g.c1 + h * (g.c2 + h * (g.c3 + g.c4 * h))) := fun h => by
    rw [shift4_eval_add]
    dsimp only [g]
    unfold Poly4.eval
    rw [hg0, zero_add]
    exact horner4 g.c1 g.c2 g.c3 g.c4 h
  have hc1 : g.c1 = 0 := by
    rcases lt_total (0 : F) g.c1 with hc1p | hc1z | hc1n
    · have heps : 0 < g.c1 * LinearOrderedField.inv (ofNat 2) := mul_pos hc1p half_pos
      rcases quartic_tail_small τ g.c2 g.c3 g.c4 (g.c1 * LinearOrderedField.inv (ofNat 2)) hτ heps with
        ⟨delta, hdel_pos, _, hdel_bot, _, hbnd⟩
      have h_abs : AbsLe F (-delta) delta :=
        absLe_neg ⟨le_trans (neg_nonpos_of_nonneg (le_of_lt hdel_pos)) (le_of_lt hdel_pos), le_refl delta⟩
      have h_int : InUnitInterval F (τ + (-delta)) := by
        have hlo : -(1 : F) ≤ τ + (-delta) := by rw [← sub_eq_add_neg]; exact hdel_bot
        have hhi : τ + (-delta) ≤ 1 := by
          have h1 : τ + (-delta) < τ + 0 := add_lt_add_left (neg_lt_zero_of_pos hdel_pos) τ
          rw [add_zero] at h1
          exact le_of_lt (lt_trans h1 hτ.2)
        exact ⟨hlo, hhi⟩
      have htail := hbnd (-delta) h_abs
      have hsum_pos : 0 < g.c1 + (-delta) * (g.c2 + (-delta) * (g.c3 + g.c4 * (-delta))) := by
        have h1 : g.c1 + -(g.c1 * LinearOrderedField.inv (ofNat 2)) ≤
            g.c1 + (-delta) * (g.c2 + (-delta) * (g.c3 + g.c4 * (-delta))) :=
          add_le_add_left htail.1 g.c1
        rw [← sub_eq_add_neg, sub_half_eq_half] at h1
        exact lt_of_lt_of_le heps h1
      have hneg_ev : f.eval (τ + (-delta)) < 0 := by
        rw [heval_h (-delta), neg_mul]
        exact neg_lt_zero_of_pos (mul_pos hdel_pos hsum_pos)
      exact absurd (hnn (τ + (-delta)) h_int) (not_le_of_lt hneg_ev)
    · exact hc1z.symm
    · let c : F := -g.c1
      have hc_pos : 0 < c := neg_pos_of_neg hc1n
      have heps : 0 < c * LinearOrderedField.inv (ofNat 2) := mul_pos hc_pos half_pos
      rcases quartic_tail_small τ g.c2 g.c3 g.c4 (c * LinearOrderedField.inv (ofNat 2)) hτ heps with
        ⟨delta, hdel_pos, _, _, hdel_top, hbnd⟩
      have h_abs : AbsLe F delta delta :=
        ⟨le_trans (neg_nonpos_of_nonneg (le_of_lt hdel_pos)) (le_of_lt hdel_pos), le_refl delta⟩
      have h_int : InUnitInterval F (τ + delta) := by
        have hlo : -(1 : F) ≤ τ + delta := by
          have h1 : τ + 0 < τ + delta := add_lt_add_left hdel_pos τ
          rw [add_zero] at h1
          exact le_of_lt (lt_trans hτ.1 h1)
        exact ⟨hlo, hdel_top⟩
      have htail := hbnd delta h_abs
      have hsum_neg : g.c1 + delta * (g.c2 + delta * (g.c3 + g.c4 * delta)) < 0 := by
        have h1 : g.c1 + delta * (g.c2 + delta * (g.c3 + g.c4 * delta)) ≤
            g.c1 + c * LinearOrderedField.inv (ofNat 2) := add_le_add_left htail.2 g.c1
        have h2 : g.c1 + c * LinearOrderedField.inv (ofNat 2) = -(c * LinearOrderedField.inv (ofNat 2)) := by
          have hgc : g.c1 = -c := (neg_neg g.c1).symm
          calc g.c1 + c * LinearOrderedField.inv (ofNat 2)
              = -c + c * LinearOrderedField.inv (ofNat 2) := by rw [hgc]
            _ = -(c - c * LinearOrderedField.inv (ofNat 2)) := by
                rw [sub_eq_add_neg, neg_add_distrib, neg_neg (c * LinearOrderedField.inv (ofNat 2))]
            _ = -(c * LinearOrderedField.inv (ofNat 2)) := by rw [sub_half_eq_half c]
        rw [h2] at h1
        exact lt_of_le_of_lt h1 (neg_lt_zero_of_pos heps)
      have hneg_ev : f.eval (τ + delta) < 0 := by
        rw [heval_h delta]
        exact mul_neg_of_pos_of_neg hdel_pos hsum_neg
      exact absurd (hnn (τ + delta) h_int) (not_le_of_lt hneg_ev)
  have hc2 : 0 ≤ g.c2 := by
    rcases lt_total (0 : F) g.c2 with hc2p | hc2z | hc2n
    · exact le_of_lt hc2p
    · rw [← hc2z]; exact le_refl 0
    · let c : F := -g.c2
      have hc_pos : 0 < c := neg_pos_of_neg hc2n
      have heps : 0 < c * LinearOrderedField.inv (ofNat 2) := mul_pos hc_pos half_pos
      rcases quartic_tail_small τ g.c3 g.c4 0 (c * LinearOrderedField.inv (ofNat 2)) hτ heps with
        ⟨delta, hdel_pos, _, _, hdel_top, hbnd⟩
      have h_abs : AbsLe F delta delta :=
        ⟨le_trans (neg_nonpos_of_nonneg (le_of_lt hdel_pos)) (le_of_lt hdel_pos), le_refl delta⟩
      have h_int : InUnitInterval F (τ + delta) := by
        have hlo : -(1 : F) ≤ τ + delta := by
          have h1 : τ + 0 < τ + delta := add_lt_add_left hdel_pos τ
          rw [add_zero] at h1
          exact le_of_lt (lt_trans hτ.1 h1)
        exact ⟨hlo, hdel_top⟩
      have htail := hbnd delta h_abs
      have hzm : (0 : F) * delta = 0 := zero_mul delta
      rw [hzm, add_zero, mul_comm delta g.c4] at htail
      have hsum_neg : g.c2 + g.c3 * delta + g.c4 * (delta * delta) < 0 := by
        have hsum_eq : g.c2 + g.c3 * delta + g.c4 * (delta * delta) =
            g.c2 + delta * (g.c3 + g.c4 * delta) := by
          rw [add_assoc g.c2, mul_add delta, mul_comm delta g.c3, mul_left_comm delta g.c4 delta]
        have h1 : g.c2 + delta * (g.c3 + g.c4 * delta) ≤
            g.c2 + c * LinearOrderedField.inv (ofNat 2) := add_le_add_left htail.2 g.c2
        have h2 : g.c2 + c * LinearOrderedField.inv (ofNat 2) = -(c * LinearOrderedField.inv (ofNat 2)) := by
          have hgc : g.c2 = -c := (neg_neg g.c2).symm
          calc g.c2 + c * LinearOrderedField.inv (ofNat 2)
              = -c + c * LinearOrderedField.inv (ofNat 2) := by rw [hgc]
            _ = -(c - c * LinearOrderedField.inv (ofNat 2)) := by
                rw [sub_eq_add_neg, neg_add_distrib, neg_neg (c * LinearOrderedField.inv (ofNat 2))]
            _ = -(c * LinearOrderedField.inv (ofNat 2)) := by rw [sub_half_eq_half c]
        rw [hsum_eq]; rw [h2] at h1
        exact lt_of_le_of_lt h1 (neg_lt_zero_of_pos heps)
      have hev_sq : f.eval (τ + delta) = (delta * delta) * (g.c2 + g.c3 * delta + g.c4 * (delta * delta)) := by
        rw [shift4_eval_add]
        dsimp only [g]
        unfold Poly4.eval
        rw [hg0, hc1, zero_mul, zero_add, zero_add]
        exact horner2_mul_sq g.c2 g.c3 g.c4 delta
      have hneg_ev : f.eval (τ + delta) < 0 := by
        rw [hev_sq]
        exact mul_neg_of_pos_of_neg (mul_pos hdel_pos hdel_pos) hsum_neg
      exact absurd (hnn (τ + delta) h_int) (not_le_of_lt hneg_ev)
  exact ⟨hc1, hc2⟩

private theorem shift4_factor_double {R : Type} [Ring R] (g : Poly4 R) (τ : R)
    (hc0 : (shift4Poly g τ).c0 = 0) (hc1 : (shift4Poly g τ).c1 = 0) (u : R) :
    (shift4Poly g τ).eval u = (u * u) * (⟨(shift4Poly g τ).c2, (shift4Poly g τ).c3, g.c4, 0, 0⟩ : Poly4 R).eval u := by
  let s := shift4Poly g τ
  have hs4 : s.c4 = g.c4 := rfl
  have hs : s.eval u = s.c2 * (u * u) + s.c3 * (u * u * u) + g.c4 * (u * u * u * u) := by
    dsimp only [s]; unfold Poly4.eval
    rw [hc0, hc1, zero_mul, zero_add, zero_add, hs4]
  rw [hs, quadPoly_eval]
  exact horner2_mul_sq s.c2 s.c3 g.c4 u

theorem quartic_factor_two_double_zeros {F : Type} [LinearOrderedField F]
    (g : Poly4 F) (τ1 τ3 : F)
    (hτ1 : InOpenUnitInterval F τ1) (hτ3 : InOpenUnitInterval F τ3) (hne : τ1 ≠ τ3)
    (hnn : ∀ (x : F), InUnitInterval F x → 0 ≤ g.eval x)
    (hz1 : g.eval τ1 = 0) (hz3 : g.eval τ3 = 0) :
    ∀ (x : F), g.eval x = g.c4 * ((x - τ1) * (x - τ1)) * ((x - τ3) * (x - τ3)) := by
  have d1 := quartic_interior_double_zero g τ1 hτ1 hnn hz1
  have d3 := quartic_interior_double_zero g τ3 hτ3 hnn hz3
  let s1 := shift4Poly g τ1
  let s3 := shift4Poly g τ3
  have hs1_0 : s1.c0 = 0 := hz1
  have hs1_1 : s1.c1 = 0 := d1.1
  have hs3_0 : s3.c0 = 0 := hz3
  have hs3_1 : s3.c1 = 0 := d3.1
  let q1 : Poly4 F := ⟨s1.c2, s1.c3, g.c4, 0, 0⟩
  let h0 : F := τ3 - τ1
  have hh0 : h0 ≠ 0 := by
    intro hz; apply hne; exact ((sub_eq_zero_iff τ3 τ1).mp hz).symm
  have hsq0 : h0 * h0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hh0)
  let q2 : Poly4 F := shift4Poly q1 h0
  have hq2_2 : q2.c2 = g.c4 := by
    dsimp only [q2, shift4Poly, q1]
    have z1 : ofNat 3 * (0 : F) * h0 = 0 := by rw [mul_zero, zero_mul]
    have z2 : ofNat 6 * (0 : F) * (h0 * h0) = 0 := by rw [mul_zero, zero_mul]
    rw [z1, z2, add_zero, add_zero]
  have hq2_3 : q2.c3 = 0 := by
    dsimp only [q2, shift4Poly, q1]; rw [mul_zero, zero_mul, add_zero]
  have hq2_4 : q2.c4 = 0 := rfl
  have hs3_mul : ∀ (y : F),
      s3.eval y = (Poly4.mul2 (h0 * h0) (ofNat 2 * h0) 1 q2.c0 q2.c1 g.c4).eval y := fun y => by
    have hev1 : s3.eval y = g.eval (τ3 + y) := (shift4_eval_add g τ3 y).symm
    have hdiff : (τ3 + y) - τ1 = h0 + y := add_sub_right_comm τ3 y τ1
    have hev2 : g.eval (τ3 + y) = s1.eval (h0 + y) := by
      rw [shift4_eval g τ1 (τ3 + y), hdiff]
    have hev3 : s1.eval (h0 + y) = ((h0 + y) * (h0 + y)) * q1.eval (h0 + y) :=
      shift4_factor_double g τ1 hs1_0 hs1_1 (h0 + y)
    have hsq : (h0 + y) * (h0 + y) = h0 * h0 + (ofNat 2 * h0) * y + 1 * (y * y) := by
      rw [sq_add, mul_assoc (ofNat 2) h0 y, one_mul]
    have hq12 : q1.eval (h0 + y) = q2.c0 + q2.c1 * y + g.c4 * (y * y) := by
      rw [shift4_eval_add q1 h0 y]
      have hq2_ev : q2.eval y = q2.c0 + q2.c1 * y + q2.c2 * (y * y) := by
        unfold Poly4.eval
        rw [hq2_3, hq2_4, zero_mul, zero_mul, add_zero, add_zero]
      rw [hq2_ev, hq2_2]
    rw [hev1, hev2, hev3, hsq, hq12, poly4_eval_mul2]
  have hpoly_eq := poly4_coeff_eq_of_eval_eq s3 (Poly4.mul2 (h0 * h0) (ofNat 2 * h0) 1 q2.c0 q2.c1 g.c4) hs3_mul
  have hc0_eq : s3.c0 = (h0 * h0) * q2.c0 := by rw [hpoly_eq]; rfl
  have hc1_eq : s3.c1 = (ofNat 2 * h0) * q2.c0 + (h0 * h0) * q2.c1 := by rw [hpoly_eq]; rfl
  have hq2_0 : q2.c0 = 0 := by
    rw [hs3_0] at hc0_eq
    rcases mul_eq_zero hc0_eq.symm with hz | hz
    · exact absurd hz hsq0
    · exact hz
  have hq2_1 : q2.c1 = 0 := by
    rw [hs3_1, hq2_0, mul_zero, zero_add] at hc1_eq
    rcases mul_eq_zero hc1_eq.symm with hz | hz
    · exact absurd hz hsq0
    · exact hz
  intro x
  have hx_shift : h0 + (x - τ3) = x - τ1 := by
    dsimp only [h0]; rw [add_comm, sub_add_sub_cancel]
  have hq1_at : q1.eval (x - τ1) = g.c4 * ((x - τ3) * (x - τ3)) := by
    rw [← hx_shift, shift4_eval_add q1 h0 (x - τ3)]
    change q2.eval (x - τ3) = g.c4 * ((x - τ3) * (x - τ3))
    unfold Poly4.eval
    rw [hq2_0, hq2_1, hq2_2, hq2_3, hq2_4, zero_mul, zero_mul, zero_mul, zero_add, zero_add, add_zero, add_zero]
  calc g.eval x = s1.eval (x - τ1) := shift4_eval g τ1 x
    _ = ((x - τ1) * (x - τ1)) * q1.eval (x - τ1) := shift4_factor_double g τ1 hs1_0 hs1_1 (x - τ1)
    _ = ((x - τ1) * (x - τ1)) * (g.c4 * ((x - τ3) * (x - τ3))) := by rw [hq1_at]
    _ = g.c4 * ((x - τ1) * (x - τ1)) * ((x - τ3) * (x - τ3)) := by
        rw [mul_left_comm ((x - τ1) * (x - τ1)) g.c4 ((x - τ3) * (x - τ3)), ← mul_assoc]

theorem quartic_factor_double_and_two_zeros {F : Type} [LinearOrderedField F]
    (f : Poly4 F) (τ0 τ2 τ4 : F)
    (hτ2 : InOpenUnitInterval F τ2) (h20 : τ2 < τ0) (h42 : τ4 < τ2)
    (hnn : ∀ (x : F), InUnitInterval F x → 0 ≤ f.eval x)
    (hz0 : f.eval τ0 = 0) (hz2 : f.eval τ2 = 0) (hz4 : f.eval τ4 = 0) :
    ∀ (x : F), f.eval x = f.c4 * ((x - τ2) * (x - τ2)) * (x - τ0) * (x - τ4) := by
  have d2 := quartic_interior_double_zero f τ2 hτ2 hnn hz2
  let s2 := shift4Poly f τ2
  have hs2_0 : s2.c0 = 0 := hz2
  have hs2_1 : s2.c1 = 0 := d2.1
  let r2 : Poly4 F := ⟨s2.c2, s2.c3, f.c4, 0, 0⟩
  let u0 : F := τ0 - τ2
  let u4 : F := τ4 - τ2
  have hu0_pos : 0 < u0 := (sub_pos_iff τ2 τ0).mpr h20
  have hu4_lt : u4 < u0 := by
    have h40 : τ4 < τ0 := lt_trans h42 h20
    dsimp only [u4, u0]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_comm τ4 (-τ2), add_comm τ0 (-τ2)]
    exact add_lt_add_left h40 (-τ2)
  have hu4_neg : u4 < 0 := by
    have h1 := add_lt_add_right h42 (-τ2)
    rw [← sub_eq_add_neg, add_neg] at h1
    exact h1
  have hu4_ne : u4 ≠ 0 := ne_of_lt hu4_neg
  have hu_diff_ne : u0 - u4 ≠ 0 := ne_of_gt ((sub_pos_iff u4 u0).mpr hu4_lt)
  have hr2_0 : r2.eval u0 = 0 := by
    have hev : 0 = (u0 * u0) * r2.eval u0 := by
      calc (0 : F) = f.eval τ0 := hz0.symm
        _ = s2.eval u0 := shift4_eval f τ2 τ0
        _ = (u0 * u0) * r2.eval u0 := shift4_factor_double f τ2 hs2_0 hs2_1 u0
    rcases mul_eq_zero hev.symm with hsq | hz
    · exact absurd hsq (ne_of_gt (mul_pos hu0_pos hu0_pos))
    · exact hz
  have hr2_4 : r2.eval u4 = 0 := by
    have hev : 0 = (u4 * u4) * r2.eval u4 := by
      calc (0 : F) = f.eval τ4 := hz4.symm
        _ = s2.eval u4 := shift4_eval f τ2 τ4
        _ = (u4 * u4) * r2.eval u4 := shift4_factor_double f τ2 hs2_0 hs2_1 u4
    rcases mul_eq_zero hev.symm with hsq | hz
    · exact absurd hsq (ne_of_gt (sq_pos_of_ne_zero hu4_ne))
    · exact hz
  let rhsQuad : Poly4 F := Poly4.smul f.c4 (Poly4.mul2 (-u0) 1 0 (-u4) 1 0)
  have hrhs_eval : ∀ (u : F), rhsQuad.eval u = f.c4 * ((u - u0) * (u - u4)) := fun u => by
    dsimp only [rhsQuad]
    rw [poly4_eval_smul, poly4_eval_mul2]
    have za1 : -u0 + 1 * u + 0 * (u * u) = u - u0 := by
      rw [zero_mul, add_zero, one_mul, add_comm (-u0) u, ← sub_eq_add_neg]
    have za2 : -u4 + 1 * u + 0 * (u * u) = u - u4 := by
      rw [zero_mul, add_zero, one_mul, add_comm (-u4) u, ← sub_eq_add_neg]
    rw [za1, za2]
  let d : Poly4 F := Poly4.sub r2 rhsQuad
  have hd2 : d.c2 = 0 := by
    dsimp only [d, Poly4.sub, Poly4.add, Poly4.neg, r2, rhsQuad, Poly4.smul, Poly4.mul2]
    have z1 : (0 : F) * (-u4) = 0 := zero_mul _
    have z2 : (-u0) * 0 = 0 := mul_zero _
    rw [z1, one_mul, z2, zero_add, add_zero, mul_one, add_neg]
  have hd3 : d.c3 = 0 := by
    dsimp only [d, Poly4.sub, Poly4.add, Poly4.neg, r2, rhsQuad, Poly4.smul, Poly4.mul2]
    have z1 : (0 : F) * 1 = 0 := zero_mul _
    have z2 : (1 : F) * 0 = 0 := mul_zero _
    rw [z1, z2, add_zero, mul_zero, neg_zero, add_zero]
  have hd4 : d.c4 = 0 := by
    dsimp only [d, Poly4.sub, Poly4.add, Poly4.neg, r2, rhsQuad, Poly4.smul, Poly4.mul2]
    rw [zero_mul, mul_zero, neg_zero, add_zero]
  have hd_lin : ∀ (u : F), d.eval u = d.c0 + d.c1 * u := fun u => by
    unfold Poly4.eval; rw [hd2, hd3, hd4, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
  have hd_0 : d.c0 + d.c1 * u0 = 0 := by
    rw [← hd_lin u0]; dsimp only [d]
    rw [poly4_eval_sub, hr2_0, hrhs_eval, sub_self, zero_mul, mul_zero, sub_self]
  have hd_4 : d.c0 + d.c1 * u4 = 0 := by
    rw [← hd_lin u4]; dsimp only [d]
    rw [poly4_eval_sub, hr2_4, hrhs_eval, sub_self, mul_zero, mul_zero, sub_self]
  have hd1 : d.c1 = 0 := by
    have hsub : d.c1 * (u0 - u4) = 0 := by
      calc d.c1 * (u0 - u4) = (d.c0 + d.c1 * u0) - (d.c0 + d.c1 * u4) := by
            rw [mul_sub, add_sub_add_cancel_left]
        _ = 0 - 0 := by rw [hd_0, hd_4]
        _ = 0 := sub_self 0
    rcases mul_eq_zero hsub with hz | hz
    · exact hz
    · exact absurd hz hu_diff_ne
  have hd0 : d.c0 = 0 := by rw [hd1, zero_mul, add_zero] at hd_0; exact hd_0
  have hr2_eq : ∀ (u : F), r2.eval u = f.c4 * ((u - u0) * (u - u4)) := fun u => by
    have hdz : d.eval u = 0 := by rw [hd_lin u, hd0, hd1, zero_mul, add_zero]
    dsimp only [d] at hdz
    rw [poly4_eval_sub] at hdz
    rw [(sub_eq_zero_iff _ _).mp hdz, hrhs_eval]
  intro x
  have hx0 : (x - τ2) - u0 = x - τ0 := sub_sub_sub_cancel x τ2 τ0
  have hx4 : (x - τ2) - u4 = x - τ4 := sub_sub_sub_cancel x τ2 τ4
  calc f.eval x = s2.eval (x - τ2) := shift4_eval f τ2 x
    _ = ((x - τ2) * (x - τ2)) * r2.eval (x - τ2) := shift4_factor_double f τ2 hs2_0 hs2_1 (x - τ2)
    _ = ((x - τ2) * (x - τ2)) * (f.c4 * ((x - τ0) * (x - τ4))) := by rw [hr2_eq (x - τ2), hx0, hx4]
    _ = f.c4 * ((x - τ2) * (x - τ2)) * (x - τ0) * (x - τ4) := by
        rw [mul_left_comm ((x - τ2) * (x - τ2)) f.c4 ((x - τ0) * (x - τ4)),
            ← mul_assoc f.c4 ((x - τ2) * (x - τ2)) ((x - τ0) * (x - τ4)),
            ← mul_assoc (f.c4 * ((x - τ2) * (x - τ2))) (x - τ0) (x - τ4)]

private def diffModelPoly {R : Type} [Ring R] (N t2 : R) : Poly4 R :=
  Poly4.smul N (Poly4.mul2 (t2 * t2) (-(ofNat 2 * t2)) 1 1 0 (-1))

private theorem diffModelPoly_coeffs {R : Type} [Ring R] (N t2 : R) :
    diffModelPoly N t2 = ⟨N * (t2 * t2), -(ofNat 2 * N * t2), N * (1 - t2 * t2), ofNat 2 * N * t2, -N⟩ := by
  refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
  · dsimp only [diffModelPoly, Poly4.smul, Poly4.mul2]; rw [mul_one]
  · dsimp only [diffModelPoly, Poly4.smul, Poly4.mul2]
    have z1 : (t2 * t2) * 0 = 0 := mul_zero _
    rw [mul_one, z1, add_zero, mul_neg, mul_left_comm N (ofNat 2) t2, ← mul_assoc (ofNat 2) N t2]
  · dsimp only [diffModelPoly, Poly4.smul, Poly4.mul2]
    have z1 : (-(ofNat 2 * t2)) * 0 = 0 := mul_zero _
    rw [one_mul, z1, add_zero, mul_neg, mul_one, ← sub_eq_add_neg]
  · dsimp only [diffModelPoly, Poly4.smul, Poly4.mul2]
    have z1 : (1 : R) * 0 = 0 := mul_zero _
    rw [z1, zero_add, mul_neg, mul_one, neg_neg, mul_left_comm N (ofNat 2) t2, ← mul_assoc (ofNat 2) N t2]
  · dsimp only [diffModelPoly, Poly4.smul, Poly4.mul2]; rw [one_mul, mul_neg, mul_one]

private def sumModelPoly {R : Type} [Ring R] (C p s : R) : Poly4 R :=
  Poly4.smul C (Poly4.mul2 p s 1 p s 1)

private theorem sumModelPoly_coeffs {R : Type} [Ring R] (C p s : R) :
    sumModelPoly C p s = ⟨C * (p * p), ofNat 2 * C * p * s, C * (ofNat 2 * p + s * s), ofNat 2 * C * s, C⟩ := by
  refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
  · dsimp only [sumModelPoly, Poly4.smul, Poly4.mul2]
  · dsimp only [sumModelPoly, Poly4.smul, Poly4.mul2]
    rw [mul_comm s p, ← two_mul (p * s), ← mul_assoc C (ofNat 2) (p * s),
        mul_comm C (ofNat 2), ← mul_assoc (ofNat 2 * C) p s]
  · dsimp only [sumModelPoly, Poly4.smul, Poly4.mul2]
    rw [one_mul, mul_one, add_right_comm p (s * s) p, ← two_mul p]
  · dsimp only [sumModelPoly, Poly4.smul, Poly4.mul2]
    rw [one_mul, mul_one, ← two_mul s, ← mul_assoc C (ofNat 2) s, mul_comm C (ofNat 2)]
  · dsimp only [sumModelPoly, Poly4.smul, Poly4.mul2]; rw [one_mul, mul_one]

private theorem two_mul_mu_coeffs {R : Type} [Ring R] :
    Poly4.smul (ofNat 2 : R) (muPoly : Poly4 R) = ⟨ofNat 4802, 0, ofNat 480, 0, -(ofNat 80)⟩ := by
  refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
  · dsimp only [Poly4.smul, muPoly]; exact (ofNat_mul_eq 4802 2 2401 rfl).symm
  · dsimp only [Poly4.smul, muPoly]; exact mul_zero _
  · dsimp only [Poly4.smul, muPoly]; exact (ofNat_mul_eq 480 2 240 rfl).symm
  · dsimp only [Poly4.smul, muPoly]; exact mul_zero _
  · dsimp only [Poly4.smul, muPoly]; rw [mul_neg, ← ofNat_mul_eq 80 2 40 rfl]

private theorem quad_p_factor_identity {R : Type} [Ring R] (p : R) :
    (ofNat 100 * p + ofNat 49) * (ofNat 2 * p - ofNat 49) * ofNat 2 =
      ofNat 400 * (p * p) - ofNat 4802 * (1 + ofNat 2 * p) := by
  let P : Poly4 R := Poly4.smul (ofNat 2) (Poly4.mul2 (ofNat 49) (ofNat 100) 0 (-(ofNat 49)) (ofNat 2) 0)
  let Q : Poly4 R := ⟨-(ofNat 4802), -(ofNat 9604), ofNat 400, 0, 0⟩
  have hPQ : P = Q := by
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [P, Q, Poly4.smul, Poly4.mul2]
      rw [mul_neg, ← ofNat_mul_eq 2401 49 49 rfl, mul_neg, ← ofNat_mul_eq 4802 2 2401 rfl]
    · dsimp only [P, Q, Poly4.smul, Poly4.mul2]
      have h100_49 : (ofNat 100 : R) * -(ofNat 49) = -(ofNat 4900) := by
        rw [mul_neg, ← ofNat_mul_eq 4900 100 49 rfl]
      have h49_2 : (ofNat 49 : R) * ofNat 2 = ofNat 98 := (ofNat_mul_eq 98 49 2 rfl).symm
      have hsum : (ofNat 4900 : R) = ofNat 4802 + ofNat 98 := ofNat_add_eq 4900 4802 98 rfl
      rw [h100_49, h49_2, hsum, neg_add_distrib, add_assoc, neg_add, add_zero,
          mul_neg, ← ofNat_mul_eq 9604 2 4802 rfl]
    · dsimp only [P, Q, Poly4.smul, Poly4.mul2]
      have z1 : (0 : R) * -(ofNat 49) = 0 := zero_mul _
      have z2 : (ofNat 49 : R) * 0 = 0 := mul_zero _
      rw [z1, z2, add_zero, zero_add, ← ofNat_mul_eq 200 100 2 rfl, ← ofNat_mul_eq 400 2 200 rfl]
    · dsimp only [P, Q, Poly4.smul, Poly4.mul2]
      have z1 : (0 : R) * ofNat 2 = 0 := zero_mul _
      have z2 : (ofNat 100 : R) * 0 = 0 := mul_zero _
      rw [z1, z2, add_zero, mul_zero]
    · dsimp only [P, Q, Poly4.smul, Poly4.mul2]; rw [zero_mul, mul_zero]
  have hL : (ofNat 100 * p + ofNat 49) * (ofNat 2 * p - ofNat 49) * ofNat 2 = P.eval p := by
    dsimp only [P]
    have za1 : ofNat 49 + ofNat 100 * p + 0 * (p * p) = ofNat 100 * p + ofNat 49 := by
      rw [zero_mul, add_zero, add_comm]
    have za2 : -(ofNat 49) + ofNat 2 * p + 0 * (p * p) = ofNat 2 * p - ofNat 49 := by
      rw [zero_mul, add_zero, add_comm, ← sub_eq_add_neg]
    rw [poly4_eval_smul, poly4_eval_mul2, za1, za2,
        mul_comm (ofNat 2) ((ofNat 100 * p + ofNat 49) * (ofNat 2 * p - ofNat 49))]
  have hR : ofNat 400 * (p * p) - ofNat 4802 * (1 + ofNat 2 * p) = Q.eval p := by
    dsimp only [Q]
    rw [quadPoly_eval, mul_add (ofNat 4802) 1 (ofNat 2 * p), mul_one,
        ← mul_assoc (ofNat 4802) (ofNat 2) p, ← ofNat_mul_eq 9604 4802 2 rfl,
        sub_eq_add_neg, neg_add_distrib, add_comm (ofNat 400 * (p * p)), ← neg_mul (ofNat 9604) p]
  rw [hL, hPQ, hR]

theorem snakePoly_unique {F : Type} [LinearOrderedField F] (P : Poly4 F)
    (hP : IsSnakePoly4 F (muPoly : Poly4 F) P) : P = Q4Poly := by
  rcases hP with ⟨hdom, t0, t1, t2, t3, t4, ht0_le, ht10, ht21, ht32, ht43, ht4_ge,
    hP0, hP1, hP2, hP3, hP4⟩
  have ht20 : t2 < t0 := lt_trans ht21 ht10
  have ht42 : t4 < t2 := lt_trans ht43 ht32
  have ht31 : t3 < t1 := lt_trans ht32 ht21
  have ht1_open : InOpenUnitInterval F t1 :=
    ⟨lt_of_le_of_lt ht4_ge (lt_trans ht43 ht31), lt_of_lt_of_le ht10 ht0_le⟩
  have ht2_open : InOpenUnitInterval F t2 :=
    ⟨lt_of_le_of_lt ht4_ge ht42, lt_of_lt_of_le ht20 ht0_le⟩
  have ht3_open : InOpenUnitInterval F t3 :=
    ⟨lt_of_le_of_lt ht4_ge ht43, lt_of_lt_of_le (lt_trans ht31 ht10) ht0_le⟩
  let f : Poly4 F := Poly4.sub (muPoly : Poly4 F) P
  let g : Poly4 F := Poly4.add (muPoly : Poly4 F) P
  have hf_nn : ∀ (x : F), InUnitInterval F x → 0 ≤ f.eval x := fun x hx => by
    dsimp only [f]; rw [poly4_eval_sub]; exact (sub_nonneg_iff _ _).mpr (hdom x hx).2
  have hg_nn : ∀ (x : F), InUnitInterval F x → 0 ≤ g.eval x := fun x hx => by
    dsimp only [g]; rw [poly4_eval_add]
    have h1 := add_le_add_right (hdom x hx).1 ((muPoly : Poly4 F).eval x)
    rw [neg_add, add_comm (P.eval x)] at h1
    exact h1
  have hf0 : f.eval t0 = 0 := by dsimp only [f]; rw [poly4_eval_sub, hP0, sub_self]
  have hf2 : f.eval t2 = 0 := by dsimp only [f]; rw [poly4_eval_sub, hP2, sub_self]
  have hf4 : f.eval t4 = 0 := by dsimp only [f]; rw [poly4_eval_sub, hP4, sub_self]
  have hg1 : g.eval t1 = 0 := by dsimp only [g]; rw [poly4_eval_add, hP1, add_neg]
  have hg3 : g.eval t3 = 0 := by dsimp only [g]; rw [poly4_eval_add, hP3, add_neg]
  have hf_fac : ∀ (x : F), f.eval x = f.c4 * ((x - t2) * (x - t2)) * (x - t0) * (x - t4) :=
    quartic_factor_double_and_two_zeros f t0 t2 t4 ht2_open ht20 ht42 hf_nn hf0 hf2 hf4
  have hg_fac : ∀ (x : F), g.eval x = g.c4 * ((x - t1) * (x - t1)) * ((x - t3) * (x - t3)) :=
    quartic_factor_two_double_zeros g t1 t3 ht1_open ht3_open (ne_of_gt ht31) hg_nn hg1 hg3
  have hf4_neg : f.c4 < 0 := by
    let m : F := (t2 + t0) * LinearOrderedField.inv (ofNat 2)
    rcases midpoint_strict ht20 with ⟨hm_gt, hm_lt⟩
    have hm_int : InUnitInterval F m :=
      ⟨le_of_lt (lt_trans ht2_open.1 hm_gt), le_trans (le_of_lt hm_lt) ht0_le⟩
    have hm_nn : 0 ≤ f.eval m := hf_nn m hm_int
    have hmt2_sq : 0 < (m - t2) * (m - t2) :=
      sq_pos_of_ne_zero (ne_of_gt ((sub_pos_iff t2 m).mpr hm_gt))
    have hmt0_neg : m - t0 < 0 := by
      have h1 := add_lt_add_right hm_lt (-t0)
      rw [add_neg, ← sub_eq_add_neg] at h1
      exact h1
    have hmt4_pos : 0 < m - t4 := (sub_pos_iff t4 m).mpr (lt_trans ht42 hm_gt)
    have hprod_neg : ((m - t2) * (m - t2)) * (m - t0) * (m - t4) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hmt2_sq hmt0_neg) hmt4_pos
    rcases lt_total (0 : F) f.c4 with hp | hz | hn
    · have hbad : f.eval m < 0 := by
        rw [hf_fac m, mul_assoc f.c4 ((m - t2) * (m - t2)) (m - t0),
            mul_assoc f.c4 (((m - t2) * (m - t2)) * (m - t0)) (m - t4)]
        exact mul_neg_of_pos_of_neg hp hprod_neg
      exact absurd hm_nn (not_le_of_lt hbad)
    · have hft1 : f.eval t1 = 0 := by rw [hf_fac t1, ← hz, zero_mul, zero_mul, zero_mul]
      have hmu_z : ofNat 2 * (muPoly : Poly4 F).eval t1 = 0 := by
        dsimp only [f] at hft1
        rw [poly4_eval_sub, hP1, sub_eq_add_neg, neg_neg, ← two_mul] at hft1
        exact hft1
      have hmup : 0 < ofNat 2 * (muPoly : Poly4 F).eval t1 :=
        mul_pos (ofNat_pos (by omega)) (mu_pos_on_unit t1 (inUnitInterval_of_inOpenUnitInterval ht1_open))
      rw [hmu_z] at hmup
      exact absurd hmup (lt_irrefl 0)
    · exact hn
  have ht0_eq1 : t0 = 1 := by
    rcases (le_iff_lt_or_eq t0 1).mp ht0_le with ht0_lt | heq
    · have h12 : 0 < 1 - t2 := (sub_pos_iff t2 1).mpr ht2_open.2
      have h10 : 0 < 1 - t0 := (sub_pos_iff t0 1).mpr ht0_lt
      have h14 : 0 < 1 - t4 := (sub_pos_iff t4 1).mpr (lt_trans ht42 (lt_trans ht20 ht0_lt))
      have hpos : 0 < ((1 - t2) * (1 - t2)) * (1 - t0) * (1 - t4) :=
        mul_pos (mul_pos (mul_pos h12 h12) h10) h14
      have hbad : f.eval 1 < 0 := by
        rw [hf_fac 1, mul_assoc f.c4 ((1 - t2) * (1 - t2)) (1 - t0),
            mul_assoc f.c4 (((1 - t2) * (1 - t2)) * (1 - t0)) (1 - t4)]
        exact mul_neg_of_neg_of_pos hf4_neg hpos
      exact absurd (hf_nn 1 one_inUnitInterval) (not_le_of_lt hbad)
    · exact heq
  have ht4_eqm1 : t4 = -(1 : F) := by
    rcases (le_iff_lt_or_eq (-(1 : F)) t4).mp ht4_ge with hm1_lt | heq
    · have h12 : -(1 : F) - t2 ≠ 0 := by
        intro hz
        have hlt : -(1 : F) < t2 := lt_trans hm1_lt ht42
        have hlt' : -(1 : F) - t2 < 0 := by
          have h1 := add_lt_add_right hlt (-t2)
          rw [add_neg, ← sub_eq_add_neg] at h1
          exact h1
        rw [hz] at hlt'; exact lt_irrefl 0 hlt'
      have hsq : 0 < (-(1 : F) - t2) * (-(1 : F) - t2) := sq_pos_of_ne_zero h12
      have h0p : 0 < t0 - (-(1 : F)) := (sub_pos_iff (-(1 : F)) t0).mpr (lt_trans hm1_lt (lt_trans ht42 ht20))
      have h4p : 0 < t4 - (-(1 : F)) := (sub_pos_iff (-(1 : F)) t4).mpr hm1_lt
      have hneg_prod : 0 < (-(1 : F) - t0) * (-(1 : F) - t4) := by
        rw [← neg_sub t0 (-(1 : F)), ← neg_sub t4 (-(1 : F)), neg_mul, mul_neg, neg_neg]
        exact mul_pos h0p h4p
      have hpos : 0 < ((-(1 : F) - t2) * (-(1 : F) - t2)) * ((-(1 : F) - t0) * (-(1 : F) - t4)) :=
        mul_pos hsq hneg_prod
      have hbad : f.eval (-(1 : F)) < 0 := by
        rw [hf_fac (-(1 : F)), mul_assoc f.c4 _ (-(1 : F) - t0), mul_assoc f.c4 _ (-(1 : F) - t4),
            mul_assoc ((-(1 : F) - t2) * (-(1 : F) - t2)) (-(1 : F) - t0) (-(1 : F) - t4)]
        exact mul_neg_of_neg_of_pos hf4_neg hpos
      exact absurd (hf_nn (-(1 : F)) neg_one_inUnitInterval) (not_le_of_lt hbad)
    · exact heq.symm
  let N : F := -f.c4
  have hN_pos : 0 < N := neg_pos_of_neg hf4_neg
  have hfc4_eq : f.c4 = -N := (neg_neg f.c4).symm
  let C : F := g.c4
  let p : F := t1 * t3
  let s : F := -(t1 + t3)
  have hf_model : ∀ (x : F), f.eval x = (diffModelPoly N t2).eval x := fun x => by
    have hprod1m : (x - 1) * (x - (-(1 : F))) = -(1 - x * x) := by
      calc (x - 1) * (x - (-(1 : F))) = (x - 1) * (x + 1) := by rw [sub_eq_add_neg x (-1), neg_neg]
        _ = x * x - 1 * 1 := (diff_sq x 1).symm
        _ = x * x - 1 := by rw [one_mul]
        _ = -(1 - x * x) := (neg_sub 1 (x * x)).symm
    have hfac1 : f.eval x = N * (((x - t2) * (x - t2)) * (1 - x * x)) := by
      rw [hf_fac x, ht0_eq1, ht4_eqm1, hfc4_eq,
          mul_assoc (-N * ((x - t2) * (x - t2))) (x - 1) (x - (-(1 : F))), hprod1m,
          mul_assoc (-N) ((x - t2) * (x - t2)) (-(1 - x * x)),
          mul_neg ((x - t2) * (x - t2)) (1 - x * x), neg_mul, mul_neg, neg_neg]
    have hdm : (diffModelPoly N t2).eval x = N * (((x - t2) * (x - t2)) * (1 - x * x)) := by
      dsimp only [diffModelPoly]
      rw [poly4_eval_smul, poly4_eval_mul2]
      have zx : (0 : F) * x = 0 := zero_mul x
      have hsq : t2 * t2 + (-(ofNat 2 * t2)) * x + 1 * (x * x) = (x - t2) * (x - t2) := by
        rw [two_mul t2, ← mul_linear_factors t2 t2 x]
      have h1x : 1 + 0 * x + (-1) * (x * x) = 1 - x * x := by
        rw [zx, add_zero, neg_mul, one_mul, ← sub_eq_add_neg]
      rw [hsq, h1x]
    rw [hfac1, hdm]
  have hg_model : ∀ (x : F), g.eval x = (sumModelPoly C p s).eval x := fun x => by
    have hprod : ((x - t1) * (x - t1)) * ((x - t3) * (x - t3)) =
        ((x - t1) * (x - t3)) * ((x - t1) * (x - t3)) :=
      mul_mul_mul_comm (x - t1) (x - t1) (x - t3) (x - t3)
    have hsm : (sumModelPoly C p s).eval x = C * (((x - t1) * (x - t3)) * ((x - t1) * (x - t3))) := by
      dsimp only [sumModelPoly]
      rw [poly4_eval_smul, poly4_eval_mul2]
      dsimp only [p, s]
      rw [← mul_linear_factors t1 t3 x]
    rw [hg_fac x, mul_assoc C ((x - t1) * (x - t1)) ((x - t3) * (x - t3)), hprod, hsm]
  have hfg_sum : ∀ (x : F),
      (Poly4.add (diffModelPoly N t2) (sumModelPoly C p s)).eval x =
        (Poly4.smul (ofNat 2) (muPoly : Poly4 F)).eval x := fun x => by
    rw [poly4_eval_add, ← hf_model x, ← hg_model x, poly4_eval_smul]
    dsimp only [f, g]
    rw [poly4_eval_sub, poly4_eval_add, sub_eq_add_neg,
        add_add_add_comm ((muPoly : Poly4 F).eval x) (-(P.eval x)) ((muPoly : Poly4 F).eval x) (P.eval x),
        neg_add, add_zero, ← two_mul]
  have hpoly_sum := poly4_coeff_eq_of_eval_eq
    (Poly4.add (diffModelPoly N t2) (sumModelPoly C p s)) (Poly4.smul (ofNat 2) (muPoly : Poly4 F)) hfg_sum
  rw [diffModelPoly_coeffs, sumModelPoly_coeffs, two_mul_mu_coeffs] at hpoly_sum
  have eq0 : N * (t2 * t2) + C * (p * p) = ofNat 4802 := poly4_eq_c0 hpoly_sum
  have eq1 : -(ofNat 2 * N * t2) + ofNat 2 * C * p * s = 0 := poly4_eq_c1 hpoly_sum
  have eq2 : N * (1 - t2 * t2) + C * (ofNat 2 * p + s * s) = ofNat 480 := poly4_eq_c2 hpoly_sum
  have eq3 : ofNat 2 * N * t2 + ofNat 2 * C * s = 0 := poly4_eq_c3 hpoly_sum
  have eq4 : -N + C = -(ofNat 80) := poly4_eq_c4 hpoly_sum
  have hC_pos : 0 < C := by
    have hg1_pos : 0 < g.eval 1 := by
      have hs1 : f.eval 1 + g.eval 1 = ofNat 2 * (muPoly : Poly4 F).eval 1 := by
        dsimp only [f, g]
        rw [poly4_eval_sub, poly4_eval_add, sub_eq_add_neg,
            add_add_add_comm ((muPoly : Poly4 F).eval 1) (-(P.eval 1)) ((muPoly : Poly4 F).eval 1) (P.eval 1),
            neg_add, add_zero, ← two_mul]
      have hf1z : f.eval 1 = 0 := by rw [← ht0_eq1]; exact hf0
      rw [hf1z, zero_add] at hs1
      rw [hs1]
      exact mul_pos (ofNat_pos (by omega)) (mu_pos_on_unit 1 one_inUnitInterval)
    have hfac1 : 0 < ((1 - t1) * (1 - t1)) * ((1 - t3) * (1 - t3)) :=
      mul_pos (mul_pos ((sub_pos_iff t1 1).mpr ht1_open.2) ((sub_pos_iff t1 1).mpr ht1_open.2))
        (mul_pos ((sub_pos_iff t3 1).mpr ht3_open.2) ((sub_pos_iff t3 1).mpr ht3_open.2))
    rw [hg_fac 1, mul_assoc C ((1 - t1) * (1 - t1)) ((1 - t3) * (1 - t3))] at hg1_pos
    exact pos_of_mul_pos_left hg1_pos hfac1
  have hp_lt1 : p < 1 := (absLt_one_mul ht1_open (inUnitInterval_of_inOpenUnitInterval ht3_open)).2
  have h1p_pos : 0 < 1 + p := by
    have hp_gt : -(1 : F) < p := (absLt_one_mul ht1_open (inUnitInterval_of_inOpenUnitInterval ht3_open)).1
    have h1 := add_lt_add_left hp_gt (1 : F)
    rw [add_neg] at h1
    exact h1
  have hs_zero : s = 0 := by
    have hsum : (-(ofNat 2 * N * t2) + ofNat 2 * C * p * s) + (ofNat 2 * N * t2 + ofNat 2 * C * s) = 0 := by
      rw [eq1, eq3, add_zero]
    rw [add_add_add_comm (-(ofNat 2 * N * t2)) (ofNat 2 * C * p * s) (ofNat 2 * N * t2) (ofNat 2 * C * s),
        neg_add, zero_add] at hsum
    have hfac : (ofNat 2 * C * s) * (p + 1) = 0 := by
      rw [mul_add, mul_one, mul_right_comm (ofNat 2 * C) s p]; exact hsum
    rcases mul_eq_zero hfac with h2cs | hp1
    · rcases mul_eq_zero h2cs with h2c | hz
      · rcases mul_eq_zero h2c with h2z | hcz
        · exact absurd h2z (ofNat_ne_zero (by omega))
        · exact absurd hcz (ne_of_gt hC_pos)
      · exact hz
    · rw [add_comm p 1] at hp1; exact absurd hp1 (ne_of_gt h1p_pos)
  have ht2_zero : t2 = 0 := by
    rw [hs_zero, mul_zero, add_zero] at eq3
    rcases mul_eq_zero eq3 with h2n | hz
    · rcases mul_eq_zero h2n with h2z | hnz
      · exact absurd h2z (ofNat_ne_zero (by omega))
      · exact absurd hnz (ne_of_gt hN_pos)
    · exact hz
  rw [hs_zero, zero_mul, add_zero] at eq2
  rw [ht2_zero, zero_mul, mul_zero, zero_add] at eq0
  rw [ht2_zero, zero_mul, sub_zero, mul_one] at eq2
  have hN_eq : N = C + ofNat 80 := by
    have h1 : N + (-N + C) = N + -(ofNat 80) := by rw [eq4]
    rw [← add_assoc, add_neg, zero_add] at h1
    have h2 : C + ofNat 80 = (N + -(ofNat 80)) + ofNat 80 := by rw [← h1]
    rw [add_assoc, neg_add, add_zero] at h2
    exact h2.symm
  have hC_lin : C * (1 + ofNat 2 * p) = ofNat 400 := by
    rw [hN_eq] at eq2
    have h480 : (ofNat 480 : F) = ofNat 400 + ofNat 80 := ofNat_add_eq 480 400 80 rfl
    have heq' : C * (1 + ofNat 2 * p) + ofNat 80 = ofNat 400 + ofNat 80 := by
      rw [mul_add, mul_one, add_right_comm C (C * (ofNat 2 * p)) (ofNat 80), ← h480]
      exact eq2
    exact add_right_cancel heq'
  have hquad_p : ofNat 400 * (p * p) - ofNat 4802 * (1 + ofNat 2 * p) = 0 := by
    have hL : C * (ofNat 400 * (p * p)) = ofNat 400 * ofNat 4802 := by
      rw [mul_left_comm C (ofNat 400) (p * p), eq0]
    have hR : C * (ofNat 4802 * (1 + ofNat 2 * p)) = ofNat 4802 * ofNat 400 := by
      rw [mul_left_comm C (ofNat 4802) (1 + ofNat 2 * p), hC_lin]
    have hCeq : C * (ofNat 400 * (p * p) - ofNat 4802 * (1 + ofNat 2 * p)) = 0 := by
      rw [mul_sub, hL, hR, mul_comm (ofNat 400) (ofNat 4802), sub_self]
    rcases mul_eq_zero hCeq with hCz | hz
    · exact absurd hCz (ne_of_gt hC_pos)
    · exact hz
  have h100p : ofNat 100 * p + ofNat 49 = 0 := by
    have hprod := quad_p_factor_identity p
    rw [hquad_p] at hprod
    have h2p49_ne : ofNat 2 * p - ofNat 49 ≠ 0 := by
      have h2p : ofNat 2 * p < ofNat 49 := by
        have h1 : ofNat 2 * p < ofNat 2 * 1 := mul_lt_mul_of_pos_left hp_lt1 (ofNat_pos (by omega))
        rw [mul_one] at h1
        exact lt_trans h1 (ofNat_lt_ofNat (by omega))
      intro hz
      have heq : ofNat 2 * p = ofNat 49 := (sub_eq_zero_iff _ _).mp hz
      rw [heq] at h2p
      exact lt_irrefl (ofNat 49 : F) h2p
    rcases mul_eq_zero hprod with h12 | h2z
    · rcases mul_eq_zero h12 with hpz | hbad
      · exact hpz
      · exact absurd hbad h2p49_ne
    · exact absurd h2z (ofNat_ne_zero (by omega))
  have hC_eq : C = ofNat 20000 := by
    have h50 : ofNat 50 * (1 + ofNat 2 * p) = 1 := by
      rw [mul_add, mul_one, ← mul_assoc (ofNat 50) (ofNat 2) p, ← ofNat_mul_eq 100 50 2 rfl,
          ofNat_add_eq 50 1 49 rfl, add_assoc, add_comm (ofNat 49) (ofNat 100 * p), h100p, add_zero, ofNat_one]
    calc C = C * (ofNat 50 * (1 + ofNat 2 * p)) := by rw [h50, mul_one]
      _ = ofNat 50 * (C * (1 + ofNat 2 * p)) := by rw [mul_left_comm]
      _ = ofNat 50 * ofNat 400 := by rw [hC_lin]
      _ = ofNat 20000 := (ofNat_mul_eq 20000 50 400 rfl).symm
  have hN_eq2 : N = ofNat 20080 := by
    rw [hN_eq, hC_eq]; exact (ofNat_add_eq 20080 20000 80 rfl).symm
  have hdiff_eq : diffModelPoly (ofNat 20080 : F) 0 = Poly4.sub (muPoly : Poly4 F) Q4Poly := by
    rw [diffModelPoly_coeffs]
    refine poly4_ext _ _ ?_ ?_ ?_ ?_ ?_
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, muPoly, Q4Poly]; rw [zero_mul, mul_zero, add_neg]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, muPoly, Q4Poly]; rw [mul_zero, neg_zero, add_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, muPoly, Q4Poly]
      rw [zero_mul, sub_zero, mul_one, neg_neg, ← ofNat_add_eq 20080 240 19840 rfl]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, muPoly, Q4Poly]; rw [mul_zero, neg_zero, add_zero]
    · dsimp only [Poly4.sub, Poly4.add, Poly4.neg, muPoly, Q4Poly]
      rw [← neg_add_distrib, ← ofNat_add_eq 20080 40 20040 rfl]
  apply poly4_coeff_eq_of_eval_eq P Q4Poly
  intro x
  have hfx : (muPoly : Poly4 F).eval x - P.eval x = (muPoly : Poly4 F).eval x - (Q4Poly : Poly4 F).eval x := by
    have h1 := hf_model x
    dsimp only [f] at h1
    rw [poly4_eval_sub, hN_eq2, ht2_zero, hdiff_eq, poly4_eval_sub] at h1
    exact h1
  have hsub : (Q4Poly : Poly4 F).eval x - P.eval x = 0 := by
    calc (Q4Poly : Poly4 F).eval x - P.eval x
        = ((muPoly : Poly4 F).eval x - P.eval x) - ((muPoly : Poly4 F).eval x - (Q4Poly : Poly4 F).eval x) :=
          (sub_add_sub_eq_sub _ _ _).symm
      _ = ((muPoly : Poly4 F).eval x - (Q4Poly : Poly4 F).eval x) -
            ((muPoly : Poly4 F).eval x - (Q4Poly : Poly4 F).eval x) := by rw [hfx]
      _ = 0 := sub_self _
  exact ((sub_eq_zero_iff _ _).mp hsub).symm

theorem snakePoly_unique_up_to_sign {F : Type} [LinearOrderedField F] (P : Poly4 F)
    (hP : IsSnakePoly4UpToSign F (muPoly : Poly4 F) P) :
    P = Q4Poly ∨ P = Poly4.neg Q4Poly := by
  rcases hP with hpos | hneg
  · exact Or.inl (snakePoly_unique P hpos)
  · right
    have hnp : Poly4.neg P = Q4Poly := snakePoly_unique (Poly4.neg P) hneg
    have hnn : Poly4.neg (Poly4.neg P) = P := by
      apply poly4_ext <;> dsimp only [Poly4.neg] <;> rw [neg_neg]
    rw [← hnn, hnp]

theorem nikolov_conjecture_GN_disproved {F : Type} [LinearOrderedField F] :
    (∀ (x : F), (muPoly : Poly4 F).eval (-x) = (muPoly : Poly4 F).eval x) ∧
    (∀ (x : F), InUnitInterval F x → 0 ≤ (muPoly : Poly4 F).eval x) ∧
    ContinuousOnUnit F (fun x => (muPoly : Poly4 F).eval x) ∧
    (∀ (x : F) (y : F) (t : F),
      InUnitInterval F x → InUnitInterval F y → ZeroOne F t →
        (muPoly : Poly4 F).eval (t * x + (1 - t) * y) ≤
          t * (muPoly : Poly4 F).eval x + (1 - t) * (muPoly : Poly4 F).eval y) ∧
    (∃ (P0 : Poly4 F),
      (∃ (x : F), InUnitInterval F x ∧ P0.eval x ≠ 0) ∧
      (∀ (x : F), InUnitInterval F x → AbsLe F (P0.eval x) ((muPoly : Poly4 F).eval x))) ∧
    (∃ (S : Poly4 F), IsSnakePoly4 F (muPoly : Poly4 F) S ∧
      ∀ (P : Poly4 F), IsSnakePoly4UpToSign F (muPoly : Poly4 F) P →
        ¬ ∃ (a0 : F) (a1 : F) (a2 : F) (a3 : F) (a4 : F),
          0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ 0 ≤ a4 ∧
          ∀ (x : F), (chebExpand a0 a1 a2 a3 a4).eval x = P.eval x) := by
  refine ⟨mu_even, mu_nonneg_on_unit, mu_continuous, mu_convex, ?_, ?_⟩
  · refine ⟨onePoly, ⟨0, ⟨le_of_lt (neg_lt_zero_of_pos zero_lt_one), le_of_lt zero_lt_one⟩,
      one_dominated.1⟩, one_dominated.2⟩
  · refine ⟨Q4Poly, Q4_isSnakePoly, fun P hP hex => ?_⟩
    rcases hex with ⟨a0, a1, a2, a3, a4, ha0, ha1, ha2, ha3, ha4, heval⟩
    rcases snakePoly_unique_up_to_sign P hP with rfl | rfl
    · exact Q4_cheb_not_nonneg a0 a1 a2 a3 a4 heval ⟨ha0, ha1, ha2, ha3, ha4⟩
    · exact negQ4_cheb_not_nonneg a0 a1 a2 a3 a4 heval ⟨ha0, ha1, ha2, ha3, ha4⟩

theorem nikolov_conjecture_GN_disproved_ratQ :
    (∀ (x : RatQ), (muPoly : Poly4 RatQ).eval (-x) = (muPoly : Poly4 RatQ).eval x) ∧
    (∀ (x : RatQ), InUnitInterval RatQ x → 0 ≤ (muPoly : Poly4 RatQ).eval x) ∧
    ContinuousOnUnit RatQ (fun x => (muPoly : Poly4 RatQ).eval x) ∧
    (∀ (x : RatQ) (y : RatQ) (t : RatQ),
      InUnitInterval RatQ x → InUnitInterval RatQ y → ZeroOne RatQ t →
        (muPoly : Poly4 RatQ).eval (t * x + (1 - t) * y) ≤
          t * (muPoly : Poly4 RatQ).eval x + (1 - t) * (muPoly : Poly4 RatQ).eval y) ∧
    (∃ (P0 : Poly4 RatQ),
      (∃ (x : RatQ), InUnitInterval RatQ x ∧ P0.eval x ≠ 0) ∧
      (∀ (x : RatQ), InUnitInterval RatQ x → AbsLe RatQ (P0.eval x) ((muPoly : Poly4 RatQ).eval x))) ∧
    (∃ (S : Poly4 RatQ), IsSnakePoly4 RatQ (muPoly : Poly4 RatQ) S ∧
      ∀ (P : Poly4 RatQ), IsSnakePoly4UpToSign RatQ (muPoly : Poly4 RatQ) P →
        ¬ ∃ (a0 : RatQ) (a1 : RatQ) (a2 : RatQ) (a3 : RatQ) (a4 : RatQ),
          0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ 0 ≤ a4 ∧
          ∀ (x : RatQ), (chebExpand a0 a1 a2 a3 a4).eval x = P.eval x) :=
  nikolov_conjecture_GN_disproved (F := RatQ)

end Counterexample

end FORM20709
