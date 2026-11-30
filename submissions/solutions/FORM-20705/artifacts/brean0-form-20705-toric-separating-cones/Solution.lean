/-!
# FORM-20705: Three Settled Results on Separating Cones along Toric Varieties

Paper: C. Goel, S. Hess, S. Kuhlmann, "Separating Cones defined by Toric Varieties:
Some Properties and Open Problems", arXiv:2411.06468 (2024).

Results formalized over any `LinearOrderedCommRing R` (with `0 < 1`, plus concrete
instantiations `Int` and `RatQ := Quot QRel`), using pure Lean 4.36.0 `Init` only
(zero Mathlib, only standard foundational entries `propext`, `Classical.choice`, `Quot.sound`):

1. **Open Problem 6 / Theorem 2.1 Claim 2 Counterexample in P^7**:
   `beta_0=(0,1,0,11), beta_1=(10,1,0,1), beta_2=(2,1,2,7), beta_3=(8,1,2,1),
   beta_4=(10,2,0,0), beta_5=(0,0,2,10), beta_6=(1,1,0,10), beta_7=(3,1,2,6)` in `I_{4,12}`
   define non-degenerate `W_2 <= P^7` and `W_0 = {x_2 = x_3} subsetneq W_2` (non-degenerate,
   distinct exponents). `q_frak(Z) = Z_0 Z_1 + Z_2 Z_3 - 2 Z_4 Z_5` satisfies:
     (a) `q_frak` vanishes identically on `W_0` (`op6_q_vanishes_W0`);
     (b) `q_frak(m_B(1,1,2,1)) = 9 > 0` (`op6_q_witness_pos`), so `q_frak` is not in `I_2(W_2)`;
     (c) `q_frak >= 0` on the full Zariski closure `W_2(R)` via `Z_0^9 Z_1 - Z_6^10`,
         `Z_2^5 Z_3 - Z_7^6`, `Z_0 Z_1 Z_2 Z_3 - Z_4^2 Z_5^2` (`op6_q_nonneg_W2`).
   Hence `PSD(W_2) intersect I_2(W_0)` contains `q_frak` but not `-q_frak`
   (`op6_dieudonne_linearity_fails`), refuting Theorem 2.1 Claim 2's Dieudonne linearity
   condition for general non-degenerate projective toric varieties.

2. **Open Problem 5 Witness in (3, 6) (P^9)**:
   In descending lexicographic order on `I_{3,3}`, `W_1 = V(Z_0^2 Z_6 - Z_1^3) <= P^9`
   is the projective cone over the cuspidal cubic (codimension 1, degree 3, non-minimal degree).
   For `q(Z) = Z_0^2 - Z_1^2 - Z_1 Z_6 + Z_6^2` and `q_frak(Z) = 2(Z_1^2 - Z_0 Z_3) + (Z_3^2 - Z_1 Z_6)`
   (note: under `main.tex` line 245 descending lex order, `X_0 X_1^2` is `Z_3`, not `Z_2`):
     (a) `z_0^2 z_6 = z_1^3 -> q(z) >= 0` division-free (`op5_q_nonneg_W1`);
     (b) `q(e_1) = -1 < 0` (`op5_q_neg_e1`) and `I_2(W_1) = 0` (`op5_I2_W1_trivial`);
     (c) `q_frak` vanishes identically on `V(P^2)` (`op5_qfrk_vanishes_veronese`);
     (d) `(q + q_frak)(z) = (z_0 - z_3)^2 + (z_1 - z_6)^2 >= 0` globally (`op5_sum_sos`).

3. **Example 3.2 (Ternary Decics, `C_4 subsetneq C_9`)**:
   For `F_9(X) = 3 X_0^8 X_1^2 + X_1^8 X_2^2 + 3 X_0^6 X_2^4 - 7 X_0^6 X_1^2 X_2^2` and
   `q_{A_9}(Z) = 3 Z_1^2 + Z_{10}^2 + 3 Z_{11}^2 - 7 Z_7^2`:
     (a) `q_{A_9}(m(X)) = F_9(X)` (`qA9_eval_eq_F9`), `Z_1^3 Z_{10} Z_{11}^3 = Z_7^7` on `V_9`
         (`veronese35_inV9`), and division-free 7-term AM-GM yields `q_{A_9}|_{V_9(R)} >= 0`
         (`qA9_nonneg_V9`), so `F_9 in C_9`;
     (b) Three Newton-polytope edge weight bounds prove `F_9` is not a finite sum of squares
         of ternary quintics, formally (`F9_not_sos`) and pointwise (`F9_not_sos_eval`).
   Since `C_4 = Sigma_{3,10}` (`main.tex` line 698), this establishes `C_4 subsetneq C_9`.

Explicit Scope:
  Open Problems 1-4, a complete characterization in Open Problems 5-6, the exact step index
  `i(F_9)` and strictness of each individual step `C_4 <= ... <= C_18` in Example 3.2, and
  Question B remain unaddressed.
-/

namespace FORM20705

-- ============================================================================
-- 1. Pure Core Algebraic Hierarchy and Helpers
-- ============================================================================

class CommRing (R : Type) extends Add R, Sub R, Mul R, Neg R where
  zero : R
  one : R
  add_assoc : ∀ (a : R) (b : R) (c : R), (a + b) + c = a + (b + c)
  add_comm : ∀ (a : R) (b : R), a + b = b + a
  zero_add : ∀ (a : R), zero + a = a
  neg_add : ∀ (a : R), (-a) + a = zero
  sub_eq_add_neg : ∀ (a : R) (b : R), a - b = a + (-b)
  mul_assoc : ∀ (a : R) (b : R) (c : R), (a * b) * c = a * (b * c)
  mul_comm : ∀ (a : R) (b : R), a * b = b * a
  one_mul : ∀ (a : R), one * a = a
  mul_add : ∀ (a : R) (b : R) (c : R), a * (b + c) = a * b + a * c

instance (priority := low) {R : Type} [CommRing R] : OfNat R 0 := ⟨CommRing.zero⟩
instance (priority := low) {R : Type} [CommRing R] : OfNat R 1 := ⟨CommRing.one⟩

class LinearOrderedCommRing (R : Type) extends CommRing R, LT R, LE R where
  zero_lt_one : (0 : R) < (1 : R)
  le_iff_lt_or_eq : ∀ (a : R) (b : R), a ≤ b ↔ a < b ∨ a = b
  lt_irrefl : ∀ (a : R), ¬ (a < a)
  lt_trans : ∀ (a : R) (b : R) (c : R), a < b → b < c → a < c
  lt_total : ∀ (a : R) (b : R), a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ (a : R) (b : R) (c : R), a < b → c + a < c + b
  mul_pos : ∀ (a : R) (b : R), (0 : R) < a → (0 : R) < b → (0 : R) < a * b

namespace Alg

theorem add_assoc {R : Type} [CommRing R] (a b c : R) : (a + b) + c = a + (b + c) := CommRing.add_assoc a b c
theorem add_comm {R : Type} [CommRing R] (a b : R) : a + b = b + a := CommRing.add_comm a b
theorem zero_add {R : Type} [CommRing R] (a : R) : (0 : R) + a = a := CommRing.zero_add a
theorem neg_add {R : Type} [CommRing R] (a : R) : -a + a = 0 := CommRing.neg_add a
theorem sub_eq_add_neg {R : Type} [CommRing R] (a b : R) : a - b = a + -b := CommRing.sub_eq_add_neg a b
theorem mul_assoc {R : Type} [CommRing R] (a b c : R) : (a * b) * c = a * (b * c) := CommRing.mul_assoc a b c
theorem mul_comm {R : Type} [CommRing R] (a b : R) : a * b = b * a := CommRing.mul_comm a b
theorem one_mul {R : Type} [CommRing R] (a : R) : (1 : R) * a = a := CommRing.one_mul a
theorem mul_add {R : Type} [CommRing R] (a b c : R) : a * (b + c) = a * b + a * c := CommRing.mul_add a b c
theorem add_zero {R : Type} [CommRing R] (a : R) : a + 0 = a := by rw [add_comm, zero_add]
theorem add_neg {R : Type} [CommRing R] (a : R) : a + -a = 0 := by rw [add_comm, neg_add]
theorem mul_one {R : Type} [CommRing R] (a : R) : a * 1 = a := by rw [mul_comm, one_mul]
theorem add_mul {R : Type} [CommRing R] (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem mul_left_comm {R : Type} [CommRing R] (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem mul_right_comm {R : Type} [CommRing R] (a b c : R) : (a * b) * c = (a * c) * b := by
  rw [mul_assoc, mul_comm b c, ← mul_assoc]
theorem add_left_comm {R : Type} [CommRing R] (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem add_right_comm {R : Type} [CommRing R] (a b c : R) : (a + b) + c = (a + c) + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]
theorem add_add_add_comm {R : Type} [CommRing R] (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, add_left_comm b c d, ← add_assoc]
theorem mul_mul_mul_comm {R : Type} [CommRing R] (a b c d : R) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc, mul_left_comm b c d, ← mul_assoc]
theorem add_left_cancel {R : Type} [CommRing R] {a b c : R} (h : c + a = c + b) : a = b := by
  have h1 : (-c) + (c + a) = (-c) + (c + b) := by rw [h]
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
theorem add_right_cancel {R : Type} [CommRing R] {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h; exact add_left_cancel h
theorem zero_mul {R : Type} [CommRing R] (a : R) : (0 : R) * a = 0 :=
  add_left_cancel (by calc (0 : R) * a + 0 * a = (0 + 0) * a := (add_mul 0 0 a).symm
    _ = 0 * a + 0 := by rw [zero_add, add_zero])
theorem mul_zero {R : Type} [CommRing R] (a : R) : a * 0 = 0 := by rw [mul_comm, zero_mul]
theorem eq_neg_of_add_eq_zero {R : Type} [CommRing R] {a b : R} (h : a + b = 0) : a = -b :=
  add_right_cancel (by rw [h, neg_add] : a + b = -b + b)
theorem neg_mul {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero; rw [← add_mul, neg_add, zero_mul]
theorem mul_neg {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]
theorem neg_neg {R : Type} [CommRing R] (a : R) : -(-a) = a := (eq_neg_of_add_eq_zero (add_neg a)).symm
theorem neg_zero {R : Type} [CommRing R] : -(0 : R) = 0 := (eq_neg_of_add_eq_zero (add_zero (0 : R))).symm
theorem neg_add_distrib {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  apply Eq.symm; apply eq_neg_of_add_eq_zero; rw [add_add_add_comm, neg_add, neg_add, add_zero]
theorem sub_self {R : Type} [CommRing R] (a : R) : a - a = 0 := by rw [sub_eq_add_neg, add_neg]
theorem sub_zero {R : Type} [CommRing R] (a : R) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
theorem zero_sub {R : Type} [CommRing R] (a : R) : (0 : R) - a = -a := by rw [sub_eq_add_neg, zero_add]
theorem mul_sub {R : Type} [CommRing R] (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]
theorem sub_mul {R : Type} [CommRing R] (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]
theorem sub_add_cancel {R : Type} [CommRing R] (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add, add_zero]
theorem add_sub_cancel {R : Type} [CommRing R] (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg, add_zero]
theorem eq_of_sub_eq_zero {R : Type} [CommRing R] {a b : R} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := by rw [h]
  rw [sub_add_cancel, zero_add] at h1; exact h1
theorem sq_neg {R : Type} [CommRing R] (a : R) : (-a) * (-a) = a * a := by rw [neg_mul, mul_neg, neg_neg]

def ofNat {R : Type} [CommRing R] : Nat → R | 0 => 0 | 1 => 1 | n + 2 => ofNat (n + 1) + 1
theorem ofNat_one {R : Type} [CommRing R] : (ofNat 1 : R) = 1 := rfl
theorem ofNat_two {R : Type} [CommRing R] : (ofNat 2 : R) = 1 + 1 := rfl
theorem ofNat_three {R : Type} [CommRing R] : (ofNat 3 : R) = 1 + 1 + 1 := rfl
theorem ofNat_succ {R : Type} [CommRing R] (n : Nat) : (ofNat (n + 1) : R) = ofNat n + 1 := by
  cases n with | zero => simp only [ofNat, zero_add] | succ _ => rfl
theorem ofNat_add {R : Type} [CommRing R] (a b : Nat) : (ofNat (a + b) : R) = ofNat a + ofNat b := by
  induction b with
  | zero => simp only [Nat.add_zero, ofNat, add_zero]
  | succ k ih => have h1 : a + (k + 1) = (a + k) + 1 := rfl; rw [h1, ofNat_succ, ih, ofNat_succ, add_assoc]
theorem ofNat_mul {R : Type} [CommRing R] (a b : Nat) : (ofNat (a * b) : R) = ofNat a * ofNat b := by
  induction b with
  | zero => simp only [Nat.mul_zero, ofNat, mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNat_add, ih, ofNat_succ, mul_add, mul_one]

def pow {R : Type} [CommRing R] (x : R) : Nat → R | 0 => 1 | n + 1 => pow x n * x
theorem pow_zero {R : Type} [CommRing R] (x : R) : pow x 0 = 1 := rfl
theorem pow_succ {R : Type} [CommRing R] (x : R) (n : Nat) : pow x (n + 1) = pow x n * x := rfl
theorem pow_one {R : Type} [CommRing R] (x : R) : pow x 1 = x := one_mul x
theorem pow_two {R : Type} [CommRing R] (x : R) : pow x 2 = x * x := by rw [pow_succ, pow_one]
theorem pow_three {R : Type} [CommRing R] (x : R) : pow x 3 = x * x * x := by rw [pow_succ, pow_two]
theorem pow_add {R : Type} [CommRing R] (x : R) (m n : Nat) : pow x (m + n) = pow x m * pow x n := by
  induction n with | zero => rw [Nat.add_zero, pow_zero, mul_one] | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := rfl; rw [h1, pow_succ, ih, pow_succ, mul_assoc]
theorem pow_mul_base {R : Type} [CommRing R] (x y : R) (n : Nat) : pow (x * y) n = pow x n * pow y n := by
  induction n with | zero => rw [pow_zero, pow_zero, pow_zero, one_mul] | succ k ih => rw [pow_succ, ih, pow_succ, pow_succ, mul_mul_mul_comm]
theorem pow_mul_exp {R : Type} [CommRing R] (x : R) (m n : Nat) : pow (pow x m) n = pow x (m * n) := by
  induction n with | zero => rw [Nat.mul_zero, pow_zero, pow_zero] | succ k ih => rw [Nat.mul_succ, pow_succ, ih, pow_add]
theorem pow_ofNat {R : Type} [CommRing R] (m n : Nat) : pow (ofNat m : R) n = ofNat (Nat.pow m n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    change ofNat (Nat.pow m k) * ofNat m = ofNat (Nat.pow m k * m)
    rw [← ofNat_mul]
theorem zero_pow {R : Type} [CommRing R] (n : Nat) (hn : 0 < n) : pow (0 : R) n = 0 := by
  cases n with | zero => exfalso; omega | succ k => rw [pow_succ, mul_zero]
theorem one_pow {R : Type} [CommRing R] (n : Nat) : pow (1 : R) n = 1 := by
  induction n with | zero => rfl | succ k ih => rw [pow_succ, ih, one_mul]

theorem diff_sq {R : Type} [CommRing R] (x y : R) : x * x - y * y = (x - y) * (x + y) := by
  rw [sub_mul, mul_add, mul_add, mul_comm y x, sub_eq_add_neg, sub_eq_add_neg, neg_add_distrib, ← add_assoc,
      add_assoc (x * x) (x * y) (-(x * y)), add_neg, add_zero]
theorem sq_sub {R : Type} [CommRing R] (x y : R) : (x - y) * (x - y) = x * x - (x * y + x * y) + y * y := by
  rw [sub_mul, mul_sub, mul_sub, mul_comm y x, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      neg_add_distrib, neg_neg, neg_add_distrib, ← add_assoc (x * x + -(x * y)) (-(x * y)) (y * y),
      add_assoc (x * x) (-(x * y)) (-(x * y))]
theorem sq_add_sub_four_mul {R : Type} [CommRing R] (a b : R) :
    (a + b) * (a + b) - ofNat 4 * (a * b) = (a - b) * (a - b) := by
  have h1 : (a + b) * (a + b) - (a - b) * (a - b) = ofNat 4 * (a * b) := by
    rw [diff_sq]
    have hsub : (a + b) - (a - b) = ofNat 2 * b := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_distrib, neg_neg, add_comm a b,
          add_assoc b a (-a + b), ← add_assoc a (-a) b, add_neg, zero_add, ofNat_two, add_mul, one_mul]
    have hadd : (a + b) + (a - b) = ofNat 2 * a := by
      rw [sub_eq_add_neg, add_assoc a b (a + -b), add_left_comm b a (-b), add_neg, add_zero, ofNat_two, add_mul, one_mul]
    rw [hsub, hadd, mul_mul_mul_comm, ← ofNat_mul, mul_comm b a]
  have h2 : ((a + b) * (a + b) - (a - b) * (a - b)) + (a - b) * (a - b) - ofNat 4 * (a * b) =
      ofNat 4 * (a * b) + (a - b) * (a - b) - ofNat 4 * (a * b) := by rw [h1]
  rw [sub_add_cancel, add_comm (ofNat 4 * (a * b)) _, add_sub_cancel] at h2; exact h2

def finSum {R : Type} [CommRing R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun (i : Fin n) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
theorem finSum_congr {R : Type} [CommRing R] (n : Nat) {f g : Fin n → R} (h : ∀ (i : Fin n), f i = g i) :
    finSum n f = finSum n g := by
  induction n with | zero => rfl | succ k ih => unfold finSum; rw [h ⟨0, Nat.zero_lt_succ k⟩, ih (fun (i : Fin k) => h _)]
theorem finSum_eq_zero {R : Type} [CommRing R] (n : Nat) {f : Fin n → R} (h : ∀ (i : Fin n), f i = 0) :
    finSum n f = 0 := by
  induction n with | zero => rfl | succ k ih => unfold finSum; rw [h ⟨0, Nat.zero_lt_succ k⟩, zero_add]; exact ih (fun (i : Fin k) => h _)
theorem finSum_add {R : Type} [CommRing R] (n : Nat) (f g : Fin n → R) :
    finSum n (fun (i : Fin n) => f i + g i) = finSum n f + finSum n g := by
  induction n with | zero => simp only [finSum, add_zero] | succ k ih => unfold finSum; rw [ih _ _, add_add_add_comm]
theorem finSum_mul_left {R : Type} [CommRing R] (n : Nat) (c : R) (f : Fin n → R) :
    finSum n (fun (i : Fin n) => c * f i) = c * finSum n f := by
  induction n with | zero => simp only [finSum, mul_zero] | succ k ih => unfold finSum; rw [ih _, mul_add]
theorem finSum_mul_right {R : Type} [CommRing R] (n : Nat) (f : Fin n → R) (c : R) :
    finSum n (fun (i : Fin n) => f i * c) = finSum n f * c := by
  induction n with | zero => simp only [finSum, zero_mul] | succ k ih => unfold finSum; rw [ih _, add_mul]
theorem finSum_comm {R : Type} [CommRing R] (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun (i : Fin m) => finSum n (fun (j : Fin n) => f i j)) =
      finSum n (fun (j : Fin n) => finSum m (fun (i : Fin m) => f i j)) := by
  induction m with
  | zero =>
    change (0 : R) = finSum n (fun (_ : Fin n) => (0 : R))
    exact (finSum_eq_zero n (fun (_ : Fin n) => (rfl : (0 : R) = 0))).symm
  | succ k ih =>
    have h0 : finSum (k + 1) (fun (i : Fin (k + 1)) => finSum n (fun (j : Fin n) => f i j)) =
        finSum n (fun (j : Fin n) => f ⟨0, Nat.zero_lt_succ k⟩ j) +
        finSum k (fun (i : Fin k) => finSum n (fun (j : Fin n) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)) := rfl
    rw [h0, ih (fun (i : Fin k) (j : Fin n) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j), ← finSum_add]
    apply finSum_congr n; intro j; rfl
theorem finSum_snoc {R : Type} [CommRing R] (n : Nat) (f : Fin (n + 1) → R) :
    finSum (n + 1) f = finSum n (fun (i : Fin n) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ := by
  induction n with
  | zero =>
    change f ⟨0, Nat.zero_lt_succ 0⟩ + 0 = 0 + f ⟨0, Nat.zero_lt_succ 0⟩
    rw [add_zero, zero_add]
  | succ k ih =>
    have h1 : finSum (k + 2) f = f ⟨0, Nat.zero_lt_succ (k + 1)⟩ + finSum (k + 1) (fun (i : Fin (k + 1)) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl
    have h2 : finSum (k + 1) (fun (i : Fin (k + 1)) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        f ⟨0, Nat.zero_lt_succ (k + 1)⟩ + finSum k (fun (i : Fin k) => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) := rfl
    rw [h1, ih (fun (i : Fin (k + 1)) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), h2, ← add_assoc]
theorem finSum_single {R : Type} [CommRing R] (n k : Nat) (hk : k < n) (f : Fin n → R)
    (hz : ∀ (i : Fin n), i.val ≠ k → f i = 0) : finSum n f = f ⟨k, hk⟩ := by
  induction n generalizing k with
  | zero => exfalso; omega
  | succ m ih =>
    cases k with
    | zero =>
      have h0 : finSum (m + 1) f = f ⟨0, Nat.zero_lt_succ m⟩ + finSum m (fun (i : Fin m) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl
      rw [h0, finSum_eq_zero m (fun (i : Fin m) => hz ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (by dsimp only; omega)), add_zero]
    | succ k' =>
      have h0 : finSum (m + 1) f = f ⟨0, Nat.zero_lt_succ m⟩ + finSum m (fun (i : Fin m) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl
      rw [h0, hz ⟨0, Nat.zero_lt_succ m⟩ (by dsimp only; omega), zero_add]
      exact ih k' (by omega) (fun (i : Fin m) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun (i : Fin m) (hne : i.val ≠ k') => hz ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (by dsimp only; omega))
theorem finSum_extend {R : Type} [CommRing R] (n p : Nat) (f : Nat → R) (hz : ∀ (k : Nat), n ≤ k → f k = 0) :
    finSum (n + p) (fun (i : Fin (n + p)) => f i.val) = finSum n (fun (i : Fin n) => f i.val) := by
  induction p with | zero => rfl | succ m ih =>
    have h1 : n + (m + 1) = (n + m) + 1 := rfl; rw [h1, finSum_snoc, ih, hz (n + m) (by omega), add_zero]

theorem zero_lt_one {R : Type} [LinearOrderedCommRing R] : (0 : R) < 1 := LinearOrderedCommRing.zero_lt_one
theorem le_iff_lt_or_eq {R : Type} [LinearOrderedCommRing R] (a b : R) : a ≤ b ↔ a < b ∨ a = b := LinearOrderedCommRing.le_iff_lt_or_eq a b
theorem lt_irrefl {R : Type} [LinearOrderedCommRing R] (a : R) : ¬ (a < a) := LinearOrderedCommRing.lt_irrefl a
theorem lt_trans {R : Type} [LinearOrderedCommRing R] {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := LinearOrderedCommRing.lt_trans a b c h1 h2
theorem lt_total {R : Type} [LinearOrderedCommRing R] (a b : R) : a < b ∨ a = b ∨ b < a := LinearOrderedCommRing.lt_total a b
theorem add_lt_add_left {R : Type} [LinearOrderedCommRing R] {a b : R} (h : a < b) (c : R) : c + a < c + b := LinearOrderedCommRing.add_lt_add_left a b c h
theorem mul_pos {R : Type} [LinearOrderedCommRing R] {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := LinearOrderedCommRing.mul_pos a b ha hb
theorem le_refl {R : Type} [LinearOrderedCommRing R] (a : R) : a ≤ a := (le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt {R : Type} [LinearOrderedCommRing R] {a b : R} (h : a < b) : a ≤ b := (le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem ne_of_gt {R : Type} [LinearOrderedCommRing R] {a b : R} (h : a < b) : b ≠ a := fun heq => by rw [heq] at h; exact lt_irrefl a h
theorem not_lt_of_le {R : Type} [LinearOrderedCommRing R] {a b : R} (h : a ≤ b) : ¬ (b < a) := by
  intro hba; rcases (le_iff_lt_or_eq a b).mp h with hab | rfl
  · exact lt_irrefl a (lt_trans hab hba)
  · exact lt_irrefl a hba
theorem le_trans {R : Type} [LinearOrderedCommRing R] {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (le_iff_lt_or_eq a b).mp h1 with h1' | rfl
  · rcases (le_iff_lt_or_eq b c).mp h2 with h2' | rfl
    · exact le_of_lt (lt_trans h1' h2')
    · exact le_of_lt h1'
  · exact h2
theorem lt_of_lt_of_le {R : Type} [LinearOrderedCommRing R] {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (le_iff_lt_or_eq b c).mp h2 with h2' | rfl
  · exact lt_trans h1 h2'
  · exact h1
theorem lt_of_le_of_lt {R : Type} [LinearOrderedCommRing R] {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (le_iff_lt_or_eq a b).mp h1 with h1' | rfl
  · exact lt_trans h1' h2
  · exact h2
theorem le_total {R : Type} [LinearOrderedCommRing R] (a b : R) : a ≤ b ∨ b ≤ a := by
  rcases lt_total a b with h | rfl | h
  · exact Or.inl (le_of_lt h)
  · exact Or.inl (le_refl a)
  · exact Or.inr (le_of_lt h)
theorem add_lt_add_right {R : Type} [LinearOrderedCommRing R] {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c
theorem add_le_add_left {R : Type} [LinearOrderedCommRing R] {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  rcases (le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt (add_lt_add_left hlt c)
  · exact le_refl (c + a)
theorem add_le_add_right {R : Type} [LinearOrderedCommRing R] {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c
theorem add_le_add {R : Type} [LinearOrderedCommRing R] {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
theorem sub_pos_iff {R : Type} [LinearOrderedCommRing R] (a b : R) : 0 < b - a ↔ a < b := by
  constructor
  · intro h; have h1 := add_lt_add_right h a; rw [zero_add, sub_add_cancel] at h1; exact h1
  · intro h; have h1 := add_lt_add_right h (-a); rw [add_neg, ← sub_eq_add_neg] at h1; exact h1
theorem sub_nonneg_iff {R : Type} [LinearOrderedCommRing R] (a b : R) : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h; have h1 := add_le_add_right h a; rw [zero_add, sub_add_cancel] at h1; exact h1
  · intro h; have h1 := add_le_add_right h (-a); rw [add_neg, ← sub_eq_add_neg] at h1; exact h1
theorem neg_pos_of_neg {R : Type} [LinearOrderedCommRing R] {a : R} (h : a < 0) : 0 < -a := by
  have h1 := add_lt_add_right h (-a); rw [add_neg, zero_add] at h1; exact h1
theorem neg_lt_zero_of_pos {R : Type} [LinearOrderedCommRing R] {a : R} (h : 0 < a) : -a < 0 := by
  have h1 := add_lt_add_right h (-a); rw [zero_add, add_neg] at h1; exact h1
theorem neg_nonneg_of_nonpos {R : Type} [LinearOrderedCommRing R] {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := add_le_add_right h (-a); rw [add_neg, zero_add] at h1; exact h1
theorem mul_lt_mul_of_pos_left {R : Type} [LinearOrderedCommRing R] {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply (sub_pos_iff (c * a) (c * b)).mp; rw [← mul_sub]; exact mul_pos hc ((sub_pos_iff a b).mpr h)
theorem mul_lt_mul_of_pos_right {R : Type} [LinearOrderedCommRing R] {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc
theorem mul_le_mul_of_nonneg_left {R : Type} [LinearOrderedCommRing R] {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rcases (le_iff_lt_or_eq 0 c).mp hc with hcp | hcz
  · rcases (le_iff_lt_or_eq a b).mp h with hlt | rfl
    · exact le_of_lt (mul_lt_mul_of_pos_left hlt hcp)
    · exact le_refl (c * a)
  · rw [← hcz, zero_mul, zero_mul]; exact le_refl 0
theorem mul_le_mul_of_nonneg_right {R : Type} [LinearOrderedCommRing R] {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc
theorem mul_nonneg {R : Type} [LinearOrderedCommRing R] {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h1 := mul_le_mul_of_nonneg_left hb ha; rw [mul_zero] at h1; exact h1
theorem sq_nonneg {R : Type} [LinearOrderedCommRing R] (a : R) : 0 ≤ a * a := by
  rcases le_total (0 : R) a with ha | ha
  · exact mul_nonneg ha ha
  · rw [← sq_neg a]; exact mul_nonneg (neg_nonneg_of_nonpos ha) (neg_nonneg_of_nonpos ha)
theorem sq_pos_of_ne_zero {R : Type} [LinearOrderedCommRing R] {a : R} (ha : a ≠ 0) : 0 < a * a := by
  rcases lt_total (0 : R) a with hp | heq | hn
  · exact mul_pos hp hp
  · exact absurd heq.symm ha
  · rw [← sq_neg a]; exact mul_pos (neg_pos_of_neg hn) (neg_pos_of_neg hn)
theorem pow_nonneg {R : Type} [LinearOrderedCommRing R] {a : R} (ha : 0 ≤ a) (n : Nat) : 0 ≤ pow a n := by
  induction n with | zero => exact le_of_lt zero_lt_one | succ k ih => rw [pow_succ]; exact mul_nonneg ih ha
theorem mul_ne_zero {R : Type} [LinearOrderedCommRing R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  rcases lt_total (0 : R) a with ha1 | rfl | ha2
  · rcases lt_total (0 : R) b with hb1 | rfl | hb2
    · exact ne_of_gt (mul_pos ha1 hb1)
    · exact absurd rfl hb
    · have h : 0 < -(a * b) := by rw [← mul_neg]; exact mul_pos ha1 (neg_pos_of_neg hb2)
      intro heq; rw [heq, neg_zero] at h; exact lt_irrefl 0 h
  · exact absurd rfl ha
  · rcases lt_total (0 : R) b with hb1 | rfl | hb2
    · have h : 0 < -(a * b) := by rw [← neg_mul]; exact mul_pos (neg_pos_of_neg ha2) hb1
      intro heq; rw [heq, neg_zero] at h; exact lt_irrefl 0 h
    · exact absurd rfl hb
    · rw [← neg_neg (a * b), ← neg_mul a b, ← mul_neg (-a) b]; exact ne_of_gt (mul_pos (neg_pos_of_neg ha2) (neg_pos_of_neg hb2))
theorem mul_eq_zero {R : Type} [LinearOrderedCommRing R] {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · by_cases hb : b = 0
    · exact Or.inr hb
    · exact absurd h (mul_ne_zero ha hb)
theorem pow_eq_zero {R : Type} [LinearOrderedCommRing R] {a : R} (n : Nat) (hn : 0 < n) (h : pow a n = 0) : a = 0 := by
  induction n with
  | zero => exfalso; omega
  | succ k ih =>
    cases k with
    | zero => rw [pow_one] at h; exact h
    | succ m =>
      rw [pow_succ] at h
      rcases mul_eq_zero h with hk | ha
      · exact ih (by omega) hk
      · exact ha
theorem nonneg_of_mul_pos_nonneg {R : Type} [LinearOrderedCommRing R] {c a : R} (hc : 0 < c) (h : 0 ≤ c * a) : 0 ≤ a := by
  rcases le_total (0 : R) a with ha | ha
  · exact ha
  · rcases (le_iff_lt_or_eq a 0).mp ha with hlt | rfl
    · have hp : 0 < -(c * a) := by rw [← mul_neg]; exact mul_pos hc (neg_pos_of_neg hlt)
      have hneg : c * a < 0 := by have h1 := neg_lt_zero_of_pos hp; rw [neg_neg] at h1; exact h1
      exact absurd hneg (not_lt_of_le h)
    · exact le_refl 0
theorem le_of_mul_pos_le {R : Type} [LinearOrderedCommRing R] {c a b : R} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have hsub : 0 ≤ c * (b - a) := by rw [mul_sub]; exact (sub_nonneg_iff (c * a) (c * b)).mpr h
  exact (sub_nonneg_iff a b).mp (nonneg_of_mul_pos_nonneg hc hsub)
theorem pow_lt_pow {R : Type} [LinearOrderedCommRing R] {a b : R} (n : Nat) (hn : 0 < n) (hb : 0 ≤ b) (hba : b < a) :
    pow b n < pow a n := by
  induction n with
  | zero => exfalso; omega
  | succ k ih =>
    cases k with
    | zero => rw [pow_one, pow_one]; exact hba
    | succ m =>
      have ha := lt_of_le_of_lt hb hba
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hba) (pow_nonneg hb (m + 1))
      have h3 := mul_lt_mul_of_pos_right (ih (by omega)) ha
      rw [pow_succ, pow_succ]; exact lt_of_le_of_lt h2 h3
theorem le_of_pow_le_pow {R : Type} [LinearOrderedCommRing R] {a b : R} (n : Nat) (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : pow a n ≤ pow b n) : a ≤ b := by
  rcases le_total a b with hab | hba
  · exact hab
  · rcases (le_iff_lt_or_eq b a).mp hba with hlt | rfl
    · exact absurd (pow_lt_pow n hn hb hlt) (not_lt_of_le h)
    · exact le_refl b
theorem ofNat_nonneg {R : Type} [LinearOrderedCommRing R] (n : Nat) : (0 : R) ≤ ofNat n := by
  induction n with | zero => exact le_refl 0 | succ k ih => rw [ofNat_succ]; have h0 := add_le_add ih (le_of_lt (zero_lt_one (R := R))); rw [add_zero] at h0; exact h0
theorem ofNat_pos {R : Type} [LinearOrderedCommRing R] {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n := by
  cases n with | zero => exfalso; omega | succ k => rw [ofNat_succ]; have h1 := add_le_add_right (ofNat_nonneg (R := R) k) 1; rw [zero_add] at h1; exact lt_of_lt_of_le zero_lt_one h1
theorem ofNat_lt_ofNat {R : Type} [LinearOrderedCommRing R] {a b : Nat} (h : a < b) : (ofNat a : R) < ofNat b := by
  have hd : b = a + (b - a) := by omega
  rw [hd, ofNat_add]
  have hlt := add_lt_add_left (ofNat_pos (R := R) (n := b - a) (by omega)) (ofNat a); rw [add_zero] at hlt; exact hlt
theorem eq_zero_of_two_mul_eq_zero {R : Type} [LinearOrderedCommRing R] {a : R} (h : ofNat 2 * a = 0) : a = 0 := by
  rcases mul_eq_zero h with h2 | ha
  · exact absurd h2 (ne_of_gt (ofNat_pos (R := R) (by omega)))
  · exact ha
theorem finSum_nonneg {R : Type} [LinearOrderedCommRing R] (n : Nat) {f : Fin n → R} (h : ∀ (i : Fin n), 0 ≤ f i) : 0 ≤ finSum n f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    unfold finSum
    have ha := add_le_add (h ⟨0, Nat.zero_lt_succ k⟩) (ih (fun (i : Fin k) => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
    rw [add_zero] at ha; exact ha
theorem nonneg_add_eq_zero_left {R : Type} [LinearOrderedCommRing R] {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) : a = 0 := by
  have hle : a ≤ 0 := by have h1 := add_le_add_left hb a; rw [add_zero, hab] at h1; exact h1
  rcases (le_iff_lt_or_eq a 0).mp hle with hlt | heq
  · exact absurd hlt (not_lt_of_le ha)
  · exact heq
theorem finSum_eq_zero_of_nonneg {R : Type} [LinearOrderedCommRing R] (n : Nat) {f : Fin n → R}
    (h : ∀ (i : Fin n), 0 ≤ f i) (hz : finSum n f = 0) : ∀ (i : Fin n), f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    intro i; unfold finSum at hz
    have hf0 := nonneg_add_eq_zero_left (h ⟨0, Nat.zero_lt_succ k⟩)
      (finSum_nonneg k (fun (j : Fin k) => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) hz
    have hrest : finSum k (fun (j : Fin k) => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = 0 := by rw [hf0, zero_add] at hz; exact hz
    cases hval : i.val with
    | zero => have hi : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hval; rw [hi]; exact hf0
    | succ m =>
      have hm : m < k := by have hl : i.val < k + 1 := i.isLt; omega
      have hi : i = ⟨m + 1, Nat.succ_lt_succ hm⟩ := Fin.ext hval
      rw [hi]; exact ih (fun (j : Fin k) => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) hrest ⟨m, hm⟩
theorem sum_sq_eq_zero {R : Type} [LinearOrderedCommRing R] (n : Nat) (f : Fin n → R)
    (h : finSum n (fun (i : Fin n) => f i * f i) = 0) : ∀ (i : Fin n), f i = 0 := by
  intro i
  rcases mul_eq_zero (finSum_eq_zero_of_nonneg n (fun (j : Fin n) => sq_nonneg (f j)) h i) with h1 | h2
  · exact h1
  · exact h2

-- Univariate root-vanishing via Horner division
def evalUni {R : Type} [CommRing R] (d : Nat) (c : Nat → R) (x : R) : R :=
  finSum (d + 1) (fun (i : Fin (d + 1)) => c i.val * pow x i.val)
private def qRev {R : Type} [CommRing R] (d : Nat) (c : Nat → R) (r : R) : Nat → R
  | 0 => c (d + 1) | m + 1 => c (d - m) + r * qRev d c r m
private def hornerQ {R : Type} [CommRing R] (d : Nat) (c : Nat → R) (r : R) (i : Nat) : R := qRev d c r (d - i)
private theorem hornerQ_top {R : Type} [CommRing R] (d : Nat) (c : Nat → R) (r : R) : hornerQ d c r d = c (d + 1) := by
  unfold hornerQ; have hd : d - d = 0 := Nat.sub_self d; rw [hd]; rfl
private theorem hornerQ_step {R : Type} [CommRing R] (d : Nat) (c : Nat → R) (r : R) (k : Nat) (hk : k < d) :
    hornerQ d c r k - r * hornerQ d c r (k + 1) = c (k + 1) := by
  unfold hornerQ; have hd : d - k = (d - (k + 1)) + 1 := by omega
  have hd2 : d - (d - (k + 1)) = k + 1 := by omega
  have hstep : qRev d c r (d - (k + 1) + 1) = c (d - (d - (k + 1))) + r * qRev d c r (d - (k + 1)) := rfl
  rw [hd, hstep, hd2, add_sub_cancel]

private theorem evalUni_sub_evalUni {R : Type} [CommRing R] (d : Nat) (c : Nat → R) (r x : R) :
    evalUni (d + 1) c x - evalUni (d + 1) c r = (x - r) * evalUni d (hornerQ d c r) x := by
  have htel (y : R) : (y - r) * evalUni d (hornerQ d c r) y = evalUni (d + 1) c y - (c 0 + r * hornerQ d c r 0) := by
    unfold evalUni
    have hmul : (y - r) * finSum (d + 1) (fun (i : Fin (d + 1)) => hornerQ d c r i.val * pow y i.val) =
        finSum (d + 1) (fun (i : Fin (d + 1)) => hornerQ d c r i.val * pow y (i.val + 1)) -
        finSum (d + 1) (fun (i : Fin (d + 1)) => (r * hornerQ d c r i.val) * pow y i.val) := by
      rw [sub_mul, ← finSum_mul_left (d + 1) y, ← finSum_mul_left (d + 1) r]
      have h1 : finSum (d + 1) (fun (i : Fin (d + 1)) => y * (hornerQ d c r i.val * pow y i.val)) =
          finSum (d + 1) (fun (i : Fin (d + 1)) => hornerQ d c r i.val * pow y (i.val + 1)) := by
        apply finSum_congr (d + 1); intro i
        rw [mul_left_comm y _ (pow y i.val), mul_comm y (pow y i.val), ← pow_succ]
      have h2 : finSum (d + 1) (fun (i : Fin (d + 1)) => r * (hornerQ d c r i.val * pow y i.val)) =
          finSum (d + 1) (fun (i : Fin (d + 1)) => (r * hornerQ d c r i.val) * pow y i.val) := by
        apply finSum_congr (d + 1); intro i; rw [mul_assoc]
      rw [h1, h2]
    rw [hmul, finSum_snoc d (fun (i : Fin (d + 1)) => hornerQ d c r i.val * pow y (i.val + 1)), hornerQ_top]
    have hsnd : finSum (d + 1) (fun (i : Fin (d + 1)) => (r * hornerQ d c r i.val) * pow y i.val) =
        r * hornerQ d c r 0 + finSum d (fun (i : Fin d) => (r * hornerQ d c r (i.val + 1)) * pow y (i.val + 1)) := by
      have h1 : finSum (d + 1) (fun (i : Fin (d + 1)) => (r * hornerQ d c r i.val) * pow y i.val) =
          (r * hornerQ d c r 0) * pow y 0 + finSum d (fun (i : Fin d) => (r * hornerQ d c r (i.val + 1)) * pow y (i.val + 1)) := rfl
      rw [h1, pow_zero, mul_one]
    rw [hsnd]
    have hmid : finSum d (fun (i : Fin d) => hornerQ d c r i.val * pow y (i.val + 1)) -
        finSum d (fun (i : Fin d) => (r * hornerQ d c r (i.val + 1)) * pow y (i.val + 1)) =
        finSum d (fun (i : Fin d) => c (i.val + 1) * pow y (i.val + 1)) := by
      have hneg1 : ∀ (z : R), -z = (-1 : R) * z := fun z => by rw [neg_mul, one_mul]
      rw [sub_eq_add_neg, hneg1 (finSum d (fun (i : Fin d) => (r * hornerQ d c r (i.val + 1)) * pow y (i.val + 1))),
          ← finSum_mul_left d (-1 : R), ← finSum_add]
      apply finSum_congr d; intro i
      rw [neg_mul (1 : R), one_mul, ← neg_mul, ← add_mul, ← sub_eq_add_neg, hornerQ_step d c r i.val i.isLt]
    have hdiff : (finSum d (fun (i : Fin d) => hornerQ d c r i.val * pow y (i.val + 1)) + c (d + 1) * pow y (d + 1)) -
        (r * hornerQ d c r 0 + finSum d (fun (i : Fin d) => (r * hornerQ d c r (i.val + 1)) * pow y (i.val + 1))) =
        (finSum d (fun (i : Fin d) => c (i.val + 1) * pow y (i.val + 1)) + c (d + 1) * pow y (d + 1)) - r * hornerQ d c r 0 := by
      rw [← hmid, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_distrib, add_comm (-(r * hornerQ d c r 0)),
          add_assoc, add_left_comm (c (d + 1) * pow y (d + 1)), ← add_assoc (finSum d _),
          ← add_assoc (finSum d _ + (-finSum d _)) (c (d + 1) * pow y (d + 1)) (-(r * hornerQ d c r 0))]
    rw [hdiff]
    have hsplit : finSum (d + 2) (fun (i : Fin (d + 2)) => c i.val * pow y i.val) =
        c 0 + (finSum d (fun (i : Fin d) => c (i.val + 1) * pow y (i.val + 1)) + c (d + 1) * pow y (d + 1)) := by
      have h1 : finSum (d + 2) (fun (i : Fin (d + 2)) => c i.val * pow y i.val) =
          c 0 * pow y 0 + finSum (d + 1) (fun (i : Fin (d + 1)) => c (i.val + 1) * pow y (i.val + 1)) := rfl
      rw [h1, pow_zero, mul_one, finSum_snoc d (fun (i : Fin (d + 1)) => c (i.val + 1) * pow y (i.val + 1))]
    rw [hsplit, sub_eq_add_neg, sub_eq_add_neg, neg_add_distrib]
    rw [← add_assoc (c 0 + _) (-c 0) (-(r * hornerQ d c r 0)), add_assoc (c 0) _ (-c 0),
        add_comm _ (-c 0), ← add_assoc (c 0) (-c 0), add_neg, zero_add]
  have hr : (0 : R) = evalUni (d + 1) c r - (c 0 + r * hornerQ d c r 0) := by have h0 := htel r; rw [sub_self, zero_mul] at h0; exact h0
  have hcr : evalUni (d + 1) c r = c 0 + r * hornerQ d c r 0 := by
    have h1 : (0 : R) + (c 0 + r * hornerQ d c r 0) =
        (evalUni (d + 1) c r - (c 0 + r * hornerQ d c r 0)) + (c 0 + r * hornerQ d c r 0) := by rw [← hr]
    rw [zero_add, sub_add_cancel] at h1; exact h1.symm
  rw [htel x, hcr]

theorem poly_zero_of_all_zero {R : Type} [LinearOrderedCommRing R] (d : Nat) (c : Nat → R)
    (hz : ∀ (x : R), evalUni d c x = 0) : ∀ (i : Nat), i ≤ d → c i = 0 := by
  suffices hnat : ∀ (d' : Nat) (c' : Nat → R),
      (∀ (k : Nat), k ≤ d' → evalUni d' c' (ofNat k) = 0) → ∀ (i : Nat), i ≤ d' → c' i = 0 from
    hnat d c (fun (k : Nat) (_ : k ≤ d) => hz (ofNat k))
  intro d'
  induction d' with
  | zero =>
    intro c' hk i hi
    have hi0 : i = 0 := by omega
    rw [hi0]
    have h0 := hk 0 (Nat.le_refl 0); change c' 0 * pow (ofNat 0) 0 + 0 = 0 at h0
    rw [pow_zero, mul_one, add_zero] at h0; exact h0
  | succ m ih =>
    intro c' hk i hi; let r : R := ofNat (m + 1); let q : Nat → R := hornerQ m c' r
    have hq_roots : ∀ (k : Nat), k ≤ m → evalUni m q (ofNat k) = 0 := by
      intro k hkm; have hsub := evalUni_sub_evalUni m c' r (ofNat k)
      rw [hk k (by omega), hk (m + 1) (Nat.le_refl (m + 1)), sub_self] at hsub
      rcases mul_eq_zero hsub.symm with hne | hq0
      · exfalso; have h0 := (sub_pos_iff (ofNat k) r).mpr (ofNat_lt_ofNat (R := R) (by omega))
        have h1 : -((ofNat k : R) - r) = -(0 : R) := by rw [hne]
        rw [sub_eq_add_neg, neg_add_distrib, neg_neg, add_comm, ← sub_eq_add_neg, neg_zero] at h1
        rw [h1] at h0; exact lt_irrefl 0 h0
      · exact hq0
    have hq0 : ∀ (i : Nat), i ≤ m → hornerQ m c' r i = 0 := ih (hornerQ m c' r) hq_roots
    by_cases him : i = m + 1
    · rw [him, ← hornerQ_top m c' r]; exact hq0 m (Nat.le_refl m)
    · cases i with
      | zero =>
        have hr0 : evalUni (m + 1) c' 0 = c' 0 := by
          unfold evalUni; rw [finSum_single (m + 2) 0 (by omega) _ (fun (j : Fin (m + 2)) (hj : j.val ≠ 0) =>
            by rw [zero_pow j.val (by omega), mul_zero]), pow_zero, mul_one]
        rw [← hr0]; exact hk 0 (by omega)
      | succ i' =>
        have hstep := hornerQ_step m c' r i' (by omega)
        rw [hq0 i' (by omega), hq0 (i' + 1) (by omega), mul_zero, sub_zero] at hstep; exact hstep.symm

end Alg

-- ============================================================================
-- 2. Concrete Instantiations: `Int` and `RatQ`
-- ============================================================================

private theorem int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by rw [Int.mul_comm, Int.mul_add, Int.mul_comm c a, Int.mul_comm c b]
private theorem int_mul_one (a : Int) : a * 1 = a := by rw [Int.mul_comm, Int.one_mul]
private theorem int_zero_mul (a : Int) : 0 * a = 0 := by rw [Int.mul_comm, Int.mul_zero]
private theorem int_mul_right_comm (a b c : Int) : (a * b) * c = (a * c) * b := by rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]
private theorem int_mul4_mid (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc, Int.mul_assoc a c (b * d)]
private theorem int_mul4_swap24 (a b c d : Int) : (a * b) * (c * d) = (a * d) * (c * b) := by
  rw [int_mul4_mid a b c d, int_mul4_mid a d c b, Int.mul_comm b d]
private theorem int_neg_mul (a b : Int) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← int_add_mul]
    have h0 : a + -a = 0 := by omega
    rw [h0, int_zero_mul]
  omega
private theorem int_ofNat_mul (m n : Nat) : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := by
  change (m : Int) * (n : Int) = ((m * n : Nat) : Int)
  induction m with
  | zero =>
    have h0 : ((0 : Nat) : Int) = 0 := by omega
    rw [h0, Nat.zero_mul, h0, int_zero_mul]
  | succ k ih =>
    have hs : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have ha : ((k * n + n : Nat) : Int) = ((k * n : Nat) : Int) + (n : Int) := by omega
    rw [hs, int_add_mul, ih, Int.one_mul, Nat.succ_mul k n, ha]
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
private theorem int_mul_cancel_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := by
    have hs : a - b = a + -b := by omega
    rw [hs, int_add_mul, int_neg_mul]
    omega
  by_cases hab : a = b
  · exact hab
  · exfalso
    by_cases hlt : b < a
    · have hp := int_mul_pos (by omega : 0 < a - b) hc; omega
    · have hp := int_mul_pos (by omega : 0 < b - a) hc
      have hs : b - a = -(a - b) := by omega
      rw [hs, int_neg_mul] at hp
      omega
private theorem int_mul_lt_mul_pos {a b c : Int} (hc : 0 < c) (h : a < b) : a * c < b * c := by
  have hp := int_mul_pos (by omega : 0 < b - a) hc
  have hs : b - a = b + -a := by omega
  rw [hs, int_add_mul, int_neg_mul] at hp
  omega
private theorem int_lt_of_mul_lt_pos {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    by_cases heq : a = b
    · rw [heq] at h; omega
    · have hp := int_mul_pos (by omega : 0 < a - b) hc
      have hs : a - b = a + -b := by omega
      rw [hs, int_add_mul, int_neg_mul] at hp
      omega

instance : CommRing Int where
  zero := (0 : Int)
  one := (1 : Int)
  add_assoc := fun _ _ _ => by omega
  add_comm := fun _ _ => by omega
  zero_add := fun _ => by omega
  neg_add := fun _ => by omega
  sub_eq_add_neg := fun _ _ => by omega
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_add := Int.mul_add

instance : LinearOrderedCommRing Int where
  zero_lt_one := by change (0 : Int) < (1 : Int); omega
  le_iff_lt_or_eq := fun _ _ => by omega
  lt_irrefl := fun _ => by omega
  lt_trans := fun _ _ _ _ _ => by omega
  lt_total := fun _ _ => by omega
  add_lt_add_left := fun _ _ _ _ => by omega
  mul_pos := fun _ _ ha hb => int_mul_pos ha hb

structure QRaw where
  num : Int
  den : Int
  denPos : 0 < den

def QRel (a b : QRaw) : Prop := a.num * b.den = b.num * a.den
private theorem qrel_symm {a b : QRaw} (h : QRel a b) : QRel b a := h.symm
private theorem qrel_trans {a b c : QRaw} (hab : QRel a b) (hbc : QRel b c) : QRel a c := by
  unfold QRel at *; apply int_mul_cancel_pos b.denPos
  calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := int_mul_right_comm _ _ _
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := int_mul_right_comm _ _ _
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = (c.num * a.den) * b.den := int_mul_right_comm _ _ _

abbrev RatQ : Type := Quot QRel
private theorem q_rep (x : RatQ) : ∃ (a : QRaw), Quot.mk QRel a = x :=
  @Quot.ind QRaw QRel (fun (q : RatQ) => ∃ (a : QRaw), Quot.mk QRel a = q) (fun (a : QRaw) => ⟨a, rfl⟩) x
private def liftQ2 {β : Sort u} (f : QRaw → QRaw → β)
    (h1 : ∀ (a₁ : QRaw) (a₂ : QRaw) (b : QRaw), QRel a₁ a₂ → f a₁ b = f a₂ b)
    (h2 : ∀ (a : QRaw) (b₁ : QRaw) (b₂ : QRaw), QRel b₁ b₂ → f a b₁ = f a b₂) : RatQ → RatQ → β :=
  Quot.lift (fun (a : QRaw) => Quot.lift (f a) (fun (b₁ : QRaw) (b₂ : QRaw) (hb : QRel b₁ b₂) => h2 a b₁ b₂ hb))
    (fun (a₁ : QRaw) (a₂ : QRaw) (ha : QRel a₁ a₂) => funext (fun (q : RatQ) =>
      @Quot.ind QRaw QRel
        (fun (q : RatQ) => Quot.lift (f a₁) (fun (b₁ : QRaw) (b₂ : QRaw) (hb : QRel b₁ b₂) => h2 a₁ b₁ b₂ hb) q =
                           Quot.lift (f a₂) (fun (b₁ : QRaw) (b₂ : QRaw) (hb : QRel b₁ b₂) => h2 a₂ b₁ b₂ hb) q)
        (fun (b : QRaw) => h1 a₁ a₂ b ha) q))

private def qZeroRaw : QRaw := ⟨0, 1, by omega⟩
private def qOneRaw : QRaw := ⟨1, 1, by omega⟩
private def qAddRaw (a b : QRaw) : QRaw := ⟨a.num * b.den + b.num * a.den, a.den * b.den, int_mul_pos a.denPos b.denPos⟩
private def qNegRaw (a : QRaw) : QRaw := ⟨-a.num, a.den, a.denPos⟩
private def qMulRaw (a b : QRaw) : QRaw := ⟨a.num * b.num, a.den * b.den, int_mul_pos a.denPos b.denPos⟩
private def qLtRaw (a b : QRaw) : Prop := a.num * b.den < b.num * a.den
private def qLeRaw (a b : QRaw) : Prop := a.num * b.den ≤ b.num * a.den

private theorem qAddRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) : QRel (qAddRaw a₁ b) (qAddRaw a₂ b) := by
  unfold QRel qAddRaw at *; dsimp only
  rw [int_add_mul, int_add_mul, int_mul4_mid a₁.num b.den a₂.den b.den, int_mul4_mid a₂.num b.den a₁.den b.den, h,
      int_mul4_swap24 b.num a₁.den a₂.den b.den, int_mul4_swap24 b.num a₂.den a₁.den b.den, Int.mul_comm a₂.den a₁.den]
private theorem qAddRaw_comm_rel (a b : QRaw) : QRel (qAddRaw a b) (qAddRaw b a) := by
  unfold QRel qAddRaw; dsimp only; rw [Int.mul_comm b.den a.den, Int.add_comm]
private theorem qAddRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) : QRel (qAddRaw a b₁) (qAddRaw a b₂) :=
  qrel_trans (qAddRaw_comm_rel a b₁) (qrel_trans (qAddRaw_wd1 b₁ b₂ a h) (qAddRaw_comm_rel b₂ a))
private theorem qNegRaw_wd (a b : QRaw) (h : QRel a b) : QRel (qNegRaw a) (qNegRaw b) := by
  unfold QRel qNegRaw at *; dsimp only; rw [int_neg_mul, int_neg_mul, h]
private theorem qMulRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) : QRel (qMulRaw a₁ b) (qMulRaw a₂ b) := by
  unfold QRel qMulRaw at *; dsimp only; rw [int_mul4_mid a₁.num b.num a₂.den b.den, int_mul4_mid a₂.num b.num a₁.den b.den, h]
private theorem qMulRaw_comm_rel (a b : QRaw) : QRel (qMulRaw a b) (qMulRaw b a) := by
  unfold QRel qMulRaw; dsimp only; rw [Int.mul_comm b.den a.den, Int.mul_comm a.num b.num]
private theorem qMulRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) : QRel (qMulRaw a b₁) (qMulRaw a b₂) :=
  qrel_trans (qMulRaw_comm_rel a b₁) (qrel_trans (qMulRaw_wd1 b₁ b₂ a h) (qMulRaw_comm_rel b₂ a))
private theorem qLtRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) : qLtRaw a₁ b = qLtRaw a₂ b := by
  apply propext; unfold qLtRaw QRel at *; constructor
  · intro hlt; apply int_lt_of_mul_lt_pos a₁.denPos; have hm := int_mul_lt_mul_pos a₂.denPos hlt
    rw [int_mul_right_comm a₁.num b.den a₂.den, h, int_mul_right_comm a₂.num a₁.den b.den, int_mul_right_comm b.num a₁.den a₂.den] at hm; exact hm
  · intro hlt; apply int_lt_of_mul_lt_pos a₂.denPos; have hm := int_mul_lt_mul_pos a₁.denPos hlt
    rw [int_mul_right_comm a₂.num b.den a₁.den, ← h, int_mul_right_comm a₁.num a₂.den b.den, int_mul_right_comm b.num a₂.den a₁.den] at hm; exact hm
private theorem qLtRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) : qLtRaw a b₁ = qLtRaw a b₂ := by
  apply propext; unfold qLtRaw QRel at *; constructor
  · intro hlt; apply int_lt_of_mul_lt_pos b₁.denPos; have hm := int_mul_lt_mul_pos b₂.denPos hlt
    rw [int_mul_right_comm a.num b₁.den b₂.den, int_mul_right_comm b₁.num a.den b₂.den, h, int_mul_right_comm b₂.num b₁.den a.den] at hm; exact hm
  · intro hlt; apply int_lt_of_mul_lt_pos b₂.denPos; have hm := int_mul_lt_mul_pos b₁.denPos hlt
    rw [int_mul_right_comm a.num b₂.den b₁.den, int_mul_right_comm b₂.num a.den b₁.den, ← h, int_mul_right_comm b₁.num b₂.den a.den] at hm; exact hm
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
private def qAdd : RatQ → RatQ → RatQ := liftQ2 (fun (a : QRaw) (b : QRaw) => Quot.mk QRel (qAddRaw a b)) (fun _ _ _ h => Quot.sound (qAddRaw_wd1 _ _ _ h)) (fun _ _ _ h => Quot.sound (qAddRaw_wd2 _ _ _ h))
private def qNeg : RatQ → RatQ := Quot.lift (fun (a : QRaw) => Quot.mk QRel (qNegRaw a)) (fun _ _ h => Quot.sound (qNegRaw_wd _ _ h))
private def qSub (x y : RatQ) : RatQ := qAdd x (qNeg y)
private def qMul : RatQ → RatQ → RatQ := liftQ2 (fun (a : QRaw) (b : QRaw) => Quot.mk QRel (qMulRaw a b)) (fun _ _ _ h => Quot.sound (qMulRaw_wd1 _ _ _ h)) (fun _ _ _ h => Quot.sound (qMulRaw_wd2 _ _ _ h))
private def qLt : RatQ → RatQ → Prop := liftQ2 qLtRaw qLtRaw_wd1 qLtRaw_wd2
private def qLe : RatQ → RatQ → Prop := liftQ2 qLeRaw qLeRaw_wd1 qLeRaw_wd2

instance : OfNat RatQ 0 := ⟨qZero⟩
instance : OfNat RatQ 1 := ⟨qOne⟩
instance : Add RatQ := ⟨qAdd⟩
instance : Neg RatQ := ⟨qNeg⟩
instance : Sub RatQ := ⟨qSub⟩
instance : Mul RatQ := ⟨qMul⟩
instance : LT RatQ := ⟨qLt⟩
instance : LE RatQ := ⟨qLe⟩

instance : CommRing RatQ where
  zero := qZero
  one := qOne
  add_assoc := fun x y z => by
    rcases q_rep x with ⟨a, rfl⟩; rcases q_rep y with ⟨b, rfl⟩; rcases q_rep z with ⟨c, rfl⟩
    apply Quot.sound; unfold QRel qAddRaw; dsimp only
    simp only [int_add_mul, Int.mul_assoc, Int.add_assoc]
    rw [← Int.mul_assoc a.den c.den, Int.mul_comm a.den c.den, Int.mul_assoc c.den a.den]
    rw [← Int.mul_assoc a.den b.den (a.den * (b.den * c.den)), Int.mul_comm a.den b.den,
        Int.mul_assoc b.den a.den (a.den * (b.den * c.den))]
  add_comm := fun x y => by rcases q_rep x with ⟨a, rfl⟩; rcases q_rep y with ⟨b, rfl⟩; exact Quot.sound (qAddRaw_comm_rel a b)
  zero_add := fun x => by
    rcases q_rep x with ⟨a, rfl⟩; apply Quot.sound; unfold QRel qAddRaw qZeroRaw; dsimp only
    rw [int_zero_mul, int_mul_one, Int.one_mul]
    have h : (0 : Int) + a.num = a.num := by omega
    rw [h]
  neg_add := fun x => by
    rcases q_rep x with ⟨a, rfl⟩; apply Quot.sound; unfold QRel qAddRaw qNegRaw qZeroRaw; dsimp only
    rw [int_neg_mul, int_mul_one, int_zero_mul]; omega
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := fun x y z => by
    rcases q_rep x with ⟨a, rfl⟩; rcases q_rep y with ⟨b, rfl⟩; rcases q_rep z with ⟨c, rfl⟩
    apply Quot.sound; unfold QRel qMulRaw; dsimp only; rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]
  mul_comm := fun x y => by rcases q_rep x with ⟨a, rfl⟩; rcases q_rep y with ⟨b, rfl⟩; exact Quot.sound (qMulRaw_comm_rel a b)
  one_mul := fun x => by
    rcases q_rep x with ⟨a, rfl⟩; apply Quot.sound; unfold QRel qMulRaw qOneRaw; dsimp only; rw [Int.one_mul, Int.one_mul]
  mul_add := fun x y z => by
    rcases q_rep x with ⟨a, rfl⟩; rcases q_rep y with ⟨b, rfl⟩; rcases q_rep z with ⟨c, rfl⟩
    apply Quot.sound; unfold QRel qMulRaw qAddRaw; dsimp only
    rw [int_mul4_mid a.num b.num a.den c.den, int_mul4_mid a.num c.num a.den b.den, Int.mul_comm a.num a.den, ← Int.mul_add,
        Int.mul_assoc a.den a.num (b.num * c.den + c.num * b.den), int_mul4_mid a.den b.den a.den c.den,
        Int.mul_assoc a.den a.den (b.den * c.den), ← Int.mul_assoc (a.num * (b.num * c.den + c.num * b.den)) a.den _,
        Int.mul_comm (a.num * (b.num * c.den + c.num * b.den)) a.den]

instance : LinearOrderedCommRing RatQ where
  zero_lt_one := by change qLtRaw qZeroRaw qOneRaw; unfold qLtRaw qZeroRaw qOneRaw; dsimp only; omega
  le_iff_lt_or_eq := fun x y => by
    rcases q_rep x with ⟨a, rfl⟩; rcases q_rep y with ⟨b, rfl⟩; constructor
    · intro hle; change qLeRaw a b at hle; unfold qLeRaw at hle
      by_cases hlt : a.num * b.den < b.num * a.den
      · exact Or.inl hlt
      · exact Or.inr (Quot.sound (by unfold QRel; omega))
    · intro h; rcases h with hlt | heq
      · change qLtRaw a b at hlt; change qLeRaw a b; unfold qLtRaw at hlt; unfold qLeRaw; omega
      · rw [heq]; change qLeRaw b b; unfold qLeRaw; omega
  lt_irrefl := fun x h => by rcases q_rep x with ⟨a, rfl⟩; change qLtRaw a a at h; unfold qLtRaw at h; omega
  lt_trans := fun x y z h1 h2 => by
    rcases q_rep x with ⟨a, rfl⟩; rcases q_rep y with ⟨b, rfl⟩; rcases q_rep z with ⟨c, rfl⟩
    change qLtRaw a b at h1; change qLtRaw b c at h2; change qLtRaw a c; unfold qLtRaw at *
    apply int_lt_of_mul_lt_pos b.denPos
    have m1 := int_mul_lt_mul_pos c.denPos h1; have m2 := int_mul_lt_mul_pos a.denPos h2
    rw [int_mul_right_comm a.num b.den c.den] at m1; rw [int_mul_right_comm b.num c.den a.den, int_mul_right_comm c.num b.den a.den] at m2; omega
  lt_total := fun x y => by
    rcases q_rep x with ⟨a, rfl⟩; rcases q_rep y with ⟨b, rfl⟩
    change qLtRaw a b ∨ Quot.mk QRel a = Quot.mk QRel b ∨ qLtRaw b a; unfold qLtRaw
    by_cases h1 : a.num * b.den < b.num * a.den
    · exact Or.inl h1
    · by_cases h2 : b.num * a.den < a.num * b.den
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (Quot.sound (by unfold QRel; omega)))
  add_lt_add_left := fun x y z h => by
    rcases q_rep x with ⟨a, rfl⟩; rcases q_rep y with ⟨b, rfl⟩; rcases q_rep z with ⟨c, rfl⟩
    change qLtRaw a b at h; change qLtRaw (qAddRaw c a) (qAddRaw c b); unfold qLtRaw qAddRaw at *; dsimp only at *
    rw [int_add_mul, int_add_mul, int_mul4_mid c.num a.den c.den b.den, int_mul4_mid c.num b.den c.den a.den,
        Int.mul_comm b.den a.den, int_mul4_swap24 a.num c.den c.den b.den, int_mul4_swap24 b.num c.den c.den a.den]
    have hm := int_mul_lt_mul_pos (int_mul_pos c.denPos c.denPos) h; omega
  mul_pos := fun x y ha hb => by
    rcases q_rep x with ⟨a, rfl⟩; rcases q_rep y with ⟨b, rfl⟩
    change qLtRaw qZeroRaw a at ha; change qLtRaw qZeroRaw b at hb; change qLtRaw qZeroRaw (qMulRaw a b)
    unfold qLtRaw qMulRaw qZeroRaw at *; dsimp only at *
    have h1 : 0 < a.num := by rw [int_zero_mul, int_mul_one] at ha; exact ha
    have h2 : 0 < b.num := by rw [int_zero_mul, int_mul_one] at hb; exact hb
    rw [int_zero_mul, int_mul_one]; exact int_mul_pos h1 h2


open Alg

private theorem two_mul {R : Type} [CommRing R] (x : R) : ofNat 2 * x = x + x := by
  rw [ofNat_two, add_mul, one_mul]

private theorem add_nonneg {R : Type} [LinearOrderedCommRing R] {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb; rw [add_zero] at h; exact h

private theorem pow_pos {R : Type} [LinearOrderedCommRing R] {a : R} (ha : 0 < a) (n : Nat) : 0 < pow a n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => rw [pow_succ]; exact mul_pos ih ha

private theorem mul_le_mul_nonneg {R : Type} [LinearOrderedCommRing R] {a b c d : R}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd (le_trans ha hab))

def eqMask {R : Type} [CommRing R] : Nat → Nat → R
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | m + 1, n + 1 => eqMask m n

theorem eqMask_self {R : Type} [CommRing R] (n : Nat) : (eqMask n n : R) = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem eqMask_ne {R : Type} [CommRing R] {m n : Nat} (h : m ≠ n) : (eqMask m n : R) = 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact absurd rfl h
    | succ k => rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ l => exact ih (by omega)

-- ============================================================================
-- Section 3: Open Problem 6 Counterexample in P^7
-- ============================================================================
section OpenProblem6

def vec4 {R : Type} (x0 x1 x2 x3 : R) (j : Fin 4) : R :=
  match j.val with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | _ => x3

def betaExp (i : Fin 8) (j : Fin 4) : Nat :=
  match i.val, j.val with
  | 0, 0 => 0  | 0, 1 => 1 | 0, 2 => 0 | 0, _ => 11
  | 1, 0 => 10 | 1, 1 => 1 | 1, 2 => 0 | 1, _ => 1
  | 2, 0 => 2  | 2, 1 => 1 | 2, 2 => 2 | 2, _ => 7
  | 3, 0 => 8  | 3, 1 => 1 | 3, 2 => 2 | 3, _ => 1
  | 4, 0 => 10 | 4, 1 => 2 | 4, 2 => 0 | 4, _ => 0
  | 5, 0 => 0  | 5, 1 => 0 | 5, 2 => 2 | 5, _ => 10
  | 6, 0 => 1  | 6, 1 => 1 | 6, 2 => 0 | 6, _ => 10
  | _, 0 => 3  | _, 1 => 1 | _, 2 => 2 | _, _ => 6

theorem betaExp_deg (i : Fin 8) :
    betaExp i ⟨0, by omega⟩ + betaExp i ⟨1, by omega⟩ + betaExp i ⟨2, by omega⟩ + betaExp i ⟨3, by omega⟩ = 12 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | n + 8 => exfalso; omega

private def betaKey (i : Fin 8) : Nat :=
  2 * betaExp i ⟨0, by omega⟩ + betaExp i ⟨1, by omega⟩

private def invBetaKey : Nat → Nat
  | 1 => 0 | 21 => 1 | 5 => 2 | 17 => 3 | 22 => 4 | 0 => 5 | 3 => 6 | _ => 7

private theorem invBetaKey_left (i : Fin 8) : invBetaKey (betaKey i) = i.val := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | n + 8 => exfalso; omega

theorem betaExpW0_distinct (i1 : Fin 8) (i2 : Fin 8)
    (h0 : betaExp i1 ⟨0, by omega⟩ = betaExp i2 ⟨0, by omega⟩)
    (h1 : betaExp i1 ⟨1, by omega⟩ = betaExp i2 ⟨1, by omega⟩) : i1 = i2 := by
  apply Fin.ext
  rw [← invBetaKey_left i1, ← invBetaKey_left i2]
  unfold betaKey
  rw [h0, h1]

theorem betaExp_distinct (i1 : Fin 8) (i2 : Fin 8)
    (h : ∀ (j : Fin 4), betaExp i1 j = betaExp i2 j) : i1 = i2 :=
  betaExpW0_distinct i1 i2 (h ⟨0, by omega⟩) (h ⟨1, by omega⟩)

def mB {R : Type} [CommRing R] (x : Fin 4 → R) (i : Fin 8) : R :=
  pow (x ⟨0, by omega⟩) (betaExp i ⟨0, by omega⟩) *
  pow (x ⟨1, by omega⟩) (betaExp i ⟨1, by omega⟩) *
  pow (x ⟨2, by omega⟩) (betaExp i ⟨2, by omega⟩) *
  pow (x ⟨3, by omega⟩) (betaExp i ⟨3, by omega⟩)

private def op6Pow (i : Fin 8) : Nat :=
  match i.val with | 0 => 2 | 1 => 12 | 2 => 4 | 3 => 10 | 4 => 14 | 5 => 0 | 6 => 3 | _ => 5

private def op6Coeff {R : Type} [CommRing R] (c : Fin 8 → R) : Nat → R
  | 0 => c ⟨5, by omega⟩ | 2 => c ⟨0, by omega⟩ | 3 => c ⟨6, by omega⟩ | 4 => c ⟨2, by omega⟩
  | 5 => c ⟨7, by omega⟩ | 10 => c ⟨3, by omega⟩ | 12 => c ⟨1, by omega⟩ | 14 => c ⟨4, by omega⟩ | _ => 0

private theorem mB_curve {R : Type} [CommRing R] (t : R) (i : Fin 8) :
    mB (vec4 t (t * t) 1 1) i = pow t (op6Pow i) := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => change pow t 0 * pow (t * t) 1 * pow 1 0 * pow 1 11 = pow t 2; simp only [pow_zero, pow_one, one_pow, one_mul, mul_one, pow_two]
  | 1 => change pow t 10 * pow (t * t) 1 * pow 1 0 * pow 1 1 = pow t 12; simp only [pow_one, one_pow, mul_one]; rw [← pow_two, ← pow_add]
  | 2 => change pow t 2 * pow (t * t) 1 * pow 1 2 * pow 1 7 = pow t 4; simp only [pow_one, one_pow, mul_one]; rw [← pow_two, ← pow_add]
  | 3 => change pow t 8 * pow (t * t) 1 * pow 1 2 * pow 1 1 = pow t 10; simp only [pow_one, one_pow, mul_one]; rw [← pow_two, ← pow_add]
  | 4 => change pow t 10 * pow (t * t) 2 * pow 1 0 * pow 1 0 = pow t 14; simp only [one_pow, mul_one]; rw [← pow_two, pow_mul_exp, ← pow_add]
  | 5 => change pow t 0 * pow (t * t) 0 * pow 1 2 * pow 1 10 = pow t 0; simp only [pow_zero, one_pow, mul_one]
  | 6 => change pow t 1 * pow (t * t) 1 * pow 1 0 * pow 1 10 = pow t 3; simp only [pow_one, one_pow, mul_one]; rw [← pow_two t, mul_comm t (pow t 2), ← pow_succ t 2]
  | 7 => change pow t 3 * pow (t * t) 1 * pow 1 2 * pow 1 6 = pow t 5; simp only [pow_one, one_pow, mul_one]; rw [← pow_two, ← pow_add]
  | n + 8 => exfalso; omega

theorem op6_W0_nondegenerate {R : Type} [LinearOrderedCommRing R] (c : Fin 8 → R)
    (hz : ∀ (x0 : R) (x1 : R) (x2 : R),
      finSum 8 (fun (i : Fin 8) => c i * mB (vec4 x0 x1 x2 x2) i) = 0) :
    ∀ (i : Fin 8), c i = 0 := by
  have hev : ∀ (t : R), evalUni 14 (op6Coeff c) t = 0 := by
    intro t
    have hpt := hz t (t * t) 1
    have hc : finSum 8 (fun (i : Fin 8) => c i * mB (vec4 t (t * t) 1 1) i) = evalUni 14 (op6Coeff c) t := by
      have hmc : finSum 8 (fun (i : Fin 8) => c i * mB (vec4 t (t * t) 1 1) i) =
          finSum 8 (fun (i : Fin 8) => c i * pow t (op6Pow i)) := by
        apply finSum_congr 8; intro i; rw [mB_curve t i]
      have hL : finSum 8 (fun (i : Fin 8) => c i * pow t (op6Pow i)) =
          c ⟨0, by omega⟩ * pow t 2 + (c ⟨1, by omega⟩ * pow t 12 + (c ⟨2, by omega⟩ * pow t 4 +
            (c ⟨3, by omega⟩ * pow t 10 + (c ⟨4, by omega⟩ * pow t 14 + (c ⟨5, by omega⟩ * pow t 0 +
              (c ⟨6, by omega⟩ * pow t 3 + (c ⟨7, by omega⟩ * pow t 5 + 0))))))) := rfl
      have hR : evalUni 14 (op6Coeff c) t =
          c ⟨5, by omega⟩ * pow t 0 + (0 * pow t 1 + (c ⟨0, by omega⟩ * pow t 2 + (c ⟨6, by omega⟩ * pow t 3 +
            (c ⟨2, by omega⟩ * pow t 4 + (c ⟨7, by omega⟩ * pow t 5 + (0 * pow t 6 + (0 * pow t 7 +
              (0 * pow t 8 + (0 * pow t 9 + (c ⟨3, by omega⟩ * pow t 10 + (0 * pow t 11 +
                (c ⟨1, by omega⟩ * pow t 12 + (0 * pow t 13 + (c ⟨4, by omega⟩ * pow t 14 + 0)))))))))))))) := rfl
      rw [hmc, hL, hR]
      simp only [zero_mul, add_zero, zero_add]
      rw [add_left_comm (c ⟨5, by omega⟩ * pow t 0) (c ⟨0, by omega⟩ * pow t 2)]
      rw [add_left_comm (c ⟨3, by omega⟩ * pow t 10) (c ⟨1, by omega⟩ * pow t 12)]
      rw [add_left_comm (c ⟨7, by omega⟩ * pow t 5) (c ⟨1, by omega⟩ * pow t 12)]
      rw [add_left_comm (c ⟨2, by omega⟩ * pow t 4) (c ⟨1, by omega⟩ * pow t 12)]
      rw [add_left_comm (c ⟨6, by omega⟩ * pow t 3) (c ⟨1, by omega⟩ * pow t 12)]
      rw [add_left_comm (c ⟨5, by omega⟩ * pow t 0) (c ⟨1, by omega⟩ * pow t 12)]
      rw [add_left_comm (c ⟨6, by omega⟩ * pow t 3) (c ⟨2, by omega⟩ * pow t 4)]
      rw [add_left_comm (c ⟨5, by omega⟩ * pow t 0) (c ⟨2, by omega⟩ * pow t 4)]
      rw [add_left_comm (c ⟨7, by omega⟩ * pow t 5) (c ⟨3, by omega⟩ * pow t 10)]
      rw [add_left_comm (c ⟨6, by omega⟩ * pow t 3) (c ⟨3, by omega⟩ * pow t 10)]
      rw [add_left_comm (c ⟨5, by omega⟩ * pow t 0) (c ⟨3, by omega⟩ * pow t 10)]
      rw [add_comm (c ⟨7, by omega⟩ * pow t 5) (c ⟨4, by omega⟩ * pow t 14)]
      rw [add_left_comm (c ⟨6, by omega⟩ * pow t 3) (c ⟨4, by omega⟩ * pow t 14)]
      rw [add_left_comm (c ⟨5, by omega⟩ * pow t 0) (c ⟨4, by omega⟩ * pow t 14)]
    rw [← hc]; exact hpt
  have hzero := poly_zero_of_all_zero 14 (op6Coeff c) hev
  intro i; rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact hzero 2 (by omega)
  | 1 => exact hzero 12 (by omega)
  | 2 => exact hzero 4 (by omega)
  | 3 => exact hzero 10 (by omega)
  | 4 => exact hzero 14 (by omega)
  | 5 => exact hzero 0 (by omega)
  | 6 => exact hzero 3 (by omega)
  | 7 => exact hzero 5 (by omega)
  | n + 8 => exfalso; omega

theorem op6_W2_nondegenerate {R : Type} [LinearOrderedCommRing R] (c : Fin 8 → R)
    (hz : ∀ (x : Fin 4 → R), finSum 8 (fun (i : Fin 8) => c i * mB x i) = 0) :
    ∀ (i : Fin 8), c i = 0 :=
  op6_W0_nondegenerate c (fun x0 x1 x2 => hz (vec4 x0 x1 x2 x2))

def qFrak6 {R : Type} [CommRing R] (z : Fin 8 → R) : R :=
  z ⟨0, by omega⟩ * z ⟨1, by omega⟩ + z ⟨2, by omega⟩ * z ⟨3, by omega⟩ -
    ofNat 2 * (z ⟨4, by omega⟩ * z ⟨5, by omega⟩)

theorem op6_q_vanishes_W0 {R : Type} [CommRing R] (x0 : R) (x1 : R) (x2 : R) :
    qFrak6 (mB (vec4 x0 x1 x2 x2)) = 0 := by
  change (pow x0 0 * pow x1 1 * pow x2 0 * pow x2 11) * (pow x0 10 * pow x1 1 * pow x2 0 * pow x2 1) +
    (pow x0 2 * pow x1 1 * pow x2 2 * pow x2 7) * (pow x0 8 * pow x1 1 * pow x2 2 * pow x2 1) -
    ofNat 2 * ((pow x0 10 * pow x1 2 * pow x2 0 * pow x2 0) * (pow x0 0 * pow x1 0 * pow x2 2 * pow x2 10)) = 0
  simp only [pow_zero, pow_one, mul_one, one_mul]
  have h01 : (x1 * pow x2 11) * ((pow x0 10 * x1) * x2) = (pow x0 10 * (x1 * x1)) * pow x2 12 := by
    rw [mul_mul_mul_comm, ← mul_assoc x1 (pow x0 10) x1, mul_comm x1 (pow x0 10),
        mul_assoc (pow x0 10) x1 x1, ← pow_succ x2 11]
  have h23 : (((pow x0 2 * x1) * pow x2 2) * pow x2 7) * (((pow x0 8 * x1) * pow x2 2) * x2) =
      (pow x0 10 * (x1 * x1)) * pow x2 12 := by
    rw [mul_assoc (pow x0 2 * x1) (pow x2 2) (pow x2 7), ← pow_add x2 2 7]
    rw [mul_assoc (pow x0 8 * x1) (pow x2 2) x2, ← pow_succ x2 2]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (pow x0 2) x1 (pow x0 8) x1, ← pow_add x0 2 8, ← pow_add x2 9 3]
  have h45 : (pow x0 10 * pow x1 2) * (pow x2 2 * pow x2 10) = (pow x0 10 * (x1 * x1)) * pow x2 12 := by
    rw [pow_two, ← pow_add x2 2 10]
  rw [h01, h23, h45, ← two_mul, sub_self]

theorem op6_q_witness_pos {R : Type} [LinearOrderedCommRing R] :
    qFrak6 (mB (vec4 (1 : R) 1 (ofNat 2) 1)) = ofNat 9 ∧
      (0 : R) < qFrak6 (mB (vec4 (1 : R) 1 (ofNat 2) 1)) := by
  have hval : qFrak6 (mB (vec4 (1 : R) 1 (ofNat 2) 1)) = ofNat 9 := by
    change (pow (1 : R) 0 * pow 1 1 * pow (ofNat 2) 0 * pow 1 11) * (pow 1 10 * pow 1 1 * pow (ofNat 2) 0 * pow 1 1) +
      (pow 1 2 * pow 1 1 * pow (ofNat 2) 2 * pow 1 7) * (pow 1 8 * pow 1 1 * pow (ofNat 2) 2 * pow 1 1) -
      ofNat 2 * ((pow 1 10 * pow 1 2 * pow (ofNat 2) 0 * pow 1 0) * (pow 1 0 * pow 1 0 * pow (ofNat 2) 2 * pow 1 10)) = ofNat 9
    simp only [pow_zero, one_pow, one_mul, mul_one, pow_ofNat]
    change (1 : R) + ofNat 4 * ofNat 4 - ofNat 2 * ofNat 4 = ofNat 9
    have h1 : (1 : R) = ofNat 1 := rfl
    rw [← ofNat_mul, ← ofNat_mul, h1, ← ofNat_add]
    have h17 : (ofNat 17 : R) = ofNat 9 + ofNat 8 := by rw [← ofNat_add]
    rw [h17, add_sub_cancel]
  exact ⟨hval, by rw [hval]; exact ofNat_pos (by omega)⟩

def inW2_binomials {R : Type} [CommRing R] (z : Fin 8 → R) : Prop :=
  pow (z ⟨0, by omega⟩) 9 * z ⟨1, by omega⟩ = pow (z ⟨6, by omega⟩) 10 ∧
  pow (z ⟨2, by omega⟩) 5 * z ⟨3, by omega⟩ = pow (z ⟨7, by omega⟩) 6 ∧
  z ⟨0, by omega⟩ * z ⟨1, by omega⟩ * z ⟨2, by omega⟩ * z ⟨3, by omega⟩ =
    pow (z ⟨4, by omega⟩) 2 * pow (z ⟨5, by omega⟩) 2

theorem op6_param_in_W2 {R : Type} [CommRing R] (x : Fin 4 → R) :
    inW2_binomials (mB x) := by
  let x0 := x ⟨0, by omega⟩
  let x1 := x ⟨1, by omega⟩
  let x2 := x ⟨2, by omega⟩
  let x3 := x ⟨3, by omega⟩
  unfold inW2_binomials
  change pow (pow x0 0 * pow x1 1 * pow x2 0 * pow x3 11) 9 * (pow x0 10 * pow x1 1 * pow x2 0 * pow x3 1) =
      pow (pow x0 1 * pow x1 1 * pow x2 0 * pow x3 10) 10 ∧
    pow (pow x0 2 * pow x1 1 * pow x2 2 * pow x3 7) 5 * (pow x0 8 * pow x1 1 * pow x2 2 * pow x3 1) =
      pow (pow x0 3 * pow x1 1 * pow x2 2 * pow x3 6) 6 ∧
    (pow x0 0 * pow x1 1 * pow x2 0 * pow x3 11) * (pow x0 10 * pow x1 1 * pow x2 0 * pow x3 1) *
      (pow x0 2 * pow x1 1 * pow x2 2 * pow x3 7) * (pow x0 8 * pow x1 1 * pow x2 2 * pow x3 1) =
      pow (pow x0 10 * pow x1 2 * pow x2 0 * pow x3 0) 2 * pow (pow x0 0 * pow x1 0 * pow x2 2 * pow x3 10) 2
  simp only [pow_zero, pow_one, mul_one, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [pow_mul_base, pow_mul_exp]
    rw [mul_mul_mul_comm, ← pow_succ x3 99]
    rw [mul_left_comm (pow x1 9) (pow x0 10) x1, ← pow_succ x1 9]
  · simp only [pow_mul_base, pow_mul_exp]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (pow x0 10 * pow x1 5), mul_mul_mul_comm (pow x0 10)]
    rw [← pow_add x0 10 8, ← pow_succ x1 5, ← pow_add x2 10 2, ← pow_succ x3 35]
  · simp only [pow_mul_base, pow_mul_exp]
    have h01 : (x1 * pow x3 11) * ((pow x0 10 * x1) * x3) =
        (pow x0 10 * pow x1 2) * pow x3 12 := by
      rw [mul_mul_mul_comm, ← mul_assoc x1 (pow x0 10) x1, mul_comm x1 (pow x0 10),
          mul_assoc (pow x0 10) x1 x1, ← pow_two, ← pow_succ x3 11]
    have h23 : (((pow x0 2 * x1) * pow x2 2) * pow x3 7) * (((pow x0 8 * x1) * pow x2 2) * x3) =
        ((pow x0 10 * pow x1 2) * pow x2 4) * pow x3 8 := by
      rw [mul_mul_mul_comm, mul_mul_mul_comm (pow x0 2 * x1), mul_mul_mul_comm (pow x0 2)]
      rw [← pow_add x0 2 8, ← pow_two x1, ← pow_add x2 2 2, ← pow_succ x3 7]
    rw [mul_assoc ((x1 * pow x3 11) * ((pow x0 10 * x1) * x3)), h01, h23]
    rw [mul_mul_mul_comm, ← pow_add x3 12 8, ← mul_assoc (pow x0 10 * pow x1 2)]
    rw [mul_mul_mul_comm (pow x0 10) (pow x1 2) (pow x0 10) (pow x1 2), ← pow_add x0 10 10, ← pow_add x1 2 2]
    rw [mul_assoc (pow x0 20 * pow x1 4) (pow x2 4) (pow x3 20)]

theorem op6_q_nonneg_W2 {R : Type} [LinearOrderedCommRing R] (z : Fin 8 → R) (hz : inW2_binomials z) :
    0 ≤ qFrak6 z := by
  have hz01 : 0 ≤ z ⟨0, by omega⟩ * z ⟨1, by omega⟩ := by
    by_cases h0 : z ⟨0, by omega⟩ = 0
    · rw [h0, zero_mul]; exact le_refl 0
    · have hp8 : (0 : R) < pow (z ⟨0, by omega⟩) 8 := by
        have h2 : (0 : R) < z ⟨0, by omega⟩ * z ⟨0, by omega⟩ := sq_pos_of_ne_zero h0
        rw [← pow_two] at h2
        have h8 := pow_pos h2 4; rw [pow_mul_exp] at h8; exact h8
      have heq : pow (z ⟨0, by omega⟩) 8 * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) =
          pow (z ⟨6, by omega⟩) 5 * pow (z ⟨6, by omega⟩) 5 := by
        rw [← mul_assoc, ← pow_succ, hz.1, ← pow_two, pow_mul_exp]
      have hsq : (0 : R) ≤ pow (z ⟨0, by omega⟩) 8 * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) := by
        rw [heq]; exact sq_nonneg _
      exact nonneg_of_mul_pos_nonneg hp8 hsq
  have hz23 : 0 ≤ z ⟨2, by omega⟩ * z ⟨3, by omega⟩ := by
    by_cases h2 : z ⟨2, by omega⟩ = 0
    · rw [h2, zero_mul]; exact le_refl 0
    · have hp4 : (0 : R) < pow (z ⟨2, by omega⟩) 4 := by
        have h2s : (0 : R) < z ⟨2, by omega⟩ * z ⟨2, by omega⟩ := sq_pos_of_ne_zero h2
        rw [← pow_two] at h2s
        have h4 := pow_pos h2s 2; rw [pow_mul_exp] at h4; exact h4
      have heq : pow (z ⟨2, by omega⟩) 4 * (z ⟨2, by omega⟩ * z ⟨3, by omega⟩) =
          pow (z ⟨7, by omega⟩) 3 * pow (z ⟨7, by omega⟩) 3 := by
        rw [← mul_assoc, ← pow_succ, hz.2.1, ← pow_two, pow_mul_exp]
      have hsq : (0 : R) ≤ pow (z ⟨2, by omega⟩) 4 * (z ⟨2, by omega⟩ * z ⟨3, by omega⟩) := by
        rw [heq]; exact sq_nonneg _
      exact nonneg_of_mul_pos_nonneg hp4 hsq
  let a : R := z ⟨0, by omega⟩ * z ⟨1, by omega⟩
  let b : R := z ⟨2, by omega⟩ * z ⟨3, by omega⟩
  let c : R := z ⟨4, by omega⟩ * z ⟨5, by omega⟩
  by_cases hc : c ≤ 0
  · unfold qFrak6; rw [sub_eq_add_neg]
    have h2c : ofNat 2 * c ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left hc (ofNat_nonneg (R := R) 2)
      rw [mul_zero] at h
      exact h
    exact add_nonneg (add_nonneg hz01 hz23) (neg_nonneg_of_nonpos h2c)
  · have hcp : 0 < c := by
      rcases lt_total (0 : R) c with hp | heq | hn
      · exact hp
      · exact absurd (by rw [← heq]; exact le_refl 0) hc
      · exact absurd (le_of_lt hn) hc
    have hpos : 0 < a + b + ofNat 2 * c := by
      have h2c : 0 < ofNat 2 * c := mul_pos (ofNat_pos (by omega)) hcp
      have hle := add_le_add_right (add_nonneg hz01 hz23) (ofNat 2 * c)
      rw [zero_add] at hle; exact lt_of_lt_of_le h2c hle
    have hprod : (a + b + ofNat 2 * c) * qFrak6 z = (a - b) * (a - b) := by
      have hcc : c * c = a * b := by
        have h3 := hz.2.2
        rw [← pow_mul_base, pow_two, mul_assoc (z ⟨0, by omega⟩ * z ⟨1, by omega⟩)] at h3
        exact h3.symm
      unfold qFrak6
      change (a + b + ofNat 2 * c) * (a + b - ofNat 2 * c) = (a - b) * (a - b)
      rw [mul_comm, ← diff_sq (a + b) (ofNat 2 * c)]
      rw [mul_mul_mul_comm, ← ofNat_mul, hcc, sq_add_sub_four_mul]
    have hnonneg : 0 ≤ (a + b + ofNat 2 * c) * qFrak6 z := by rw [hprod]; exact sq_nonneg _
    exact nonneg_of_mul_pos_nonneg hpos hnonneg

theorem op6_dieudonne_linearity_fails {R : Type} [LinearOrderedCommRing R] :
    ((∀ (x0 : R) (x1 : R) (x2 : R), qFrak6 (mB (vec4 x0 x1 x2 x2)) = 0) ∧
     (∀ (z : Fin 8 → R), inW2_binomials z → 0 ≤ qFrak6 z)) ∧
    ¬ ((∀ (x0 : R) (x1 : R) (x2 : R), -qFrak6 (mB (vec4 x0 x1 x2 x2)) = 0) ∧
       (∀ (z : Fin 8 → R), inW2_binomials z → 0 ≤ -qFrak6 z)) := by
  refine ⟨⟨op6_q_vanishes_W0, op6_q_nonneg_W2⟩, ?_⟩
  intro hneg
  have h0 := hneg.2 (mB (vec4 (1 : R) 1 (ofNat 2) 1)) (op6_param_in_W2 _)
  have hp := op6_q_witness_pos (R := R)
  exact not_lt_of_le h0 (neg_lt_zero_of_pos hp.2)

end OpenProblem6

-- ============================================================================
-- Section 4: Open Problem 5 Witness in (3, 6) (P^9)
-- ============================================================================
section OpenProblem5

def vec3 {R : Type} (x0 x1 x2 : R) (j : Fin 3) : R :=
  match j.val with | 0 => x0 | 1 => x1 | _ => x2

def alpha33 (i : Fin 10) (j : Fin 3) : Nat :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 0 | 0, _ => 0
  | 1, 0 => 2 | 1, 1 => 1 | 1, _ => 0
  | 2, 0 => 2 | 2, 1 => 0 | 2, _ => 1
  | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
  | 4, 0 => 1 | 4, 1 => 1 | 4, _ => 1
  | 5, 0 => 1 | 5, 1 => 0 | 5, _ => 2
  | 6, 0 => 0 | 6, 1 => 3 | 6, _ => 0
  | 7, 0 => 0 | 7, 1 => 2 | 7, _ => 1
  | 8, 0 => 0 | 8, 1 => 1 | 8, _ => 2
  | _, 0 => 0 | _, 1 => 0 | _, _ => 3

def m33 {R : Type} [CommRing R] (x : Fin 3 → R) (i : Fin 10) : R :=
  pow (x ⟨0, by omega⟩) (alpha33 i ⟨0, by omega⟩) *
  pow (x ⟨1, by omega⟩) (alpha33 i ⟨1, by omega⟩) *
  pow (x ⟨2, by omega⟩) (alpha33 i ⟨2, by omega⟩)

def inW1 {R : Type} [CommRing R] (z : Fin 10 → R) : Prop :=
  pow (z ⟨0, by omega⟩) 2 * z ⟨6, by omega⟩ = pow (z ⟨1, by omega⟩) 3

theorem op5_param_in_W1 {R : Type} [CommRing R] (x : Fin 3 → R) : inW1 (m33 x) := by
  let x0 := x ⟨0, by omega⟩
  let x1 := x ⟨1, by omega⟩
  let x2 := x ⟨2, by omega⟩
  unfold inW1
  change pow (pow x0 3 * pow x1 0 * pow x2 0) 2 * (pow x0 0 * pow x1 3 * pow x2 0) =
    pow (pow x0 2 * pow x1 1 * pow x2 0) 3
  simp only [pow_zero, pow_one, mul_one, one_mul]
  simp only [pow_mul_base, pow_mul_exp]

def q5 {R : Type} [CommRing R] (z : Fin 10 → R) : R :=
  z ⟨0, by omega⟩ * z ⟨0, by omega⟩ - z ⟨1, by omega⟩ * z ⟨1, by omega⟩ -
    z ⟨1, by omega⟩ * z ⟨6, by omega⟩ + z ⟨6, by omega⟩ * z ⟨6, by omega⟩

def qFrak5 {R : Type} [CommRing R] (z : Fin 10 → R) : R :=
  ofNat 2 * (z ⟨1, by omega⟩ * z ⟨1, by omega⟩ - z ⟨0, by omega⟩ * z ⟨3, by omega⟩) +
    (z ⟨3, by omega⟩ * z ⟨3, by omega⟩ - z ⟨1, by omega⟩ * z ⟨6, by omega⟩)

theorem op5_q_nonneg_W1 {R : Type} [LinearOrderedCommRing R] (z : Fin 10 → R) (hz : inW1 z) :
    0 ≤ q5 z := by
  by_cases hz0 : z ⟨0, by omega⟩ = 0
  · have hz1 : z ⟨1, by omega⟩ = 0 := by
      unfold inW1 at hz; rw [hz0, zero_pow 2 (by omega), zero_mul] at hz
      exact pow_eq_zero 3 (by omega) hz.symm
    unfold q5; rw [hz0, hz1, zero_mul, zero_mul, sub_self, sub_zero, zero_add]; exact sq_nonneg _
  · have hp4 : (0 : R) < pow (z ⟨0, by omega⟩) 4 := by
      have h2 := sq_pos_of_ne_zero hz0; rw [← pow_two] at h2
      have h4 := pow_pos h2 2; rw [pow_mul_exp] at h4; exact h4
    let z0 := z ⟨0, by omega⟩
    let z1 := z ⟨1, by omega⟩
    let z6 := z ⟨6, by omega⟩
    let a := z0 * z0
    let b := z1 * z1
    have h4 : pow z0 4 = a * a := by
      have h2 : pow z0 2 = a := pow_two z0
      have he : pow (pow z0 2) 2 = pow z0 4 := pow_mul_exp z0 2 2
      rw [← he, h2, pow_two]
    have hcub : a * z6 = b * z1 := by
      have h := hz; unfold inW1 at h
      change pow z0 2 * z6 = pow z1 3 at h
      rw [pow_two, pow_three] at h; exact h
    have hid : pow z0 4 * q5 z = (b - a) * (b - a) * (b + a) := by
      unfold q5
      change pow z0 4 * (a - b - z1 * z6 + z6 * z6) = (b - a) * (b - a) * (b + a)
      rw [h4, mul_add, mul_sub, mul_sub]
      have t3 : (a * a) * (z1 * z6) = a * (b * b) := by
        rw [mul_assoc a a (z1 * z6), mul_left_comm a z1 z6, hcub, mul_comm z1 (b * z1), mul_assoc b z1 z1]
      have t4 : (a * a) * (z6 * z6) = b * (b * b) := by
        rw [mul_mul_mul_comm, hcub, mul_mul_mul_comm, mul_comm (b * b) b]
      rw [t3, t4, mul_assoc (b - a) (b - a) (b + a), ← diff_sq b a]
      rw [sub_mul, mul_sub, mul_sub]
      simp only [sub_eq_add_neg, neg_add_distrib, neg_neg]
      rw [mul_comm b (a * a), mul_comm a (a * a)]
      repeat rw [add_assoc]
      have hrearr : ∀ (x : R) (y : R) (z : R) (w : R),
          x + (y + (z + w)) = w + (y + (z + x)) := fun x y z w => by
        rw [add_left_comm x y (z + w), add_left_comm x z w, add_comm x w, add_left_comm z w x, add_left_comm y w (z + x)]
      exact hrearr (a * a * a) (-(a * a * b)) (-(a * (b * b))) (b * (b * b))
    have hnn : 0 ≤ pow z0 4 * q5 z := by
      rw [hid]; exact mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact nonneg_of_mul_pos_nonneg hp4 hnn

def delta10 {R : Type} [CommRing R] (i : Fin 10) (j : Fin 10) : R := eqMask i.val j.val

theorem delta10_self {R : Type} [CommRing R] (i : Fin 10) : (delta10 i i : R) = 1 :=
  eqMask_self i.val

theorem delta10_ne {R : Type} [CommRing R] {i : Fin 10} {j : Fin 10} (h : i.val ≠ j.val) :
    (delta10 i j : R) = 0 := eqMask_ne h

theorem op5_q_neg_e1 {R : Type} [CommRing R] : q5 (delta10 ⟨1, by omega⟩) = -(1 : R) := by
  unfold q5
  rw [delta10_ne (by dsimp only; omega), delta10_self, delta10_ne (by dsimp only; omega)]
  rw [zero_mul, one_mul, one_mul, zero_sub, sub_zero, add_zero]

theorem op5_q_not_global_psd {R : Type} [LinearOrderedCommRing R] :
    ¬ (∀ (z : Fin 10 → R), 0 ≤ q5 z) := by
  intro h
  have h1 := h (delta10 ⟨1, by omega⟩)
  rw [op5_q_neg_e1] at h1
  exact not_lt_of_le h1 (neg_lt_zero_of_pos zero_lt_one)

theorem op5_q_not_sos {R : Type} [LinearOrderedCommRing R] :
    ¬ ∃ (s : Nat) (l : Fin s → Fin 10 → R), ∀ (z : Fin 10 → R),
      q5 z = finSum s (fun (r : Fin s) =>
        (finSum 10 (fun (i : Fin 10) => l r i * z i)) * (finSum 10 (fun (i : Fin 10) => l r i * z i))) := by
  rintro ⟨s, l, hl⟩
  have h1 : (0 : R) ≤ q5 (delta10 ⟨1, by omega⟩) := by
    rw [hl (delta10 ⟨1, by omega⟩)]; exact finSum_nonneg s (fun _ => sq_nonneg _)
  rw [op5_q_neg_e1] at h1
  exact not_lt_of_le h1 (neg_lt_zero_of_pos zero_lt_one)

def quadEval10 {R : Type} [CommRing R] (c : Fin 10 → Fin 10 → R) (z : Fin 10 → R) : R :=
  finSum 10 (fun (i : Fin 10) => finSum 10 (fun (j : Fin 10) => c i j * (z i * z j)))

private theorem finSum10_pair {R : Type} [CommRing R] (i : Fin 10) (j : Fin 10) (hij : i ≠ j)
    (g : Fin 10 → R) (hz : ∀ (k : Fin 10), k ≠ i → k ≠ j → g k = 0) :
    finSum 10 g = g i + g j := by
  have hrew : ∀ (k : Fin 10), g k = delta10 i k * g i + delta10 j k * g j := by
    intro k
    by_cases hki : k = i
    · subst hki; rw [delta10_self, one_mul, delta10_ne (fun heq => hij (Fin.ext heq.symm)), zero_mul, add_zero]
    · by_cases hkj : k = j
      · subst hkj; rw [delta10_ne (fun heq => hki (Fin.ext heq.symm)), zero_mul, zero_add, delta10_self, one_mul]
      · rw [hz k hki hkj, delta10_ne (fun heq => hki (Fin.ext heq.symm)), delta10_ne (fun heq => hkj (Fin.ext heq.symm)), zero_mul, zero_mul, add_zero]
  rw [finSum_congr 10 hrew, finSum_add]
  have hs1 := finSum_single 10 i.val i.isLt (fun (k : Fin 10) => delta10 i k * g i)
    (fun (k : Fin 10) (hk : k.val ≠ i.val) => by rw [delta10_ne (fun heq => hk heq.symm), zero_mul])
  have hs2 := finSum_single 10 j.val j.isLt (fun (k : Fin 10) => delta10 j k * g j)
    (fun (k : Fin 10) (hk : k.val ≠ j.val) => by rw [delta10_ne (fun heq => hk heq.symm), zero_mul])
  rw [hs1, hs2, delta10_self, delta10_self, one_mul, one_mul]

private theorem finSum10_triple {R : Type} [CommRing R] (i : Fin 10) (j : Fin 10) (l : Fin 10)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (g : Fin 10 → R) (hz : ∀ (k : Fin 10), k ≠ i → k ≠ j → k ≠ l → g k = 0) :
    finSum 10 g = g i + g j + g l := by
  have hrew : ∀ (k : Fin 10), g k = delta10 i k * g i + delta10 j k * g j + delta10 l k * g l := by
    intro k
    by_cases hki : k = i
    · subst hki; rw [delta10_self, one_mul, delta10_ne (fun heq => hij (Fin.ext heq.symm)), delta10_ne (fun heq => hil (Fin.ext heq.symm)), zero_mul, zero_mul, add_zero, add_zero]
    · by_cases hkj : k = j
      · subst hkj; rw [delta10_ne (fun heq => hki (Fin.ext heq.symm)), delta10_self, one_mul, delta10_ne (fun heq => hjl (Fin.ext heq.symm)), zero_mul, zero_add, zero_mul, add_zero]
      · by_cases hkl : k = l
        · subst hkl; rw [delta10_ne (fun heq => hki (Fin.ext heq.symm)), delta10_ne (fun heq => hkj (Fin.ext heq.symm)), delta10_self, zero_mul, zero_mul, zero_add, zero_add, one_mul]
        · rw [hz k hki hkj hkl, delta10_ne (fun heq => hki (Fin.ext heq.symm)), delta10_ne (fun heq => hkj (Fin.ext heq.symm)), delta10_ne (fun heq => hkl (Fin.ext heq.symm)), zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  rw [finSum_congr 10 hrew, finSum_add, finSum_add]
  have hs1 := finSum_single 10 i.val i.isLt (fun (k : Fin 10) => delta10 i k * g i)
    (fun (k : Fin 10) (hk : k.val ≠ i.val) => by rw [delta10_ne (fun heq => hk heq.symm), zero_mul])
  have hs2 := finSum_single 10 j.val j.isLt (fun (k : Fin 10) => delta10 j k * g j)
    (fun (k : Fin 10) (hk : k.val ≠ j.val) => by rw [delta10_ne (fun heq => hk heq.symm), zero_mul])
  have hs3 := finSum_single 10 l.val l.isLt (fun (k : Fin 10) => delta10 l k * g l)
    (fun (k : Fin 10) (hk : k.val ≠ l.val) => by rw [delta10_ne (fun heq => hk heq.symm), zero_mul])
  rw [hs1, hs2, hs3, delta10_self, delta10_self, delta10_self, one_mul, one_mul, one_mul]

private theorem finSum10_quad {R : Type} [CommRing R] (a : Fin 10) (b : Fin 10) (c : Fin 10) (d : Fin 10)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (g : Fin 10 → R) (hz : ∀ (k : Fin 10), k ≠ a → k ≠ b → k ≠ c → k ≠ d → g k = 0) :
    finSum 10 g = g a + g b + g c + g d := by
  have hrew : ∀ (k : Fin 10), g k = delta10 a k * g a + delta10 b k * g b + delta10 c k * g c + delta10 d k * g d := by
    intro k
    by_cases hka : k = a
    · subst hka; rw [delta10_self, one_mul, delta10_ne (fun h => hab (Fin.ext h.symm)), delta10_ne (fun h => hac (Fin.ext h.symm)), delta10_ne (fun h => had (Fin.ext h.symm)), zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
    · by_cases hkb : k = b
      · subst hkb; rw [delta10_ne (fun h => hka (Fin.ext h.symm)), delta10_self, one_mul, delta10_ne (fun h => hbc (Fin.ext h.symm)), delta10_ne (fun h => hbd (Fin.ext h.symm)), zero_mul, zero_add, zero_mul, zero_mul, add_zero, add_zero]
      · by_cases hkc : k = c
        · subst hkc; rw [delta10_ne (fun h => hka (Fin.ext h.symm)), delta10_ne (fun h => hkb (Fin.ext h.symm)), delta10_self, one_mul, delta10_ne (fun h => hcd (Fin.ext h.symm)), zero_mul, zero_mul, zero_add, zero_add, zero_mul, add_zero]
        · by_cases hkd : k = d
          · subst hkd; rw [delta10_ne (fun h => hka (Fin.ext h.symm)), delta10_ne (fun h => hkb (Fin.ext h.symm)), delta10_ne (fun h => hkc (Fin.ext h.symm)), delta10_self, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add, one_mul]
          · rw [hz k hka hkb hkc hkd, delta10_ne (fun h => hka (Fin.ext h.symm)), delta10_ne (fun h => hkb (Fin.ext h.symm)), delta10_ne (fun h => hkc (Fin.ext h.symm)), delta10_ne (fun h => hkd (Fin.ext h.symm)), zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
  rw [finSum_congr 10 hrew, finSum_add, finSum_add, finSum_add]
  have hs1 := finSum_single 10 a.val a.isLt (fun (k : Fin 10) => delta10 a k * g a)
    (fun (k : Fin 10) (hk : k.val ≠ a.val) => by rw [delta10_ne (fun h => hk h.symm), zero_mul])
  have hs2 := finSum_single 10 b.val b.isLt (fun (k : Fin 10) => delta10 b k * g b)
    (fun (k : Fin 10) (hk : k.val ≠ b.val) => by rw [delta10_ne (fun h => hk h.symm), zero_mul])
  have hs3 := finSum_single 10 c.val c.isLt (fun (k : Fin 10) => delta10 c k * g c)
    (fun (k : Fin 10) (hk : k.val ≠ c.val) => by rw [delta10_ne (fun h => hk h.symm), zero_mul])
  have hs4 := finSum_single 10 d.val d.isLt (fun (k : Fin 10) => delta10 d k * g d)
    (fun (k : Fin 10) (hk : k.val ≠ d.val) => by rw [delta10_ne (fun h => hk h.symm), zero_mul])
  rw [hs1, hs2, hs3, hs4, delta10_self, delta10_self, delta10_self, delta10_self, one_mul, one_mul, one_mul, one_mul]

private def op5Coeff {R : Type} [CommRing R] (c : Fin 10 → Fin 10 → R) : Nat → R
  | 1 => c ⟨0, by omega⟩ ⟨1, by omega⟩
  | 2 => c ⟨1, by omega⟩ ⟨1, by omega⟩
  | 3 => c ⟨0, by omega⟩ ⟨6, by omega⟩
  | 4 => c ⟨1, by omega⟩ ⟨6, by omega⟩
  | _ => 0

theorem op5_I2_W1_trivial {R : Type} [LinearOrderedCommRing R] (c : Fin 10 → Fin 10 → R)
    (hup : ∀ (i : Fin 10) (j : Fin 10), j.val < i.val → c i j = 0)
    (hz : ∀ (z : Fin 10 → R), inW1 z → quadEval10 c z = 0) :
    ∀ (i : Fin 10) (j : Fin 10), c i j = 0 := by
  let i0 : Fin 10 := ⟨0, by omega⟩
  let i1 : Fin 10 := ⟨1, by omega⟩
  let i6 : Fin 10 := ⟨6, by omega⟩
  have hi0v : i0.val = 0 := rfl
  have hi1v : i1.val = 1 := rfl
  have hi6v : i6.val = 6 := rfl
  have hdiag_ne1 : ∀ (i : Fin 10), i.val ≠ 1 → c i i = 0 := by
    intro i hi
    have hin : inW1 (delta10 (R := R) i) := by
      unfold inW1
      have h1 : delta10 i i1 = (0 : R) := delta10_ne (by rw [hi1v]; exact hi)
      rw [h1, zero_pow 3 (by omega)]
      by_cases h0 : i.val = 0
      · have h6 : delta10 i i6 = (0 : R) := delta10_ne (by rw [hi6v]; omega)
        rw [h6, mul_zero]
      · have h0d : delta10 i i0 = (0 : R) := delta10_ne (by rw [hi0v]; exact h0)
        rw [h0d, zero_pow 2 (by omega), zero_mul]
    have hq := hz (delta10 i) hin
    unfold quadEval10 at hq
    rw [finSum_single 10 i.val i.isLt _ (fun (a : Fin 10) (ha : a.val ≠ i.val) =>
          finSum_eq_zero 10 (fun (b : Fin 10) => by rw [delta10_ne ha.symm, zero_mul, mul_zero]))] at hq
    rw [finSum_single 10 i.val i.isLt _ (fun (b : Fin 10) (hb : b.val ≠ i.val) =>
          by rw [delta10_ne hb.symm, mul_zero, mul_zero])] at hq
    rw [delta10_self, one_mul, mul_one] at hq
    exact hq
  have h00 : c i0 i0 = 0 := hdiag_ne1 i0 (by rw [hi0v]; omega)
  have h66 : c i6 i6 = 0 := hdiag_ne1 i6 (by rw [hi6v]; omega)
  let zT : R → Fin 10 → R := fun t k => delta10 i0 k + t * delta10 i1 k + pow t 3 * delta10 i6 k
  have h016 : c i0 i1 = 0 ∧ c i1 i1 = 0 ∧ c i0 i6 = 0 ∧ c i1 i6 = 0 := by
    have hev : ∀ (t : R), evalUni 4 (op5Coeff c) t = 0 := by
      intro t
      have hzT0 : zT t i0 = 1 := by
        show delta10 i0 i0 + t * delta10 i1 i0 + pow t 3 * delta10 i6 i0 = 1
        rw [delta10_self, delta10_ne (by rw [hi1v, hi0v]; omega), delta10_ne (by rw [hi6v, hi0v]; omega),
            mul_zero, mul_zero, add_zero, add_zero]
      have hzT1 : zT t i1 = t := by
        show delta10 i0 i1 + t * delta10 i1 i1 + pow t 3 * delta10 i6 i1 = t
        rw [delta10_ne (by rw [hi0v, hi1v]; omega), delta10_self, delta10_ne (by rw [hi6v, hi1v]; omega),
            zero_add, mul_one, mul_zero, add_zero]
      have hzT6 : zT t i6 = pow t 3 := by
        show delta10 i0 i6 + t * delta10 i1 i6 + pow t 3 * delta10 i6 i6 = pow t 3
        rw [delta10_ne (by rw [hi0v, hi6v]; omega), delta10_ne (by rw [hi1v, hi6v]; omega), delta10_self,
            mul_zero, add_zero, zero_add, mul_one]
      have hzTk : ∀ (k : Fin 10), k ≠ i0 → k ≠ i1 → k ≠ i6 → zT t k = 0 := by
        intro k hk0 hk1 hk6
        show delta10 i0 k + t * delta10 i1 k + pow t 3 * delta10 i6 k = 0
        rw [delta10_ne (fun h => hk0 (Fin.ext h.symm)), delta10_ne (fun h => hk1 (Fin.ext h.symm)),
            delta10_ne (fun h => hk6 (Fin.ext h.symm)), mul_zero, mul_zero, add_zero, add_zero]
      have hin : inW1 (zT t) := by unfold inW1; rw [hzT0, hzT6, hzT1, one_pow, one_mul]
      have hq := hz (zT t) hin
      unfold quadEval10 at hq
      have h01' : i0 ≠ i1 := fun h => by
        have hv : i0.val = i1.val := by rw [h]
        rw [hi0v, hi1v] at hv; omega
      have h06' : i0 ≠ i6 := fun h => by
        have hv : i0.val = i6.val := by rw [h]
        rw [hi0v, hi6v] at hv; omega
      have h16' : i1 ≠ i6 := fun h => by
        have hv : i1.val = i6.val := by rw [h]
        rw [hi1v, hi6v] at hv; omega
      have hsum : finSum 10 (fun (a : Fin 10) => finSum 10 (fun (b : Fin 10) => c a b * (zT t a * zT t b))) =
          evalUni 4 (op5Coeff c) t := by
        have houter : ∀ (a : Fin 10), a ≠ i0 → a ≠ i1 → a ≠ i6 →
            finSum 10 (fun (b : Fin 10) => c a b * (zT t a * zT t b)) = 0 := fun a h0 h1 h6 =>
          finSum_eq_zero 10 (fun b => by rw [hzTk a h0 h1 h6, zero_mul, mul_zero])
        rw [finSum10_triple i0 i1 i6 h01' h06' h16' _ houter]
        have hf : ∀ (a : Fin 10),
            finSum 10 (fun (b : Fin 10) => c a b * (zT t a * zT t b)) =
              c a i0 * (zT t a * zT t i0) + c a i1 * (zT t a * zT t i1) + c a i6 * (zT t a * zT t i6) := fun a =>
          finSum10_triple i0 i1 i6 h01' h06' h16' _
            (fun b hb0 hb1 hb6 => by rw [hzTk b hb0 hb1 hb6, mul_zero, mul_zero])
        rw [hf i0, hf i1, hf i6, h00, h66, hup i1 i0 (by rw [hi0v, hi1v]; omega),
            hup i6 i0 (by rw [hi0v, hi6v]; omega), hup i6 i1 (by rw [hi1v, hi6v]; omega)]
        rw [zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, hzT0, hzT1, hzT6]
        rw [zero_add, zero_add, zero_add, zero_add, add_zero, one_mul, one_mul]
        have hevRfl : evalUni 4 (op5Coeff c) t =
            0 * pow t 0 + (c i0 i1 * pow t 1 + (c i1 i1 * pow t 2 + (c i0 i6 * pow t 3 + (c i1 i6 * pow t 4 + 0)))) := rfl
        rw [hevRfl, zero_mul, zero_add, add_zero]
        rw [pow_one, pow_two, mul_comm t (pow t 3), ← pow_succ t 3]
        rw [add_assoc (c i0 i1 * t), add_left_comm (c i0 i6 * pow t 3) (c i1 i1 * (t * t))]
      rw [← hsum]; exact hq
    have hz4 := poly_zero_of_all_zero 4 (op5Coeff c) hev
    exact ⟨hz4 1 (by omega), hz4 2 (by omega), hz4 3 (by omega), hz4 4 (by omega)⟩
  have hdiag : ∀ (i : Fin 10), c i i = 0 := by
    intro i
    by_cases hi : i.val = 1
    · have hii1 : i = i1 := Fin.ext (by rw [hi1v]; exact hi)
      rw [hii1]; exact h016.2.1
    · exact hdiag_ne1 i hi
  have hpair : ∀ (i : Fin 10) (j : Fin 10), i.val < j.val → i.val ≠ 1 → j.val ≠ 1 →
      ¬ (i.val = 0 ∧ j.val = 6) → c i j = 0 := by
    intro i j hij hi1 hj1 hn06
    let z : Fin 10 → R := fun k => delta10 i k + delta10 j k
    have hin : inW1 z := by
      unfold inW1
      have hz1 : z i1 = 0 := by
        show delta10 i i1 + delta10 j i1 = 0
        rw [delta10_ne (by rw [hi1v]; exact hi1), delta10_ne (by rw [hi1v]; exact hj1), add_zero]
      rw [hz1, zero_pow 3 (by omega)]
      by_cases hi0 : i.val = 0
      · have hj6 : j.val ≠ 6 := fun h6 => hn06 ⟨hi0, h6⟩
        have hz6 : z i6 = 0 := by
          show delta10 i i6 + delta10 j i6 = 0
          rw [delta10_ne (by rw [hi6v]; omega), delta10_ne (by rw [hi6v]; exact hj6), add_zero]
        rw [hz6, mul_zero]
      · have hz0 : z i0 = 0 := by
          show delta10 i i0 + delta10 j i0 = 0
          rw [delta10_ne (by rw [hi0v]; exact hi0), delta10_ne (by rw [hi0v]; omega), add_zero]
        rw [hz0, zero_pow 2 (by omega), zero_mul]
    have hq := hz z hin
    unfold quadEval10 at hq
    have hne : i ≠ j := fun h => by rw [h] at hij; exact Nat.lt_irrefl _ hij
    have hzk : ∀ (k : Fin 10), k ≠ i → k ≠ j → z k = 0 := fun k hki hkj => by
      show delta10 i k + delta10 j k = 0
      rw [delta10_ne (fun h => hki (Fin.ext h.symm)), delta10_ne (fun h => hkj (Fin.ext h.symm)), add_zero]
    have hzi : z i = 1 := by
      show delta10 i i + delta10 j i = 1
      rw [delta10_self, delta10_ne (fun h => hne (Fin.ext h.symm)), add_zero]
    have hzj : z j = 1 := by
      show delta10 i j + delta10 j j = 1
      rw [delta10_ne (fun h => hne (Fin.ext h)), delta10_self, zero_add]
    rw [finSum10_pair i j hne _ (fun a ha1 ha2 => finSum_eq_zero 10 (fun b => by rw [hzk a ha1 ha2, zero_mul, mul_zero]))] at hq
    have hf : ∀ (a : Fin 10), finSum 10 (fun (b : Fin 10) => c a b * (z a * z b)) =
        c a i * (z a * z i) + c a j * (z a * z j) := fun a =>
      finSum10_pair i j hne _ (fun b hb1 hb2 => by rw [hzk b hb1 hb2, mul_zero, mul_zero])
    rw [hf i, hf j, hdiag i, hdiag j, hup j i hij, zero_mul, zero_mul, zero_mul, zero_add, add_zero, add_zero, hzi, hzj, one_mul, mul_one] at hq
    exact hq
  have h1j : ∀ (j : Fin 10), 1 < j.val → j.val ≠ 6 → c i1 j = 0 := by
    intro j hj1 hj6
    let z : Fin 10 → R := fun k => delta10 i0 k + delta10 i1 k + delta10 i6 k + delta10 j k
    have hz0 : z i0 = 1 := by
      show delta10 i0 i0 + delta10 i1 i0 + delta10 i6 i0 + delta10 j i0 = 1
      rw [delta10_self, delta10_ne (by rw [hi1v, hi0v]; omega), delta10_ne (by rw [hi6v, hi0v]; omega),
          delta10_ne (by rw [hi0v]; omega), add_zero, add_zero, add_zero]
    have hz1 : z i1 = 1 := by
      show delta10 i0 i1 + delta10 i1 i1 + delta10 i6 i1 + delta10 j i1 = 1
      rw [delta10_ne (by rw [hi0v, hi1v]; omega), delta10_self, delta10_ne (by rw [hi6v, hi1v]; omega),
          delta10_ne (by rw [hi1v]; omega), zero_add, add_zero, add_zero]
    have hz6 : z i6 = 1 := by
      show delta10 i0 i6 + delta10 i1 i6 + delta10 i6 i6 + delta10 j i6 = 1
      rw [delta10_ne (by rw [hi0v, hi6v]; omega), delta10_ne (by rw [hi1v, hi6v]; omega), delta10_self,
          delta10_ne (by rw [hi6v]; exact hj6), zero_add, zero_add, add_zero]
    have hzj : z j = 1 := by
      show delta10 i0 j + delta10 i1 j + delta10 i6 j + delta10 j j = 1
      rw [delta10_ne (by rw [hi0v]; omega), delta10_ne (by rw [hi1v]; omega),
          delta10_ne (by rw [hi6v]; exact hj6.symm), delta10_self, zero_add, zero_add, zero_add]
    have hzk : ∀ (k : Fin 10), k ≠ i0 → k ≠ i1 → k ≠ i6 → k ≠ j → z k = 0 := fun k hk0 hk1 hk6 hkj => by
      show delta10 i0 k + delta10 i1 k + delta10 i6 k + delta10 j k = 0
      rw [delta10_ne (fun h => hk0 (Fin.ext h.symm)), delta10_ne (fun h => hk1 (Fin.ext h.symm)),
          delta10_ne (fun h => hk6 (Fin.ext h.symm)), delta10_ne (fun h => hkj (Fin.ext h.symm)), add_zero, add_zero, add_zero]
    have hin : inW1 z := by unfold inW1; rw [hz0, hz6, hz1, one_pow, one_pow, one_mul]
    have hq := hz z hin
    unfold quadEval10 at hq
    have h01' : i0 ≠ i1 := fun h => by
      have hv : i0.val = i1.val := by rw [h]
      rw [hi0v, hi1v] at hv; omega
    have h06' : i0 ≠ i6 := fun h => by
      have hv : i0.val = i6.val := by rw [h]
      rw [hi0v, hi6v] at hv; omega
    have h0j' : i0 ≠ j := fun h => by
      have hv : i0.val = j.val := by rw [h]
      rw [hi0v] at hv; omega
    have h16' : i1 ≠ i6 := fun h => by
      have hv : i1.val = i6.val := by rw [h]
      rw [hi1v, hi6v] at hv; omega
    have h1j' : i1 ≠ j := fun h => by
      have hv : i1.val = j.val := by rw [h]
      rw [hi1v] at hv; omega
    have h6j' : i6 ≠ j := fun h => by
      have hv : i6.val = j.val := by rw [h]
      rw [hi6v] at hv; omega
    rw [finSum10_quad i0 i1 i6 j h01' h06' h0j' h16' h1j' h6j' _
          (fun a ha0 ha1 ha6 haj => finSum_eq_zero 10 (fun b => by rw [hzk a ha0 ha1 ha6 haj, zero_mul, mul_zero]))] at hq
    have hf : ∀ (a : Fin 10), finSum 10 (fun (b : Fin 10) => c a b * (z a * z b)) =
        c a i0 * (z a * z i0) + c a i1 * (z a * z i1) + c a i6 * (z a * z i6) + c a j * (z a * z j) := fun a =>
      finSum10_quad i0 i1 i6 j h01' h06' h0j' h16' h1j' h6j' _
        (fun b hb0 hb1 hb6 hbj => by rw [hzk b hb0 hb1 hb6 hbj, mul_zero, mul_zero])
    have hc0j : c i0 j = 0 := hpair i0 j (by rw [hi0v]; omega) (by rw [hi0v]; omega) (by omega) (by rw [hi0v]; exact fun h => hj6 h.2)
    have hc6j_j6 : c i6 j = 0 ∧ c j i6 = 0 := by
      by_cases hjlt : 6 < j.val
      · exact ⟨hpair i6 j (by rw [hi6v]; exact hjlt) (by rw [hi6v]; omega) (by omega) (by rw [hi6v]; omega), hup j i6 (by rw [hi6v]; exact hjlt)⟩
      · exact ⟨hup i6 j (by rw [hi6v]; omega), hpair j i6 (by rw [hi6v]; omega) (by omega) (by rw [hi6v]; omega) (by rw [hi6v]; omega)⟩
    rw [hf i0, hf i1, hf i6, hf j, hz0, hz1, hz6, hzj] at hq
    rw [hdiag i0, hdiag i1, hdiag i6, hdiag j, h016.1, h016.2.2.1, h016.2.2.2,
        hc0j, hc6j_j6.1, hc6j_j6.2, hup i1 i0 (by rw [hi0v, hi1v]; omega), hup i6 i0 (by rw [hi0v, hi6v]; omega),
        hup i6 i1 (by rw [hi1v, hi6v]; omega), hup j i0 (by rw [hi0v]; omega), hup j i1 (by rw [hi1v]; omega)] at hq
    simp only [zero_add, add_zero, mul_one] at hq
    exact hq
  intro i j
  by_cases hjlt : j.val < i.val
  · exact hup i j hjlt
  · by_cases heq : i = j
    · rw [heq]; exact hdiag j
    · have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
      have hij : i.val < j.val := by omega
      by_cases hi1 : i.val = 1
      · have hii1 : i = i1 := Fin.ext (by rw [hi1v]; exact hi1)
        rw [hii1]
        by_cases hj6 : j.val = 6
        · have hj6' : j = i6 := Fin.ext (by rw [hi6v]; exact hj6)
          rw [hj6']; exact h016.2.2.2
        · exact h1j j (by omega) hj6
      · by_cases hj1 : j.val = 1
        · have hii0 : i = i0 := Fin.ext (by rw [hi0v]; omega)
          have hj1' : j = i1 := Fin.ext (by rw [hi1v]; exact hj1)
          rw [hii0, hj1']; exact h016.1
        · by_cases h06 : i.val = 0 ∧ j.val = 6
          · have hii0 : i = i0 := Fin.ext (by rw [hi0v]; exact h06.1)
            have hj6' : j = i6 := Fin.ext (by rw [hi6v]; exact h06.2)
            rw [hii0, hj6']; exact h016.2.2.1
          · exact hpair i j hij hi1 hj1 h06

theorem op5_qfrk_vanishes_veronese {R : Type} [CommRing R] (x : Fin 3 → R) :
    qFrak5 (m33 x) = 0 := by
  let x0 := x ⟨0, by omega⟩
  let x1 := x ⟨1, by omega⟩
  let x2 := x ⟨2, by omega⟩
  change ofNat 2 * ((pow x0 2 * pow x1 1 * pow x2 0) * (pow x0 2 * pow x1 1 * pow x2 0) -
      (pow x0 3 * pow x1 0 * pow x2 0) * (pow x0 1 * pow x1 2 * pow x2 0)) +
    ((pow x0 1 * pow x1 2 * pow x2 0) * (pow x0 1 * pow x1 2 * pow x2 0) -
      (pow x0 2 * pow x1 1 * pow x2 0) * (pow x0 0 * pow x1 3 * pow x2 0)) = 0
  simp only [pow_zero, pow_one, mul_one, one_mul]
  have h1 : (pow x0 2 * x1) * (pow x0 2 * x1) - pow x0 3 * (x0 * pow x1 2) = 0 := by
    rw [mul_mul_mul_comm, ← pow_add x0 2 2, ← pow_two x1]
    rw [← mul_assoc (pow x0 3) x0, ← pow_succ x0 3, sub_self]
  have h2 : (x0 * pow x1 2) * (x0 * pow x1 2) - (pow x0 2 * x1) * pow x1 3 = 0 := by
    rw [mul_mul_mul_comm, ← pow_two x0, ← pow_add x1 2 2]
    rw [mul_assoc (pow x0 2) x1 (pow x1 3), mul_comm x1 (pow x1 3), ← pow_succ x1 3, sub_self]
  rw [h1, h2, mul_zero, add_zero]

theorem op5_sum_sos {R : Type} [LinearOrderedCommRing R] (z : Fin 10 → R) :
    q5 z + qFrak5 z =
      (z ⟨0, by omega⟩ - z ⟨3, by omega⟩) * (z ⟨0, by omega⟩ - z ⟨3, by omega⟩) +
      (z ⟨1, by omega⟩ - z ⟨6, by omega⟩) * (z ⟨1, by omega⟩ - z ⟨6, by omega⟩) ∧
    0 ≤ q5 z + qFrak5 z := by
  have hid : q5 z + qFrak5 z =
      (z ⟨0, by omega⟩ - z ⟨3, by omega⟩) * (z ⟨0, by omega⟩ - z ⟨3, by omega⟩) +
      (z ⟨1, by omega⟩ - z ⟨6, by omega⟩) * (z ⟨1, by omega⟩ - z ⟨6, by omega⟩) := by
    let a := z ⟨0, by omega⟩ * z ⟨0, by omega⟩
    let b := z ⟨1, by omega⟩ * z ⟨1, by omega⟩
    let c := z ⟨1, by omega⟩ * z ⟨6, by omega⟩
    let d := z ⟨6, by omega⟩ * z ⟨6, by omega⟩
    let e := z ⟨0, by omega⟩ * z ⟨3, by omega⟩
    let f := z ⟨3, by omega⟩ * z ⟨3, by omega⟩
    unfold q5 qFrak5
    change ((a - b - c) + d) + (ofNat 2 * (b - e) + (f - c)) =
      (z ⟨0, by omega⟩ - z ⟨3, by omega⟩) * (z ⟨0, by omega⟩ - z ⟨3, by omega⟩) +
      (z ⟨1, by omega⟩ - z ⟨6, by omega⟩) * (z ⟨1, by omega⟩ - z ⟨6, by omega⟩)
    rw [sq_sub, sq_sub]
    change _ = ((a - (e + e)) + f) + ((b - (c + c)) + d)
    have h2 : ofNat 2 * (b - e) = b + b - (e + e) := by
      rw [two_mul, sub_eq_add_neg, sub_eq_add_neg, add_add_add_comm, neg_add_distrib]
    rw [h2]
    simp only [sub_eq_add_neg]
    repeat rw [add_assoc]
    rw [add_left_comm d b, add_left_comm (-c) b, ← add_assoc (-b) b, neg_add, zero_add]
    rw [add_left_comm b (-(e + e)), add_left_comm d (-(e + e)), add_left_comm (-c) (-(e + e))]
    rw [add_left_comm b f, add_left_comm d f, add_left_comm (-c) f]
    rw [add_left_comm d b, add_left_comm (-c) b, add_comm d (-c), ← add_assoc (-c) (-c) d, ← neg_add_distrib c c]
  exact ⟨hid, by rw [hid]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)⟩

end OpenProblem5

-- ============================================================================
-- Section 5: Example 3.2 (Ternary Decics: F_9 in C_9 \ Sigma_{3,10})
-- ============================================================================
section Example32

private theorem pow_le_pow {R : Type} [LinearOrderedCommRing R] {a b : R}
    (n : Nat) (ha : 0 ≤ a) (hab : a ≤ b) : pow a n ≤ pow b n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih => rw [pow_succ, pow_succ]; exact mul_le_mul_nonneg (pow_nonneg ha k) ha ih hab

theorem am_gm_2 {R : Type} [LinearOrderedCommRing R] (a b : R) :
    ofNat 4 * (a * b) ≤ (a + b) * (a + b) :=
  (sub_nonneg_iff _ _).mp (by rw [sq_add_sub_four_mul]; exact sq_nonneg (a - b))

theorem am_gm_4 {R : Type} [LinearOrderedCommRing R] {a b c d : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ofNat 256 * (a * b * c * d) ≤ pow (a + b + (c + d)) 4 := by
  have h1 := am_gm_2 a b
  have h2 := am_gm_2 c d
  have h3 := am_gm_2 (a + b) (c + d)
  have h3sq := pow_le_pow 2 (mul_nonneg (ofNat_nonneg 4) (mul_nonneg (add_nonneg ha hb) (add_nonneg hc hd))) h3
  rw [pow_two, pow_two] at h3sq
  have hlhs : ofNat 256 * (a * b * c * d) ≤
      (ofNat 4 * ((a + b) * (c + d))) * (ofNat 4 * ((a + b) * (c + d))) := by
    have hmul : (ofNat 4 * (a * b)) * (ofNat 4 * (c * d)) ≤ ((a + b) * (a + b)) * ((c + d) * (c + d)) :=
      mul_le_mul_nonneg (mul_nonneg (ofNat_nonneg 4) (mul_nonneg ha hb))
        (mul_nonneg (ofNat_nonneg 4) (mul_nonneg hc hd)) h1 h2
    have h16 := mul_le_mul_of_nonneg_left hmul (ofNat_nonneg (R := R) 16)
    have hleft : ofNat 16 * ((ofNat 4 * (a * b)) * (ofNat 4 * (c * d))) = ofNat 256 * (a * b * c * d) := by
      rw [mul_mul_mul_comm (ofNat 4) (a * b) (ofNat 4) (c * d), ← ofNat_mul 4 4]
      rw [← mul_assoc (ofNat 16) (ofNat 16), ← ofNat_mul 16 16, ← mul_assoc (a * b) c d]
    have hright : ofNat 16 * (((a + b) * (a + b)) * ((c + d) * (c + d))) =
        (ofNat 4 * ((a + b) * (c + d))) * (ofNat 4 * ((a + b) * (c + d))) := by
      rw [mul_mul_mul_comm (ofNat 4) ((a + b) * (c + d)) (ofNat 4) ((a + b) * (c + d)), ← ofNat_mul 4 4]
      rw [mul_mul_mul_comm (a + b) (c + d) (a + b) (c + d)]
    rw [← hleft, ← hright]; exact h16
  have hrhs : ((a + b + (c + d)) * (a + b + (c + d))) * ((a + b + (c + d)) * (a + b + (c + d))) =
      pow (a + b + (c + d)) 4 := by
    rw [← pow_two (a + b + (c + d)), ← pow_two (pow (a + b + (c + d)) 2), pow_mul_exp]
  rw [← hrhs]; exact le_trans hlhs h3sq

theorem am_gm_8 {R : Type} [LinearOrderedCommRing R] {x0 x1 x2 x3 x4 x5 x6 x7 : R}
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (h6 : 0 ≤ x6) (h7 : 0 ≤ x7) :
    pow (ofNat 8) 8 * (x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7) ≤
      pow ((x0 + x1 + (x2 + x3)) + (x4 + x5 + (x6 + x7))) 8 := by
  let S1 := x0 + x1 + (x2 + x3)
  let S2 := x4 + x5 + (x6 + x7)
  have hS1 : 0 ≤ S1 := add_nonneg (add_nonneg h0 h1) (add_nonneg h2 h3)
  have hS2 : 0 ≤ S2 := add_nonneg (add_nonneg h4 h5) (add_nonneg h6 h7)
  have htop := pow_le_pow 4 (mul_nonneg (ofNat_nonneg 4) (mul_nonneg hS1 hS2)) (am_gm_2 S1 S2)
  rw [pow_mul_base, pow_mul_base, ← pow_two (S1 + S2), pow_mul_exp] at htop
  have hmul : (ofNat 256 * (x0 * x1 * x2 * x3)) * (ofNat 256 * (x4 * x5 * x6 * x7)) ≤ pow S1 4 * pow S2 4 :=
    mul_le_mul_nonneg (mul_nonneg (ofNat_nonneg 256) (mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) h3))
      (mul_nonneg (ofNat_nonneg 256) (mul_nonneg (mul_nonneg (mul_nonneg h4 h5) h6) h7))
      (am_gm_4 h0 h1 h2 h3) (am_gm_4 h4 h5 h6 h7)
  have hstep := mul_le_mul_of_nonneg_left hmul (pow_nonneg (ofNat_nonneg (R := R) 4) 4)
  have hconst : pow (ofNat 4 : R) 4 * (ofNat 256 * ofNat 256) = pow (ofNat 8) 8 := by
    have h28 : (ofNat 256 : R) = pow (ofNat 2) 8 := by rw [pow_ofNat]
    have h44 : pow (ofNat 4 : R) 4 = pow (ofNat 2) 8 := by
      have h42 : (ofNat 4 : R) = pow (ofNat 2) 2 := by rw [pow_ofNat]
      rw [h42, pow_mul_exp]
    have h88 : pow (ofNat 8 : R) 8 = pow (ofNat 2) 24 := by
      have h82 : (ofNat 8 : R) = pow (ofNat 2) 3 := by rw [pow_ofNat]
      rw [h82, pow_mul_exp]
    rw [h44, h28, h88, ← pow_add, ← pow_add]
  have hlhs : pow (ofNat 4 : R) 4 * ((ofNat 256 * (x0 * x1 * x2 * x3)) * (ofNat 256 * (x4 * x5 * x6 * x7))) =
      pow (ofNat 8) 8 * (x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7) := by
    rw [mul_mul_mul_comm (ofNat 256) (x0 * x1 * x2 * x3) (ofNat 256) (x4 * x5 * x6 * x7)]
    rw [← mul_assoc (pow (ofNat 4) 4) (ofNat 256 * ofNat 256), hconst]
    rw [← mul_assoc (x0 * x1 * x2 * x3) (x4 * x5 * x6) x7]
    rw [← mul_assoc (x0 * x1 * x2 * x3) (x4 * x5) x6, ← mul_assoc (x0 * x1 * x2 * x3) x4 x5]
  rw [hlhs] at hstep
  exact le_trans hstep htop

theorem am_gm_7 {R : Type} [LinearOrderedCommRing R] {x0 x1 x2 x3 x4 x5 x6 : R}
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (h6 : 0 ≤ x6) :
    pow (ofNat 7) 7 * (x0 * x1 * x2 * x3 * x4 * x5 * x6) ≤
      pow (x0 + x1 + x2 + x3 + x4 + x5 + x6) 7 := by
  let S := x0 + x1 + x2 + x3 + x4 + x5 + x6
  have hS : 0 ≤ S := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3) h4) h5) h6
  have h8 := am_gm_8
    (mul_nonneg (ofNat_nonneg 7) h0) (mul_nonneg (ofNat_nonneg 7) h1)
    (mul_nonneg (ofNat_nonneg 7) h2) (mul_nonneg (ofNat_nonneg 7) h3)
    (mul_nonneg (ofNat_nonneg 7) h4) (mul_nonneg (ofNat_nonneg 7) h5)
    (mul_nonneg (ofNat_nonneg 7) h6) hS
  have hsum : ((ofNat 7 * x0 + ofNat 7 * x1 + (ofNat 7 * x2 + ofNat 7 * x3)) +
      (ofNat 7 * x4 + ofNat 7 * x5 + (ofNat 7 * x6 + S))) = ofNat 8 * S := by
    rw [← add_assoc (ofNat 7 * x4 + ofNat 7 * x5) (ofNat 7 * x6) S]
    rw [← add_assoc (ofNat 7 * x0 + ofNat 7 * x1 + (ofNat 7 * x2 + ofNat 7 * x3)) (ofNat 7 * x4 + ofNat 7 * x5 + ofNat 7 * x6) S]
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add]
    have h7S : ofNat 7 * S + S = ofNat 8 * S := by
      have h8s : (ofNat 8 : R) = ofNat 7 + 1 := ofNat_succ 7
      rw [h8s, add_mul, one_mul]
    have hSdef : ((x0 + x1) + (x2 + x3)) + ((x4 + x5) + x6) = S := by
      change ((x0 + x1) + (x2 + x3)) + ((x4 + x5) + x6) = x0 + x1 + x2 + x3 + x4 + x5 + x6
      rw [← add_assoc (x0 + x1) x2 x3, ← add_assoc ((x0 + x1 + x2) + x3) (x4 + x5) x6, ← add_assoc ((x0 + x1 + x2) + x3) x4 x5]
    rw [hSdef, h7S]
  have hprod : (ofNat 7 * x0) * (ofNat 7 * x1) * (ofNat 7 * x2) * (ofNat 7 * x3) *
      (ofNat 7 * x4) * (ofNat 7 * x5) * (ofNat 7 * x6) * S =
      (pow (ofNat 7) 7 * (x0 * x1 * x2 * x3 * x4 * x5 * x6)) * S := by
    have h7pow : pow (ofNat 7 : R) 7 =
        ofNat 7 * ofNat 7 * ofNat 7 * ofNat 7 * ofNat 7 * ofNat 7 * ofNat 7 := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    rw [h7pow]
    rw [mul_mul_mul_comm (ofNat 7) x0 (ofNat 7) x1]
    rw [mul_mul_mul_comm (ofNat 7 * ofNat 7) (x0 * x1) (ofNat 7) x2]
    rw [mul_mul_mul_comm (ofNat 7 * ofNat 7 * ofNat 7) (x0 * x1 * x2) (ofNat 7) x3]
    rw [mul_mul_mul_comm (ofNat 7 * ofNat 7 * ofNat 7 * ofNat 7) (x0 * x1 * x2 * x3) (ofNat 7) x4]
    rw [mul_mul_mul_comm (ofNat 7 * ofNat 7 * ofNat 7 * ofNat 7 * ofNat 7) (x0 * x1 * x2 * x3 * x4) (ofNat 7) x5]
    rw [mul_mul_mul_comm (ofNat 7 * ofNat 7 * ofNat 7 * ofNat 7 * ofNat 7 * ofNat 7) (x0 * x1 * x2 * x3 * x4 * x5) (ofNat 7) x6]
  rw [hsum, pow_mul_base, hprod] at h8
  have hcan : (pow (ofNat 7) 7 * (x0 * x1 * x2 * x3 * x4 * x5 * x6)) * S ≤ pow S 8 :=
    le_of_mul_pos_le (pow_pos (ofNat_pos (R := R) (by omega)) 8) h8
  rcases (le_iff_lt_or_eq 0 S).mp hS with hSp | hS0
  · rw [pow_succ S 7, mul_comm _ S, mul_comm (pow S 7) S] at hcan
    exact le_of_mul_pos_le hSp hcan
  · have hx6 : x6 = 0 := by
      have hS0' : x6 + (x0 + x1 + x2 + x3 + x4 + x5) = 0 := by
        rw [add_comm]; exact hS0.symm
      exact nonneg_add_eq_zero_left h6 (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3) h4) h5) hS0'
    have hRHS : x0 + x1 + x2 + x3 + x4 + x5 + 0 = 0 := by
      have hsub := hS0.symm
      change x0 + x1 + x2 + x3 + x4 + x5 + x6 = 0 at hsub
      rw [hx6] at hsub
      exact hsub
    rw [hx6, mul_zero, mul_zero, hRHS, zero_pow 7 (by omega)]; exact le_refl 0

def F9 {R : Type} [CommRing R] (x0 x1 x2 : R) : R :=
  ofNat 3 * (pow x0 8 * pow x1 2) + pow x1 8 * pow x2 2 + ofNat 3 * (pow x0 6 * pow x2 4) -
    ofNat 7 * (pow x0 6 * pow x1 2 * pow x2 2)

def qA9 {R : Type} [CommRing R] (z : Fin 21 → R) : R :=
  ofNat 3 * (z ⟨1, by omega⟩ * z ⟨1, by omega⟩) + z ⟨10, by omega⟩ * z ⟨10, by omega⟩ +
    ofNat 3 * (z ⟨11, by omega⟩ * z ⟨11, by omega⟩) - ofNat 7 * (z ⟨7, by omega⟩ * z ⟨7, by omega⟩)

def inV9 {R : Type} [CommRing R] (z : Fin 21 → R) : Prop :=
  pow (z ⟨1, by omega⟩) 3 * z ⟨10, by omega⟩ * pow (z ⟨11, by omega⟩) 3 = pow (z ⟨7, by omega⟩) 7

def veronese35 {R : Type} [CommRing R] (x0 x1 x2 : R) (i : Fin 21) : R :=
  match i.val with
  | 1 => pow x0 4 * x1
  | 7 => pow x0 3 * x1 * x2
  | 10 => pow x1 4 * x2
  | 11 => pow x0 3 * pow x2 2
  | _ => 0

theorem qA9_eval_eq_F9 {R : Type} [CommRing R] (x0 x1 x2 : R) :
    qA9 (veronese35 x0 x1 x2) = F9 x0 x1 x2 := by
  unfold F9
  change ofNat 3 * ((pow x0 4 * x1) * (pow x0 4 * x1)) + (pow x1 4 * x2) * (pow x1 4 * x2) +
      ofNat 3 * ((pow x0 3 * pow x2 2) * (pow x0 3 * pow x2 2)) -
      ofNat 7 * ((pow x0 3 * x1 * x2) * (pow x0 3 * x1 * x2)) =
    ofNat 3 * (pow x0 8 * pow x1 2) + pow x1 8 * pow x2 2 + ofNat 3 * (pow x0 6 * pow x2 4) -
      ofNat 7 * (pow x0 6 * pow x1 2 * pow x2 2)
  have t1 : (pow x0 4 * x1) * (pow x0 4 * x1) = pow x0 8 * pow x1 2 := by
    rw [mul_mul_mul_comm, ← pow_add x0 4 4, ← pow_two x1]
  have t2 : (pow x1 4 * x2) * (pow x1 4 * x2) = pow x1 8 * pow x2 2 := by
    rw [mul_mul_mul_comm, ← pow_add x1 4 4, ← pow_two x2]
  have t3 : (pow x0 3 * pow x2 2) * (pow x0 3 * pow x2 2) = pow x0 6 * pow x2 4 := by
    rw [mul_mul_mul_comm, ← pow_add x0 3 3, ← pow_add x2 2 2]
  have t4 : (pow x0 3 * x1 * x2) * (pow x0 3 * x1 * x2) = pow x0 6 * pow x1 2 * pow x2 2 := by
    rw [mul_mul_mul_comm (pow x0 3 * x1) x2 (pow x0 3 * x1) x2]
    rw [mul_mul_mul_comm (pow x0 3) x1 (pow x0 3) x1, ← pow_add x0 3 3, ← pow_two x1, ← pow_two x2]
  rw [t1, t2, t3, t4]

theorem veronese35_inV9 {R : Type} [CommRing R] (x0 x1 x2 : R) :
    inV9 (veronese35 x0 x1 x2) := by
  change pow (pow x0 4 * x1) 3 * (pow x1 4 * x2) * pow (pow x0 3 * pow x2 2) 3 = pow (pow x0 3 * x1 * x2) 7
  simp only [pow_mul_base, pow_mul_exp]
  rw [mul_assoc (pow x0 12) (pow x1 3) (pow x1 4 * x2), ← mul_assoc (pow x1 3) (pow x1 4) x2, ← pow_add x1 3 4]
  rw [mul_mul_mul_comm (pow x0 12) (pow x1 7 * x2) (pow x0 9) (pow x2 6), ← pow_add x0 12 9]
  rw [mul_assoc (pow x1 7) x2 (pow x2 6), mul_comm x2 (pow x2 6), ← pow_succ x2 6]
  rw [mul_assoc (pow x0 21) (pow x1 7) (pow x2 7)]

theorem qA9_nonneg_V9 {R : Type} [LinearOrderedCommRing R] (z : Fin 21 → R) (hz : inV9 z) :
    0 ≤ qA9 z := by
  let a := z ⟨1, by omega⟩ * z ⟨1, by omega⟩
  let b := z ⟨10, by omega⟩ * z ⟨10, by omega⟩
  let c := z ⟨11, by omega⟩ * z ⟨11, by omega⟩
  let d := z ⟨7, by omega⟩ * z ⟨7, by omega⟩
  have h7 := am_gm_7 (sq_nonneg (z ⟨1, by omega⟩)) (sq_nonneg (z ⟨1, by omega⟩))
    (sq_nonneg (z ⟨1, by omega⟩)) (sq_nonneg (z ⟨10, by omega⟩))
    (sq_nonneg (z ⟨11, by omega⟩)) (sq_nonneg (z ⟨11, by omega⟩)) (sq_nonneg (z ⟨11, by omega⟩))
  have hsum : a + a + a + b + c + c + c = ofNat 3 * a + b + ofNat 3 * c := by
    have h3 : ∀ (x : R), ofNat 3 * x = x + x + x := fun x => by rw [ofNat_three, add_mul, add_mul, one_mul]
    rw [h3 a, h3 c, add_assoc (a + a + a + b + c) c c, add_assoc (a + a + a + b) c (c + c), add_assoc c c c]
  have hprod : a * a * a * b * c * c * c = pow d 7 := by
    have hz2 : pow (pow (z ⟨1, by omega⟩) 3 * z ⟨10, by omega⟩ * pow (z ⟨11, by omega⟩) 3) 2 =
        pow (pow (z ⟨7, by omega⟩) 7) 2 := by rw [hz]
    simp only [pow_mul_base, pow_mul_exp] at hz2
    have hz2' : pow a 3 * pow b 1 * pow c 3 = pow d 7 := by
      have ha3 : pow a 3 = pow (z ⟨1, by omega⟩) 6 := by
        change pow (z ⟨1, by omega⟩ * z ⟨1, by omega⟩) 3 = pow (z ⟨1, by omega⟩) 6
        rw [← pow_two, pow_mul_exp]
      have hb1 : pow b 1 = pow (z ⟨10, by omega⟩) 2 := by rw [pow_one, pow_two]
      have hc3 : pow c 3 = pow (z ⟨11, by omega⟩) 6 := by
        change pow (z ⟨11, by omega⟩ * z ⟨11, by omega⟩) 3 = pow (z ⟨11, by omega⟩) 6
        rw [← pow_two, pow_mul_exp]
      have hd7 : pow d 7 = pow (z ⟨7, by omega⟩) 14 := by
        change pow (z ⟨7, by omega⟩ * z ⟨7, by omega⟩) 7 = pow (z ⟨7, by omega⟩) 14
        rw [← pow_two, pow_mul_exp]
      rw [ha3, hb1, hc3, hd7]; exact hz2
    rw [← hz2', pow_three a, pow_one b, pow_three c, ← mul_assoc (a * a * a * b) (c * c) c, ← mul_assoc (a * a * a * b) c c]
  rw [hsum, hprod, ← pow_mul_base] at h7
  have hle : ofNat 7 * d ≤ ofNat 3 * a + b + ofNat 3 * c :=
    le_of_pow_le_pow 7 (by omega)
      (mul_nonneg (ofNat_nonneg (R := R) 7) (sq_nonneg (z ⟨7, by omega⟩)))
      (add_nonneg (add_nonneg (mul_nonneg (ofNat_nonneg (R := R) 3) (sq_nonneg (z ⟨1, by omega⟩)))
        (sq_nonneg (z ⟨10, by omega⟩)))
        (mul_nonneg (ofNat_nonneg (R := R) 3) (sq_nonneg (z ⟨11, by omega⟩)))) h7
  exact (sub_nonneg_iff _ _).mpr hle

theorem F9_nonneg {R : Type} [LinearOrderedCommRing R] (x0 x1 x2 : R) : 0 ≤ F9 x0 x1 x2 := by
  rw [← qA9_eval_eq_F9]; exact qA9_nonneg_V9 _ (veronese35_inV9 x0 x1 x2)

abbrev Poly3 (R : Type) (d : Nat) : Type := Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → R

def mul3 {R : Type} [CommRing R] (d1 d2 : Nat) (p : Poly3 R d1) (q : Poly3 R d2) : Poly3 R (d1 + d2) :=
  fun a b c =>
    finSum (d1 + 1) (fun (a1 : Fin (d1 + 1)) =>
      finSum (d1 + 1) (fun (b1 : Fin (d1 + 1)) =>
        finSum (d1 + 1) (fun (c1 : Fin (d1 + 1)) =>
          finSum (d2 + 1) (fun (a2 : Fin (d2 + 1)) =>
            finSum (d2 + 1) (fun (b2 : Fin (d2 + 1)) =>
              finSum (d2 + 1) (fun (c2 : Fin (d2 + 1)) =>
                eqMask (a1.val + a2.val) a.val * eqMask (b1.val + b2.val) b.val *
                  eqMask (c1.val + c2.val) c.val * (p a1 b1 c1 * q a2 b2 c2)))))))

def eval3 {R : Type} [CommRing R] (d : Nat) (p : Poly3 R d) (x0 x1 x2 : R) : R :=
  finSum (d + 1) (fun (a : Fin (d + 1)) =>
    finSum (d + 1) (fun (b : Fin (d + 1)) =>
      finSum (d + 1) (fun (c : Fin (d + 1)) =>
        p a b c * (pow x0 a.val * pow x1 b.val * pow x2 c.val))))

theorem mul3_unique {R : Type} [CommRing R] (d1 d2 : Nat) (p : Poly3 R d1) (q : Poly3 R d2)
    (a : Fin (d1 + d2 + 1)) (b : Fin (d1 + d2 + 1)) (c : Fin (d1 + d2 + 1))
    (a1' : Fin (d1 + 1)) (b1' : Fin (d1 + 1)) (c1' : Fin (d1 + 1))
    (a2' : Fin (d2 + 1)) (b2' : Fin (d2 + 1)) (c2' : Fin (d2 + 1))
    (ha : a1'.val + a2'.val = a.val) (hb : b1'.val + b2'.val = b.val) (hc : c1'.val + c2'.val = c.val)
    (huniq : ∀ (a1 : Fin (d1 + 1)) (b1 : Fin (d1 + 1)) (c1 : Fin (d1 + 1))
               (a2 : Fin (d2 + 1)) (b2 : Fin (d2 + 1)) (c2 : Fin (d2 + 1)),
               a1.val + a2.val = a.val → b1.val + b2.val = b.val → c1.val + c2.val = c.val →
               p a1 b1 c1 * q a2 b2 c2 ≠ 0 →
               a1 = a1' ∧ b1 = b1' ∧ c1 = c1' ∧ a2 = a2' ∧ b2 = b2' ∧ c2 = c2') :
    mul3 d1 d2 p q a b c = p a1' b1' c1' * q a2' b2' c2' := by
  have hterm : ∀ (a1 : Fin (d1 + 1)) (b1 : Fin (d1 + 1)) (c1 : Fin (d1 + 1))
      (a2 : Fin (d2 + 1)) (b2 : Fin (d2 + 1)) (c2 : Fin (d2 + 1)),
      ¬ (a1 = a1' ∧ b1 = b1' ∧ c1 = c1' ∧ a2 = a2' ∧ b2 = b2' ∧ c2 = c2') →
      eqMask (a1.val + a2.val) a.val * eqMask (b1.val + b2.val) b.val *
        eqMask (c1.val + c2.val) c.val * (p a1 b1 c1 * q a2 b2 c2) = 0 := by
    intro a1 b1 c1 a2 b2 c2 hne
    by_cases h1 : a1.val + a2.val = a.val
    · by_cases h2 : b1.val + b2.val = b.val
      · by_cases h3 : c1.val + c2.val = c.val
        · by_cases h4 : p a1 b1 c1 * q a2 b2 c2 = 0
          · rw [h4, mul_zero]
          · exact absurd (huniq a1 b1 c1 a2 b2 c2 h1 h2 h3 h4) hne
        · rw [eqMask_ne h3, mul_zero, zero_mul]
      · rw [eqMask_ne h2, mul_zero, zero_mul, zero_mul]
    · rw [eqMask_ne h1, zero_mul, zero_mul, zero_mul]
  unfold mul3
  rw [finSum_single (d1 + 1) a1'.val a1'.isLt _ (fun x hx => finSum_eq_zero _ (fun y => finSum_eq_zero _ (fun z =>
    finSum_eq_zero _ (fun u => finSum_eq_zero _ (fun v => finSum_eq_zero _ (fun w =>
      hterm x y z u v w (fun hm => hx (by rw [hm.1]))))))))]
  rw [finSum_single (d1 + 1) b1'.val b1'.isLt _ (fun y hy => finSum_eq_zero _ (fun z =>
    finSum_eq_zero _ (fun u => finSum_eq_zero _ (fun v => finSum_eq_zero _ (fun w =>
      hterm a1' y z u v w (fun hm => hy (by rw [hm.2.1])))))))]
  rw [finSum_single (d1 + 1) c1'.val c1'.isLt _ (fun z hz =>
    finSum_eq_zero _ (fun u => finSum_eq_zero _ (fun v => finSum_eq_zero _ (fun w =>
      hterm a1' b1' z u v w (fun hm => hz (by rw [hm.2.2.1]))))))]
  rw [finSum_single (d2 + 1) a2'.val a2'.isLt _ (fun u hu => finSum_eq_zero _ (fun v => finSum_eq_zero _ (fun w =>
    hterm a1' b1' c1' u v w (fun hm => hu (by rw [hm.2.2.2.1])))))]
  rw [finSum_single (d2 + 1) b2'.val b2'.isLt _ (fun v hv => finSum_eq_zero _ (fun w =>
    hterm a1' b1' c1' a2' v w (fun hm => hv (by rw [hm.2.2.2.2.1]))))]
  rw [finSum_single (d2 + 1) c2'.val c2'.isLt _ (fun w hw =>
    hterm a1' b1' c1' a2' b2' w (fun hm => hw (by rw [hm.2.2.2.2.2])))]
  rw [ha, hb, hc, eqMask_self, eqMask_self, eqMask_self, one_mul, one_mul, one_mul]

private theorem swap_1_6 {R : Type} [CommRing R] (m n1 n2 : Nat)
    (f : Fin m → Fin n1 → Fin n1 → Fin n1 → Fin n2 → Fin n2 → Fin n2 → R) :
    finSum m (fun (i : Fin m) =>
      finSum n1 (fun (a1 : Fin n1) => finSum n1 (fun (b1 : Fin n1) => finSum n1 (fun (c1 : Fin n1) =>
        finSum n2 (fun (a2 : Fin n2) => finSum n2 (fun (b2 : Fin n2) => finSum n2 (fun (c2 : Fin n2) =>
          f i a1 b1 c1 a2 b2 c2))))))) =
    finSum n1 (fun (a1 : Fin n1) => finSum n1 (fun (b1 : Fin n1) => finSum n1 (fun (c1 : Fin n1) =>
      finSum n2 (fun (a2 : Fin n2) => finSum n2 (fun (b2 : Fin n2) => finSum n2 (fun (c2 : Fin n2) =>
        finSum m (fun (i : Fin m) => f i a1 b1 c1 a2 b2 c2))))))) := by
  rw [finSum_comm m n1]; apply finSum_congr n1; intro a1
  rw [finSum_comm m n1]; apply finSum_congr n1; intro b1
  rw [finSum_comm m n1]; apply finSum_congr n1; intro c1
  rw [finSum_comm m n2]; apply finSum_congr n2; intro a2
  rw [finSum_comm m n2]; apply finSum_congr n2; intro b2
  exact finSum_comm m n2 (fun i c2 => f i a1 b1 c1 a2 b2 c2)

private theorem swap_2_6 {R : Type} [CommRing R] (m1 m2 n1 n2 : Nat)
    (f : Fin m1 → Fin m2 → Fin n1 → Fin n1 → Fin n1 → Fin n2 → Fin n2 → Fin n2 → R) :
    finSum m1 (fun (a : Fin m1) => finSum m2 (fun (b : Fin m2) =>
      finSum n1 (fun (a1 : Fin n1) => finSum n1 (fun (b1 : Fin n1) => finSum n1 (fun (c1 : Fin n1) =>
        finSum n2 (fun (a2 : Fin n2) => finSum n2 (fun (b2 : Fin n2) => finSum n2 (fun (c2 : Fin n2) =>
          f a b a1 b1 c1 a2 b2 c2)))))))) =
    finSum n1 (fun (a1 : Fin n1) => finSum n1 (fun (b1 : Fin n1) => finSum n1 (fun (c1 : Fin n1) =>
      finSum n2 (fun (a2 : Fin n2) => finSum n2 (fun (b2 : Fin n2) => finSum n2 (fun (c2 : Fin n2) =>
        finSum m1 (fun (a : Fin m1) => finSum m2 (fun (b : Fin m2) => f a b a1 b1 c1 a2 b2 c2)))))))) := by
  have h1 : finSum m1 (fun (a : Fin m1) => finSum m2 (fun (b : Fin m2) =>
      finSum n1 (fun (a1 : Fin n1) => finSum n1 (fun (b1 : Fin n1) => finSum n1 (fun (c1 : Fin n1) =>
        finSum n2 (fun (a2 : Fin n2) => finSum n2 (fun (b2 : Fin n2) => finSum n2 (fun (c2 : Fin n2) =>
          f a b a1 b1 c1 a2 b2 c2)))))))) =
      finSum m1 (fun (a : Fin m1) =>
        finSum n1 (fun (a1 : Fin n1) => finSum n1 (fun (b1 : Fin n1) => finSum n1 (fun (c1 : Fin n1) =>
          finSum n2 (fun (a2 : Fin n2) => finSum n2 (fun (b2 : Fin n2) => finSum n2 (fun (c2 : Fin n2) =>
            finSum m2 (fun (b : Fin m2) => f a b a1 b1 c1 a2 b2 c2)))))))) := by
    apply finSum_congr; intro a; exact swap_1_6 m2 n1 n2 (fun b a1 b1 c1 a2 b2 c2 => f a b a1 b1 c1 a2 b2 c2)
  exact Eq.trans h1 (swap_1_6 m1 n1 n2 (fun a a1 b1 c1 a2 b2 c2 => finSum m2 (fun (b : Fin m2) => f a b a1 b1 c1 a2 b2 c2)))

private theorem swap_3_6 {R : Type} [CommRing R] (m1 m2 m3 n1 n2 : Nat)
    (f : Fin m1 → Fin m2 → Fin m3 → Fin n1 → Fin n1 → Fin n1 → Fin n2 → Fin n2 → Fin n2 → R) :
    finSum m1 (fun (a : Fin m1) => finSum m2 (fun (b : Fin m2) => finSum m3 (fun (c : Fin m3) =>
      finSum n1 (fun (a1 : Fin n1) => finSum n1 (fun (b1 : Fin n1) => finSum n1 (fun (c1 : Fin n1) =>
        finSum n2 (fun (a2 : Fin n2) => finSum n2 (fun (b2 : Fin n2) => finSum n2 (fun (c2 : Fin n2) =>
          f a b c a1 b1 c1 a2 b2 c2))))))))) =
    finSum n1 (fun (a1 : Fin n1) => finSum n1 (fun (b1 : Fin n1) => finSum n1 (fun (c1 : Fin n1) =>
      finSum n2 (fun (a2 : Fin n2) => finSum n2 (fun (b2 : Fin n2) => finSum n2 (fun (c2 : Fin n2) =>
        finSum m1 (fun (a : Fin m1) => finSum m2 (fun (b : Fin m2) => finSum m3 (fun (c : Fin m3) =>
          f a b c a1 b1 c1 a2 b2 c2))))))))) := by
  have h1 : finSum m1 (fun (a : Fin m1) => finSum m2 (fun (b : Fin m2) => finSum m3 (fun (c : Fin m3) =>
      finSum n1 (fun (a1 : Fin n1) => finSum n1 (fun (b1 : Fin n1) => finSum n1 (fun (c1 : Fin n1) =>
        finSum n2 (fun (a2 : Fin n2) => finSum n2 (fun (b2 : Fin n2) => finSum n2 (fun (c2 : Fin n2) =>
          f a b c a1 b1 c1 a2 b2 c2))))))))) =
      finSum m1 (fun (a : Fin m1) => finSum m2 (fun (b : Fin m2) =>
        finSum n1 (fun (a1 : Fin n1) => finSum n1 (fun (b1 : Fin n1) => finSum n1 (fun (c1 : Fin n1) =>
          finSum n2 (fun (a2 : Fin n2) => finSum n2 (fun (b2 : Fin n2) => finSum n2 (fun (c2 : Fin n2) =>
            finSum m3 (fun (c : Fin m3) => f a b c a1 b1 c1 a2 b2 c2))))))))) := by
    apply finSum_congr; intro a; apply finSum_congr; intro b
    exact swap_1_6 m3 n1 n2 (fun c a1 b1 c1 a2 b2 c2 => f a b c a1 b1 c1 a2 b2 c2)
  exact Eq.trans h1 (swap_2_6 m1 m2 n1 n2 (fun a b a1 b1 c1 a2 b2 c2 => finSum m3 (fun (c : Fin m3) => f a b c a1 b1 c1 a2 b2 c2)))

theorem eval3_mul3 {R : Type} [CommRing R] (d1 d2 : Nat) (p : Poly3 R d1) (q : Poly3 R d2) (x0 x1 x2 : R) :
    eval3 (d1 + d2) (mul3 d1 d2 p q) x0 x1 x2 = eval3 d1 p x0 x1 x2 * eval3 d2 q x0 x1 x2 := by
  have hL : eval3 (d1 + d2) (mul3 d1 d2 p q) x0 x1 x2 =
      finSum (d1 + 1) (fun (a1 : Fin (d1 + 1)) => finSum (d1 + 1) (fun (b1 : Fin (d1 + 1)) =>
        finSum (d1 + 1) (fun (c1 : Fin (d1 + 1)) => finSum (d2 + 1) (fun (a2 : Fin (d2 + 1)) =>
          finSum (d2 + 1) (fun (b2 : Fin (d2 + 1)) => finSum (d2 + 1) (fun (c2 : Fin (d2 + 1)) =>
            (p a1 b1 c1 * q a2 b2 c2) * (pow x0 (a1.val + a2.val) * pow x1 (b1.val + b2.val) * pow x2 (c1.val + c2.val)))))))) := by
    unfold eval3 mul3
    have hpush : finSum (d1 + d2 + 1) (fun (a : Fin (d1 + d2 + 1)) =>
        finSum (d1 + d2 + 1) (fun (b : Fin (d1 + d2 + 1)) =>
          finSum (d1 + d2 + 1) (fun (c : Fin (d1 + d2 + 1)) =>
            (finSum (d1 + 1) (fun (a1 : Fin (d1 + 1)) => finSum (d1 + 1) (fun (b1 : Fin (d1 + 1)) =>
              finSum (d1 + 1) (fun (c1 : Fin (d1 + 1)) => finSum (d2 + 1) (fun (a2 : Fin (d2 + 1)) =>
                finSum (d2 + 1) (fun (b2 : Fin (d2 + 1)) => finSum (d2 + 1) (fun (c2 : Fin (d2 + 1)) =>
                  eqMask (a1.val + a2.val) a.val * eqMask (b1.val + b2.val) b.val *
                    eqMask (c1.val + c2.val) c.val * (p a1 b1 c1 * q a2 b2 c2)))))))) *
              (pow x0 a.val * pow x1 b.val * pow x2 c.val)))) =
        finSum (d1 + d2 + 1) (fun (a : Fin (d1 + d2 + 1)) =>
          finSum (d1 + d2 + 1) (fun (b : Fin (d1 + d2 + 1)) =>
            finSum (d1 + d2 + 1) (fun (c : Fin (d1 + d2 + 1)) =>
              finSum (d1 + 1) (fun (a1 : Fin (d1 + 1)) => finSum (d1 + 1) (fun (b1 : Fin (d1 + 1)) =>
                finSum (d1 + 1) (fun (c1 : Fin (d1 + 1)) => finSum (d2 + 1) (fun (a2 : Fin (d2 + 1)) =>
                  finSum (d2 + 1) (fun (b2 : Fin (d2 + 1)) => finSum (d2 + 1) (fun (c2 : Fin (d2 + 1)) =>
                    (eqMask (a1.val + a2.val) a.val * eqMask (b1.val + b2.val) b.val *
                      eqMask (c1.val + c2.val) c.val * (p a1 b1 c1 * q a2 b2 c2)) *
                        (pow x0 a.val * pow x1 b.val * pow x2 c.val)))))))))) := by
      apply finSum_congr; intro a; apply finSum_congr; intro b; apply finSum_congr; intro c
      rw [← finSum_mul_right]; apply finSum_congr; intro a1
      rw [← finSum_mul_right]; apply finSum_congr; intro b1
      rw [← finSum_mul_right]; apply finSum_congr; intro c1
      rw [← finSum_mul_right]; apply finSum_congr; intro a2
      rw [← finSum_mul_right]; apply finSum_congr; intro b2
      exact (finSum_mul_right (d2 + 1) _ _).symm
    rw [hpush, swap_3_6 (d1 + d2 + 1) (d1 + d2 + 1) (d1 + d2 + 1) (d1 + 1) (d2 + 1)]
    apply finSum_congr; intro a1; apply finSum_congr; intro b1; apply finSum_congr; intro c1
    apply finSum_congr; intro a2; apply finSum_congr; intro b2; apply finSum_congr; intro c2
    have ha_lt : a1.val + a2.val < d1 + d2 + 1 := by have := a1.isLt; have := a2.isLt; omega
    have hb_lt : b1.val + b2.val < d1 + d2 + 1 := by have := b1.isLt; have := b2.isLt; omega
    have hc_lt : c1.val + c2.val < d1 + d2 + 1 := by have := c1.isLt; have := c2.isLt; omega
    rw [finSum_single (d1 + d2 + 1) (a1.val + a2.val) ha_lt _ (fun a ha =>
          finSum_eq_zero _ (fun b => finSum_eq_zero _ (fun c => by
            rw [eqMask_ne ha.symm, zero_mul, zero_mul, zero_mul, zero_mul])))]
    rw [finSum_single (d1 + d2 + 1) (b1.val + b2.val) hb_lt _ (fun b hb =>
          finSum_eq_zero _ (fun c => by rw [eqMask_ne hb.symm, mul_zero, zero_mul, zero_mul, zero_mul]))]
    rw [finSum_single (d1 + d2 + 1) (c1.val + c2.val) hc_lt _ (fun c hc => by
          rw [eqMask_ne hc.symm, mul_zero, zero_mul, zero_mul])]
    dsimp only; rw [eqMask_self, eqMask_self, eqMask_self, one_mul, one_mul, one_mul]
  have hR : eval3 d1 p x0 x1 x2 * eval3 d2 q x0 x1 x2 =
      finSum (d1 + 1) (fun (a1 : Fin (d1 + 1)) => finSum (d1 + 1) (fun (b1 : Fin (d1 + 1)) =>
        finSum (d1 + 1) (fun (c1 : Fin (d1 + 1)) => finSum (d2 + 1) (fun (a2 : Fin (d2 + 1)) =>
          finSum (d2 + 1) (fun (b2 : Fin (d2 + 1)) => finSum (d2 + 1) (fun (c2 : Fin (d2 + 1)) =>
            (p a1 b1 c1 * q a2 b2 c2) * (pow x0 (a1.val + a2.val) * pow x1 (b1.val + b2.val) * pow x2 (c1.val + c2.val)))))))) := by
    unfold eval3
    rw [← finSum_mul_right]; apply finSum_congr; intro a1
    rw [← finSum_mul_right]; apply finSum_congr; intro b1
    rw [← finSum_mul_right]; apply finSum_congr; intro c1
    rw [← finSum_mul_left]; apply finSum_congr; intro a2
    rw [← finSum_mul_left]; apply finSum_congr; intro b2
    rw [← finSum_mul_left]; apply finSum_congr; intro c2
    rw [mul_mul_mul_comm, mul_mul_mul_comm (pow x0 a1.val * pow x1 b1.val) (pow x2 c1.val) (pow x0 a2.val * pow x1 b2.val) (pow x2 c2.val)]
    rw [mul_mul_mul_comm (pow x0 a1.val) (pow x1 b1.val) (pow x0 a2.val) (pow x1 b2.val)]
    rw [← pow_add x0 a1.val a2.val, ← pow_add x1 b1.val b2.val, ← pow_add x2 c1.val c2.val]
  exact Eq.trans hL hR.symm

theorem eval3_finSum {R : Type} [CommRing R] (s d : Nat) (f : Fin s → Poly3 R d) (x0 x1 x2 : R) :
    eval3 d (fun a b c => finSum s (fun (r : Fin s) => f r a b c)) x0 x1 x2 =
      finSum s (fun (r : Fin s) => eval3 d (f r) x0 x1 x2) := by
  unfold eval3
  have hpush : finSum (d + 1) (fun (a : Fin (d + 1)) => finSum (d + 1) (fun (b : Fin (d + 1)) =>
        finSum (d + 1) (fun (c : Fin (d + 1)) =>
          finSum s (fun (r : Fin s) => f r a b c) * (pow x0 a.val * pow x1 b.val * pow x2 c.val)))) =
      finSum (d + 1) (fun (a : Fin (d + 1)) => finSum (d + 1) (fun (b : Fin (d + 1)) =>
        finSum (d + 1) (fun (c : Fin (d + 1)) =>
          finSum s (fun (r : Fin s) => f r a b c * (pow x0 a.val * pow x1 b.val * pow x2 c.val))))) := by
    apply finSum_congr; intro a; apply finSum_congr; intro b; apply finSum_congr; intro c
    exact (finSum_mul_right s _ _).symm
  rw [hpush]
  have hsw1 : finSum (d + 1) (fun (a : Fin (d + 1)) => finSum (d + 1) (fun (b : Fin (d + 1)) =>
        finSum (d + 1) (fun (c : Fin (d + 1)) => finSum s (fun (r : Fin s) => f r a b c * (pow x0 a.val * pow x1 b.val * pow x2 c.val))))) =
      finSum (d + 1) (fun (a : Fin (d + 1)) => finSum (d + 1) (fun (b : Fin (d + 1)) =>
        finSum s (fun (r : Fin s) => finSum (d + 1) (fun (c : Fin (d + 1)) => f r a b c * (pow x0 a.val * pow x1 b.val * pow x2 c.val))))) := by
    apply finSum_congr; intro a; apply finSum_congr; intro b; exact finSum_comm (d + 1) s _
  have hsw2 : finSum (d + 1) (fun (a : Fin (d + 1)) => finSum (d + 1) (fun (b : Fin (d + 1)) =>
        finSum s (fun (r : Fin s) => finSum (d + 1) (fun (c : Fin (d + 1)) => f r a b c * (pow x0 a.val * pow x1 b.val * pow x2 c.val))))) =
      finSum (d + 1) (fun (a : Fin (d + 1)) => finSum s (fun (r : Fin s) =>
        finSum (d + 1) (fun (b : Fin (d + 1)) => finSum (d + 1) (fun (c : Fin (d + 1)) => f r a b c * (pow x0 a.val * pow x1 b.val * pow x2 c.val))))) := by
    apply finSum_congr; intro a; exact finSum_comm (d + 1) s _
  exact Eq.trans (Eq.trans hsw1 hsw2) (finSum_comm (d + 1) s _)

theorem eval3_add {R : Type} [CommRing R] (d : Nat) (p q : Poly3 R d) (x0 x1 x2 : R) :
    eval3 d (fun a b c => p a b c + q a b c) x0 x1 x2 = eval3 d p x0 x1 x2 + eval3 d q x0 x1 x2 := by
  unfold eval3
  have hm : ∀ (a b c : Fin (d + 1)),
      (p a b c + q a b c) * (pow x0 a.val * pow x1 b.val * pow x2 c.val) =
      p a b c * (pow x0 a.val * pow x1 b.val * pow x2 c.val) +
        q a b c * (pow x0 a.val * pow x1 b.val * pow x2 c.val) := fun a b c => add_mul _ _ _
  have h1 : finSum (d + 1) (fun (a : Fin (d + 1)) => finSum (d + 1) (fun (b : Fin (d + 1)) =>
        finSum (d + 1) (fun (c : Fin (d + 1)) =>
          (p a b c + q a b c) * (pow x0 a.val * pow x1 b.val * pow x2 c.val)))) =
      finSum (d + 1) (fun (a : Fin (d + 1)) =>
        finSum (d + 1) (fun (b : Fin (d + 1)) =>
          finSum (d + 1) (fun (c : Fin (d + 1)) => p a b c * (pow x0 a.val * pow x1 b.val * pow x2 c.val))) +
        finSum (d + 1) (fun (b : Fin (d + 1)) =>
          finSum (d + 1) (fun (c : Fin (d + 1)) => q a b c * (pow x0 a.val * pow x1 b.val * pow x2 c.val)))) := by
    apply finSum_congr; intro a; rw [← finSum_add]; apply finSum_congr; intro b
    rw [← finSum_add]; apply finSum_congr; intro c; exact hm a b c
  rw [h1, finSum_add]

theorem eval3_sub {R : Type} [CommRing R] (d : Nat) (p q : Poly3 R d) (x0 x1 x2 : R) :
    eval3 d (fun a b c => p a b c - q a b c) x0 x1 x2 = eval3 d p x0 x1 x2 - eval3 d q x0 x1 x2 := by
  have hm : eval3 d (fun a b c => -q a b c) x0 x1 x2 = -eval3 d q x0 x1 x2 := by
    unfold eval3
    have hneg1 : ∀ (y : R), -y = (-1 : R) * y := fun y => by rw [neg_mul, one_mul]
    have h1 : finSum (d + 1) (fun (a : Fin (d + 1)) => finSum (d + 1) (fun (b : Fin (d + 1)) =>
          finSum (d + 1) (fun (c : Fin (d + 1)) => (-q a b c) * (pow x0 a.val * pow x1 b.val * pow x2 c.val)))) =
        finSum (d + 1) (fun (a : Fin (d + 1)) => (-1 : R) * finSum (d + 1) (fun (b : Fin (d + 1)) =>
          finSum (d + 1) (fun (c : Fin (d + 1)) => q a b c * (pow x0 a.val * pow x1 b.val * pow x2 c.val)))) := by
      apply finSum_congr; intro a; rw [← finSum_mul_left]; apply finSum_congr; intro b
      rw [← finSum_mul_left]; apply finSum_congr; intro c; rw [neg_mul, hneg1 (q a b c * _)]
    rw [h1, finSum_mul_left, ← hneg1]
  have h2 : eval3 d (fun a b c => p a b c - q a b c) x0 x1 x2 =
      eval3 d (fun a b c => p a b c + (-q a b c)) x0 x1 x2 := by
    unfold eval3; apply finSum_congr; intro a; apply finSum_congr; intro b; apply finSum_congr; intro c
    dsimp only; rw [sub_eq_add_neg]
  rw [h2, eval3_add, hm, ← sub_eq_add_neg]

private def clampIdx (d k : Nat) : Fin (d + 1) := ⟨d - (d - k), by omega⟩

private theorem clampIdx_fin (d : Nat) (a : Fin (d + 1)) : clampIdx d a.val = a :=
  Fin.ext (by change d - (d - a.val) = a.val; have := a.isLt; omega)

theorem eval3_zero_of_all_zero {R : Type} [LinearOrderedCommRing R] (d : Nat) (p : Poly3 R d)
    (h : ∀ (x0 : R) (x1 : R) (x2 : R), eval3 d p x0 x1 x2 = 0) :
    ∀ (a : Fin (d + 1)) (b : Fin (d + 1)) (c : Fin (d + 1)), p a b c = 0 := by
  have h1 : ∀ (a : Fin (d + 1)) (x1 : R) (x2 : R),
      finSum (d + 1) (fun (b : Fin (d + 1)) => finSum (d + 1) (fun (c : Fin (d + 1)) =>
        p a b c * (pow x1 b.val * pow x2 c.val))) = 0 := by
    intro a x1 x2
    have hev : ∀ (x0 : R),
        evalUni d (fun k => finSum (d + 1) (fun (b : Fin (d + 1)) => finSum (d + 1) (fun (c : Fin (d + 1)) =>
          p (clampIdx d k) b c * (pow x1 b.val * pow x2 c.val)))) x0 = 0 := fun x0 => by
      have hm : evalUni d (fun k => finSum (d + 1) (fun (b : Fin (d + 1)) => finSum (d + 1) (fun (c : Fin (d + 1)) =>
            p (clampIdx d k) b c * (pow x1 b.val * pow x2 c.val)))) x0 = eval3 d p x0 x1 x2 := by
        unfold evalUni eval3
        apply finSum_congr; intro a'
        dsimp only; rw [clampIdx_fin d a', ← finSum_mul_right]; apply finSum_congr; intro b'
        rw [← finSum_mul_right]; apply finSum_congr; intro c'
        rw [mul_assoc (p a' b' c'), mul_comm (pow x1 b'.val * pow x2 c'.val) (pow x0 a'.val), ← mul_assoc (pow x0 a'.val)]
      rw [hm]; exact h x0 x1 x2
    have hz0 := poly_zero_of_all_zero d (fun k => finSum (d + 1) (fun (b : Fin (d + 1)) =>
      finSum (d + 1) (fun (c : Fin (d + 1)) => p (clampIdx d k) b c * (pow x1 b.val * pow x2 c.val))))
      hev a.val (by have := a.isLt; omega)
    rw [clampIdx_fin d a] at hz0; exact hz0
  have h2 : ∀ (a : Fin (d + 1)) (b : Fin (d + 1)) (x2 : R),
      finSum (d + 1) (fun (c : Fin (d + 1)) => p a b c * pow x2 c.val) = 0 := by
    intro a b x2
    have hev : ∀ (x1 : R),
        evalUni d (fun k => finSum (d + 1) (fun (c : Fin (d + 1)) => p a (clampIdx d k) c * pow x2 c.val)) x1 = 0 := fun x1 => by
      have hm : evalUni d (fun k => finSum (d + 1) (fun (c : Fin (d + 1)) => p a (clampIdx d k) c * pow x2 c.val)) x1 =
          finSum (d + 1) (fun (b' : Fin (d + 1)) =>
            finSum (d + 1) (fun (c' : Fin (d + 1)) => p a b' c' * (pow x1 b'.val * pow x2 c'.val))) := by
        unfold evalUni
        apply finSum_congr; intro b'
        dsimp only; rw [clampIdx_fin d b', ← finSum_mul_right]; apply finSum_congr; intro c'
        rw [mul_assoc (p a b' c'), mul_comm (pow x2 c'.val) (pow x1 b'.val)]
      rw [hm]; exact h1 a x1 x2
    have hz1 := poly_zero_of_all_zero d (fun k => finSum (d + 1) (fun (c : Fin (d + 1)) =>
      p a (clampIdx d k) c * pow x2 c.val)) hev b.val (by have := b.isLt; omega)
    rw [clampIdx_fin d b] at hz1; exact hz1
  intro a b c
  have hev : ∀ (x2 : R), evalUni d (fun k => p a b (clampIdx d k)) x2 = 0 := fun x2 => by
    have hm : evalUni d (fun k => p a b (clampIdx d k)) x2 =
        finSum (d + 1) (fun (c' : Fin (d + 1)) => p a b c' * pow x2 c'.val) := by
      unfold evalUni; apply finSum_congr; intro c'; dsimp only; rw [clampIdx_fin d c']
    rw [hm]; exact h2 a b x2
  have hz2 := poly_zero_of_all_zero d (fun k => p a b (clampIdx d k)) hev c.val (by have := c.isLt; omega)
  rw [clampIdx_fin d c] at hz2; exact hz2

theorem eval3_inj {R : Type} [LinearOrderedCommRing R] (d : Nat) (p q : Poly3 R d)
    (h : ∀ (x0 : R) (x1 : R) (x2 : R), eval3 d p x0 x1 x2 = eval3 d q x0 x1 x2) :
    ∀ (a : Fin (d + 1)) (b : Fin (d + 1)) (c : Fin (d + 1)), p a b c = q a b c := by
  have hz := eval3_zero_of_all_zero d (fun a b c => p a b c - q a b c) (fun x0 x1 x2 => by
    rw [eval3_sub, h x0 x1 x2, sub_self])
  intro a b c; exact eq_of_sub_eq_zero (hz a b c)

def mono3 {R : Type} [CommRing R] (d a0 b0 c0 : Nat) (v : R) : Poly3 R d :=
  fun a b c => eqMask a.val a0 * eqMask b.val b0 * eqMask c.val c0 * v

private theorem eval3_mono3 {R : Type} [CommRing R] (d a0 b0 c0 : Nat)
    (ha : a0 < d + 1) (hb : b0 < d + 1) (hc : c0 < d + 1) (v x0 x1 x2 : R) :
    eval3 d (mono3 d a0 b0 c0 v) x0 x1 x2 = v * (pow x0 a0 * pow x1 b0 * pow x2 c0) := by
  unfold eval3 mono3
  rw [finSum_single (d + 1) a0 ha _ (fun a ha' => finSum_eq_zero _ (fun b => finSum_eq_zero _ (fun c => by
    rw [eqMask_ne ha', zero_mul, zero_mul, zero_mul, zero_mul])))]
  rw [finSum_single (d + 1) b0 hb _ (fun b hb' => finSum_eq_zero _ (fun c => by
    rw [eqMask_ne hb', mul_zero, zero_mul, zero_mul, zero_mul]))]
  rw [finSum_single (d + 1) c0 hc _ (fun c hc' => by
    rw [eqMask_ne hc', mul_zero, zero_mul, zero_mul])]
  dsimp only; rw [eqMask_self, eqMask_self, eqMask_self, one_mul, one_mul, one_mul]

def F9Poly {R : Type} [CommRing R] : Poly3 R 10 :=
  fun a b c =>
    mono3 10 8 2 0 (ofNat 3) a b c +
    mono3 10 0 8 2 1 a b c +
    mono3 10 6 0 4 (ofNat 3) a b c +
    mono3 10 6 2 2 (-(ofNat 7)) a b c

theorem eval3_F9Poly {R : Type} [CommRing R] (x0 x1 x2 : R) :
    eval3 10 F9Poly x0 x1 x2 = F9 x0 x1 x2 := by
  unfold F9Poly F9
  rw [eval3_add, eval3_add, eval3_add]
  rw [eval3_mono3 10 8 2 0 (by omega) (by omega) (by omega)]
  rw [eval3_mono3 10 0 8 2 (by omega) (by omega) (by omega)]
  rw [eval3_mono3 10 6 0 4 (by omega) (by omega) (by omega)]
  rw [eval3_mono3 10 6 2 2 (by omega) (by omega) (by omega)]
  simp only [pow_zero, mul_one, one_mul]
  rw [neg_mul, sub_eq_add_neg]

private theorem mono3_zero {R : Type} [CommRing R] (d a0 b0 c0 : Nat) (v : R)
    (a b c : Fin (d + 1)) (h : ¬ (a.val = a0 ∧ b.val = b0 ∧ c.val = c0)) :
    mono3 d a0 b0 c0 v a b c = 0 := by
  unfold mono3
  by_cases ha : a.val = a0
  · by_cases hb : b.val = b0
    · by_cases hc : c.val = c0
      · exact absurd ⟨ha, hb, hc⟩ h
      · rw [eqMask_ne hc, mul_zero, zero_mul]
    · rw [eqMask_ne hb, mul_zero, zero_mul, zero_mul]
  · rw [eqMask_ne ha, zero_mul, zero_mul, zero_mul]

private theorem F9Poly_eq_zero_of {R : Type} [CommRing R] (a b c : Fin 11)
    (h1 : ¬ (a.val = 8 ∧ b.val = 2 ∧ c.val = 0))
    (h2 : ¬ (a.val = 0 ∧ b.val = 8 ∧ c.val = 2))
    (h3 : ¬ (a.val = 6 ∧ b.val = 0 ∧ c.val = 4))
    (h4 : ¬ (a.val = 6 ∧ b.val = 2 ∧ c.val = 2)) :
    (F9Poly a b c : R) = 0 := by
  unfold F9Poly
  rw [mono3_zero 10 8 2 0 _ a b c h1, mono3_zero 10 0 8 2 _ a b c h2,
      mono3_zero 10 6 0 4 _ a b c h3, mono3_zero 10 6 2 2 _ a b c h4,
      add_zero, add_zero, add_zero]

private theorem F9Poly_622 {R : Type} [CommRing R] :
    (F9Poly ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ : R) = -(ofNat 7) := by
  unfold F9Poly
  rw [mono3_zero 10 8 2 0 (ofNat 3) ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ (by omega),
      mono3_zero 10 0 8 2 1 ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ (by omega),
      mono3_zero 10 6 0 4 (ofNat 3) ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ (by omega)]
  unfold mono3; dsimp only
  have h : (0 : R) + 0 + 0 + 1 * 1 * 1 * -(ofNat 7) = -(ofNat 7) := by
    rw [zero_add, zero_add, zero_add, one_mul, one_mul, one_mul]
  exact h

theorem poly_weight_vanish {R : Type} [LinearOrderedCommRing R] (s : Nat) (g : Fin s → Poly3 R 5)
    (hsum : ∀ (a : Fin 11) (b : Fin 11) (c : Fin 11),
      F9Poly a b c = finSum s (fun (r : Fin s) => mul3 5 5 (g r) (g r) a b c))
    (w : Nat → Nat → Nat → Nat)
    (hw_add : ∀ (a1 b1 c1 a2 b2 c2 : Nat),
      w (a1 + a2) (b1 + b2) (c1 + c2) = w a1 b1 c1 + w a2 b2 c2)
    (hw_inj : ∀ (a1 b1 c1 a2 b2 c2 : Fin 6),
      w a1.val b1.val c1.val = w a2.val b2.val c2.val → a1 = a2 ∧ b1 = b2 ∧ c1 = c2)
    (B : Nat)
    (hF : ∀ (a : Fin 11) (b : Fin 11) (c : Fin 11),
      w a.val b.val c.val < 2 * B → (F9Poly a b c : R) = 0) :
    ∀ (k : Nat), k < B → ∀ (r : Fin s) (a : Fin 6) (b : Fin 6) (c : Fin 6),
      w a.val b.val c.val ≤ k → g r a b c = 0 := by
  intro k
  induction k with
  | zero =>
    intro hkB r a b c hwk
    have hw0 : w a.val b.val c.val = 0 := by omega
    have ha2 : 2 * a.val < 11 := by have := a.isLt; omega
    have hb2 : 2 * b.val < 11 := by have := b.isLt; omega
    have hc2 : 2 * c.val < 11 := by have := c.isLt; omega
    have hF0 := hF ⟨2 * a.val, ha2⟩ ⟨2 * b.val, hb2⟩ ⟨2 * c.val, hc2⟩ (by
      have h2w : w (a.val + a.val) (b.val + b.val) (c.val + c.val) = w a.val b.val c.val + w a.val b.val c.val :=
        hw_add a.val b.val c.val a.val b.val c.val
      have h2eq : 2 * a.val = a.val + a.val := by omega
      have h2b : 2 * b.val = b.val + b.val := by omega
      have h2c : 2 * c.val = c.val + c.val := by omega
      change w (2 * a.val) (2 * b.val) (2 * c.val) < 2 * B
      rw [h2eq, h2b, h2c, h2w]; omega)
    rw [hsum ⟨2 * a.val, ha2⟩ ⟨2 * b.val, hb2⟩ ⟨2 * c.val, hc2⟩] at hF0
    have hmul : ∀ (r' : Fin s),
        mul3 5 5 (g r') (g r') ⟨2 * a.val, ha2⟩ ⟨2 * b.val, hb2⟩ ⟨2 * c.val, hc2⟩ =
          g r' a b c * g r' a b c := by
      intro r'
      apply mul3_unique 5 5 (g r') (g r') ⟨2 * a.val, ha2⟩ ⟨2 * b.val, hb2⟩ ⟨2 * c.val, hc2⟩
        a b c a b c (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      intro a1 b1 c1 a2 b2 c2 ha' hb' hc' _
      have hwsum : w a1.val b1.val c1.val + w a2.val b2.val c2.val = 0 := by
        dsimp only at ha' hb' hc'
        rw [← hw_add a1.val b1.val c1.val a2.val b2.val c2.val, ha', hb', hc']
        have h2w := hw_add a.val b.val c.val a.val b.val c.val
        have h2a : 2 * a.val = a.val + a.val := by omega
        have h2b : 2 * b.val = b.val + b.val := by omega
        have h2c : 2 * c.val = c.val + c.val := by omega
        rw [h2a, h2b, h2c, h2w]; omega
      have h1 := hw_inj a1 b1 c1 a b c (by omega)
      have h2 := hw_inj a2 b2 c2 a b c (by omega)
      exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩
    have hss : finSum s (fun (r' : Fin s) => g r' a b c * g r' a b c) = 0 := by
      rw [← hF0]; apply finSum_congr s; intro r'; exact (hmul r').symm
    exact sum_sq_eq_zero s (fun (r' : Fin s) => g r' a b c) hss r
  | succ m ih =>
    intro hkB r a b c hwk
    by_cases hle : w a.val b.val c.val ≤ m
    · exact ih (by omega) r a b c hle
    · have hweq : w a.val b.val c.val = m + 1 := by omega
      have ih' := ih (by omega)
      have ha2 : 2 * a.val < 11 := by have := a.isLt; omega
      have hb2 : 2 * b.val < 11 := by have := b.isLt; omega
      have hc2 : 2 * c.val < 11 := by have := c.isLt; omega
      have hF0 := hF ⟨2 * a.val, ha2⟩ ⟨2 * b.val, hb2⟩ ⟨2 * c.val, hc2⟩ (by
        have h2w := hw_add a.val b.val c.val a.val b.val c.val
        have h2a : 2 * a.val = a.val + a.val := by omega
        have h2b : 2 * b.val = b.val + b.val := by omega
        have h2c : 2 * c.val = c.val + c.val := by omega
        change w (2 * a.val) (2 * b.val) (2 * c.val) < 2 * B
        rw [h2a, h2b, h2c, h2w]; omega)
      rw [hsum ⟨2 * a.val, ha2⟩ ⟨2 * b.val, hb2⟩ ⟨2 * c.val, hc2⟩] at hF0
      have hmul : ∀ (r' : Fin s),
          mul3 5 5 (g r') (g r') ⟨2 * a.val, ha2⟩ ⟨2 * b.val, hb2⟩ ⟨2 * c.val, hc2⟩ =
            g r' a b c * g r' a b c := by
        intro r'
        apply mul3_unique 5 5 (g r') (g r') ⟨2 * a.val, ha2⟩ ⟨2 * b.val, hb2⟩ ⟨2 * c.val, hc2⟩
          a b c a b c (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        intro a1 b1 c1 a2 b2 c2 ha' hb' hc' hne0
        have hw1gt : ¬ (w a1.val b1.val c1.val ≤ m) := fun hm =>
          hne0 (by rw [ih' r' a1 b1 c1 hm, zero_mul])
        have hw2gt : ¬ (w a2.val b2.val c2.val ≤ m) := fun hm =>
          hne0 (by rw [ih' r' a2 b2 c2 hm, mul_zero])
        have hwsum : w a1.val b1.val c1.val + w a2.val b2.val c2.val = 2 * (m + 1) := by
          dsimp only at ha' hb' hc'
          rw [← hw_add a1.val b1.val c1.val a2.val b2.val c2.val, ha', hb', hc']
          have h2w := hw_add a.val b.val c.val a.val b.val c.val
          have h2a : 2 * a.val = a.val + a.val := by omega
          have h2b : 2 * b.val = b.val + b.val := by omega
          have h2c : 2 * c.val = c.val + c.val := by omega
          rw [h2a, h2b, h2c, h2w]; omega
        have h1 := hw_inj a1 b1 c1 a b c (by omega)
        have h2 := hw_inj a2 b2 c2 a b c (by omega)
        exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩
      have hss : finSum s (fun (r' : Fin s) => g r' a b c * g r' a b c) = 0 := by
        rw [← hF0]; apply finSum_congr s; intro r'; exact (hmul r').symm
      exact sum_sq_eq_zero s (fun (r' : Fin s) => g r' a b c) hss r

private def ex32W1 (a b c : Nat) : Nat := 49 * (a + 4 * c) + 7 * b + c
private def ex32W2 (a b c : Nat) : Nat := 49 * (4 * a + 3 * b) + 7 * a + c
private def ex32W3 (a b c : Nat) : Nat := 49 * (2 * b + c) + 7 * a + b

theorem F9_not_sos {R : Type} [LinearOrderedCommRing R] :
    ¬ ∃ (s : Nat) (g : Fin s → Poly3 R 5),
      ∀ (a : Fin 11) (b : Fin 11) (c : Fin 11),
        F9Poly a b c = finSum s (fun (r : Fin s) => mul3 5 5 (g r) (g r) a b c) := by
  rintro ⟨s, g, hsum⟩
  have hb1 : ∀ (r : Fin s) (a : Fin 6) (b : Fin 6) (c : Fin 6),
      g r a b c ≠ 0 → 4 ≤ a.val + 4 * c.val := by
    intro r a b c hne
    by_cases hlt : a.val + 4 * c.val < 4
    · exfalso; apply hne
      apply poly_weight_vanish s g hsum ex32W1 (fun a1 b1 c1 a2 b2 c2 => by unfold ex32W1; omega)
        (fun a1 b1 c1 a2 b2 c2 hw => by
          have ha1' := a1.isLt; have hb1' := b1.isLt; have hc1' := c1.isLt
          have ha2' := a2.isLt; have hb2' := b2.isLt; have hc2' := c2.isLt
          unfold ex32W1 at hw; exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩)
        196 (fun A B C hw => by
          unfold ex32W1 at hw
          have h1 : ¬ (A.val = 8 ∧ B.val = 2 ∧ C.val = 0) := by omega
          have h2 : ¬ (A.val = 0 ∧ B.val = 8 ∧ C.val = 2) := by omega
          have h3 : ¬ (A.val = 6 ∧ B.val = 0 ∧ C.val = 4) := by omega
          have h4 : ¬ (A.val = 6 ∧ B.val = 2 ∧ C.val = 2) := by omega
          exact F9Poly_eq_zero_of A B C h1 h2 h3 h4)
        187 (by omega) r a b c (by have hb' := b.isLt; have hc' := c.isLt; unfold ex32W1; omega)
    · omega
  have hb2 : ∀ (r : Fin s) (a : Fin 6) (b : Fin 6) (c : Fin 6),
      g r a b c ≠ 0 → 12 ≤ 4 * a.val + 3 * b.val := by
    intro r a b c hne
    by_cases hlt : 4 * a.val + 3 * b.val < 12
    · exfalso; apply hne
      apply poly_weight_vanish s g hsum ex32W2 (fun a1 b1 c1 a2 b2 c2 => by unfold ex32W2; omega)
        (fun a1 b1 c1 a2 b2 c2 hw => by
          have ha1' := a1.isLt; have hb1' := b1.isLt; have hc1' := c1.isLt
          have ha2' := a2.isLt; have hb2' := b2.isLt; have hc2' := c2.isLt
          unfold ex32W2 at hw; exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩)
        588 (fun A B C hw => by
          unfold ex32W2 at hw
          have h1 : ¬ (A.val = 8 ∧ B.val = 2 ∧ C.val = 0) := by omega
          have h2 : ¬ (A.val = 0 ∧ B.val = 8 ∧ C.val = 2) := by omega
          have h3 : ¬ (A.val = 6 ∧ B.val = 0 ∧ C.val = 4) := by omega
          have h4 : ¬ (A.val = 6 ∧ B.val = 2 ∧ C.val = 2) := by omega
          exact F9Poly_eq_zero_of A B C h1 h2 h3 h4)
        579 (by omega) r a b c (by have ha' := a.isLt; have hc' := c.isLt; unfold ex32W2; omega)
    · omega
  have hb3 : ∀ (r : Fin s) (a : Fin 6) (b : Fin 6) (c : Fin 6),
      g r a b c ≠ 0 → 2 ≤ 2 * b.val + c.val := by
    intro r a b c hne
    by_cases hlt : 2 * b.val + c.val < 2
    · exfalso; apply hne
      apply poly_weight_vanish s g hsum ex32W3 (fun a1 b1 c1 a2 b2 c2 => by unfold ex32W3; omega)
        (fun a1 b1 c1 a2 b2 c2 hw => by
          have ha1' := a1.isLt; have hb1' := b1.isLt; have hc1' := c1.isLt
          have ha2' := a2.isLt; have hb2' := b2.isLt; have hc2' := c2.isLt
          unfold ex32W3 at hw; exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩)
        98 (fun A B C hw => by
          unfold ex32W3 at hw
          have h1 : ¬ (A.val = 8 ∧ B.val = 2 ∧ C.val = 0) := by omega
          have h2 : ¬ (A.val = 0 ∧ B.val = 8 ∧ C.val = 2) := by omega
          have h3 : ¬ (A.val = 6 ∧ B.val = 0 ∧ C.val = 4) := by omega
          have h4 : ¬ (A.val = 6 ∧ B.val = 2 ∧ C.val = 2) := by omega
          exact F9Poly_eq_zero_of A B C h1 h2 h3 h4)
        89 (by omega) r a b c (by have ha' := a.isLt; have hb' := b.isLt; unfold ex32W3; omega)
    · omega
  have h622 := hsum ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩
  rw [F9Poly_622] at h622
  have h311 : ∀ (r : Fin s),
      mul3 5 5 (g r) (g r) ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ =
        g r ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ * g r ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ := by
    intro r
    apply mul3_unique 5 5 (g r) (g r) ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩
      ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
      rfl rfl rfl
    intro a1 b1 c1 a2 b2 c2 ha hb hc hmul
    dsimp only at ha hb hc
    have hg1 : g r a1 b1 c1 ≠ 0 := fun h => hmul (by rw [h, zero_mul])
    have hg2 : g r a2 b2 c2 ≠ 0 := fun h => hmul (by rw [h, mul_zero])
    have hw1_1 := hb1 r a1 b1 c1 hg1; have hw1_2 := hb1 r a2 b2 c2 hg2
    have hw2_1 := hb2 r a1 b1 c1 hg1; have hw2_2 := hb2 r a2 b2 c2 hg2
    have hw3_1 := hb3 r a1 b1 c1 hg1; have hw3_2 := hb3 r a2 b2 c2 hg2
    have ha1' := a1.isLt; have hb1' := b1.isLt; have hc1' := c1.isLt
    have ha2' := a2.isLt; have hb2' := b2.isLt; have hc2' := c2.isLt
    exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega),
           Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
  have hsq : finSum s (fun (r : Fin s) =>
      g r ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ * g r ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩) = -(ofNat 7) := by
    rw [h622]; apply finSum_congr s; intro r; exact (h311 r).symm
  have hnn : (0 : R) ≤ -(ofNat 7) := by rw [← hsq]; exact finSum_nonneg s (fun _ => sq_nonneg _)
  exact not_lt_of_le hnn (neg_lt_zero_of_pos (ofNat_pos (R := R) (by omega)))

theorem F9_not_sos_eval {R : Type} [LinearOrderedCommRing R] :
    ¬ ∃ (s : Nat) (g : Fin s → Poly3 R 5),
      ∀ (x0 : R) (x1 : R) (x2 : R),
        F9 x0 x1 x2 = finSum s (fun (r : Fin s) => eval3 5 (g r) x0 x1 x2 * eval3 5 (g r) x0 x1 x2) := by
  rintro ⟨s, g, hev⟩
  apply F9_not_sos (R := R)
  refine ⟨s, g, ?_⟩
  apply eval3_inj 10 F9Poly (fun a b c => finSum s (fun (r : Fin s) => mul3 5 5 (g r) (g r) a b c))
  intro x0 x1 x2
  rw [eval3_F9Poly, hev x0 x1 x2, eval3_finSum]
  apply finSum_congr s; intro r
  exact (eval3_mul3 5 5 (g r) (g r) x0 x1 x2).symm

theorem ex32_witness_C9_not_Sigma310 {R : Type} [LinearOrderedCommRing R] :
    (∀ (z : Fin 21 → R), inV9 z → 0 ≤ qA9 z) ∧
    (∀ (x0 : R) (x1 : R) (x2 : R), qA9 (veronese35 x0 x1 x2) = F9 x0 x1 x2 ∧ inV9 (veronese35 x0 x1 x2) ∧ 0 ≤ F9 x0 x1 x2) ∧
    (¬ ∃ (s : Nat) (g : Fin s → Poly3 R 5),
      ∀ (x0 : R) (x1 : R) (x2 : R),
        F9 x0 x1 x2 = finSum s (fun (r : Fin s) => eval3 5 (g r) x0 x1 x2 * eval3 5 (g r) x0 x1 x2)) :=
  ⟨qA9_nonneg_V9, fun x0 x1 x2 => ⟨qA9_eval_eq_F9 x0 x1 x2, veronese35_inV9 x0 x1 x2, F9_nonneg x0 x1 x2⟩, F9_not_sos_eval⟩

end Example32

-- ============================================================================
-- Section 6: Concrete Instantiations over Int and RatQ
-- ============================================================================
section ConcreteInstantiations

theorem op6_int :
    ((∀ (x0 : Int) (x1 : Int) (x2 : Int), qFrak6 (mB (vec4 x0 x1 x2 x2)) = 0) ∧
     (∀ (z : Fin 8 → Int), inW2_binomials z → 0 ≤ qFrak6 z)) ∧
    ¬ ((∀ (x0 : Int) (x1 : Int) (x2 : Int), -qFrak6 (mB (vec4 x0 x1 x2 x2)) = 0) ∧
       (∀ (z : Fin 8 → Int), inW2_binomials z → 0 ≤ -qFrak6 z)) :=
  op6_dieudonne_linearity_fails (R := Int)

theorem op6_ratQ :
    ((∀ (x0 : RatQ) (x1 : RatQ) (x2 : RatQ), qFrak6 (mB (vec4 x0 x1 x2 x2)) = 0) ∧
     (∀ (z : Fin 8 → RatQ), inW2_binomials z → 0 ≤ qFrak6 z)) ∧
    ¬ ((∀ (x0 : RatQ) (x1 : RatQ) (x2 : RatQ), -qFrak6 (mB (vec4 x0 x1 x2 x2)) = 0) ∧
       (∀ (z : Fin 8 → RatQ), inW2_binomials z → 0 ≤ -qFrak6 z)) :=
  op6_dieudonne_linearity_fails (R := RatQ)

theorem op5_int :
    (∀ (z : Fin 10 → Int), inW1 z → 0 ≤ q5 z) ∧
    (¬ ∀ (z : Fin 10 → Int), 0 ≤ q5 z) ∧
    (∀ (x : Fin 3 → Int), qFrak5 (m33 x) = 0) ∧
    (∀ (z : Fin 10 → Int), 0 ≤ q5 z + qFrak5 z) :=
  ⟨op5_q_nonneg_W1, op5_q_not_global_psd, op5_qfrk_vanishes_veronese, fun z => (op5_sum_sos z).2⟩

theorem op5_ratQ :
    (∀ (z : Fin 10 → RatQ), inW1 z → 0 ≤ q5 z) ∧
    (¬ ∀ (z : Fin 10 → RatQ), 0 ≤ q5 z) ∧
    (∀ (x : Fin 3 → RatQ), qFrak5 (m33 x) = 0) ∧
    (∀ (z : Fin 10 → RatQ), 0 ≤ q5 z + qFrak5 z) :=
  ⟨op5_q_nonneg_W1, op5_q_not_global_psd, op5_qfrk_vanishes_veronese, fun z => (op5_sum_sos z).2⟩

theorem ex32_int :
    (∀ (x0 : Int) (x1 : Int) (x2 : Int), 0 ≤ F9 x0 x1 x2) ∧
    (¬ ∃ (s : Nat) (g : Fin s → Poly3 Int 5),
      ∀ (x0 : Int) (x1 : Int) (x2 : Int),
        F9 x0 x1 x2 = finSum s (fun (r : Fin s) => eval3 5 (g r) x0 x1 x2 * eval3 5 (g r) x0 x1 x2)) :=
  ⟨F9_nonneg, F9_not_sos_eval⟩

theorem ex32_ratQ :
    (∀ (x0 : RatQ) (x1 : RatQ) (x2 : RatQ), 0 ≤ F9 x0 x1 x2) ∧
    (¬ ∃ (s : Nat) (g : Fin s → Poly3 RatQ 5),
      ∀ (x0 : RatQ) (x1 : RatQ) (x2 : RatQ),
        F9 x0 x1 x2 = finSum s (fun (r : Fin s) => eval3 5 (g r) x0 x1 x2 * eval3 5 (g r) x0 x1 x2)) :=
  ⟨F9_nonneg, F9_not_sos_eval⟩

end ConcreteInstantiations

end FORM20705
