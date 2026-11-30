/-!
FORM-21168 · arXiv:1408.3457
Pingzhi Yuan, Zilong He, Lihua You,
"New result and some open problems on the primitive degree of nonnegative tensors" (2014).

This self-contained Lean 4.36.0 (`Init`-only, zero Mathlib) formalization settles three
open problem families from Section 4 of arXiv:1408.3457 over an axiom-free ordered
semiring interface `PosSemiring R` (equipped with `root : R → R` satisfying `root 0 = 0`
and `∀ a, 0 < a → 0 < root a`, modeled by ℝ≥0 with `x ↦ x^(1/(m-1))` and concretely
instantiated here for `Nat` and nonnegative rationals `NNRat`):

1. Conjecture 4.5 (`\label{con45}`):
   Verbatim statement: "Let A be a nonnegative tensor with order m and dimension n.
   Then A is primitive if and only if A is irreducible and there exists some j ∈ [n]
   such that A is j-primitive."
   - Disproved for ALL m ≥ 3 and ALL n ≥ 3 via an explicit counterexample tensor that is
     irreducible and 1-primitive (γ₁(A) = 1), yet not primitive (T_A^r(e_2) stays supported
     in {e_2, e_3} and M(A^r)_{1,2} = 0 for all r ≥ 1).
   - Positive dichotomy proved: Conjecture 4.5 holds for n = 2 (all m ≥ 2) and for
     m = 2 (all n ≥ 2, Proposition 4.4).

2. Question 4.2 (`\label{pro42}`):
   Verbatim statement: "Let A be a nonnegative primitive tensor with order m and dimension n.
   Does there exist two positive integers a, b with a < b such that
   {γ₁(A), γ₂(A), ..., γ_n(A)} = [a, b]^o?"
   - Literal a < b statement disproved for all m ≥ 2, n ≥ 2 via the all-ones tensor J
     (whose j-primitive degree set is {1}).
   - Substantial interval question (even allowing a ≤ b) disproved for ALL m ≥ 3 and
     ALL n ≥ 4 via an explicit primitive tensor with γ₁(A) = 1, γ_j(A) = 3 for all j ≥ 2,
     and γ(A) = 3, so {γ₁(A), ..., γ_n(A)} = {1, 3} misses 2.
   - Positive interval property proved for m = 2 (all n ≥ 2): for every primitive matrix,
     {γ₁(A), ..., γ_n(A)} = [a, b]^o for some 1 ≤ a ≤ b.

3. Questions 4.11 & 4.12 (`\label{pro411}`, `\label{pro412}`):
   Verbatim statements:
   - Question 4.11: "Let m (≥ 3), n (≥ 2) be positive integers. Then r(m, n) = ? Can you
     characterize the extremal tensor?"
   - Question 4.12: "Does there exist gaps in R_j(m, n)?"
   - General upper bound proved: r(m, n) ≤ 2^n - 3 for all m ≥ 2, n ≥ 2.
   - Completely settled for n = 2 (all m ≥ 2): r(m, 2) = 1 and R_j(m, 2) = {1} for every
     j ∈ [2], together with a full characterization of extremal tensors (noting that this
     also refutes Propositions 4.6 and 4.8 of the paper at n = 2).
   - Completely settled for n = 3 (all m ≥ 3): r(m, 3) = 4 and R_j(m, 3) = {1, 2, 3, 4}
     for every j ∈ [3] (no gaps), together with a complete characterization of extremal
     support-evolution trajectories.

Explicitly UNADDRESSED / NOT CLAIMED:
  - Question 4.1 (`\label{pro41}`): characterization of primitive tensors achieving γ(A) = (n-1)^2 + 1.
  - Question 4.16 (`\label{pro416}`): strongly primitive degree and strongly exponent set.
  - Exact values of r(m, n) and existence of gaps in R_j(m, n) for n ≥ 4 (beyond r(m,n) ≤ 2^n - 3).
-/

namespace FORM21168

/-! ## Section 1: Elementary Helpers and Ordered Semiring Interface -/

private theorem finExt {n : Nat} {a b : Fin n} (h : a.val = b.val) : a = b := by
  cases a with
  | mk va ha =>
    cases b with
    | mk vb hb =>
      cases h
      rfl

private def natEqBool : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqBool a b

private theorem natEqBool_eq_true (a b : Nat) : natEqBool a b = true ↔ a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ b' => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
    | succ b' =>
      have hih := ih b'
      constructor
      · intro h
        have h1 : a' = b' := hih.mp h
        omega
      · intro h
        have h1 : a' = b' := by omega
        exact hih.mpr h1

private theorem natEqBool_eq_false (a b : Nat) : natEqBool a b = false ↔ a ≠ b := by
  have ht := natEqBool_eq_true a b
  cases h : natEqBool a b with
  | true =>
    constructor
    · intro hf
      exact Bool.noConfusion hf
    · intro hne
      exact False.elim (hne (ht.mp h))
  | false =>
    constructor
    · intro _ heq
      have ht' : natEqBool a b = true := ht.mpr heq
      rw [h] at ht'
      exact Bool.noConfusion ht'
    · intro _
      rfl

private def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

private theorem natLeBool_eq_true (a b : Nat) : natLeBool a b = true ↔ a ≤ b := by
  induction a generalizing b with
  | zero =>
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => by omega⟩
    | succ b' =>
      have hih := ih b'
      constructor
      · intro h
        have h1 : a' ≤ b' := hih.mp h
        omega
      · intro h
        have h1 : a' ≤ b' := by omega
        exact hih.mpr h1

private theorem natLeBool_eq_false (a b : Nat) : natLeBool a b = false ↔ ¬ (a ≤ b) := by
  have ht := natLeBool_eq_true a b
  cases h : natLeBool a b with
  | true =>
    constructor
    · intro hf
      exact Bool.noConfusion hf
    · intro hnot
      exact False.elim (hnot (ht.mp h))
  | false =>
    constructor
    · intro _ hle
      have ht' : natLeBool a b = true := ht.mpr hle
      rw [h] at ht'
      exact Bool.noConfusion ht'
    · intro _
      rfl

private theorem bool_and_eq_true (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h.1
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h.1
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h.2
  · exact ⟨rfl, rfl⟩
  · rfl

private theorem bool_or_eq_true (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  · exact Bool.noConfusion h
  · cases h with | inl h1 => exact Bool.noConfusion h1 | inr h2 => exact Bool.noConfusion h2
  · exact Or.inr rfl
  · rfl
  · exact Or.inl rfl
  · rfl
  · exact Or.inl rfl
  · rfl

private def allFin : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allFin k (fun (i : Fin k) => p ⟨i.val, by have hi := i.isLt; omega⟩) && p ⟨k, by omega⟩

private theorem allFin_eq_true (k : Nat) (p : Fin k → Bool) :
    allFin k p = true ↔ ∀ (i : Fin k), p i = true := by
  induction k with
  | zero =>
    constructor
    · intro _ i
      exact False.elim (by have hi := i.isLt; omega)
    · intro _
      rfl
  | succ k' ih =>
    have hih := ih (fun (i : Fin k') => p ⟨i.val, by have hi := i.isLt; omega⟩)
    constructor
    · intro h i
      have hand := (bool_and_eq_true _ _).mp h
      have hi : i.val < k' ∨ i.val = k' := by
        have hlt := i.isLt
        omega
      cases hi with
      | inl hlt =>
        have hsub := hih.mp hand.1 ⟨i.val, hlt⟩
        have heq : (⟨i.val, by omega⟩ : Fin (k' + 1)) = i := finExt rfl
        rw [heq] at hsub
        exact hsub
      | inr heqv =>
        have heq : (⟨k', by omega⟩ : Fin (k' + 1)) = i := finExt heqv.symm
        rw [← heq]
        exact hand.2
    · intro hall
      have h1 : allFin k' (fun (i : Fin k') => p ⟨i.val, by have hi := i.isLt; omega⟩) = true :=
        hih.mpr (fun (i : Fin k') => hall ⟨i.val, by have hi := i.isLt; omega⟩)
      have h2 : p ⟨k', by omega⟩ = true := hall ⟨k', by omega⟩
      exact (bool_and_eq_true _ _).mpr ⟨h1, h2⟩

private theorem allFin_eq_false (k : Nat) (p : Fin k → Bool) :
    allFin k p = false ↔ ∃ (i : Fin k), p i = false := by
  have ht := allFin_eq_true k p
  cases h : allFin k p with
  | true =>
    constructor
    · intro hf
      exact Bool.noConfusion hf
    · intro hex
      cases hex with
      | intro i hi =>
        have hp := ht.mp h i
        rw [hi] at hp
        exact Bool.noConfusion hp
  | false =>
    constructor
    · intro _
      cases Classical.em (∃ (i : Fin k), p i = false) with
      | inl hex => exact hex
      | inr hnex =>
        have hall : ∀ (i : Fin k), p i = true := by
          intro i
          cases hpi : p i with
          | true => rfl
          | false => exact False.elim (hnex ⟨i, hpi⟩)
        have ht' : allFin k p = true := ht.mpr hall
        rw [h] at ht'
        exact Bool.noConfusion ht'
    · intro _
      rfl

/-- Classical conversion of a `Prop` to `Bool`, avoiding `Classical.propDecidable` naming. -/
private noncomputable def propToBool (P : Prop) : Bool :=
  Classical.choose (show ∃ (b : Bool), (b = true ↔ P) from
    match Classical.em P with
    | Or.inl hp => ⟨true, ⟨fun _ => hp, fun _ => rfl⟩⟩
    | Or.inr hnp => ⟨false, ⟨fun hf => Bool.noConfusion hf, fun hp => False.elim (hnp hp)⟩⟩)

private theorem propToBool_iff (P : Prop) : propToBool P = true ↔ P :=
  Classical.choose_spec (show ∃ (b : Bool), (b = true ↔ P) from
    match Classical.em P with
    | Or.inl hp => ⟨true, ⟨fun _ => hp, fun _ => rfl⟩⟩
    | Or.inr hnp => ⟨false, ⟨fun hf => Bool.noConfusion hf, fun hp => False.elim (hnp hp)⟩⟩)

/-- Axiom-free ordered semiring interface for nonnegative scalars (e.g. ℝ≥0, ℚ≥0, ℕ).
    `root` models `x ↦ x^(1/(m-1))` on ℝ≥0 (or `id` on ℚ≥0, ℕ), needing only
    `root 0 = 0` and `0 < x → 0 < root x`. -/
class PosSemiring (R : Type) [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] where
  root : R → R
  zero_add : ∀ (a : R), (0 : R) + a = a
  add_zero : ∀ (a : R), a + (0 : R) = a
  add_assoc : ∀ (a b c : R), (a + b) + c = a + (b + c)
  add_comm : ∀ (a b : R), a + b = b + a
  zero_mul : ∀ (a : R), (0 : R) * a = (0 : R)
  mul_zero : ∀ (a : R), a * (0 : R) = (0 : R)
  one_mul : ∀ (a : R), (1 : R) * a = a
  mul_one : ∀ (a : R), a * (1 : R) = a
  mul_assoc : ∀ (a b c : R), (a * b) * c = a * (b * c)
  mul_comm : ∀ (a b : R), a * b = b * a
  left_distrib : ∀ (a b c : R), a * (b + c) = a * b + a * c
  right_distrib : ∀ (a b c : R), (a + b) * c = a * c + b * c
  zero_lt_one : (0 : R) < (1 : R)
  zero_not_lt : ¬ ((0 : R) < (0 : R))
  zero_or_pos : ∀ (a : R), a = (0 : R) ∨ (0 : R) < a
  add_pos_iff : ∀ (a b : R), (0 : R) < a + b ↔ (0 : R) < a ∨ (0 : R) < b
  mul_pos_iff : ∀ (a b : R), (0 : R) < a * b ↔ (0 : R) < a ∧ (0 : R) < b
  root_zero : root (0 : R) = (0 : R)
  root_pos : ∀ (a : R), (0 : R) < a → (0 : R) < root a

theorem root_pos_iff {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    (a : R) : (0 : R) < PosSemiring.root a ↔ (0 : R) < a := by
  constructor
  · intro hr
    cases PosSemiring.zero_or_pos a with
    | inl hz =>
      rw [hz, PosSemiring.root_zero] at hr
      exact False.elim (PosSemiring.zero_not_lt hr)
    | inr hp => exact hp
  · exact PosSemiring.root_pos a

/-- `0`/`1` indicator from a `Bool`. -/
abbrev boolInd {R : Type} [OfNat R 0] [OfNat R 1] (b : Bool) : R :=
  match b with
  | true => (1 : R)
  | false => (0 : R)

private theorem boolInd_pos_iff {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1]
    [PosSemiring R] (b : Bool) : (0 : R) < boolInd (R := R) b ↔ b = true := by
  cases b with
  | false =>
    constructor
    · intro h
      exact False.elim (PosSemiring.zero_not_lt h)
    · intro h
      exact Bool.noConfusion h
  | true =>
    exact ⟨fun _ => rfl, fun _ => PosSemiring.zero_lt_one⟩

private theorem boolInd_eq_zero_of_false {R : Type} [OfNat R 0] [OfNat R 1]
    (b : Bool) (h : b = false) : boolInd (R := R) b = (0 : R) := by
  rw [h]

/-! ### Concrete Instances: `Nat` and `NNRat` (ℚ≥0) -/

private theorem nat_zero_mul (a : Nat) : 0 * a = 0 := by
  induction a with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, ih]

private theorem nat_mul_one (a : Nat) : a * 1 = a := by
  have h0 : a * 0 = 0 := rfl
  rw [Nat.mul_succ, h0]
  omega

private theorem nat_one_mul (a : Nat) : 1 * a = a := by
  induction a with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, ih]

private theorem nat_left_distrib (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    have h1 : b + (k + 1) = (b + k) + 1 := rfl
    rw [h1, Nat.mul_succ, ih, Nat.mul_succ]
    omega

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, ih]
    omega

private theorem nat_mul_comm (a b : Nat) : a * b = b * a := by
  induction b with
  | zero => rw [nat_zero_mul]; rfl
  | succ k ih => rw [Nat.mul_succ, Nat.succ_mul, ih]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, ih, Nat.mul_succ, nat_left_distrib]

private theorem nat_mul_swap23 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nat_mul_assoc, ← nat_mul_assoc b c d, nat_mul_comm b c, nat_mul_assoc c b d, ← nat_mul_assoc]

private theorem nat_mul_pos_iff (a b : Nat) : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  cases a with
  | zero =>
    rw [nat_zero_mul]
    exact ⟨fun h => by omega, fun h => by omega⟩
  | succ a' =>
    cases b with
    | zero =>
      exact ⟨fun h => by omega, fun h => by omega⟩
    | succ b' =>
      rw [Nat.mul_succ]
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

instance : PosSemiring Nat where
  root := id
  zero_add := fun (a : Nat) => by omega
  add_zero := fun (a : Nat) => by omega
  add_assoc := fun (a b c : Nat) => by omega
  add_comm := fun (a b : Nat) => by omega
  zero_mul := nat_zero_mul
  mul_zero := fun (_ : Nat) => rfl
  one_mul := nat_one_mul
  mul_one := nat_mul_one
  mul_assoc := nat_mul_assoc
  mul_comm := nat_mul_comm
  left_distrib := nat_left_distrib
  right_distrib := nat_right_distrib
  zero_lt_one := by omega
  zero_not_lt := by omega
  zero_or_pos := fun (a : Nat) => by omega
  add_pos_iff := fun (a b : Nat) => by omega
  mul_pos_iff := nat_mul_pos_iff
  root_zero := rfl
  root_pos := fun (_ : Nat) (h : 0 < _) => h

private theorem nat_mul_lt_cancel (a b c : Nat) (hlt : a < b) (hc : 0 < c) : a * c < b * c := by
  induction c with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [nat_mul_one, nat_mul_one]
      exact hlt
    | succ k' =>
      have hih : a * (k' + 1) < b * (k' + 1) := ih (by omega)
      have h1 : a * (k' + 1 + 1) = a * (k' + 1) + a := Nat.mul_succ a (k' + 1)
      have h2 : b * (k' + 1 + 1) = b * (k' + 1) + b := Nat.mul_succ b (k' + 1)
      rw [h1, h2]
      omega

private theorem nat_mul_eq_cancel (a b c : Nat) (hc : 0 < c) (heq : a * c = b * c) : a = b := by
  have htri : a < b ∨ a = b ∨ b < a := by omega
  cases htri with
  | inl hlt =>
    have h1 := nat_mul_lt_cancel a b c hlt hc
    omega
  | inr hrest =>
    cases hrest with
    | inl eq => exact eq
    | inr hgt =>
      have h1 := nat_mul_lt_cancel b a c hgt hc
      omega

private theorem nat_mul_lt_iff_of_pos (a b c : Nat) (hc : 0 < c) : a * c < b * c ↔ a < b := by
  constructor
  · intro h
    have htri : a < b ∨ b ≤ a := by omega
    cases htri with
    | inl hlt => exact hlt
    | inr hle =>
      have hnot : b < a ∨ b = a := by omega
      cases hnot with
      | inl hba =>
        have h1 := nat_mul_lt_cancel b a c hba hc
        omega
      | inr hba =>
        rw [hba] at h
        omega
  · intro h
    exact nat_mul_lt_cancel a b c h hc

/-- Raw pair representation of nonnegative rationals `num / den` with `den > 0`. -/
structure NNRatRaw where
  num : Nat
  den : Nat
  den_pos : 0 < den

private def nnratRel (x y : NNRatRaw) : Prop :=
  x.num * y.den = y.num * x.den

private theorem nnratRel_refl (x : NNRatRaw) : nnratRel x x := rfl

/-- Quotient type of nonnegative rationals ℚ≥0. -/
def NNRat : Type := Quot nnratRel

private def nnratMk (n d : Nat) (hd : 0 < d) : NNRat :=
  Quot.mk nnratRel ⟨n, d, hd⟩

private def nnratAddRaw (x y : NNRatRaw) : NNRatRaw :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, (nat_mul_pos_iff _ _).mpr ⟨x.den_pos, y.den_pos⟩⟩

private def nnratMulRaw (x y : NNRatRaw) : NNRatRaw :=
  ⟨x.num * y.num, x.den * y.den, (nat_mul_pos_iff _ _).mpr ⟨x.den_pos, y.den_pos⟩⟩

private theorem nnratAddRaw_respects (x₁ x₂ y₁ y₂ : NNRatRaw)
    (hx : nnratRel x₁ x₂) (hy : nnratRel y₁ y₂) :
    nnratRel (nnratAddRaw x₁ y₁) (nnratAddRaw x₂ y₂) := by
  dsimp [nnratRel, nnratAddRaw]
  have hx' : x₁.num * x₂.den = x₂.num * x₁.den := hx
  have hy' : y₁.num * y₂.den = y₂.num * y₁.den := hy
  rw [nat_right_distrib, nat_right_distrib]
  have t1 : (x₁.num * y₁.den) * (x₂.den * y₂.den) = (x₂.num * y₂.den) * (x₁.den * y₁.den) := by
    rw [nat_mul_swap23 x₁.num y₁.den x₂.den y₂.den, hx',
        nat_mul_comm y₁.den y₂.den,
        nat_mul_swap23 x₂.num x₁.den y₂.den y₁.den]
  have t2 : (y₁.num * x₁.den) * (x₂.den * y₂.den) = (y₂.num * x₂.den) * (x₁.den * y₁.den) := by
    rw [nat_mul_comm x₂.den y₂.den, nat_mul_swap23 y₁.num x₁.den y₂.den x₂.den, hy',
        nat_mul_comm x₁.den x₂.den, nat_mul_swap23 y₂.num y₁.den x₂.den x₁.den,
        nat_mul_comm y₁.den x₁.den]
  rw [t1, t2]

private theorem nnratMulRaw_respects (x₁ x₂ y₁ y₂ : NNRatRaw)
    (hx : nnratRel x₁ x₂) (hy : nnratRel y₁ y₂) :
    nnratRel (nnratMulRaw x₁ y₁) (nnratMulRaw x₂ y₂) := by
  dsimp [nnratRel, nnratMulRaw]
  have hx' : x₁.num * x₂.den = x₂.num * x₁.den := hx
  have hy' : y₁.num * y₂.den = y₂.num * y₁.den := hy
  rw [nat_mul_swap23 x₁.num y₁.num x₂.den y₂.den, hx', hy',
      nat_mul_swap23 x₂.num x₁.den y₂.num y₁.den]

private def nnratAdd : NNRat → NNRat → NNRat :=
  Quot.lift
    (fun (x : NNRatRaw) => Quot.lift (fun (y : NNRatRaw) => Quot.mk nnratRel (nnratAddRaw x y))
      (fun (y₁ y₂ : NNRatRaw) (hy : nnratRel y₁ y₂) =>
        Quot.sound (nnratAddRaw_respects x x y₁ y₂ (nnratRel_refl x) hy)))
    (fun (x₁ x₂ : NNRatRaw) (hx : nnratRel x₁ x₂) =>
      funext (Quot.ind (fun (y : NNRatRaw) =>
        Quot.sound (nnratAddRaw_respects x₁ x₂ y y hx (nnratRel_refl y)))))

private def nnratMul : NNRat → NNRat → NNRat :=
  Quot.lift
    (fun (x : NNRatRaw) => Quot.lift (fun (y : NNRatRaw) => Quot.mk nnratRel (nnratMulRaw x y))
      (fun (y₁ y₂ : NNRatRaw) (hy : nnratRel y₁ y₂) =>
        Quot.sound (nnratMulRaw_respects x x y₁ y₂ (nnratRel_refl x) hy)))
    (fun (x₁ x₂ : NNRatRaw) (hx : nnratRel x₁ x₂) =>
      funext (Quot.ind (fun (y : NNRatRaw) =>
        Quot.sound (nnratMulRaw_respects x₁ x₂ y y hx (nnratRel_refl y)))))

private theorem nnratLtRaw_respects (x₁ x₂ y₁ y₂ : NNRatRaw)
    (hx : nnratRel x₁ x₂) (hy : nnratRel y₁ y₂) :
    (x₁.num * y₁.den < y₁.num * x₁.den) = (x₂.num * y₂.den < y₂.num * x₂.den) := by
  apply propext
  have hd12 : 0 < x₂.den * y₂.den := (nat_mul_pos_iff _ _).mpr ⟨x₂.den_pos, y₂.den_pos⟩
  have hd11 : 0 < x₁.den * y₁.den := (nat_mul_pos_iff _ _).mpr ⟨x₁.den_pos, y₁.den_pos⟩
  have hA : (x₁.num * y₁.den) * (x₂.den * y₂.den) = (x₂.num * y₂.den) * (x₁.den * y₁.den) := by
    rw [nat_mul_swap23 x₁.num y₁.den x₂.den y₂.den, hx,
        nat_mul_comm y₁.den y₂.den,
        nat_mul_swap23 x₂.num x₁.den y₂.den y₁.den]
  have hB : (y₁.num * x₁.den) * (x₂.den * y₂.den) = (y₂.num * x₂.den) * (x₁.den * y₁.den) := by
    rw [nat_mul_comm x₂.den y₂.den, nat_mul_swap23 y₁.num x₁.den y₂.den x₂.den, hy,
        nat_mul_comm x₁.den x₂.den, nat_mul_swap23 y₂.num y₁.den x₂.den x₁.den,
        nat_mul_comm y₁.den x₁.den]
  constructor
  · intro h
    have h' := nat_mul_lt_cancel (x₁.num * y₁.den) (y₁.num * x₁.den) (x₂.den * y₂.den) h hd12
    rw [hA, hB] at h'
    exact (nat_mul_lt_iff_of_pos _ _ _ hd11).mp h'
  · intro h
    have h' := nat_mul_lt_cancel (x₂.num * y₂.den) (y₂.num * x₂.den) (x₁.den * y₁.den) h hd11
    rw [← hA, ← hB] at h'
    exact (nat_mul_lt_iff_of_pos _ _ _ hd12).mp h'

private def nnratLt : NNRat → NNRat → Prop :=
  Quot.lift
    (fun (x : NNRatRaw) => Quot.lift (fun (y : NNRatRaw) => x.num * y.den < y.num * x.den)
      (fun (y₁ y₂ : NNRatRaw) (hy : nnratRel y₁ y₂) =>
        nnratLtRaw_respects x x y₁ y₂ (nnratRel_refl x) hy))
    (fun (x₁ x₂ : NNRatRaw) (hx : nnratRel x₁ x₂) =>
      funext (Quot.ind (fun (y : NNRatRaw) =>
        nnratLtRaw_respects x₁ x₂ y y hx (nnratRel_refl y))))

instance : OfNat NNRat 0 where ofNat := nnratMk 0 1 (by omega)
instance : OfNat NNRat 1 where ofNat := nnratMk 1 1 (by omega)
instance : Add NNRat where add := nnratAdd
instance : Mul NNRat where mul := nnratMul
instance : LT NNRat where lt := nnratLt

private theorem nnrat_zero_add (a : NNRat) : (0 : NNRat) + a = a := by
  induction a using Quot.ind with
  | _ x =>
    apply Quot.sound
    dsimp [nnratRel, nnratAddRaw]
    rw [nat_zero_mul, nat_mul_one, nat_one_mul, Nat.zero_add]

private theorem nnrat_add_comm (a b : NNRat) : a + b = b + a := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      apply Quot.sound
      dsimp [nnratRel, nnratAddRaw]
      rw [nat_mul_comm x.den y.den, Nat.add_comm (x.num * y.den) (y.num * x.den)]

private theorem nnrat_add_zero (a : NNRat) : a + (0 : NNRat) = a := by
  rw [nnrat_add_comm, nnrat_zero_add]

private theorem nnrat_add_assoc (a b c : NNRat) : (a + b) + c = a + (b + c) := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      induction c using Quot.ind with
      | _ z =>
        apply Quot.sound
        dsimp [nnratRel, nnratAddRaw]
        simp only [nat_right_distrib]
        have t1 : (x.num * y.den * z.den) * (x.den * (y.den * z.den))
                = (x.num * (y.den * z.den)) * (x.den * y.den * z.den) := by
          rw [nat_mul_assoc x.num y.den z.den, ← nat_mul_assoc x.den y.den z.den]
        have t2 : (y.num * x.den * z.den) * (x.den * (y.den * z.den))
                = (y.num * z.den * x.den) * (x.den * y.den * z.den) := by
          rw [nat_mul_assoc y.num x.den z.den, nat_mul_comm x.den z.den, ← nat_mul_assoc y.num z.den x.den,
              ← nat_mul_assoc x.den y.den z.den]
        have t3 : (z.num * (x.den * y.den)) * (x.den * (y.den * z.den))
                = (z.num * y.den * x.den) * (x.den * y.den * z.den) := by
          have ha : z.num * (x.den * y.den) = z.num * y.den * x.den := by
            rw [nat_mul_comm x.den y.den, ← nat_mul_assoc z.num y.den x.den]
          have hb : x.den * (y.den * z.den) = x.den * y.den * z.den := by
            rw [← nat_mul_assoc x.den y.den z.den]
          rw [ha, hb]
        rw [t1, t2, t3]
        omega

private theorem nnrat_zero_mul (a : NNRat) : (0 : NNRat) * a = (0 : NNRat) := by
  induction a using Quot.ind with
  | _ x =>
    apply Quot.sound
    dsimp [nnratRel, nnratMulRaw]
    rw [nat_zero_mul, nat_zero_mul, nat_zero_mul]

private theorem nnrat_mul_comm (a b : NNRat) : a * b = b * a := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      apply Quot.sound
      dsimp [nnratRel, nnratMulRaw]
      rw [nat_mul_comm x.num y.num, nat_mul_comm x.den y.den]

private theorem nnrat_mul_zero (a : NNRat) : a * (0 : NNRat) = (0 : NNRat) := by
  rw [nnrat_mul_comm, nnrat_zero_mul]

private theorem nnrat_one_mul (a : NNRat) : (1 : NNRat) * a = a := by
  induction a using Quot.ind with
  | _ x =>
    apply Quot.sound
    dsimp [nnratRel, nnratMulRaw]
    rw [nat_one_mul, nat_one_mul]

private theorem nnrat_mul_one (a : NNRat) : a * (1 : NNRat) = a := by
  rw [nnrat_mul_comm, nnrat_one_mul]

private theorem nnrat_mul_assoc (a b c : NNRat) : (a * b) * c = a * (b * c) := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      induction c using Quot.ind with
      | _ z =>
        apply Quot.sound
        dsimp [nnratRel, nnratMulRaw]
        rw [nat_mul_assoc x.num y.num z.num, nat_mul_assoc x.den y.den z.den]

private theorem nnrat_left_distrib (a b c : NNRat) : a * (b + c) = a * b + a * c := by
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      induction c using Quot.ind with
      | _ z =>
        apply Quot.sound
        dsimp [nnratRel, nnratAddRaw, nnratMulRaw]
        rw [nat_left_distrib, nat_right_distrib, nat_right_distrib]
        have s1 : x.num * (y.num * z.den) * (x.den * y.den * (x.den * z.den))
                = (x.num * y.num * (x.den * z.den)) * (x.den * (y.den * z.den)) := by
          rw [← nat_mul_assoc x.num y.num z.den, nat_mul_comm (x.den * y.den) (x.den * z.den),
              nat_mul_swap23 (x.num * y.num) z.den (x.den * z.den) (x.den * y.den),
              nat_mul_comm z.den (x.den * y.den), nat_mul_assoc x.den y.den z.den]
        have s2 : x.num * (z.num * y.den) * (x.den * y.den * (x.den * z.den))
                = (x.num * z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) := by
          rw [← nat_mul_assoc x.num z.num y.den,
              nat_mul_swap23 (x.num * z.num) y.den (x.den * y.den) (x.den * z.den),
              nat_mul_comm x.den z.den, ← nat_mul_assoc y.den z.den x.den,
              nat_mul_comm (y.den * z.den) x.den]
        rw [s1, s2]

private theorem nnrat_right_distrib (a b c : NNRat) : (a + b) * c = a * c + b * c := by
  rw [nnrat_mul_comm, nnrat_left_distrib, nnrat_mul_comm c a, nnrat_mul_comm c b]

private theorem nnrat_zero_lt_iff (a : NNRat) :
    ((0 : NNRat) < a) ↔ Quot.lift (fun (x : NNRatRaw) => 0 < x.num)
      (fun (x y : NNRatRaw) (h : nnratRel x y) => by
        apply propext
        have h' : x.num * y.den = y.num * x.den := h
        have hpx : 0 < x.den := x.den_pos
        have hpy : 0 < y.den := y.den_pos
        constructor
        · intro hx
          have hm : 0 < x.num * y.den := (nat_mul_pos_iff _ _).mpr ⟨hx, hpy⟩
          rw [h'] at hm
          exact ((nat_mul_pos_iff _ _).mp hm).1
        · intro hy
          have hm : 0 < y.num * x.den := (nat_mul_pos_iff _ _).mpr ⟨hy, hpx⟩
          rw [← h'] at hm
          exact ((nat_mul_pos_iff _ _).mp hm).1) a := by
  induction a using Quot.ind with
  | _ x =>
    show (0 * x.den < x.num * 1) ↔ (0 < x.num)
    constructor
    · intro h
      rw [nat_zero_mul, nat_mul_one] at h
      exact h
    · intro h
      rw [nat_zero_mul, nat_mul_one]
      exact h

instance : PosSemiring NNRat where
  root := id
  zero_add := nnrat_zero_add
  add_zero := nnrat_add_zero
  add_assoc := nnrat_add_assoc
  add_comm := nnrat_add_comm
  zero_mul := nnrat_zero_mul
  mul_zero := nnrat_mul_zero
  one_mul := nnrat_one_mul
  mul_one := nnrat_mul_one
  mul_assoc := nnrat_mul_assoc
  mul_comm := nnrat_mul_comm
  left_distrib := nnrat_left_distrib
  right_distrib := nnrat_right_distrib
  zero_lt_one := by
    show 0 * 1 < 1 * 1
    rw [nat_zero_mul, nat_mul_one]
    omega
  zero_not_lt := by
    show ¬ (0 * 1 < 0 * 1)
    rw [nat_zero_mul]
    omega
  zero_or_pos := by
    intro a
    induction a using Quot.ind with
    | _ x =>
      cases h : x.num with
      | zero =>
        left
        apply Quot.sound
        dsimp [nnratRel]
        rw [h, nat_zero_mul, nat_zero_mul]
      | succ k =>
        right
        show 0 * x.den < x.num * 1
        rw [h, nat_zero_mul, nat_mul_one]
        omega
  add_pos_iff := by
    intro a b
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        change (0 * (x.den * y.den) < (x.num * y.den + y.num * x.den) * 1) ↔
          (0 * x.den < x.num * 1 ∨ 0 * y.den < y.num * 1)
        rw [nat_zero_mul, nat_zero_mul, nat_zero_mul, nat_mul_one, nat_mul_one, nat_mul_one]
        have hx := x.den_pos
        have hy := y.den_pos
        constructor
        · intro h
          have hxsplit : x.num = 0 ∨ 0 < x.num := by omega
          have hysplit : y.num = 0 ∨ 0 < y.num := by omega
          cases hxsplit with
          | inl hxz =>
            cases hysplit with
            | inl hyz =>
              rw [hxz, hyz, nat_zero_mul, nat_zero_mul] at h
              omega
            | inr hyp => exact Or.inr hyp
          | inr hxp => exact Or.inl hxp
        · intro h
          cases h with
          | inl hxp =>
            have h1 : 0 < x.num * y.den := (nat_mul_pos_iff _ _).mpr ⟨hxp, hy⟩
            omega
          | inr hyp =>
            have h2 : 0 < y.num * x.den := (nat_mul_pos_iff _ _).mpr ⟨hyp, hx⟩
            omega
  mul_pos_iff := by
    intro a b
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        change (0 * (x.den * y.den) < (x.num * y.num) * 1) ↔
          (0 * x.den < x.num * 1 ∧ 0 * y.den < y.num * 1)
        rw [nat_zero_mul, nat_zero_mul, nat_zero_mul, nat_mul_one, nat_mul_one, nat_mul_one]
        exact nat_mul_pos_iff x.num y.num
  root_zero := rfl
  root_pos := fun (a : NNRat) (h : (0 : NNRat) < a) => h

/-! ### Finite Sums, Products, and Multi-Index Sums -/

def finSum {R : Type} [Add R] [OfNat R 0] : (n : Nat) → (Fin n → R) → R
  | 0, _ => (0 : R)
  | n + 1, f => finSum n (fun (i : Fin n) => f ⟨i.val, by have hi := i.isLt; omega⟩) + f ⟨n, by omega⟩

def finProd {R : Type} [Mul R] [OfNat R 1] : (n : Nat) → (Fin n → R) → R
  | 0, _ => (1 : R)
  | n + 1, f => finProd n (fun (i : Fin n) => f ⟨i.val, by have hi := i.isLt; omega⟩) * f ⟨n, by omega⟩

def headTailCons {n k : Nat} (a : Fin n) (α : Fin k → Fin n) : Fin (k + 1) → Fin n :=
  fun (i : Fin (k + 1)) =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨j + 1, hj⟩ => α ⟨j, by omega⟩

private theorem headTailCons_zero {n k : Nat} (a : Fin n) (α : Fin k → Fin n) :
    headTailCons a α ⟨0, by omega⟩ = a := rfl

private theorem headTailCons_succ {n k : Nat} (a : Fin n) (α : Fin k → Fin n) (j : Fin k) :
    headTailCons a α ⟨j.val + 1, by have hj := j.isLt; omega⟩ = α j :=
  congrArg α (finExt rfl)

private theorem headTailCons_eta {n k : Nat} (β : Fin (k + 1) → Fin n) :
    headTailCons (β ⟨0, by omega⟩) (fun (j : Fin k) => β ⟨j.val + 1, by have hj := j.isLt; omega⟩) = β := by
  apply funext
  intro i
  cases i with
  | mk v hv =>
    cases v with
    | zero => rfl
    | succ j => rfl

def tupleSum {R : Type} [Add R] [OfNat R 0] (n : Nat) :
    (k : Nat) → ((Fin k → Fin n) → R) → R
  | 0, g => g (fun (i : Fin 0) => False.elim (by have hi := i.isLt; omega))
  | k + 1, g => finSum n (fun (a : Fin n) => tupleSum n k (fun (α : Fin k → Fin n) => g (headTailCons a α)))

theorem finSum_pos_iff {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    (n : Nat) (f : Fin n → R) :
    (0 : R) < finSum n f ↔ ∃ (i : Fin n), (0 : R) < f i := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact False.elim (PosSemiring.zero_not_lt h)
    · intro hex
      cases hex with
      | intro i _ => exact False.elim (by have hi := i.isLt; omega)
  | succ n' ih =>
    have hih := ih (fun (i : Fin n') => f ⟨i.val, by have hi := i.isLt; omega⟩)
    show (0 : R) < finSum n' (fun (i : Fin n') => f ⟨i.val, by have hi := i.isLt; omega⟩) + f ⟨n', by omega⟩ ↔ _
    rw [PosSemiring.add_pos_iff, hih]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | intro i hi => exact ⟨⟨i.val, by have hi' := i.isLt; omega⟩, hi⟩
      | inr h2 =>
        exact ⟨⟨n', by omega⟩, h2⟩
    · intro hex
      cases hex with
      | intro j hj =>
        have hsplit : j.val < n' ∨ j.val = n' := by
          have hjlt := j.isLt
          omega
        cases hsplit with
        | inl hlt =>
          left
          refine ⟨⟨j.val, hlt⟩, ?_⟩
          have heq : (⟨j.val, by omega⟩ : Fin (n' + 1)) = j := finExt rfl
          rw [heq]
          exact hj
        | inr heqv =>
          right
          have heq : (⟨n', by omega⟩ : Fin (n' + 1)) = j := finExt heqv.symm
          rw [heq]
          exact hj

theorem finProd_pos_iff {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    (n : Nat) (f : Fin n → R) :
    (0 : R) < finProd n f ↔ ∀ (i : Fin n), (0 : R) < f i := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact False.elim (by have hi := i.isLt; omega)
    · intro _
      exact PosSemiring.zero_lt_one
  | succ n' ih =>
    have hih := ih (fun (i : Fin n') => f ⟨i.val, by have hi := i.isLt; omega⟩)
    show (0 : R) < finProd n' (fun (i : Fin n') => f ⟨i.val, by have hi := i.isLt; omega⟩) * f ⟨n', by omega⟩ ↔ _
    rw [PosSemiring.mul_pos_iff, hih]
    constructor
    · intro h i
      have hsplit : i.val < n' ∨ i.val = n' := by
        have hilt := i.isLt
        omega
      cases hsplit with
      | inl hlt =>
        have h1 := h.1 ⟨i.val, hlt⟩
        have heq : (⟨i.val, by omega⟩ : Fin (n' + 1)) = i := finExt rfl
        rw [heq] at h1
        exact h1
      | inr heqv =>
        have heq : (⟨n', by omega⟩ : Fin (n' + 1)) = i := finExt heqv.symm
        rw [← heq]
        exact h.2
    · intro hall
      exact ⟨fun (i : Fin n') => hall ⟨i.val, by have hi := i.isLt; omega⟩, hall ⟨n', by omega⟩⟩

theorem tupleSum_pos_iff {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    (n k : Nat) (g : (Fin k → Fin n) → R) :
    (0 : R) < tupleSum n k g ↔ ∃ (α : Fin k → Fin n), (0 : R) < g α := by
  induction k with
  | zero =>
    dsimp [tupleSum]
    constructor
    · intro h
      exact ⟨fun (i : Fin 0) => False.elim (by have hi := i.isLt; omega), h⟩
    · intro hex
      cases hex with
      | intro α hα =>
        have heq : (fun (i : Fin 0) => (False.elim (by have hi := i.isLt; omega) : Fin n)) = α := by
          apply funext
          intro i
          exact False.elim (by have hi := i.isLt; omega)
        rw [heq]
        exact hα
  | succ k' ih =>
    show (0 : R) < finSum n (fun (a : Fin n) => tupleSum n k' (fun (α : Fin k' → Fin n) => g (headTailCons a α))) ↔ _
    rw [finSum_pos_iff]
    constructor
    · intro hex
      cases hex with
      | intro a ha =>
        have ha' := (ih (fun (α : Fin k' → Fin n) => g (headTailCons a α))).mp ha
        cases ha' with
        | intro α hα => exact ⟨headTailCons a α, hα⟩
    · intro hex
      cases hex with
      | intro β hβ =>
        refine ⟨β ⟨0, by omega⟩, ?_⟩
        refine (ih (fun (α : Fin k' → Fin n) => g (headTailCons (β ⟨0, by omega⟩) α))).mpr ?_
        refine ⟨fun (j : Fin k') => β ⟨j.val + 1, by have hj := j.isLt; omega⟩, ?_⟩
        rw [headTailCons_eta]
        exact hβ


/-! ## Section 2: Shao Tensor Product, Powers, Majorization Matrix, and Primitivity -/

abbrev Tensor (R : Type) (m n : Nat) := (Fin m → Fin n) → R

private theorem nat_mul_le_mul_right {a b : Nat} (c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  induction c with
  | zero => exact by omega
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    omega

private theorem blockIdx_lt {m' k' : Nat} (t : Fin m') (s : Fin k') :
    t.val * k' + s.val + 1 < m' * k' + 1 := by
  have ht : t.val < m' := t.isLt
  have hs : s.val < k' := s.isLt
  have hmul : (t.val + 1) * k' ≤ m' * k' := nat_mul_le_mul_right k' (by omega)
  rw [Nat.succ_mul] at hmul
  omega

def blockSlice {n m' k' : Nat} (γ : Fin (m' * k' + 1) → Fin n) (t : Fin m') :
    Fin k' → Fin n :=
  fun (s : Fin k') => γ ⟨t.val * k' + s.val + 1, blockIdx_lt t s⟩

/-- Shao's general product (Definition 1.2 of arXiv:1408.3457):
    for `A` of order `m' + 1` and `B` of order `k' + 1`, `tensorMul A B` has order `m' * k' + 1`. -/
def tensorMul {R : Type} [Add R] [Mul R] [OfNat R 0] [OfNat R 1]
    {n m' k' : Nat} (A : Tensor R (m' + 1) n) (B : Tensor R (k' + 1) n) :
    Tensor R (m' * k' + 1) n :=
  fun (γ : Fin (m' * k' + 1) → Fin n) =>
    tupleSum n m' (fun (ι : Fin m' → Fin n) =>
      A (headTailCons (γ ⟨0, by omega⟩) ι) *
      finProd m' (fun (t : Fin m') => B (headTailCons (ι t) (blockSlice γ t))))

def powOrder (m' : Nat) : Nat → Nat
  | 0 => m'
  | k + 1 => m' * powOrder m' k

/-- Tensor power `A^{k+1}` of order `powOrder m' k + 1` (`tensorPow A 0 = A`, `tensorPow A (k+1) = A * A^{k+1}`). -/
def tensorPow {R : Type} [Add R] [Mul R] [OfNat R 0] [OfNat R 1]
    {n m' : Nat} (A : Tensor R (m' + 1) n) :
    (k : Nat) → Tensor R (powOrder m' k + 1) n
  | 0 => A
  | k + 1 => tensorMul A (tensorPow A k)

/-- Majorization matrix `M(A)` (Definition 2.1): `(M(A))_{uj} = a_{u, j, ..., j}`. -/
def majorizationMatrix {R : Type} {n m' : Nat}
    (A : Tensor R (m' + 1) n) (u j : Fin n) : R :=
  A (headTailCons u (fun (_ : Fin m') => j))

theorem majorizationMatrix_tensorMul {R : Type} [Add R] [Mul R] [OfNat R 0] [OfNat R 1]
    {n m' k' : Nat} (A : Tensor R (m' + 1) n) (B : Tensor R (k' + 1) n) (u j : Fin n) :
    majorizationMatrix (tensorMul A B) u j =
      tupleSum n m' (fun (ι : Fin m' → Fin n) =>
        A (headTailCons u ι) *
        finProd m' (fun (t : Fin m') => majorizationMatrix B (ι t) j)) := rfl

def tensorVecMul {R : Type} [Add R] [Mul R] [OfNat R 0] [OfNat R 1]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (x : Fin n → R) : Fin n → R :=
  fun (i : Fin n) =>
    tupleSum n m' (fun (ι : Fin m' → Fin n) =>
      A (headTailCons i ι) * finProd m' (fun (t : Fin m') => x (ι t)))

/-- Nonlinear map `T_A(x) = (A x)^{[1/(m-1)]}` (Definition 1.1). -/
def TMap {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (x : Fin n → R) : Fin n → R :=
  fun (i : Fin n) => PosSemiring.root (tensorVecMul A x i)

def iterTMap {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) : Nat → (Fin n → R) → (Fin n → R)
  | 0, x => x
  | r + 1, x => TMap A (iterTMap A r x)

abbrev Subset (n : Nat) := Fin n → Prop

/-- One-step support expansion operator `F_A(S)` from equation (2.2) of arXiv:1408.3457. -/
def stepSupp {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (S : Subset n) : Subset n :=
  fun (u : Fin n) =>
    ∃ (ι : Fin m' → Fin n), (∀ (t : Fin m'), S (ι t)) ∧ (0 : R) < A (headTailCons u ι)

def supportPow {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) : Nat → Subset n → Subset n
  | 0, S => S
  | k + 1, S => stepSupp A (supportPow A k S)

abbrev S_set {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (k : Nat) (j : Fin n) : Subset n :=
  supportPow A k (fun (v : Fin n) => v = j)

theorem stepSupp_mono {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) {S T : Subset n}
    (hsub : ∀ (u : Fin n), S u → T u) :
    ∀ (u : Fin n), stepSupp A S u → stepSupp A T u := by
  intro u hu
  cases hu with
  | intro ι hι => exact ⟨ι, fun (t : Fin m') => hsub (ι t) (hι.1 t), hι.2⟩

theorem supportPow_mono {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) {S T : Subset n}
    (hsub : ∀ (u : Fin n), S u → T u) (k : Nat) :
    ∀ (u : Fin n), supportPow A k S u → supportPow A k T u := by
  induction k with
  | zero => exact hsub
  | succ k' ih => exact stepSupp_mono A ih

theorem supportPow_congr {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) {S T : Subset n}
    (heq : ∀ (u : Fin n), S u ↔ T u) (k : Nat) (u : Fin n) :
    supportPow A k S u ↔ supportPow A k T u :=
  ⟨supportPow_mono A (fun (v : Fin n) (hv : S v) => (heq v).mp hv) k u,
   supportPow_mono A (fun (v : Fin n) (hv : T v) => (heq v).mpr hv) k u⟩

theorem supportPow_add {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (a b : Nat) (S : Subset n) (u : Fin n) :
    supportPow A (a + b) S u ↔ supportPow A b (supportPow A a S) u := by
  induction b generalizing u with
  | zero => exact Iff.rfl
  | succ b' ih =>
    constructor
    · intro h
      cases h with
      | intro ι hι => exact ⟨ι, fun (t : Fin m') => (ih (ι t)).mp (hι.1 t), hι.2⟩
    · intro h
      cases h with
      | intro ι hι => exact ⟨ι, fun (t : Fin m') => (ih (ι t)).mpr (hι.1 t), hι.2⟩

/-- Exact recurrence `0 < M(A^{k+1})_{uj} ↔ u ∈ S_{k+1}(A, j)` by induction on `k`. -/
theorem majorizationMatrix_tensorPow_pos_iff {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat}
    (A : Tensor R (m' + 1) n) (k : Nat) (u j : Fin n) :
    (0 : R) < majorizationMatrix (tensorPow A k) u j ↔ S_set A (k + 1) j u := by
  induction k generalizing u with
  | zero =>
    show (0 : R) < A (headTailCons u (fun (_ : Fin m') => j)) ↔
      ∃ (ι : Fin m' → Fin n), (∀ (t : Fin m'), ι t = j) ∧ (0 : R) < A (headTailCons u ι)
    constructor
    · intro h
      exact ⟨fun (_ : Fin m') => j, fun (_ : Fin m') => rfl, h⟩
    · intro hex
      cases hex with
      | intro ι hι =>
        have heq : ι = fun (_ : Fin m') => j := funext hι.1
        rw [← heq]
        exact hι.2
  | succ k' ih =>
    show (0 : R) < majorizationMatrix (tensorMul A (tensorPow A k')) u j ↔
      stepSupp A (S_set A (k' + 1) j) u
    rw [majorizationMatrix_tensorMul, tupleSum_pos_iff]
    constructor
    · intro hex
      cases hex with
      | intro ι hι =>
        have hm := (PosSemiring.mul_pos_iff _ _).mp hι
        have hp := (finProd_pos_iff _ _).mp hm.2
        refine ⟨ι, fun (t : Fin m') => (ih (ι t)).mp (hp t), hm.1⟩
    · intro hex
      cases hex with
      | intro ι hι =>
        refine ⟨ι, (PosSemiring.mul_pos_iff _ _).mpr ⟨hι.2, ?_⟩⟩
        exact (finProd_pos_iff _ _).mpr (fun (t : Fin m') => (ih (ι t)).mpr (hι.1 t))

/-- Exact support recurrence for iterates of `T_A`: `0 < (T_A^r x)_u ↔ u ∈ F_A^r(supp x)`. -/
theorem iterTMap_pos_iff {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat}
    (A : Tensor R (m' + 1) n) (r : Nat) (x : Fin n → R) (u : Fin n) :
    (0 : R) < iterTMap A r x u ↔ supportPow A r (fun (v : Fin n) => (0 : R) < x v) u := by
  induction r generalizing u with
  | zero => exact Iff.rfl
  | succ r' ih =>
    show (0 : R) < PosSemiring.root (tensorVecMul A (iterTMap A r' x) u) ↔
      stepSupp A (supportPow A r' (fun (v : Fin n) => (0 : R) < x v)) u
    rw [root_pos_iff]
    dsimp [tensorVecMul]
    rw [tupleSum_pos_iff]
    constructor
    · intro hex
      cases hex with
      | intro ι hι =>
        have hm := (PosSemiring.mul_pos_iff _ _).mp hι
        have hp := (finProd_pos_iff _ _).mp hm.2
        exact ⟨ι, fun (t : Fin m') => (ih (ι t)).mp (hp t), hm.1⟩
    · intro hex
      cases hex with
      | intro ι hι =>
        refine ⟨ι, (PosSemiring.mul_pos_iff _ _).mpr ⟨hι.2, ?_⟩⟩
        exact (finProd_pos_iff _ _).mpr (fun (t : Fin m') => (ih (ι t)).mpr (hι.1 t))

/-- Standard basis vector `e_j`. -/
def stdBasis {R : Type} [OfNat R 0] [OfNat R 1] (n : Nat) (j : Fin n) : Fin n → R :=
  fun (u : Fin n) => boolInd (natEqBool u.val j.val)

theorem stdBasis_pos_iff {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n : Nat} (j u : Fin n) :
    (0 : R) < stdBasis (R := R) n j u ↔ u = j := by
  dsimp [stdBasis]
  rw [boolInd_pos_iff, natEqBool_eq_true]
  exact ⟨fun (h : u.val = j.val) => finExt h, fun (h : u = j) => congrArg Fin.val h⟩

/-! ### Core Paper Definitions: Reducible / Irreducible, j-Primitive, Primitive -/

/-- Definition 4.3: reducible tensor. -/
def Reducible {R : Type} [OfNat R 0] {n m' : Nat} (A : Tensor R (m' + 1) n) : Prop :=
  ∃ (I : Subset n),
    (∃ (u : Fin n), I u) ∧ (∃ (v : Fin n), ¬ I v) ∧
      ∀ (u : Fin n) (ι : Fin m' → Fin n), I u → (∀ (t : Fin m'), ¬ I (ι t)) →
        A (headTailCons u ι) = (0 : R)

/-- Definition 4.3: irreducible tensor (`¬ Reducible A`). -/
abbrev Irreducible {R : Type} [OfNat R 0] {n m' : Nat} (A : Tensor R (m' + 1) n) : Prop :=
  ¬ Reducible A

/-- `A` has `M(A^k)_{uj} > 0` for all `u` (at step `k ≥ 1`). -/
def JPrimitiveAt {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (j : Fin n) (k : Nat) : Prop :=
  0 < k ∧ ∀ (u : Fin n), (0 : R) < majorizationMatrix (tensorPow A (k - 1)) u j

/-- Definition 2.3: `A` is `j`-primitive. -/
def JPrimitive {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (j : Fin n) : Prop :=
  ∃ (k : Nat), JPrimitiveAt A j k

/-- Definition 2.3: `γ_j(A) = k`. -/
def HasJPrimDegree {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (j : Fin n) (k : Nat) : Prop :=
  JPrimitiveAt A j k ∧ ∀ (t : Nat), JPrimitiveAt A j t → k ≤ t

def PrimitiveAtDef11 {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (r : Nat) : Prop :=
  0 < r ∧ ∀ (x : Fin n → R), (∃ (v : Fin n), (0 : R) < x v) →
    ∀ (u : Fin n), (0 : R) < iterTMap A r x u

/-- Definition 1.1: `A` is primitive via `T_A^r(x) > 0`. -/
def PrimitiveDef11 {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) : Prop :=
  ∃ (r : Nat), PrimitiveAtDef11 A r

def HasPrimDegreeDef11 {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (r : Nat) : Prop :=
  PrimitiveAtDef11 A r ∧ ∀ (s : Nat), PrimitiveAtDef11 A s → r ≤ s

def PrimitiveAtMaj {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (r : Nat) : Prop :=
  0 < r ∧ ∀ (u j : Fin n), (0 : R) < majorizationMatrix (tensorPow A (r - 1)) u j

/-- Proposition 2.2: `A` is primitive via `M(A^r) > 0`. -/
def PrimitiveMaj {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1]
    {n m' : Nat} (A : Tensor R (m' + 1) n) : Prop :=
  ∃ (r : Nat), PrimitiveAtMaj A r

def HasPrimDegreeMaj {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (r : Nat) : Prop :=
  PrimitiveAtMaj A r ∧ ∀ (s : Nat), PrimitiveAtMaj A s → r ≤ s

theorem vec_nonzero_iff_exists_pos {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n : Nat} (x : Fin n → R) :
    (x ≠ fun (_ : Fin n) => (0 : R)) ↔ ∃ (v : Fin n), (0 : R) < x v := by
  constructor
  · intro hne
    cases Classical.em (∃ (v : Fin n), (0 : R) < x v) with
    | inl hex => exact hex
    | inr hnex =>
      have hzero : x = fun (_ : Fin n) => (0 : R) := by
        apply funext
        intro v
        cases PosSemiring.zero_or_pos (x v) with
        | inl hz => exact hz
        | inr hp => exact False.elim (hnex ⟨v, hp⟩)
      exact False.elim (hne hzero)
  · intro hex heq
    cases hex with
    | intro v hv =>
      rw [heq] at hv
      exact PosSemiring.zero_not_lt hv

theorem jPrimitiveAt_iff_S_set {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat}
    (A : Tensor R (m' + 1) n) (j : Fin n) (k : Nat) :
    JPrimitiveAt A j k ↔ (0 < k ∧ ∀ (u : Fin n), S_set A k j u) := by
  constructor
  · intro h
    have hkpos : 0 < k := h.1
    refine ⟨hkpos, fun (u : Fin n) => ?_⟩
    have hm := h.2 u
    have hpos := (majorizationMatrix_tensorPow_pos_iff A (k - 1) u j).mp hm
    have heq : k - 1 + 1 = k := by omega
    rw [heq] at hpos
    exact hpos
  · intro h
    have hkpos : 0 < k := h.1
    refine ⟨hkpos, fun (u : Fin n) => ?_⟩
    refine (majorizationMatrix_tensorPow_pos_iff A (k - 1) u j).mpr ?_
    have heq : k - 1 + 1 = k := by omega
    rw [heq]
    exact h.2 u

theorem hasJPrimDegree_iff_S_set {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat}
    (A : Tensor R (m' + 1) n) (j : Fin n) (k : Nat) :
    HasJPrimDegree A j k ↔
      ((0 < k ∧ ∀ (u : Fin n), S_set A k j u) ∧
       ∀ (t : Nat), 0 < t → (∀ (u : Fin n), S_set A t j u) → k ≤ t) := by
  dsimp [HasJPrimDegree]
  rw [jPrimitiveAt_iff_S_set]
  constructor
  · intro h
    refine ⟨h.1, fun (t : Nat) (ht : 0 < t) (hall : ∀ (u : Fin n), S_set A t j u) => ?_⟩
    exact h.2 t ((jPrimitiveAt_iff_S_set A j t).mpr ⟨ht, hall⟩)
  · intro h
    refine ⟨h.1, fun (t : Nat) (ht : JPrimitiveAt A j t) => ?_⟩
    have ht' := (jPrimitiveAt_iff_S_set A j t).mp ht
    exact h.2 t ht'.1 ht'.2

theorem primitiveAtDef11_iff_primitiveAtMaj {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat}
    (A : Tensor R (m' + 1) n) (r : Nat) :
    PrimitiveAtDef11 A r ↔ PrimitiveAtMaj A r := by
  constructor
  · intro h
    have hrpos : 0 < r := h.1
    refine ⟨hrpos, fun (u j : Fin n) => ?_⟩
    have hx := h.2 (stdBasis n j) ⟨j, (stdBasis_pos_iff j j).mpr rfl⟩ u
    rw [iterTMap_pos_iff] at hx
    have hsupp := (supportPow_congr A (fun (v : Fin n) => stdBasis_pos_iff j v) r u).mp hx
    refine (majorizationMatrix_tensorPow_pos_iff A (r - 1) u j).mpr ?_
    have heq : r - 1 + 1 = r := by omega
    rw [heq]
    exact hsupp
  · intro h
    have hrpos : 0 < r := h.1
    refine ⟨hrpos, fun (x : Fin n → R) (hx : ∃ (v : Fin n), (0 : R) < x v) (u : Fin n) => ?_⟩
    cases hx with
    | intro j hj =>
      have hm := (majorizationMatrix_tensorPow_pos_iff A (r - 1) u j).mp (h.2 u j)
      have heq : r - 1 + 1 = r := by omega
      rw [heq] at hm
      rw [iterTMap_pos_iff]
      exact supportPow_mono A (fun (v : Fin n) (hv : v = j) => by rw [hv]; exact hj) r u hm

theorem primitiveDef11_iff_primitiveMaj {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat}
    (A : Tensor R (m' + 1) n) :
    PrimitiveDef11 A ↔ PrimitiveMaj A := by
  constructor
  · intro h
    cases h with
    | intro r hr => exact ⟨r, (primitiveAtDef11_iff_primitiveAtMaj A r).mp hr⟩
  · intro h
    cases h with
    | intro r hr => exact ⟨r, (primitiveAtDef11_iff_primitiveAtMaj A r).mpr hr⟩

theorem hasPrimDegreeDef11_iff_maj {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat}
    (A : Tensor R (m' + 1) n) (r : Nat) :
    HasPrimDegreeDef11 A r ↔ HasPrimDegreeMaj A r := by
  dsimp [HasPrimDegreeDef11, HasPrimDegreeMaj]
  constructor
  · intro h
    refine ⟨(primitiveAtDef11_iff_primitiveAtMaj A r).mp h.1, fun (s : Nat) (hs : PrimitiveAtMaj A s) => ?_⟩
    exact h.2 s ((primitiveAtDef11_iff_primitiveAtMaj A s).mpr hs)
  · intro h
    refine ⟨(primitiveAtDef11_iff_primitiveAtMaj A r).mpr h.1, fun (s : Nat) (hs : PrimitiveAtDef11 A s) => ?_⟩
    exact h.2 s ((primitiveAtDef11_iff_primitiveAtMaj A s).mp hs)

/-- Proposition 2.8(i): `S_k(A, i) = S_l(A, j) → S_{k+r}(A, i) = S_{l+r}(A, j)`. -/
theorem supportPow_shift {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (k l : Nat) (i j : Fin n)
    (heq : ∀ (u : Fin n), S_set A k i u ↔ S_set A l j u) (r : Nat) :
    ∀ (u : Fin n), S_set A (k + r) i u ↔ S_set A (l + r) j u := by
  intro u
  dsimp [S_set]
  rw [supportPow_add, supportPow_add]
  exact supportPow_congr A heq r u

/-- Helper for Proposition 2.8(ii): once `S_k(A, j) = [n]` (`k ≥ 1`), `S_{k+1}(A, j) = [n]`. -/
theorem supportPow_full_step {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (j : Fin n) (k : Nat) (hk : 0 < k)
    (hfull : ∀ (u : Fin n), S_set A k j u) :
    ∀ (u : Fin n), S_set A (k + 1) j u := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      intro u
      have hsub : ∀ (v : Fin n), v = j → S_set A 1 j v := fun (v : Fin n) _ => hfull v
      exact stepSupp_mono A hsub u (hfull u)
    | succ k'' =>
      intro u
      have hsub : ∀ (v : Fin n), S_set A (k'' + 1) j v → S_set A (k'' + 2) j v :=
        fun (v : Fin n) _ => hfull v
      exact stepSupp_mono A hsub u (hfull u)

/-- Proposition 2.8(ii): `S_k(A, j) = [n] → ∀ l ≥ k, S_l(A, j) = [n]`. -/
theorem supportPow_full_mono {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (j : Fin n) (k : Nat) (hk : 0 < k)
    (hfull : ∀ (u : Fin n), S_set A k j u) (l : Nat) (hle : k ≤ l) :
    ∀ (u : Fin n), S_set A l j u := by
  have hd : ∃ (d : Nat), l = k + d := ⟨l - k, by omega⟩
  cases hd with
  | intro d hd_eq =>
    rw [hd_eq]
    clear hd_eq hle l
    induction d with
    | zero => exact hfull
    | succ d' ih =>
      exact supportPow_full_step A j (k + d') (by omega) ih

private theorem nat_exists_min_up_to (P : Nat → Prop) (M : Nat)
    (h : ∃ (k : Nat), k ≤ M ∧ P k) :
    ∃ (k : Nat), P k ∧ ∀ (t : Nat), P t → k ≤ t := by
  induction M with
  | zero =>
    cases h with
    | intro k hk =>
      have hk0 : k = 0 := by omega
      rw [hk0] at hk
      exact ⟨0, hk.2, fun (t : Nat) _ => by omega⟩
  | succ M' ih =>
    cases Classical.em (∃ (k : Nat), k ≤ M' ∧ P k) with
    | inl hex => exact ih hex
    | inr hnex =>
      cases h with
      | intro k hk =>
        have hkM : k = M' + 1 := by
          cases Classical.em (k ≤ M') with
          | inl hle => exact False.elim (hnex ⟨k, hle, hk.2⟩)
          | inr hnle => omega
        refine ⟨M' + 1, by rw [← hkM]; exact hk.2, fun (t : Nat) (ht : P t) => ?_⟩
        cases Classical.em (t ≤ M') with
        | inl htle => exact False.elim (hnex ⟨t, htle, ht⟩)
        | inr hntle => omega

theorem nat_exists_min {P : Nat → Prop} (h : ∃ (k : Nat), P k) :
    ∃ (k : Nat), P k ∧ ∀ (t : Nat), P t → k ≤ t := by
  cases h with
  | intro k hk => exact nat_exists_min_up_to P k ⟨k, by omega, hk⟩

theorem jPrimitive_exists_degree {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1]
    {n m' : Nat} (A : Tensor R (m' + 1) n) (j : Fin n) (h : JPrimitive A j) :
    ∃ (k : Nat), HasJPrimDegree A j k :=
  nat_exists_min h

private def finMax1Step (rest last : Nat) : Nat :=
  match natLeBool rest last with
  | true => last
  | false => rest

private theorem le_finMax1Step_left (rest last : Nat) : rest ≤ finMax1Step rest last := by
  dsimp [finMax1Step]
  cases h : natLeBool rest last with
  | true =>
    dsimp
    exact (natLeBool_eq_true rest last).mp h
  | false =>
    dsimp
    omega

private theorem le_finMax1Step_right (rest last : Nat) : last ≤ finMax1Step rest last := by
  dsimp [finMax1Step]
  cases h : natLeBool rest last with
  | true =>
    dsimp
    omega
  | false =>
    dsimp
    have hn := (natLeBool_eq_false rest last).mp h
    omega

private def finMax1 : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n' + 1, f =>
    finMax1Step
      (finMax1 n' (fun (i : Fin n') => f ⟨i.val, by have hi := i.isLt; omega⟩))
      (f ⟨n', by omega⟩)

private theorem finMax1_ge_one (n : Nat) (f : Fin n → Nat) : 1 ≤ finMax1 n f := by
  induction n with
  | zero =>
    dsimp [finMax1]
    omega
  | succ n' ih =>
    dsimp [finMax1]
    have hih := ih (fun (i : Fin n') => f ⟨i.val, by have hi := i.isLt; omega⟩)
    have hstep := le_finMax1Step_left
      (finMax1 n' (fun (i : Fin n') => f ⟨i.val, by have hi := i.isLt; omega⟩))
      (f ⟨n', by omega⟩)
    omega

private theorem le_finMax1 (n : Nat) (f : Fin n → Nat) (j : Fin n) : f j ≤ finMax1 n f := by
  induction n with
  | zero => exact False.elim (by have hj := j.isLt; omega)
  | succ n' ih =>
    dsimp [finMax1]
    have hsplit : j.val < n' ∨ j.val = n' := by
      have hj := j.isLt
      omega
    cases hsplit with
    | inl hlt =>
      have hih := ih (fun (i : Fin n') => f ⟨i.val, by have hi := i.isLt; omega⟩) ⟨j.val, hlt⟩
      have heq : (⟨j.val, by omega⟩ : Fin (n' + 1)) = j := finExt rfl
      rw [heq] at hih
      have hstep := le_finMax1Step_left
        (finMax1 n' (fun (i : Fin n') => f ⟨i.val, by have hi := i.isLt; omega⟩))
        (f ⟨n', by omega⟩)
      omega
    | inr heqv =>
      have heq : (⟨n', by omega⟩ : Fin (n' + 1)) = j := finExt heqv.symm
      rw [← heq]
      exact le_finMax1Step_right _ _

theorem primitiveMaj_iff_forall_jPrimitive {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat} (A : Tensor R (m' + 1) n) :
    PrimitiveMaj A ↔ ∀ (j : Fin n), JPrimitive A j := by
  constructor
  · intro h j
    cases h with
    | intro r hr => exact ⟨r, hr.1, fun (u : Fin n) => hr.2 u j⟩
  · intro hall
    have hex : ∀ (j : Fin n), ∃ (k : Nat), 0 < k ∧ ∀ (u : Fin n), S_set A k j u :=
      fun (j : Fin n) =>
        match hall j with
        | ⟨k, hk⟩ => ⟨k, (jPrimitiveAt_iff_S_set A j k).mp hk⟩
    let deg : Fin n → Nat := fun (j : Fin n) => Classical.choose (hex j)
    let L : Nat := finMax1 n deg
    refine ⟨L, finMax1_ge_one n deg, fun (u j : Fin n) => ?_⟩
    have hspec := Classical.choose_spec (hex j)
    have hle : deg j ≤ L := le_finMax1 n deg j
    have hfull := supportPow_full_mono A j (deg j) hspec.1 hspec.2 L hle u
    refine (majorizationMatrix_tensorPow_pos_iff A (L - 1) u j).mpr ?_
    have h1 : 1 ≤ L := finMax1_ge_one n deg
    have heq : L - 1 + 1 = L := by omega
    rw [heq]
    exact hfull

/-- Forward direction of Conjecture 4.5 (all `m ≥ 2, n ≥ 2`): primitive implies irreducible. -/
theorem primitiveMaj_implies_irreducible {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat}
    (A : Tensor R (m' + 1) n) (hprim : PrimitiveMaj A) : Irreducible A := by
  intro hred
  cases hred with
  | intro I hI =>
    let u0 := Classical.choose hI.1
    have hu0 : I u0 := Classical.choose_spec hI.1
    let v0 := Classical.choose hI.2.1
    have hv0 : ¬ I v0 := Classical.choose_spec hI.2.1
    have hclosed : ∀ (k : Nat) (w : Fin n), S_set A k v0 w → ¬ I w := by
      intro k
      induction k with
      | zero =>
        intro w hw
        rw [hw]
        exact hv0
      | succ k' ih =>
        intro w hw hIw
        cases hw with
        | intro ι hι =>
          have h0 := hI.2.2 w ι hIw (fun (t : Fin m') => ih (ι t) (hι.1 t))
          have hpos := hι.2
          rw [h0] at hpos
          exact PosSemiring.zero_not_lt hpos
    cases hprim with
    | intro r hr =>
      have hrpos : 0 < r := hr.1
      have hm := (majorizationMatrix_tensorPow_pos_iff A (r - 1) u0 v0).mp (hr.2 u0 v0)
      have heq : r - 1 + 1 = r := by omega
      rw [heq] at hm
      exact hclosed r u0 hm hu0


/-! ### Pigeonhole Principle on `Fin K → Nat` (shared by `m = 2` walks and `2^n - 3`) -/

private def skipFin {K : Nat} (i0 : Fin (K + 1)) (i : Fin K) : Fin (K + 1) :=
  match natLeBool i0.val i.val with
  | true => ⟨i.val + 1, by have hi := i.isLt; omega⟩
  | false => ⟨i.val, by have hi := i.isLt; omega⟩

private theorem skipFin_inj {K : Nat} (i0 : Fin (K + 1)) (a b : Fin K)
    (h : skipFin i0 a = skipFin i0 b) : a = b := by
  dsimp [skipFin] at h
  cases ha : natLeBool i0.val a.val with
  | true =>
    cases hb : natLeBool i0.val b.val with
    | true =>
      rw [ha, hb] at h
      dsimp at h
      have hv := congrArg Fin.val h
      dsimp at hv
      exact finExt (by omega)
    | false =>
      rw [ha, hb] at h
      dsimp at h
      have hle := (natLeBool_eq_true _ _).mp ha
      have hnle := (natLeBool_eq_false _ _).mp hb
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
  | false =>
    cases hb : natLeBool i0.val b.val with
    | true =>
      rw [ha, hb] at h
      dsimp at h
      have hnle := (natLeBool_eq_false _ _).mp ha
      have hle := (natLeBool_eq_true _ _).mp hb
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    | false =>
      rw [ha, hb] at h
      dsimp at h
      have hv := congrArg Fin.val h
      dsimp at hv
      exact finExt hv

private theorem skipFin_ne {K : Nat} (i0 : Fin (K + 1)) (a : Fin K) : skipFin i0 a ≠ i0 := by
  dsimp [skipFin]
  cases ha : natLeBool i0.val a.val with
  | true =>
    dsimp
    have hle := (natLeBool_eq_true _ _).mp ha
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  | false =>
    dsimp
    have hnle := (natLeBool_eq_false _ _).mp ha
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega

theorem injective_fin_lt_le : ∀ (M K : Nat) (g : Fin K → Nat),
    (∀ (i j : Fin K), g i = g j → i = j) → (∀ (i : Fin K), g i < M) → K ≤ M := by
  intro M
  induction M with
  | zero =>
    intro K g _ hlt
    cases K with
    | zero => exact by omega
    | succ K' =>
      have h0 := hlt ⟨0, by omega⟩
      omega
  | succ M' ih =>
    intro K g hinj hlt
    cases Classical.em (∃ (i0 : Fin K), g i0 = M') with
    | inl hex =>
      cases hex with
      | intro i0 hi0 =>
        cases K with
        | zero => exact by omega
        | succ K' =>
          have hih := ih K' (fun (i : Fin K') => g (skipFin i0 i))
            (fun (a b : Fin K') (hab : g (skipFin i0 a) = g (skipFin i0 b)) =>
              skipFin_inj i0 a b (hinj (skipFin i0 a) (skipFin i0 b) hab))
            (fun (i : Fin K') => by
              have h1 := hlt (skipFin i0 i)
              have hne : g (skipFin i0 i) ≠ M' := by
                intro heq
                rw [← hi0] at heq
                exact skipFin_ne i0 i (hinj (skipFin i0 i) i0 heq)
              omega)
          omega
    | inr hnex =>
      have hih := ih K g hinj (fun (i : Fin K) => by
        have h1 := hlt i
        have hne : g i ≠ M' := fun (heq : g i = M') => hnex ⟨i, heq⟩
        omega)
      omega

/-! ## Section 3: Conjecture 4.5 (`\label{con45}`) — Disproof for `m, n ≥ 3` and Positive `n = 2`, `m = 2` -/

def con45Cond (m' n : Nat) (_hm : 2 ≤ m') (ι : Fin (m' + 1) → Fin n) : Bool :=
  let c1 := allFin m' (fun (t : Fin m') => natEqBool (ι ⟨t.val + 1, by have ht := t.isLt; omega⟩).val 0)
  let c2 := natEqBool (ι ⟨0, by omega⟩).val 2 &&
    allFin m' (fun (t : Fin m') => natEqBool (ι ⟨t.val + 1, by have ht := t.isLt; omega⟩).val 1)
  let c3 := natEqBool (ι ⟨0, by omega⟩).val 1 &&
    allFin m' (fun (t : Fin m') => natEqBool (ι ⟨t.val + 1, by have ht := t.isLt; omega⟩).val 2)
  let c4 := natEqBool (ι ⟨0, by omega⟩).val 0 && natEqBool (ι ⟨1, by omega⟩).val 1 &&
    allFin (m' - 1) (fun (s : Fin (m' - 1)) => natEqBool (ι ⟨s.val + 2, by have hs := s.isLt; omega⟩).val 2)
  let c5 := natEqBool (ι ⟨0, by omega⟩).val 0 && natLeBool 3 (ι ⟨1, by omega⟩).val &&
    allFin m' (fun (t : Fin m') => natEqBool (ι ⟨t.val + 1, by have ht := t.isLt; omega⟩).val (ι ⟨1, by omega⟩).val)
  c1 || c2 || c3 || c4 || c5

/-- Counterexample tensor for Conjecture 4.5 (all `m = m'+1 ≥ 3`, `n ≥ 3`):
    `a_{u,0..0}=1` (`∀ u`), `a_{2,1..1}=1`, `a_{1,2..2}=1`, `a_{0,1,2..2}=1`, `a_{0,k..k}=1` (`k ≥ 3`). -/
def con45Tensor {R : Type} [OfNat R 0] [OfNat R 1] (m' n : Nat) (hm : 2 ≤ m') :
    Tensor R (m' + 1) n :=
  fun (ι : Fin (m' + 1) → Fin n) => boolInd (con45Cond m' n hm ι)

private theorem fin_zero_val (k : Nat) : (0 : Fin (k + 1)).val = 0 := by
  first | rfl | exact Nat.zero_mod (k + 1) | simp

private theorem headTailCons_ofNat0 {n k : Nat} (a : Fin n) (α : Fin k → Fin n) :
    headTailCons a α 0 = a := by
  have hz : (0 : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ := finExt (fin_zero_val k)
  rw [hz]
  rfl

private theorem con45Tensor_pos_iff {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m')
    (u : Fin n) (α : Fin m' → Fin n) :
    (0 : R) < con45Tensor m' n hm (headTailCons u α) ↔
      (∀ (t : Fin m'), (α t).val = 0) ∨
      (u.val = 2 ∧ ∀ (t : Fin m'), (α t).val = 1) ∨
      (u.val = 1 ∧ ∀ (t : Fin m'), (α t).val = 2) ∨
      (u.val = 0 ∧ (α ⟨0, by omega⟩).val = 1 ∧ ∀ (t : Fin m'), 1 ≤ t.val → (α t).val = 2) ∨
      (u.val = 0 ∧ 3 ≤ (α ⟨0, by omega⟩).val ∧ ∀ (t : Fin m'), (α t).val = (α ⟨0, by omega⟩).val) := by
  dsimp [con45Tensor]
  rw [boolInd_pos_iff]
  dsimp [con45Cond]
  simp only [bool_or_eq_true, bool_and_eq_true, allFin_eq_true, natEqBool_eq_true, natLeBool_eq_true]
  have ha0 : (headTailCons u α ⟨1, by omega⟩).val = (α ⟨0, by omega⟩).val := rfl
  have hsub4 : (∀ (s : Fin (m' - 1)), (headTailCons u α ⟨s.val + 2, by have hs := s.isLt; omega⟩).val = 2) ↔
      (∀ (t : Fin m'), 1 ≤ t.val → (α t).val = 2) := by
    constructor
    · intro h t h1
      have hs := h ⟨t.val - 1, by have ht := t.isLt; omega⟩
      have hidx : (⟨(t.val - 1) + 2, by have ht := t.isLt; omega⟩ : Fin (m' + 1)) =
          ⟨t.val + 1, by have ht := t.isLt; omega⟩ := finExt (by dsimp; omega)
      rw [hidx, headTailCons_succ] at hs
      exact hs
    · intro h s
      have hidx : (⟨s.val + 2, by have hs := s.isLt; omega⟩ : Fin (m' + 1)) =
          ⟨(s.val + 1) + 1, by have hs := s.isLt; omega⟩ := finExt rfl
      rw [hidx, headTailCons_succ u α ⟨s.val + 1, by have hs := s.isLt; omega⟩]
      exact h ⟨s.val + 1, by have hs := s.isLt; omega⟩ (by dsimp; omega)
  rw [hsub4]
  simp only [headTailCons_ofNat0, headTailCons_succ, ha0]
  constructor
  · intro h
    cases h with
    | inl h1234 =>
      cases h1234 with
      | inl h123 =>
        cases h123 with
        | inl h12 =>
          cases h12 with
          | inl h1 => exact Or.inl h1
          | inr h2 => exact Or.inr (Or.inl h2)
        | inr h3 => exact Or.inr (Or.inr (Or.inl h3))
      | inr h4 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4.1.1, h4.1.2, h4.2⟩)))
    | inr h5 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5.1.1, h5.1.2, h5.2⟩)))
  · intro h
    cases h with
    | inl h1 => exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    | inr h2345 =>
      cases h2345 with
      | inl h2 => exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      | inr h345 =>
        cases h345 with
        | inl h3 => exact Or.inl (Or.inl (Or.inr h3))
        | inr h45 =>
          cases h45 with
          | inl h4 => exact Or.inl (Or.inr ⟨⟨h4.1, h4.2.1⟩, h4.2.2⟩)
          | inr h5 => exact Or.inr ⟨⟨h5.1, h5.2.1⟩, h5.2.2⟩

theorem con45Tensor_irreducible {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 3 ≤ n) :
    Irreducible (con45Tensor (R := R) m' n hm) := by
  intro hred
  cases hred with
  | intro I hI =>
    let u0 := Classical.choose hI.1
    have hu0 : I u0 := Classical.choose_spec hI.1
    let v0 := Classical.choose hI.2.1
    have hv0 : ¬ I v0 := Classical.choose_spec hI.2.1
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    cases Classical.em (I i0) with
    | inr hn0 =>
      have hzero := hI.2.2 u0 (fun (_ : Fin m') => i0) hu0 (fun (_ : Fin m') => hn0)
      have hpos : (0 : R) < con45Tensor m' n hm (headTailCons u0 (fun (_ : Fin m') => i0)) :=
        (con45Tensor_pos_iff hm u0 _).mpr (Or.inl (fun (_ : Fin m') => rfl))
      rw [hzero] at hpos
      exact PosSemiring.zero_not_lt hpos
    | inl hi0 =>
      have hv0_ne0 : v0.val ≠ 0 := by
        intro heqv
        have heq : v0 = i0 := finExt heqv
        rw [heq] at hv0
        exact hv0 hi0
      cases Classical.em (3 ≤ v0.val) with
      | inl hge3 =>
        have hzero := hI.2.2 i0 (fun (_ : Fin m') => v0) hi0 (fun (_ : Fin m') => hv0)
        have hpos : (0 : R) < con45Tensor m' n hm (headTailCons i0 (fun (_ : Fin m') => v0)) :=
          (con45Tensor_pos_iff hm i0 _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hge3, fun (_ : Fin m') => rfl⟩))))
        rw [hzero] at hpos
        exact PosSemiring.zero_not_lt hpos
      | inr hlt3 =>
        cases Classical.em (I i1) with
        | inl hi1 =>
          cases Classical.em (I i2) with
          | inl hi2 =>
            have h12 : v0.val = 1 ∨ v0.val = 2 := by omega
            cases h12 with
            | inl hv1 =>
              have heq : v0 = i1 := finExt hv1
              rw [heq] at hv0
              exact hv0 hi1
            | inr hv2 =>
              have heq : v0 = i2 := finExt hv2
              rw [heq] at hv0
              exact hv0 hi2
          | inr hn2 =>
            have hzero := hI.2.2 i1 (fun (_ : Fin m') => i2) hi1 (fun (_ : Fin m') => hn2)
            have hpos : (0 : R) < con45Tensor m' n hm (headTailCons i1 (fun (_ : Fin m') => i2)) :=
              (con45Tensor_pos_iff hm i1 _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, fun (_ : Fin m') => rfl⟩)))
            rw [hzero] at hpos
            exact PosSemiring.zero_not_lt hpos
        | inr hn1 =>
          cases Classical.em (I i2) with
          | inl hi2 =>
            have hzero := hI.2.2 i2 (fun (_ : Fin m') => i1) hi2 (fun (_ : Fin m') => hn1)
            have hpos : (0 : R) < con45Tensor m' n hm (headTailCons i2 (fun (_ : Fin m') => i1)) :=
              (con45Tensor_pos_iff hm i2 _).mpr (Or.inr (Or.inl ⟨rfl, fun (_ : Fin m') => rfl⟩))
            rw [hzero] at hpos
            exact PosSemiring.zero_not_lt hpos
          | inr hn2 =>
            let α : Fin m' → Fin n := fun (t : Fin m') =>
              match natEqBool t.val 0 with
              | true => i1
              | false => i2
            have hnotI : ∀ (t : Fin m'), ¬ I (α t) := by
              intro t
              dsimp [α]
              cases h0 : natEqBool t.val 0 with
              | true => exact hn1
              | false => exact hn2
            have hzero := hI.2.2 i0 α hi0 hnotI
            have hpos : (0 : R) < con45Tensor m' n hm (headTailCons i0 α) := by
              refine (con45Tensor_pos_iff hm i0 α).mpr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
              refine ⟨rfl, rfl, fun (t : Fin m') (ht : 1 ≤ t.val) => ?_⟩
              dsimp [α]
              have hf : natEqBool t.val 0 = false := (natEqBool_eq_false t.val 0).mpr (by omega)
              rw [hf]
            rw [hzero] at hpos
            exact PosSemiring.zero_not_lt hpos

theorem con45Tensor_jPrimDegree_0 {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 3 ≤ n) :
    HasJPrimDegree (con45Tensor (R := R) m' n hm) ⟨0, by omega⟩ 1 := by
  refine ⟨⟨by omega, fun (u : Fin n) => ?_⟩, fun (t : Nat) (ht : JPrimitiveAt _ _ t) => ht.1⟩
  show (0 : R) < con45Tensor m' n hm (headTailCons u (fun (_ : Fin m') => ⟨0, by omega⟩))
  exact (con45Tensor_pos_iff hm u _).mpr (Or.inl (fun (_ : Fin m') => rfl))

theorem con45Tensor_e1_support_dichotomy {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 3 ≤ n) :
    ∀ (r : Nat),
      (∀ (u : Fin n), S_set (con45Tensor (R := R) m' n hm) r ⟨1, by omega⟩ u → u.val = 1) ∨
      (∀ (u : Fin n), S_set (con45Tensor (R := R) m' n hm) r ⟨1, by omega⟩ u → u.val = 2) := by
  intro r
  induction r with
  | zero =>
    left
    intro u hu
    have heq : u = ⟨1, by omega⟩ := hu
    exact congrArg Fin.val heq
  | succ r' ih =>
    cases ih with
    | inl h1 =>
      right
      intro u hu
      cases hu with
      | intro α hα =>
        have hp := (con45Tensor_pos_iff hm u α).mp hα.2
        have ha0 : (α ⟨0, by omega⟩).val = 1 := h1 (α ⟨0, by omega⟩) (hα.1 ⟨0, by omega⟩)
        have ha1 : (α ⟨1, by omega⟩).val = 1 := h1 (α ⟨1, by omega⟩) (hα.1 ⟨1, by omega⟩)
        cases hp with
        | inl c1 =>
          have h0 := c1 ⟨0, by omega⟩
          omega
        | inr c2345 =>
          cases c2345 with
          | inl c2 => exact c2.1
          | inr c345 =>
            cases c345 with
            | inl c3 =>
              have h2 := c3.2 ⟨0, by omega⟩
              omega
            | inr c45 =>
              cases c45 with
              | inl c4 =>
                have h2 := c4.2.2 ⟨1, by omega⟩ (by dsimp; omega)
                omega
              | inr c5 =>
                have h3 := c5.2.1
                omega
    | inr h2 =>
      left
      intro u hu
      cases hu with
      | intro α hα =>
        have hp := (con45Tensor_pos_iff hm u α).mp hα.2
        have ha0 : (α ⟨0, by omega⟩).val = 2 := h2 (α ⟨0, by omega⟩) (hα.1 ⟨0, by omega⟩)
        cases hp with
        | inl c1 =>
          have h0 := c1 ⟨0, by omega⟩
          omega
        | inr c2345 =>
          cases c2345 with
          | inl c2 =>
            have h1 := c2.2 ⟨0, by omega⟩
            omega
          | inr c345 =>
            cases c345 with
            | inl c3 => exact c3.1
            | inr c45 =>
              cases c45 with
              | inl c4 =>
                have h1 := c4.2.1
                omega
              | inr c5 =>
                have h3 := c5.2.1
                omega

theorem con45Tensor_TMap_e1_support {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 3 ≤ n)
    (r : Nat) (u : Fin n)
    (hpos : (0 : R) < iterTMap (con45Tensor (R := R) m' n hm) r (stdBasis n ⟨1, by omega⟩) u) :
    u.val = 1 ∨ u.val = 2 := by
  rw [iterTMap_pos_iff] at hpos
  have hs := (supportPow_congr (con45Tensor (R := R) m' n hm)
    (fun (v : Fin n) => stdBasis_pos_iff ⟨1, by omega⟩ v) r u).mp hpos
  cases con45Tensor_e1_support_dichotomy (R := R) hm hn r with
  | inl h1 => exact Or.inl (h1 u hs)
  | inr h2 => exact Or.inr (h2 u hs)

theorem con45Tensor_M_pow_0_1_eq_zero {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 3 ≤ n)
    (k : Nat) :
    majorizationMatrix (tensorPow (con45Tensor (R := R) m' n hm) k) ⟨0, by omega⟩ ⟨1, by omega⟩ = (0 : R) := by
  cases PosSemiring.zero_or_pos
      (majorizationMatrix (tensorPow (con45Tensor (R := R) m' n hm) k) ⟨0, by omega⟩ ⟨1, by omega⟩) with
  | inl hz => exact hz
  | inr hpos =>
    have hs := (majorizationMatrix_tensorPow_pos_iff (con45Tensor (R := R) m' n hm) k ⟨0, by omega⟩ ⟨1, by omega⟩).mp hpos
    cases con45Tensor_e1_support_dichotomy (R := R) hm hn (k + 1) with
    | inl h1 =>
      have hv := h1 ⟨0, by omega⟩ hs
      dsimp at hv
      omega
    | inr h2 =>
      have hv := h2 ⟨0, by omega⟩ hs
      dsimp at hv
      omega

theorem con45Tensor_not_primitiveMaj {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 3 ≤ n) :
    ¬ PrimitiveMaj (con45Tensor (R := R) m' n hm) := by
  intro hprim
  cases hprim with
  | intro r hr =>
    have hpos := hr.2 ⟨0, by omega⟩ ⟨1, by omega⟩
    have hz := con45Tensor_M_pow_0_1_eq_zero (R := R) hm hn (r - 1)
    rw [hz] at hpos
    exact PosSemiring.zero_not_lt hpos

theorem con45Tensor_not_primitiveDef11 {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 3 ≤ n) :
    ¬ PrimitiveDef11 (con45Tensor (R := R) m' n hm) := by
  intro hprim
  exact con45Tensor_not_primitiveMaj hm hn ((primitiveDef11_iff_primitiveMaj _).mp hprim)

/-- Full disproof of Conjecture 4.5 for every order `m = m' + 1 ≥ 3` and every dimension `n ≥ 3`. -/
theorem conjecture45_disproof {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] (m' n : Nat) (hm : 2 ≤ m') (hn : 3 ≤ n) :
    ¬ (∀ (A : Tensor R (m' + 1) n),
        PrimitiveDef11 A ↔ Irreducible A ∧ ∃ (j : Fin n), JPrimitive A j) := by
  intro hconj
  have hiff := hconj (con45Tensor m' n hm)
  have hj : JPrimitive (con45Tensor (R := R) m' n hm) ⟨0, by omega⟩ :=
    ⟨1, (con45Tensor_jPrimDegree_0 hm hn).1⟩
  have hprim : PrimitiveDef11 (con45Tensor (R := R) m' n hm) :=
    hiff.mpr ⟨con45Tensor_irreducible hm hn, ⟨⟨0, by omega⟩, hj⟩⟩
  exact con45Tensor_not_primitiveDef11 hm hn hprim

/-! ### Positive Case `n = 2` (all `m ≥ 2`) of Conjecture 4.5 -/

private theorem n2_support_dichotomy {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' : Nat} (A : Tensor R (m' + 1) 2)
    (j j' : Fin 2) (hjj' : j ≠ j')
    (hno_jj : ¬ S_set A 1 j j) (hno_j'j' : ¬ S_set A 1 j' j') :
    ∀ (k : Nat),
      (∀ (u : Fin 2), S_set A k j u → u = j) ∨
      (∀ (u : Fin 2), S_set A k j u → u = j') := by
  intro k
  induction k with
  | zero =>
    left
    intro u hu
    exact hu
  | succ k' ih =>
    have hsplit : ∀ (x : Fin 2), x = j ∨ x = j' := by
      intro x
      have hx := x.isLt
      have hj := j.isLt
      have hj' := j'.isLt
      have hne : j.val ≠ j'.val := fun (heqv : j.val = j'.val) => hjj' (finExt heqv)
      have hcases : x.val = j.val ∨ x.val = j'.val := by omega
      cases hcases with
      | inl h1 => exact Or.inl (finExt h1)
      | inr h2 => exact Or.inr (finExt h2)
    cases ih with
    | inl hj_only =>
      right
      intro u hu
      have hstep : S_set A 1 j u :=
        stepSupp_mono A (fun (v : Fin 2) (hv : S_set A k' j v) => hj_only v hv) u hu
      cases hsplit u with
      | inl huj =>
        rw [huj] at hstep
        exact False.elim (hno_jj hstep)
      | inr huj' => exact huj'
    | inr hj'_only =>
      left
      intro u hu
      have hstep : S_set A 1 j' u :=
        stepSupp_mono A (fun (v : Fin 2) (hv : S_set A k' j v) => hj'_only v hv) u hu
      cases hsplit u with
      | inl huj => exact huj
      | inr huj' =>
        rw [huj'] at hstep
        exact False.elim (hno_j'j' hstep)

theorem conjecture45_n2_pos {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' : Nat} (A : Tensor R (m' + 1) 2) :
    PrimitiveDef11 A ↔ Irreducible A ∧ ∃ (j : Fin 2), JPrimitive A j := by
  rw [primitiveDef11_iff_primitiveMaj]
  constructor
  · intro hprim
    refine ⟨primitiveMaj_implies_irreducible A hprim, ?_⟩
    exact ⟨⟨0, by omega⟩, (primitiveMaj_iff_forall_jPrimitive A).mp hprim ⟨0, by omega⟩⟩
  · intro h
    have hIrr := h.1
    cases h.2 with
    | intro j hj =>
      let j' : Fin 2 := ⟨1 - j.val, by have hilt := j.isLt; omega⟩
      have hjj' : j ≠ j' := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp [j'] at hv
        omega
      have hsplit : ∀ (x : Fin 2), x = j ∨ x = j' := by
        intro x
        have hx := x.isLt
        have hjv := j.isLt
        have hcases : x.val = j.val ∨ x.val = j'.val := by omega
        cases hcases with
        | inl h1 => exact Or.inl (finExt h1)
        | inr h2 => exact Or.inr (finExt h2)
      -- Irreducibility forces j ∈ S_1(A, j') and j' ∈ S_1(A, j)
      have hj_in_j' : S_set A 1 j' j := by
        cases Classical.em (S_set A 1 j' j) with
        | inl hyes => exact hyes
        | inr hno =>
          have hfalse : False := by
            apply hIrr
            refine ⟨fun (x : Fin 2) => x = j, ⟨j, rfl⟩, ⟨j', hjj'.symm⟩, ?_⟩
            intro u α hu hnotI
            rw [hu]
            have hα : ∀ (t : Fin m'), α t = j' := by
              intro t
              cases hsplit (α t) with
              | inl htj => exact False.elim (hnotI t htj)
              | inr htj' => exact htj'
            cases PosSemiring.zero_or_pos (A (headTailCons j α)) with
            | inl hz => exact hz
            | inr hp => exact False.elim (hno ⟨α, hα, hp⟩)
          exact False.elim hfalse
      have hj'_in_j : S_set A 1 j j' := by
        cases Classical.em (S_set A 1 j j') with
        | inl hyes => exact hyes
        | inr hno =>
          have hfalse : False := by
            apply hIrr
            refine ⟨fun (x : Fin 2) => x = j', ⟨j', rfl⟩, ⟨j, hjj'⟩, ?_⟩
            intro u α hu hnotI
            rw [hu]
            have hα : ∀ (t : Fin m'), α t = j := by
              intro t
              cases hsplit (α t) with
              | inl htj => exact htj
              | inr htj' => exact False.elim (hnotI t htj')
            cases PosSemiring.zero_or_pos (A (headTailCons j' α)) with
            | inl hz => exact hz
            | inr hp => exact False.elim (hno ⟨α, hα, hp⟩)
          exact False.elim hfalse
      -- Now either j ∈ S_1(A, j) or j' ∈ S_1(A, j')
      cases Classical.em (S_set A 1 j j) with
      | inl hjj =>
        have hfull1 : ∀ (u : Fin 2), S_set A 1 j u := by
          intro u
          cases hsplit u with
          | inl h1 => rw [h1]; exact hjj
          | inr h2 => rw [h2]; exact hj'_in_j
        have hfull2_j : ∀ (u : Fin 2), S_set A 2 j u :=
          supportPow_full_step A j 1 (by omega) hfull1
        have hfull2_j' : ∀ (u : Fin 2), S_set A 2 j' u := by
          intro u
          have hsub : ∀ (v : Fin 2), v = j → S_set A 1 j' v := by
            intro v hv
            rw [hv]
            exact hj_in_j'
          exact stepSupp_mono A hsub u (hfull1 u)
        refine ⟨2, by omega, fun (u v : Fin 2) => ?_⟩
        refine (majorizationMatrix_tensorPow_pos_iff A 1 u v).mpr ?_
        cases hsplit v with
        | inl hv1 => rw [hv1]; exact hfull2_j u
        | inr hv2 => rw [hv2]; exact hfull2_j' u
      | inr hnjj =>
        cases Classical.em (S_set A 1 j' j') with
        | inl hj'j' =>
          have hfull1 : ∀ (u : Fin 2), S_set A 1 j' u := by
            intro u
            cases hsplit u with
            | inl h1 => rw [h1]; exact hj_in_j'
            | inr h2 => rw [h2]; exact hj'j'
          have hfull2_j' : ∀ (u : Fin 2), S_set A 2 j' u :=
            supportPow_full_step A j' 1 (by omega) hfull1
          have hfull2_j : ∀ (u : Fin 2), S_set A 2 j u := by
            intro u
            have hsub : ∀ (v : Fin 2), v = j' → S_set A 1 j v := by
              intro v hv
              rw [hv]
              exact hj'_in_j
            exact stepSupp_mono A hsub u (hfull1 u)
          refine ⟨2, by omega, fun (u v : Fin 2) => ?_⟩
          refine (majorizationMatrix_tensorPow_pos_iff A 1 u v).mpr ?_
          cases hsplit v with
          | inl hv1 => rw [hv1]; exact hfull2_j u
          | inr hv2 => rw [hv2]; exact hfull2_j' u
        | inr hnj'j' =>
          cases hj with
          | intro k hk =>
            have hks := (jPrimitiveAt_iff_S_set A j k).mp hk
            cases n2_support_dichotomy A j j' hjj' hnjj hnj'j' k with
            | inl h1 => exact False.elim (hjj' (h1 j' (hks.2 j')).symm)
            | inr h2 => exact False.elim (hjj' (h2 j (hks.2 j)))

/-! ### Positive Case `m = 2` (Proposition 4.4, all `n ≥ 2`) of Conjecture 4.5 -/

def Edge {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n : Nat} (A : Tensor R 2 n) (u v : Fin n) : Prop :=
  (0 : R) < A (headTailCons u (fun (_ : Fin 1) => v))

def Walk {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n : Nat} (A : Tensor R 2 n) : Nat → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ (w : Fin n), Edge A u w ∧ Walk A k w v

theorem walk_trans {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n : Nat} (A : Tensor R 2 n) (a b : Nat) {u w v : Fin n}
    (h1 : Walk A a u w) (h2 : Walk A b w v) : Walk A (a + b) u v := by
  induction a generalizing u with
  | zero =>
    rw [Nat.zero_add]
    rw [h1]
    exact h2
  | succ a' ih =>
    rw [Nat.succ_add]
    cases h1 with
    | intro z hz => exact ⟨z, hz.1, ih hz.2⟩

theorem stepSupp_m2_iff {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n : Nat} (A : Tensor R 2 n) (S : Subset n) (u : Fin n) :
    stepSupp A S u ↔ ∃ (v : Fin n), S v ∧ Edge A u v := by
  constructor
  · intro h
    cases h with
    | intro ι hι =>
      refine ⟨ι ⟨0, by omega⟩, hι.1 ⟨0, by omega⟩, ?_⟩
      have heq : ι = fun (_ : Fin 1) => ι ⟨0, by omega⟩ := by
        apply funext
        intro t
        exact congrArg ι (finExt (by have ht := t.isLt; omega))
      have hpos := hι.2
      rw [heq] at hpos
      exact hpos
  · intro h
    cases h with
    | intro v hv =>
      exact ⟨fun (_ : Fin 1) => v, fun (_ : Fin 1) => hv.1, hv.2⟩

theorem S_set_m2_iff_walk {R : Type} [Add R] [Mul R] [LT R] [OfNat R 0] [OfNat R 1] [PosSemiring R]
    {n : Nat} (A : Tensor R 2 n) (k : Nat) (u j : Fin n) :
    S_set A k j u ↔ Walk A k u j := by
  induction k generalizing u with
  | zero => exact Iff.rfl
  | succ k' ih =>
    constructor
    · intro h
      have hs := (stepSupp_m2_iff A (S_set A k' j) u).mp h
      cases hs with
      | intro w hw => exact ⟨w, hw.2, (ih w).mp hw.1⟩
    · intro h
      cases h with
      | intro w hw => exact (stepSupp_m2_iff A (S_set A k' j) u).mpr ⟨w, (ih w).mpr hw.2, hw.1⟩

private theorem irreducible_m2_out_edge {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n : Nat} (hn : 2 ≤ n)
    (A : Tensor R 2 n) (hIrr : Irreducible A) (u : Fin n) :
    ∃ (w : Fin n), Edge A u w := by
  let other : Fin n :=
    match natEqBool u.val 0 with
    | true => ⟨1, by omega⟩
    | false => ⟨0, by omega⟩
  have hne : u ≠ other := by
    dsimp [other]
    cases h0 : natEqBool u.val 0 with
    | true =>
      have hu0 := (natEqBool_eq_true u.val 0).mp h0
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [other] at hv
      omega
    | false =>
      have hu0 := (natEqBool_eq_false u.val 0).mp h0
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [other] at hv
      omega
  cases Classical.em (∃ (w : Fin n), Edge A u w) with
  | inl hex => exact hex
  | inr hnex =>
    have hfalse : False := by
      apply hIrr
      refine ⟨fun (x : Fin n) => x = u, ⟨u, rfl⟩, ⟨other, hne.symm⟩, ?_⟩
      intro x ι hx _
      rw [hx]
      have heq : ι = fun (_ : Fin 1) => ι ⟨0, by omega⟩ := by
        apply funext
        intro t
        exact congrArg ι (finExt (by have ht := t.isLt; omega))
      rw [heq]
      cases PosSemiring.zero_or_pos (A (headTailCons u (fun (_ : Fin 1) => ι ⟨0, by omega⟩))) with
      | inl hz => exact hz
      | inr hp => exact False.elim (hnex ⟨ι ⟨0, by omega⟩, hp⟩)
    exact False.elim hfalse

private theorem irreducible_m2_walk_len {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n : Nat} (hn : 2 ≤ n)
    (A : Tensor R 2 n) (hIrr : Irreducible A) (d : Nat) (u : Fin n) :
    ∃ (w : Fin n), Walk A d u w := by
  induction d generalizing u with
  | zero => exact ⟨u, rfl⟩
  | succ d' ih =>
    cases irreducible_m2_out_edge hn A hIrr u with
    | intro z hz =>
      cases ih z with
      | intro w hw => exact ⟨w, ⟨z, hz, hw⟩⟩

private theorem irreducible_m2_walk_exists {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n : Nat}
    (A : Tensor R 2 n) (hIrr : Irreducible A) (j v : Fin n) :
    ∃ (L : Nat), Walk A L j v := by
  let Reach : Subset n := fun (x : Fin n) => ∃ (L : Nat), Walk A L j x
  cases Classical.em (Reach v) with
  | inl hyes => exact hyes
  | inr hno =>
    have hfalse : False := by
      apply hIrr
      refine ⟨Reach, ⟨j, ⟨0, rfl⟩⟩, ⟨v, hno⟩, ?_⟩
      intro x ι hRx hnR
      have heq : ι = fun (_ : Fin 1) => ι ⟨0, by omega⟩ := by
        apply funext
        intro t
        exact congrArg ι (finExt (by have ht := t.isLt; omega))
      rw [heq]
      cases PosSemiring.zero_or_pos (A (headTailCons x (fun (_ : Fin 1) => ι ⟨0, by omega⟩))) with
      | inl hz => exact hz
      | inr hp =>
        cases hRx with
        | intro L hL =>
          exact False.elim (hnR ⟨0, by omega⟩ ⟨L + 1, walk_trans A L 1 hL ⟨ι ⟨0, by omega⟩, hp, rfl⟩⟩)
    exact False.elim hfalse

private theorem walk_split {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n : Nat} (A : Tensor R 2 n) :
    ∀ (k : Nat) (u v : Fin n), Walk A k u v →
      ∃ (f : Fin (k + 1) → Fin n),
        (∀ (p : Fin (k + 1)), Walk A p.val u (f p)) ∧
        (∀ (q : Fin (k + 1)), Walk A (k - q.val) (f q) v) := by
  intro k
  induction k with
  | zero =>
    intro u v h
    have huv : u = v := h
    refine ⟨fun (_ : Fin 1) => u, ?_, ?_⟩
    · intro p
      have hp0 : p.val = 0 := by have hp := p.isLt; omega
      rw [hp0]
      exact rfl
    · intro q
      have hq0 : q.val = 0 := by have hq := q.isLt; omega
      rw [hq0]
      exact huv
  | succ k' ih =>
    intro u v h
    cases h with
    | intro w hw =>
      cases ih w v hw.2 with
      | intro g hg =>
        let f : Fin (k' + 2) → Fin n := headTailCons u g
        refine ⟨f, ?_, ?_⟩
        · intro p
          cases p with
          | mk pv hpv =>
            cases pv with
            | zero => exact rfl
            | succ pj =>
              have hgp := hg.1 ⟨pj, by omega⟩
              have heq1 : 1 + pj = pj + 1 := by omega
              have hw1 : Walk A 1 u w := ⟨w, hw.1, rfl⟩
              have ht := walk_trans A 1 pj hw1 hgp
              rw [heq1] at ht
              exact ht
        · intro q
          cases q with
          | mk qv hqv =>
            cases qv with
            | zero =>
              have heq : k' + 1 - 0 = k' + 1 := by omega
              rw [heq]
              exact ⟨w, hw.1, hw.2⟩
            | succ qj =>
              have hgq := hg.2 ⟨qj, by omega⟩
              have heq : k' + 1 - (qj + 1) = k' - qj := by omega
              rw [heq]
              exact hgq

private theorem walk_short {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n : Nat}
    (A : Tensor R 2 n) (j v : Fin n) (hex : ∃ (L : Nat), Walk A L j v) :
    ∃ (L : Nat), L < n ∧ Walk A L j v := by
  cases nat_exists_min hex with
  | intro L hL =>
    cases Classical.em (L < n) with
    | inl hlt => exact ⟨L, hlt, hL.1⟩
    | inr hnlt =>
      have hfalse : False := by
        cases walk_split A L j v hL.1 with
        | intro f hf =>
          cases Classical.em (∀ (p q : Fin (L + 1)), (f p).val = (f q).val → p = q) with
          | inl hinj =>
            have hle := injective_fin_lt_le n (L + 1) (fun (p : Fin (L + 1)) => (f p).val)
              hinj (fun (p : Fin (L + 1)) => (f p).isLt)
            omega
          | inr hninj =>
            have hpair : ∃ (p q : Fin (L + 1)), p ≠ q ∧ (f p).val = (f q).val := by
              cases Classical.em (∃ (p q : Fin (L + 1)), p ≠ q ∧ (f p).val = (f q).val) with
              | inl hexp => exact hexp
              | inr hnexp =>
                apply False.elim
                apply hninj
                intro p q hv
                cases Classical.em (p = q) with
                | inl heq => exact heq
                | inr hne => exact False.elim (hnexp ⟨p, q, hne, hv⟩)
            cases hpair with
            | intro p hp =>
              cases hp with
              | intro q hq =>
                have hfpq : f p = f q := finExt hq.2
                have hne_val : p.val ≠ q.val := fun (hv : p.val = q.val) => hq.1 (finExt hv)
                have hord : p.val < q.val ∨ q.val < p.val := by omega
                cases hord with
                | inl hpq =>
                  have hw1 := hf.1 p
                  have hw2 := hf.2 q
                  rw [hfpq] at hw1
                  have hcomb := walk_trans A p.val (L - q.val) hw1 hw2
                  have hmin := hL.2 (p.val + (L - q.val)) hcomb
                  have hqlt : q.val ≤ L := by have hqis := q.isLt; omega
                  omega
                | inr hqp =>
                  have hw1 := hf.1 q
                  have hw2 := hf.2 p
                  rw [← hfpq] at hw1
                  have hcomb := walk_trans A q.val (L - p.val) hw1 hw2
                  have hmin := hL.2 (q.val + (L - p.val)) hcomb
                  have hplt : p.val ≤ L := by have hpis := p.isLt; omega
                  omega
      exact False.elim hfalse

/-- Proposition 4.4 (positive case `m = 2`, all `n ≥ 2` of Conjecture 4.5). -/
theorem conjecture45_m2_pos {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n : Nat} (hn : 2 ≤ n)
    (A : Tensor R 2 n) :
    PrimitiveDef11 A ↔ Irreducible A ∧ ∃ (j : Fin n), JPrimitive A j := by
  rw [primitiveDef11_iff_primitiveMaj]
  constructor
  · intro hprim
    exact ⟨primitiveMaj_implies_irreducible A hprim,
      ⟨⟨0, by omega⟩, (primitiveMaj_iff_forall_jPrimitive A).mp hprim ⟨0, by omega⟩⟩⟩
  · intro h
    have hIrr := h.1
    cases h.2 with
    | intro j hj =>
      cases hj with
      | intro k hk =>
        have hks := (jPrimitiveAt_iff_S_set A j k).mp hk
        refine ⟨k + (n - 1), by have hk1 := hks.1; omega, fun (u v : Fin n) => ?_⟩
        cases walk_short A j v (irreducible_m2_walk_exists A hIrr j v) with
        | intro l1 hl1 =>
          cases irreducible_m2_walk_len hn A hIrr ((n - 1) - l1) u with
          | intro w hw_uw =>
            have hw_wj : Walk A k w j := (S_set_m2_iff_walk A k w j).mp (hks.2 w)
            have hwalk_uv := walk_trans A (((n - 1) - l1) + k) l1
              (walk_trans A ((n - 1) - l1) k hw_uw hw_wj) hl1.2
            have hlen : ((n - 1) - l1) + k + l1 = k + (n - 1) := by
              have hl1le : l1 ≤ n - 1 := by omega
              omega
            rw [hlen] at hwalk_uv
            refine (majorizationMatrix_tensorPow_pos_iff A (k + (n - 1) - 1) u v).mpr ?_
            have hk1 := hks.1
            have heq : k + (n - 1) - 1 + 1 = k + (n - 1) := by omega
            rw [heq]
            exact (S_set_m2_iff_walk A (k + (n - 1)) u v).mpr hwalk_uv


/-! ## Section 4: Question 4.2 (`\label{pro42}`) — Disproof for `m ≥ 3, n ≥ 4` and Positive `m = 2` Interval Property -/

def allOnesTensor {R : Type} [OfNat R 1] (m' n : Nat) : Tensor R (m' + 1) n :=
  fun (_ : Fin (m' + 1) → Fin n) => (1 : R)

theorem allOnesTensor_jPrimDegree {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] (m' n : Nat) (j : Fin n) :
    HasJPrimDegree (allOnesTensor (R := R) m' n) j 1 := by
  refine ⟨⟨by omega, fun (_ : Fin n) => ?_⟩, fun (t : Nat) (ht : JPrimitiveAt _ _ t) => ht.1⟩
  exact PosSemiring.zero_lt_one

theorem allOnesTensor_primDegree {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] (m' n : Nat) :
    HasPrimDegreeDef11 (allOnesTensor (R := R) m' n) 1 := by
  rw [hasPrimDegreeDef11_iff_maj]
  refine ⟨⟨by omega, fun (_ _ : Fin n) => PosSemiring.zero_lt_one⟩,
    fun (s : Nat) (hs : PrimitiveAtMaj _ s) => hs.1⟩

/-- Refutation of the literal `a < b` phrasing of Question 4.2 for all `m ≥ 2, n ≥ 2`. -/
theorem question42_literal_disproof {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] (m' n : Nat) (_hn : 2 ≤ n) :
    ¬ (∀ (A : Tensor R (m' + 1) n), PrimitiveDef11 A →
        ∃ (a b : Nat), a < b ∧
          ∀ (k : Nat), (∃ (j : Fin n), HasJPrimDegree A j k) ↔ a ≤ k ∧ k ≤ b) := by
  intro hq
  have hprim : PrimitiveDef11 (allOnesTensor (R := R) m' n) :=
    ⟨1, (allOnesTensor_primDegree m' n).1⟩
  cases hq (allOnesTensor m' n) hprim with
  | intro a ha =>
    cases ha with
    | intro b hb =>
      have ha_ex := (hb.2 a).mpr ⟨by omega, by omega⟩
      have ha1_ex := (hb.2 (a + 1)).mpr ⟨by omega, by omega⟩
      cases ha_ex with
      | intro ja hja =>
        cases ha1_ex with
        | intro jb hjb =>
          have h1a : 1 = a := by
            have hle1 : 1 ≤ a := (allOnesTensor_jPrimDegree m' n ja).2 a hja.1
            have hle2 : a ≤ 1 := hja.2 1 (allOnesTensor_jPrimDegree m' n ja).1
            omega
          have h1b : 1 = a + 1 := by
            have hle1 : 1 ≤ a + 1 := (allOnesTensor_jPrimDegree m' n jb).2 (a + 1) hjb.1
            have hle2 : a + 1 ≤ 1 := hjb.2 1 (allOnesTensor_jPrimDegree m' n jb).1
            omega
          omega

def q42Cond (m' n : Nat) (_hm : 2 ≤ m') (ι : Fin (m' + 1) → Fin n) : Bool :=
  let c1 := allFin m' (fun (t : Fin m') => natEqBool (ι ⟨t.val + 1, by have ht := t.isLt; omega⟩).val 0)
  let c2 := (natEqBool (ι ⟨0, by omega⟩).val 1 || natEqBool (ι ⟨0, by omega⟩).val 2) &&
    natLeBool 1 (ι ⟨1, by omega⟩).val &&
    allFin m' (fun (t : Fin m') => natEqBool (ι ⟨t.val + 1, by have ht := t.isLt; omega⟩).val (ι ⟨1, by omega⟩).val)
  let c3 := natEqBool (ι ⟨0, by omega⟩).val 0 && natEqBool (ι ⟨1, by omega⟩).val 1 &&
    allFin (m' - 1) (fun (s : Fin (m' - 1)) => natEqBool (ι ⟨s.val + 2, by have hs := s.isLt; omega⟩).val 2)
  c1 || c2 || c3

/-- Counterexample tensor for Question 4.2 (all `m = m' + 1 ≥ 3`, `n ≥ 4`):
    `a_{u,0..0}=1` (`∀ u`), `a_{1,j..j}=a_{2,j..j}=1` (`j ≥ 1`), `a_{0,1,2..2}=1`, others `0`. -/
def q42Tensor {R : Type} [OfNat R 0] [OfNat R 1] (m' n : Nat) (hm : 2 ≤ m') :
    Tensor R (m' + 1) n :=
  fun (ι : Fin (m' + 1) → Fin n) => boolInd (q42Cond m' n hm ι)

private theorem q42Tensor_pos_iff {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m')
    (u : Fin n) (α : Fin m' → Fin n) :
    (0 : R) < q42Tensor m' n hm (headTailCons u α) ↔
      (∀ (t : Fin m'), (α t).val = 0) ∨
      ((u.val = 1 ∨ u.val = 2) ∧ 1 ≤ (α ⟨0, by omega⟩).val ∧
        ∀ (t : Fin m'), (α t).val = (α ⟨0, by omega⟩).val) ∨
      (u.val = 0 ∧ (α ⟨0, by omega⟩).val = 1 ∧
        ∀ (t : Fin m'), 1 ≤ t.val → (α t).val = 2) := by
  dsimp [q42Tensor]
  rw [boolInd_pos_iff]
  dsimp [q42Cond]
  simp only [bool_or_eq_true, bool_and_eq_true, allFin_eq_true, natEqBool_eq_true, natLeBool_eq_true]
  have ha0 : (headTailCons u α ⟨1, by omega⟩).val = (α ⟨0, by omega⟩).val := rfl
  have hsub3 : (∀ (s : Fin (m' - 1)), (headTailCons u α ⟨s.val + 2, by have hs := s.isLt; omega⟩).val = 2) ↔
      (∀ (t : Fin m'), 1 ≤ t.val → (α t).val = 2) := by
    constructor
    · intro h t h1
      have hs := h ⟨t.val - 1, by have ht := t.isLt; omega⟩
      have hidx : (⟨(t.val - 1) + 2, by have ht := t.isLt; omega⟩ : Fin (m' + 1)) =
          ⟨t.val + 1, by have ht := t.isLt; omega⟩ := finExt (by dsimp; omega)
      rw [hidx, headTailCons_succ] at hs
      exact hs
    · intro h s
      have hidx : (⟨s.val + 2, by have hs := s.isLt; omega⟩ : Fin (m' + 1)) =
          ⟨(s.val + 1) + 1, by have hs := s.isLt; omega⟩ := finExt rfl
      rw [hidx, headTailCons_succ u α ⟨s.val + 1, by have hs := s.isLt; omega⟩]
      exact h ⟨s.val + 1, by have hs := s.isLt; omega⟩ (by dsimp; omega)
  rw [hsub3]
  simp only [headTailCons_ofNat0, headTailCons_succ, ha0]
  constructor
  · intro h
    cases h with
    | inl h12 =>
      cases h12 with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr (Or.inl ⟨h2.1.1, h2.1.2, h2.2⟩)
    | inr h3 => exact Or.inr (Or.inr ⟨h3.1.1, h3.1.2, h3.2⟩)
  · intro h
    cases h with
    | inl h1 => exact Or.inl (Or.inl h1)
    | inr h23 =>
      cases h23 with
      | inl h2 => exact Or.inl (Or.inr ⟨⟨h2.1, h2.2.1⟩, h2.2.2⟩)
      | inr h3 => exact Or.inr ⟨⟨h3.1, h3.2.1⟩, h3.2.2⟩

theorem q42Tensor_jPrimDegree_0 {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 4 ≤ n) :
    HasJPrimDegree (q42Tensor (R := R) m' n hm) ⟨0, by omega⟩ 1 := by
  refine ⟨⟨by omega, fun (u : Fin n) => ?_⟩, fun (t : Nat) (ht : JPrimitiveAt _ _ t) => ht.1⟩
  show (0 : R) < q42Tensor m' n hm (headTailCons u (fun (_ : Fin m') => ⟨0, by omega⟩))
  exact (q42Tensor_pos_iff hm u _).mpr (Or.inl (fun (_ : Fin m') => rfl))

private theorem q42Tensor_S1_ge1 {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (_hn : 4 ≤ n)
    (j : Fin n) (hj : 1 ≤ j.val) (u : Fin n) :
    S_set (q42Tensor (R := R) m' n hm) 1 j u ↔ u.val = 1 ∨ u.val = 2 := by
  constructor
  · intro hu
    cases hu with
    | intro α hα =>
      have hp := (q42Tensor_pos_iff hm u α).mp hα.2
      have ha0 : α ⟨0, by omega⟩ = j := hα.1 ⟨0, by omega⟩
      have ha1 : α ⟨1, by omega⟩ = j := hα.1 ⟨1, by omega⟩
      cases hp with
      | inl c1 =>
        have h0 := c1 ⟨0, by omega⟩
        rw [ha0] at h0
        omega
      | inr c23 =>
        cases c23 with
        | inl c2 => exact c2.1
        | inr c3 =>
          have h0 := c3.2.1
          have h1 := c3.2.2 ⟨1, by omega⟩ (by dsimp; omega)
          rw [ha0] at h0
          rw [ha1] at h1
          omega
  · intro hu
    refine ⟨fun (_ : Fin m') => j, fun (_ : Fin m') => rfl, ?_⟩
    exact (q42Tensor_pos_iff hm u _).mpr (Or.inr (Or.inl ⟨hu, hj, fun (_ : Fin m') => rfl⟩))

private theorem q42Tensor_S2_ge1 {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 4 ≤ n)
    (j : Fin n) (hj : 1 ≤ j.val) (u : Fin n) :
    S_set (q42Tensor (R := R) m' n hm) 2 j u ↔ u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by
  constructor
  · intro hu
    cases hu with
    | intro α hα =>
      have ha0 := (q42Tensor_S1_ge1 (R := R) hm hn j hj (α ⟨0, by omega⟩)).mp (hα.1 ⟨0, by omega⟩)
      have hp := (q42Tensor_pos_iff hm u α).mp hα.2
      cases hp with
      | inl c1 =>
        have h0 := c1 ⟨0, by omega⟩
        omega
      | inr c23 =>
        cases c23 with
        | inl c2 => exact Or.inr c2.1
        | inr c3 => exact Or.inl c3.1
  · intro hu
    cases hu with
    | inl hu0 =>
      let α : Fin m' → Fin n := fun (t : Fin m') =>
        match natEqBool t.val 0 with
        | true => ⟨1, by omega⟩
        | false => ⟨2, by omega⟩
      refine ⟨α, fun (t : Fin m') => ?_, ?_⟩
      · refine (q42Tensor_S1_ge1 (R := R) hm hn j hj (α t)).mpr ?_
        dsimp [α]
        cases h0 : natEqBool t.val 0 with
        | true => exact Or.inl rfl
        | false => exact Or.inr rfl
      · refine (q42Tensor_pos_iff hm u α).mpr (Or.inr (Or.inr ⟨hu0, rfl, fun (t : Fin m') (ht : 1 ≤ t.val) => ?_⟩))
        dsimp [α]
        have hf : natEqBool t.val 0 = false := (natEqBool_eq_false t.val 0).mpr (by omega)
        rw [hf]
    | inr hu12 =>
      refine ⟨fun (_ : Fin m') => ⟨1, by omega⟩, fun (_ : Fin m') => ?_, ?_⟩
      · exact (q42Tensor_S1_ge1 (R := R) hm hn j hj ⟨1, by omega⟩).mpr (Or.inl rfl)
      · exact (q42Tensor_pos_iff hm u _).mpr (Or.inr (Or.inl ⟨hu12, by dsimp; omega, fun (_ : Fin m') => rfl⟩))

private theorem q42Tensor_S3_ge1 {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 4 ≤ n)
    (j : Fin n) (hj : 1 ≤ j.val) (u : Fin n) :
    S_set (q42Tensor (R := R) m' n hm) 3 j u := by
  refine ⟨fun (_ : Fin m') => ⟨0, by omega⟩, fun (_ : Fin m') => ?_, ?_⟩
  · exact (q42Tensor_S2_ge1 (R := R) hm hn j hj ⟨0, by omega⟩).mpr (Or.inl rfl)
  · exact (q42Tensor_pos_iff hm u _).mpr (Or.inl (fun (_ : Fin m') => rfl))

theorem q42Tensor_jPrimDegree_ge1 {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 4 ≤ n)
    (j : Fin n) (hj : 1 ≤ j.val) :
    HasJPrimDegree (q42Tensor (R := R) m' n hm) j 3 := by
  rw [hasJPrimDegree_iff_S_set]
  refine ⟨⟨by omega, q42Tensor_S3_ge1 hm hn j hj⟩, fun (t : Nat) (ht : 0 < t) (hall : ∀ (u : Fin n), S_set _ t j u) => ?_⟩
  have h3 := hall ⟨3, by omega⟩
  have hne1 : t ≠ 1 := by
    intro h1
    rw [h1] at h3
    have h12 := (q42Tensor_S1_ge1 (R := R) hm hn j hj ⟨3, by omega⟩).mp h3
    dsimp at h12
    omega
  have hne2 : t ≠ 2 := by
    intro h2
    rw [h2] at h3
    have h012 := (q42Tensor_S2_ge1 (R := R) hm hn j hj ⟨3, by omega⟩).mp h3
    dsimp at h012
    omega
  omega

theorem q42Tensor_primDegree {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 4 ≤ n) :
    HasPrimDegreeDef11 (q42Tensor (R := R) m' n hm) 3 := by
  rw [hasPrimDegreeDef11_iff_maj]
  refine ⟨⟨by omega, fun (u j : Fin n) => ?_⟩, fun (s : Nat) (hs : PrimitiveAtMaj _ s) => ?_⟩
  · refine (majorizationMatrix_tensorPow_pos_iff (q42Tensor (R := R) m' n hm) 2 u j).mpr ?_
    have hj0 : j.val = 0 ∨ 1 ≤ j.val := by omega
    cases hj0 with
    | inl hz =>
      have heq : j = ⟨0, by omega⟩ := finExt hz
      rw [heq]
      have h1 := ((jPrimitiveAt_iff_S_set _ ⟨0, by omega⟩ 1).mp (q42Tensor_jPrimDegree_0 (R := R) hm hn).1).2
      exact supportPow_full_mono _ ⟨0, by omega⟩ 1 (by omega) h1 3 (by omega) u
    | inr hge => exact q42Tensor_S3_ge1 hm hn j hge u
  · have hjp : JPrimitiveAt (q42Tensor (R := R) m' n hm) ⟨1, by omega⟩ s := ⟨hs.1, fun (u : Fin n) => hs.2 u ⟨1, by omega⟩⟩
    exact (q42Tensor_jPrimDegree_ge1 (R := R) hm hn ⟨1, by omega⟩ (by dsimp; omega)).2 s hjp

theorem q42Tensor_missing_two {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' n : Nat} (hm : 2 ≤ m') (hn : 4 ≤ n) :
    (∃ (j : Fin n), HasJPrimDegree (q42Tensor (R := R) m' n hm) j 1) ∧
    (∃ (j : Fin n), HasJPrimDegree (q42Tensor (R := R) m' n hm) j 3) ∧
    ¬ (∃ (j : Fin n), HasJPrimDegree (q42Tensor (R := R) m' n hm) j 2) := by
  refine ⟨⟨⟨0, by omega⟩, q42Tensor_jPrimDegree_0 hm hn⟩,
          ⟨⟨1, by omega⟩, q42Tensor_jPrimDegree_ge1 hm hn ⟨1, by omega⟩ (by dsimp; omega)⟩, ?_⟩
  intro hex
  cases hex with
  | intro j hj =>
    have hsplit : j.val = 0 ∨ 1 ≤ j.val := by omega
    cases hsplit with
    | inl hz =>
      have heq : j = ⟨0, by omega⟩ := finExt hz
      rw [heq] at hj
      have h0 := q42Tensor_jPrimDegree_0 (R := R) hm hn
      have hle : 2 ≤ 1 := hj.2 1 h0.1
      omega
    | inr hge =>
      have h1 := q42Tensor_jPrimDegree_ge1 (R := R) hm hn j hge
      have hle : 3 ≤ 2 := h1.2 2 hj.1
      omega

/-- Substantial disproof of Question 4.2 for all `m ≥ 3, n ≥ 4` (even allowing `a ≤ b`):
    `{γ₁(A), ..., γ_n(A)} = {1, 3}` is NOT an integer interval `[a, b]^o`. -/
theorem question42_disproof {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] (m' n : Nat) (hm : 2 ≤ m') (hn : 4 ≤ n) :
    ¬ (∀ (A : Tensor R (m' + 1) n), PrimitiveDef11 A →
        ∃ (a b : Nat), a ≤ b ∧
          ∀ (k : Nat), (∃ (j : Fin n), HasJPrimDegree A j k) ↔ a ≤ k ∧ k ≤ b) := by
  intro hq
  have hprim : PrimitiveDef11 (q42Tensor (R := R) m' n hm) :=
    ⟨3, (q42Tensor_primDegree hm hn).1⟩
  cases hq (q42Tensor m' n hm) hprim with
  | intro a ha =>
    cases ha with
    | intro b hb =>
      have hmiss := q42Tensor_missing_two (R := R) hm hn
      have h1 := (hb.2 1).mp hmiss.1
      have h3 := (hb.2 3).mp hmiss.2.1
      have h2 := (hb.2 2).mpr ⟨by omega, by omega⟩
      exact hmiss.2.2 h2

/-! ### Positive Case `m = 2` (all `n ≥ 2`) for Question 4.2 -/

private theorem finArgMax {n' : Nat} (f : Fin (n' + 1) → Nat) :
    ∃ (i0 : Fin (n' + 1)), ∀ (i : Fin (n' + 1)), f i ≤ f i0 := by
  induction n' with
  | zero =>
    refine ⟨⟨0, by omega⟩, fun (i : Fin 1) => ?_⟩
    have hi : i = ⟨0, by omega⟩ := finExt (by have h := i.isLt; omega)
    rw [hi]
    exact by omega
  | succ k ih =>
    cases ih (fun (i : Fin (k + 1)) => f ⟨i.val, by have hi := i.isLt; omega⟩) with
    | intro i0 hi0 =>
      cases Classical.em (f ⟨i0.val, by have h := i0.isLt; omega⟩ ≤ f ⟨k + 1, by omega⟩) with
      | inl hle =>
        refine ⟨⟨k + 1, by omega⟩, fun (i : Fin (k + 2)) => ?_⟩
        have hsplit : i.val < k + 1 ∨ i.val = k + 1 := by have h := i.isLt; omega
        cases hsplit with
        | inl hlt =>
          have h1 := hi0 ⟨i.val, hlt⟩
          have heq : (⟨i.val, by omega⟩ : Fin (k + 2)) = i := finExt rfl
          rw [heq] at h1
          omega
        | inr heqv =>
          have heq : i = ⟨k + 1, by omega⟩ := finExt heqv
          rw [heq]
          exact by omega
      | inr hnle =>
        refine ⟨⟨i0.val, by have h := i0.isLt; omega⟩, fun (i : Fin (k + 2)) => ?_⟩
        have hsplit : i.val < k + 1 ∨ i.val = k + 1 := by have h := i.isLt; omega
        cases hsplit with
        | inl hlt =>
          have h1 := hi0 ⟨i.val, hlt⟩
          have heq : (⟨i.val, by omega⟩ : Fin (k + 2)) = i := finExt rfl
          rw [heq] at h1
          exact h1
        | inr heqv =>
          have heq : i = ⟨k + 1, by omega⟩ := finExt heqv
          rw [heq]
          omega

private theorem finArgMin {n' : Nat} (f : Fin (n' + 1) → Nat) :
    ∃ (i0 : Fin (n' + 1)), ∀ (i : Fin (n' + 1)), f i0 ≤ f i := by
  induction n' with
  | zero =>
    refine ⟨⟨0, by omega⟩, fun (i : Fin 1) => ?_⟩
    have hi : i = ⟨0, by omega⟩ := finExt (by have h := i.isLt; omega)
    rw [hi]
    exact by omega
  | succ k ih =>
    cases ih (fun (i : Fin (k + 1)) => f ⟨i.val, by have hi := i.isLt; omega⟩) with
    | intro i0 hi0 =>
      cases Classical.em (f ⟨k + 1, by omega⟩ ≤ f ⟨i0.val, by have h := i0.isLt; omega⟩) with
      | inl hle =>
        refine ⟨⟨k + 1, by omega⟩, fun (i : Fin (k + 2)) => ?_⟩
        have hsplit : i.val < k + 1 ∨ i.val = k + 1 := by have h := i.isLt; omega
        cases hsplit with
        | inl hlt =>
          have h1 := hi0 ⟨i.val, hlt⟩
          have heq : (⟨i.val, by omega⟩ : Fin (k + 2)) = i := finExt rfl
          rw [heq] at h1
          omega
        | inr heqv =>
          have heq : i = ⟨k + 1, by omega⟩ := finExt heqv
          rw [heq]
          exact by omega
      | inr hnle =>
        refine ⟨⟨i0.val, by have h := i0.isLt; omega⟩, fun (i : Fin (k + 2)) => ?_⟩
        have hsplit : i.val < k + 1 ∨ i.val = k + 1 := by have h := i.isLt; omega
        cases hsplit with
        | inl hlt =>
          have h1 := hi0 ⟨i.val, hlt⟩
          have heq : (⟨i.val, by omega⟩ : Fin (k + 2)) = i := finExt rfl
          rw [heq] at h1
          exact h1
        | inr heqv =>
          have heq : i = ⟨k + 1, by omega⟩ := finExt heqv
          rw [heq]
          omega

theorem question42_m2_interval {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n : Nat} (hn : 2 ≤ n)
    (A : Tensor R 2 n) (hprim : PrimitiveDef11 A) :
    ∃ (a b : Nat), 1 ≤ a ∧ a ≤ b ∧
      ∀ (k : Nat), (∃ (j : Fin n), HasJPrimDegree A j k) ↔ a ≤ k ∧ k ≤ b := by
  have hm : PrimitiveMaj A := (primitiveDef11_iff_primitiveMaj A).mp hprim
  have hIrr : Irreducible A := primitiveMaj_implies_irreducible A hm
  have hjp : ∀ (j : Fin n), ∃ (k : Nat), HasJPrimDegree A j k :=
    fun (j : Fin n) => jPrimitive_exists_degree A j ((primitiveMaj_iff_forall_jPrimitive A).mp hm j)
  let deg : Fin n → Nat := fun (j : Fin n) => Classical.choose (hjp j)
  have hdeg : ∀ (j : Fin n), HasJPrimDegree A j (deg j) :=
    fun (j : Fin n) => Classical.choose_spec (hjp j)
  have hdeg_uniq : ∀ (j : Fin n) (k : Nat), HasJPrimDegree A j k → k = deg j := by
    intro j k hk
    have h1 := hk.2 (deg j) (hdeg j).1
    have h2 := (hdeg j).2 k hk.1
    omega
  have hedge_step : ∀ (u v : Fin n), Edge A u v → deg v ≤ deg u + 1 := by
    intro u v huv
    have hu_full := (jPrimitiveAt_iff_S_set A u (deg u)).mp (hdeg u).1
    have hv1 : S_set A 1 v u := (stepSupp_m2_iff A (fun (x : Fin n) => x = v) u).mpr ⟨v, rfl, huv⟩
    have hv_full : ∀ (w : Fin n), S_set A (deg u + 1) v w := by
      intro w
      have hsub : ∀ (x : Fin n), x = u → S_set A 1 v x := by
        intro x hx
        rw [hx]
        exact hv1
      have hpow := supportPow_mono A hsub (deg u) w (hu_full.2 w)
      have heq : 1 + deg u = deg u + 1 := by omega
      rw [← heq]
      exact (supportPow_add A 1 (deg u) (fun (x : Fin n) => x = v) w).mpr hpow
    exact (hdeg v).2 (deg u + 1) ((jPrimitiveAt_iff_S_set A v (deg u + 1)).mpr ⟨by omega, hv_full⟩)
  have hwalk_ivt : ∀ (L : Nat) (u v : Fin n) (c : Nat),
      Walk A L u v → deg u ≤ c → c ≤ deg v → ∃ (w : Fin n), deg w = c := by
    intro L
    induction L with
    | zero =>
      intro u v c hw huc hcv
      have huv : u = v := hw
      rw [← huv] at hcv
      exact ⟨u, by omega⟩
    | succ L' ih =>
      intro u v c hw huc hcv
      cases hw with
      | intro z hz =>
        have hstep := hedge_step u z hz.1
        cases Classical.em (c < deg z) with
        | inl hlt => exact ⟨u, by omega⟩
        | inr hnlt => exact ih z v c hz.2 (by omega) hcv
  cases finArgMin (n' := n - 1) (fun (i : Fin ((n - 1) + 1)) => deg ⟨i.val, by have hi := i.isLt; omega⟩) with
  | intro jmin hjmin =>
    cases finArgMax (n' := n - 1) (fun (i : Fin ((n - 1) + 1)) => deg ⟨i.val, by have hi := i.isLt; omega⟩) with
    | intro jmax hjmax =>
      let jmin' : Fin n := ⟨jmin.val, by have hi := jmin.isLt; omega⟩
      let jmax' : Fin n := ⟨jmax.val, by have hi := jmax.isLt; omega⟩
      have hmin_le : ∀ (j : Fin n), deg jmin' ≤ deg j := by
        intro j
        have h1 := hjmin ⟨j.val, by have hj := j.isLt; omega⟩
        have heq : (⟨j.val, by have hj := j.isLt; omega⟩ : Fin n) = j := finExt rfl
        rw [heq] at h1
        exact h1
      have hle_max : ∀ (j : Fin n), deg j ≤ deg jmax' := by
        intro j
        have h1 := hjmax ⟨j.val, by have hj := j.isLt; omega⟩
        have heq : (⟨j.val, by have hj := j.isLt; omega⟩ : Fin n) = j := finExt rfl
        rw [heq] at h1
        exact h1
      refine ⟨deg jmin', deg jmax', (hdeg jmin').1.1, hmin_le jmax', fun (k : Nat) => ?_⟩
      constructor
      · intro hex
        cases hex with
        | intro j hj =>
          have hk := hdeg_uniq j k hj
          rw [hk]
          exact ⟨hmin_le j, hle_max j⟩
      · intro hk
        cases irreducible_m2_walk_exists A hIrr jmin' jmax' with
        | intro L hL =>
          cases hwalk_ivt L jmin' jmax' k hL hk.1 hk.2 with
          | intro w hw =>
            refine ⟨w, ?_⟩
            rw [← hw]
            exact hdeg w


/-! ## Section 5: Questions 4.11 & 4.12 (`\label{pro411}`, `\label{pro412}`) — `2^n - 3` Bound, `n = 2`, and `n = 3` -/

private theorem two_pow_succ (n : Nat) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_zero]
  omega

private theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero =>
    show 0 < 1
    omega
  | succ k ih =>
    rw [two_pow_succ k]
    revert ih
    generalize 2 ^ k = p
    intro hp
    omega

private theorem two_pow_ge_four {n : Nat} (hn : 2 ≤ n) : 4 ≤ 2 ^ n := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k' =>
      have hk : 2 ^ (k' + 2) = 2 ^ (k' + 1) + 2 ^ (k' + 1) := two_pow_succ (k' + 1)
      have hk1 : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := two_pow_succ k'
      have hpos : 0 < 2 ^ k' := two_pow_pos k'
      change 4 ≤ 2 ^ (k' + 2)
      rw [hk, hk1]
      revert hpos
      generalize 2 ^ k' = p
      intro hp
      omega

private def encodeBits : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
    encodeBits n (fun (i : Fin n) => f ⟨i.val, by have hi := i.isLt; omega⟩) +
      (match f ⟨n, by omega⟩ with | true => 2 ^ n | false => 0)

private theorem encodeBits_lt (n : Nat) (f : Fin n → Bool) : encodeBits n f < 2 ^ n := by
  induction n with
  | zero =>
    dsimp [encodeBits]
    exact two_pow_pos 0
  | succ k ih =>
    dsimp [encodeBits]
    rw [two_pow_succ k]
    have hih := ih (fun (i : Fin k) => f ⟨i.val, by have hi := i.isLt; omega⟩)
    cases hlast : f ⟨k, by omega⟩ with
    | false =>
      dsimp
      revert hih
      generalize 2 ^ k = p
      intro hlt
      omega
    | true =>
      dsimp
      revert hih
      generalize 2 ^ k = p
      intro hlt
      omega

private theorem encodeBits_inj (n : Nat) (f g : Fin n → Bool)
    (heq : encodeBits n f = encodeBits n g) : f = g := by
  induction n with
  | zero =>
    apply funext
    intro i
    exact False.elim (by have hi := i.isLt; omega)
  | succ k ih =>
    dsimp [encodeBits] at heq
    have hltf := encodeBits_lt k (fun (i : Fin k) => f ⟨i.val, by have hi := i.isLt; omega⟩)
    have hltg := encodeBits_lt k (fun (i : Fin k) => g ⟨i.val, by have hi := i.isLt; omega⟩)
    have hlast : f ⟨k, by omega⟩ = g ⟨k, by omega⟩ := by
      cases hf : f ⟨k, by omega⟩ with
      | false =>
        cases hg : g ⟨k, by omega⟩ with
        | false => rfl
        | true =>
          rw [hf, hg] at heq
          dsimp at heq
          revert heq hltf hltg
          generalize 2 ^ k = p
          intro h1 h2 h3
          omega
      | true =>
        cases hg : g ⟨k, by omega⟩ with
        | false =>
          rw [hf, hg] at heq
          dsimp at heq
          revert heq hltf hltg
          generalize 2 ^ k = p
          intro h1 h2 h3
          omega
        | true => rfl
    have hrest : encodeBits k (fun (i : Fin k) => f ⟨i.val, by have hi := i.isLt; omega⟩) =
        encodeBits k (fun (i : Fin k) => g ⟨i.val, by have hi := i.isLt; omega⟩) := by
      rw [hlast] at heq
      cases hg : g ⟨k, by omega⟩ with
      | false =>
        rw [hg] at heq
        dsimp at heq
        omega
      | true =>
        rw [hg] at heq
        dsimp at heq
        revert heq
        generalize 2 ^ k = p
        intro h1
        omega
    have hsub := ih (fun (i : Fin k) => f ⟨i.val, by have hi := i.isLt; omega⟩)
      (fun (i : Fin k) => g ⟨i.val, by have hi := i.isLt; omega⟩) hrest
    apply funext
    intro i
    have hsplit : i.val < k ∨ i.val = k := by have hi := i.isLt; omega
    cases hsplit with
    | inl hlt =>
      have hi_eq := congrFun hsub ⟨i.val, hlt⟩
      have hfin : (⟨i.val, by omega⟩ : Fin (k + 1)) = i := finExt rfl
      rw [hfin] at hi_eq
      exact hi_eq
    | inr heqv =>
      have hfin : (⟨k, by omega⟩ : Fin (k + 1)) = i := finExt heqv.symm
      rw [← hfin]
      exact hlast

private theorem encodeBits_false (n : Nat) : encodeBits n (fun (_ : Fin n) => false) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [encodeBits]
    exact ih

private noncomputable def encodeSubset {n : Nat} (S : Subset n) : Nat :=
  encodeBits n (fun (i : Fin n) => propToBool (S i))

private theorem encodeSubset_lt {n : Nat} (S : Subset n) : encodeSubset S < 2 ^ n :=
  encodeBits_lt n _

private theorem encodeSubset_eq_iff {n : Nat} (S T : Subset n) :
    encodeSubset S = encodeSubset T ↔ ∀ (i : Fin n), S i ↔ T i := by
  constructor
  · intro heq i
    have hfun := encodeBits_inj n _ _ heq
    have hi := congrFun hfun i
    rw [← propToBool_iff (S i), ← propToBool_iff (T i), hi]
  · intro hall
    apply congrArg (encodeBits n)
    apply funext
    intro i
    have h1 := propToBool_iff (S i)
    have h2 := propToBool_iff (T i)
    cases hbs : propToBool (S i) with
    | true =>
      cases hbt : propToBool (T i) with
      | true => rfl
      | false =>
        have hS : S i := h1.mp hbs
        have hT : T i := (hall i).mp hS
        have hbt' : propToBool (T i) = true := h2.mpr hT
        rw [hbt] at hbt'
        exact Bool.noConfusion hbt'
    | false =>
      cases hbt : propToBool (T i) with
      | true =>
        have hT : T i := h2.mp hbt
        have hS : S i := (hall i).mpr hT
        have hbs' : propToBool (S i) = true := h1.mpr hS
        rw [hbs] at hbs'
        exact Bool.noConfusion hbs'
      | false => rfl

private theorem encodeSubset_pos_iff {n : Nat} (S : Subset n) :
    0 < encodeSubset S ↔ ∃ (i : Fin n), S i := by
  constructor
  · intro hpos
    cases Classical.em (∃ (i : Fin n), S i) with
    | inl hex => exact hex
    | inr hnex =>
      have heq0 : encodeSubset S = 0 := by
        dsimp [encodeSubset]
        have hfun : (fun (i : Fin n) => propToBool (S i)) = fun (_ : Fin n) => false := by
          apply funext
          intro i
          cases hb : propToBool (S i) with
          | true => exact False.elim (hnex ⟨i, (propToBool_iff (S i)).mp hb⟩)
          | false => rfl
        rw [hfun, encodeBits_false]
      omega
  · intro hex
    cases hex with
    | intro i hi =>
      cases h0 : encodeSubset S with
      | zero =>
        have hfalse : encodeSubset S = encodeSubset (fun (_ : Fin n) => False) := by
          rw [h0]
          dsimp [encodeSubset]
          have hfun : (fun (_ : Fin n) => propToBool False) = fun (_ : Fin n) => false := by
            apply funext
            intro x
            cases hb : propToBool False with
            | true => exact False.elim ((propToBool_iff False).mp hb)
            | false => rfl
          rw [hfun, encodeBits_false]
        have hSfalse := ((encodeSubset_eq_iff S (fun (_ : Fin n) => False)).mp hfalse i).mp hi
        exact False.elim hSfalse
      | succ k => omega

private theorem supportPow_empty_stays {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat} (A : Tensor R (m' + 1) n)
    (hm : 1 ≤ m') (j : Fin n) (t : Nat) (hempty : ∀ (v : Fin n), ¬ S_set A t j v) :
    ∀ (d : Nat) (u : Fin n), ¬ S_set A (t + d) j u := by
  intro d
  induction d with
  | zero => exact hempty
  | succ d' ih =>
    intro u hu
    cases hu with
    | intro ι hι => exact ih (ι ⟨0, by omega⟩) (hι.1 ⟨0, by omega⟩)

private theorem supportPow_nonempty {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat} (A : Tensor R (m' + 1) n)
    (hm : 1 ≤ m') (hn : 0 < n) (j : Fin n) (K : Nat)
    (hfull : ∀ (u : Fin n), S_set A K j u) (t : Nat) (ht : t ≤ K) :
    ∃ (u : Fin n), S_set A t j u := by
  cases Classical.em (∃ (u : Fin n), S_set A t j u) with
  | inl hex => exact hex
  | inr hnex =>
    have hempty : ∀ (v : Fin n), ¬ S_set A t j v := fun (v : Fin n) (hv : S_set A t j v) => hnex ⟨v, hv⟩
    have hnone := supportPow_empty_stays A hm j t hempty (K - t) ⟨0, hn⟩
    have heq : t + (K - t) = K := by omega
    rw [heq] at hnone
    exact False.elim (hnone (hfull ⟨0, hn⟩))

private theorem supportPow_period_reduce {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat} (A : Tensor R (m' + 1) n)
    (j : Fin n) (u p : Nat) (hp : 1 ≤ p)
    (hper : ∀ (x : Fin n), S_set A u j x ↔ S_set A (u + p) j x) :
    ∀ (M d : Nat), d ≤ M → ∃ (r : Nat), r < p ∧ ∀ (x : Fin n), S_set A (u + d) j x ↔ S_set A (u + r) j x := by
  intro M
  induction M with
  | zero =>
    intro d hd
    have hd0 : d = 0 := by omega
    rw [hd0]
    exact ⟨0, hp, fun (_ : Fin n) => Iff.rfl⟩
  | succ M' ih =>
    intro d hd
    cases Classical.em (d < p) with
    | inl hlt => exact ⟨d, hlt, fun (_ : Fin n) => Iff.rfl⟩
    | inr hnlt =>
      have hdp : d - p ≤ M' := by omega
      cases ih (d - p) hdp with
      | intro r hr =>
        refine ⟨r, hr.1, fun (x : Fin n) => ?_⟩
        have hstep := supportPow_shift A (u + p) u j j (fun (y : Fin n) => (hper y).symm) (d - p) x
        have heq : (u + p) + (d - p) = u + d := by omega
        rw [heq] at hstep
        exact Iff.trans hstep (hr.2 x)

theorem S_set_pairwise_distinct {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat} (A : Tensor R (m' + 1) n)
    (j : Fin n) (K : Nat) (hdeg : HasJPrimDegree A j K)
    (u v : Nat) (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ K) :
    ¬ (∀ (x : Fin n), S_set A u j x ↔ S_set A v j x) := by
  intro heq
  have hKs := (jPrimitiveAt_iff_S_set A j K).mp hdeg.1
  cases Classical.em (v = K) with
  | inl hvK =>
    rw [hvK] at heq
    have hufull : ∀ (x : Fin n), S_set A u j x := fun (x : Fin n) => (heq x).mpr (hKs.2 x)
    have hmin := hdeg.2 u ((jPrimitiveAt_iff_S_set A j u).mpr ⟨hu, hufull⟩)
    omega
  | inr hneK =>
    have heq' : ∀ (x : Fin n), S_set A u j x ↔ S_set A (u + (v - u)) j x := by
      have hsum : u + (v - u) = v := by omega
      rw [hsum]
      exact heq
    cases supportPow_period_reduce A j u (v - u) (by omega) heq' (K - u) (K - u) (by omega) with
    | intro r hr =>
      have hsumK : u + (K - u) = K := by omega
      have hur_full : ∀ (x : Fin n), S_set A (u + r) j x := by
        intro x
        have h1 := (hr.2 x).mp
        rw [hsumK] at h1
        exact h1 (hKs.2 x)
      have hmin := hdeg.2 (u + r) ((jPrimitiveAt_iff_S_set A j (u + r)).mpr ⟨by omega, hur_full⟩)
      omega

/-- General upper bound: `r(m, n) ≤ 2^n - 3` for all `m ≥ 2` and `n ≥ 2`. -/
theorem nonprim_jPrimDegree_le_two_pow_sub_three {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {n m' : Nat} (hm : 1 ≤ m') (hn : 2 ≤ n)
    (A : Tensor R (m' + 1) n) (hnp : ¬ PrimitiveMaj A) (j : Fin n) (K : Nat)
    (hdeg : HasJPrimDegree A j K) :
    K ≤ 2 ^ n - 3 := by
  have h2n : 4 ≤ 2 ^ n := two_pow_ge_four hn
  cases Classical.em (K ≤ 1) with
  | inl hle1 => omega
  | inr hnle1 =>
    have hK2 : 2 ≤ K := by omega
    have hKs := (jPrimitiveAt_iff_S_set A j K).mp hdeg.1
    have hnot_all : ¬ (∀ (i : Fin n), JPrimitive A i) := by
      intro hall
      exact hnp ((primitiveMaj_iff_forall_jPrimitive A).mpr hall)
    have hex_i0 : ∃ (i0 : Fin n), ¬ JPrimitive A i0 := by
      cases Classical.em (∃ (i0 : Fin n), ¬ JPrimitive A i0) with
      | inl hex => exact hex
      | inr hnex =>
        apply False.elim
        apply hnot_all
        intro i
        cases Classical.em (JPrimitive A i) with
        | inl hi => exact hi
        | inr hni => exact False.elim (hnex ⟨i, hni⟩)
    cases hex_i0 with
    | intro i0 hi0 =>
      have hi0j : i0 ≠ j := by
        intro heq
        rw [heq] at hi0
        exact hi0 ⟨K, hdeg.1⟩
      let listSets : Fin (K + 2) → Subset n := fun (t : Fin (K + 2)) =>
        match natLeBool (t.val + 1) K with
        | true => S_set A (t.val + 1) j
        | false =>
          match natEqBool t.val K with
          | true => fun (v : Fin n) => v = j
          | false => fun (v : Fin n) => v = i0
      have hne_sets : ∀ (t : Fin (K + 2)), ∃ (v : Fin n), listSets t v := by
        intro t
        dsimp [listSets]
        cases ht : natLeBool (t.val + 1) K with
        | true =>
          have hle := (natLeBool_eq_true _ _).mp ht
          exact supportPow_nonempty A hm (by omega) j K hKs.2 (t.val + 1) hle
        | false =>
          cases heqK : natEqBool t.val K with
          | true => exact ⟨j, rfl⟩
          | false => exact ⟨i0, rfl⟩
      have hj_not_in_S : ∀ (t : Nat), 1 ≤ t → t ≤ K → ¬ (∀ (x : Fin n), S_set A t j x ↔ x = j) := by
        intro t ht1 htK heq
        cases Classical.em (t = K) with
        | inl hK =>
          rw [hK] at heq
          let other : Fin n :=
            match natEqBool j.val 0 with
            | true => ⟨1, by omega⟩
            | false => ⟨0, by omega⟩
          have ho := (heq other).mp (hKs.2 other)
          dsimp [other] at ho
          cases hj0 : natEqBool j.val 0 with
          | true =>
            rw [hj0] at ho
            dsimp at ho
            have hv0 := (natEqBool_eq_true _ _).mp hj0
            have hov := congrArg Fin.val ho
            dsimp at hov
            omega
          | false =>
            rw [hj0] at ho
            dsimp at ho
            have hnv0 := (natEqBool_eq_false _ _).mp hj0
            have hov := congrArg Fin.val ho
            dsimp at hov
            omega
        | inr hneK =>
          have hnext : ∀ (x : Fin n), S_set A 1 j x ↔ S_set A (t + 1) j x := by
            intro x
            exact (supportPow_shift A 0 t j j (fun (y : Fin n) => (heq y).symm) 1 x)
          exact S_set_pairwise_distinct A j K hdeg 1 (t + 1) (by omega) (by omega) (by omega) hnext
      have hi0_not_in_S : ∀ (t : Nat), 1 ≤ t → t ≤ K → ¬ (∀ (x : Fin n), S_set A t j x ↔ x = i0) := by
        intro t ht1 htK heq
        cases Classical.em (t = K) with
        | inl hK =>
          rw [hK] at heq
          have hj_eq_i0 := (heq j).mp (hKs.2 j)
          exact hi0j hj_eq_i0.symm
        | inr hneK =>
          have hshift := supportPow_shift A 0 t i0 j (fun (y : Fin n) => (heq y).symm) (K - t)
          have hfull_i0 : ∀ (x : Fin n), S_set A (K - t) i0 x := by
            intro x
            have h1 := (hshift x).mpr
            have hsum : t + (K - t) = K := by omega
            have hzero : 0 + (K - t) = K - t := by omega
            rw [hzero, hsum] at h1
            exact h1 (hKs.2 x)
          exact hi0 ⟨K - t, (jPrimitiveAt_iff_S_set A i0 (K - t)).mpr ⟨by omega, hfull_i0⟩⟩
      let g : Fin (K + 2) → Nat := fun (t : Fin (K + 2)) => encodeSubset (listSets t) - 1
      have hlt : ∀ (t : Fin (K + 2)), g t < 2 ^ n - 1 := by
        intro t
        dsimp [g]
        have hpos := (encodeSubset_pos_iff (listSets t)).mpr (hne_sets t)
        have hlt2 := encodeSubset_lt (listSets t)
        omega
      have hinj : ∀ (u v : Fin (K + 2)), g u = g v → u = v := by
        intro u v heqg
        dsimp [g] at heqg
        have hpu := (encodeSubset_pos_iff (listSets u)).mpr (hne_sets u)
        have hpv := (encodeSubset_pos_iff (listSets v)).mpr (hne_sets v)
        have heq_enc : encodeSubset (listSets u) = encodeSubset (listSets v) := by omega
        have heq_sub := (encodeSubset_eq_iff (listSets u) (listSets v)).mp heq_enc
        dsimp [listSets] at heq_sub
        cases hu_le : natLeBool (u.val + 1) K with
        | true =>
          have hu_lt := (natLeBool_eq_true _ _).mp hu_le
          cases hv_le : natLeBool (v.val + 1) K with
          | true =>
            have hv_lt := (natLeBool_eq_true _ _).mp hv_le
            rw [hu_le, hv_le] at heq_sub
            dsimp at heq_sub
            have hord : u.val < v.val ∨ u.val = v.val ∨ v.val < u.val := by omega
            cases hord with
            | inl huv =>
              exact False.elim (S_set_pairwise_distinct A j K hdeg (u.val + 1) (v.val + 1)
                (by omega) (by omega) hv_lt heq_sub)
            | inr hrest =>
              cases hrest with
              | inl heqv => exact finExt heqv
              | inr hvu =>
                exact False.elim (S_set_pairwise_distinct A j K hdeg (v.val + 1) (u.val + 1)
                  (by omega) (by omega) hu_lt (fun (x : Fin n) => (heq_sub x).symm))
          | false =>
            have hv_nle := (natLeBool_eq_false _ _).mp hv_le
            cases hv_eqK : natEqBool v.val K with
            | true =>
              rw [hu_le, hv_le, hv_eqK] at heq_sub
              dsimp at heq_sub
              exact False.elim (hj_not_in_S (u.val + 1) (by omega) hu_lt heq_sub)
            | false =>
              rw [hu_le, hv_le, hv_eqK] at heq_sub
              dsimp at heq_sub
              exact False.elim (hi0_not_in_S (u.val + 1) (by omega) hu_lt heq_sub)
        | false =>
          have hu_nle := (natLeBool_eq_false _ _).mp hu_le
          cases hv_le : natLeBool (v.val + 1) K with
          | true =>
            have hv_lt := (natLeBool_eq_true _ _).mp hv_le
            cases hu_eqK : natEqBool u.val K with
            | true =>
              rw [hu_le, hu_eqK, hv_le] at heq_sub
              dsimp at heq_sub
              exact False.elim (hj_not_in_S (v.val + 1) (by omega) hv_lt (fun (x : Fin n) => (heq_sub x).symm))
            | false =>
              rw [hu_le, hu_eqK, hv_le] at heq_sub
              dsimp at heq_sub
              exact False.elim (hi0_not_in_S (v.val + 1) (by omega) hv_lt (fun (x : Fin n) => (heq_sub x).symm))
          | false =>
            have hv_nle := (natLeBool_eq_false _ _).mp hv_le
            cases hu_eqK : natEqBool u.val K with
            | true =>
              have huK := (natEqBool_eq_true _ _).mp hu_eqK
              cases hv_eqK : natEqBool v.val K with
              | true =>
                have hvK := (natEqBool_eq_true _ _).mp hv_eqK
                exact finExt (by omega)
              | false =>
                rw [hu_le, hu_eqK, hv_le, hv_eqK] at heq_sub
                dsimp at heq_sub
                have hji0 := (heq_sub j).mp rfl
                exact False.elim (hi0j hji0.symm)
            | false =>
              have hu_neK := (natEqBool_eq_false _ _).mp hu_eqK
              cases hv_eqK : natEqBool v.val K with
              | true =>
                rw [hu_le, hu_eqK, hv_le, hv_eqK] at heq_sub
                dsimp at heq_sub
                have hi0j' := (heq_sub i0).mp rfl
                exact False.elim (hi0j hi0j')
              | false =>
                have hv_neK := (natEqBool_eq_false _ _).mp hv_eqK
                have hu_is : u.val = K + 1 := by have := u.isLt; omega
                have hv_is : v.val = K + 1 := by have := v.isLt; omega
                exact finExt (by omega)
      have hcard := injective_fin_lt_le (2 ^ n - 1) (K + 2) g hinj hlt
      omega

/-! ### Complete Resolution for `n = 2` (all `m ≥ 2`): `r(m, 2) = 1`, `R_j(m, 2) = {1}` -/

theorem nonprim_n2_jPrimDegree_eq_one {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' : Nat} (hm : 1 ≤ m')
    (A : Tensor R (m' + 1) 2) (hnp : ¬ PrimitiveMaj A) (j : Fin 2) (k : Nat)
    (hdeg : HasJPrimDegree A j k) : k = 1 := by
  have hle := nonprim_jPrimDegree_le_two_pow_sub_three hm (by omega) A hnp j k hdeg
  have h22 : 2 ^ 2 = 4 := rfl
  rw [h22] at hle
  have hkpos := hdeg.1.1
  omega

def n2Witness {R : Type} [OfNat R 0] [OfNat R 1] (m' : Nat) (j : Fin 2) : Tensor R (m' + 1) 2 :=
  fun (ι : Fin (m' + 1) → Fin 2) =>
    boolInd (allFin m' (fun (t : Fin m') => natEqBool (ι ⟨t.val + 1, by have ht := t.isLt; omega⟩).val j.val))

theorem n2Witness_spec {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' : Nat} (hm : 1 ≤ m') (j : Fin 2) :
    ¬ PrimitiveDef11 (n2Witness (R := R) m' j) ∧
    HasJPrimDegree (n2Witness (R := R) m' j) j 1 := by
  have hpos_iff : ∀ (u : Fin 2) (α : Fin m' → Fin 2),
      (0 : R) < n2Witness (R := R) m' j (headTailCons u α) ↔ ∀ (t : Fin m'), α t = j := by
    intro u α
    dsimp [n2Witness]
    rw [boolInd_pos_iff, allFin_eq_true]
    constructor
    · intro h t
      have ht := (natEqBool_eq_true _ _).mp (h t)
      rw [headTailCons_succ] at ht
      exact finExt ht
    · intro h t
      rw [natEqBool_eq_true, headTailCons_succ]
      exact congrArg Fin.val (h t)
  let j' : Fin 2 := ⟨1 - j.val, by have hj := j.isLt; omega⟩
  have hjj' : j ≠ j' := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [j'] at hv
    omega
  have hempty : ∀ (r : Nat) (u : Fin 2), 1 ≤ r → ¬ S_set (n2Witness (R := R) m' j) r j' u := by
    intro r
    induction r with
    | zero => intro _ hr; omega
    | succ r' ih =>
      intro u _ hu
      cases r' with
      | zero =>
        cases hu with
        | intro α hα =>
          have h1 := (hpos_iff u α).mp hα.2 ⟨0, by omega⟩
          have h2 : α ⟨0, by omega⟩ = j' := hα.1 ⟨0, by omega⟩
          rw [h2] at h1
          exact hjj' h1.symm
      | succ r'' =>
        cases hu with
        | intro α hα => exact ih (α ⟨0, by omega⟩) (by omega) (hα.1 ⟨0, by omega⟩)
  refine ⟨?_, ⟨⟨by omega, fun (u : Fin 2) => ?_⟩, fun (t : Nat) (ht : JPrimitiveAt _ _ t) => ht.1⟩⟩
  · intro hprim
    have hm_prim := (primitiveDef11_iff_primitiveMaj _).mp hprim
    cases hm_prim with
    | intro r hr =>
      have hrpos : 0 < r := hr.1
      have hpos := (majorizationMatrix_tensorPow_pos_iff (n2Witness (R := R) m' j) (r - 1) j j').mp (hr.2 j j')
      have heq : r - 1 + 1 = r := by omega
      rw [heq] at hpos
      exact hempty r j hrpos hpos
  · show (0 : R) < n2Witness m' j (headTailCons u (fun (_ : Fin m') => j))
    exact (hpos_iff u _).mpr (fun (_ : Fin m') => rfl)

/-- Complete characterization of extremal tensors for `r(m, 2) = 1` (all `m ≥ 2`). -/
theorem n2_extremal_iff {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' : Nat} (hm : 1 ≤ m')
    (A : Tensor R (m' + 1) 2) (j : Fin 2) (k : Nat) :
    (¬ PrimitiveMaj A ∧ HasJPrimDegree A j k) ↔
      k = 1 ∧ (∀ (u : Fin 2), (0 : R) < majorizationMatrix A u j) ∧
        majorizationMatrix A j ⟨1 - j.val, by have hj := j.isLt; omega⟩ = (0 : R) := by
  let j' : Fin 2 := ⟨1 - j.val, by have hj := j.isLt; omega⟩
  have hjj' : j ≠ j' := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [j'] at hv
    omega
  have hsplit : ∀ (x : Fin 2), x = j ∨ x = j' := by
    intro x
    have hx := x.isLt
    have hjv := j.isLt
    have hcases : x.val = j.val ∨ x.val = j'.val := by omega
    cases hcases with
    | inl h1 => exact Or.inl (finExt h1)
    | inr h2 => exact Or.inr (finExt h2)
  constructor
  · intro h
    have hk1 := nonprim_n2_jPrimDegree_eq_one hm A h.1 j k h.2
    rw [hk1] at h
    refine ⟨hk1, h.2.1.2, ?_⟩
    cases PosSemiring.zero_or_pos (majorizationMatrix A j j') with
    | inl hz => exact hz
    | inr hp =>
      have hfalse : False := by
        apply h.1
        have hfull1 : ∀ (u : Fin 2), S_set A 1 j u :=
          ((jPrimitiveAt_iff_S_set A j 1).mp h.2.1).2
        have hfull2_j : ∀ (u : Fin 2), S_set A 2 j u :=
          supportPow_full_step A j 1 (by omega) hfull1
        have hj_in_j' : S_set A 1 j' j :=
          (majorizationMatrix_tensorPow_pos_iff A 0 j j').mp hp
        have hfull2_j' : ∀ (u : Fin 2), S_set A 2 j' u := by
          intro u
          have hsub : ∀ (v : Fin 2), v = j → S_set A 1 j' v := by
            intro v hv
            rw [hv]
            exact hj_in_j'
          exact stepSupp_mono A hsub u (hfull1 u)
        refine ⟨2, by omega, fun (u v : Fin 2) => ?_⟩
        refine (majorizationMatrix_tensorPow_pos_iff A 1 u v).mpr ?_
        cases hsplit v with
        | inl hv1 => rw [hv1]; exact hfull2_j u
        | inr hv2 => rw [hv2]; exact hfull2_j' u
      exact False.elim hfalse
  · intro h
    have hk1 := h.1
    have hcol := h.2.1
    have hzero := h.2.2
    have hclosed : ∀ (r : Nat) (u : Fin 2), 1 ≤ r → S_set A r j' u → u = j' := by
      intro r
      induction r with
      | zero => intro _ hr; omega
      | succ r' ih =>
        intro u _ hu
        cases r' with
        | zero =>
          cases hsplit u with
          | inl huj =>
            rw [huj] at hu
            have hp := (majorizationMatrix_tensorPow_pos_iff A 0 j j').mpr hu
            have hp' : (0 : R) < majorizationMatrix A j ⟨1 - j.val, by have hj := j.isLt; omega⟩ := hp
            rw [hzero] at hp'
            exact False.elim (PosSemiring.zero_not_lt hp')
          | inr huj' => exact huj'
        | succ r'' =>
          have hsub : ∀ (v : Fin 2), S_set A (r'' + 1) j' v → v = j' :=
            fun (v : Fin 2) (hv : S_set A (r'' + 1) j' v) => ih v (by omega) hv
          have hs1 : S_set A 1 j' u := stepSupp_mono A hsub u hu
          cases hsplit u with
          | inl huj =>
            rw [huj] at hs1
            have hp := (majorizationMatrix_tensorPow_pos_iff A 0 j j').mpr hs1
            have hp' : (0 : R) < majorizationMatrix A j ⟨1 - j.val, by have hj := j.isLt; omega⟩ := hp
            rw [hzero] at hp'
            exact False.elim (PosSemiring.zero_not_lt hp')
          | inr huj' => exact huj'
    refine ⟨?_, ?_⟩
    · intro hprim
      cases hprim with
      | intro r hr =>
        have hrpos : 0 < r := hr.1
        have hpos := (majorizationMatrix_tensorPow_pos_iff A (r - 1) j j').mp (hr.2 j j')
        have heq : r - 1 + 1 = r := by omega
        rw [heq] at hpos
        exact hjj' (hclosed r j hr.1 hpos)
    · rw [hk1]
      exact ⟨⟨by omega, hcol⟩, fun (t : Nat) (ht : JPrimitiveAt A j t) => ht.1⟩

/-- Resolution of Questions 4.11 & 4.12 for `n = 2` (all `m ≥ 2`):
    `r(m, 2) = 1` and `R_j(m, 2) = {1}` (refuting Propositions 4.6 and 4.8 at `n = 2`). -/
theorem questions411_412_n2 {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' : Nat} (hm : 1 ≤ m') :
    (∀ (A : Tensor R (m' + 1) 2) (j : Fin 2) (k : Nat),
      ¬ PrimitiveDef11 A → HasJPrimDegree A j k → k ≤ 1) ∧
    (∀ (j : Fin 2) (k : Nat),
      (∃ (A : Tensor R (m' + 1) 2), ¬ PrimitiveDef11 A ∧ HasJPrimDegree A j k) ↔ k = 1) := by
  constructor
  · intro A j k hnp hdeg
    have hnp_m : ¬ PrimitiveMaj A := fun (hmaj : PrimitiveMaj A) => hnp ((primitiveDef11_iff_primitiveMaj A).mpr hmaj)
    have hk := nonprim_n2_jPrimDegree_eq_one hm A hnp_m j k hdeg
    omega
  · intro j k
    constructor
    · intro hex
      cases hex with
      | intro A hA =>
        have hnp_m : ¬ PrimitiveMaj A := fun (hmaj : PrimitiveMaj A) => hA.1 ((primitiveDef11_iff_primitiveMaj A).mpr hmaj)
        exact nonprim_n2_jPrimDegree_eq_one hm A hnp_m j k hA.2
    · intro hk1
      rw [hk1]
      exact ⟨n2Witness m' j, n2Witness_spec hm j⟩

/-! ### Complete Resolution for `n = 3` (all `m ≥ 3`): `r(m, 3) = 4`, `R_j(m, 3) = {1, 2, 3, 4}` -/

private theorem fin3_non_singleton_at_most_two_supersets
    (j a b : Fin 3) (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b)
    (Y Z1 Z2 : Subset 3)
    (hne : ∃ (x : Fin 3), Y x)
    (hnj : ¬ (∀ (x : Fin 3), Y x ↔ x = j))
    (hna : ¬ (∀ (x : Fin 3), Y x ↔ x = a))
    (hnb : ¬ (∀ (x : Fin 3), Y x ↔ x = b))
    (hsub1 : ∀ (x : Fin 3), Y x → Z1 x)
    (hsub2 : ∀ (x : Fin 3), Y x → Z2 x)
    (hne1 : ¬ (∀ (x : Fin 3), Y x ↔ Z1 x))
    (hne2 : ¬ (∀ (x : Fin 3), Y x ↔ Z2 x)) :
    ∀ (x : Fin 3), Z1 x ↔ Z2 x := by
  have hsplit3 : ∀ (x : Fin 3), x = j ∨ x = a ∨ x = b := by
    intro x
    have hx := x.isLt
    have hj := j.isLt
    have ha := a.isLt
    have hb := b.isLt
    have hja_v : j.val ≠ a.val := fun (h : j.val = a.val) => hja (finExt h)
    have hjb_v : j.val ≠ b.val := fun (h : j.val = b.val) => hjb (finExt h)
    have hab_v : a.val ≠ b.val := fun (h : a.val = b.val) => hab (finExt h)
    have hcases : x.val = j.val ∨ x.val = a.val ∨ x.val = b.val := by omega
    cases hcases with
    | inl h1 => exact Or.inl (finExt h1)
    | inr h23 =>
      cases h23 with
      | inl h2 => exact Or.inr (Or.inl (finExt h2))
      | inr h3 => exact Or.inr (Or.inr (finExt h3))
  have hat_most_one_miss : ∀ (u v : Fin 3), ¬ Y u → ¬ Y v → u = v := by
    intro u v hnu hnv
    cases Classical.em (u = v) with
    | inl heq => exact heq
    | inr hneuv =>
      have hex_w : ∃ (w : Fin 3), w ≠ u ∧ w ≠ v := by
        cases hsplit3 u with
        | inl huj =>
          cases hsplit3 v with
          | inl hvj => exact False.elim (hneuv (by rw [huj, hvj]))
          | inr hvab =>
            cases hvab with
            | inl hva => exact ⟨b, by rw [huj]; exact hjb.symm, by rw [hva]; exact hab.symm⟩
            | inr hvb => exact ⟨a, by rw [huj]; exact hja.symm, by rw [hvb]; exact hab⟩
        | inr huab =>
          cases huab with
          | inl hua =>
            cases hsplit3 v with
            | inl hvj => exact ⟨b, by rw [hua]; exact hab.symm, by rw [hvj]; exact hjb.symm⟩
            | inr hvab =>
              cases hvab with
              | inl hva => exact False.elim (hneuv (by rw [hua, hva]))
              | inr hvb => exact ⟨j, by rw [hua]; exact hja, by rw [hvb]; exact hjb⟩
          | inr hub =>
            cases hsplit3 v with
            | inl hvj => exact ⟨a, by rw [hub]; exact hab, by rw [hvj]; exact hja.symm⟩
            | inr hvab =>
              cases hvab with
              | inl hva => exact ⟨j, by rw [hub]; exact hjb, by rw [hva]; exact hja⟩
              | inr hvb => exact False.elim (hneuv (by rw [hub, hvb]))
      cases hex_w with
      | intro w hw =>
        have hY_only_w : ∀ (x : Fin 3), Y x → x = w := by
          intro x hYx
          have hnxu : x ≠ u := fun (heq : x = u) => hnu (by rw [← heq]; exact hYx)
          have hnxv : x ≠ v := fun (heq : x = v) => hnv (by rw [← heq]; exact hYx)
          cases hsplit3 x with
          | inl hxj =>
            cases hsplit3 u with
            | inl huj => exact False.elim (hnxu (by rw [hxj, huj]))
            | inr huab =>
              cases huab with
              | inl hua =>
                cases hsplit3 v with
                | inl hvj => exact False.elim (hnxv (by rw [hxj, hvj]))
                | inr hvab =>
                  cases hvab with
                  | inl hva => exact False.elim (hneuv (by rw [hua, hva]))
                  | inr hvb =>
                    cases hsplit3 w with
                    | inl hwj => rw [hxj, hwj]
                    | inr hwab =>
                      cases hwab with
                      | inl hwa => exact False.elim (hw.1 (by rw [hwa, hua]))
                      | inr hwb => exact False.elim (hw.2 (by rw [hwb, hvb]))
              | inr hub =>
                cases hsplit3 v with
                | inl hvj => exact False.elim (hnxv (by rw [hxj, hvj]))
                | inr hvab =>
                  cases hvab with
                  | inl hva =>
                    cases hsplit3 w with
                    | inl hwj => rw [hxj, hwj]
                    | inr hwab =>
                      cases hwab with
                      | inl hwa => exact False.elim (hw.2 (by rw [hwa, hva]))
                      | inr hwb => exact False.elim (hw.1 (by rw [hwb, hub]))
                  | inr hvb => exact False.elim (hneuv (by rw [hub, hvb]))
          | inr hxab =>
            cases hxab with
            | inl hxa =>
              -- If x = a, symmetrically w = a
              cases hsplit3 w with
              | inl hwj =>
                -- u, v must be a, b; contradiction with x = a!
                have hcases_u : u = j ∨ u = b := by
                  cases hsplit3 u with
                  | inl huj => exact Or.inl huj
                  | inr huab => cases huab with | inl hua => exact False.elim (hnxu (by rw [hxa, hua])) | inr hub => exact Or.inr hub
                have hcases_v : v = j ∨ v = b := by
                  cases hsplit3 v with
                  | inl hvj => exact Or.inl hvj
                  | inr hvab => cases hvab with | inl hva => exact False.elim (hnxv (by rw [hxa, hva])) | inr hvb => exact Or.inr hvb
                cases hcases_u with
                | inl huj => exact False.elim (hw.1 (by rw [hwj, huj]))
                | inr hub =>
                  cases hcases_v with
                  | inl hvj => exact False.elim (hw.2 (by rw [hwj, hvj]))
                  | inr hvb => exact False.elim (hneuv (by rw [hub, hvb]))
              | inr hwab =>
                cases hwab with
                | inl hwa => rw [hxa, hwa]
                | inr hwb =>
                  have hcases_u : u = j ∨ u = b := by
                    cases hsplit3 u with
                    | inl huj => exact Or.inl huj
                    | inr huab => cases huab with | inl hua => exact False.elim (hnxu (by rw [hxa, hua])) | inr hub => exact Or.inr hub
                  have hcases_v : v = j ∨ v = b := by
                    cases hsplit3 v with
                    | inl hvj => exact Or.inl hvj
                    | inr hvab => cases hvab with | inl hva => exact False.elim (hnxv (by rw [hxa, hva])) | inr hvb => exact Or.inr hvb
                  cases hcases_u with
                  | inl huj =>
                    cases hcases_v with
                    | inl hvj => exact False.elim (hneuv (by rw [huj, hvj]))
                    | inr hvb => exact False.elim (hw.2 (by rw [hwb, hvb]))
                  | inr hub => exact False.elim (hw.1 (by rw [hwb, hub]))
            | inr hxb =>
              cases hsplit3 w with
              | inl hwj =>
                exact False.elim (by
                  cases hsplit3 u with
                  | inl huj => exact hw.1 (by rw [hwj, huj])
                  | inr huab =>
                    cases huab with
                    | inl hua =>
                      cases hsplit3 v with
                      | inl hvj => exact hw.2 (by rw [hwj, hvj])
                      | inr hvab =>
                        cases hvab with
                        | inl hva => exact hneuv (by rw [hua, hva])
                        | inr hvb => exact hnxv (by rw [hxb, hvb])
                    | inr hub => exact hnxu (by rw [hxb, hub]))
              | inr hwab =>
                cases hwab with
                | inl hwa =>
                  exact False.elim (by
                    cases hsplit3 u with
                    | inl huj =>
                      cases hsplit3 v with
                      | inl hvj => exact hneuv (by rw [huj, hvj])
                      | inr hvab =>
                        cases hvab with
                        | inl hva => exact hw.2 (by rw [hwa, hva])
                        | inr hvb => exact hnxv (by rw [hxb, hvb])
                    | inr huab =>
                      cases huab with
                      | inl hua => exact hw.1 (by rw [hwa, hua])
                      | inr hub => exact hnxu (by rw [hxb, hub]))
                | inr hwb => rw [hxb, hwb]
        cases hne with
        | intro y hy =>
          have hyw : y = w := hY_only_w y hy
          have hYw : Y w := by rw [← hyw]; exact hy
          have hYiff : ∀ (x : Fin 3), Y x ↔ x = w :=
            fun (x : Fin 3) => ⟨hY_only_w x, fun (hxw : x = w) => by rw [hxw]; exact hYw⟩
          cases hsplit3 w with
          | inl hwj => exact False.elim (hnj (fun (x : Fin 3) => by rw [← hwj]; exact hYiff x))
          | inr hwab =>
            cases hwab with
            | inl hwa => exact False.elim (hna (fun (x : Fin 3) => by rw [← hwa]; exact hYiff x))
            | inr hwb => exact False.elim (hnb (fun (x : Fin 3) => by rw [← hwb]; exact hYiff x))
  have hex_miss1 : ∃ (r1 : Fin 3), Z1 r1 ∧ ¬ Y r1 := by
    cases Classical.em (∃ (r1 : Fin 3), Z1 r1 ∧ ¬ Y r1) with
    | inl hex => exact hex
    | inr hnex =>
      apply False.elim
      apply hne1
      intro x
      refine ⟨hsub1 x, fun (hZx : Z1 x) => ?_⟩
      cases Classical.em (Y x) with
      | inl hYx => exact hYx
      | inr hnYx => exact False.elim (hnex ⟨x, hZx, hnYx⟩)
  have hex_miss2 : ∃ (r2 : Fin 3), Z2 r2 ∧ ¬ Y r2 := by
    cases Classical.em (∃ (r2 : Fin 3), Z2 r2 ∧ ¬ Y r2) with
    | inl hex => exact hex
    | inr hnex =>
      apply False.elim
      apply hne2
      intro x
      refine ⟨hsub2 x, fun (hZx : Z2 x) => ?_⟩
      cases Classical.em (Y x) with
      | inl hYx => exact hYx
      | inr hnYx => exact False.elim (hnex ⟨x, hZx, hnYx⟩)
  cases hex_miss1 with
  | intro r1 hr1 =>
    cases hex_miss2 with
    | intro r2 hr2 =>
      have hr12 : r1 = r2 := hat_most_one_miss r1 r2 hr1.2 hr2.2
      have hZ1_all : ∀ (x : Fin 3), Z1 x := by
        intro x
        cases Classical.em (Y x) with
        | inl hYx => exact hsub1 x hYx
        | inr hnYx =>
          have hxr1 : x = r1 := hat_most_one_miss x r1 hnYx hr1.2
          rw [hxr1]
          exact hr1.1
      have hZ2_all : ∀ (x : Fin 3), Z2 x := by
        intro x
        cases Classical.em (Y x) with
        | inl hYx => exact hsub2 x hYx
        | inr hnYx =>
          have hxr2 : x = r2 := hat_most_one_miss x r2 hnYx hr2.2
          rw [hxr2]
          exact hr2.1
      intro x
      exact ⟨fun _ => hZ2_all x, fun _ => hZ1_all x⟩

private def code3Bool (b1 b2 b3 : Bool) : Nat :=
  match b1, b2, b3 with
  | false, false, true => 0
  | true, false, true => 1
  | false, true, true => 2
  | true, true, false => 3
  | _, _, _ => 4

private def decode3Bool : Nat → Bool × Bool × Bool
  | 0 => (false, false, true)
  | 1 => (true, false, true)
  | 2 => (false, true, true)
  | _ => (true, true, false)

private theorem decode3Bool_code3Bool (b1 b2 b3 : Bool) (h : code3Bool b1 b2 b3 < 4) :
    decode3Bool (code3Bool b1 b2 b3) = (b1, b2, b3) := by
  cases b1 <;> cases b2 <;> cases b3 <;>
    first | rfl | exact False.elim (by dsimp [code3Bool] at h; omega)

private theorem code3Bool_inj {a1 a2 a3 b1 b2 b3 : Bool}
    (ha : code3Bool a1 a2 a3 < 4) (hb : code3Bool b1 b2 b3 < 4)
    (heq : code3Bool a1 a2 a3 = code3Bool b1 b2 b3) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have hd : decode3Bool (code3Bool a1 a2 a3) = decode3Bool (code3Bool b1 b2 b3) :=
    congrArg decode3Bool heq
  rw [decode3Bool_code3Bool a1 a2 a3 ha, decode3Bool_code3Bool b1 b2 b3 hb] at hd
  exact ⟨congrArg Prod.fst hd, congrArg (fun (p : Bool × Bool × Bool) => p.2.1) hd,
         congrArg (fun (p : Bool × Bool × Bool) => p.2.2) hd⟩

private theorem code3Bool_eq_zero {a1 a2 a3 : Bool} (h : code3Bool a1 a2 a3 = 0) :
    a1 = false ∧ a2 = false ∧ a3 = true :=
  code3Bool_inj (by rw [h]; omega) (by dsimp [code3Bool]; omega) h

private theorem code3Bool_eq_one {a1 a2 a3 : Bool} (h : code3Bool a1 a2 a3 = 1) :
    a1 = true ∧ a2 = false ∧ a3 = true :=
  code3Bool_inj (by rw [h]; omega) (by dsimp [code3Bool]; omega) h

private theorem code3Bool_eq_two {a1 a2 a3 : Bool} (h : code3Bool a1 a2 a3 = 2) :
    a1 = false ∧ a2 = true ∧ a3 = true :=
  code3Bool_inj (by rw [h]; omega) (by dsimp [code3Bool]; omega) h

/-- Upper bound `r(m, 3) ≤ 4` for ALL `m ≥ 2`. -/
theorem nonprim_n3_jPrimDegree_le_four {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' : Nat} (hm : 1 ≤ m')
    (A : Tensor R (m' + 1) 3) (hnp : ¬ PrimitiveMaj A) (j : Fin 3) (K : Nat)
    (hdeg : HasJPrimDegree A j K) : K ≤ 4 := by
  have hle5 := nonprim_jPrimDegree_le_two_pow_sub_three hm (by omega) A hnp j K hdeg
  have h23 : 2 ^ 3 = 8 := rfl
  rw [h23] at hle5
  cases Classical.em (K ≤ 4) with
  | inl hle4 => exact hle4
  | inr hnle4 =>
    have hK5 : K = 5 := by omega
    rw [hK5] at hdeg
    have hKs := (jPrimitiveAt_iff_S_set A j 5).mp hdeg.1
    have hnot_all : ¬ (∀ (i : Fin 3), JPrimitive A i) :=
      fun hall => hnp ((primitiveMaj_iff_forall_jPrimitive A).mpr hall)
    have hex_a : ∃ (a : Fin 3), ¬ JPrimitive A a := by
      cases Classical.em (∃ (a : Fin 3), ¬ JPrimitive A a) with
      | inl hex => exact hex
      | inr hnex =>
        apply False.elim
        apply hnot_all
        intro i
        cases Classical.em (JPrimitive A i) with
        | inl hi => exact hi
        | inr hni => exact False.elim (hnex ⟨i, hni⟩)
    cases hex_a with
    | intro a ha =>
      have hja : j ≠ a := by
        intro heq
        rw [← heq] at ha
        exact ha ⟨5, hdeg.1⟩
      let b : Fin 3 := ⟨3 - j.val - a.val, by have hj := j.isLt; have ha' := a.isLt; omega⟩
      have hjb : j ≠ b := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp [b] at hv
        have hja_v : j.val ≠ a.val := fun (h : j.val = a.val) => hja (finExt h)
        omega
      have hab : a ≠ b := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp [b] at hv
        have hja_v : j.val ≠ a.val := fun (h : j.val = a.val) => hja (finExt h)
        omega
      have hsplit3 : ∀ (x : Fin 3), x = j ∨ x = a ∨ x = b := by
        intro x
        have hx := x.isLt
        have hj := j.isLt
        have ha' := a.isLt
        have hb' := b.isLt
        have hja_v : j.val ≠ a.val := fun (h : j.val = a.val) => hja (finExt h)
        have hjb_v : j.val ≠ b.val := fun (h : j.val = b.val) => hjb (finExt h)
        have hab_v : a.val ≠ b.val := fun (h : a.val = b.val) => hab (finExt h)
        have hcases : x.val = j.val ∨ x.val = a.val ∨ x.val = b.val := by omega
        cases hcases with
        | inl h1 => exact Or.inl (finExt h1)
        | inr h23 =>
          cases h23 with
          | inl h2 => exact Or.inr (Or.inl (finExt h2))
          | inr h3 => exact Or.inr (Or.inr (finExt h3))
      -- Helper: no S_t (1 ≤ t ≤ 4) equals {j}, {a}, empty, or Fin 3
      have hS_no_j : ∀ (t : Fin 4), ¬ (∀ (x : Fin 3), S_set A (t.val + 1) j x ↔ x = j) := by
        intro t heq
        have hshift := supportPow_shift A 0 (t.val + 1) j j (fun (y : Fin 3) => (heq y).symm) 1
        exact S_set_pairwise_distinct A j 5 hdeg 1 (t.val + 2) (by omega) (by omega) (by have ht := t.isLt; omega) hshift
      have hS_no_a : ∀ (t : Fin 4), ¬ (∀ (x : Fin 3), S_set A (t.val + 1) j x ↔ x = a) := by
        intro t heq
        have hshift := supportPow_shift A 0 (t.val + 1) a j (fun (y : Fin 3) => (heq y).symm) (5 - (t.val + 1))
        have hfull_a : ∀ (x : Fin 3), S_set A (5 - (t.val + 1)) a x := by
          intro x
          have h1 := (hshift x).mpr
          have hsum : t.val + 1 + (5 - (t.val + 1)) = 5 := by have ht := t.isLt; omega
          have hz : 0 + (5 - (t.val + 1)) = 5 - (t.val + 1) := by omega
          rw [hz, hsum] at h1
          exact h1 (hKs.2 x)
        exact ha ⟨5 - (t.val + 1), (jPrimitiveAt_iff_S_set A a _).mpr ⟨by have ht := t.isLt; omega, hfull_a⟩⟩
      have hS_ne_full : ∀ (t : Fin 4), ¬ (∀ (x : Fin 3), S_set A (t.val + 1) j x) := by
        intro t hfull
        have hmin := hdeg.2 (t.val + 1) ((jPrimitiveAt_iff_S_set A j _).mpr ⟨by omega, hfull⟩)
        have ht := t.isLt
        omega
      have hS_ne_empty : ∀ (t : Fin 4), ∃ (x : Fin 3), S_set A (t.val + 1) j x := by
        intro t
        exact supportPow_nonempty A hm (by omega) j 5 hKs.2 (t.val + 1) (by have ht := t.isLt; omega)
      -- Classify each S_{t+1} into {0:{b}, 1:{j,b}, 2:{a,b}, 3:{j,a}}
      let codeOf : Fin 4 → Nat := fun (t : Fin 4) =>
        let T := S_set A (t.val + 1) j
        code3Bool (propToBool (T j)) (propToBool (T a)) (propToBool (T b))
      have hcode_lt4 : ∀ (t : Fin 4), codeOf t < 4 := by
        intro t
        dsimp [codeOf, code3Bool]
        let T := S_set A (t.val + 1) j
        cases hTj : propToBool (T j) with
        | false =>
          cases hTa : propToBool (T a) with
          | false =>
            cases hTb : propToBool (T b) with
            | false =>
              have hfalse : False := by
                cases hS_ne_empty t with
                | intro x hx =>
                  cases hsplit3 x with
                  | inl hxj => rw [hxj] at hx; have ht' := (propToBool_iff (T j)).mpr hx; rw [hTj] at ht'; exact Bool.noConfusion ht'
                  | inr hxab =>
                    cases hxab with
                    | inl hxa => rw [hxa] at hx; have ht' := (propToBool_iff (T a)).mpr hx; rw [hTa] at ht'; exact Bool.noConfusion ht'
                    | inr hxb => rw [hxb] at hx; have ht' := (propToBool_iff (T b)).mpr hx; rw [hTb] at ht'; exact Bool.noConfusion ht'
              exact False.elim hfalse
            | true => dsimp; omega
          | true =>
            cases hTb : propToBool (T b) with
            | false =>
              have hfalse : False := by
                apply hS_no_a t
                intro x
                constructor
                · intro hx
                  cases hsplit3 x with
                  | inl hxj => rw [hxj] at hx; have hf := (propToBool_iff (T j)).mpr hx; rw [hTj] at hf; exact False.elim (Bool.noConfusion hf)
                  | inr hxab =>
                    cases hxab with
                    | inl hxa => exact hxa
                    | inr hxb => rw [hxb] at hx; have hf := (propToBool_iff (T b)).mpr hx; rw [hTb] at hf; exact False.elim (Bool.noConfusion hf)
                · intro hxa
                  rw [hxa]
                  exact (propToBool_iff (T a)).mp hTa
              exact False.elim hfalse
            | true => dsimp; omega
        | true =>
          cases hTa : propToBool (T a) with
          | false =>
            cases hTb : propToBool (T b) with
            | false =>
              have hfalse : False := by
                apply hS_no_j t
                intro x
                constructor
                · intro hx
                  cases hsplit3 x with
                  | inl hxj => exact hxj
                  | inr hxab =>
                    cases hxab with
                    | inl hxa => rw [hxa] at hx; have hf := (propToBool_iff (T a)).mpr hx; rw [hTa] at hf; exact False.elim (Bool.noConfusion hf)
                    | inr hxb => rw [hxb] at hx; have hf := (propToBool_iff (T b)).mpr hx; rw [hTb] at hf; exact False.elim (Bool.noConfusion hf)
                · intro hxj
                  rw [hxj]
                  exact (propToBool_iff (T j)).mp hTj
              exact False.elim hfalse
            | true => dsimp; omega
          | true =>
            cases hTb : propToBool (T b) with
            | false => dsimp; omega
            | true =>
              have hfalse : False := by
                apply hS_ne_full t
                intro x
                cases hsplit3 x with
                | inl hxj => rw [hxj]; exact (propToBool_iff (T j)).mp hTj
                | inr hxab =>
                  cases hxab with
                  | inl hxa => rw [hxa]; exact (propToBool_iff (T a)).mp hTa
                  | inr hxb => rw [hxb]; exact (propToBool_iff (T b)).mp hTb
              exact False.elim hfalse
      have hcode_inj : ∀ (u v : Fin 4), codeOf u = codeOf v → u = v := by
        intro u v heqc
        have hlt_u := hcode_lt4 u
        have hlt_v := hcode_lt4 v
        -- Both u and v have same (Tj, Ta, Tb)
        have heq_sub : ∀ (x : Fin 3), S_set A (u.val + 1) j x ↔ S_set A (v.val + 1) j x := by
          have hbool : propToBool (S_set A (u.val + 1) j j) = propToBool (S_set A (v.val + 1) j j) ∧
                       propToBool (S_set A (u.val + 1) j a) = propToBool (S_set A (v.val + 1) j a) ∧
                       propToBool (S_set A (u.val + 1) j b) = propToBool (S_set A (v.val + 1) j b) :=
            code3Bool_inj hlt_u hlt_v heqc
          intro x
          cases hsplit3 x with
          | inl hxj =>
            rw [hxj, ← propToBool_iff (S_set A (u.val + 1) j j),
                ← propToBool_iff (S_set A (v.val + 1) j j), hbool.1]
            try exact Iff.rfl
          | inr hxab =>
            cases hxab with
            | inl hxa =>
              rw [hxa, ← propToBool_iff (S_set A (u.val + 1) j a),
                  ← propToBool_iff (S_set A (v.val + 1) j a), hbool.2.1]
              try exact Iff.rfl
            | inr hxb =>
              rw [hxb, ← propToBool_iff (S_set A (u.val + 1) j b),
                  ← propToBool_iff (S_set A (v.val + 1) j b), hbool.2.2]
              try exact Iff.rfl
        have hord : u.val < v.val ∨ u.val = v.val ∨ v.val < u.val := by omega
        cases hord with
        | inl huv =>
          exact False.elim (S_set_pairwise_distinct A j 5 hdeg (u.val + 1) (v.val + 1)
            (by omega) (by omega) (by have hv' := v.isLt; omega) heq_sub)
        | inr hrest =>
          cases hrest with
          | inl heqv => exact finExt heqv
          | inr hvu =>
            exact False.elim (S_set_pairwise_distinct A j 5 hdeg (v.val + 1) (u.val + 1)
              (by omega) (by omega) (by have hu' := u.isLt; omega) (fun (x : Fin 3) => (heq_sub x).symm))
      -- Helper: every target c ∈ {0, 1, 2} must be hit by codeOf, otherwise map Fin 4 → < 3
      have hhit : ∀ (c : Nat), c < 3 → ∃ (t : Fin 4), codeOf t = c := by
        intro c hc
        cases Classical.em (∃ (t : Fin 4), codeOf t = c) with
        | inl hex => exact hex
        | inr hnex =>
          let remap : Fin 4 → Nat := fun (t : Fin 4) =>
            match natLeBool (c + 1) (codeOf t) with
            | true => codeOf t - 1
            | false => codeOf t
          have hcard := injective_fin_lt_le 3 4 remap
            (fun (u v : Fin 4) (heqr : remap u = remap v) => by
              dsimp [remap] at heqr
              have hnu : codeOf u ≠ c := fun (h : codeOf u = c) => hnex ⟨u, h⟩
              have hnv : codeOf v ≠ c := fun (h : codeOf v = c) => hnex ⟨v, h⟩
              cases hcu : natLeBool (c + 1) (codeOf u) with
              | true =>
                have hleu := (natLeBool_eq_true _ _).mp hcu
                cases hcv : natLeBool (c + 1) (codeOf v) with
                | true =>
                  have hlev := (natLeBool_eq_true _ _).mp hcv
                  rw [hcu, hcv] at heqr
                  dsimp at heqr
                  exact hcode_inj u v (by omega)
                | false =>
                  have hnlev := (natLeBool_eq_false _ _).mp hcv
                  rw [hcu, hcv] at heqr
                  dsimp at heqr
                  omega
              | false =>
                have hnleu := (natLeBool_eq_false _ _).mp hcu
                cases hcv : natLeBool (c + 1) (codeOf v) with
                | true =>
                  have hlev := (natLeBool_eq_true _ _).mp hcv
                  rw [hcu, hcv] at heqr
                  dsimp at heqr
                  omega
                | false =>
                  rw [hcu, hcv] at heqr
                  dsimp at heqr
                  exact hcode_inj u v heqr)
            (fun (t : Fin 4) => by
              dsimp [remap]
              have hlt := hcode_lt4 t
              cases hct : natLeBool (c + 1) (codeOf t) with
              | true =>
                have hle := (natLeBool_eq_true _ _).mp hct
                dsimp
                omega
              | false =>
                have hnle := (natLeBool_eq_false _ _).mp hct
                have hne : codeOf t ≠ c := fun (h : codeOf t = c) => hnex ⟨t, h⟩
                dsimp
                omega)
          omega
      cases hhit 0 (by omega) with
      | intro t1 ht1 =>
        cases hhit 1 (by omega) with
        | intro t2 ht2 =>
          cases hhit 2 (by omega) with
          | intro t3 ht3 =>
            have hT1_b : ∀ (x : Fin 3), S_set A (t1.val + 1) j x ↔ x = b := by
              have hd := code3Bool_eq_zero ht1
              have hj1 := hd.1
              have ha1 := hd.2.1
              have hb1 := hd.2.2
              intro x
              constructor
              · intro hx
                cases hsplit3 x with
                | inl hxj => rw [hxj] at hx; have hf := (propToBool_iff _).mpr hx; rw [hj1] at hf; exact False.elim (Bool.noConfusion hf)
                | inr hxab =>
                  cases hxab with
                  | inl hxa => rw [hxa] at hx; have hf := (propToBool_iff _).mpr hx; rw [ha1] at hf; exact False.elim (Bool.noConfusion hf)
                  | inr hxb => exact hxb
              · intro hxb
                rw [hxb]
                exact (propToBool_iff _).mp hb1
            have hT2_jb : ∀ (x : Fin 3), S_set A (t2.val + 1) j x ↔ (x = j ∨ x = b) := by
              have hd := code3Bool_eq_one ht2
              have hj2 := hd.1
              have ha2 := hd.2.1
              have hb2 := hd.2.2
              intro x
              constructor
              · intro hx
                cases hsplit3 x with
                | inl hxj => exact Or.inl hxj
                | inr hxab =>
                  cases hxab with
                  | inl hxa => rw [hxa] at hx; have hf := (propToBool_iff _).mpr hx; rw [ha2] at hf; exact False.elim (Bool.noConfusion hf)
                  | inr hxb => exact Or.inr hxb
              · intro hxjb
                cases hxjb with
                | inl hxj => rw [hxj]; exact (propToBool_iff _).mp hj2
                | inr hxb => rw [hxb]; exact (propToBool_iff _).mp hb2
            have hT3_ab : ∀ (x : Fin 3), S_set A (t3.val + 1) j x ↔ (x = a ∨ x = b) := by
              have hd := code3Bool_eq_two ht3
              have hj3 := hd.1
              have ha3 := hd.2.1
              have hb3 := hd.2.2
              intro x
              constructor
              · intro hx
                cases hsplit3 x with
                | inl hxj => rw [hxj] at hx; have hf := (propToBool_iff _).mpr hx; rw [hj3] at hf; exact False.elim (Bool.noConfusion hf)
                | inr hxab => exact hxab
              · intro hxab
                cases hxab with
                | inl hxa => rw [hxa]; exact (propToBool_iff _).mp ha3
                | inr hxb => rw [hxb]; exact (propToBool_iff _).mp hb3
            let Y := S_set A (t1.val + 2) j
            let Z1 := S_set A (t2.val + 2) j
            let Z2 := S_set A (t3.val + 2) j
            have ht12 : t1 ≠ t2 := fun (heq : t1 = t2) => by rw [heq, ht2] at ht1; omega
            have ht13 : t1 ≠ t3 := fun (heq : t1 = t3) => by rw [heq, ht3] at ht1; omega
            have ht23 : t2 ≠ t3 := fun (heq : t2 = t3) => by rw [heq, ht3] at ht2; omega
            have hsub1 : ∀ (x : Fin 3), Y x → Z1 x :=
              stepSupp_mono A (fun (x : Fin 3) (hx : S_set A (t1.val + 1) j x) =>
                (hT2_jb x).mpr (Or.inr ((hT1_b x).mp hx)))
            have hsub2 : ∀ (x : Fin 3), Y x → Z2 x :=
              stepSupp_mono A (fun (x : Fin 3) (hx : S_set A (t1.val + 1) j x) =>
                (hT3_ab x).mpr (Or.inr ((hT1_b x).mp hx)))
            have hY_ne : ∃ (x : Fin 3), Y x :=
              supportPow_nonempty A hm (by omega) j 5 hKs.2 (t1.val + 2) (by have := t1.isLt; omega)
            have hY_not_j : ¬ (∀ (x : Fin 3), Y x ↔ x = j) := by
              cases Classical.em (t1.val + 2 = 5) with
              | inl h5 =>
                intro heq
                have ha_eq := (heq a).mp (by dsimp [Y]; rw [h5]; exact hKs.2 a)
                exact hja ha_eq.symm
              | inr hn5 =>
                exact hS_no_j ⟨t1.val + 1, by have := t1.isLt; omega⟩
            have hY_not_a : ¬ (∀ (x : Fin 3), Y x ↔ x = a) := by
              cases Classical.em (t1.val + 2 = 5) with
              | inl h5 =>
                intro heq
                have hj_eq := (heq j).mp (by dsimp [Y]; rw [h5]; exact hKs.2 j)
                exact hja hj_eq
              | inr hn5 =>
                exact hS_no_a ⟨t1.val + 1, by have := t1.isLt; omega⟩
            have hY_not_b : ¬ (∀ (x : Fin 3), Y x ↔ x = b) := by
              intro heq
              have hsame : ∀ (x : Fin 3), S_set A (t1.val + 1) j x ↔ S_set A (t1.val + 2) j x :=
                fun (x : Fin 3) => Iff.trans (hT1_b x) (heq x).symm
              exact S_set_pairwise_distinct A j 5 hdeg (t1.val + 1) (t1.val + 2)
                (by omega) (by omega) (by have := t1.isLt; omega) hsame
            have hne1 : ¬ (∀ (x : Fin 3), Y x ↔ Z1 x) := by
              intro heq
              have hord : t1.val < t2.val ∨ t2.val < t1.val := by
                have hne_v : t1.val ≠ t2.val := fun (h : t1.val = t2.val) => ht12 (finExt h)
                omega
              cases hord with
              | inl h12 =>
                exact S_set_pairwise_distinct A j 5 hdeg (t1.val + 2) (t2.val + 2)
                  (by omega) (by omega) (by have := t2.isLt; omega) heq
              | inr h21 =>
                exact S_set_pairwise_distinct A j 5 hdeg (t2.val + 2) (t1.val + 2)
                  (by omega) (by omega) (by have := t1.isLt; omega) (fun (x : Fin 3) => (heq x).symm)
            have hne2 : ¬ (∀ (x : Fin 3), Y x ↔ Z2 x) := by
              intro heq
              have hord : t1.val < t3.val ∨ t3.val < t1.val := by
                have hne_v : t1.val ≠ t3.val := fun (h : t1.val = t3.val) => ht13 (finExt h)
                omega
              cases hord with
              | inl h13 =>
                exact S_set_pairwise_distinct A j 5 hdeg (t1.val + 2) (t3.val + 2)
                  (by omega) (by omega) (by have := t3.isLt; omega) heq
              | inr h31 =>
                exact S_set_pairwise_distinct A j 5 hdeg (t3.val + 2) (t1.val + 2)
                  (by omega) (by omega) (by have := t1.isLt; omega) (fun (x : Fin 3) => (heq x).symm)
            have hZ12 := fin3_non_singleton_at_most_two_supersets j a b hja hjb hab
              Y Z1 Z2 hY_ne hY_not_j hY_not_a hY_not_b hsub1 hsub2 hne1 hne2
            have hord : t2.val < t3.val ∨ t3.val < t2.val := by
              have hne_v : t2.val ≠ t3.val := fun (h : t2.val = t3.val) => ht23 (finExt h)
              omega
            cases hord with
            | inl h23 =>
              exact False.elim (S_set_pairwise_distinct A j 5 hdeg (t2.val + 2) (t3.val + 2)
                (by omega) (by omega) (by have := t3.isLt; omega) hZ12)
            | inr h32 =>
              exact False.elim (S_set_pairwise_distinct A j 5 hdeg (t3.val + 2) (t2.val + 2)
                (by omega) (by omega) (by have := t2.isLt; omega) (fun (x : Fin 3) => (hZ12 x).symm))

/-! ### Explicit Sharpness Witnesses for `n = 3, m ≥ 3, k ∈ {1, 2, 3, 4}` -/

private def nextMod3 (x : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨2, by omega⟩
  | _ => ⟨0, by omega⟩

private theorem nextMod3_0 : nextMod3 ⟨0, by omega⟩ = ⟨1, by omega⟩ := rfl
private theorem nextMod3_1 : nextMod3 ⟨1, by omega⟩ = ⟨2, by omega⟩ := rfl
private theorem nextMod3_2 : nextMod3 ⟨2, by omega⟩ = ⟨0, by omega⟩ := rfl

private theorem nextMod3_spec (j : Fin 3) :
    let a := nextMod3 j
    let b := nextMod3 a
    j ≠ a ∧ j ≠ b ∧ a ≠ b ∧ (∀ (x : Fin 3), x = j ∨ x = a ∨ x = b) := by
  have hjv := j.isLt
  have hcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  cases hcases with
  | inl h0 =>
    have hj : j = ⟨0, by omega⟩ := finExt h0
    have ha : nextMod3 j = ⟨1, by omega⟩ := by rw [hj]; exact nextMod3_0
    have hb : nextMod3 (nextMod3 j) = ⟨2, by omega⟩ := by rw [ha]; exact nextMod3_1
    dsimp
    rw [hb, ha, hj]
    refine ⟨fun (h : (⟨0, by omega⟩ : Fin 3) = ⟨1, by omega⟩) => by have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega,
            fun (h : (⟨0, by omega⟩ : Fin 3) = ⟨2, by omega⟩) => by have hv : (0 : Nat) = 2 := congrArg Fin.val h; omega,
            fun (h : (⟨1, by omega⟩ : Fin 3) = ⟨2, by omega⟩) => by have hv : (1 : Nat) = 2 := congrArg Fin.val h; omega,
            fun (x : Fin 3) => ?_⟩
    have hx := x.isLt
    have hxs : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
    cases hxs with
    | inl hx0 => exact Or.inl (finExt hx0)
    | inr hx12 => cases hx12 with | inl hx1 => exact Or.inr (Or.inl (finExt hx1)) | inr hx2 => exact Or.inr (Or.inr (finExt hx2))
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      have hj : j = ⟨1, by omega⟩ := finExt h1
      have ha : nextMod3 j = ⟨2, by omega⟩ := by rw [hj]; exact nextMod3_1
      have hb : nextMod3 (nextMod3 j) = ⟨0, by omega⟩ := by rw [ha]; exact nextMod3_2
      dsimp
      rw [hb, ha, hj]
      refine ⟨fun (h : (⟨1, by omega⟩ : Fin 3) = ⟨2, by omega⟩) => by have hv : (1 : Nat) = 2 := congrArg Fin.val h; omega,
              fun (h : (⟨1, by omega⟩ : Fin 3) = ⟨0, by omega⟩) => by have hv : (1 : Nat) = 0 := congrArg Fin.val h; omega,
              fun (h : (⟨2, by omega⟩ : Fin 3) = ⟨0, by omega⟩) => by have hv : (2 : Nat) = 0 := congrArg Fin.val h; omega,
              fun (x : Fin 3) => ?_⟩
      have hx := x.isLt
      have hxs : x.val = 1 ∨ x.val = 2 ∨ x.val = 0 := by omega
      cases hxs with
      | inl hx1 => exact Or.inl (finExt hx1)
      | inr hx20 => cases hx20 with | inl hx2 => exact Or.inr (Or.inl (finExt hx2)) | inr hx0 => exact Or.inr (Or.inr (finExt hx0))
    | inr h2 =>
      have hj : j = ⟨2, by omega⟩ := finExt h2
      have ha : nextMod3 j = ⟨0, by omega⟩ := by rw [hj]; exact nextMod3_2
      have hb : nextMod3 (nextMod3 j) = ⟨1, by omega⟩ := by rw [ha]; exact nextMod3_0
      dsimp
      rw [hb, ha, hj]
      refine ⟨fun (h : (⟨2, by omega⟩ : Fin 3) = ⟨0, by omega⟩) => by have hv : (2 : Nat) = 0 := congrArg Fin.val h; omega,
              fun (h : (⟨2, by omega⟩ : Fin 3) = ⟨1, by omega⟩) => by have hv : (2 : Nat) = 1 := congrArg Fin.val h; omega,
              fun (h : (⟨0, by omega⟩ : Fin 3) = ⟨1, by omega⟩) => by have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega,
              fun (x : Fin 3) => ?_⟩
      have hx := x.isLt
      have hxs : x.val = 2 ∨ x.val = 0 ∨ x.val = 1 := by omega
      cases hxs with
      | inl hx2 => exact Or.inl (finExt hx2)
      | inr hx01 => cases hx01 with | inl hx0 => exact Or.inr (Or.inl (finExt hx0)) | inr hx1 => exact Or.inr (Or.inr (finExt hx1))

def n3WitnessCond (m' : Nat) (_hm : 2 ≤ m') (j : Fin 3) (k : Nat) (ι : Fin (m' + 1) → Fin 3) : Bool :=
  let a := nextMod3 j
  let b := nextMod3 a
  let allTail := fun (v : Fin 3) =>
    allFin m' (fun (t : Fin m') => natEqBool (ι ⟨t.val + 1, by have ht := t.isLt; omega⟩).val v.val)
  match k with
  | 1 => allTail j
  | 2 => (natEqBool (ι ⟨0, by omega⟩).val b.val && allTail j) || allTail b
  | 3 => ((natEqBool (ι ⟨0, by omega⟩).val a.val || natEqBool (ι ⟨0, by omega⟩).val b.val) && allTail j) ||
         ((natEqBool (ι ⟨0, by omega⟩).val j.val || natEqBool (ι ⟨0, by omega⟩).val b.val) && allTail b)
  | _ => (natEqBool (ι ⟨0, by omega⟩).val b.val && allTail j) ||
         ((natEqBool (ι ⟨0, by omega⟩).val j.val || natEqBool (ι ⟨0, by omega⟩).val a.val) && allTail b) ||
         (natEqBool (ι ⟨0, by omega⟩).val j.val && natEqBool (ι ⟨1, by omega⟩).val j.val &&
           allFin (m' - 1) (fun (s : Fin (m' - 1)) =>
             natEqBool (ι ⟨s.val + 2, by have hs := s.isLt; omega⟩).val a.val))

def n3Witness {R : Type} [OfNat R 0] [OfNat R 1] (m' : Nat) (hm : 2 ≤ m') (j : Fin 3) (k : Nat) :
    Tensor R (m' + 1) 3 :=
  fun (ι : Fin (m' + 1) → Fin 3) => boolInd (n3WitnessCond m' hm j k ι)

private theorem allTail_pos_iff (m' : Nat) (u v : Fin 3) (α : Fin m' → Fin 3) :
    allFin m' (fun (t : Fin m') => natEqBool ((headTailCons u α) ⟨t.val + 1, by have ht := t.isLt; omega⟩).val v.val) = true ↔
      ∀ (t : Fin m'), α t = v := by
  rw [allFin_eq_true]
  constructor
  · intro h t
    have ht := (natEqBool_eq_true _ _).mp (h t)
    rw [headTailCons_succ] at ht
    exact finExt ht
  · intro h t
    rw [natEqBool_eq_true, headTailCons_succ]
    exact congrArg Fin.val (h t)

private theorem n3Witness_not_a_prim {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' : Nat} (hm : 2 ≤ m') (j : Fin 3) (k : Nat)
    (hdead : ∀ (u : Fin 3) (α : Fin m' → Fin 3),
      (0 : R) < n3Witness m' hm j k (headTailCons u α) → ¬ (∀ (t : Fin m'), α t = nextMod3 j)) :
    ¬ PrimitiveDef11 (n3Witness (R := R) m' hm j k) := by
  let a := nextMod3 j
  have hempty : ∀ (r : Nat) (u : Fin 3), 1 ≤ r → ¬ S_set (n3Witness (R := R) m' hm j k) r a u := by
    intro r
    induction r with
    | zero => intro _ hr; omega
    | succ r' ih =>
      intro u _ hu
      cases r' with
      | zero =>
        cases hu with
        | intro α hα => exact hdead u α hα.2 hα.1
      | succ r'' =>
        cases hu with
        | intro α hα => exact ih (α ⟨0, by omega⟩) (by omega) (hα.1 ⟨0, by omega⟩)
  intro hprim
  have hmaj := (primitiveDef11_iff_primitiveMaj _).mp hprim
  cases hmaj with
  | intro r hr =>
    have hrpos : 0 < r := hr.1
    have hpos := (majorizationMatrix_tensorPow_pos_iff (n3Witness (R := R) m' hm j k) (r - 1) j a).mp (hr.2 j a)
    have heq : r - 1 + 1 = r := by omega
    rw [heq] at hpos
    exact hempty r j hrpos hpos

theorem n3Witness_spec {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' : Nat} (hm : 2 ≤ m') (j : Fin 3)
    (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ¬ PrimitiveDef11 (n3Witness (R := R) m' hm j k) ∧
    HasJPrimDegree (n3Witness (R := R) m' hm j k) j k := by
  let a := nextMod3 j
  let b := nextMod3 a
  have hspec := nextMod3_spec j
  have hja : j ≠ a := hspec.1
  have hjb : j ≠ b := hspec.2.1
  have hab : a ≠ b := hspec.2.2.1
  have hkcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  cases hkcases with
  | inl hk_1 =>
    rw [hk_1]
    have hpos_iff : ∀ (u : Fin 3) (α : Fin m' → Fin 3),
        (0 : R) < n3Witness (R := R) m' hm j 1 (headTailCons u α) ↔ ∀ (t : Fin m'), α t = j := by
      intro u α
      dsimp [n3Witness]
      rw [boolInd_pos_iff]
      dsimp [n3WitnessCond]
      exact allTail_pos_iff m' u j α
    refine ⟨n3Witness_not_a_prim (R := R) hm j 1 (fun (u : Fin 3) (α : Fin m' → Fin 3)
      (hp : (0 : R) < n3Witness (R := R) m' hm j 1 (headTailCons u α))
      (ha : ∀ (t : Fin m'), α t = a) => hja (((hpos_iff u α).mp hp ⟨0, by omega⟩).symm.trans (ha ⟨0, by omega⟩))),
      ⟨⟨by omega, fun u => (hpos_iff u _).mpr (fun _ => rfl)⟩, fun t ht => ht.1⟩⟩
  | inr hk234 =>
    cases hk234 with
    | inl hk_2 =>
      rw [hk_2]
      have hpos_iff : ∀ (u : Fin 3) (α : Fin m' → Fin 3),
          (0 : R) < n3Witness (R := R) m' hm j 2 (headTailCons u α) ↔
            (u = b ∧ ∀ (t : Fin m'), α t = j) ∨ (∀ (t : Fin m'), α t = b) := by
        intro u α
        dsimp [n3Witness]
        rw [boolInd_pos_iff]
        dsimp [n3WitnessCond]
        simp only [bool_or_eq_true, bool_and_eq_true, allTail_pos_iff]
        simp only [natEqBool_eq_true, headTailCons_ofNat0]
        constructor
        · intro h
          cases h with
          | inl h1 => exact Or.inl ⟨finExt h1.1, h1.2⟩
          | inr h2 => exact Or.inr h2
        · intro h
          cases h with
          | inl h1 => exact Or.inl ⟨congrArg Fin.val h1.1, h1.2⟩
          | inr h2 => exact Or.inr h2
      have hnotprim := n3Witness_not_a_prim (R := R) hm j 2 (fun (u : Fin 3) (α : Fin m' → Fin 3)
          (hp : (0 : R) < n3Witness (R := R) m' hm j 2 (headTailCons u α))
          (ha : ∀ (t : Fin m'), α t = a) => by
        cases (hpos_iff u α).mp hp with
        | inl h1 => exact hja ((h1.2 ⟨0, by omega⟩).symm.trans (ha ⟨0, by omega⟩))
        | inr h2 => exact hab ((ha ⟨0, by omega⟩).symm.trans (h2 ⟨0, by omega⟩)))
      refine ⟨hnotprim, ?_⟩
      rw [hasJPrimDegree_iff_S_set]
      have hS1 : ∀ (u : Fin 3), S_set (n3Witness (R := R) m' hm j 2) 1 j u ↔ u = b := by
        intro u
        constructor
        · intro hu
          cases hu with
          | intro α hα =>
            cases (hpos_iff u α).mp hα.2 with
            | inl h1 => exact h1.1
            | inr h2 => exact False.elim (hjb ((hα.1 ⟨0, by omega⟩).symm.trans (h2 ⟨0, by omega⟩)))
        · intro hub
          exact ⟨fun _ => j, fun _ => rfl, (hpos_iff u _).mpr (Or.inl ⟨hub, fun _ => rfl⟩)⟩
      have hS2 : ∀ (u : Fin 3), S_set (n3Witness (R := R) m' hm j 2) 2 j u := by
        intro u
        exact ⟨fun _ => b, fun (_ : Fin m') => (hS1 b).mpr rfl, (hpos_iff u _).mpr (Or.inr (fun _ => rfl))⟩
      refine ⟨⟨by omega, hS2⟩, fun (t : Nat) (ht : 0 < t) (hall : ∀ (u : Fin 3), S_set _ t j u) => ?_⟩
      have hne1 : t ≠ 1 := by
        intro h1
        rw [h1] at hall
        exact hjb ((hS1 j).mp (hall j))
      omega
    | inr hk34 =>
      cases hk34 with
      | inl hk_3 =>
        rw [hk_3]
        have hpos_iff : ∀ (u : Fin 3) (α : Fin m' → Fin 3),
            (0 : R) < n3Witness (R := R) m' hm j 3 (headTailCons u α) ↔
              ((u = a ∨ u = b) ∧ ∀ (t : Fin m'), α t = j) ∨
              ((u = j ∨ u = b) ∧ ∀ (t : Fin m'), α t = b) := by
          intro u α
          dsimp [n3Witness]
          rw [boolInd_pos_iff]
          dsimp [n3WitnessCond]
          simp only [bool_or_eq_true, bool_and_eq_true, allTail_pos_iff]
          simp only [natEqBool_eq_true, headTailCons_ofNat0]
          constructor
          · intro h
            cases h with
            | inl h1 =>
              exact Or.inl ⟨match h1.1 with | Or.inl h1a => Or.inl (finExt h1a) | Or.inr h1b => Or.inr (finExt h1b), h1.2⟩
            | inr h2 =>
              exact Or.inr ⟨match h2.1 with | Or.inl h2j => Or.inl (finExt h2j) | Or.inr h2b => Or.inr (finExt h2b), h2.2⟩
          · intro h
            cases h with
            | inl h1 =>
              exact Or.inl ⟨match h1.1 with | Or.inl h1a => Or.inl (congrArg Fin.val h1a) | Or.inr h1b => Or.inr (congrArg Fin.val h1b), h1.2⟩
            | inr h2 =>
              exact Or.inr ⟨match h2.1 with | Or.inl h2j => Or.inl (congrArg Fin.val h2j) | Or.inr h2b => Or.inr (congrArg Fin.val h2b), h2.2⟩
        have hnotprim := n3Witness_not_a_prim (R := R) hm j 3 (fun (u : Fin 3) (α : Fin m' → Fin 3)
            (hp : (0 : R) < n3Witness (R := R) m' hm j 3 (headTailCons u α))
            (ha : ∀ (t : Fin m'), α t = a) => by
          cases (hpos_iff u α).mp hp with
          | inl h1 => exact hja ((h1.2 ⟨0, by omega⟩).symm.trans (ha ⟨0, by omega⟩))
          | inr h2 => exact hab ((ha ⟨0, by omega⟩).symm.trans (h2.2 ⟨0, by omega⟩)))
        refine ⟨hnotprim, ?_⟩
        rw [hasJPrimDegree_iff_S_set]
        have hS1 : ∀ (u : Fin 3), S_set (n3Witness (R := R) m' hm j 3) 1 j u ↔ (u = a ∨ u = b) := by
          intro u
          constructor
          · intro hu
            cases hu with
            | intro α hα =>
              cases (hpos_iff u α).mp hα.2 with
              | inl h1 => exact h1.1
              | inr h2 => exact False.elim (hjb ((hα.1 ⟨0, by omega⟩).symm.trans (h2.2 ⟨0, by omega⟩)))
          · intro huab
            exact ⟨fun _ => j, fun _ => rfl, (hpos_iff u _).mpr (Or.inl ⟨huab, fun _ => rfl⟩)⟩
        have hS2 : ∀ (u : Fin 3), S_set (n3Witness (R := R) m' hm j 3) 2 j u ↔ (u = j ∨ u = b) := by
          intro u
          constructor
          · intro hu
            cases hu with
            | intro α hα =>
              have ha0 := (hS1 (α ⟨0, by omega⟩)).mp (hα.1 ⟨0, by omega⟩)
              cases (hpos_iff u α).mp hα.2 with
              | inl h1 =>
                have h0j := h1.2 ⟨0, by omega⟩
                cases ha0 with
                | inl h0a => exact False.elim (hja (h0j.symm.trans h0a))
                | inr h0b => exact False.elim (hjb (h0j.symm.trans h0b))
              | inr h2 => exact h2.1
          · intro hujb
            exact ⟨fun _ => b, fun _ => (hS1 b).mpr (Or.inr rfl), (hpos_iff u _).mpr (Or.inr ⟨hujb, fun _ => rfl⟩)⟩
        have hS3 : ∀ (u : Fin 3), S_set (n3Witness (R := R) m' hm j 3) 3 j u := by
          intro u
          cases hspec.2.2.2 u with
          | inl huj =>
            exact ⟨fun _ => b, fun _ => (hS2 b).mpr (Or.inr rfl), (hpos_iff u _).mpr (Or.inr ⟨Or.inl huj, fun _ => rfl⟩)⟩
          | inr huab =>
            exact ⟨fun _ => j, fun _ => (hS2 j).mpr (Or.inl rfl), (hpos_iff u _).mpr (Or.inl ⟨huab, fun _ => rfl⟩)⟩
        refine ⟨⟨by omega, hS3⟩, fun (t : Nat) (ht : 0 < t) (hall : ∀ (u : Fin 3), S_set _ t j u) => ?_⟩
        have hne1 : t ≠ 1 := by
          intro h1
          rw [h1] at hall
          cases (hS1 j).mp (hall j) with
          | inl h => exact hja h
          | inr h => exact hjb h
        have hne2 : t ≠ 2 := by
          intro h2
          rw [h2] at hall
          cases (hS2 a).mp (hall a) with
          | inl h => exact hja h.symm
          | inr h => exact hab h
        omega
      | inr hk_4 =>
        rw [hk_4]
        have hpos_iff : ∀ (u : Fin 3) (α : Fin m' → Fin 3),
            (0 : R) < n3Witness (R := R) m' hm j 4 (headTailCons u α) ↔
              (u = b ∧ ∀ (t : Fin m'), α t = j) ∨
              ((u = j ∨ u = a) ∧ ∀ (t : Fin m'), α t = b) ∨
              (u = j ∧ α ⟨0, by omega⟩ = j ∧ ∀ (t : Fin m'), 1 ≤ t.val → α t = a) := by
          intro u α
          dsimp [n3Witness]
          rw [boolInd_pos_iff]
          dsimp [n3WitnessCond]
          simp only [bool_or_eq_true, bool_and_eq_true, allTail_pos_iff]
          simp only [allFin_eq_true, natEqBool_eq_true]
          have ha0 : (headTailCons u α ⟨1, by omega⟩).val = (α ⟨0, by omega⟩).val := rfl
          have hsub3 : (∀ (s : Fin (m' - 1)), (headTailCons u α ⟨s.val + 2, by have hs := s.isLt; omega⟩).val = a.val) ↔
              (∀ (t : Fin m'), 1 ≤ t.val → α t = a) := by
            constructor
            · intro h t h1
              have hs := h ⟨t.val - 1, by have ht := t.isLt; omega⟩
              have hidx : (⟨(t.val - 1) + 2, by have ht := t.isLt; omega⟩ : Fin (m' + 1)) =
                  ⟨t.val + 1, by have ht := t.isLt; omega⟩ := finExt (by dsimp; omega)
              rw [hidx, headTailCons_succ] at hs
              exact finExt hs
            · intro h s
              have hidx : (⟨s.val + 2, by have hs := s.isLt; omega⟩ : Fin (m' + 1)) =
                  ⟨(s.val + 1) + 1, by have hs := s.isLt; omega⟩ := finExt rfl
              rw [hidx, headTailCons_succ u α ⟨s.val + 1, by have hs := s.isLt; omega⟩]
              exact congrArg Fin.val (h ⟨s.val + 1, by have hs := s.isLt; omega⟩ (by dsimp; omega))
          rw [hsub3]
          simp only [headTailCons_ofNat0, ha0]
          constructor
          · intro h
            cases h with
            | inl h12 =>
              cases h12 with
              | inl h1 => exact Or.inl ⟨finExt h1.1, h1.2⟩
              | inr h2 =>
                exact Or.inr (Or.inl ⟨match h2.1 with | Or.inl h2j => Or.inl (finExt h2j) | Or.inr h2a => Or.inr (finExt h2a), h2.2⟩)
            | inr h3 => exact Or.inr (Or.inr ⟨finExt h3.1.1, finExt h3.1.2, h3.2⟩)
          · intro h
            cases h with
            | inl h1 => exact Or.inl (Or.inl ⟨congrArg Fin.val h1.1, h1.2⟩)
            | inr h23 =>
              cases h23 with
              | inl h2 =>
                exact Or.inl (Or.inr ⟨match h2.1 with | Or.inl h2j => Or.inl (congrArg Fin.val h2j) | Or.inr h2a => Or.inr (congrArg Fin.val h2a), h2.2⟩)
              | inr h3 => exact Or.inr ⟨⟨congrArg Fin.val h3.1, congrArg Fin.val h3.2.1⟩, h3.2.2⟩
        have hnotprim := n3Witness_not_a_prim (R := R) hm j 4 (fun (u : Fin 3) (α : Fin m' → Fin 3)
            (hp : (0 : R) < n3Witness (R := R) m' hm j 4 (headTailCons u α))
            (ha : ∀ (t : Fin m'), α t = a) => by
          cases (hpos_iff u α).mp hp with
          | inl h1 => exact hja ((h1.2 ⟨0, by omega⟩).symm.trans (ha ⟨0, by omega⟩))
          | inr h23 =>
            cases h23 with
            | inl h2 => exact hab ((ha ⟨0, by omega⟩).symm.trans (h2.2 ⟨0, by omega⟩))
            | inr h3 => exact hja (h3.2.1.symm.trans (ha ⟨0, by omega⟩)))
        refine ⟨hnotprim, ?_⟩
        rw [hasJPrimDegree_iff_S_set]
        have hS1 : ∀ (u : Fin 3), S_set (n3Witness (R := R) m' hm j 4) 1 j u ↔ u = b := by
          intro u
          constructor
          · intro hu
            cases hu with
            | intro α hα =>
              cases (hpos_iff u α).mp hα.2 with
              | inl h1 => exact h1.1
              | inr h23 =>
                cases h23 with
                | inl h2 => exact False.elim (hjb ((hα.1 ⟨0, by omega⟩).symm.trans (h2.2 ⟨0, by omega⟩)))
                | inr h3 => exact False.elim (hja ((hα.1 ⟨1, by omega⟩).symm.trans (h3.2.2 ⟨1, by omega⟩ (by dsimp; omega))))
          · intro hub
            exact ⟨fun _ => j, fun _ => rfl, (hpos_iff u _).mpr (Or.inl ⟨hub, fun _ => rfl⟩)⟩
        have hS2 : ∀ (u : Fin 3), S_set (n3Witness (R := R) m' hm j 4) 2 j u ↔ (u = j ∨ u = a) := by
          intro u
          constructor
          · intro hu
            cases hu with
            | intro α hα =>
              have h0b := (hS1 (α ⟨0, by omega⟩)).mp (hα.1 ⟨0, by omega⟩)
              cases (hpos_iff u α).mp hα.2 with
              | inl h1 => exact False.elim (hjb ((h1.2 ⟨0, by omega⟩).symm.trans h0b))
              | inr h23 =>
                cases h23 with
                | inl h2 => exact h2.1
                | inr h3 => exact False.elim (hjb (h3.2.1.symm.trans h0b))
          · intro huja
            exact ⟨fun _ => b, fun _ => (hS1 b).mpr rfl, (hpos_iff u _).mpr (Or.inr (Or.inl ⟨huja, fun _ => rfl⟩))⟩
        have hS3 : ∀ (u : Fin 3), S_set (n3Witness (R := R) m' hm j 4) 3 j u ↔ (u = j ∨ u = b) := by
          intro u
          constructor
          · intro hu
            cases hu with
            | intro α hα =>
              have h0ja := (hS2 (α ⟨0, by omega⟩)).mp (hα.1 ⟨0, by omega⟩)
              cases (hpos_iff u α).mp hα.2 with
              | inl h1 => exact Or.inr h1.1
              | inr h23 =>
                cases h23 with
                | inl h2 =>
                  have h0b := h2.2 ⟨0, by omega⟩
                  cases h0ja with
                  | inl h0j => exact False.elim (hjb (h0j.symm.trans h0b))
                  | inr h0a => exact False.elim (hab (h0a.symm.trans h0b))
                | inr h3 => exact Or.inl h3.1
          · intro hujb
            cases hujb with
            | inl huj =>
              let α : Fin m' → Fin 3 := fun (t : Fin m') =>
                match natEqBool t.val 0 with
                | true => j
                | false => a
              refine ⟨α, fun (t : Fin m') => (hS2 (α t)).mpr ?_, ?_⟩
              · dsimp [α]
                cases h0 : natEqBool t.val 0 with
                | true => exact Or.inl rfl
                | false => exact Or.inr rfl
              · refine (hpos_iff u α).mpr (Or.inr (Or.inr ⟨huj, rfl, fun (t : Fin m') (ht : 1 ≤ t.val) => ?_⟩))
                dsimp [α]
                have hf : natEqBool t.val 0 = false := (natEqBool_eq_false t.val 0).mpr (by omega)
                rw [hf]
            | inr hub =>
              exact ⟨fun _ => j, fun _ => (hS2 j).mpr (Or.inl rfl), (hpos_iff u _).mpr (Or.inl ⟨hub, fun _ => rfl⟩)⟩
        have hS4 : ∀ (u : Fin 3), S_set (n3Witness (R := R) m' hm j 4) 4 j u := by
          intro u
          cases hspec.2.2.2 u with
          | inl huj =>
            exact ⟨fun _ => b, fun _ => (hS3 b).mpr (Or.inr rfl), (hpos_iff u _).mpr (Or.inr (Or.inl ⟨Or.inl huj, fun _ => rfl⟩))⟩
          | inr huab =>
            cases huab with
            | inl hua =>
              exact ⟨fun _ => b, fun _ => (hS3 b).mpr (Or.inr rfl), (hpos_iff u _).mpr (Or.inr (Or.inl ⟨Or.inr hua, fun _ => rfl⟩))⟩
            | inr hub =>
              exact ⟨fun _ => j, fun _ => (hS3 j).mpr (Or.inl rfl), (hpos_iff u _).mpr (Or.inl ⟨hub, fun _ => rfl⟩)⟩
        refine ⟨⟨by omega, hS4⟩, fun (t : Nat) (ht : 0 < t) (hall : ∀ (u : Fin 3), S_set _ t j u) => ?_⟩
        have hne1 : t ≠ 1 := by
          intro h1
          rw [h1] at hall
          exact hjb ((hS1 j).mp (hall j))
        have hne2 : t ≠ 2 := by
          intro h2
          rw [h2] at hall
          cases (hS2 b).mp (hall b) with
          | inl h => exact hjb h.symm
          | inr h => exact hab h.symm
        have hne3 : t ≠ 3 := by
          intro h3
          rw [h3] at hall
          cases (hS3 a).mp (hall a) with
          | inl h => exact hja h.symm
          | inr h => exact hab h
        omega

/-- Characterization of extremal support evolution for `r(m, 3) = 4` (`n = 3`, all `m ≥ 2`). -/
theorem n3_extremal_characterization {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' : Nat} (hm : 1 ≤ m')
    (A : Tensor R (m' + 1) 3) (hnp : ¬ PrimitiveMaj A) (j : Fin 3)
    (hdeg : HasJPrimDegree A j 4) :
    ∃ (a b : Fin 3), a ≠ j ∧ b ≠ j ∧ a ≠ b ∧
      ¬ JPrimitive A a ∧
      (∀ (u : Fin 3), S_set A 1 a u → u = a) ∧
      (∀ (u : Fin 3), S_set A 1 j u ↔ u = b) ∧
      (∀ (u : Fin 3), S_set A 2 j u ↔ u = j ∨ u = a) ∧
      ((∀ (u : Fin 3), S_set A 3 j u ↔ u = j ∨ u = b) ∨
       (∀ (u : Fin 3), S_set A 3 j u ↔ u = a ∨ u = b)) ∧
      (∀ (u : Fin 3), S_set A 4 j u) := by
  have h4s := (jPrimitiveAt_iff_S_set A j 4).mp hdeg.1
  have hnot_all : ¬ (∀ (i : Fin 3), JPrimitive A i) :=
    fun hall => hnp ((primitiveMaj_iff_forall_jPrimitive A).mpr hall)
  have hex_a : ∃ (a : Fin 3), ¬ JPrimitive A a := by
    cases Classical.em (∃ (a : Fin 3), ¬ JPrimitive A a) with
    | inl hex => exact hex
    | inr hnex =>
      apply False.elim
      apply hnot_all
      intro i
      cases Classical.em (JPrimitive A i) with
      | inl hi => exact hi
      | inr hni => exact False.elim (hnex ⟨i, hni⟩)
  cases hex_a with
  | intro a ha =>
    have haj : a ≠ j := fun (h : a = j) => by rw [h] at ha; exact ha ⟨4, hdeg.1⟩
    let b : Fin 3 := ⟨3 - j.val - a.val, by have hj := j.isLt; have ha' := a.isLt; omega⟩
    have hbj : b ≠ j := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [b] at hv
      have haj_v : a.val ≠ j.val := fun (h : a.val = j.val) => haj (finExt h)
      omega
    have hab : a ≠ b := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [b] at hv
      have haj_v : a.val ≠ j.val := fun (h : a.val = j.val) => haj (finExt h)
      omega
    have hsplit3 : ∀ (x : Fin 3), x = j ∨ x = a ∨ x = b := by
      intro x
      have hx := x.isLt
      have hj := j.isLt
      have ha' := a.isLt
      have hb' := b.isLt
      have haj_v : a.val ≠ j.val := fun (h : a.val = j.val) => haj (finExt h)
      have hbj_v : b.val ≠ j.val := fun (h : b.val = j.val) => hbj (finExt h)
      have hab_v : a.val ≠ b.val := fun (h : a.val = b.val) => hab (finExt h)
      have hcases : x.val = j.val ∨ x.val = a.val ∨ x.val = b.val := by omega
      cases hcases with
      | inl h1 => exact Or.inl (finExt h1)
      | inr h23 =>
        cases h23 with
        | inl h2 => exact Or.inr (Or.inl (finExt h2))
        | inr h3 => exact Or.inr (Or.inr (finExt h3))
    -- S_1(j) = {b}
    have hS1_no_j : ¬ S_set A 1 j j := by
      intro hjj
      -- Check if S_1(j) has another element; actually if j ∈ S_1(j), {j} ⊆ S_1(j) ⇒ S_2(j) ⊇ S_1(j)
      have hsub : ∀ (x : Fin 3), x = j → S_set A 1 j x := fun (x : Fin 3) (hx : x = j) => by rw [hx]; exact hjj
      have h12 : ∀ (x : Fin 3), S_set A 1 j x → S_set A 2 j x := stepSupp_mono A hsub
      have h23 : ∀ (x : Fin 3), S_set A 2 j x → S_set A 3 j x := stepSupp_mono A h12
      -- S_1(j), S_2(j), S_3(j) form a strictly increasing chain of proper subsets starting at size ≥ 1!
      have hex1 : ∃ (x : Fin 3), S_set A 1 j x ∧ x ≠ j := by
        cases Classical.em (∃ (x : Fin 3), S_set A 1 j x ∧ x ≠ j) with
        | inl hex => exact hex
        | inr hnex =>
          apply False.elim
          have hS1_only_j : ∀ (x : Fin 3), S_set A 1 j x ↔ x = j := by
            intro x
            refine ⟨fun hx => ?_, fun hxj => by rw [hxj]; exact hjj⟩
            cases Classical.em (x = j) with
            | inl h1 => exact h1
            | inr hne => exact False.elim (hnex ⟨x, hx, hne⟩)
          have h12_eq : ∀ (x : Fin 3), S_set A 1 j x ↔ S_set A 2 j x :=
            supportPow_shift A 0 1 j j (fun (y : Fin 3) => (hS1_only_j y).symm) 1
          exact S_set_pairwise_distinct A j 4 hdeg 1 2 (by omega) (by omega) (by omega) h12_eq
      cases hex1 with
      | intro x1 hx1 =>
        have hex2 : ∃ (x : Fin 3), S_set A 2 j x ∧ ¬ S_set A 1 j x := by
          cases Classical.em (∃ (x : Fin 3), S_set A 2 j x ∧ ¬ S_set A 1 j x) with
          | inl hex => exact hex
          | inr hnex =>
            apply False.elim
            apply S_set_pairwise_distinct A j 4 hdeg 1 2 (by omega) (by omega) (by omega)
            intro x
            refine ⟨h12 x, fun h2 => ?_⟩
            cases Classical.em (S_set A 1 j x) with
            | inl h1 => exact h1
            | inr hn1 => exact False.elim (hnex ⟨x, h2, hn1⟩)
        cases hex2 with
        | intro x2 hx2 =>
          -- j, x1, x2 are 3 distinct elements all in S_2(j)! So S_2(j) = Fin 3, contradicting K = 4!
          have h2full : ∀ (x : Fin 3), S_set A 2 j x := by
            intro x
            cases hsplit3 x with
            | inl hxj => rw [hxj]; exact h12 j hjj
            | inr hxab =>
              have hne1 : x1 = a ∨ x1 = b := by
                cases hsplit3 x1 with
                | inl h1j => exact False.elim (hx1.2 h1j)
                | inr h1ab => exact h1ab
              have hne2 : x2 ≠ j := fun (h : x2 = j) => hx2.2 (by rw [h]; exact hjj)
              have hne21 : x2 ≠ x1 := fun (h : x2 = x1) => hx2.2 (by rw [h]; exact hx1.1)
              cases hxab with
              | inl hxa =>
                cases hne1 with
                | inl h1a => rw [hxa, ← h1a]; exact h12 x1 hx1.1
                | inr h1b =>
                  have hx2a : x2 = a := by
                    cases hsplit3 x2 with
                    | inl h => exact False.elim (hne2 h)
                    | inr h => cases h with | inl ha' => exact ha' | inr hb' => exact False.elim (hne21 (by rw [hb', h1b]))
                  rw [hxa, ← hx2a]; exact hx2.1
              | inr hxb =>
                cases hne1 with
                | inl h1a =>
                  have hx2b : x2 = b := by
                    cases hsplit3 x2 with
                    | inl h => exact False.elim (hne2 h)
                    | inr h => cases h with | inl ha' => exact False.elim (hne21 (by rw [ha', h1a])) | inr hb' => exact hb'
                  rw [hxb, ← hx2b]; exact hx2.1
                | inr h1b => rw [hxb, ← h1b]; exact h12 x1 hx1.1
          have hmin := hdeg.2 2 ((jPrimitiveAt_iff_S_set A j 2).mpr ⟨by omega, h2full⟩)
          omega
    have hS1_no_a : ¬ S_set A 1 j a := by
      intro hja_s
      -- Wait: if S_1(j) contains a:
      -- Either S_1(j) = {a} (gives a-primitive at 3, impossible!), or S_1(j) = {a, b} (since j ∉ S_1(j))!
      cases Classical.em (S_set A 1 j b) with
      | inr hnb =>
        have hS1_a : ∀ (x : Fin 3), S_set A 1 j x ↔ x = a := by
          intro x
          refine ⟨fun hx => ?_, fun hxa => by rw [hxa]; exact hja_s⟩
          cases hsplit3 x with
          | inl hxj => exact False.elim (hS1_no_j (by rw [hxj] at hx; exact hx))
          | inr hxab => cases hxab with | inl hxa => exact hxa | inr hxb => exact False.elim (hnb (by rw [hxb] at hx; exact hx))
        have hshift := supportPow_shift A 0 1 a j (fun (y : Fin 3) => (hS1_a y).symm) 3
        have hfull_a : ∀ (x : Fin 3), S_set A 3 a x := fun (x : Fin 3) => (hshift x).mpr (h4s.2 x)
        exact ha ⟨3, (jPrimitiveAt_iff_S_set A a 3).mpr ⟨by omega, hfull_a⟩⟩
      | inl hjb_s =>
        -- S_1(j) = {a, b}. Then a ∈ S_1(j) and b ∈ S_1(j).
        have hS1_ab : ∀ (x : Fin 3), S_set A 1 j x ↔ (x = a ∨ x = b) := by
          intro x
          refine ⟨fun hx => ?_, fun hxab => by cases hxab with | inl h => rw [h]; exact hja_s | inr h => rw [h]; exact hjb_s⟩
          cases hsplit3 x with
          | inl hxj => exact False.elim (hS1_no_j (by rw [hxj] at hx; exact hx))
          | inr hxab => exact hxab
        -- Can S_2(j) miss j? If ¬ S_2(j) j, then S_2(j) ⊆ {a, b} = S_1(j), and S_2(j) ≠ S_1(j) means S_2(j) = {a} or {b}!
        -- If S_2(j) = {a}, a is primitive; if S_2(j) = {b}, F({b}) = S_3(j) and F({a,b}) = S_2(j) = {b} ⇒ S_3(j) = S_2(j)? No, F({b}) ⊆ F({a,b}) = {b} ⇒ S_3(j) = {b}!
        -- And if j ∈ S_2(j), then S_3(j) = F(S_2(j)) ⊇ F({j}) = S_1(j) = {a, b}! Since S_3(j) ≠ {a, b} = S_1(j), j ∈ S_3(j) ⇒ S_3(j) = Fin 3, contradicting K = 4!
        cases Classical.em (S_set A 2 j j) with
        | inl h2j =>
          have hsub : ∀ (x : Fin 3), x = j → S_set A 2 j x := fun (x : Fin 3) (hx : x = j) => by rw [hx]; exact h2j
          have h13 : ∀ (x : Fin 3), S_set A 1 j x → S_set A 3 j x := stepSupp_mono A hsub
          have h3a : S_set A 3 j a := h13 a hja_s
          have h3b : S_set A 3 j b := h13 b hjb_s
          have h3j : S_set A 3 j j := by
            cases Classical.em (S_set A 3 j j) with
            | inl h3j => exact h3j
            | inr hn3j =>
              apply False.elim
              apply S_set_pairwise_distinct A j 4 hdeg 1 3 (by omega) (by omega) (by omega)
              intro x
              refine ⟨h13 x, fun h3x => (hS1_ab x).mpr ?_⟩
              cases hsplit3 x with
              | inl hxj => exact False.elim (hn3j (by rw [hxj] at h3x; exact h3x))
              | inr hxab => exact hxab
          have h3full : ∀ (x : Fin 3), S_set A 3 j x := by
            intro x
            cases hsplit3 x with
            | inl hxj => rw [hxj]; exact h3j
            | inr hxab => cases hxab with | inl hxa => rw [hxa]; exact h3a | inr hxb => rw [hxb]; exact h3b
          have hmin := hdeg.2 3 ((jPrimitiveAt_iff_S_set A j 3).mpr ⟨by omega, h3full⟩)
          omega
        | inr hn2j =>
          -- S_2(j) ⊆ {a, b} and S_2(j) ≠ S_1(j) and S_2(j) nonempty ⇒ S_2(j) = {a} or S_2(j) = {b}
          cases Classical.em (S_set A 2 j a) with
          | inl h2a =>
            cases Classical.em (S_set A 2 j b) with
            | inl h2b =>
              apply S_set_pairwise_distinct A j 4 hdeg 1 2 (by omega) (by omega) (by omega)
              intro x
              rw [hS1_ab x]
              refine ⟨fun hx => by cases hx with | inl h => rw [h]; exact h2a | inr h => rw [h]; exact h2b, fun hx => ?_⟩
              cases hsplit3 x with
              | inl hxj => exact False.elim (hn2j (by rw [hxj] at hx; exact hx))
              | inr hxab => exact hxab
            | inr hn2b =>
              have hS2_a : ∀ (x : Fin 3), S_set A 2 j x ↔ x = a := by
                intro x
                refine ⟨fun hx => ?_, fun hxa => by rw [hxa]; exact h2a⟩
                cases hsplit3 x with
                | inl hxj => exact False.elim (hn2j (by rw [hxj] at hx; exact hx))
                | inr hxab => cases hxab with | inl hxa => exact hxa | inr hxb => exact False.elim (hn2b (by rw [hxb] at hx; exact hx))
              have hshift := supportPow_shift A 0 2 a j (fun (y : Fin 3) => (hS2_a y).symm) 2
              exact ha ⟨2, (jPrimitiveAt_iff_S_set A a 2).mpr ⟨by omega, fun x => (hshift x).mpr (h4s.2 x)⟩⟩
          | inr hn2a =>
            have h2ne := supportPow_nonempty A hm (by omega) j 4 h4s.2 2 (by omega)
            have h2b : S_set A 2 j b := by
              cases h2ne with
              | intro x hx =>
                cases hsplit3 x with
                | inl hxj => exact False.elim (hn2j (by rw [hxj] at hx; exact hx))
                | inr hxab => cases hxab with | inl hxa => exact False.elim (hn2a (by rw [hxa] at hx; exact hx)) | inr hxb => rw [hxb] at hx; exact hx
            have hS2_b : ∀ (x : Fin 3), S_set A 2 j x ↔ x = b := by
              intro x
              refine ⟨fun hx => ?_, fun hxb => by rw [hxb]; exact h2b⟩
              cases hsplit3 x with
              | inl hxj => exact False.elim (hn2j (by rw [hxj] at hx; exact hx))
              | inr hxab => cases hxab with | inl hxa => exact False.elim (hn2a (by rw [hxa] at hx; exact hx)) | inr hxb => exact hxb
            have h3sub2 : ∀ (x : Fin 3), S_set A 3 j x → S_set A 2 j x :=
              stepSupp_mono A (fun (x : Fin 3) (hx : S_set A 2 j x) => (hS1_ab x).mpr (Or.inr ((hS2_b x).mp hx)))
            have h3ne := supportPow_nonempty A hm (by omega) j 4 h4s.2 3 (by omega)
            have h3b : S_set A 3 j b := by
              cases h3ne with
              | intro x hx =>
                have hx2 := h3sub2 x hx
                rw [(hS2_b x).mp hx2] at hx
                exact hx
            apply S_set_pairwise_distinct A j 4 hdeg 2 3 (by omega) (by omega) (by omega)
            intro x
            exact ⟨fun h2 => by rw [(hS2_b x).mp h2]; exact h3b, h3sub2 x⟩
    have hS1_b : ∀ (x : Fin 3), S_set A 1 j x ↔ x = b := by
      have h1ne := supportPow_nonempty A hm (by omega) j 4 h4s.2 1 (by omega)
      have h1b : S_set A 1 j b := by
        cases h1ne with
        | intro x hx =>
          cases hsplit3 x with
          | inl hxj => exact False.elim (hS1_no_j (by rw [hxj] at hx; exact hx))
          | inr hxab => cases hxab with | inl hxa => exact False.elim (hS1_no_a (by rw [hxa] at hx; exact hx)) | inr hxb => rw [hxb] at hx; exact hx
      intro x
      refine ⟨fun hx => ?_, fun hxb => by rw [hxb]; exact h1b⟩
      cases hsplit3 x with
      | inl hxj => exact False.elim (hS1_no_j (by rw [hxj] at hx; exact hx))
      | inr hxab => cases hxab with | inl hxa => exact False.elim (hS1_no_a (by rw [hxa] at hx; exact hx)) | inr hxb => exact hxb
    -- S_2(j) = {j, a}
    have hS2_no_b : ¬ S_set A 2 j b := by
      intro h2b
      have hsub : ∀ (x : Fin 3), S_set A 1 j x → S_set A 2 j x :=
        fun (x : Fin 3) (hx : S_set A 1 j x) => by rw [(hS1_b x).mp hx]; exact h2b
      have h23 : ∀ (x : Fin 3), S_set A 2 j x → S_set A 3 j x := stepSupp_mono A hsub
      -- Wait: b ∈ S_2(j) ⇒ S_2(j) = {b, ...}. Since S_2(j) ≠ {b} = S_1(j), S_2(j) has size ≥ 2, so S_3(j) ⊇ S_2(j) and S_3(j) ≠ S_2(j) ⇒ S_3(j) = Fin 3!
      have hex_other : ∃ (x : Fin 3), S_set A 2 j x ∧ x ≠ b := by
        cases Classical.em (∃ (x : Fin 3), S_set A 2 j x ∧ x ≠ b) with
        | inl hex => exact hex
        | inr hnex =>
          apply False.elim
          apply S_set_pairwise_distinct A j 4 hdeg 1 2 (by omega) (by omega) (by omega)
          intro x
          rw [hS1_b x]
          refine ⟨fun hxb => by rw [hxb]; exact h2b, fun hx => ?_⟩
          cases Classical.em (x = b) with
          | inl h => exact h
          | inr hne => exact False.elim (hnex ⟨x, hx, hne⟩)
      cases hex_other with
      | intro x1 hx1 =>
        have hex3 : ∃ (x : Fin 3), S_set A 3 j x ∧ ¬ S_set A 2 j x := by
          cases Classical.em (∃ (x : Fin 3), S_set A 3 j x ∧ ¬ S_set A 2 j x) with
          | inl hex => exact hex
          | inr hnex =>
            apply False.elim
            apply S_set_pairwise_distinct A j 4 hdeg 2 3 (by omega) (by omega) (by omega)
            intro x
            refine ⟨h23 x, fun h3 => ?_⟩
            cases Classical.em (S_set A 2 j x) with
            | inl h2 => exact h2
            | inr hn2 => exact False.elim (hnex ⟨x, h3, hn2⟩)
        cases hex3 with
        | intro x2 hx2 =>
          have h3full : ∀ (x : Fin 3), S_set A 3 j x := by
            intro x
            have hne2 : x2 ≠ b := fun (h : x2 = b) => hx2.2 (by rw [h]; exact h2b)
            have hne21 : x2 ≠ x1 := fun (h : x2 = x1) => hx2.2 (by rw [h]; exact hx1.1)
            cases hsplit3 x with
            | inl hxj =>
              cases hsplit3 x1 with
              | inl h1j => rw [hxj]; have hres := h23 x1 hx1.1; rw [h1j] at hres; exact hres
              | inr h1ab =>
                cases h1ab with
                | inl h1a =>
                  have hx2j : x2 = j := by
                    cases hsplit3 x2 with
                    | inl h => exact h
                    | inr h => cases h with | inl ha' => exact False.elim (hne21 (by rw [ha', h1a])) | inr hb' => exact False.elim (hne2 hb')
                  rw [hxj]; have hres := hx2.1; rw [hx2j] at hres; exact hres
                | inr h1b => exact False.elim (hx1.2 h1b)
            | inr hxab =>
              cases hxab with
              | inl hxa =>
                cases hsplit3 x1 with
                | inl h1j =>
                  have hx2a : x2 = a := by
                    cases hsplit3 x2 with
                    | inl h => exact False.elim (hne21 (by rw [h, h1j]))
                    | inr h => cases h with | inl ha' => exact ha' | inr hb' => exact False.elim (hne2 hb')
                  rw [hxa]; have hres := hx2.1; rw [hx2a] at hres; exact hres
                | inr h1ab =>
                  cases h1ab with
                  | inl h1a => rw [hxa]; have hres := h23 x1 hx1.1; rw [h1a] at hres; exact hres
                  | inr h1b => exact False.elim (hx1.2 h1b)
              | inr hxb => rw [hxb]; exact h23 b h2b
          have hmin := hdeg.2 3 ((jPrimitiveAt_iff_S_set A j 3).mpr ⟨by omega, h3full⟩)
          omega
    have hS2_no_only_j : ¬ (∀ (x : Fin 3), S_set A 2 j x ↔ x = j) := by
      intro heq
      have hshift := supportPow_shift A 0 2 j j (fun (y : Fin 3) => (heq y).symm) 1
      exact S_set_pairwise_distinct A j 4 hdeg 1 3 (by omega) (by omega) (by omega) hshift
    have hS2_no_only_a : ¬ (∀ (x : Fin 3), S_set A 2 j x ↔ x = a) := by
      intro heq
      have hshift := supportPow_shift A 0 2 a j (fun (y : Fin 3) => (heq y).symm) 2
      exact ha ⟨2, (jPrimitiveAt_iff_S_set A a 2).mpr ⟨by omega, fun x => (hshift x).mpr (h4s.2 x)⟩⟩
    have hS2_ja : ∀ (x : Fin 3), S_set A 2 j x ↔ (x = j ∨ x = a) := by
      have h2ne := supportPow_nonempty A hm (by omega) j 4 h4s.2 2 (by omega)
      have h2j : S_set A 2 j j := by
        cases Classical.em (S_set A 2 j j) with
        | inl hyes => exact hyes
        | inr hno =>
          apply False.elim
          apply hS2_no_only_a
          intro x
          refine ⟨fun hx => ?_, fun hxa => ?_⟩
          · cases hsplit3 x with
            | inl hxj => exact False.elim (hno (by rw [hxj] at hx; exact hx))
            | inr hxab => cases hxab with | inl hxa => exact hxa | inr hxb => exact False.elim (hS2_no_b (by rw [hxb] at hx; exact hx))
          · cases h2ne with
            | intro y hy =>
              cases hsplit3 y with
              | inl hyj => exact False.elim (hno (by rw [hyj] at hy; exact hy))
              | inr hyab => cases hyab with | inl hya => rw [hxa]; have hres := hy; rw [hya] at hres; exact hres | inr hyb => exact False.elim (hS2_no_b (by rw [hyb] at hy; exact hy))
      have h2a : S_set A 2 j a := by
        cases Classical.em (S_set A 2 j a) with
        | inl hyes => exact hyes
        | inr hno =>
          apply False.elim
          apply hS2_no_only_j
          intro x
          refine ⟨fun hx => ?_, fun hxj => by rw [hxj]; exact h2j⟩
          cases hsplit3 x with
          | inl hxj => exact hxj
          | inr hxab => cases hxab with | inl hxa => exact False.elim (hno (by rw [hxa] at hx; exact hx)) | inr hxb => exact False.elim (hS2_no_b (by rw [hxb] at hx; exact hx))
      intro x
      refine ⟨fun hx => ?_, fun hxja => by cases hxja with | inl h => rw [h]; exact h2j | inr h => rw [h]; exact h2a⟩
      cases hsplit3 x with
      | inl hxj => exact Or.inl hxj
      | inr hxab => cases hxab with | inl hxa => exact Or.inr hxa | inr hxb => exact False.elim (hS2_no_b (by rw [hxb] at hx; exact hx))
    -- S_3(j) must be {j, b} or {a, b}
    have hS3_pair : (∀ (u : Fin 3), S_set A 3 j u ↔ u = j ∨ u = b) ∨
        (∀ (u : Fin 3), S_set A 3 j u ↔ u = a ∨ u = b) := by
      have h3_not_full : ¬ (∀ (x : Fin 3), S_set A 3 j x) := by
        intro hfull
        have hmin := hdeg.2 3 ((jPrimitiveAt_iff_S_set A j 3).mpr ⟨by omega, hfull⟩)
        omega
      have h3_no_j : ¬ (∀ (x : Fin 3), S_set A 3 j x ↔ x = j) := by
        intro heq
        have hshift := supportPow_shift A 0 3 j j (fun (y : Fin 3) => (heq y).symm) 1
        exact S_set_pairwise_distinct A j 4 hdeg 1 4 (by omega) (by omega) (by omega) hshift
      have h3_no_a : ¬ (∀ (x : Fin 3), S_set A 3 j x ↔ x = a) := by
        intro heq
        have hshift := supportPow_shift A 0 3 a j (fun (y : Fin 3) => (heq y).symm) 1
        exact ha ⟨1, (jPrimitiveAt_iff_S_set A a 1).mpr ⟨by omega, fun x => (hshift x).mpr (h4s.2 x)⟩⟩
      have h3_no_b : ¬ (∀ (x : Fin 3), S_set A 3 j x ↔ x = b) := by
        intro heq
        exact S_set_pairwise_distinct A j 4 hdeg 1 3 (by omega) (by omega) (by omega)
          (fun (x : Fin 3) => Iff.trans (hS1_b x) (heq x).symm)
      have h3b : S_set A 3 j b := by
        cases Classical.em (S_set A 3 j b) with
        | inl hyes => exact hyes
        | inr hno =>
          apply False.elim
          -- If b ∉ S_3(j), then S_3(j) ⊆ {j, a} = S_2(j), and S_3(j) ≠ S_2(j) forces S_3(j) = {j} or {a} or ∅!
          have h3ne := supportPow_nonempty A hm (by omega) j 4 h4s.2 3 (by omega)
          cases Classical.em (S_set A 3 j j) with
          | inl h3j =>
            cases Classical.em (S_set A 3 j a) with
            | inl h3a =>
              apply S_set_pairwise_distinct A j 4 hdeg 2 3 (by omega) (by omega) (by omega)
              intro x
              rw [hS2_ja x]
              refine ⟨fun hx => by cases hx with | inl h => rw [h]; exact h3j | inr h => rw [h]; exact h3a, fun hx => ?_⟩
              cases hsplit3 x with
              | inl hxj => exact Or.inl hxj
              | inr hxab => cases hxab with | inl hxa => exact Or.inr hxa | inr hxb => exact False.elim (hno (by rw [hxb] at hx; exact hx))
            | inr hn3a =>
              apply h3_no_j
              intro x
              refine ⟨fun hx => ?_, fun hxj => by rw [hxj]; exact h3j⟩
              cases hsplit3 x with
              | inl hxj => exact hxj
              | inr hxab => cases hxab with | inl hxa => exact False.elim (hn3a (by rw [hxa] at hx; exact hx)) | inr hxb => exact False.elim (hno (by rw [hxb] at hx; exact hx))
          | inr hn3j =>
            apply h3_no_a
            intro x
            refine ⟨fun hx => ?_, fun hxa => ?_⟩
            · cases hsplit3 x with
              | inl hxj => exact False.elim (hn3j (by rw [hxj] at hx; exact hx))
              | inr hxab => cases hxab with | inl hxa => exact hxa | inr hxb => exact False.elim (hno (by rw [hxb] at hx; exact hx))
            · cases h3ne with
              | intro y hy =>
                cases hsplit3 y with
                | inl hyj => exact False.elim (hn3j (by rw [hyj] at hy; exact hy))
                | inr hyab => cases hyab with | inl hya => rw [hxa]; have hres := hy; rw [hya] at hres; exact hres | inr hyb => exact False.elim (hno (by rw [hyb] at hy; exact hy))
      cases Classical.em (S_set A 3 j j) with
      | inl h3j =>
        left
        intro u
        refine ⟨fun hu => ?_, fun hujb => by cases hujb with | inl h => rw [h]; exact h3j | inr h => rw [h]; exact h3b⟩
        cases hsplit3 u with
        | inl huj => exact Or.inl huj
        | inr huab =>
          cases huab with
          | inl hua =>
            apply False.elim
            apply h3_not_full
            intro x
            cases hsplit3 x with
            | inl hxj => rw [hxj]; exact h3j
            | inr hxab => cases hxab with | inl hxa => rw [hxa]; have hres := hu; rw [hua] at hres; exact hres | inr hxb => rw [hxb]; exact h3b
          | inr hub => exact Or.inr hub
      | inr hn3j =>
        right
        have h3a : S_set A 3 j a := by
          cases Classical.em (S_set A 3 j a) with
          | inl hyes => exact hyes
          | inr hn3a =>
            apply False.elim
            apply h3_no_b
            intro x
            refine ⟨fun hx => ?_, fun hxb => by rw [hxb]; exact h3b⟩
            cases hsplit3 x with
            | inl hxj => exact False.elim (hn3j (by rw [hxj] at hx; exact hx))
            | inr hxab => cases hxab with | inl hxa => exact False.elim (hn3a (by rw [hxa] at hx; exact hx)) | inr hxb => exact hxb
        intro u
        refine ⟨fun hu => ?_, fun huab => by cases huab with | inl h => rw [h]; exact h3a | inr h => rw [h]; exact h3b⟩
        cases hsplit3 u with
        | inl huj => exact False.elim (hn3j (by rw [huj] at hu; exact hu))
        | inr huab => exact huab
    -- Finally S_1(a) ⊆ {a}
    have hS1_a_sub : ∀ (u : Fin 3), S_set A 1 a u → u = a := by
      intro u hu
      cases hsplit3 u with
      | inl huj =>
        apply False.elim
        apply ha
        have hsub : ∀ (x : Fin 3), x = j → S_set A 1 a x :=
          fun (x : Fin 3) (hx : x = j) => by rw [hx]; have hres := hu; rw [huj] at hres; exact hres
        have hfull : ∀ (x : Fin 3), S_set A 5 a x := by
          intro x
          have h1 := supportPow_mono A hsub 4 x (h4s.2 x)
          have heq : 1 + 4 = 5 := by omega
          rw [← heq]
          dsimp [S_set]
          exact (supportPow_add A 1 4 (fun (y : Fin 3) => y = a) x).mpr h1
        exact ⟨5, (jPrimitiveAt_iff_S_set A a 5).mpr ⟨by omega, hfull⟩⟩
      | inr huab =>
        cases huab with
        | inl hua => exact hua
        | inr hub =>
          apply False.elim
          apply ha
          have hsub : ∀ (x : Fin 3), x = b → S_set A 1 a x :=
            fun (x : Fin 3) (hx : x = b) => by rw [hx]; have hres := hu; rw [hub] at hres; exact hres
          have hb3 : ∀ (x : Fin 3), S_set A 3 b x := by
            intro x
            have hshift := supportPow_shift A 0 1 b j (fun (y : Fin 3) => (hS1_b y).symm) 3 x
            have hz : 0 + 3 = 3 := by omega
            have hf : 1 + 3 = 4 := by omega
            rw [hz, hf] at hshift
            exact hshift.mpr (h4s.2 x)
          have hfull : ∀ (x : Fin 3), S_set A 4 a x := by
            intro x
            have h1 := supportPow_mono A hsub 3 x (hb3 x)
            have heq : 1 + 3 = 4 := by omega
            rw [← heq]
            dsimp [S_set]
            exact (supportPow_add A 1 3 (fun (y : Fin 3) => y = a) x).mpr h1
          exact ⟨4, (jPrimitiveAt_iff_S_set A a 4).mpr ⟨by omega, hfull⟩⟩
    exact ⟨a, b, haj, hbj, hab, ha, hS1_a_sub, hS1_b, hS2_ja, hS3_pair, h4s.2⟩

/-- Resolution of Questions 4.11 & 4.12 for `n = 3` (all `m ≥ 3`):
    `r(m, 3) = 4` and `R_j(m, 3) = {1, 2, 3, 4}` (no gaps) for every `j ∈ [3]`. -/
theorem questions411_412_n3 {R : Type} [Add R] [Mul R] [LT R]
    [OfNat R 0] [OfNat R 1] [PosSemiring R] {m' : Nat} (hm : 2 ≤ m') :
    (∀ (A : Tensor R (m' + 1) 3) (j : Fin 3) (k : Nat),
      ¬ PrimitiveDef11 A → HasJPrimDegree A j k → k ≤ 4) ∧
    (∀ (j : Fin 3) (k : Nat),
      (∃ (A : Tensor R (m' + 1) 3), ¬ PrimitiveDef11 A ∧ HasJPrimDegree A j k) ↔
        1 ≤ k ∧ k ≤ 4) := by
  constructor
  · intro A j k hnp hdeg
    have hnp_m : ¬ PrimitiveMaj A := fun (hmaj : PrimitiveMaj A) => hnp ((primitiveDef11_iff_primitiveMaj A).mpr hmaj)
    exact nonprim_n3_jPrimDegree_le_four (by omega) A hnp_m j k hdeg
  · intro j k
    constructor
    · intro hex
      cases hex with
      | intro A hA =>
        have hnp_m : ¬ PrimitiveMaj A := fun (hmaj : PrimitiveMaj A) => hA.1 ((primitiveDef11_iff_primitiveMaj A).mpr hmaj)
        exact ⟨hA.2.1.1, nonprim_n3_jPrimDegree_le_four (by omega) A hnp_m j k hA.2⟩
    · intro hk
      exact ⟨n3Witness m' hm j k, n3Witness_spec hm j k hk.1 hk.2⟩

end FORM21168
