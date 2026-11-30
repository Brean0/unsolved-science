/-
  FORM-20857: Formal resolution of two clean yes/no open subquestions in Section `sec:questions`
  of arXiv:2610.22248 ("Evolution algebras: a survey of results and a list of open problems",
  Kaygorodov, Martín González, Viruel, Oct 2026).

  1. Question 27 (`q:invariants`, 3rd subquestion) -- NEGATIVE:
     Verbatim: "Is the balance independent of the natural basis for arbitrary (possibly
     degenerate) evolution algebras?"
     Witness over any field `K` (instantiated concretely to `RatQ`): the 4D algebra
     `e_0^2 = e_1 + e_3, e_1^2 = e_2, e_2^2 = e_0, e_3^2 = 0` (`e_i * e_j = 0` for `i ≠ j`)
     with natural bases `B1 = (e_0, e_1, e_2, e_3)` (balance `3`, potential `[0, 1, 2, 1]` mod 3
     dividing all closed walks, 3-cycle `0 -> 1 -> 2 -> 0` of balance `3`) and
     `B2 = (e_0 + e_3, e_1, e_2, e_3)` (balance `1`, simple 3-cycle `0 -> 3 <- 2 -> 0`).

  2. Question 14 (`q:bases`, 3rd subquestion) -- POSITIVE:
     Verbatim: "Can it [the set of natural bases, up to permutation and scaling, of a
     non-degenerate evolution algebra] be infinite for an algebra whose automorphism group
     is finite?"
     Witness over any characteristic-zero field `K` (instantiated concretely to `RatQ`):
     the 2D algebra `A_1` with `(x_0, x_1) * (y_0, y_1) = (0, x_0*y_0 + x_1*y_1)` is
     non-degenerate (`Ann(A_1) = 0`, all natural basis squares nonzero), has `Aut(A_1) = {id, flip}`
     of cardinality `2` (bijection with `Bool`), and possesses the infinite sequence of natural bases
     `B_m = {(1, m+1), (-(m+1), 1)}` (`m : Nat`) pairwise inequivalent modulo permutation and
     nonzero scaling (and even modulo `Aut(A_1)`).

  Scope disclaimer: Questions 1-13, Q14 subquestions 1-2, Questions 15-26, Q27 subquestions 1-2,
  Questions 28-50, and Conjectures 1-9 of arXiv:2610.22248 are explicitly UNADDRESSED.
-/

namespace FORM20857

-- Section 1: Minimal Field Typeclass and Basic Lemmas (pure Init)

class Field (K : Type) where
  add : K → K → K
  mul : K → K → K
  neg : K → K
  zero : K
  one : K
  inv : K → K
  add_assoc : ∀ (a : K) (b : K) (c : K), add (add a b) c = add a (add b c)
  add_comm : ∀ (a : K) (b : K), add a b = add b a
  zero_add : ∀ (a : K), add zero a = a
  neg_add_cancel : ∀ (a : K), add (neg a) a = zero
  mul_assoc : ∀ (a : K) (b : K) (c : K), mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ (a : K) (b : K), mul a b = mul b a
  one_mul : ∀ (a : K), mul one a = a
  mul_add : ∀ (a : K) (b : K) (c : K), mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ (a : K), a ≠ zero → mul a (inv a) = one

instance {K : Type} [Field K] : Add K := ⟨Field.add⟩
instance {K : Type} [Field K] : Mul K := ⟨Field.mul⟩
instance {K : Type} [Field K] : Neg K := ⟨Field.neg⟩
instance {K : Type} [Field K] : Zero K := ⟨Field.zero⟩
instance {K : Type} [Field K] : One K := ⟨Field.one⟩
instance {K : Type} [Field K] : Sub K := ⟨fun (a : K) (b : K) => Field.add a (Field.neg b)⟩

private theorem f_add_assoc {K : Type} [Field K] (a b c : K) : (a + b) + c = a + (b + c) := Field.add_assoc a b c
private theorem f_add_comm {K : Type} [Field K] (a b : K) : a + b = b + a := Field.add_comm a b
private theorem f_zero_add {K : Type} [Field K] (a : K) : 0 + a = a := Field.zero_add a
private theorem f_neg_add_cancel {K : Type} [Field K] (a : K) : (-a) + a = 0 := Field.neg_add_cancel a
private theorem f_mul_assoc {K : Type} [Field K] (a b c : K) : (a * b) * c = a * (b * c) := Field.mul_assoc a b c
private theorem f_mul_comm {K : Type} [Field K] (a b : K) : a * b = b * a := Field.mul_comm a b
private theorem f_one_mul {K : Type} [Field K] (a : K) : 1 * a = a := Field.one_mul a
private theorem f_mul_add {K : Type} [Field K] (a b c : K) : a * (b + c) = a * b + a * c := Field.mul_add a b c
private theorem f_one_ne_zero {K : Type} [Field K] : (1 : K) ≠ 0 := Field.one_ne_zero
private theorem f_mul_inv_cancel {K : Type} [Field K] (a : K) (ha : a ≠ 0) : a * Field.inv a = 1 := Field.mul_inv_cancel a ha
private theorem f_add_zero {K : Type} [Field K] (a : K) : a + 0 = a := by rw [f_add_comm, f_zero_add]
private theorem f_add_neg_cancel {K : Type} [Field K] (a : K) : a + (-a) = 0 := by rw [f_add_comm, f_neg_add_cancel]
private theorem f_mul_one {K : Type} [Field K] (a : K) : a * 1 = a := by rw [f_mul_comm, f_one_mul]
private theorem f_add_mul {K : Type} [Field K] (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [f_mul_comm, f_mul_add, f_mul_comm c a, f_mul_comm c b]

private theorem f_add_left_cancel {K : Type} [Field K] {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := by rw [h]
  rw [← f_add_assoc, ← f_add_assoc, f_neg_add_cancel, f_zero_add, f_zero_add] at h1; exact h1

private theorem f_neg_neg {K : Type} [Field K] (a : K) : -(-a) = a :=
  f_add_left_cancel (by rw [f_add_neg_cancel, f_neg_add_cancel] : (-a) + (-(-a)) = (-a) + a)
private theorem f_neg_zero {K : Type} [Field K] : -(0 : K) = 0 :=
  f_add_left_cancel (by rw [f_add_neg_cancel, f_zero_add] : (0 : K) + (-0) = 0 + 0)
private theorem f_cancel_add_neg {K : Type} [Field K] (a b c : K) : (a + b) + (-a + c) = b + c := by
  rw [f_add_assoc, ← f_add_assoc b (-a) c, f_add_comm b (-a), f_add_assoc (-a) b c,
    ← f_add_assoc a (-a) (b + c), f_add_neg_cancel, f_zero_add]
private theorem f_neg_add {K : Type} [Field K] (a b : K) : -(a + b) = -a + -b :=
  f_add_left_cancel (by rw [f_add_neg_cancel, f_cancel_add_neg, f_add_neg_cancel] : (a + b) + -(a + b) = (a + b) + (-a + -b))
private theorem f_add_cancel_mid2 {K : Type} [Field K] (a b c : K) : (a + b) + (c + -b) = a + c := by
  rw [f_add_comm a b, f_add_comm c (-b), f_cancel_add_neg]
private theorem f_eq_of_sub_eq_zero {K : Type} [Field K] {a b : K} (h : a - b = 0) : a = b := by
  change a + (-b) = 0 at h; have h1 : (a + (-b)) + b = 0 + b := by rw [h]
  rw [f_add_assoc, f_neg_add_cancel, f_add_zero, f_zero_add] at h1; exact h1
private theorem f_zero_mul {K : Type} [Field K] (a : K) : 0 * a = 0 :=
  f_add_left_cancel (by rw [← f_add_mul, f_zero_add, f_add_zero] : 0 * a + 0 * a = 0 * a + 0)
private theorem f_mul_zero {K : Type} [Field K] (a : K) : a * 0 = 0 := by rw [f_mul_comm, f_zero_mul]
private theorem f_neg_mul {K : Type} [Field K] (a b : K) : (-a) * b = -(a * b) :=
  f_add_left_cancel (by rw [← f_add_mul, f_add_neg_cancel, f_zero_mul, f_add_neg_cancel] : a * b + (-a) * b = a * b + -(a * b))
private theorem f_mul_neg {K : Type} [Field K] (a b : K) : a * (-b) = -(a * b) := by rw [f_mul_comm, f_neg_mul, f_mul_comm]
private theorem f_neg_one_ne_zero {K : Type} [Field K] : -(1 : K) ≠ 0 := by
  intro h; have h1 : -(-(1 : K)) = -(0 : K) := (by rw [h]); rw [f_neg_neg, f_neg_zero] at h1; exact f_one_ne_zero h1
private theorem f_mul_eq_zero {K : Type} [Field K] {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases Classical.em (a = 0) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right; have h1 : (Field.inv a * a) * b = Field.inv a * 0 := by rw [f_mul_assoc, h]
    rw [f_mul_comm (Field.inv a) a, f_mul_inv_cancel a ha, f_one_mul, f_mul_zero] at h1; exact h1
private theorem f_sq_eq_one {K : Type} [Field K] {c : K} (h : c * c = 1) : c = 1 ∨ c = -1 := by
  have h0 : (c - 1) * (c + 1) = 0 := by
    change (c + (-1)) * (c + 1) = 0
    rw [f_add_mul, f_mul_add, f_mul_add, f_mul_one, f_mul_one, f_neg_mul, f_one_mul, h,
      f_add_assoc, ← f_add_assoc c (-c) (-1), f_add_neg_cancel, f_zero_add, f_add_neg_cancel]
  cases f_mul_eq_zero h0 with
  | inl h1 => exact Or.inl (f_eq_of_sub_eq_zero h1)
  | inr h1 => exact Or.inr (f_eq_of_sub_eq_zero (by change c + (-(-1)) = 0; rw [f_neg_neg]; exact h1))

def ofNatK {K : Type} [Field K] : Nat → K | 0 => 0 | n + 1 => ofNatK n + 1

private theorem ofNatK_add {K : Type} [Field K] (a b : Nat) : ofNatK (K := K) (a + b) = ofNatK (K := K) a + ofNatK (K := K) b := by
  induction b with
  | zero => change ofNatK (K := K) a = ofNatK (K := K) a + 0; rw [f_add_zero]
  | succ b ih => change ofNatK (K := K) (a + b) + 1 = ofNatK (K := K) a + (ofNatK (K := K) b + 1); rw [ih, f_add_assoc]

private theorem ofNatK_mul {K : Type} [Field K] (a b : Nat) : ofNatK (K := K) (a * b) = ofNatK (K := K) a * ofNatK (K := K) b := by
  induction b with
  | zero => change (0 : K) = ofNatK (K := K) a * 0; rw [f_mul_zero]
  | succ b ih =>
    have hmul : a * (b + 1) = a * b + a := rfl
    rw [hmul, ofNatK_add, ih]; change ofNatK (K := K) a * ofNatK (K := K) b + ofNatK (K := K) a = ofNatK (K := K) a * (ofNatK (K := K) b + 1)
    rw [f_mul_add, f_mul_one]

class CharZero (K : Type) [Field K] : Prop where
  nat_succ_ne_zero : ∀ (n : Nat), ofNatK (K := K) (n + 1) ≠ 0

private theorem ofNatK_inj {K : Type} [Field K] [CharZero K] {a b : Nat} (h : ofNatK (K := K) a = ofNatK (K := K) b) : a = b := by
  cases Classical.em (a < b) with
  | inl _ =>
    let k : Nat := b - a - 1; have hk : b = a + (k + 1) := (by omega); rw [hk, ofNatK_add] at h
    exact False.elim (CharZero.nat_succ_ne_zero k (f_add_left_cancel
      (by rw [f_add_zero]; exact h : ofNatK (K := K) a + 0 = ofNatK (K := K) a + ofNatK (K := K) (k + 1))).symm)
  | inr _ =>
    cases Classical.em (b < a) with
    | inl _ =>
      let k : Nat := a - b - 1; have hk : a = b + (k + 1) := (by omega); rw [hk, ofNatK_add] at h
      exact False.elim (CharZero.nat_succ_ne_zero k (f_add_left_cancel
        (by rw [f_add_zero]; exact h : ofNatK (K := K) b + ofNatK (K := K) (k + 1) = ofNatK (K := K) b + 0)))
    | inr _ => omega

private theorem two_ne_zero_of_charZero {K : Type} [Field K] [CharZero K] : (1 : K) + 1 ≠ 0 := by
  have h2 : ofNatK (K := K) 2 = 1 + 1 := by change (0 + 1) + 1 = 1 + 1; rw [f_zero_add]
  rw [← h2]; exact CharZero.nat_succ_ne_zero 1

-- Section 2: Concrete Rational Field `RatQ` via Quotient (pure Init)

structure RatRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

private theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with | zero => cases ha | succ a' => cases b with | zero => cases hb | succ b' => exact Nat.zero_lt_succ ((a' + 1) * b' + a')

private theorem int_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  match a, b with
  | Int.ofNat 0, _ => exact Or.inl rfl
  | _, Int.ofNat 0 => exact Or.inr rfl
  | Int.ofNat (m + 1), Int.ofNat (n + 1) =>
    have hp : (m + 1) * (n + 1) = Nat.succ ((m + 1) * n + m) := rfl
    change Int.ofNat ((m + 1) * (n + 1)) = Int.ofNat 0 at h; rw [hp] at h; injection h with h1; cases h1
  | Int.ofNat (m + 1), Int.negSucc n =>
    have hp : (m + 1) * (n + 1) = Nat.succ ((m + 1) * n + m) := rfl
    change Int.negOfNat ((m + 1) * (n + 1)) = Int.ofNat 0 at h; rw [hp] at h; cases h
  | Int.negSucc m, Int.ofNat (n + 1) =>
    have hp : (m + 1) * (n + 1) = Nat.succ ((m + 1) * n + m) := rfl
    change Int.negOfNat ((m + 1) * (n + 1)) = Int.ofNat 0 at h; rw [hp] at h; cases h
  | Int.negSucc m, Int.negSucc n =>
    have hp : (m + 1) * (n + 1) = Nat.succ ((m + 1) * n + m) := rfl
    change Int.ofNat ((m + 1) * (n + 1)) = Int.ofNat 0 at h; rw [hp] at h; injection h with h1; cases h1

private theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) + b = a := by omega
  have h2 : (a - b) * c + b * c = b * c := by rw [← Int.add_mul, hsub, h]
  have hz : (a - b) * c = 0 := by omega
  cases int_mul_eq_zero hz with | inl _ => omega | inr hc0 => exact False.elim (hc hc0)

private theorem int_ofNat_ne_zero {n : Nat} (hn : 0 < n) : Int.ofNat n ≠ 0 := by
  cases n with | zero => cases hn | succ _ => intro h; injection h with h1; cases h1
private theorem int_neg_mul (a b : Int) : (-a) * b = -(a * b) := by
  have hz : (-a) + a = 0 := (by omega)
  have h : (-a) * b + a * b = 0 := (by rw [← Int.add_mul, hz, Int.zero_mul])
  omega
private theorem int_mul_neg (a b : Int) : a * (-b) = -(a * b) := by rw [Int.mul_comm, int_neg_mul, Int.mul_comm]
private theorem int_mul_rcomm (a b c : Int) : a * b * c = a * c * b := by rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

def qRel (x y : RatRaw) : Prop := x.num * Int.ofNat y.den = y.num * Int.ofNat x.den

private theorem qRel_symm {x y : RatRaw} (h : qRel x y) : qRel y x := Eq.symm h

private theorem qRel_trans {x y z : RatRaw} (hxy : qRel x y) (hyz : qRel y z) : qRel x z := by
  unfold qRel at hxy hyz ⊢; apply int_mul_right_cancel (int_ofNat_ne_zero y.den_pos)
  rw [int_mul_rcomm x.num (Int.ofNat z.den) (Int.ofNat y.den), hxy,
    int_mul_rcomm y.num (Int.ofNat x.den) (Int.ofNat z.den), hyz, int_mul_rcomm z.num (Int.ofNat y.den) (Int.ofNat x.den)]

instance qSetoid : Setoid RatRaw where
  r := qRel
  iseqv := ⟨fun (_ : RatRaw) => rfl, fun h => qRel_symm h, qRel_trans⟩
abbrev RatQ : Type := Quotient qSetoid

private def rawZero : RatRaw := ⟨0, 1, Nat.zero_lt_succ 0⟩
private def rawOne : RatRaw := ⟨1, 1, Nat.zero_lt_succ 0⟩
private def rawNeg (x : RatRaw) : RatRaw := ⟨-x.num, x.den, x.den_pos⟩
private def rawAdd (x y : RatRaw) : RatRaw := ⟨x.num * Int.ofNat y.den + y.num * Int.ofNat x.den, x.den * y.den, nat_mul_pos x.den_pos y.den_pos⟩
private def rawMul (x y : RatRaw) : RatRaw := ⟨x.num * y.num, x.den * y.den, nat_mul_pos x.den_pos y.den_pos⟩
private def rawInv (x : RatRaw) : RatRaw := match x.num with
  | Int.ofNat 0 => rawZero | Int.ofNat (n + 1) => ⟨Int.ofNat x.den, n + 1, Nat.zero_lt_succ n⟩ | Int.negSucc n => ⟨-(Int.ofNat x.den), n + 1, Nat.zero_lt_succ n⟩

private theorem rawAdd_comm (x y : RatRaw) : qRel (rawAdd x y) (rawAdd y x) := by
  unfold qRel rawAdd
  have hn : x.num * Int.ofNat y.den + y.num * Int.ofNat x.den = y.num * Int.ofNat x.den + x.num * Int.ofNat y.den := Int.add_comm _ _
  have hd : Int.ofNat (y.den * x.den) = Int.ofNat (x.den * y.den) := by have hnat : y.den * x.den = x.den * y.den := Nat.mul_comm y.den x.den; rw [hnat]
  rw [hn, hd]

private theorem rawAdd_wd_left {x₁ x₂ : RatRaw} (y : RatRaw) (h : qRel x₁ x₂) : qRel (rawAdd x₁ y) (rawAdd x₂ y) := by
  unfold qRel at h; unfold qRel rawAdd
  change (x₁.num * Int.ofNat y.den + y.num * Int.ofNat x₁.den) * (Int.ofNat x₂.den * Int.ofNat y.den) =
    (x₂.num * Int.ofNat y.den + y.num * Int.ofNat x₂.den) * (Int.ofNat x₁.den * Int.ofNat y.den)
  rw [Int.add_mul, Int.add_mul]
  have t1 : (x₁.num * Int.ofNat y.den) * (Int.ofNat x₂.den * Int.ofNat y.den) = (x₂.num * Int.ofNat y.den) * (Int.ofNat x₁.den * Int.ofNat y.den) := by
    rw [← Int.mul_assoc, int_mul_rcomm x₁.num (Int.ofNat y.den) (Int.ofNat x₂.den), h, int_mul_rcomm x₂.num (Int.ofNat x₁.den) (Int.ofNat y.den), Int.mul_assoc]
  have t2 : (y.num * Int.ofNat x₁.den) * (Int.ofNat x₂.den * Int.ofNat y.den) = (y.num * Int.ofNat x₂.den) * (Int.ofNat x₁.den * Int.ofNat y.den) := by
    rw [← Int.mul_assoc, int_mul_rcomm y.num (Int.ofNat x₁.den) (Int.ofNat x₂.den), Int.mul_assoc]
  rw [t1, t2]

private theorem rawAdd_wd {x₁ x₂ y₁ y₂ : RatRaw} (hx : qRel x₁ x₂) (hy : qRel y₁ y₂) : qRel (rawAdd x₁ y₁) (rawAdd x₂ y₂) :=
  qRel_trans (rawAdd_wd_left y₁ hx) (qRel_trans (rawAdd_comm x₂ y₁) (qRel_trans (rawAdd_wd_left x₂ hy) (rawAdd_comm y₂ x₂)))

private theorem rawMul_comm (x y : RatRaw) : qRel (rawMul x y) (rawMul y x) := by
  change (x.num * y.num) * Int.ofNat (y.den * x.den) = (y.num * x.num) * Int.ofNat (x.den * y.den)
  have hnat : y.den * x.den = x.den * y.den := Nat.mul_comm y.den x.den
  rw [Int.mul_comm x.num y.num, hnat]

private theorem rawMul_wd_left {x₁ x₂ : RatRaw} (y : RatRaw) (h : qRel x₁ x₂) : qRel (rawMul x₁ y) (rawMul x₂ y) := by
  unfold qRel at h; unfold qRel rawMul
  change (x₁.num * y.num) * (Int.ofNat x₂.den * Int.ofNat y.den) = (x₂.num * y.num) * (Int.ofNat x₁.den * Int.ofNat y.den)
  rw [← Int.mul_assoc, int_mul_rcomm x₁.num y.num (Int.ofNat x₂.den), h, int_mul_rcomm x₂.num (Int.ofNat x₁.den) y.num, Int.mul_assoc]

private theorem rawMul_wd {x₁ x₂ y₁ y₂ : RatRaw} (hx : qRel x₁ x₂) (hy : qRel y₁ y₂) : qRel (rawMul x₁ y₁) (rawMul x₂ y₂) :=
  qRel_trans (rawMul_wd_left y₁ hx) (qRel_trans (rawMul_comm x₂ y₁) (qRel_trans (rawMul_wd_left x₂ hy) (rawMul_comm y₂ x₂)))

private theorem rawMul_assoc (x y z : RatRaw) : qRel (rawMul (rawMul x y) z) (rawMul x (rawMul y z)) := by
  change ((x.num * y.num) * z.num) * Int.ofNat (x.den * (y.den * z.den)) = (x.num * (y.num * z.num)) * Int.ofNat ((x.den * y.den) * z.den)
  have hnat : x.den * (y.den * z.den) = x.den * y.den * z.den := (Nat.mul_assoc x.den y.den z.den).symm
  rw [Int.mul_assoc x.num y.num z.num, hnat]

private theorem rawOne_mul (x : RatRaw) : qRel (rawMul rawOne x) x := by
  unfold qRel rawMul rawOne
  change ((1 : Int) * x.num) * Int.ofNat x.den = x.num * Int.ofNat (1 * x.den)
  have hnat : 1 * x.den = x.den := Nat.one_mul x.den
  rw [Int.one_mul, hnat]

private theorem rawMul_inv_of_ne {x : RatRaw} (hx : x.num ≠ 0) : qRel (rawMul x (rawInv x)) rawOne := by
  unfold qRel rawMul rawInv rawOne
  cases hnum : x.num with
  | ofNat m => cases m with | zero => exact False.elim (hx hnum) | succ m' =>
    change (Int.ofNat (m' + 1) * Int.ofNat x.den) * 1 = 1 * Int.ofNat (x.den * (m' + 1)); rw [Int.mul_one, Int.one_mul, Int.mul_comm]; rfl
  | negSucc m' =>
    change (Int.negSucc m' * -(Int.ofNat x.den)) * 1 = 1 * Int.ofNat (x.den * (m' + 1))
    have hneg : Int.negSucc m' = -(Int.ofNat (m' + 1)) := rfl; rw [hneg, int_neg_mul, int_mul_neg]
    have hnn : -(-(Int.ofNat (m' + 1) * Int.ofNat x.den)) = Int.ofNat (m' + 1) * Int.ofNat x.den := (by omega)
    rw [hnn, Int.mul_one, Int.one_mul, Int.mul_comm]; rfl

private theorem rawInv_wd {x y : RatRaw} (h : qRel x y) : qRel (rawInv x) (rawInv y) := by
  cases Classical.em (x.num = 0) with
  | inl hx0 =>
    have hyz : y.num * Int.ofNat x.den = 0 := by unfold qRel at h; rw [hx0, Int.zero_mul] at h; exact h.symm
    have hy0 : y.num = 0 := by cases int_mul_eq_zero hyz with | inl hy => exact hy | inr hd => exact False.elim (int_ofNat_ne_zero x.den_pos hd)
    unfold rawInv; rw [hx0, hy0]; rfl
  | inr hx =>
    have hy : y.num ≠ 0 := by
      intro hy0; have hxz : x.num * Int.ofNat y.den = 0 := by unfold qRel at h; rw [hy0, Int.zero_mul] at h; exact h
      cases int_mul_eq_zero hxz with | inl hx0 => exact hx hx0 | inr hd => exact int_ofNat_ne_zero y.den_pos hd
    exact qRel_trans (qRel_symm (qRel_trans (rawMul_comm (rawInv x) rawOne) (rawOne_mul (rawInv x))))
      (qRel_trans (rawMul_wd rfl (qRel_symm (rawMul_inv_of_ne hy)))
        (qRel_trans (qRel_symm (rawMul_assoc (rawInv x) y (rawInv y)))
          (qRel_trans (rawMul_wd (rawMul_wd rfl (qRel_symm h)) rfl)
            (qRel_trans (rawMul_wd (qRel_trans (rawMul_comm (rawInv x) x) (rawMul_inv_of_ne hx)) rfl) (rawOne_mul (rawInv y))))))

private def qLift₂ (f : RatRaw → RatRaw → RatRaw)
    (hf : ∀ (a₁ a₂ b₁ b₂ : RatRaw), qRel a₁ b₁ → qRel a₂ b₂ → qRel (f a₁ a₂) (f b₁ b₂)) : RatQ → RatQ → RatQ :=
  Quotient.lift (fun (a : RatRaw) => Quotient.lift (fun (b : RatRaw) => Quotient.mk qSetoid (f a b))
      (fun (b₁ : RatRaw) (b₂ : RatRaw) (hb : qRel b₁ b₂) => Quotient.sound (hf a b₁ a b₂ rfl hb)))
    (fun (a₁ : RatRaw) (a₂ : RatRaw) (ha : qRel a₁ a₂) =>
      funext (fun (bq : RatQ) => Quotient.ind (motive := fun (q : RatQ) =>
        Quotient.lift (fun (b : RatRaw) => Quotient.mk qSetoid (f a₁ b))
          (fun (b₁ : RatRaw) (b₂ : RatRaw) (hb : qRel b₁ b₂) => Quotient.sound (hf a₁ b₁ a₁ b₂ rfl hb)) q =
        Quotient.lift (fun (b : RatRaw) => Quotient.mk qSetoid (f a₂ b))
          (fun (b₁ : RatRaw) (b₂ : RatRaw) (hb : qRel b₁ b₂) => Quotient.sound (hf a₂ b₁ a₂ b₂ rfl hb)) q)
        (fun (b : RatRaw) => Quotient.sound (hf a₁ b a₂ b ha rfl)) bq))

private def qZero : RatQ := Quotient.mk qSetoid rawZero
private def qOne : RatQ := Quotient.mk qSetoid rawOne
private def qNeg : RatQ → RatQ := Quotient.lift (fun (x : RatRaw) => Quotient.mk qSetoid (rawNeg x))
  (fun (a : RatRaw) (b : RatRaw) (h : qRel a b) => by
    apply Quotient.sound; change qRel (rawNeg a) (rawNeg b); unfold qRel at h; unfold qRel rawNeg; rw [int_neg_mul, int_neg_mul, h])
private def qAdd : RatQ → RatQ → RatQ := qLift₂ rawAdd (fun _ _ _ _ hx hy => rawAdd_wd hx hy)
private def qMul : RatQ → RatQ → RatQ := qLift₂ rawMul (fun _ _ _ _ hx hy => rawMul_wd hx hy)
private def qInv : RatQ → RatQ := Quotient.lift (fun (x : RatRaw) => Quotient.mk qSetoid (rawInv x))
  (fun (a : RatRaw) (b : RatRaw) (h : qRel a b) => Quotient.sound (rawInv_wd h))

private theorem qAdd_assoc (a b c : RatQ) : qAdd (qAdd a b) c = qAdd a (qAdd b c) := by
  refine Quotient.ind (motive := fun (q : RatQ) => qAdd (qAdd q b) c = qAdd q (qAdd b c)) (fun (x : RatRaw) => ?_) a
  refine Quotient.ind (motive := fun (r : RatQ) => qAdd (qAdd (Quotient.mk qSetoid x) r) c = qAdd (Quotient.mk qSetoid x) (qAdd r c)) (fun (y : RatRaw) => ?_) b
  refine Quotient.ind (motive := fun (s : RatQ) => qAdd (qAdd (Quotient.mk qSetoid x) (Quotient.mk qSetoid y)) s = qAdd (Quotient.mk qSetoid x) (qAdd (Quotient.mk qSetoid y) s)) (fun (z : RatRaw) => ?_) c
  change Quotient.mk qSetoid (rawAdd (rawAdd x y) z) = Quotient.mk qSetoid (rawAdd x (rawAdd y z))
  apply Quotient.sound; change qRel (rawAdd (rawAdd x y) z) (rawAdd x (rawAdd y z)); unfold qRel rawAdd
  have hd : Int.ofNat (x.den * (y.den * z.den)) = Int.ofNat (x.den * y.den * z.den) := by
    have hn : x.den * (y.den * z.den) = x.den * y.den * z.den := (Nat.mul_assoc x.den y.den z.den).symm; rw [hn]
  have hnum : (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) * Int.ofNat z.den + z.num * (Int.ofNat x.den * Int.ofNat y.den) =
      x.num * (Int.ofNat y.den * Int.ofNat z.den) + (y.num * Int.ofNat z.den + z.num * Int.ofNat y.den) * Int.ofNat x.den := by
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc x.num, int_mul_rcomm y.num (Int.ofNat x.den) (Int.ofNat z.den),
      int_mul_rcomm z.num (Int.ofNat y.den) (Int.ofNat x.den), Int.mul_assoc z.num, Int.add_assoc]
  change ((x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) * Int.ofNat z.den +
      z.num * (Int.ofNat x.den * Int.ofNat y.den)) * Int.ofNat (x.den * (y.den * z.den)) =
    (x.num * (Int.ofNat y.den * Int.ofNat z.den) +
      (y.num * Int.ofNat z.den + z.num * Int.ofNat y.den) * Int.ofNat x.den) * Int.ofNat (x.den * y.den * z.den)
  rw [hd, hnum]

private theorem qMul_add (a b c : RatQ) : qMul a (qAdd b c) = qAdd (qMul a b) (qMul a c) := by
  refine Quotient.ind (motive := fun (q : RatQ) => qMul q (qAdd b c) = qAdd (qMul q b) (qMul q c)) (fun (x : RatRaw) => ?_) a
  refine Quotient.ind (motive := fun (r : RatQ) => qMul (Quotient.mk qSetoid x) (qAdd r c) = qAdd (qMul (Quotient.mk qSetoid x) r) (qMul (Quotient.mk qSetoid x) c)) (fun (y : RatRaw) => ?_) b
  refine Quotient.ind (motive := fun (s : RatQ) => qMul (Quotient.mk qSetoid x) (qAdd (Quotient.mk qSetoid y) s) = qAdd (qMul (Quotient.mk qSetoid x) (Quotient.mk qSetoid y)) (qMul (Quotient.mk qSetoid x) s)) (fun (z : RatRaw) => ?_) c
  change Quotient.mk qSetoid (rawMul x (rawAdd y z)) = Quotient.mk qSetoid (rawAdd (rawMul x y) (rawMul x z))
  apply Quotient.sound; change qRel (rawMul x (rawAdd y z)) (rawAdd (rawMul x y) (rawMul x z)); unfold qRel rawMul rawAdd
  let X : Int := Int.ofNat x.den; let Y : Int := Int.ofNat y.den; let Z : Int := Int.ofNat z.den
  change (x.num * (y.num * Z + z.num * Y)) * ((X * Y) * (X * Z)) = ((x.num * y.num) * (X * Z) + (x.num * z.num) * (X * Y)) * (X * (Y * Z))
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : (x.num * (y.num * Z)) * ((X * Y) * (X * Z)) = ((x.num * y.num) * (X * Z)) * (X * (Y * Z)) := by
    rw [← Int.mul_assoc x.num y.num Z, Int.mul_assoc (x.num * y.num) Z, Int.mul_assoc (x.num * y.num) (X * Z),
      Int.mul_comm Z ((X * Y) * (X * Z)), Int.mul_assoc (X * Y) (X * Z) Z, Int.mul_comm (X * Y) ((X * Z) * Z),
      Int.mul_assoc (X * Z) Z (X * Y), Int.mul_comm Z (X * Y), Int.mul_assoc X Y Z]
  have h2 : (x.num * (z.num * Y)) * ((X * Y) * (X * Z)) = ((x.num * z.num) * (X * Y)) * (X * (Y * Z)) := by
    rw [← Int.mul_assoc x.num z.num Y, Int.mul_assoc (x.num * z.num) Y, Int.mul_assoc (x.num * z.num) (X * Y),
      Int.mul_comm Y ((X * Y) * (X * Z)), Int.mul_assoc (X * Y) (X * Z) Y, Int.mul_comm (X * Z) Y,
      ← Int.mul_assoc Y X Z, Int.mul_comm Y X, Int.mul_assoc X Y Z]
  rw [h1, h2]

instance : Field RatQ where
  add := qAdd
  mul := qMul
  neg := qNeg
  zero := qZero
  one := qOne
  inv := qInv
  add_assoc := qAdd_assoc
  add_comm := fun a b =>
    Quotient.ind (motive := fun (q : RatQ) => qAdd q b = qAdd b q) (fun (x : RatRaw) =>
      Quotient.ind (motive := fun (r : RatQ) => qAdd (Quotient.mk qSetoid x) r = qAdd r (Quotient.mk qSetoid x)) (fun (y : RatRaw) => by
        change Quotient.mk qSetoid (rawAdd x y) = Quotient.mk qSetoid (rawAdd y x)
        exact Quotient.sound (rawAdd_comm x y)) b) a
  zero_add := fun a =>
    Quotient.ind (motive := fun (q : RatQ) => qAdd qZero q = q) (fun (x : RatRaw) => by
      change Quotient.mk qSetoid (rawAdd rawZero x) = Quotient.mk qSetoid x
      apply Quotient.sound; change qRel (rawAdd rawZero x) x; unfold qRel rawAdd rawZero
      change ((0 : Int) * Int.ofNat x.den + x.num * (1 : Int)) * Int.ofNat x.den = x.num * Int.ofNat (1 * x.den)
      have hd : (1 : Nat) * x.den = x.den := Nat.one_mul x.den
      rw [Int.zero_mul, Int.zero_add, Int.mul_one, hd]) a
  neg_add_cancel := fun a =>
    Quotient.ind (motive := fun (q : RatQ) => qAdd (qNeg q) q = qZero) (fun (x : RatRaw) => by
      change Quotient.mk qSetoid (rawAdd (rawNeg x) x) = Quotient.mk qSetoid rawZero
      apply Quotient.sound; change qRel (rawAdd (rawNeg x) x) rawZero; unfold qRel rawAdd rawNeg rawZero
      change ((-x.num) * Int.ofNat x.den + x.num * Int.ofNat x.den) * (1 : Int) = (0 : Int) * Int.ofNat (x.den * x.den)
      rw [int_neg_mul]
      have hz : -(x.num * Int.ofNat x.den) + x.num * Int.ofNat x.den = 0 := (by omega)
      rw [hz, Int.zero_mul, Int.zero_mul]) a
  mul_assoc := fun a b c =>
    Quotient.ind (motive := fun (q : RatQ) => qMul (qMul q b) c = qMul q (qMul b c)) (fun (x : RatRaw) =>
      Quotient.ind (motive := fun (r : RatQ) => qMul (qMul (Quotient.mk qSetoid x) r) c = qMul (Quotient.mk qSetoid x) (qMul r c)) (fun (y : RatRaw) =>
        Quotient.ind (motive := fun (s : RatQ) => qMul (qMul (Quotient.mk qSetoid x) (Quotient.mk qSetoid y)) s = qMul (Quotient.mk qSetoid x) (qMul (Quotient.mk qSetoid y) s)) (fun (z : RatRaw) => by
          change Quotient.mk qSetoid (rawMul (rawMul x y) z) = Quotient.mk qSetoid (rawMul x (rawMul y z))
          exact Quotient.sound (rawMul_assoc x y z)) c) b) a
  mul_comm := fun a b =>
    Quotient.ind (motive := fun (q : RatQ) => qMul q b = qMul b q) (fun (x : RatRaw) =>
      Quotient.ind (motive := fun (r : RatQ) => qMul (Quotient.mk qSetoid x) r = qMul r (Quotient.mk qSetoid x)) (fun (y : RatRaw) => by
        change Quotient.mk qSetoid (rawMul x y) = Quotient.mk qSetoid (rawMul y x)
        exact Quotient.sound (rawMul_comm x y)) b) a
  one_mul := fun a =>
    Quotient.ind (motive := fun (q : RatQ) => qMul qOne q = q) (fun (x : RatRaw) => by
      change Quotient.mk qSetoid (rawMul rawOne x) = Quotient.mk qSetoid x
      exact Quotient.sound (rawOne_mul x)) a
  mul_add := qMul_add
  one_ne_zero := by
    intro h; have hr : qRel rawOne rawZero := Quotient.exact h; unfold qRel rawOne rawZero at hr
    change (1 : Int) * (1 : Int) = (0 : Int) * (1 : Int) at hr; rw [Int.mul_one, Int.zero_mul] at hr; cases hr
  mul_inv_cancel := fun a =>
    Quotient.ind (motive := fun (q : RatQ) => q ≠ qZero → qMul q (qInv q) = qOne)
      (fun (x : RatRaw) (hxa : Quotient.mk qSetoid x ≠ qZero) => by
        have hx : x.num ≠ 0 := by
          intro h0; apply hxa; change Quotient.mk qSetoid x = Quotient.mk qSetoid rawZero
          apply Quotient.sound; change qRel x rawZero; unfold qRel rawZero
          change x.num * (1 : Int) = (0 : Int) * Int.ofNat x.den
          rw [h0, Int.zero_mul, Int.zero_mul]
        change Quotient.mk qSetoid (rawMul x (rawInv x)) = Quotient.mk qSetoid rawOne
        exact Quotient.sound (rawMul_inv_of_ne hx)) a

private theorem ofNatK_ratQ_eq (n : Nat) : ofNatK (K := RatQ) n = Quotient.mk qSetoid ⟨Int.ofNat n, 1, Nat.zero_lt_succ 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ofNatK (K := RatQ) n + 1 = Quotient.mk qSetoid ⟨Int.ofNat (n + 1), 1, Nat.zero_lt_succ 0⟩
    rw [ih]
    change Quotient.mk qSetoid (rawAdd ⟨Int.ofNat n, 1, Nat.zero_lt_succ 0⟩ rawOne) = Quotient.mk qSetoid ⟨Int.ofNat (n + 1), 1, Nat.zero_lt_succ 0⟩
    apply Quotient.sound; change qRel _ _; unfold qRel rawAdd rawOne
    change (Int.ofNat n * 1 + 1 * 1) * 1 = Int.ofNat (n + 1) * 1
    have hnat : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl; rw [hnat]; omega

instance : CharZero RatQ where
  nat_succ_ne_zero (n : Nat) := by
    rw [ofNatK_ratQ_eq (n + 1)]; intro h
    have hr : qRel ⟨Int.ofNat (n + 1), 1, Nat.zero_lt_succ 0⟩ rawZero := Quotient.exact h; unfold qRel rawZero at hr
    change Int.ofNat (n + 1) * (1 : Int) = (0 : Int) * (1 : Int) at hr
    rw [Int.mul_one, Int.zero_mul] at hr; injection hr with hnat; cases hnat

-- Section 3: Finite-Dimensional Evolution Algebras, Bases, and Digraphs

abbrev Vec (K : Type) (n : Nat) : Type := Fin n → K
def vzero {K : Type} [Field K] {n : Nat} : Vec K n := fun (_ : Fin n) => 0
def vadd {K : Type} [Field K] {n : Nat} (u v : Vec K n) : Vec K n := fun (i : Fin n) => u i + v i
def vsmul {K : Type} [Field K] {n : Nat} (c : K) (u : Vec K n) : Vec K n := fun (i : Fin n) => c * u i
private theorem vec_eq_at {α : Type} {β : Type} {f g : α → β} (h : f = g) (a : α) : f a = g a := by rw [h]
private def finZero {n : Nat} : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
private def finSucc {n : Nat} (i : Fin n) : Fin (n + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def sumFin {K : Type} [Field K] : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0 | _ + 1, f => f finZero + sumFin (fun (i : Fin _) => f (finSucc i))
def vsum {K : Type} [Field K] {n m : Nat} (f : Fin n → Vec K m) : Vec K m := fun (j : Fin m) => sumFin (fun (i : Fin n) => f i j)

private theorem sumFin_zero {K : Type} [Field K] : ∀ {n : Nat}, sumFin (K := K) (fun (_ : Fin n) => (0 : K)) = 0
  | 0 => rfl | _ + 1 => by change (0 : K) + sumFin (K := K) (fun (_ : Fin _) => (0 : K)) = 0; rw [sumFin_zero, f_zero_add]

private theorem sumFin_sub {K : Type} [Field K] : ∀ {n : Nat} (f g : Fin n → K), sumFin (fun (i : Fin n) => f i - g i) = sumFin f - sumFin g
  | 0, _, _ => (f_add_neg_cancel (0 : K)).symm
  | _ + 1, f, g => by
    change (f finZero - g finZero) + sumFin (fun (j : Fin _) => f (finSucc j) - g (finSucc j)) =
      (f finZero + sumFin (fun (j : Fin _) => f (finSucc j))) - (g finZero + sumFin (fun (j : Fin _) => g (finSucc j)))
    rw [sumFin_sub (fun (j : Fin _) => f (finSucc j)) (fun (j : Fin _) => g (finSucc j))]
    change (f finZero + -g finZero) + (sumFin (fun (j : Fin _) => f (finSucc j)) + -sumFin (fun (j : Fin _) => g (finSucc j))) =
      (f finZero + sumFin (fun (j : Fin _) => f (finSucc j))) + -(g finZero + sumFin (fun (j : Fin _) => g (finSucc j)))
    rw [f_neg_add, f_add_assoc (f finZero), ← f_add_assoc (-g finZero), f_add_comm (-g finZero), f_add_assoc (sumFin _), ← f_add_assoc (f finZero)]

private theorem sumFin_single {K : Type} [Field K] : ∀ {n : Nat} (i : Fin n) (f : Fin n → K), (∀ (j : Fin n), j ≠ i → f j = 0) → sumFin f = f i
  | 0, i, _, _ => False.elim (Nat.not_lt_zero i.val i.isLt)
  | n + 1, i, f, h => by
    cases hi : i.val with
    | zero =>
      have hi0 : i = finZero := Fin.ext hi; rw [hi0]
      have hz : (fun (j : Fin n) => f (finSucc j)) = (fun (_ : Fin n) => (0 : K)) := by
        funext j; apply h (finSucc j); intro hjeq; have hv : (finSucc j).val = (finZero (n := n)).val := (by rw [hjeq, hi0]); change j.val + 1 = 0 at hv; omega
      change f finZero + sumFin (fun (j : Fin n) => f (finSucc j)) = f finZero; rw [hz, sumFin_zero, f_add_zero]
    | succ k =>
      let i' : Fin n := ⟨k, by omega⟩; have hisucc : finSucc i' = i := Fin.ext (by change k + 1 = i.val; exact hi.symm)
      have h0 : f finZero = 0 := by apply h finZero; intro h0eq; have hv : (finZero (n := n)).val = i.val := (by rw [h0eq]); change 0 = i.val at hv; omega
      have hih : sumFin (fun (j : Fin n) => f (finSucc j)) = f (finSucc i') := by
        apply sumFin_single i' (fun (j : Fin n) => f (finSucc j)); intro j hj
        apply h (finSucc j); intro hjeq; apply hj; apply Fin.ext; have hv : (finSucc j).val = i.val := (by rw [hjeq]); change j.val + 1 = i.val at hv; change j.val = k; omega
      change f finZero + sumFin (fun (j : Fin n) => f (finSucc j)) = f i; rw [h0, f_zero_add, hih, hisucc]

private theorem vsum_single {K : Type} [Field K] {n m : Nat} (i : Fin n) (f : Fin n → Vec K m)
    (h : ∀ (j : Fin n), j ≠ i → f j = vzero) : vsum f = f i := by
  funext r; apply sumFin_single i (fun (j : Fin n) => f j r); intro j hj; have hzero : f j = vzero := h j hj; rw [hzero]; rfl

private def natEqBool : Nat → Nat → Bool
  | 0, 0 => true | _ + 1, 0 => false | 0, _ + 1 => false | a + 1, b + 1 => natEqBool a b
private theorem natEqBool_refl (a : Nat) : natEqBool a a = true := by induction a with | zero => rfl | succ _ ih => exact ih
private theorem natEqBool_ne {a b : Nat} (h : a ≠ b) : natEqBool a b = false := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (h rfl)
    | succ _ => rfl
  | succ _ ih =>
    cases b with
    | zero => rfl
    | succ _ => exact ih (fun hab => h (by rw [hab]))
private abbrev boolSelect {K : Type} (t f : K) : Bool → K | true => t | false => f
def stdBasis {K : Type} [Field K] {n : Nat} (i j : Fin n) : K := boolSelect 1 0 (natEqBool i.val j.val)

private theorem vsum_stdBasis {K : Type} [Field K] {n : Nat} (c : Fin n → K) :
    vsum (fun (i : Fin n) => vsmul (c i) (stdBasis i)) = c := by
  funext r
  have hsingle : sumFin (fun (i : Fin n) => c i * stdBasis (K := K) i r) = c r * stdBasis (K := K) r r := by
    apply sumFin_single r; intro j hj; unfold stdBasis
    rw [natEqBool_ne (a := j.val) (b := r.val) (fun hv => hj (Fin.ext hv))]
    dsimp only [boolSelect]; exact f_mul_zero (c j)
  change sumFin (fun (i : Fin n) => c i * stdBasis (K := K) i r) = c r
  rw [hsingle]; unfold stdBasis; rw [natEqBool_refl]; dsimp only [boolSelect]; rw [f_mul_one]

private theorem stdBasis_mul_ne {K : Type} [Field K] {n : Nat} {i j : Fin n} (hij : i ≠ j) (r : Fin n) :
    stdBasis (K := K) i r * stdBasis (K := K) j r = 0 := by
  cases Classical.em (i = r) with
  | inl hir =>
    unfold stdBasis
    rw [natEqBool_ne (a := j.val) (b := r.val) (fun hv => hij (by rw [hir]; exact (Fin.ext hv).symm))]
    dsimp only [boolSelect]; rw [f_mul_zero]
  | inr hir =>
    unfold stdBasis
    rw [natEqBool_ne (a := i.val) (b := r.val) (fun hv => hir (Fin.ext hv))]
    dsimp only [boolSelect]; rw [f_zero_mul]

structure Alg (K : Type) [Field K] (n : Nat) where
  mul : Vec K n → Vec K n → Vec K n
  add_mul : ∀ (x : Vec K n) (y : Vec K n) (z : Vec K n), mul (vadd x y) z = vadd (mul x z) (mul y z)
  mul_add : ∀ (x : Vec K n) (y : Vec K n) (z : Vec K n), mul x (vadd y z) = vadd (mul x y) (mul x z)
  smul_mul : ∀ (c : K) (x : Vec K n) (y : Vec K n), mul (vsmul c x) y = vsmul c (mul x y)
  mul_smul : ∀ (c : K) (x : Vec K n) (y : Vec K n), mul x (vsmul c y) = vsmul c (mul x y)

private theorem alg_mul_vzero {K : Type} [Field K] {n : Nat} (A : Alg K n) (x : Vec K n) : A.mul x vzero = vzero := by
  have hz : vzero (K := K) (n := n) = vsmul (0 : K) x := by funext i; change (0 : K) = 0 * x i; rw [f_zero_mul]
  rw [hz, A.mul_smul]; funext i; change 0 * A.mul x x i = 0 * x i; rw [f_zero_mul, f_zero_mul]

private theorem alg_mul_vsum_right {K : Type} [Field K] {n : Nat} (A : Alg K n) (x : Vec K n) :
    ∀ {m : Nat} (f : Fin m → Vec K n), A.mul x (vsum f) = vsum (fun (j : Fin m) => A.mul x (f j))
  | 0, _ => alg_mul_vzero A x
  | _ + 1, f => by
    have hsplit : vsum f = vadd (f finZero) (vsum (fun (j : Fin _) => f (finSucc j))) := rfl
    rw [hsplit, A.mul_add, alg_mul_vsum_right A x (fun (j : Fin _) => f (finSucc j))]; rfl

def LinearIndep {K : Type} [Field K] {n : Nat} (B : Fin n → Vec K n) : Prop :=
  ∀ (c : Fin n → K), vsum (fun (i : Fin n) => vsmul (c i) (B i)) = vzero → ∀ (i : Fin n), c i = 0
def Spans {K : Type} [Field K] {n : Nat} (B : Fin n → Vec K n) : Prop :=
  ∀ (v : Vec K n), ∃ (c : Fin n → K), v = vsum (fun (i : Fin n) => vsmul (c i) (B i))
def IsBasis {K : Type} [Field K] {n : Nat} (B : Fin n → Vec K n) : Prop := LinearIndep B ∧ Spans B
def IsNaturalBasis {K : Type} [Field K] {n : Nat} (A : Alg K n) (B : Fin n → Vec K n) : Prop :=
  IsBasis B ∧ ∀ (i : Fin n) (j : Fin n), i ≠ j → A.mul (B i) (B j) = vzero
def IsEvolutionAlgebra {K : Type} [Field K] {n : Nat} (A : Alg K n) : Prop := ∃ (B : Fin n → Vec K n), IsNaturalBasis A B
def AnnZero {K : Type} [Field K] {n : Nat} (A : Alg K n) : Prop :=
  ∀ (x : Vec K n), (∀ (y : Vec K n), A.mul x y = vzero) → x = vzero

private theorem annZero_imp_sq_ne_zero {K : Type} [Field K] {n : Nat} (A : Alg K n)
    (hann : AnnZero A) (B : Fin n → Vec K n) (hnat : IsNaturalBasis A B) (i : Fin n) : A.mul (B i) (B i) ≠ vzero := by
  intro hsq
  have hbi : ∀ (y : Vec K n), A.mul (B i) y = vzero := fun y => by
    cases hnat.1.2 y with | intro c hc =>
      rw [hc, alg_mul_vsum_right]
      have hterm : (fun (j : Fin n) => A.mul (B i) (vsmul (c j) (B j))) = (fun (_ : Fin n) => vzero (K := K) (n := n)) := by
        funext j; rw [A.mul_smul]
        cases Classical.em (j = i) with
        | inl hji => rw [hji, hsq]; funext r; change c i * 0 = 0; rw [f_mul_zero]
        | inr hji => rw [hnat.2 i j (fun h => hji h.symm)]; funext r; change c j * 0 = 0; rw [f_mul_zero]
      rw [hterm]; funext r; exact sumFin_zero
  have hb0 : B i = vzero := hann (B i) hbi
  have hzero : vsum (fun (j : Fin n) => vsmul (stdBasis (K := K) i j) (B j)) = vzero := by
    have hsingle : vsum (fun (j : Fin n) => vsmul (stdBasis (K := K) i j) (B j)) = vsmul (stdBasis (K := K) i i) (B i) := by
      apply vsum_single i; intro j hj; unfold stdBasis
      rw [natEqBool_ne (a := i.val) (b := j.val) (fun hv => hj (Fin.ext hv).symm)]
      dsimp only [boolSelect]; funext r; change (0 : K) * B j r = 0; rw [f_zero_mul]
    rw [hsingle, hb0]; funext r; change stdBasis (K := K) i i * 0 = 0; rw [f_mul_zero]
  have hc0 : stdBasis (K := K) i i = 0 := hnat.1.1 (stdBasis (K := K) i) hzero i
  unfold stdBasis at hc0; rw [natEqBool_refl] at hc0; dsimp only [boolSelect] at hc0; exact f_one_ne_zero hc0

def IsStructureMatrix {K : Type} [Field K] {n : Nat} (A : Alg K n) (B : Fin n → Vec K n) (ω : Fin n → Fin n → K) : Prop :=
  ∀ (i : Fin n), A.mul (B i) (B i) = vsum (fun (j : Fin n) => vsmul (ω i j) (B j))

private theorem structureMatrix_unique {K : Type} [Field K] {n : Nat} (A : Alg K n)
    {B : Fin n → Vec K n} (hb : IsBasis B) {ω₁ ω₂ : Fin n → Fin n → K}
    (h1 : IsStructureMatrix A B ω₁) (h2 : IsStructureMatrix A B ω₂) : ω₁ = ω₂ := by
  funext i
  have heq : vsum (fun (j : Fin n) => vsmul (ω₁ i j - ω₂ i j) (B j)) = vzero := by
    funext r
    have hmul : (fun (j : Fin n) => vsmul (ω₁ i j - ω₂ i j) (B j) r) = (fun (j : Fin n) => vsmul (ω₁ i j) (B j) r - vsmul (ω₂ i j) (B j) r) := by
      funext j; change (ω₁ i j + -(ω₂ i j)) * B j r = ω₁ i j * B j r + -(ω₂ i j * B j r); rw [f_add_mul, f_neg_mul]
    change sumFin (fun (j : Fin n) => vsmul (ω₁ i j - ω₂ i j) (B j) r) = 0
    rw [hmul, sumFin_sub]
    change vsum (fun (j : Fin n) => vsmul (ω₁ i j) (B j)) r - vsum (fun (j : Fin n) => vsmul (ω₂ i j) (B j)) r = 0
    rw [(vec_eq_at (h1 i) r).symm, (vec_eq_at (h2 i) r).symm]; exact f_add_neg_cancel (A.mul (B i) (B i) r)
  funext j; exact f_eq_of_sub_eq_zero (hb.1 (fun (j : Fin n) => ω₁ i j - ω₂ i j) heq j)

abbrev Digraph (n : Nat) : Type := Fin n → Fin n → Prop
def Gamma {K : Type} [Field K] {n : Nat} (A : Alg K n) (B : Fin n → Vec K n) : Digraph n :=
  fun (i j : Fin n) => ∃ (ω : Fin n → Fin n → K), IsStructureMatrix A B ω ∧ ω i j ≠ 0

private theorem gamma_iff_of_mat {K : Type} [Field K] {n : Nat} (A : Alg K n) {B : Fin n → Vec K n}
    (hb : IsBasis B) {ω : Fin n → Fin n → K} (hm : IsStructureMatrix A B ω) (i j : Fin n) : Gamma A B i j ↔ ω i j ≠ 0 :=
  ⟨fun hg => match hg with | ⟨ω', hω'⟩ => by rw [structureMatrix_unique A hb hω'.1 hm] at hω'; exact hω'.2, fun hne => ⟨ω, hm, hne⟩⟩

inductive Dir where | fwd : Dir | bwd : Dir
def dirWeight : Dir → Int | Dir.fwd => 1 | Dir.bwd => -1
structure EdgeStep {n : Nat} (G : Digraph n) (u v : Fin n) where
  dir : Dir
  valid : match dir with | Dir.fwd => G u v | Dir.bwd => G v u
inductive Walk {n : Nat} (G : Digraph n) : Fin n → Fin n → Type where
  | nil (u : Fin n) : Walk G u u
  | cons {u v w : Fin n} (e : EdgeStep G u v) (rest : Walk G v w) : Walk G u w
def walkWeight {n : Nat} {G : Digraph n} : ∀ {u v : Fin n}, Walk G u v → Int
  | _, _, Walk.nil _ => 0 | _, _, Walk.cons e rest => dirWeight e.dir + walkWeight rest
def walkLen {n : Nat} {G : Digraph n} : ∀ {u v : Fin n}, Walk G u v → Nat
  | _, _, Walk.nil _ => 0 | _, _, Walk.cons _ rest => 1 + walkLen rest
def walkVerts {n : Nat} {G : Digraph n} : ∀ {u v : Fin n}, Walk G u v → List (Fin n)
  | _, _, Walk.nil _ => [] | _, _, Walk.cons (v := next) _ rest => next :: walkVerts rest
def notInList {α : Type} (x : α) : List α → Prop | [] => True | y :: ys => x ≠ y ∧ notInList x ys
def listNodup {α : Type} : List α → Prop | [] => True | x :: xs => notInList x xs ∧ listNodup xs
def IsSimpleCycle {n : Nat} {G : Digraph n} {u : Fin n} (w : Walk G u u) : Prop := 3 ≤ walkLen w ∧ listNodup (walkVerts w)
def IsGraphBalance {n : Nat} (G : Digraph n) (b : Nat) : Prop :=
  (∀ (u : Fin n) (w : Walk G u u), Int.ofNat b ∣ walkWeight w) ∧ (∀ (d : Nat), (∀ (u : Fin n) (w : Walk G u u), Int.ofNat d ∣ walkWeight w) → d ∣ b)
def IsSimpleCycleBalance {n : Nat} (G : Digraph n) (b : Nat) : Prop :=
  (∀ (u : Fin n) (w : Walk G u u), IsSimpleCycle w → Int.ofNat b ∣ walkWeight w) ∧
  (∀ (d : Nat), (∀ (u : Fin n) (w : Walk G u u), IsSimpleCycle w → Int.ofNat d ∣ walkWeight w) → d ∣ b)

private theorem int_ofNat_dvd {d b : Nat} (h : Int.ofNat d ∣ Int.ofNat b) : d ∣ b := by
  cases h with | intro k hk => cases k with
    | ofNat m => change Int.ofNat b = Int.ofNat (d * m) at hk; injection hk with hnat; exact ⟨m, hnat⟩
    | negSucc m => cases d with
      | zero => change Int.ofNat b = 0 * Int.negSucc m at hk; rw [Int.zero_mul] at hk; injection hk with hb0; rw [hb0]; exact ⟨0, rfl⟩
      | succ d' => have hp : (d' + 1) * (m + 1) = Nat.succ ((d' + 1) * m + d') := rfl; change Int.ofNat b = Int.negOfNat ((d' + 1) * (m + 1)) at hk; rw [hp] at hk; cases hk

private theorem simpleCycleBalance_of_witness {n : Nat} {G : Digraph n} (b : Nat)
    (hdvd : ∀ (u : Fin n) (w : Walk G u u), Int.ofNat b ∣ walkWeight w)
    (hwit : ∃ (u : Fin n) (w : Walk G u u), IsSimpleCycle w ∧ walkWeight w = Int.ofNat b) :
    IsGraphBalance G b ∧ IsSimpleCycleBalance G b := by
  cases hwit with | intro u hw => cases hw with | intro w hws =>
    exact ⟨⟨hdvd, fun d hd => int_ofNat_dvd (by rw [← hws.2]; exact hd u w)⟩,
           ⟨fun v c _ => hdvd v c, fun d hd => int_ofNat_dvd (by rw [← hws.2]; exact hd u w hws.1)⟩⟩

-- Section 4: Question 27 (`q:invariants`, 3rd subquestion) -- NEGATIVE

def vec4 {K : Type} (a b c d : K) (i : Fin 4) : K := match i.val with | 0 => a | 1 => b | 2 => c | _ => d
private theorem fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ (i : Fin 4), P i := by
  intro i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3 | ⟨_ + 4, hk⟩ => omega
private theorem funext4 {α : Type} {f g : Fin 4 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g :=
  funext (fin4_all h0 h1 h2 h3)

def algQ27 (K : Type) [Field K] : Alg K 4 where
  mul := fun (x y : Vec K 4) => vec4 (x 2 * y 2) (x 0 * y 0) (x 1 * y 1) (x 0 * y 0)
  add_mul := fun x y z => funext4 (f_add_mul (x 2) (y 2) (z 2)) (f_add_mul (x 0) (y 0) (z 0)) (f_add_mul (x 1) (y 1) (z 1)) (f_add_mul (x 0) (y 0) (z 0))
  mul_add := fun x y z => funext4 (f_mul_add (x 2) (y 2) (z 2)) (f_mul_add (x 0) (y 0) (z 0)) (f_mul_add (x 1) (y 1) (z 1)) (f_mul_add (x 0) (y 0) (z 0))
  smul_mul := fun c x y => funext4 (f_mul_assoc c (x 2) (y 2)) (f_mul_assoc c (x 0) (y 0)) (f_mul_assoc c (x 1) (y 1)) (f_mul_assoc c (x 0) (y 0))
  mul_smul := fun c x y => funext4
    (by change x 2 * (c * y 2) = c * (x 2 * y 2); rw [← f_mul_assoc, f_mul_comm (x 2) c, f_mul_assoc])
    (by change x 0 * (c * y 0) = c * (x 0 * y 0); rw [← f_mul_assoc, f_mul_comm (x 0) c, f_mul_assoc])
    (by change x 1 * (c * y 1) = c * (x 1 * y 1); rw [← f_mul_assoc, f_mul_comm (x 1) c, f_mul_assoc])
    (by change x 0 * (c * y 0) = c * (x 0 * y 0); rw [← f_mul_assoc, f_mul_comm (x 0) c, f_mul_assoc])

abbrev basisB1 (K : Type) [Field K] : Fin 4 → Vec K 4 := stdBasis
def basisB2 (K : Type) [Field K] (i : Fin 4) : Vec K 4 :=
  match i.val with | 0 => vec4 1 0 0 1 | 1 => vec4 0 1 0 0 | 2 => vec4 0 0 1 0 | _ => vec4 0 0 0 1

private theorem sumFin4_basisB2 {K : Type} [Field K] (c : Fin 4 → K) :
    vsum (fun (i : Fin 4) => vsmul (c i) (basisB2 K i)) = vec4 (c 0) (c 1) (c 2) (c 0 + c 3) := by
  apply funext4
  · change c 0 * 1 + (c 1 * 0 + (c 2 * 0 + (c 3 * 0 + 0))) = c 0; rw [f_mul_one, f_mul_zero, f_mul_zero, f_mul_zero, f_add_zero, f_add_zero, f_add_zero, f_add_zero]
  · change c 0 * 0 + (c 1 * 1 + (c 2 * 0 + (c 3 * 0 + 0))) = c 1; rw [f_mul_one, f_mul_zero, f_mul_zero, f_mul_zero, f_zero_add, f_add_zero, f_add_zero, f_add_zero]
  · change c 0 * 0 + (c 1 * 0 + (c 2 * 1 + (c 3 * 0 + 0))) = c 2; rw [f_mul_one, f_mul_zero, f_mul_zero, f_mul_zero, f_zero_add, f_zero_add, f_add_zero, f_add_zero]
  · change c 0 * 1 + (c 1 * 0 + (c 2 * 0 + (c 3 * 1 + 0))) = c 0 + c 3; rw [f_mul_one, f_mul_one, f_mul_zero, f_mul_zero, f_zero_add, f_zero_add, f_add_zero]

private theorem isNaturalBasis_B1 (K : Type) [Field K] : IsNaturalBasis (algQ27 K) (basisB1 K) :=
  ⟨⟨fun c hc i => by rw [vsum_stdBasis] at hc; rw [hc]; rfl, fun v => ⟨v, (vsum_stdBasis v).symm⟩⟩,
   fun _ _ hij => funext4 (stdBasis_mul_ne hij 2) (stdBasis_mul_ne hij 0) (stdBasis_mul_ne hij 1) (stdBasis_mul_ne hij 0)⟩

private theorem isNaturalBasis_B2 (K : Type) [Field K] : IsNaturalBasis (algQ27 K) (basisB2 K) := by
  constructor
  · constructor
    · intro c hc i; rw [sumFin4_basisB2] at hc
      have h0 : c 0 = 0 := vec_eq_at hc 0; have h1 : c 1 = 0 := vec_eq_at hc 1; have h2 : c 2 = 0 := vec_eq_at hc 2
      have h03 : c 0 + c 3 = 0 := vec_eq_at hc 3; rw [h0, f_zero_add] at h03
      revert i; exact fin4_all h0 h1 h2 h03
    · intro v; refine ⟨vec4 (v 0) (v 1) (v 2) (v 3 - v 0), ?_⟩; rw [sumFin4_basisB2]
      exact funext4 rfl rfl rfl (by change v 3 = v 0 + (v 3 + (-v 0)); rw [f_add_comm (v 3) (-v 0), ← f_add_assoc, f_add_neg_cancel, f_zero_add])
  · intro i j hij
    have hb0 : ∀ (x : Fin 4), basisB2 K x 0 = basisB1 K x 0 := fin4_all rfl rfl rfl rfl
    have hb1 : ∀ (x : Fin 4), basisB2 K x 1 = basisB1 K x 1 := fin4_all rfl rfl rfl rfl
    have hb2 : ∀ (x : Fin 4), basisB2 K x 2 = basisB1 K x 2 := fin4_all rfl rfl rfl rfl
    have hmul : (algQ27 K).mul (basisB2 K i) (basisB2 K j) = (algQ27 K).mul (basisB1 K i) (basisB1 K j) :=
      funext4
        (by change basisB2 K i 2 * basisB2 K j 2 = basisB1 K i 2 * basisB1 K j 2; rw [hb2 i, hb2 j])
        (by change basisB2 K i 0 * basisB2 K j 0 = basisB1 K i 0 * basisB1 K j 0; rw [hb0 i, hb0 j])
        (by change basisB2 K i 1 * basisB2 K j 1 = basisB1 K i 1 * basisB1 K j 1; rw [hb1 i, hb1 j])
        (by change basisB2 K i 0 * basisB2 K j 0 = basisB1 K i 0 * basisB1 K j 0; rw [hb0 i, hb0 j])
    rw [hmul]; exact (isNaturalBasis_B1 K).2 i j hij

private def matB1 (K : Type) [Field K] (i : Fin 4) : Fin 4 → K :=
  match i.val with | 0 => vec4 0 1 0 1 | 1 => vec4 0 0 1 0 | 2 => vec4 1 0 0 0 | _ => vec4 0 0 0 0
private def matB2 (K : Type) [Field K] (i : Fin 4) : Fin 4 → K :=
  match i.val with | 0 => vec4 0 1 0 1 | 1 => vec4 0 0 1 0 | 2 => vec4 1 0 0 (-1) | _ => vec4 0 0 0 0

private theorem isStructureMatrix_B1 (K : Type) [Field K] : IsStructureMatrix (algQ27 K) (basisB1 K) (matB1 K) := by
  apply fin4_all
  · rw [vsum_stdBasis]; exact funext4 (f_mul_zero (0 : K)) (f_mul_one (1 : K)) (f_mul_zero (0 : K)) (f_mul_one (1 : K))
  · rw [vsum_stdBasis]; exact funext4 (f_mul_zero (0 : K)) (f_mul_zero (0 : K)) (f_mul_one (1 : K)) (f_mul_zero (0 : K))
  · rw [vsum_stdBasis]; exact funext4 (f_mul_one (1 : K)) (f_mul_zero (0 : K)) (f_mul_zero (0 : K)) (f_mul_zero (0 : K))
  · rw [vsum_stdBasis]; exact funext4 (f_mul_zero (0 : K)) (f_mul_zero (0 : K)) (f_mul_zero (0 : K)) (f_mul_zero (0 : K))

private theorem isStructureMatrix_B2 (K : Type) [Field K] : IsStructureMatrix (algQ27 K) (basisB2 K) (matB2 K) := by
  apply fin4_all
  · rw [sumFin4_basisB2]; exact funext4 (f_mul_zero (0 : K)) (f_mul_one (1 : K)) (f_mul_zero (0 : K)) (by change (1 : K) * 1 = 0 + 1; rw [f_mul_one, f_zero_add])
  · rw [sumFin4_basisB2]; exact funext4 (f_mul_zero (0 : K)) (f_mul_zero (0 : K)) (f_mul_one (1 : K)) (by change (0 : K) * 0 = 0 + 0; rw [f_mul_zero, f_zero_add])
  · rw [sumFin4_basisB2]; exact funext4 (f_mul_one (1 : K)) (f_mul_zero (0 : K)) (f_mul_zero (0 : K)) (by change (0 : K) * 0 = 1 + (-1); rw [f_mul_zero, f_add_neg_cancel])
  · rw [sumFin4_basisB2]; exact funext4 (f_mul_zero (0 : K)) (f_mul_zero (0 : K)) (f_mul_zero (0 : K)) (by change (0 : K) * 0 = 0 + 0; rw [f_mul_zero, f_zero_add])

private def potQ27 : Fin 4 → Int | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 1 | ⟨_ + 4, _⟩ => 0

private theorem gamma_B1_edge_mod3 {K : Type} [Field K] {u v : Fin 4}
    (e : EdgeStep (Gamma (algQ27 K) (basisB1 K)) u v) : (3 : Int) ∣ (potQ27 v - potQ27 u - dirWeight e.dir) := by
  have hcheck : ∀ (a : Fin 4) (b : Fin 4), Gamma (algQ27 K) (basisB1 K) a b → (3 : Int) ∣ (potQ27 b - potQ27 a - 1) := by
    have iff1 := gamma_iff_of_mat (algQ27 K) (isNaturalBasis_B1 K).1 (isStructureMatrix_B1 K)
    apply fin4_all
    · apply fin4_all
      · exact fun h => False.elim ((iff1 0 0).mp h rfl)
      · exact fun _ => ⟨0, by decide⟩
      · exact fun h => False.elim ((iff1 0 2).mp h rfl)
      · exact fun _ => ⟨0, by decide⟩
    · apply fin4_all
      · exact fun h => False.elim ((iff1 1 0).mp h rfl)
      · exact fun h => False.elim ((iff1 1 1).mp h rfl)
      · exact fun _ => ⟨0, by decide⟩
      · exact fun h => False.elim ((iff1 1 3).mp h rfl)
    · apply fin4_all
      · exact fun _ => ⟨-1, by decide⟩
      · exact fun h => False.elim ((iff1 2 1).mp h rfl)
      · exact fun h => False.elim ((iff1 2 2).mp h rfl)
      · exact fun h => False.elim ((iff1 2 3).mp h rfl)
    · apply fin4_all
      · exact fun h => False.elim ((iff1 3 0).mp h rfl)
      · exact fun h => False.elim ((iff1 3 1).mp h rfl)
      · exact fun h => False.elim ((iff1 3 2).mp h rfl)
      · exact fun h => False.elim ((iff1 3 3).mp h rfl)
  cases e with | mk d hval => cases d with
    | fwd => exact hcheck u v hval
    | bwd => cases hcheck v u hval with | intro k hk => refine ⟨-k, ?_⟩; change potQ27 v - potQ27 u - (-1) = 3 * (-k); rw [int_mul_neg]; omega

private theorem gamma_B1_walk_mod3 {K : Type} [Field K] :
    ∀ {u v : Fin 4} (w : Walk (Gamma (algQ27 K) (basisB1 K)) u v), (3 : Int) ∣ (potQ27 v - potQ27 u - walkWeight w)
  | u, _, Walk.nil _ => ⟨0, by change potQ27 u - potQ27 u - 0 = 3 * 0; omega⟩
  | u, w, Walk.cons (v := v) e rest => by
    cases gamma_B1_walk_mod3 rest with | intro a ha => cases gamma_B1_edge_mod3 e with | intro b hb =>
      refine ⟨a + b, ?_⟩; change potQ27 w - potQ27 u - (dirWeight e.dir + walkWeight rest) = 3 * (a + b)
      have hmul : (3 : Int) * (a + b) = 3 * a + 3 * b := Int.mul_add 3 a b; omega

private theorem gamma_B1_balance {K : Type} [Field K] :
    IsGraphBalance (Gamma (algQ27 K) (basisB1 K)) 3 ∧ IsSimpleCycleBalance (Gamma (algQ27 K) (basisB1 K)) 3 := by
  apply simpleCycleBalance_of_witness 3
  · intro _ w; cases gamma_B1_walk_mod3 w with | intro k hk =>
      refine ⟨-k, ?_⟩; change walkWeight w = Int.ofNat 3 * (-k)
      have h3 : Int.ofNat 3 = (3 : Int) := rfl
      rw [h3, int_mul_neg]; omega
  · have iff1 := gamma_iff_of_mat (algQ27 K) (isNaturalBasis_B1 K).1 (isStructureMatrix_B1 K)
    let w : Walk (Gamma (algQ27 K) (basisB1 K)) 0 0 := Walk.cons ⟨Dir.fwd, (iff1 0 1).mpr f_one_ne_zero⟩
      (Walk.cons ⟨Dir.fwd, (iff1 1 2).mpr f_one_ne_zero⟩ (Walk.cons ⟨Dir.fwd, (iff1 2 0).mpr f_one_ne_zero⟩ (Walk.nil 0)))
    exact ⟨0, w, ⟨Nat.le_refl 3, ⟨⟨by decide, by decide, trivial⟩, ⟨by decide, trivial⟩, trivial, trivial⟩⟩, rfl⟩

private theorem gamma_B2_balance {K : Type} [Field K] :
    IsGraphBalance (Gamma (algQ27 K) (basisB2 K)) 1 ∧ IsSimpleCycleBalance (Gamma (algQ27 K) (basisB2 K)) 1 := by
  apply simpleCycleBalance_of_witness 1
  · intro _ w; exact ⟨walkWeight w, (Int.one_mul (walkWeight w)).symm⟩
  · have iff2 := gamma_iff_of_mat (algQ27 K) (isNaturalBasis_B2 K).1 (isStructureMatrix_B2 K)
    let w : Walk (Gamma (algQ27 K) (basisB2 K)) 0 0 := Walk.cons ⟨Dir.fwd, (iff2 0 3).mpr f_one_ne_zero⟩
      (Walk.cons ⟨Dir.bwd, (iff2 2 3).mpr f_neg_one_ne_zero⟩ (Walk.cons ⟨Dir.fwd, (iff2 2 0).mpr f_one_ne_zero⟩ (Walk.nil 0)))
    exact ⟨0, w, ⟨Nat.le_refl 3, ⟨⟨by decide, by decide, trivial⟩, ⟨by decide, trivial⟩, trivial, trivial⟩⟩, rfl⟩

theorem q27_balance_not_invariant (K : Type) [Field K] :
    ∃ (n : Nat) (A : Alg K n) (B1 : Fin n → Vec K n) (B2 : Fin n → Vec K n) (b1 : Nat) (b2 : Nat),
      IsNaturalBasis A B1 ∧ IsNaturalBasis A B2 ∧ ¬ AnnZero A ∧
      IsGraphBalance (Gamma A B1) b1 ∧ IsGraphBalance (Gamma A B2) b2 ∧
      IsSimpleCycleBalance (Gamma A B1) b1 ∧ IsSimpleCycleBalance (Gamma A B2) b2 ∧ b1 ≠ b2 := by
  refine ⟨4, algQ27 K, basisB1 K, basisB2 K, 3, 1, isNaturalBasis_B1 K, isNaturalBasis_B2 K, ?_,
    (gamma_B1_balance (K := K)).1, (gamma_B2_balance (K := K)).1,
    (gamma_B1_balance (K := K)).2, (gamma_B2_balance (K := K)).2, by decide⟩
  intro hann
  have he3z : ∀ (y : Vec K 4), (algQ27 K).mul (basisB1 K 3) y = vzero := fun y =>
    funext4 (f_zero_mul (y 2)) (f_zero_mul (y 0)) (f_zero_mul (y 1)) (f_zero_mul (y 0))
  exact f_one_ne_zero (vec_eq_at (hann (basisB1 K 3) he3z) 3)

theorem q27_balance_not_invariant_RatQ :
    ∃ (n : Nat) (A : Alg RatQ n) (B1 : Fin n → Vec RatQ n) (B2 : Fin n → Vec RatQ n) (b1 : Nat) (b2 : Nat),
      IsNaturalBasis A B1 ∧ IsNaturalBasis A B2 ∧ ¬ AnnZero A ∧
      IsGraphBalance (Gamma A B1) b1 ∧ IsGraphBalance (Gamma A B2) b2 ∧
      IsSimpleCycleBalance (Gamma A B1) b1 ∧ IsSimpleCycleBalance (Gamma A B2) b2 ∧ b1 ≠ b2 :=
  q27_balance_not_invariant RatQ

-- Section 5: Question 14 (`q:bases`, 3rd subquestion) -- POSITIVE

def vec2 {K : Type} (a b : K) (i : Fin 2) : K := match i.val with | 0 => a | _ => b
private theorem fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ (i : Fin 2), P i := by
  intro i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨_ + 2, hk⟩ => omega
private theorem funext2 {α : Type} {f g : Fin 2 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := funext (fin2_all h0 h1)
private theorem fin2_eq_or (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr rfl | ⟨_ + 2, hk⟩ => omega

def algA1 (K : Type) [Field K] : Alg K 2 where
  mul := fun (x y : Vec K 2) => vec2 0 (x 0 * y 0 + x 1 * y 1)
  add_mul := fun x y z => funext2 (f_zero_add (0 : K)).symm (by
    change (x 0 + y 0) * z 0 + (x 1 + y 1) * z 1 = (x 0 * z 0 + x 1 * z 1) + (y 0 * z 0 + y 1 * z 1)
    rw [f_add_mul, f_add_mul, f_add_assoc, ← f_add_assoc (y 0 * z 0) (x 1 * z 1),
      f_add_comm (y 0 * z 0) (x 1 * z 1), f_add_assoc (x 1 * z 1), ← f_add_assoc (x 0 * z 0)])
  mul_add := fun x y z => funext2 (f_zero_add (0 : K)).symm (by
    change x 0 * (y 0 + z 0) + x 1 * (y 1 + z 1) = (x 0 * y 0 + x 1 * y 1) + (x 0 * z 0 + x 1 * z 1)
    rw [f_mul_add, f_mul_add, f_add_assoc, ← f_add_assoc (x 0 * z 0) (x 1 * y 1),
      f_add_comm (x 0 * z 0) (x 1 * y 1), f_add_assoc (x 1 * y 1), ← f_add_assoc (x 0 * y 0)])
  smul_mul := fun c x y => funext2 (f_mul_zero c).symm (by
    change (c * x 0) * y 0 + (c * x 1) * y 1 = c * (x 0 * y 0 + x 1 * y 1); rw [f_mul_add, f_mul_assoc, f_mul_assoc])
  mul_smul := fun c x y => funext2 (f_mul_zero c).symm (by
    change x 0 * (c * y 0) + x 1 * (c * y 1) = c * (x 0 * y 0 + x 1 * y 1)
    rw [f_mul_add, ← f_mul_assoc, f_mul_comm (x 0) c, f_mul_assoc, ← f_mul_assoc (x 1), f_mul_comm (x 1) c, f_mul_assoc])

private theorem annZero_A1 (K : Type) [Field K] : AnnZero (algA1 K) := by
  intro x hx
  have hx0 : x 0 = 0 := by have h1 : x 0 * 1 + x 1 * 0 = 0 := vec_eq_at (hx (vec2 1 0)) 1; rw [f_mul_one, f_mul_zero, f_add_zero] at h1; exact h1
  have hx1 : x 1 = 0 := by have h1 : x 0 * 0 + x 1 * 1 = 0 := vec_eq_at (hx (vec2 0 1)) 1; rw [f_mul_zero, f_mul_one, f_zero_add] at h1; exact h1
  exact funext2 hx0 hx1

structure AlgAut {K : Type} [Field K] {n : Nat} (A : Alg K n) where
  toFun : Vec K n → Vec K n
  invFun : Vec K n → Vec K n
  left_inv : ∀ (x : Vec K n), invFun (toFun x) = x
  right_inv : ∀ (y : Vec K n), toFun (invFun y) = y
  map_add : ∀ (x : Vec K n) (y : Vec K n), toFun (vadd x y) = vadd (toFun x) (toFun y)
  map_smul : ∀ (c : K) (x : Vec K n), toFun (vsmul c x) = vsmul c (toFun x)
  map_mul : ∀ (x : Vec K n) (y : Vec K n), toFun (A.mul x y) = A.mul (toFun x) (toFun y)

private theorem algAut_ext {K : Type} [Field K] {n : Nat} {A : Alg K n} {φ ψ : AlgAut A} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ with | mk f1 g1 l1 _ _ _ _ => cases ψ with | mk f2 g2 _ r2 _ _ _ =>
    dsimp only at h
    have hg : g1 = g2 := funext (fun y => by
      have hy : f1 (g2 y) = f2 (g2 y) := by rw [h]
      calc g1 y = g1 (f2 (g2 y)) := by rw [r2 y]
        _ = g1 (f1 (g2 y)) := by rw [← hy]
        _ = g2 y := l1 (g2 y))
    cases h; cases hg; rfl

def autId (K : Type) [Field K] : AlgAut (algA1 K) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def autFlip (K : Type) [Field K] : AlgAut (algA1 K) where
  toFun := fun x => vec2 (-x 0) (x 1); invFun := fun x => vec2 (-x 0) (x 1)
  left_inv := fun x => funext2 (f_neg_neg (x 0)) rfl
  right_inv := fun x => funext2 (f_neg_neg (x 0)) rfl
  map_add := fun x y => funext2 (f_neg_add (x 0) (y 0)) rfl
  map_smul := fun c x => funext2 (f_mul_neg c (x 0)).symm rfl
  map_mul := fun x y => funext2 f_neg_zero (by change x 0 * y 0 + x 1 * y 1 = (-x 0) * (-y 0) + x 1 * y 1; rw [f_neg_mul, f_mul_neg, f_neg_neg])

private theorem aut_eq_id_or_flip {K : Type} [Field K] (φ : AlgAut (algA1 K)) : φ = autId K ∨ φ = autFlip K := by
  let e1 : Vec K 2 := vec2 1 0; let u : Vec K 2 := vec2 0 1
  have hu2 : (algA1 K).mul u u = u := funext2 rfl (by change (0 : K) * 0 + 1 * 1 = 1; rw [f_zero_mul, f_one_mul, f_zero_add])
  have he12 : (algA1 K).mul e1 e1 = u := funext2 rfl (by change (1 : K) * 1 + 0 * 0 = 1; rw [f_one_mul, f_zero_mul, f_add_zero])
  have he1u : (algA1 K).mul e1 u = vzero := funext2 rfl (by change (1 : K) * 0 + 0 * 1 = 0; rw [f_mul_zero, f_zero_mul, f_add_zero])
  have hphi_u_sq : φ.toFun u = (algA1 K).mul (φ.toFun u) (φ.toFun u) := by rw [← φ.map_mul, hu2]
  have ha : φ.toFun u 0 = 0 := vec_eq_at hphi_u_sq 0
  have hb_sq : φ.toFun u 1 = φ.toFun u 0 * φ.toFun u 0 + φ.toFun u 1 * φ.toFun u 1 := vec_eq_at hphi_u_sq 1
  rw [ha, f_zero_mul, f_zero_add] at hb_sq
  have hzero_map : φ.toFun vzero = vzero := by
    have hz : vzero (K := K) (n := 2) = vsmul (0 : K) u := funext (fun i => (f_zero_mul (u i)).symm)
    calc φ.toFun vzero = φ.toFun (vsmul (0 : K) u) := by rw [hz]
      _ = vsmul (0 : K) (φ.toFun u) := φ.map_smul 0 u
      _ = vzero := funext (fun i => f_zero_mul (φ.toFun u i))
  have hu_ne : φ.toFun u ≠ vzero := by
    intro hz; have hinv : φ.invFun (φ.toFun u) = φ.invFun vzero := by rw [hz]
    rw [φ.left_inv, ← hzero_map, φ.left_inv] at hinv; exact f_one_ne_zero (vec_eq_at hinv 1)
  have hb_ne : φ.toFun u 1 ≠ 0 := fun hb0 => hu_ne (funext2 ha hb0)
  have hb1 : φ.toFun u 1 = 1 := by
    have hmul : φ.toFun u 1 * (φ.toFun u 1 - 1) = 0 := by
      change φ.toFun u 1 * (φ.toFun u 1 + (-1)) = 0; rw [f_mul_add, f_mul_neg, f_mul_one, ← hb_sq, f_add_neg_cancel]
    cases f_mul_eq_zero hmul with | inl hz => exact False.elim (hb_ne hz) | inr h1 => exact f_eq_of_sub_eq_zero h1
  have hphi_u : φ.toFun u = u := funext2 ha hb1
  have hphi_e1u : (algA1 K).mul (φ.toFun e1) (φ.toFun u) = vzero := by rw [← φ.map_mul, he1u, hzero_map]
  have hd : φ.toFun e1 1 = 0 := by
    have h1 : φ.toFun e1 0 * φ.toFun u 0 + φ.toFun e1 1 * φ.toFun u 1 = 0 := vec_eq_at hphi_e1u 1
    rw [ha, hb1, f_mul_zero, f_zero_add, f_mul_one] at h1; exact h1
  have hc_sq : φ.toFun e1 0 * φ.toFun e1 0 = 1 := by
    have hsq : (algA1 K).mul (φ.toFun e1) (φ.toFun e1) = u := by rw [← φ.map_mul, he12, hphi_u]
    have h1 : φ.toFun e1 0 * φ.toFun e1 0 + φ.toFun e1 1 * φ.toFun e1 1 = 1 := vec_eq_at hsq 1
    rw [hd, f_mul_zero, f_add_zero] at h1; exact h1
  have hlin : ∀ (x : Vec K 2), φ.toFun x = vec2 (x 0 * φ.toFun e1 0) (x 1) := fun x => by
    have hx : x = vadd (vsmul (x 0) e1) (vsmul (x 1) u) := funext2
      (by change x 0 = x 0 * 1 + x 1 * 0; rw [f_mul_one, f_mul_zero, f_add_zero])
      (by change x 1 = x 0 * 0 + x 1 * 1; rw [f_mul_zero, f_mul_one, f_zero_add])
    calc φ.toFun x = φ.toFun (vadd (vsmul (x 0) e1) (vsmul (x 1) u)) := by rw [← hx]
      _ = vadd (vsmul (x 0) (φ.toFun e1)) (vsmul (x 1) u) := by rw [φ.map_add, φ.map_smul, φ.map_smul, hphi_u]
      _ = vec2 (x 0 * φ.toFun e1 0) (x 1) := funext2
          (by change x 0 * φ.toFun e1 0 + x 1 * 0 = x 0 * φ.toFun e1 0; rw [f_mul_zero, f_add_zero])
          (by change x 0 * φ.toFun e1 1 + x 1 * 1 = x 1; rw [hd, f_mul_zero, f_zero_add, f_mul_one])
  cases f_sq_eq_one hc_sq with
  | inl hc1 => exact Or.inl (algAut_ext (funext (fun x => by rw [hlin x, hc1]; exact funext2 (f_mul_one (x 0)) rfl)))
  | inr hcm1 => exact Or.inr (algAut_ext (funext (fun x => by rw [hlin x, hcm1]; exact funext2 (by change x 0 * -1 = -x 0; rw [f_mul_neg, f_mul_one]) rfl)))

def IsBijective {α : Type} {β : Type} (f : α → β) : Prop :=
  (∀ (a : α) (b : α), f a = f b → a = b) ∧ (∀ (b : β), ∃ (a : α), f a = b)

private theorem aut_bijective_bool (K : Type) [Field K] [CharZero K] :
    IsBijective (fun (b : Bool) => match b with | true => autId K | false => autFlip K) := by
  have hne : autId K ≠ autFlip K := by
    intro h; have h0 : (1 : K) = -(1 : K) := vec_eq_at (by rw [h] : (autId K).toFun (vec2 1 0) = (autFlip K).toFun (vec2 1 0)) 0
    have hz : (1 : K) + 1 = (-1) + 1 := by rw [← h0]
    rw [f_neg_add_cancel] at hz; exact two_ne_zero_of_charZero hz
  refine ⟨fun a b hab => ?_, fun φ => ?_⟩
  · cases a with
    | true => cases b with | true => rfl | false => exact False.elim (hne hab)
    | false => cases b with | true => exact False.elim (hne hab.symm) | false => rfl
  · cases aut_eq_id_or_flip φ with | inl h => exact ⟨true, h.symm⟩ | inr h => exact ⟨false, h.symm⟩

def basisBm (K : Type) [Field K] (m : Nat) (i : Fin 2) : Vec K 2 := match i.val with | 0 => vec2 1 (ofNatK m) | _ => vec2 (-(ofNatK m)) 1

private theorem sumFin2_basisBm {K : Type} [Field K] (m : Nat) (c : Fin 2 → K) :
    vsum (fun (i : Fin 2) => vsmul (c i) (basisBm K m i)) = vec2 (c 0 - c 1 * ofNatK m) (c 0 * ofNatK m + c 1) :=
  funext2 (by change c 0 * 1 + (c 1 * (-(ofNatK m)) + 0) = c 0 + -(c 1 * ofNatK m); rw [f_mul_one, f_add_zero, f_mul_neg])
    (by change c 0 * ofNatK m + (c 1 * 1 + 0) = c 0 * ofNatK m + c 1; rw [f_mul_one, f_add_zero])

private theorem isNaturalBasis_Bm {K : Type} [Field K] [CharZero K] (m : Nat) : IsNaturalBasis (algA1 K) (basisBm K m) := by
  let mk : K := ofNatK m; let d : K := ofNatK (K := K) (m * m + 1)
  have hd_ne : d ≠ 0 := CharZero.nat_succ_ne_zero (m * m)
  have hd_eq : 1 + mk * mk = d := by change 1 + ofNatK (K := K) m * ofNatK (K := K) m = ofNatK (K := K) (m * m) + 1; rw [ofNatK_mul, f_add_comm]
  constructor
  · constructor
    · intro c hc i; rw [sumFin2_basisBm] at hc
      have hc0_eq : c 0 = c 1 * mk := f_eq_of_sub_eq_zero (vec_eq_at hc 0)
      have h1 : c 0 * mk + c 1 = 0 := vec_eq_at hc 1; rw [hc0_eq] at h1
      have hd_mul : c 1 * d = 0 := by rw [← hd_eq, f_mul_add, f_mul_one, ← f_mul_assoc, f_add_comm]; exact h1
      have hc1 : c 1 = 0 := by cases f_mul_eq_zero hd_mul with | inl h => exact h | inr h => exact False.elim (hd_ne h)
      revert i; exact fin2_all (by rw [hc0_eq, hc1, f_zero_mul]) hc1
    · intro v; let invd : K := Field.inv d; let c0 : K := (v 0 + mk * v 1) * invd; let c1 : K := (-mk * v 0 + v 1) * invd
      refine ⟨vec2 c0 c1, ?_⟩; rw [sumFin2_basisBm]; have hd_inv : d * invd = 1 := f_mul_inv_cancel d hd_ne
      apply funext2
      · change v 0 = c0 + -(c1 * mk)
        have hnum : (v 0 + mk * v 1) + -(mk * (-mk * v 0 + v 1)) = v 0 * (1 + mk * mk) := by
          rw [f_mul_add, f_neg_mul, f_mul_neg, f_neg_add, f_neg_neg, f_add_cancel_mid2, ← f_mul_assoc, f_mul_comm (mk * mk) (v 0), f_mul_add, f_mul_one]
        have hc1 : c1 * mk = (mk * (-mk * v 0 + v 1)) * invd := by
          rw [f_mul_comm c1 mk]; change mk * ((-mk * v 0 + v 1) * invd) = (mk * (-mk * v 0 + v 1)) * invd; rw [← f_mul_assoc]
        have heq0 : c0 + -(c1 * mk) = v 0 := by
          rw [hc1, ← f_neg_mul]
          change (v 0 + mk * v 1) * invd + (-(mk * (-mk * v 0 + v 1))) * invd = v 0
          rw [← f_add_mul, hnum, hd_eq, f_mul_assoc, hd_inv, f_mul_one]
        exact heq0.symm
      · change v 1 = c0 * mk + c1
        have hnum : mk * (v 0 + mk * v 1) + (-mk * v 0 + v 1) = v 1 * (1 + mk * mk) := by
          rw [f_mul_add, f_neg_mul, f_cancel_add_neg, ← f_mul_assoc, f_mul_comm (mk * mk) (v 1), f_add_comm (v 1 * (mk * mk)) (v 1), f_mul_add, f_mul_one]
        have hc0 : c0 * mk = (mk * (v 0 + mk * v 1)) * invd := by
          rw [f_mul_comm c0 mk]; change mk * ((v 0 + mk * v 1) * invd) = (mk * (v 0 + mk * v 1)) * invd; rw [← f_mul_assoc]
        have heq1 : c0 * mk + c1 = v 1 := by
          rw [hc0]
          change (mk * (v 0 + mk * v 1)) * invd + (-mk * v 0 + v 1) * invd = v 1
          rw [← f_add_mul, hnum, hd_eq, f_mul_assoc, hd_inv, f_mul_one]
        exact heq1.symm
  · apply fin2_all
    · apply fin2_all
      · intro h; exact False.elim (h rfl)
      · intro _; exact funext2 rfl (by change (1 : K) * (-mk) + mk * 1 = 0; rw [f_one_mul, f_mul_one, f_neg_add_cancel])
    · apply fin2_all
      · intro _; exact funext2 rfl (by change (-mk) * 1 + 1 * mk = 0; rw [f_mul_one, f_one_mul, f_neg_add_cancel])
      · intro h; exact False.elim (h rfl)

def EquivBasis {K : Type} [Field K] {n : Nat} (B C : Fin n → Vec K n) : Prop :=
  ∃ (σ : Fin n → Fin n) (lam : Fin n → K), IsBijective σ ∧ (∀ (i : Fin n), lam i ≠ 0) ∧ (∀ (i : Fin n), C i = vsmul (lam i) (B (σ i)))
def EquivBasisModAut {K : Type} [Field K] {n : Nat} (A : Alg K n) (B C : Fin n → Vec K n) : Prop :=
  ∃ (φ : AlgAut A) (σ : Fin n → Fin n) (lam : Fin n → K), IsBijective σ ∧ (∀ (i : Fin n), lam i ≠ 0) ∧ (∀ (i : Fin n), C i = vsmul (lam i) (φ.toFun (B (σ i))))

private theorem equivBasis_imp_modAut {K : Type} [Field K] {n : Nat} {A : Alg K n} {B C : Fin n → Vec K n} (h : EquivBasis B C) : EquivBasisModAut A B C := by
  cases h with | intro σ hs => cases hs with | intro lam hlam =>
    exact ⟨⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, σ, lam, hlam.1, hlam.2.1, hlam.2.2⟩

private theorem nat_mul_ne_one {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (hne : m ≠ k) : k * m ≠ 1 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      cases m with
      | zero => omega
      | succ m' =>
        cases m' with
        | zero => exact False.elim (hne rfl)
        | succ m'' => intro hm1; have h1 : 1 * (m'' + 2) = m'' + 2 := Nat.one_mul (m'' + 2); rw [h1] at hm1; omega
    | succ k'' =>
      cases m with
      | zero => omega
      | succ m' => intro hm1; have hp : (k'' + 2) * (m' + 1) = (k'' + 2) * m' + (k'' + 2) := rfl; rw [hp] at hm1; omega

private theorem basisBm_pairwise_inequiv_mod_aut {K : Type} [Field K] [CharZero K]
    (m k : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) (hne : m ≠ k) : ¬ EquivBasisModAut (algA1 K) (basisBm K m) (basisBm K k) := by
  intro heq
  cases heq with | intro φ h1 => cases h1 with | intro σ h2 => cases h2 with | intro lam hprops =>
    have hc0 : basisBm K k 0 = vsmul (lam 0) (φ.toFun (basisBm K m (σ 0))) := hprops.2.2 0
    have h0_coord : (1 : K) = lam 0 * φ.toFun (basisBm K m (σ 0)) 0 := vec_eq_at hc0 0
    have h1_coord : ofNatK (K := K) k = lam 0 * φ.toFun (basisBm K m (σ 0)) 1 := vec_eq_at hc0 1
    cases aut_eq_id_or_flip φ with
    | inl hid =>
      rw [hid] at h0_coord h1_coord
      cases fin2_eq_or (σ 0) with
      | inl hs0 =>
        rw [hs0] at h0_coord h1_coord
        change (1 : K) = lam 0 * 1 at h0_coord; change ofNatK (K := K) k = lam 0 * ofNatK (K := K) m at h1_coord
        rw [f_mul_one] at h0_coord; rw [← h0_coord, f_one_mul] at h1_coord; exact hne (ofNatK_inj h1_coord).symm
      | inr hs1 =>
        rw [hs1] at h0_coord h1_coord
        change (1 : K) = lam 0 * (-(ofNatK (K := K) m)) at h0_coord; change ofNatK (K := K) k = lam 0 * 1 at h1_coord
        rw [f_mul_one] at h1_coord; rw [← h1_coord, f_mul_neg, ← ofNatK_mul] at h0_coord
        have hz : ofNatK (K := K) (k * m + 1) = 0 := by
          have ha : ofNatK (K := K) (k * m + 1) = ofNatK (K := K) (k * m) + 1 := rfl; rw [ha, h0_coord, f_add_neg_cancel]
        exact CharZero.nat_succ_ne_zero (k * m) hz
    | inr hflip =>
      rw [hflip] at h0_coord h1_coord
      cases fin2_eq_or (σ 0) with
      | inl hs0 =>
        rw [hs0] at h0_coord h1_coord
        change (1 : K) = lam 0 * (-1) at h0_coord; change ofNatK (K := K) k = lam 0 * ofNatK (K := K) m at h1_coord
        rw [f_mul_neg, f_mul_one] at h0_coord
        have hlam : lam 0 = -1 := by
          have hneg : -(1 : K) = -(-lam 0) := (by rw [h0_coord])
          rw [f_neg_neg] at hneg; exact hneg.symm
        rw [hlam, f_neg_mul, f_one_mul] at h1_coord
        have hz : ofNatK (K := K) (k + m) = 0 := by rw [ofNatK_add, h1_coord, f_neg_add_cancel]
        have hkm : k + m = (k + m - 1) + 1 := (by omega); rw [hkm] at hz; exact CharZero.nat_succ_ne_zero (k + m - 1) hz
      | inr hs1 =>
        rw [hs1] at h0_coord h1_coord
        change (1 : K) = lam 0 * (-(-(ofNatK (K := K) m))) at h0_coord; change ofNatK (K := K) k = lam 0 * 1 at h1_coord
        rw [f_neg_neg] at h0_coord; rw [f_mul_one] at h1_coord; rw [← h1_coord, ← ofNatK_mul] at h0_coord
        have h1nat : ofNatK (K := K) 1 = ofNatK (K := K) (k * m) := by change 0 + 1 = ofNatK (K := K) (k * m); rw [f_zero_add]; exact h0_coord
        exact nat_mul_ne_one hk hm hne (ofNatK_inj h1nat).symm

theorem q14_infinite_bases_finite_aut (K : Type) [Field K] [CharZero K] :
    ∃ (n : Nat) (A : Alg K n) (B : Nat → Fin n → Vec K n) (f : Bool → AlgAut A),
      IsEvolutionAlgebra A ∧ AnnZero A ∧
      (∀ (C : Fin n → Vec K n), IsNaturalBasis A C → ∀ (i : Fin n), A.mul (C i) (C i) ≠ vzero) ∧
      IsBijective f ∧ (∀ (m : Nat), IsNaturalBasis A (B m)) ∧
      (∀ (m : Nat) (k : Nat), m ≠ k → ¬ EquivBasis (B m) (B k)) ∧
      (∀ (m : Nat) (k : Nat), m ≠ k → ¬ EquivBasisModAut A (B m) (B k)) := by
  refine ⟨2, algA1 K, fun (m : Nat) => basisBm K (m + 1),
    fun (b : Bool) => match b with | true => autId K | false => autFlip K,
    ⟨basisBm K 1, isNaturalBasis_Bm 1⟩, annZero_A1 K,
    fun (C : Fin 2 → Vec K 2) (hc : IsNaturalBasis (algA1 K) C) (i : Fin 2) =>
      annZero_imp_sq_ne_zero (algA1 K) (annZero_A1 K) C hc i,
    aut_bijective_bool K, fun (m : Nat) => isNaturalBasis_Bm (m + 1),
    fun m k hmk heq => basisBm_pairwise_inequiv_mod_aut (m + 1) (k + 1) (by omega) (by omega) (by omega) (equivBasis_imp_modAut heq),
    fun m k hmk => basisBm_pairwise_inequiv_mod_aut (m + 1) (k + 1) (by omega) (by omega) (by omega)⟩

theorem q14_infinite_bases_finite_aut_RatQ :
    ∃ (n : Nat) (A : Alg RatQ n) (B : Nat → Fin n → Vec RatQ n) (f : Bool → AlgAut A),
      IsEvolutionAlgebra A ∧ AnnZero A ∧
      (∀ (C : Fin n → Vec RatQ n), IsNaturalBasis A C → ∀ (i : Fin n), A.mul (C i) (C i) ≠ vzero) ∧
      IsBijective f ∧ (∀ (m : Nat), IsNaturalBasis A (B m)) ∧
      (∀ (m : Nat) (k : Nat), m ≠ k → ¬ EquivBasis (B m) (B k)) ∧
      (∀ (m : Nat) (k : Nat), m ≠ k → ¬ EquivBasisModAut A (B m) (B k)) :=
  q14_infinite_bases_finite_aut RatQ

end FORM20857
