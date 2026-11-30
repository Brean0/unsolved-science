/-!
# FORM-21557: Refutation of Problem 2.31* (V. V. Bludov)

Paper:
  V. V. Bludov, A. M. W. Glass, V. M. Kopytov, and N. Ya. Medvedev,
  "Unsolved problems in ordered and orderable groups",
  arXiv:0906.2621 (2009), Section 2, Problem 2.31* (V. V. Bludov).

Verbatim Problem Statement:
  "Let G be a right-orderable group, and A a normal abelian subgroup of G.
   Denote by A# a minimal divisible completion of A. Let G <= G# so that
   G# = A# G and G#/A# ~ G/A. Is G# right orderable?"

## Summary of Formalized Counterexample & Scope

Using only Lean 4.36.0 core (`Init` only; zero Mathlib, zero custom
declarations, kernel-checked proofs only), this file settles Problem 2.31*
in the negative via the explicit Hantzsche-Wendt / Promislow construction:

1. **Hantzsche-Wendt / Promislow group `QEl`**:
   `QEl = {(u, v, w) in Z^3 : u == w (mod 2)}` with group law
     `(u1, v1, w1) * (u2, v2, w2) =`
     `(u1 + (-1)^v1 * u2, v1 + (-1)^u1 * v2, w1 + (-1)^(u1+v1) * w2)`.
   Proven to be a torsion-free group (`Grp QEl`, `qEl_torsionFree`).

2. **Constructive rationals `RatQ` and ambient group `GSharp = RatQ x QEl`**:
   - `RatQ` constructed as a quotient `Quot QRel` with additive abelian group
     laws, integer/half embeddings (`qOfInt`, `qHalf`), integer scalar action
     (`qZSmul`), nonzero-integer divisibility (`qDivInt`), and strict positivity
     predicate `qPos`.
   - `GSharp = RatQ x QEl` is a torsion-free group (`gSharp_torsionFree`).
   - `ASharp = RatQ x {1_Q}` is a central (hence normal), abelian, divisible,
     torsion-free subgroup of `GSharp`.
   - `GSub = {(k/2, q) in (1/2 Z) x QEl : k == u(q) (mod 2)}` is a subgroup
     of `GSharp` (with `GSub.val` an injective homomorphism).
   - `ASub = Z x {1_Q}` is a central (hence normal) abelian subgroup of `GSub`
     satisfying `ASub = GSub intersect ASharp`.
   - `ASharp` is the minimal divisible completion of `ASub`: every element of
     `ASharp` has a positive integer power in `ASub` (`aSharp_isolator_of_A`),
     and no proper divisible subgroup of `ASharp` contains `ASub`
     (`aSharp_minimal_divisible`).
   - `GSharp = ASharp * GSub` (`gSharp_eq_aSharp_mul_G`) and an explicit group
     isomorphism `GSharp / ASharp ~= GSub / ASub` (`quot_iso`).

3. **`GSub` IS right-orderable** (`G_rightOrderable`):
   Explicit positive cone `InPG` induces a total right-invariant order on
   `GSub` (`rightOrder_of_posCone`).

4. **`GSharp` is NOT right-orderable** (`gSharp_not_rightOrderable`):
   Every right-ordered group satisfies the Unique Product (UP) property
   (`rightOrder_hasUniqueProduct`), while the 14-element Promislow subset
   `promislowQ` embedded as `{0} x S` in `GSharp` fails UP (`decide`-checked
   over all 196 pairs via an explicit mate witness table).

**Explicit Scope**:
  Only Section 2, Problem 2.31* (V. V. Bludov) of arXiv:0906.2621 is resolved
  here. All other open and solved problems in Sections 1-3 of arXiv:0906.2621
  are not addressed or claimed.
-/

namespace FORM21557

-- ============================================================================
-- Section 1: Elementary Int Helpers, Parity, and Group Theory Core
-- ============================================================================

private theorem int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [Int.mul_comm, Int.mul_add, Int.mul_comm c a, Int.mul_comm c b]

private theorem int_mul_one (a : Int) : a * 1 = a := by
  rw [Int.mul_comm, Int.one_mul]

private theorem int_zero_mul (a : Int) : 0 * a = 0 := by
  rw [Int.mul_comm, Int.mul_zero]

private theorem int_neg_mul (a b : Int) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← int_add_mul]
    have h0 : a + -a = 0 := by omega
    rw [h0, int_zero_mul]
  omega

private theorem int_mul_neg (a b : Int) : a * (-b) = -(a * b) := by
  rw [Int.mul_comm, int_neg_mul, Int.mul_comm]

private theorem int_neg_one_mul (a : Int) : (-1) * a = -a := by
  rw [int_neg_mul, Int.one_mul]

private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem int_mul_right_comm (a b c : Int) : (a * b) * c = (a * c) * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

private theorem int_ofNat_mul (m n : Nat) :
    Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := by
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
      change 0 < (m : Int) at ha
      change 0 < (n : Int) at hb
      have hm : 0 < m := by omega
      have hn : 0 < n := by omega
      have hmn : 0 < m * n := Nat.mul_pos hm hn
      rw [int_ofNat_mul]
      change 0 < ((m * n : Nat) : Int)
      omega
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
        · have hp : 0 < a * b := int_mul_pos hap hbp
          omega
        · have hbn : 0 < -b := by omega
          have hp : 0 < a * (-b) := int_mul_pos hap hbn
          rw [int_mul_neg] at hp
          omega
      · have han : 0 < -a := by omega
        by_cases hbp : 0 < b
        · have hp : 0 < (-a) * b := int_mul_pos han hbp
          rw [int_neg_mul] at hp
          omega
        · have hbn : 0 < -b := by omega
          have hp : 0 < (-a) * (-b) := int_mul_pos han hbn
          rw [int_neg_mul, int_mul_neg] at hp
          omega

private theorem int_mul_cancel_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := by
    have hs : a - b = a + -b := by omega
    rw [hs, int_add_mul, int_neg_mul]
    omega
  rcases int_mul_eq_zero h0 with hab | hc0
  · omega
  · exfalso; omega

/-- Parity predicate on `Int` avoiding `Int.emod` dependencies. -/
def isEven : Int → Bool
  | Int.ofNat n => n % 2 == 0
  | Int.negSucc n => n % 2 == 1

private theorem isEven_iff (z : Int) : isEven z = true ↔ ∃ (k : Int), z = 2 * k := by
  cases z with
  | ofNat n =>
    unfold isEven
    change (n % 2 == 0) = true ↔ ∃ (k : Int), (n : Int) = 2 * k
    by_cases hn : n % 2 = 0
    · rw [hn]
      constructor
      · intro _
        exact ⟨((n / 2 : Nat) : Int), by omega⟩
      · intro _
        rfl
    · have h1 : n % 2 = 1 := by omega
      rw [h1]
      constructor
      · intro h
        cases h
      · intro hk
        obtain ⟨k, hk⟩ := hk
        cases k with
        | ofNat m =>
          have hm : Int.ofNat m = (m : Int) := rfl
          rw [hm] at hk
          omega
        | negSucc m =>
          have hm : Int.negSucc m = -((m : Int) + 1) := by omega
          rw [hm] at hk
          omega
  | negSucc n =>
    change (n % 2 == 1) = true ↔ ∃ (k : Int), Int.negSucc n = 2 * k
    have hns : Int.negSucc n = -((n : Int) + 1) := by omega
    rw [hns]
    by_cases hn : n % 2 = 1
    · rw [hn]
      constructor
      · intro _
        exact ⟨-(((n / 2 : Nat) : Int) + 1), by omega⟩
      · intro _
        rfl
    · have h0 : n % 2 = 0 := by omega
      rw [h0]
      constructor
      · intro h
        cases h
      · intro hk
        obtain ⟨k, hk⟩ := hk
        cases k with
        | ofNat m =>
          have hm : Int.ofNat m = (m : Int) := rfl
          rw [hm] at hk
          omega
        | negSucc m =>
          have hm : Int.negSucc m = -((m : Int) + 1) := by omega
          rw [hm] at hk
          omega

private theorem isEven_false_iff (z : Int) :
    isEven z = false ↔ ∃ (k : Int), z = 2 * k + 1 := by
  cases z with
  | ofNat n =>
    unfold isEven
    change (n % 2 == 0) = false ↔ ∃ (k : Int), (n : Int) = 2 * k + 1
    by_cases hn : n % 2 = 0
    · rw [hn]
      constructor
      · intro h
        cases h
      · intro hk
        obtain ⟨k, hk⟩ := hk
        cases k with
        | ofNat m =>
          have hm : Int.ofNat m = (m : Int) := rfl
          rw [hm] at hk
          omega
        | negSucc m =>
          have hm : Int.negSucc m = -((m : Int) + 1) := by omega
          rw [hm] at hk
          omega
    · have h1 : n % 2 = 1 := by omega
      rw [h1]
      constructor
      · intro _
        exact ⟨((n / 2 : Nat) : Int), by omega⟩
      · intro _
        rfl
  | negSucc n =>
    change (n % 2 == 1) = false ↔ ∃ (k : Int), Int.negSucc n = 2 * k + 1
    have hns : Int.negSucc n = -((n : Int) + 1) := by omega
    rw [hns]
    by_cases hn : n % 2 = 1
    · rw [hn]
      constructor
      · intro h
        cases h
      · intro hk
        obtain ⟨k, hk⟩ := hk
        cases k with
        | ofNat m =>
          have hm : Int.ofNat m = (m : Int) := rfl
          rw [hm] at hk
          omega
        | negSucc m =>
          have hm : Int.negSucc m = -((m : Int) + 1) := by omega
          rw [hm] at hk
          omega
    · have h0 : n % 2 = 0 := by omega
      rw [h0]
      constructor
      · intro _
        exact ⟨-(((n / 2 : Nat) : Int) + 1), by omega⟩
      · intro _
        rfl

private theorem isEven_of_two_mul (k : Int) : isEven (2 * k) = true :=
  (isEven_iff (2 * k)).mpr ⟨k, rfl⟩

private theorem isEven_neg_iff (z : Int) : isEven (-z) = isEven z := by
  cases hz : isEven z
  · obtain ⟨k, hk⟩ := (isEven_false_iff z).mp hz
    exact (isEven_false_iff (-z)).mpr ⟨-k - 1, by omega⟩
  · obtain ⟨k, hk⟩ := (isEven_iff z).mp hz
    exact (isEven_iff (-z)).mpr ⟨-k, by omega⟩

private theorem isEven_add_bool (a b : Int) :
    isEven (a + b) = (isEven a == isEven b) := by
  cases ha : isEven a <;> cases hb : isEven b
  · obtain ⟨ka, hka⟩ := (isEven_false_iff a).mp ha
    obtain ⟨kb, hkb⟩ := (isEven_false_iff b).mp hb
    exact (isEven_iff (a + b)).mpr ⟨ka + kb + 1, by omega⟩
  · obtain ⟨ka, hka⟩ := (isEven_false_iff a).mp ha
    obtain ⟨kb, hkb⟩ := (isEven_iff b).mp hb
    exact (isEven_false_iff (a + b)).mpr ⟨ka + kb, by omega⟩
  · obtain ⟨ka, hka⟩ := (isEven_iff a).mp ha
    obtain ⟨kb, hkb⟩ := (isEven_false_iff b).mp hb
    exact (isEven_false_iff (a + b)).mpr ⟨ka + kb, by omega⟩
  · obtain ⟨ka, hka⟩ := (isEven_iff a).mp ha
    obtain ⟨kb, hkb⟩ := (isEven_iff b).mp hb
    exact (isEven_iff (a + b)).mpr ⟨ka + kb, by omega⟩

/-- Sign `(-1)^z` depending solely on the parity of `z`. -/
def sgn (z : Int) : Int :=
  match isEven z with
  | true => 1
  | false => -1

private theorem sgn_add (a b : Int) : sgn (a + b) = sgn a * sgn b := by
  unfold sgn
  rw [isEven_add_bool a b]
  cases isEven a <;> cases isEven b <;> rfl

private theorem sgn_neg (a : Int) : sgn (-a) = sgn a := by
  unfold sgn
  rw [isEven_neg_iff a]

private theorem sgn_sgn_mul (c a : Int) : sgn (sgn c * a) = sgn a := by
  unfold sgn
  cases hc : isEven c
  · change (match isEven ((-1) * a) with | true => (1 : Int) | false => -1) = _
    rw [int_neg_one_mul, isEven_neg_iff]
  · change (match isEven (1 * a) with | true => (1 : Int) | false => -1) = _
    rw [Int.one_mul]

private theorem sgn_sq (a : Int) : sgn a * sgn a = 1 := by
  unfold sgn
  cases isEven a <;> rfl

private theorem sgn_eq_one_of_even {a : Int} (h : isEven a = true) : sgn a = 1 := by
  unfold sgn
  rw [h]

private theorem sgn_mul_same_parity (c a : Int) : isEven (sgn c * a) = isEven a := by
  unfold sgn
  cases isEven c
  · rw [int_neg_one_mul, isEven_neg_iff]
  · rw [Int.one_mul]

private theorem subtype_ext {α : Type} {p : α → Prop} {a b : { x : α // p x }}
    (h : a.1 = b.1) : a = b := by
  cases a
  cases b
  dsimp only at h
  subst h
  rfl

-- ============================================================================
-- Generic Group Interface, Homomorphisms, Quotients, and Right Orders
-- ============================================================================

class Grp (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ (a : G) (b : G) (c : G), mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ (a : G), mul one a = a
  inv_mul_cancel : ∀ (a : G), mul (inv a) a = one

instance {G : Type} [Grp G] : Mul G := ⟨Grp.mul⟩
instance {G : Type} [Grp G] : OfNat G 1 := ⟨Grp.one⟩

def ginv {G : Type} [Grp G] (a : G) : G := Grp.inv a
postfix:max "⁻¹" => ginv

theorem grp_mul_assoc {G : Type} [Grp G] (a b c : G) : (a * b) * c = a * (b * c) :=
  Grp.mul_assoc a b c

theorem grp_one_mul {G : Type} [Grp G] (a : G) : (1 : G) * a = a :=
  Grp.one_mul a

theorem grp_inv_mul_cancel {G : Type} [Grp G] (a : G) : a⁻¹ * a = 1 :=
  Grp.inv_mul_cancel a

theorem grp_mul_inv_cancel {G : Type} [Grp G] (a : G) : a * a⁻¹ = 1 := by
  have he : (a * a⁻¹) * (a * a⁻¹) = a * a⁻¹ := by
    calc
      (a * a⁻¹) * (a * a⁻¹) = a * ((a⁻¹ * a) * a⁻¹) := by
        rw [grp_mul_assoc, ← grp_mul_assoc a⁻¹ a a⁻¹]
      _ = a * (1 * a⁻¹) := by rw [grp_inv_mul_cancel]
      _ = a * a⁻¹ := by rw [grp_one_mul]
  have h2 : (a * a⁻¹)⁻¹ * ((a * a⁻¹) * (a * a⁻¹)) = (a * a⁻¹)⁻¹ * (a * a⁻¹) :=
    congrArg (fun x => (a * a⁻¹)⁻¹ * x) he
  rw [← grp_mul_assoc ((a * a⁻¹)⁻¹) (a * a⁻¹) (a * a⁻¹), grp_inv_mul_cancel, grp_one_mul] at h2
  exact h2

theorem grp_mul_one {G : Type} [Grp G] (a : G) : a * 1 = a := by
  calc
    a * 1 = a * (a⁻¹ * a) := by rw [grp_inv_mul_cancel]
    _ = (a * a⁻¹) * a := (grp_mul_assoc a a⁻¹ a).symm
    _ = 1 * a := by rw [grp_mul_inv_cancel]
    _ = a := grp_one_mul a

theorem grp_mul_left_cancel {G : Type} [Grp G] {a b c : G} (h : c * a = c * b) : a = b := by
  have h1 : c⁻¹ * (c * a) = c⁻¹ * (c * b) := congrArg (fun x => c⁻¹ * x) h
  rw [← grp_mul_assoc, ← grp_mul_assoc, grp_inv_mul_cancel, grp_one_mul, grp_one_mul] at h1
  exact h1

theorem grp_mul_right_cancel {G : Type} [Grp G] {a b c : G} (h : a * c = b * c) : a = b := by
  have h1 : (a * c) * c⁻¹ = (b * c) * c⁻¹ := congrArg (fun x => x * c⁻¹) h
  rw [grp_mul_assoc, grp_mul_assoc, grp_mul_inv_cancel, grp_mul_one, grp_mul_one] at h1
  exact h1

theorem grp_inv_inv {G : Type} [Grp G] (a : G) : (a⁻¹)⁻¹ = a := by
  apply grp_mul_left_cancel (c := a⁻¹)
  rw [grp_mul_inv_cancel, grp_inv_mul_cancel]

theorem grp_inv_one {G : Type} [Grp G] : (1 : G)⁻¹ = 1 := by
  apply grp_mul_right_cancel (c := (1 : G))
  rw [grp_inv_mul_cancel, grp_one_mul]

theorem grp_inv_mul_rev {G : Type} [Grp G] (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  apply grp_mul_right_cancel (c := a * b)
  rw [grp_inv_mul_cancel]
  apply Eq.symm
  calc
    (b⁻¹ * a⁻¹) * (a * b) = b⁻¹ * ((a⁻¹ * a) * b) := by
      rw [grp_mul_assoc, ← grp_mul_assoc a⁻¹ a b]
    _ = b⁻¹ * (1 * b) := by rw [grp_inv_mul_cancel]
    _ = b⁻¹ * b := by rw [grp_one_mul]
    _ = 1 := grp_inv_mul_cancel b

theorem grp_eq_of_inv_mul_eq_one {G : Type} [Grp G] {a b : G} (h : a⁻¹ * b = 1) : a = b := by
  have h1 : a * (a⁻¹ * b) = a * 1 := congrArg (fun x => a * x) h
  rw [← grp_mul_assoc, grp_mul_inv_cancel, grp_one_mul, grp_mul_one] at h1
  exact h1.symm

theorem grp_eq_of_mul_inv_eq_one {G : Type} [Grp G] {a b : G} (h : a * b⁻¹ = 1) : a = b := by
  have h1 : (a * b⁻¹) * b = 1 * b := congrArg (fun x => x * b) h
  rw [grp_mul_assoc, grp_inv_mul_cancel, grp_mul_one, grp_one_mul] at h1
  exact h1

def grpPow {G : Type} [Grp G] (x : G) : Nat → G
  | 0 => 1
  | n + 1 => grpPow x n * x

def grpZPow {G : Type} [Grp G] (x : G) : Int → G
  | Int.ofNat n => grpPow x n
  | Int.negSucc n => (grpPow x (n + 1))⁻¹

theorem grpPow_mul_comm {G : Type} [Grp G] {x y : G} (hxy : x * y = y * x) :
    ∀ (n : Nat), grpPow (x * y) n = grpPow x n * grpPow y n
  | 0 => (grp_mul_one (1 : G)).symm
  | n + 1 => by
    have ih := grpPow_mul_comm hxy n
    calc
      grpPow (x * y) (n + 1) = (grpPow x n * grpPow y n) * (x * y) := by rw [grpPow, ih]
      _ = grpPow x n * ((grpPow y n * x) * y) := by
        rw [grp_mul_assoc, ← grp_mul_assoc (grpPow y n) x y]
      _ = grpPow x n * ((x * grpPow y n) * y) := by
        have hcomm : grpPow y n * x = x * grpPow y n := by
          clear ih
          induction n with
          | zero => rw [grpPow, grp_one_mul, grp_mul_one]
          | succ k ihk =>
            calc
              (grpPow y k * y) * x = grpPow y k * (y * x) := grp_mul_assoc (grpPow y k) y x
              _ = grpPow y k * (x * y) := by rw [hxy]
              _ = (grpPow y k * x) * y := (grp_mul_assoc (grpPow y k) x y).symm
              _ = (x * grpPow y k) * y := by rw [ihk]
              _ = x * (grpPow y k * y) := grp_mul_assoc x (grpPow y k) y
        rw [hcomm]
      _ = (grpPow x n * x) * (grpPow y n * y) := by
        rw [← grp_mul_assoc (grpPow x n) (x * grpPow y n) y,
            ← grp_mul_assoc (grpPow x n) x (grpPow y n),
            grp_mul_assoc (grpPow x n * x) (grpPow y n) y]

theorem grpPow_inv {G : Type} [Grp G] (x : G) : ∀ (n : Nat), grpPow (x⁻¹) n = (grpPow x n)⁻¹
  | 0 => grp_inv_one.symm
  | n + 1 => by
    have hcomm : x⁻¹ * grpPow x n = grpPow x n * x⁻¹ := by
      induction n with
      | zero => rw [grpPow, grp_mul_one, grp_one_mul]
      | succ k ihk =>
        calc
          x⁻¹ * (grpPow x k * x) = (x⁻¹ * grpPow x k) * x := (grp_mul_assoc x⁻¹ (grpPow x k) x).symm
          _ = (grpPow x k * x⁻¹) * x := by rw [ihk]
          _ = grpPow x k * (x⁻¹ * x) := grp_mul_assoc (grpPow x k) x⁻¹ x
          _ = grpPow x k := by rw [grp_inv_mul_cancel, grp_mul_one]
          _ = grpPow x k * (x * x⁻¹) := by rw [grp_mul_inv_cancel, grp_mul_one]
          _ = (grpPow x k * x) * x⁻¹ := (grp_mul_assoc (grpPow x k) x x⁻¹).symm
    have ih := grpPow_inv x n
    calc
      grpPow (x⁻¹) (n + 1) = (grpPow x n)⁻¹ * x⁻¹ := by rw [grpPow, ih]
      _ = (x * grpPow x n)⁻¹ := (grp_inv_mul_rev x (grpPow x n)).symm
      _ = (grpPow x n * x)⁻¹ := by
        have hxn : x * grpPow x n = grpPow x n * x := by
          apply grp_mul_left_cancel (c := x⁻¹)
          rw [← grp_mul_assoc x⁻¹ x (grpPow x n), grp_inv_mul_cancel, grp_one_mul,
              ← grp_mul_assoc x⁻¹ (grpPow x n) x, hcomm, grp_mul_assoc,
              grp_inv_mul_cancel, grp_mul_one]
        rw [hxn]

theorem grpPow_add {G : Type} [Grp G] (x : G) (m : Nat) :
    ∀ (n : Nat), grpPow x (m + n) = grpPow x m * grpPow x n
  | 0 => (grp_mul_one (grpPow x m)).symm
  | n + 1 => by
    have ih := grpPow_add x m n
    have h1 : m + (n + 1) = (m + n) + 1 := rfl
    rw [h1, grpPow, ih, grpPow, grp_mul_assoc]

theorem grpPow_mul {G : Type} [Grp G] (x : G) (m : Nat) :
    ∀ (n : Nat), grpPow x (m * n) = grpPow (grpPow x m) n
  | 0 => rfl
  | n + 1 => by
    have ih := grpPow_mul x m n
    have h1 : m * (n + 1) = m * n + m := Nat.mul_succ m n
    rw [h1, grpPow_add, ih, grpPow]

structure GrpHom (G H : Type) [Grp G] [Grp H] where
  toFun : G → H
  map_mul : ∀ (x : G) (y : G), toFun (x * y) = toFun x * toFun y

structure GrpIso (G H : Type) [Grp G] [Grp H] where
  toFun : G → H
  invFun : H → G
  left_inv : ∀ (x : G), invFun (toFun x) = x
  right_inv : ∀ (y : H), toFun (invFun y) = y
  map_mul : ∀ (x : G) (y : G), toFun (x * y) = toFun x * toFun y

def IsSubgroup {G : Type} [Grp G] (S : G → Prop) : Prop :=
  S 1 ∧ (∀ (x : G) (y : G), S x → S y → S (x * y)) ∧ (∀ (x : G), S x → S (x⁻¹))

def IsNormalSubgroup {G : Type} [Grp G] (N : G → Prop) : Prop :=
  IsSubgroup N ∧ ∀ (g : G) (a : G), N a → N (g * a * g⁻¹)

def IsAbelian (G : Type) [Grp G] : Prop :=
  ∀ (x : G) (y : G), x * y = y * x

def IsTorsionFree (G : Type) [Grp G] : Prop :=
  ∀ (x : G) (n : Nat), 0 < n → grpPow x n = 1 → x = 1

def IsDivisible (G : Type) [Grp G] : Prop :=
  ∀ (a : G) (n : Int), n ≠ 0 → ∃ (b : G), grpZPow b n = a

structure NormalSubgroup (G : Type) [Grp G] where
  mem : G → Prop
  one_mem : mem 1
  mul_mem : ∀ (a : G) (b : G), mem a → mem b → mem (a * b)
  inv_mem : ∀ (a : G), mem a → mem (a⁻¹)
  conj_mem : ∀ (g : G) (a : G), mem a → mem (g * a * g⁻¹)

def CosetRel {G : Type} [Grp G] (N : NormalSubgroup G) (x y : G) : Prop :=
  N.mem (x⁻¹ * y)

private theorem cosetRel_refl {G : Type} [Grp G] (N : NormalSubgroup G) (x : G) :
    CosetRel N x x := by
  unfold CosetRel
  rw [grp_inv_mul_cancel]
  exact N.one_mem

private theorem cosetRel_symm {G : Type} [Grp G] (N : NormalSubgroup G) {x y : G}
    (h : CosetRel N x y) : CosetRel N y x := by
  unfold CosetRel at *
  have hinv : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by
    rw [grp_inv_mul_rev, grp_inv_inv]
  rw [hinv]
  exact N.inv_mem (x⁻¹ * y) h

private theorem cosetRel_trans {G : Type} [Grp G] (N : NormalSubgroup G) {x y z : G}
    (hxy : CosetRel N x y) (hyz : CosetRel N y z) : CosetRel N x z := by
  unfold CosetRel at *
  have heq : x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) := by
    calc
      x⁻¹ * z = x⁻¹ * (1 * z) := by rw [grp_one_mul]
      _ = x⁻¹ * ((y * y⁻¹) * z) := by rw [grp_mul_inv_cancel]
      _ = (x⁻¹ * y) * (y⁻¹ * z) := by rw [grp_mul_assoc, ← grp_mul_assoc x⁻¹ y (y⁻¹ * z)]
  rw [heq]
  exact N.mul_mem (x⁻¹ * y) (y⁻¹ * z) hxy hyz

private theorem cosetRel_mul_left {G : Type} [Grp G] (N : NormalSubgroup G)
    {x₁ x₂ : G} (y : G) (hx : CosetRel N x₁ x₂) :
    CosetRel N (x₁ * y) (x₂ * y) := by
  unfold CosetRel at *
  have heq : (x₁ * y)⁻¹ * (x₂ * y) = y⁻¹ * (x₁⁻¹ * x₂) * (y⁻¹)⁻¹ := by
    calc
      (x₁ * y)⁻¹ * (x₂ * y) = (y⁻¹ * x₁⁻¹) * (x₂ * y) := by rw [grp_inv_mul_rev]
      _ = y⁻¹ * (x₁⁻¹ * (x₂ * y)) := grp_mul_assoc y⁻¹ x₁⁻¹ (x₂ * y)
      _ = y⁻¹ * ((x₁⁻¹ * x₂) * y) := by rw [← grp_mul_assoc x₁⁻¹ x₂ y]
      _ = (y⁻¹ * (x₁⁻¹ * x₂)) * y := (grp_mul_assoc y⁻¹ (x₁⁻¹ * x₂) y).symm
      _ = (y⁻¹ * (x₁⁻¹ * x₂)) * (y⁻¹)⁻¹ := by rw [grp_inv_inv]
  rw [heq]
  exact N.conj_mem (y⁻¹) (x₁⁻¹ * x₂) hx

private theorem cosetRel_mul_right {G : Type} [Grp G] (N : NormalSubgroup G)
    (x : G) {y₁ y₂ : G} (hy : CosetRel N y₁ y₂) :
    CosetRel N (x * y₁) (x * y₂) := by
  unfold CosetRel at *
  have heq : (x * y₁)⁻¹ * (x * y₂) = y₁⁻¹ * y₂ := by
    rw [grp_inv_mul_rev, grp_mul_assoc, ← grp_mul_assoc x⁻¹ x y₂, grp_inv_mul_cancel,
        grp_one_mul]
  rw [heq]
  exact hy

private theorem cosetRel_inv {G : Type} [Grp G] (N : NormalSubgroup G) {x y : G}
    (h : CosetRel N x y) : CosetRel N (x⁻¹) (y⁻¹) := by
  unfold CosetRel at *
  have heq : (x⁻¹)⁻¹ * y⁻¹ = x * (x⁻¹ * y)⁻¹ * x⁻¹ := by
    calc
      (x⁻¹)⁻¹ * y⁻¹ = x * y⁻¹ := by rw [grp_inv_inv]
      _ = x * (y⁻¹ * 1) := by rw [grp_mul_one]
      _ = x * (y⁻¹ * (x * x⁻¹)) := by rw [grp_mul_inv_cancel]
      _ = x * ((y⁻¹ * x) * x⁻¹) := by rw [← grp_mul_assoc y⁻¹ x x⁻¹]
      _ = (x * (y⁻¹ * x)) * x⁻¹ := (grp_mul_assoc x (y⁻¹ * x) x⁻¹).symm
      _ = (x * (y⁻¹ * (x⁻¹)⁻¹)) * x⁻¹ := by rw [grp_inv_inv]
      _ = (x * (x⁻¹ * y)⁻¹) * x⁻¹ := by rw [← grp_inv_mul_rev]
  rw [heq]
  exact N.conj_mem x (x⁻¹ * y)⁻¹ (N.inv_mem (x⁻¹ * y) h)

abbrev QuotGrp {G : Type} [Grp G] (N : NormalSubgroup G) : Type := Quot (CosetRel N)

private theorem qgrp_rep {G : Type} [Grp G] (N : NormalSubgroup G) (x : QuotGrp N) :
    ∃ (a : G), Quot.mk (CosetRel N) a = x :=
  @Quot.ind G (CosetRel N) (fun q => ∃ (a : G), Quot.mk (CosetRel N) a = q)
    (fun a => ⟨a, rfl⟩) x

private def liftQGrp2 {G : Type} [Grp G] (N : NormalSubgroup G) {β : Sort u}
    (f : G → G → β)
    (h1 : ∀ (a₁ : G) (a₂ : G) (b : G), CosetRel N a₁ a₂ → f a₁ b = f a₂ b)
    (h2 : ∀ (a : G) (b₁ : G) (b₂ : G), CosetRel N b₁ b₂ → f a b₁ = f a b₂) :
    QuotGrp N → QuotGrp N → β :=
  Quot.lift (fun a => Quot.lift (f a) (fun _ _ hb => h2 a _ _ hb))
    (fun a₁ a₂ ha => funext (fun q =>
      @Quot.ind G (CosetRel N)
        (fun q => Quot.lift (f a₁) (fun _ _ hb => h2 a₁ _ _ hb) q =
                  Quot.lift (f a₂) (fun _ _ hb => h2 a₂ _ _ hb) q)
        (fun b => h1 a₁ a₂ b ha) q))

instance {G : Type} [Grp G] (N : NormalSubgroup G) : Grp (QuotGrp N) where
  one := Quot.mk (CosetRel N) 1
  mul := liftQGrp2 N (fun a b => Quot.mk (CosetRel N) (a * b))
    (fun _ _ b h => Quot.sound (cosetRel_mul_left N b h))
    (fun a _ _ h => Quot.sound (cosetRel_mul_right N a h))
  inv := Quot.lift (fun a => Quot.mk (CosetRel N) (a⁻¹))
    (fun _ _ h => Quot.sound (cosetRel_inv N h))
  mul_assoc := fun x y z => by
    obtain ⟨a, rfl⟩ := qgrp_rep N x
    obtain ⟨b, rfl⟩ := qgrp_rep N y
    obtain ⟨c, rfl⟩ := qgrp_rep N z
    exact congrArg (Quot.mk (CosetRel N)) (Grp.mul_assoc a b c)
  one_mul := fun x => by
    obtain ⟨a, rfl⟩ := qgrp_rep N x
    exact congrArg (Quot.mk (CosetRel N)) (Grp.one_mul a)
  inv_mul_cancel := fun x => by
    obtain ⟨a, rfl⟩ := qgrp_rep N x
    exact congrArg (Quot.mk (CosetRel N)) (Grp.inv_mul_cancel a)

structure RightOrder (G : Type) [Grp G] where
  le : G → G → Prop
  le_refl : ∀ (x : G), le x x
  le_antisymm : ∀ (x : G) (y : G), le x y → le y x → x = y
  le_trans : ∀ (x : G) (y : G) (z : G), le x y → le y z → le x z
  le_total : ∀ (x : G) (y : G), le x y ∨ le y x
  mul_le_mul_right : ∀ (x : G) (y : G) (z : G), le x y → le (x * z) (y * z)

def RightOrderable (G : Type) [Grp G] : Prop := Nonempty (RightOrder G)

private def rightOrder_of_posCone {G : Type} [Grp G] (P : G → Prop)
    (hMul : ∀ (x : G) (y : G), P x → P y → P (x * y))
    (hOne : ¬ P 1)
    (hTri : ∀ (x : G), x = 1 ∨ P x ∨ P (x⁻¹)) :
    RightOrder G :=
  { le := fun x y => y * x⁻¹ = 1 ∨ P (y * x⁻¹)
    le_refl := fun x => Or.inl (grp_mul_inv_cancel x)
    le_antisymm := fun x y hxy hyx => by
      rcases hxy with h1 | hp1
      · exact (grp_eq_of_mul_inv_eq_one h1).symm
      · rcases hyx with h2 | hp2
        · exact grp_eq_of_mul_inv_eq_one h2
        · exfalso
          apply hOne
          have heq : (y * x⁻¹) * (x * y⁻¹) = 1 := by
            calc
              (y * x⁻¹) * (x * y⁻¹) = y * ((x⁻¹ * x) * y⁻¹) := by
                rw [grp_mul_assoc, ← grp_mul_assoc x⁻¹ x (y⁻¹)]
              _ = y * (1 * y⁻¹) := by rw [grp_inv_mul_cancel]
              _ = y * y⁻¹ := by rw [grp_one_mul]
              _ = 1 := grp_mul_inv_cancel y
          rw [← heq]
          exact hMul (y * x⁻¹) (x * y⁻¹) hp1 hp2
    le_trans := fun x y z hxy hyz => by
      rcases hxy with h1 | hp1
      · have heq : x = y := (grp_eq_of_mul_inv_eq_one h1).symm
        rw [heq]
        exact hyz
      · rcases hyz with h2 | hp2
        · have heq : y = z := (grp_eq_of_mul_inv_eq_one h2).symm
          rw [← heq]
          exact Or.inr hp1
        · right
          have heq : (z * y⁻¹) * (y * x⁻¹) = z * x⁻¹ := by
            calc
              (z * y⁻¹) * (y * x⁻¹) = z * ((y⁻¹ * y) * x⁻¹) := by
                rw [grp_mul_assoc, ← grp_mul_assoc y⁻¹ y (x⁻¹)]
              _ = z * (1 * x⁻¹) := by rw [grp_inv_mul_cancel]
              _ = z * x⁻¹ := by rw [grp_one_mul]
          rw [← heq]
          exact hMul (z * y⁻¹) (y * x⁻¹) hp2 hp1
    le_total := fun x y => by
      rcases hTri (y * x⁻¹) with h1 | hp | hn
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr hp)
      · right
        right
        have heq : (y * x⁻¹)⁻¹ = x * y⁻¹ := by
          rw [grp_inv_mul_rev, grp_inv_inv]
        rw [← heq]
        exact hn
    mul_le_mul_right := fun x y z hxy => by
      have heq : (y * z) * (x * z)⁻¹ = y * x⁻¹ := by
        calc
          (y * z) * (x * z)⁻¹ = (y * z) * (z⁻¹ * x⁻¹) := by rw [grp_inv_mul_rev]
          _ = y * ((z * z⁻¹) * x⁻¹) := by
            rw [grp_mul_assoc, ← grp_mul_assoc z (z⁻¹) (x⁻¹)]
          _ = y * (1 * x⁻¹) := by rw [grp_mul_inv_cancel]
          _ = y * x⁻¹ := by rw [grp_one_mul]
      rw [heq]
      exact hxy }

-- ============================================================================
-- Section 2: Constructive Rationals `RatQ`
-- ============================================================================

structure QRaw where
  num : Int
  denPred : Nat

def QRaw.den (a : QRaw) : Int := (a.denPred : Int) + 1

private theorem qraw_den_pos (a : QRaw) : 0 < a.den := by
  unfold QRaw.den
  omega

def QRel (a b : QRaw) : Prop := a.num * b.den = b.num * a.den

private theorem qrel_refl (a : QRaw) : QRel a a := rfl
private theorem qrel_symm {a b : QRaw} (h : QRel a b) : QRel b a := h.symm

private theorem qrel_trans {a b c : QRaw} (hab : QRel a b) (hbc : QRel b c) : QRel a c := by
  unfold QRel at *
  apply int_mul_cancel_pos (qraw_den_pos b)
  calc
    (a.num * c.den) * b.den = (a.num * b.den) * c.den := int_mul_right_comm _ _ _
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := int_mul_right_comm _ _ _
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = (c.num * a.den) * b.den := int_mul_right_comm _ _ _

abbrev RatQ : Type := Quot QRel

private theorem q_rep (x : RatQ) : ∃ (a : QRaw), Quot.mk QRel a = x :=
  @Quot.ind QRaw QRel (fun q => ∃ (a : QRaw), Quot.mk QRel a = q) (fun a => ⟨a, rfl⟩) x

private theorem qrel_of_eq {a b : QRaw} (h : Quot.mk QRel a = Quot.mk QRel b) : QRel a b := by
  let pred : RatQ → Prop := Quot.lift (fun x => QRel a x)
    (fun _ _ hxy => propext ⟨fun hax => qrel_trans hax hxy,
      fun hay => qrel_trans hay (qrel_symm hxy)⟩)
  have hp : pred (Quot.mk QRel a) = pred (Quot.mk QRel b) := congrArg pred h
  change QRel a a = QRel a b at hp
  rw [← hp]
  exact qrel_refl a

private def liftQ2 {β : Sort u} (f : QRaw → QRaw → β)
    (h1 : ∀ (a₁ : QRaw) (a₂ : QRaw) (b : QRaw), QRel a₁ a₂ → f a₁ b = f a₂ b)
    (h2 : ∀ (a : QRaw) (b₁ : QRaw) (b₂ : QRaw), QRel b₁ b₂ → f a b₁ = f a b₂) :
    RatQ → RatQ → β :=
  Quot.lift (fun a => Quot.lift (f a) (fun _ _ hb => h2 a _ _ hb))
    (fun a₁ a₂ ha => funext (fun q =>
      @Quot.ind QRaw QRel
        (fun q => Quot.lift (f a₁) (fun _ _ hb => h2 a₁ _ _ hb) q =
                  Quot.lift (f a₂) (fun _ _ hb => h2 a₂ _ _ hb) q)
        (fun b => h1 a₁ a₂ b ha) q))

private def qZeroRaw : QRaw := ⟨0, 0⟩

private def qAddRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.denPred * b.denPred + a.denPred + b.denPred⟩

private def qNegRaw (a : QRaw) : QRaw := ⟨-a.num, a.denPred⟩

private theorem qAddRaw_den (a b : QRaw) : (qAddRaw a b).den = a.den * b.den := by
  unfold qAddRaw QRaw.den
  have h1 : ((a.denPred * b.denPred + a.denPred + b.denPred : Nat) : Int) + 1 =
      ((a.denPred * b.denPred : Nat) : Int) + (a.denPred : Int) + (b.denPred : Int) + 1 := by
    omega
  have h2 : ((a.denPred * b.denPred : Nat) : Int) = (a.denPred : Int) * (b.denPred : Int) :=
    (int_ofNat_mul a.denPred b.denPred).symm
  rw [h1, h2, Int.mul_add, int_add_mul, int_add_mul, Int.one_mul, int_mul_one]
  omega

private theorem qNegRaw_den (a : QRaw) : (qNegRaw a).den = a.den := rfl

private theorem qAddRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) :
    QRel (qAddRaw a₁ b) (qAddRaw a₂ b) := by
  unfold QRel at *
  rw [qAddRaw_den, qAddRaw_den]
  unfold qAddRaw
  dsimp only
  have t1 : (a₁.num * b.den) * (a₂.den * b.den) = (a₁.num * a₂.den) * (b.den * b.den) := by
    rw [Int.mul_assoc, int_mul_left_comm b.den a₂.den b.den, ← Int.mul_assoc]
  have t2 : (b.num * a₁.den) * (a₂.den * b.den) = (b.num * (a₁.den * a₂.den)) * b.den := by
    rw [Int.mul_assoc b.num a₁.den (a₂.den * b.den), ← Int.mul_assoc a₁.den a₂.den b.den,
        ← Int.mul_assoc b.num (a₁.den * a₂.den) b.den]
  have s1 : (a₂.num * b.den) * (a₁.den * b.den) = (a₂.num * a₁.den) * (b.den * b.den) := by
    rw [Int.mul_assoc, int_mul_left_comm b.den a₁.den b.den, ← Int.mul_assoc]
  have s2 : (b.num * a₂.den) * (a₁.den * b.den) = (b.num * (a₁.den * a₂.den)) * b.den := by
    rw [Int.mul_assoc b.num a₂.den (a₁.den * b.den), ← Int.mul_assoc a₂.den a₁.den b.den,
        Int.mul_comm a₂.den a₁.den, ← Int.mul_assoc b.num (a₁.den * a₂.den) b.den]
  rw [int_add_mul, t1, t2, h, int_add_mul, s1, s2]

private theorem qAddRaw_comm_rel (a b : QRaw) : QRel (qAddRaw a b) (qAddRaw b a) := by
  unfold QRel
  rw [qAddRaw_den, qAddRaw_den, Int.mul_comm b.den a.den]
  unfold qAddRaw
  dsimp only
  rw [Int.add_comm]

private theorem qAddRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) :
    QRel (qAddRaw a b₁) (qAddRaw a b₂) :=
  qrel_trans (qAddRaw_comm_rel a b₁) (qrel_trans (qAddRaw_wd1 b₁ b₂ a h) (qAddRaw_comm_rel b₂ a))

private theorem qNegRaw_wd (a b : QRaw) (h : QRel a b) : QRel (qNegRaw a) (qNegRaw b) := by
  unfold QRel at *
  rw [qNegRaw_den, qNegRaw_den]
  change (-a.num) * b.den = (-b.num) * a.den
  rw [int_neg_mul, int_neg_mul, h]

private theorem qAddRaw_assoc_rel (a b c : QRaw) :
    QRel (qAddRaw (qAddRaw a b) c) (qAddRaw a (qAddRaw b c)) := by
  unfold QRel
  rw [qAddRaw_den, qAddRaw_den, qAddRaw_den, qAddRaw_den]
  have hden : (a.den * b.den) * c.den = a.den * (b.den * c.den) := Int.mul_assoc _ _ _
  have hnum : (qAddRaw (qAddRaw a b) c).num = (qAddRaw a (qAddRaw b c)).num := by
    change (a.num * b.den + b.num * a.den) * c.den + c.num * (qAddRaw a b).den =
      a.num * (qAddRaw b c).den + (b.num * c.den + c.num * b.den) * a.den
    rw [qAddRaw_den, qAddRaw_den]
    rw [int_add_mul, Int.mul_assoc a.num b.den c.den, int_mul_right_comm b.num a.den c.den]
    rw [int_add_mul, Int.mul_assoc b.num c.den a.den, Int.mul_assoc c.num b.den a.den]
    rw [Int.mul_comm b.den a.den, Int.add_assoc]
  rw [hden, hnum]

private theorem qZeroRaw_add_rel (a : QRaw) : QRel (qAddRaw qZeroRaw a) a := by
  unfold QRel
  rw [qAddRaw_den]
  change (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
  rw [int_zero_mul, int_mul_one, Int.one_mul]
  have hz : (0 : Int) + a.num = a.num := by omega
  rw [hz]

private theorem qNegRaw_add_rel (a : QRaw) : QRel (qAddRaw (qNegRaw a) a) qZeroRaw := by
  unfold QRel
  rw [qAddRaw_den, qNegRaw_den]
  change (-a.num * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
  rw [int_neg_mul, int_mul_one, int_zero_mul]
  omega

def qZero : RatQ := Quot.mk QRel qZeroRaw

def qAdd : RatQ → RatQ → RatQ :=
  liftQ2 (fun a b => Quot.mk QRel (qAddRaw a b))
    (fun _ _ _ h => Quot.sound (qAddRaw_wd1 _ _ _ h))
    (fun _ _ _ h => Quot.sound (qAddRaw_wd2 _ _ _ h))

def qNeg : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk QRel (qNegRaw a))
    (fun _ _ h => Quot.sound (qNegRaw_wd _ _ h))

def qSub (x y : RatQ) : RatQ := qAdd x (qNeg y)

instance : OfNat RatQ 0 := ⟨qZero⟩
instance : Add RatQ := ⟨qAdd⟩
instance : Neg RatQ := ⟨qNeg⟩
instance : Sub RatQ := ⟨qSub⟩

private theorem qAdd_assoc (x y z : RatQ) : (x + y) + z = x + (y + z) := by
  obtain ⟨a, rfl⟩ := q_rep x
  obtain ⟨b, rfl⟩ := q_rep y
  obtain ⟨c, rfl⟩ := q_rep z
  exact Quot.sound (qAddRaw_assoc_rel a b c)

private theorem qAdd_comm (x y : RatQ) : x + y = y + x := by
  obtain ⟨a, rfl⟩ := q_rep x
  obtain ⟨b, rfl⟩ := q_rep y
  exact Quot.sound (qAddRaw_comm_rel a b)

private theorem qZero_add (x : RatQ) : (0 : RatQ) + x = x := by
  obtain ⟨a, rfl⟩ := q_rep x
  exact Quot.sound (qZeroRaw_add_rel a)

private theorem qAdd_zero (x : RatQ) : x + (0 : RatQ) = x := by
  rw [qAdd_comm, qZero_add]

private theorem qNeg_add (x : RatQ) : (-x) + x = 0 := by
  obtain ⟨a, rfl⟩ := q_rep x
  exact Quot.sound (qNegRaw_add_rel a)

private theorem qAdd_neg (x : RatQ) : x + (-x) = 0 := by
  rw [qAdd_comm, qNeg_add]

private theorem qRaw_den_with_num (n : Int) (a : QRaw) :
    QRaw.den ⟨n, a.denPred⟩ = a.den := rfl

private theorem qNeg_neg (x : RatQ) : -(-x) = x := by
  obtain ⟨a, rfl⟩ := q_rep x
  apply Quot.sound
  unfold QRel qNegRaw
  dsimp only
  rw [qRaw_den_with_num]
  have hnn : -(-a.num) = a.num := by omega
  rw [hnn]

private theorem qNeg_zero : -(0 : RatQ) = 0 := by
  apply Quot.sound
  unfold QRel qNegRaw qZeroRaw
  dsimp only
  omega

private theorem qNeg_add_distrib (x y : RatQ) : -(x + y) = -x + -y := by
  have h : (x + y) + (-x + -y) = 0 := by
    rw [qAdd_assoc, ← qAdd_assoc y (-x) (-y), qAdd_comm y (-x), qAdd_assoc (-x) y (-y),
        qAdd_neg, qAdd_zero, qAdd_neg]
  calc
    -(x + y) = -(x + y) + ((x + y) + (-x + -y)) := by rw [h, qAdd_zero]
    _ = (-(x + y) + (x + y)) + (-x + -y) := (qAdd_assoc (-(x + y)) (x + y) (-x + -y)).symm
    _ = -x + -y := by rw [qNeg_add, qZero_add]

/-- Integer and half-integer embeddings into `RatQ`. -/
def qOfInt (m : Int) : RatQ := Quot.mk QRel ⟨m, 0⟩
def qHalf (k : Int) : RatQ := Quot.mk QRel ⟨k, 1⟩

private theorem qHalf_zero : qHalf 0 = 0 := by
  apply Quot.sound
  unfold QRel qZeroRaw
  dsimp only
  rw [int_zero_mul, int_zero_mul]

private theorem qHalf_add (a b : Int) : qHalf a + qHalf b = qHalf (a + b) := by
  apply Quot.sound
  unfold QRel
  rw [qAddRaw_den]
  have hd : ∀ (x : Int), QRaw.den ⟨x, 1⟩ = 2 := fun _ => rfl
  change (a * QRaw.den ⟨b, 1⟩ + b * QRaw.den ⟨a, 1⟩) * QRaw.den ⟨a + b, 1⟩ =
    (a + b) * (QRaw.den ⟨a, 1⟩ * QRaw.den ⟨b, 1⟩)
  rw [hd a, hd b, hd (a + b)]
  omega

private theorem qHalf_neg (a : Int) : -qHalf a = qHalf (-a) := rfl

private theorem qHalf_inj {a b : Int} (h : qHalf a = qHalf b) : a = b := by
  have hr := qrel_of_eq h
  unfold QRel QRaw.den at hr
  dsimp only at hr
  omega

private theorem qHalf_eq_zero_iff (k : Int) : qHalf k = 0 ↔ k = 0 := by
  rw [← qHalf_zero]
  constructor
  · exact qHalf_inj
  · intro hk; rw [hk]

private theorem qOfInt_eq_qHalf (m : Int) : qOfInt m = qHalf (2 * m) := by
  apply Quot.sound
  unfold QRel
  have hd0 : QRaw.den ⟨m, 0⟩ = 1 := rfl
  have hd1 : QRaw.den ⟨2 * m, 1⟩ = 2 := rfl
  dsimp only
  rw [hd0, hd1]
  omega

private theorem qOfInt_add (a b : Int) : qOfInt a + qOfInt b = qOfInt (a + b) := by
  rw [qOfInt_eq_qHalf, qOfInt_eq_qHalf, qOfInt_eq_qHalf, qHalf_add]
  have h : 2 * a + 2 * b = 2 * (a + b) := by omega
  rw [h]

private theorem qOfInt_neg (a : Int) : -qOfInt a = qOfInt (-a) := rfl

private theorem int_ofNat_eq_cast (m : Nat) : Int.ofNat m = (m : Int) := rfl

/-- Integer scalar multiplication on `RatQ`. -/
def qZSmul (k : Int) : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk QRel ⟨k * a.num, a.denPred⟩)
    (fun a b hab => Quot.sound (by
      unfold QRel at *
      change (k * a.num) * b.den = (k * b.num) * a.den
      rw [Int.mul_assoc, hab, ← Int.mul_assoc]))

private theorem qZSmul_zero (x : RatQ) : qZSmul 0 x = 0 := by
  obtain ⟨a, rfl⟩ := q_rep x
  apply Quot.sound
  unfold QRel qZeroRaw
  dsimp only
  rw [int_zero_mul, int_zero_mul, int_zero_mul]

private theorem qZSmul_one (x : RatQ) : qZSmul 1 x = x := by
  obtain ⟨a, rfl⟩ := q_rep x
  apply Quot.sound
  unfold QRel
  dsimp only
  rw [Int.one_mul]

private theorem qZSmul_add_left (j k : Int) (x : RatQ) :
    qZSmul (j + k) x = qZSmul j x + qZSmul k x := by
  obtain ⟨a, rfl⟩ := q_rep x
  apply Quot.sound
  unfold QRel
  rw [qAddRaw_den]
  change ((j + k) * a.num) * (a.den * a.den) = ((j * a.num) * a.den + (k * a.num) * a.den) * a.den
  rw [int_add_mul, int_add_mul, int_add_mul,
      ← Int.mul_assoc (j * a.num) a.den a.den,
      ← Int.mul_assoc (k * a.num) a.den a.den]

private theorem qZSmul_neg_left (k : Int) (x : RatQ) : qZSmul (-k) x = -(qZSmul k x) := by
  obtain ⟨a, rfl⟩ := q_rep x
  apply Quot.sound
  unfold QRel qNegRaw
  change ((-k) * a.num) * a.den = (-(k * a.num)) * a.den
  rw [int_neg_mul]

private theorem qZSmul_mul (j k : Int) (x : RatQ) :
    qZSmul j (qZSmul k x) = qZSmul (j * k) x := by
  obtain ⟨a, rfl⟩ := q_rep x
  apply Quot.sound
  unfold QRel
  change (j * (k * a.num)) * a.den = ((j * k) * a.num) * a.den
  rw [Int.mul_assoc j k a.num]

/-- Division by a nonzero integer in `RatQ`. -/
private def qDivRaw (a : QRaw) : Int → QRaw
  | Int.ofNat 0 => a
  | Int.ofNat (k + 1) => ⟨a.num, (a.denPred + 1) * (k + 1) - 1⟩
  | Int.negSucc k => ⟨-a.num, (a.denPred + 1) * (k + 1) - 1⟩

private theorem qDivRaw_pos (a : QRaw) (k : Nat) :
    qDivRaw a (Int.ofNat (k + 1)) = ⟨a.num, (a.denPred + 1) * (k + 1) - 1⟩ := rfl

private theorem qDivRaw_neg (a : QRaw) (k : Nat) :
    qDivRaw a (Int.negSucc k) = ⟨-a.num, (a.denPred + 1) * (k + 1) - 1⟩ := rfl

private theorem qDivRaw_den_pos (a : QRaw) (k : Nat) :
    QRaw.den ⟨a.num, (a.denPred + 1) * (k + 1) - 1⟩ = a.den * ((k : Int) + 1) := by
  unfold QRaw.den
  dsimp only
  have hge : 1 ≤ (a.denPred + 1) * (k + 1) := by
    rw [Nat.mul_succ]
    omega
  have h1 : (((a.denPred + 1) * (k + 1) - 1 : Nat) : Int) + 1 =
      (((a.denPred + 1) * (k + 1) : Nat) : Int) := by omega
  have hm : (((a.denPred + 1) * (k + 1) : Nat) : Int) =
      Int.ofNat ((a.denPred + 1) * (k + 1)) := rfl
  rw [h1, hm, ← int_ofNat_mul]
  have ha : Int.ofNat (a.denPred + 1) = (a.denPred : Int) + 1 := by
    rw [int_ofNat_eq_cast]; omega
  have hk : Int.ofNat (k + 1) = (k : Int) + 1 := by
    rw [int_ofNat_eq_cast]; omega
  rw [ha, hk]

private theorem qDivRaw_wd (n : Int) (a b : QRaw) (h : QRel a b) :
    QRel (qDivRaw a n) (qDivRaw b n) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact h
    | succ k =>
      rw [qDivRaw_pos, qDivRaw_pos]
      unfold QRel
      rw [qDivRaw_den_pos a k, qDivRaw_den_pos b k]
      dsimp only
      rw [← Int.mul_assoc, h, Int.mul_assoc]
  | negSucc k =>
    rw [qDivRaw_neg, qDivRaw_neg]
    unfold QRel
    have hdenA : QRaw.den ⟨-a.num, (a.denPred + 1) * (k + 1) - 1⟩ =
        QRaw.den ⟨a.num, (a.denPred + 1) * (k + 1) - 1⟩ := rfl
    have hdenB : QRaw.den ⟨-b.num, (b.denPred + 1) * (k + 1) - 1⟩ =
        QRaw.den ⟨b.num, (b.denPred + 1) * (k + 1) - 1⟩ := rfl
    rw [hdenA, hdenB, qDivRaw_den_pos a k, qDivRaw_den_pos b k]
    dsimp only
    rw [int_neg_mul, int_neg_mul, ← Int.mul_assoc, h, Int.mul_assoc]

def qDivInt (x : RatQ) (n : Int) : RatQ :=
  Quot.lift (fun a => Quot.mk QRel (qDivRaw a n))
    (fun a b h => Quot.sound (qDivRaw_wd n a b h)) x

private theorem qZSmul_qDivInt (x : RatQ) {n : Int} (hn : n ≠ 0) :
    qZSmul n (qDivInt x n) = x := by
  obtain ⟨a, rfl⟩ := q_rep x
  change Quot.mk QRel ⟨n * (qDivRaw a n).num, (qDivRaw a n).denPred⟩ = Quot.mk QRel a
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact absurd rfl hn
    | succ k =>
      rw [qDivRaw_pos]
      apply Quot.sound
      unfold QRel
      dsimp only
      have hden : QRaw.den ⟨Int.ofNat (k + 1) * a.num, (a.denPred + 1) * (k + 1) - 1⟩ =
          QRaw.den ⟨a.num, (a.denPred + 1) * (k + 1) - 1⟩ := rfl
      rw [hden, qDivRaw_den_pos a k]
      have hk : Int.ofNat (k + 1) = (k : Int) + 1 := by
        rw [int_ofNat_eq_cast]; omega
      rw [hk, Int.mul_comm ((k : Int) + 1) a.num, Int.mul_assoc,
          Int.mul_comm ((k : Int) + 1) a.den]
  | negSucc k =>
    rw [qDivRaw_neg]
    apply Quot.sound
    unfold QRel
    dsimp only
    have hden : QRaw.den ⟨Int.negSucc k * (-a.num), (a.denPred + 1) * (k + 1) - 1⟩ =
        QRaw.den ⟨a.num, (a.denPred + 1) * (k + 1) - 1⟩ := rfl
    rw [hden, qDivRaw_den_pos a k]
    have hns : Int.negSucc k = -((k : Int) + 1) := by omega
    have hnn : ∀ (z : Int), -(-z) = z := fun z => by omega
    rw [hns, int_neg_mul, int_mul_neg, hnn, Int.mul_comm ((k : Int) + 1) a.num,
        Int.mul_assoc, Int.mul_comm ((k : Int) + 1) a.den]

/-- Positivity predicate on `RatQ`. -/
private def qPosRaw (a : QRaw) : Prop := 0 < a.num

private theorem qPosRaw_wd (a b : QRaw) (h : QRel a b) : qPosRaw a = qPosRaw b := by
  unfold QRel at h
  unfold qPosRaw
  apply propext
  constructor
  · intro ha
    have hp : 0 < a.num * b.den := int_mul_pos ha (qraw_den_pos b)
    rw [h] at hp
    by_cases hb : 0 < b.num
    · exact hb
    · exfalso
      rcases (by omega : b.num = 0 ∨ 0 < -b.num) with hz | hneg
      · rw [hz, int_zero_mul] at hp; omega
      · have hnp := int_mul_pos hneg (qraw_den_pos a)
        rw [int_neg_mul] at hnp
        omega
  · intro hb
    have hp : 0 < b.num * a.den := int_mul_pos hb (qraw_den_pos a)
    rw [← h] at hp
    by_cases ha : 0 < a.num
    · exact ha
    · exfalso
      rcases (by omega : a.num = 0 ∨ 0 < -a.num) with hz | hneg
      · rw [hz, int_zero_mul] at hp; omega
      · have hnp := int_mul_pos hneg (qraw_den_pos b)
        rw [int_neg_mul] at hnp
        omega

def qPos : RatQ → Prop := Quot.lift qPosRaw qPosRaw_wd

private theorem qPos_add {x y : RatQ} (hx : qPos x) (hy : qPos y) : qPos (x + y) := by
  obtain ⟨a, rfl⟩ := q_rep x
  obtain ⟨b, rfl⟩ := q_rep y
  change 0 < a.num at hx
  change 0 < b.num at hy
  change 0 < a.num * b.den + b.num * a.den
  have h1 := int_mul_pos hx (qraw_den_pos b)
  have h2 := int_mul_pos hy (qraw_den_pos a)
  omega

private theorem qPos_not_zero : ¬ qPos (0 : RatQ) := by
  change ¬ (0 < (0 : Int))
  omega

private theorem qPos_trichotomy (x : RatQ) : x = 0 ∨ qPos x ∨ qPos (-x) := by
  obtain ⟨a, rfl⟩ := q_rep x
  by_cases hz : a.num = 0
  · left
    exact Quot.sound (by unfold QRel qZeroRaw; rw [hz, int_zero_mul, int_zero_mul])
  · by_cases hp : 0 < a.num
    · exact Or.inr (Or.inl hp)
    · right; right
      change 0 < -a.num
      omega

-- ============================================================================
-- Section 3: The Hantzsche-Wendt / Promislow Group `QEl`
-- ============================================================================

structure QEl where
  u : Int
  v : Int
  w : Int
  parity : isEven (u - w) = true

private theorem qEl_ext {a b : QEl} (hu : a.u = b.u) (hv : a.v = b.v) (hw : a.w = b.w) :
    a = b := by
  rcases a with ⟨u1, v1, w1, p1⟩
  rcases b with ⟨u2, v2, w2, p2⟩
  dsimp only at hu hv hw
  subst hu
  subst hv
  subst hw
  rfl

def qOne : QEl := ⟨0, 0, 0, rfl⟩

def qMul (a b : QEl) : QEl :=
  ⟨a.u + sgn a.v * b.u,
   a.v + sgn a.u * b.v,
   a.w + sgn (a.u + a.v) * b.w,
   by
     have hsub : (a.u + sgn a.v * b.u) - (a.w + sgn (a.u + a.v) * b.w) =
         (a.u + sgn a.v * b.u) + -(a.w + sgn (a.u + a.v) * b.w) := by omega
     rw [hsub, isEven_add_bool]
     have ha : isEven (a.u - a.w) = true := a.parity
     have hb : isEven (b.u - b.w) = true := b.parity
     have h1 : isEven (sgn a.v * b.u) = isEven b.u := sgn_mul_same_parity a.v b.u
     have h2 : isEven (sgn (a.u + a.v) * b.w) = isEven b.w := sgn_mul_same_parity (a.u + a.v) b.w
     have hbuw : isEven b.u = isEven b.w := by
       obtain ⟨kb, hkb⟩ := (isEven_iff (b.u - b.w)).mp hb
       cases hbu : isEven b.u <;> cases hbw : isEven b.w
       · rfl
       · obtain ⟨m1, hm1⟩ := (isEven_false_iff b.u).mp hbu
         obtain ⟨m2, hm2⟩ := (isEven_iff b.w).mp hbw
         omega
       · obtain ⟨m1, hm1⟩ := (isEven_iff b.u).mp hbu
         obtain ⟨m2, hm2⟩ := (isEven_false_iff b.w).mp hbw
         omega
       · rfl
     have heq_rhs : isEven (sgn a.v * b.u) = isEven (sgn (a.u + a.v) * b.w) := by
       rw [h1, h2, hbuw]
     have heq_lhs : isEven a.u = isEven a.w := by
       obtain ⟨ka, hka⟩ := (isEven_iff (a.u - a.w)).mp ha
       cases hau : isEven a.u <;> cases haw : isEven a.w
       · rfl
       · obtain ⟨m1, hm1⟩ := (isEven_false_iff a.u).mp hau
         obtain ⟨m2, hm2⟩ := (isEven_iff a.w).mp haw
         omega
       · obtain ⟨m1, hm1⟩ := (isEven_iff a.u).mp hau
         obtain ⟨m2, hm2⟩ := (isEven_false_iff a.w).mp haw
         omega
       · rfl
     have hLHS : isEven (a.u + sgn a.v * b.u) = (isEven a.u == isEven (sgn a.v * b.u)) :=
       isEven_add_bool _ _
     have hRHS : isEven (-(a.w + sgn (a.u + a.v) * b.w)) =
         (isEven a.w == isEven (sgn (a.u + a.v) * b.w)) := by
       rw [isEven_neg_iff, isEven_add_bool]
     rw [hLHS, hRHS, heq_lhs, heq_rhs]
     cases isEven a.w <;> cases isEven (sgn (a.u + a.v) * b.w) <;> rfl⟩

def qInv (a : QEl) : QEl :=
  ⟨-(sgn a.v * a.u),
   -(sgn a.u * a.v),
   -(sgn (a.u + a.v) * a.w),
   by
     have ha : isEven (a.u - a.w) = true := a.parity
     have hauw : isEven a.u = isEven a.w := by
       obtain ⟨ka, hka⟩ := (isEven_iff (a.u - a.w)).mp ha
       cases hau : isEven a.u <;> cases haw : isEven a.w
       · rfl
       · obtain ⟨m1, hm1⟩ := (isEven_false_iff a.u).mp hau
         obtain ⟨m2, hm2⟩ := (isEven_iff a.w).mp haw
         omega
       · obtain ⟨m1, hm1⟩ := (isEven_iff a.u).mp hau
         obtain ⟨m2, hm2⟩ := (isEven_false_iff a.w).mp haw
         omega
       · rfl
     have hd : -(sgn a.v * a.u) - -(sgn (a.u + a.v) * a.w) =
         -(sgn a.v * a.u) + (sgn (a.u + a.v) * a.w) := by omega
     rw [hd, isEven_add_bool, isEven_neg_iff, sgn_mul_same_parity, sgn_mul_same_parity, hauw]
     cases isEven a.w <;> rfl⟩

instance : Grp QEl where
  one := qOne
  mul := qMul
  inv := qInv
  mul_assoc := fun x y z => by
    apply qEl_ext
    · change (x.u + sgn x.v * y.u) + sgn (x.v + sgn x.u * y.v) * z.u =
          x.u + sgn x.v * (y.u + sgn y.v * z.u)
      rw [sgn_add, sgn_sgn_mul, Int.mul_add, Int.mul_assoc (sgn x.v) (sgn y.v) z.u, Int.add_assoc]
    · change (x.v + sgn x.u * y.v) + sgn (x.u + sgn x.v * y.u) * z.v =
          x.v + sgn x.u * (y.v + sgn y.u * z.v)
      rw [sgn_add, sgn_sgn_mul, Int.mul_add, Int.mul_assoc (sgn x.u) (sgn y.u) z.v, Int.add_assoc]
    · change (x.w + sgn (x.u + x.v) * y.w) +
          sgn ((x.u + sgn x.v * y.u) + (x.v + sgn x.u * y.v)) * z.w =
          x.w + sgn (x.u + x.v) * (y.w + sgn (y.u + y.v) * z.w)
      have hs : sgn ((x.u + sgn x.v * y.u) + (x.v + sgn x.u * y.v)) =
          sgn (x.u + x.v) * sgn (y.u + y.v) := by
        rw [sgn_add, sgn_add, sgn_add, sgn_sgn_mul, sgn_sgn_mul]
        rw [sgn_add x.u x.v, sgn_add y.u y.v]
        rw [Int.mul_assoc (sgn x.u) (sgn y.u) (sgn x.v * sgn y.v)]
        rw [int_mul_left_comm (sgn y.u) (sgn x.v) (sgn y.v)]
        rw [← Int.mul_assoc]
      rw [hs, Int.mul_add, Int.mul_assoc (sgn (x.u + x.v)) (sgn (y.u + y.v)) z.w, Int.add_assoc]
  one_mul := fun x => by
    apply qEl_ext
    · change 0 + sgn 0 * x.u = x.u
      have hs0 : sgn 0 = 1 := rfl
      rw [hs0, Int.one_mul]; omega
    · change 0 + sgn 0 * x.v = x.v
      have hs0 : sgn 0 = 1 := rfl
      rw [hs0, Int.one_mul]; omega
    · change 0 + sgn (0 + 0) * x.w = x.w
      have hs0 : sgn (0 + 0) = 1 := rfl
      rw [hs0, Int.one_mul]; omega
  inv_mul_cancel := fun x => by
    apply qEl_ext
    · change -(sgn x.v * x.u) + sgn (-(sgn x.u * x.v)) * x.u = 0
      rw [sgn_neg, sgn_sgn_mul]; omega
    · change -(sgn x.u * x.v) + sgn (-(sgn x.v * x.u)) * x.v = 0
      rw [sgn_neg, sgn_sgn_mul]; omega
    · change -(sgn (x.u + x.v) * x.w) + sgn (-(sgn x.v * x.u) + -(sgn x.u * x.v)) * x.w = 0
      have hs : sgn (-(sgn x.v * x.u) + -(sgn x.u * x.v)) = sgn (x.u + x.v) := by
        rw [sgn_add, sgn_neg, sgn_neg, sgn_sgn_mul, sgn_sgn_mul, sgn_add]
      rw [hs]; omega

private theorem qEl_pow_even {q : QEl} (hu : isEven q.u = true) (hv : isEven q.v = true) :
    ∀ (n : Nat),
      (grpPow q n).u = (n : Int) * q.u ∧
      (grpPow q n).v = (n : Int) * q.v ∧
      (grpPow q n).w = (n : Int) * q.w
  | 0 => ⟨(int_zero_mul q.u).symm, (int_zero_mul q.v).symm, (int_zero_mul q.w).symm⟩
  | n + 1 => by
    obtain ⟨ihu, ihv, ihw⟩ := qEl_pow_even hu hv n
    have hpu : isEven ((grpPow q n).u) = true := by
      rw [ihu]
      obtain ⟨ku, hku⟩ := (isEven_iff q.u).mp hu
      rw [hku, ← Int.mul_assoc, Int.mul_comm (n : Int) 2, Int.mul_assoc]
      exact isEven_of_two_mul _
    have hpv : isEven ((grpPow q n).v) = true := by
      rw [ihv]
      obtain ⟨kv, hkv⟩ := (isEven_iff q.v).mp hv
      rw [hkv, ← Int.mul_assoc, Int.mul_comm (n : Int) 2, Int.mul_assoc]
      exact isEven_of_two_mul _
    have hpuv : isEven ((grpPow q n).u + (grpPow q n).v) = true := by
      rw [isEven_add_bool, hpu, hpv]; rfl
    change (grpPow q n * q).u = ((n + 1 : Nat) : Int) * q.u ∧
      (grpPow q n * q).v = ((n + 1 : Nat) : Int) * q.v ∧
      (grpPow q n * q).w = ((n + 1 : Nat) : Int) * q.w
    have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hn, int_add_mul, int_add_mul, int_add_mul, Int.one_mul, Int.one_mul, Int.one_mul]
    change (grpPow q n).u + sgn (grpPow q n).v * q.u = (n : Int) * q.u + q.u ∧
      (grpPow q n).v + sgn (grpPow q n).u * q.v = (n : Int) * q.v + q.v ∧
      (grpPow q n).w + sgn ((grpPow q n).u + (grpPow q n).v) * q.w = (n : Int) * q.w + q.w
    rw [sgn_eq_one_of_even hpv, sgn_eq_one_of_even hpu, sgn_eq_one_of_even hpuv,
        Int.one_mul, Int.one_mul, Int.one_mul, ihu, ihv, ihw]
    exact ⟨rfl, rfl, rfl⟩

private theorem qEl_mul_parity (a b : QEl) :
    isEven (a * b).u = (isEven a.u == isEven b.u) ∧
    isEven (a * b).v = (isEven a.v == isEven b.v) := by
  change isEven (a.u + sgn a.v * b.u) = (isEven a.u == isEven b.u) ∧
    isEven (a.v + sgn a.u * b.v) = (isEven a.v == isEven b.v)
  rw [isEven_add_bool, isEven_add_bool, sgn_mul_same_parity, sgn_mul_same_parity]
  exact ⟨rfl, rfl⟩

private theorem qEl_sq_parity (q : QEl) :
    isEven (q * q).u = true ∧ isEven (q * q).v = true := by
  obtain ⟨hu, hv⟩ := qEl_mul_parity q q
  rw [hu, hv]
  constructor
  · cases isEven q.u <;> rfl
  · cases isEven q.v <;> rfl

private theorem qEl_odd_pow_parity (q : QEl) :
    ∀ (k : Nat),
      isEven (grpPow q (2 * k + 1)).u = isEven q.u ∧
      isEven (grpPow q (2 * k + 1)).v = isEven q.v
  | 0 => by
    change isEven (1 * q).u = isEven q.u ∧ isEven (1 * q).v = isEven q.v
    rw [grp_one_mul]
    exact ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨ihu, ihv⟩ := qEl_odd_pow_parity q k
    have hstep : 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 := by omega
    rw [hstep, grpPow, grpPow]
    obtain ⟨hu1, hv1⟩ := qEl_mul_parity (grpPow q (2 * k + 1)) q
    obtain ⟨hu2, hv2⟩ := qEl_mul_parity (grpPow q (2 * k + 1) * q) q
    rw [hu2, hv2, hu1, hv1, ihu, ihv]
    constructor
    · cases isEven q.u <;> rfl
    · cases isEven q.v <;> rfl

theorem qEl_torsionFree : IsTorsionFree QEl := by
  intro q n hn hp
  by_cases hev : isEven q.u = true ∧ isEven q.v = true
  · obtain ⟨hu, hv, hw⟩ := qEl_pow_even hev.1 hev.2 n
    rw [hp] at hu hv hw
    have hu0 : q.u = 0 := by
      rcases int_mul_eq_zero hu.symm with hn0 | hq0
      · exfalso; omega
      · exact hq0
    have hv0 : q.v = 0 := by
      rcases int_mul_eq_zero hv.symm with hn0 | hq0
      · exfalso; omega
      · exact hq0
    have hw0 : q.w = 0 := by
      rcases int_mul_eq_zero hw.symm with hn0 | hq0
      · exfalso; omega
      · exact hq0
    exact qEl_ext hu0 hv0 hw0
  · exfalso
    by_cases hn2 : n % 2 = 0
    · let k := n / 2
      have hnk : n = 2 * k := by omega
      have hkpos : 0 < k := by omega
      rw [hnk, grpPow_mul] at hp
      have hq2_eq : grpPow q 2 = q * q := by
        change (1 * q) * q = q * q
        rw [grp_one_mul]
      rw [hq2_eq] at hp
      obtain ⟨hqu, hqv⟩ := qEl_sq_parity q
      obtain ⟨hu, hv, hw⟩ := qEl_pow_even hqu hqv k
      rw [hp] at hu hv hw
      have hq2u : (q * q).u = 0 := by
        rcases int_mul_eq_zero hu.symm with hk0 | h0
        · exfalso; omega
        · exact h0
      have hq2v : (q * q).v = 0 := by
        rcases int_mul_eq_zero hv.symm with hk0 | h0
        · exfalso; omega
        · exact h0
      have hq2w : (q * q).w = 0 := by
        rcases int_mul_eq_zero hw.symm with hk0 | h0
        · exfalso; omega
        · exact h0
      cases hqu_b : isEven q.u
      · obtain ⟨ku, hku⟩ := (isEven_false_iff q.u).mp hqu_b
        cases hqv_b : isEven q.v
        · -- u odd, v odd => w odd and sgn(u+v)=1 => (q*q).w = 2*q.w != 0
          have hqw_b : isEven q.w = false := by
            have hpar := q.parity
            obtain ⟨kp, hkp⟩ := (isEven_iff (q.u - q.w)).mp hpar
            exact (isEven_false_iff q.w).mpr ⟨ku - kp, by omega⟩
          obtain ⟨kw, hkw⟩ := (isEven_false_iff q.w).mp hqw_b
          have hsuv : sgn (q.u + q.v) = 1 := by
            unfold sgn
            rw [isEven_add_bool, hqu_b, hqv_b]
            rfl
          change q.w + sgn (q.u + q.v) * q.w = 0 at hq2w
          rw [hsuv, Int.one_mul] at hq2w
          omega
        · -- u odd, v even => sgn(v)=1 => (q*q).u = 2*q.u != 0
          change q.u + sgn q.v * q.u = 0 at hq2u
          rw [sgn_eq_one_of_even hqv_b, Int.one_mul] at hq2u
          omega
      · -- u even => v must be odd => sgn(u)=1 => (q*q).v = 2*q.v != 0
        have hqv_b : isEven q.v = false := by
          cases hvb : isEven q.v
          · rfl
          · exfalso; exact hev ⟨hqu_b, hvb⟩
        obtain ⟨kv, hkv⟩ := (isEven_false_iff q.v).mp hqv_b
        change q.v + sgn q.u * q.v = 0 at hq2v
        rw [sgn_eq_one_of_even hqu_b, Int.one_mul] at hq2v
        omega
    · let k := n / 2
      have hnk : n = 2 * k + 1 := by omega
      rw [hnk] at hp
      obtain ⟨hu, hv⟩ := qEl_odd_pow_parity q k
      rw [hp] at hu hv
      have h1u : isEven (1 : QEl).u = true := rfl
      have h1v : isEven (1 : QEl).v = true := rfl
      rw [h1u] at hu
      rw [h1v] at hv
      exact hev ⟨hu.symm, hv.symm⟩

-- ============================================================================
-- Section 4: `GSharp`, `ASharp`, `GSub`, `ASub` and All Problem 2.31* Hypotheses
-- ============================================================================

abbrev GSharp : Type := RatQ × QEl

private theorem gSharp_ext {x y : GSharp} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
  cases x
  cases y
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

instance : Grp GSharp where
  one := (0, 1)
  mul x y := (x.1 + y.1, x.2 * y.2)
  inv x := (-x.1, x.2⁻¹)
  mul_assoc := fun x y z => gSharp_ext (qAdd_assoc x.1 y.1 z.1) (Grp.mul_assoc x.2 y.2 z.2)
  one_mul := fun x => gSharp_ext (qZero_add x.1) (Grp.one_mul x.2)
  inv_mul_cancel := fun x => gSharp_ext (qNeg_add x.1) (Grp.inv_mul_cancel x.2)

private theorem grpPow_gSharp (x : GSharp) :
    ∀ (n : Nat), (grpPow x n).1 = qZSmul (n : Int) x.1 ∧ (grpPow x n).2 = grpPow x.2 n
  | 0 => ⟨(qZSmul_zero x.1).symm, rfl⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := grpPow_gSharp x n
    have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    constructor
    · change (grpPow x n).1 + x.1 = qZSmul ((n + 1 : Nat) : Int) x.1
      rw [ih1, hn, qZSmul_add_left, qZSmul_one]
    · change (grpPow x n).2 * x.2 = grpPow x.2 n * x.2
      rw [ih2]

theorem gSharp_torsionFree : IsTorsionFree GSharp := by
  intro x n hn hp
  obtain ⟨h1, h2⟩ := grpPow_gSharp x n
  rw [hp] at h1 h2
  have hq : x.2 = 1 := qEl_torsionFree x.2 n hn h2.symm
  have hr : x.1 = 0 := by
    obtain ⟨a, ha⟩ := q_rep x.1
    rw [← ha] at h1
    change (0 : RatQ) = Quot.mk QRel ⟨(n : Int) * a.num, a.denPred⟩ at h1
    have hrel := qrel_of_eq h1
    unfold QRel qZeroRaw at hrel
    dsimp only at hrel
    rw [int_zero_mul] at hrel
    have hna : (n : Int) * a.num = 0 := by
      rcases int_mul_eq_zero hrel.symm with h0 | hden
      · exact h0
      · exfalso
        have hdz : QRaw.den ⟨0, 0⟩ = 1 := rfl
        rw [hdz] at hden
        omega
    have ha0 : a.num = 0 := by
      rcases int_mul_eq_zero hna with hn0 | h0
      · exfalso; omega
      · exact h0
    rw [← ha]
    exact Quot.sound (by unfold QRel qZeroRaw; rw [ha0, int_zero_mul, int_zero_mul])
  exact gSharp_ext hr hq

-- Subgroups A#, G, A inside G#
def InASharp (x : GSharp) : Prop := x.2 = 1
def InG (x : GSharp) : Prop := ∃ (k : Int), x.1 = qHalf k ∧ isEven (k - x.2.u) = true
def InA (x : GSharp) : Prop := (∃ (m : Int), x.1 = qOfInt m) ∧ x.2 = 1

abbrev ASharp : Type := { x : GSharp // InASharp x }
abbrev GSub : Type := { x : GSharp // InG x }
abbrev ASub : Type := { x : GSharp // InA x }

private theorem inASharp_one : InASharp (1 : GSharp) := rfl

private theorem inASharp_mul {x y : GSharp} (hx : InASharp x) (hy : InASharp y) :
    InASharp (x * y) := by
  change x.2 * y.2 = 1
  rw [hx, hy, grp_one_mul]

private theorem inASharp_inv {x : GSharp} (hx : InASharp x) : InASharp (x⁻¹) := by
  change x.2⁻¹ = 1
  rw [hx, grp_inv_one]

theorem inASharp_central (g a : GSharp) (ha : InASharp a) : g * a = a * g := by
  apply gSharp_ext
  · exact qAdd_comm g.1 a.1
  · change g.2 * a.2 = a.2 * g.2
    rw [ha, grp_mul_one, grp_one_mul]

theorem inASharp_normal : IsNormalSubgroup InASharp :=
  ⟨⟨inASharp_one, fun _ _ => inASharp_mul, fun _ => inASharp_inv⟩,
   fun g a ha => by
     have hga := inASharp_central g a ha
     have hconj : g * a * g⁻¹ = a := by
       rw [hga, grp_mul_assoc, grp_mul_inv_cancel, grp_mul_one]
     rw [hconj]
     exact ha⟩

private theorem inG_one : InG (1 : GSharp) := ⟨0, qHalf_zero.symm, rfl⟩

private theorem inG_mul {x y : GSharp} (hx : InG x) (hy : InG y) : InG (x * y) := by
  obtain ⟨kx, hkx1, hkx2⟩ := hx
  obtain ⟨ky, hky1, hky2⟩ := hy
  refine ⟨kx + ky, ?_, ?_⟩
  · change x.1 + y.1 = qHalf (kx + ky)
    rw [hkx1, hky1, qHalf_add]
  · change isEven ((kx + ky) - (x.2.u + sgn x.2.v * y.2.u)) = true
    obtain ⟨mx, hmx⟩ := (isEven_iff (kx - x.2.u)).mp hkx2
    obtain ⟨my, hmy⟩ := (isEven_iff (ky - y.2.u)).mp hky2
    have hy_mod : isEven (ky - sgn x.2.v * y.2.u) = true := by
      have he1 : isEven ky = isEven y.2.u := by
        cases h1 : isEven ky <;> cases h2 : isEven y.2.u
        · rfl
        · obtain ⟨a, ha⟩ := (isEven_false_iff ky).mp h1
          obtain ⟨b, hb⟩ := (isEven_iff y.2.u).mp h2
          omega
        · obtain ⟨a, ha⟩ := (isEven_iff ky).mp h1
          obtain ⟨b, hb⟩ := (isEven_false_iff y.2.u).mp h2
          omega
        · rfl
      have hdiff : ky - sgn x.2.v * y.2.u = ky + -(sgn x.2.v * y.2.u) := by omega
      rw [hdiff, isEven_add_bool, isEven_neg_iff, sgn_mul_same_parity, he1]
      cases isEven y.2.u <;> rfl
    obtain ⟨my', hmy'⟩ := (isEven_iff (ky - sgn x.2.v * y.2.u)).mp hy_mod
    exact (isEven_iff _).mpr ⟨mx + my', by omega⟩

private theorem inG_inv {x : GSharp} (hx : InG x) : InG (x⁻¹) := by
  obtain ⟨kx, hkx1, hkx2⟩ := hx
  refine ⟨-kx, ?_, ?_⟩
  · change -x.1 = qHalf (-kx)
    rw [hkx1, qHalf_neg]
  · change isEven (-kx - -(sgn x.2.v * x.2.u)) = true
    have hpar : isEven (sgn x.2.v * x.2.u) = isEven x.2.u := sgn_mul_same_parity x.2.v x.2.u
    have hkx_eq : isEven kx = isEven x.2.u := by
      obtain ⟨m, hm⟩ := (isEven_iff (kx - x.2.u)).mp hkx2
      cases h1 : isEven kx <;> cases h2 : isEven x.2.u
      · rfl
      · obtain ⟨a, ha⟩ := (isEven_false_iff kx).mp h1
        obtain ⟨b, hb⟩ := (isEven_iff x.2.u).mp h2
        omega
      · obtain ⟨a, ha⟩ := (isEven_iff kx).mp h1
        obtain ⟨b, hb⟩ := (isEven_false_iff x.2.u).mp h2
        omega
      · rfl
    have hdiff : -kx - -(sgn x.2.v * x.2.u) = -kx + sgn x.2.v * x.2.u := by omega
    rw [hdiff, isEven_add_bool, isEven_neg_iff, hpar, hkx_eq]
    cases isEven x.2.u <;> rfl

private theorem inG_canon (q : QEl) : InG (qHalf q.u, q) :=
  ⟨q.u, rfl, by
    have hz : q.u - q.u = 0 := by omega
    rw [hz]; rfl⟩

private theorem inA_one : InA (1 : GSharp) := ⟨⟨0, rfl⟩, rfl⟩

private theorem inA_mul {x y : GSharp} (hx : InA x) (hy : InA y) : InA (x * y) := by
  obtain ⟨⟨mx, hmx⟩, hqx⟩ := hx
  obtain ⟨⟨my, hmy⟩, hqy⟩ := hy
  refine ⟨⟨mx + my, ?_⟩, ?_⟩
  · change x.1 + y.1 = qOfInt (mx + my)
    rw [hmx, hmy, qOfInt_add]
  · change x.2 * y.2 = 1
    rw [hqx, hqy, grp_one_mul]

private theorem inA_inv {x : GSharp} (hx : InA x) : InA (x⁻¹) := by
  obtain ⟨⟨mx, hmx⟩, hqx⟩ := hx
  refine ⟨⟨-mx, ?_⟩, ?_⟩
  · change -x.1 = qOfInt (-mx)
    rw [hmx, qOfInt_neg]
  · change x.2⁻¹ = 1
    rw [hqx, grp_inv_one]

theorem inA_implies_inG {x : GSharp} (hx : InA x) : InG x := by
  obtain ⟨⟨m, hm⟩, hq⟩ := hx
  refine ⟨2 * m, ?_, ?_⟩
  · rw [hm, qOfInt_eq_qHalf]
  · rw [hq]
    change isEven (2 * m - 0) = true
    have hz : 2 * m - 0 = 2 * m := by omega
    rw [hz]
    exact isEven_of_two_mul m

theorem inA_implies_inASharp {x : GSharp} (hx : InA x) : InASharp x := hx.2

theorem inA_iff_inG_and_inASharp (x : GSharp) : InA x ↔ InG x ∧ InASharp x := by
  constructor
  · intro hx
    exact ⟨inA_implies_inG hx, inA_implies_inASharp hx⟩
  · intro ⟨hg, ha⟩
    obtain ⟨k, hk1, hk2⟩ := hg
    have hu0 : x.2.u = 0 := by rw [ha]; rfl
    rw [hu0] at hk2
    have hke : isEven (k - 0) = true := hk2
    have hk0 : k - 0 = k := by omega
    rw [hk0] at hke
    obtain ⟨m, hm⟩ := (isEven_iff k).mp hke
    refine ⟨⟨m, ?_⟩, ha⟩
    rw [hk1, hm, qOfInt_eq_qHalf]

instance : Grp ASharp where
  one := ⟨1, inASharp_one⟩
  mul x y := ⟨x.1 * y.1, inASharp_mul x.2 y.2⟩
  inv x := ⟨x.1⁻¹, inASharp_inv x.2⟩
  mul_assoc := fun x y z => subtype_ext (Grp.mul_assoc x.1 y.1 z.1)
  one_mul := fun x => subtype_ext (Grp.one_mul x.1)
  inv_mul_cancel := fun x => subtype_ext (Grp.inv_mul_cancel x.1)

instance : Grp GSub where
  one := ⟨1, inG_one⟩
  mul x y := ⟨x.1 * y.1, inG_mul x.2 y.2⟩
  inv x := ⟨x.1⁻¹, inG_inv x.2⟩
  mul_assoc := fun x y z => subtype_ext (Grp.mul_assoc x.1 y.1 z.1)
  one_mul := fun x => subtype_ext (Grp.one_mul x.1)
  inv_mul_cancel := fun x => subtype_ext (Grp.inv_mul_cancel x.1)

instance : Grp ASub where
  one := ⟨1, inA_one⟩
  mul x y := ⟨x.1 * y.1, inA_mul x.2 y.2⟩
  inv x := ⟨x.1⁻¹, inA_inv x.2⟩
  mul_assoc := fun x y z => subtype_ext (Grp.mul_assoc x.1 y.1 z.1)
  one_mul := fun x => subtype_ext (Grp.one_mul x.1)
  inv_mul_cancel := fun x => subtype_ext (Grp.inv_mul_cancel x.1)

private theorem grpPow_aSharp_val (x : ASharp) :
    ∀ (n : Nat), (grpPow x n).1 = grpPow x.1 n
  | 0 => rfl
  | n + 1 => by
    change (grpPow x n).1 * x.1 = grpPow x.1 n * x.1
    rw [grpPow_aSharp_val x n]

def gSubIncl : GrpHom GSub GSharp :=
  { toFun := Subtype.val
    map_mul := fun _ _ => rfl }

theorem gSubIncl_inj {x y : GSub} (h : gSubIncl.toFun x = gSubIncl.toFun y) : x = y :=
  subtype_ext h

theorem aSub_abelian : IsAbelian ASub := fun x y => by
  apply subtype_ext
  exact inASharp_central x.1 y.1 (inA_implies_inASharp y.2)

theorem inA_central_in_G (g a : GSub) (ha : InA a.1) : g * a = a * g := by
  apply subtype_ext
  exact inASharp_central g.1 a.1 (inA_implies_inASharp ha)

theorem aSharp_abelian : IsAbelian ASharp := fun x y => by
  apply subtype_ext
  exact inASharp_central x.1 y.1 y.2

theorem aSharp_torsionFree : IsTorsionFree ASharp := by
  intro x n hn hp
  apply subtype_ext
  apply gSharp_torsionFree x.1 n hn
  rw [← grpPow_aSharp_val x n, hp]
  rfl

private theorem qOne_pow : ∀ (n : Nat), grpPow (1 : QEl) n = 1
  | 0 => rfl
  | n + 1 => by
    change grpPow (1 : QEl) n * 1 = 1
    rw [qOne_pow n, grp_one_mul]

theorem aSharp_divisible : IsDivisible ASharp := by
  intro a n hn
  refine ⟨⟨(qDivInt a.1.1 n, 1), rfl⟩, ?_⟩
  apply subtype_ext
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact absurd rfl hn
    | succ k =>
      rw [grpZPow, grpPow_aSharp_val]
      let y : GSharp := (qDivInt a.1.1 (Int.ofNat (k + 1)), (1 : QEl))
      obtain ⟨h1, h2⟩ := grpPow_gSharp y (k + 1)
      apply gSharp_ext
      · have hy1 : y.1 = qDivInt a.1.1 (Int.ofNat (k + 1)) := rfl
        have hcoe : ((k + 1 : Nat) : Int) = Int.ofNat (k + 1) := rfl
        rw [h1, hy1, hcoe, qZSmul_qDivInt a.1.1 hn]
      · have hy2 : y.2 = (1 : QEl) := rfl
        rw [h2, hy2, qOne_pow (k + 1), a.2]
  | negSucc k =>
    rw [grpZPow]
    change ((grpPow (⟨(qDivInt a.1.1 (Int.negSucc k), (1 : QEl)), rfl⟩ : ASharp) (k + 1)).1)⁻¹ = a.1
    rw [grpPow_aSharp_val]
    let y : GSharp := (qDivInt a.1.1 (Int.negSucc k), (1 : QEl))
    obtain ⟨h1, h2⟩ := grpPow_gSharp y (k + 1)
    apply gSharp_ext
    · change -(grpPow y (k + 1)).1 = a.1.1
      have hy1 : y.1 = qDivInt a.1.1 (Int.negSucc k) := rfl
      rw [h1, hy1, ← qZSmul_neg_left]
      have hns : -((k + 1 : Nat) : Int) = Int.negSucc k := by omega
      rw [hns, qZSmul_qDivInt a.1.1 hn]
    · change ((grpPow y (k + 1)).2)⁻¹ = a.1.2
      have hy2 : y.2 = (1 : QEl) := rfl
      rw [h2, hy2, qOne_pow (k + 1), grp_inv_one, a.2]

theorem aSharp_isolator_of_A (a : ASharp) :
    ∃ (n : Nat), 0 < n ∧ InA (grpPow a n).1 := by
  obtain ⟨raw, hraw⟩ := q_rep a.1.1
  refine ⟨raw.denPred + 1, by omega, ?_⟩
  rw [grpPow_aSharp_val]
  obtain ⟨h1, h2⟩ := grpPow_gSharp a.1 (raw.denPred + 1)
  refine ⟨⟨raw.num, ?_⟩, ?_⟩
  · rw [h1, ← hraw]
    apply Quot.sound
    unfold QRel
    dsimp only
    have hn : ((raw.denPred + 1 : Nat) : Int) = raw.den := by unfold QRaw.den; omega
    have hd0 : QRaw.den ⟨raw.num, 0⟩ = 1 := rfl
    change (((raw.denPred + 1 : Nat) : Int) * raw.num) * QRaw.den ⟨raw.num, 0⟩ =
      raw.num * raw.den
    rw [hn, hd0, int_mul_one, Int.mul_comm]
  · rw [h2, a.2, qOne_pow (raw.denPred + 1)]

theorem aSharp_minimal_divisible (D : ASharp → Prop)
    (_hSub : IsSubgroup D)
    (hContainsA : ∀ (a : ASharp), InA a.1 → D a)
    (hDiv : ∀ (a : ASharp) (n : Int), n ≠ 0 → D a → ∃ (b : ASharp), D b ∧ grpZPow b n = a) :
    ∀ (a : ASharp), D a := by
  intro a
  obtain ⟨n, hnpos, hnA⟩ := aSharp_isolator_of_A a
  have hDa : D (grpPow a n) := hContainsA (grpPow a n) hnA
  have hn0 : (n : Int) ≠ 0 := by omega
  obtain ⟨b, hDb, hpow⟩ := hDiv (grpPow a n) (n : Int) hn0 hDa
  have hpow' : grpPow b n = grpPow a n := hpow
  have hdiff : grpPow (b * a⁻¹) n = 1 := by
    rw [grpPow_mul_comm (aSharp_abelian b (a⁻¹)) n, grpPow_inv a n, hpow', grp_mul_inv_cancel]
  have hba : b * a⁻¹ = 1 := aSharp_torsionFree (b * a⁻¹) n hnpos hdiff
  have heq : b = a := grp_eq_of_mul_inv_eq_one hba
  rw [← heq]
  exact hDb

theorem gSharp_eq_aSharp_mul_G (x : GSharp) :
    ∃ (a : GSharp) (g : GSharp), InASharp a ∧ InG g ∧ x = a * g := by
  refine ⟨(x.1 - qHalf x.2.u, 1), (qHalf x.2.u, x.2), rfl, inG_canon x.2, ?_⟩
  apply gSharp_ext
  · change x.1 = (x.1 + -qHalf x.2.u) + qHalf x.2.u
    rw [qAdd_assoc, qNeg_add, qAdd_zero]
  · change x.2 = 1 * x.2
    rw [grp_one_mul]

def nsASharp : NormalSubgroup GSharp where
  mem := InASharp
  one_mem := inASharp_one
  mul_mem := fun _ _ => inASharp_mul
  inv_mem := fun _ => inASharp_inv
  conj_mem := inASharp_normal.2

def nsAInG : NormalSubgroup GSub where
  mem := fun g => InA g.1
  one_mem := inA_one
  mul_mem := fun _ _ => inA_mul
  inv_mem := fun _ => inA_inv
  conj_mem := fun g a ha => by
    have hga := inA_central_in_G g a ha
    have hconj : g * a * g⁻¹ = a := by
      rw [hga, grp_mul_assoc, grp_mul_inv_cancel, grp_mul_one]
    rw [hconj]
    exact ha

private def qIsoToFun : QuotGrp nsASharp → QuotGrp nsAInG :=
  Quot.lift (fun x => Quot.mk (CosetRel nsAInG) ⟨(qHalf x.2.u, x.2), inG_canon x.2⟩)
    (fun x y hxy => by
      have hinv : x.2⁻¹ * y.2 = 1 := hxy
      have hq : x.2 = y.2 := grp_eq_of_inv_mul_eq_one hinv
      exact congrArg (fun q => Quot.mk (CosetRel nsAInG) ⟨(qHalf q.u, q), inG_canon q⟩) hq)

private def qIsoInvFun : QuotGrp nsAInG → QuotGrp nsASharp :=
  Quot.lift (fun g => Quot.mk (CosetRel nsASharp) g.1)
    (fun _ _ h => Quot.sound (inA_implies_inASharp h))

private theorem qIsoInvFun_mul (x y : QuotGrp nsAInG) :
    qIsoInvFun (x * y) = qIsoInvFun x * qIsoInvFun y := by
  obtain ⟨a, rfl⟩ := qgrp_rep nsAInG x
  obtain ⟨b, rfl⟩ := qgrp_rep nsAInG y
  rfl

theorem quot_iso : Nonempty (GrpIso (QuotGrp nsASharp) (QuotGrp nsAInG)) := by
  have hleft : ∀ (x : QuotGrp nsASharp), qIsoInvFun (qIsoToFun x) = x := by
    intro x
    obtain ⟨a, rfl⟩ := qgrp_rep nsASharp x
    apply Quot.sound
    change (qHalf a.2.u, a.2)⁻¹.2 * a.2 = 1
    exact grp_inv_mul_cancel a.2
  have hright : ∀ (y : QuotGrp nsAInG), qIsoToFun (qIsoInvFun y) = y := by
    intro y
    obtain ⟨g, rfl⟩ := qgrp_rep nsAInG y
    apply Quot.sound
    change InA ((⟨(qHalf g.1.2.u, g.1.2), inG_canon g.1.2⟩ : GSub)⁻¹ * g).1
    obtain ⟨k, hk1, hk2⟩ := g.2
    have hdiff : isEven (k - g.1.2.u) = true := hk2
    obtain ⟨m, hm⟩ := (isEven_iff (k - g.1.2.u)).mp hdiff
    refine ⟨⟨m, ?_⟩, ?_⟩
    · change -qHalf g.1.2.u + g.1.1 = qOfInt m
      rw [hk1, qHalf_neg, qHalf_add, qOfInt_eq_qHalf]
      have heq : -g.1.2.u + k = 2 * m := by omega
      rw [heq]
    · change g.1.2⁻¹ * g.1.2 = 1
      exact grp_inv_mul_cancel g.1.2
  refine ⟨{
    toFun := qIsoToFun
    invFun := qIsoInvFun
    left_inv := hleft
    right_inv := hright
    map_mul := fun x y => by
      have h1 : qIsoInvFun (qIsoToFun (x * y)) =
          qIsoInvFun (qIsoToFun x * qIsoToFun y) := by
        rw [hleft, qIsoInvFun_mul, hleft, hleft]
      have h2 := congrArg qIsoToFun h1
      rw [hright, hright] at h2
      exact h2 }⟩

-- Right-orderability of GSub
def InPG (g : GSub) : Prop :=
  qPos g.1.1 ∨
    (g.1.1 = 0 ∧
      (0 < g.1.2.v ∨
        (g.1.2.v = 0 ∧ 0 < g.1.2.u) ∨
        (g.1.2.v = 0 ∧ g.1.2.u = 0 ∧ 0 < g.1.2.w)))

private theorem inG_zero_even_u {g : GSub} (hz : g.1.1 = 0) : isEven g.1.2.u = true := by
  obtain ⟨k, hk1, hk2⟩ := g.2
  rw [hz] at hk1
  have hk0 : k = 0 := (qHalf_eq_zero_iff k).mp hk1.symm
  rw [hk0] at hk2
  have hzsub : 0 - g.1.2.u = -g.1.2.u := by omega
  rw [hzsub, isEven_neg_iff] at hk2
  exact hk2

theorem G_rightOrderable : RightOrderable GSub := by
  refine ⟨rightOrder_of_posCone InPG ?_ ?_ ?_⟩
  · -- closure under multiplication
    intro x y hx hy
    rcases hx with hxr | ⟨hxr0, hxq⟩
    · rcases hy with hyr | ⟨hyr0, _⟩
      · exact Or.inl (qPos_add hxr hyr)
      · left; change qPos (x.1.1 + y.1.1); rw [hyr0, qAdd_zero]; exact hxr
    · rcases hy with hyr | ⟨hyr0, hyq⟩
      · left; change qPos (x.1.1 + y.1.1); rw [hxr0, qZero_add]; exact hyr
      · right
        have hsum0 : (x * y).1.1 = 0 := by
          change x.1.1 + y.1.1 = 0
          rw [hxr0, hyr0, qZero_add]
        refine ⟨hsum0, ?_⟩
        have hxeu : isEven x.1.2.u = true := inG_zero_even_u hxr0
        have hsu : sgn x.1.2.u = 1 := sgn_eq_one_of_even hxeu
        have hv_eq : (x * y).1.2.v = x.1.2.v + y.1.2.v := by
          change x.1.2.v + sgn x.1.2.u * y.1.2.v = x.1.2.v + y.1.2.v
          rw [hsu, Int.one_mul]
        have hx_vnonneg : 0 ≤ x.1.2.v := by
          rcases hxq with hv | ⟨hv, _⟩ | ⟨hv, _, _⟩ <;> omega
        have hy_vnonneg : 0 ≤ y.1.2.v := by
          rcases hyq with hv | ⟨hv, _⟩ | ⟨hv, _, _⟩ <;> omega
        rcases hxq with hxv | ⟨hxv0, hxu⟩ | ⟨hxv0, hxu0, hxw⟩
        · exact Or.inl (by rw [hv_eq]; omega)
        · rcases hyq with hyv | ⟨hyv0, hyu⟩ | ⟨hyv0, hyu0, _⟩
          · exact Or.inl (by rw [hv_eq]; omega)
          · right; left
            refine ⟨by rw [hv_eq, hxv0, hyv0]; rfl, ?_⟩
            change 0 < x.1.2.u + sgn x.1.2.v * y.1.2.u
            rw [hxv0]; change 0 < x.1.2.u + sgn 0 * y.1.2.u
            have hs0 : sgn 0 = 1 := rfl
            rw [hs0, Int.one_mul]; omega
          · right; left
            refine ⟨by rw [hv_eq, hxv0, hyv0]; rfl, ?_⟩
            change 0 < x.1.2.u + sgn x.1.2.v * y.1.2.u
            rw [hxv0]; change 0 < x.1.2.u + sgn 0 * y.1.2.u
            have hs0 : sgn 0 = 1 := rfl
            rw [hs0, Int.one_mul]; omega
        · rcases hyq with hyv | ⟨hyv0, hyu⟩ | ⟨hyv0, hyu0, hyw⟩
          · exact Or.inl (by rw [hv_eq]; omega)
          · right; left
            refine ⟨by rw [hv_eq, hxv0, hyv0]; rfl, ?_⟩
            change 0 < x.1.2.u + sgn x.1.2.v * y.1.2.u
            rw [hxv0]; change 0 < x.1.2.u + sgn 0 * y.1.2.u
            have hs0 : sgn 0 = 1 := rfl
            rw [hs0, Int.one_mul]; omega
          · right; right
            refine ⟨by rw [hv_eq, hxv0, hyv0]; rfl, ?_, ?_⟩
            · change x.1.2.u + sgn x.1.2.v * y.1.2.u = 0
              rw [hxu0, hyu0, Int.mul_zero]; omega
            · change 0 < x.1.2.w + sgn (x.1.2.u + x.1.2.v) * y.1.2.w
              rw [hxu0, hxv0]
              have hs0 : sgn (0 + 0) = 1 := rfl
              rw [hs0, Int.one_mul]; omega
  · -- 1 ∉ P_G
    intro h1
    rcases h1 with hpos | ⟨_, hq⟩
    · exact qPos_not_zero hpos
    · rcases hq with hv | ⟨_, hu⟩ | ⟨_, _, hw⟩
      · change (0 : Int) < 0 at hv; omega
      · change (0 : Int) < 0 at hu; omega
      · change (0 : Int) < 0 at hw; omega
  · -- trichotomy
    intro x
    rcases qPos_trichotomy x.1.1 with hr0 | hrp | hrn
    · have hinv0 : (x⁻¹).1.1 = 0 := by
        change -x.1.1 = 0
        rw [hr0, qNeg_zero]
      have hxeu : isEven x.1.2.u = true := inG_zero_even_u hr0
      have hsu : sgn x.1.2.u = 1 := sgn_eq_one_of_even hxeu
      have hinv_v : (x⁻¹).1.2.v = -x.1.2.v := by
        change -(sgn x.1.2.u * x.1.2.v) = -x.1.2.v
        rw [hsu, Int.one_mul]
      by_cases hvp : 0 < x.1.2.v
      · exact Or.inr (Or.inl (Or.inr ⟨hr0, Or.inl hvp⟩))
      · by_cases hvn : x.1.2.v < 0
        · exact Or.inr (Or.inr (Or.inr ⟨hinv0, Or.inl (by rw [hinv_v]; omega)⟩))
        · have hv0 : x.1.2.v = 0 := by omega
          have hinv_v0 : (x⁻¹).1.2.v = 0 := by rw [hinv_v, hv0]; omega
          have hinv_u : (x⁻¹).1.2.u = -x.1.2.u := by
            change -(sgn x.1.2.v * x.1.2.u) = -x.1.2.u
            rw [hv0]
            have hs0 : sgn 0 = 1 := rfl
            rw [hs0, Int.one_mul]
          by_cases hup : 0 < x.1.2.u
          · exact Or.inr (Or.inl (Or.inr ⟨hr0, Or.inr (Or.inl ⟨hv0, hup⟩)⟩))
          · by_cases hun : x.1.2.u < 0
            · exact Or.inr (Or.inr (Or.inr ⟨hinv0, Or.inr (Or.inl ⟨hinv_v0, by rw [hinv_u]; omega⟩)⟩))
            · have hu0 : x.1.2.u = 0 := by omega
              have hinv_u0 : (x⁻¹).1.2.u = 0 := by rw [hinv_u, hu0]; omega
              have hinv_w : (x⁻¹).1.2.w = -x.1.2.w := by
                change -(sgn (x.1.2.u + x.1.2.v) * x.1.2.w) = -x.1.2.w
                rw [hu0, hv0]
                have hs0 : sgn (0 + 0) = 1 := rfl
                rw [hs0, Int.one_mul]
              by_cases hwp : 0 < x.1.2.w
              · exact Or.inr (Or.inl (Or.inr ⟨hr0, Or.inr (Or.inr ⟨hv0, hu0, hwp⟩)⟩))
              · by_cases hwn : x.1.2.w < 0
                · exact Or.inr (Or.inr (Or.inr ⟨hinv0, Or.inr (Or.inr ⟨hinv_v0, hinv_u0, by rw [hinv_w]; omega⟩)⟩))
                · have hw0 : x.1.2.w = 0 := by omega
                  left
                  apply subtype_ext
                  apply gSharp_ext hr0
                  exact qEl_ext hu0 hv0 hw0
    · exact Or.inr (Or.inl (Or.inl hrp))
    · exact Or.inr (Or.inr (Or.inl hrn))

-- ============================================================================
-- Section 5: Unique Product Theorem, Promislow 14-Set, and Main Refutation
-- ============================================================================

def HasUniqueProduct {G : Type} [Grp G] (X Y : List G) : Prop :=
  ∃ (x : G) (y : G), x ∈ X ∧ y ∈ Y ∧
    ∀ (x' : G) (y' : G), x' ∈ X → y' ∈ Y → x' * y' = x * y → x' = x ∧ y' = y

private theorem list_max_by {α G : Type} [Grp G] (ro : RightOrder G)
    (f : α → G) (L : List α) (hL : L ≠ []) :
    ∃ (m : α), m ∈ L ∧ ∀ (z : α), z ∈ L → ro.le (f z) (f m) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, by simp, fun z hz => ?_⟩
      simp at hz
      rw [hz]
      exact ro.le_refl (f a)
    | cons b bs =>
      have hne : b :: bs ≠ [] := fun h => by cases h
      obtain ⟨m, hm_mem, hm_max⟩ := ih hne
      cases ro.le_total (f a) (f m) with
      | inl ham =>
        refine ⟨m, by simp [hm_mem], fun z hz => ?_⟩
        simp at hz
        cases hz with
        | inl hza => rw [hza]; exact ham
        | inr hzt => exact hm_max z (by simp [hzt])
      | inr hma =>
        refine ⟨a, by simp, fun z hz => ?_⟩
        simp at hz
        cases hz with
        | inl hza => rw [hza]; exact ro.le_refl (f a)
        | inr hzt => exact ro.le_trans (f z) (f m) (f a) (hm_max z (by simp [hzt])) hma

theorem rightOrder_hasUniqueProduct {G : Type} [Grp G] (ro : RightOrder G)
    (X Y : List G) (hX : X ≠ []) (hY : Y ≠ []) : HasUniqueProduct X Y := by
  obtain ⟨xMax, hxMax_mem, hxMax_le⟩ := list_max_by ro (fun x => x) X hX
  obtain ⟨yStar, hyStar_mem, hyStar_le⟩ := list_max_by ro (fun y => xMax * y) Y hY
  refine ⟨xMax, yStar, hxMax_mem, hyStar_mem, fun x' y' hx' hy' heq => ?_⟩
  have h1 : ro.le (x' * y') (xMax * y') := ro.mul_le_mul_right x' xMax y' (hxMax_le x' hx')
  have h2 : ro.le (xMax * y') (xMax * yStar) := hyStar_le y' hy'
  rw [heq] at h1
  have hxy : xMax * y' = xMax * yStar := (ro.le_antisymm (xMax * yStar) (xMax * y') h1 h2).symm
  have hyEq : y' = yStar := grp_mul_left_cancel hxy
  rw [hyEq] at heq
  have hxEq : x' = xMax := grp_mul_right_cancel heq
  exact ⟨hxEq, hyEq⟩

-- Promislow's 14-element non-UP subset of QEl and its 196-pair mate table
private def sTriple : Nat → Int × Int × Int
  | 0 => (0, -2, 0)
  | 1 => (0, 2, 0)
  | 2 => (-1, -2, -1)
  | 3 => (-1, 0, -1)
  | 4 => (-1, 0, 1)
  | 5 => (1, 0, -1)
  | 6 => (1, 0, 1)
  | 7 => (1, 2, -1)
  | 8 => (-1, -1, -1)
  | 9 => (-1, -1, 1)
  | 10 => (-1, 1, -1)
  | 11 => (-1, 1, 1)
  | 12 => (1, -1, 1)
  | 13 => (1, 1, -1)
  | _ => (0, 0, 0)

private def rawQMul (a b : Int × Int × Int) : Int × Int × Int :=
  (a.1 + sgn a.2.1 * b.1,
   a.2.1 + sgn a.1 * b.2.1,
   a.2.2 + sgn (a.1 + a.2.1) * b.2.2)

private def mateRow : Nat → List (Nat × Nat)
  | 0 => [(2,7), (1,0), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1), (8,1), (9,1), (10,1), (11,1), (12,1), (13,1)]
  | 1 => [(3,5), (7,2), (2,0), (3,0), (4,0), (5,0), (6,0), (7,0), (8,0), (9,0), (10,0), (11,0), (12,0), (13,0)]
  | 2 => [(1,2), (0,2), (3,3), (9,13), (8,13), (3,7), (8,10), (0,0), (3,10), (3,11), (9,7), (8,7), (5,11), (12,7)]
  | 3 => [(1,3), (0,3), (10,12), (4,4), (10,13), (4,6), (5,4), (8,11), (4,9), (10,5), (4,11), (8,5), (5,9), (5,10)]
  | 4 => [(1,4), (0,4), (11,12), (9,12), (8,12), (6,3), (5,3), (9,11), (11,6), (10,6), (9,6), (8,6), (5,8), (6,10)]
  | 5 => [(1,5), (0,5), (7,3), (6,4), (8,8), (6,6), (13,10), (12,10), (6,9), (7,11), (6,11), (8,3), (13,3), (12,3)]
  | 6 => [(1,6), (0,6), (11,9), (9,9), (8,9), (12,9), (7,7), (12,11), (11,4), (7,10), (9,4), (8,4), (7,13), (12,4)]
  | 7 => [(1,7), (0,7), (1,1), (10,9), (10,8), (13,9), (13,8), (12,8), (11,2), (10,2), (9,2), (8,2), (13,2), (12,2)]
  | 8 => [(1,8), (0,8), (10,3), (13,7), (9,3), (10,7), (9,5), (2,11), (10,10), (9,8), (2,6), (9,10), (11,13), (2,4)]
  | 9 => [(1,9), (0,9), (10,4), (12,5), (12,6), (11,7), (4,10), (2,10), (10,11), (11,11), (12,13), (4,7), (4,3), (2,3)]
  | 10 => [(1,10), (0,10), (7,9), (13,5), (11,3), (3,9), (11,5), (2,9), (7,4), (11,8), (13,13), (11,10), (3,2), (3,4)]
  | 11 => [(1,11), (0,11), (7,8), (13,6), (6,8), (3,8), (4,8), (2,8), (13,12), (6,2), (0,1), (12,12), (4,2), (2,2)]
  | 12 => [(1,12), (0,12), (13,4), (5,13), (6,13), (3,13), (4,13), (2,13), (13,11), (6,5), (5,7), (6,7), (4,5), (2,5)]
  | 13 => [(1,13), (0,13), (7,12), (5,12), (6,12), (3,12), (4,12), (2,12), (7,6), (7,5), (5,6), (5,5), (5,2), (3,6)]
  | _ => []

private def listGetPair (d : Nat × Nat) : List (Nat × Nat) → Nat → Nat × Nat
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetPair d xs n

private def mateOf (i j : Nat) : Nat × Nat := listGetPair (0, 0) (mateRow i) j

private def natLtb : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => natLtb a b

private theorem natLtb_lt : ∀ (a b : Nat), natLtb a b = true → a < b := by
  intro a b
  induction b generalizing a with
  | zero =>
    intro h
    cases a <;> cases h
  | succ b' ih =>
    intro h
    cases a with
    | zero => omega
    | succ a' =>
      have h' : natLtb a' b' = true := h
      have hlt := ih a' h'
      omega

private def natEqb : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqb a b

private theorem natEqb_eq : ∀ (a b : Nat), natEqb a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg Nat.succ (natEqb_eq a b h)

private theorem natEqb_refl : ∀ (a : Nat), natEqb a a = true
  | 0 => rfl
  | a + 1 => natEqb_refl a

private theorem natNeqb_ne {a b : Nat} (h : (!(natEqb a b)) = true) : a ≠ b := by
  intro heq
  subst heq
  rw [natEqb_refl a] at h
  cases h

private def intEqb : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => natEqb m n
  | Int.negSucc m, Int.negSucc n => natEqb m n
  | _, _ => false

private theorem intEqb_eq {a b : Int} (h : intEqb a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (natEqb_eq m n h)
    | negSucc _ => cases h
  | negSucc m =>
    cases b with
    | ofNat _ => cases h
    | negSucc n => exact congrArg Int.negSucc (natEqb_eq m n h)

private theorem intEqb_refl (a : Int) : intEqb a a = true := by
  cases a with
  | ofNat m => exact natEqb_refl m
  | negSucc m => exact natEqb_refl m

private def tripleEqb (a b : Int × Int × Int) : Bool :=
  intEqb a.1 b.1 && intEqb a.2.1 b.2.1 && intEqb a.2.2 b.2.2

private theorem andb_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => cases h
  | true => rfl

private theorem andb_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => cases h
  | true => exact h

private theorem orb_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

private theorem tripleEqb_eq {a b : Int × Int × Int} (h : tripleEqb a b = true) : a = b := by
  unfold tripleEqb at h
  have h1 : intEqb a.1 b.1 = true := andb_left (andb_left h)
  have h2 : intEqb a.2.1 b.2.1 = true := andb_right (andb_left h)
  have h3 : intEqb a.2.2 b.2.2 = true := andb_right h
  have e1 := intEqb_eq h1
  have e2 := intEqb_eq h2
  have e3 := intEqb_eq h3
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  dsimp only at e1 e2 e3
  subst e1
  subst e2
  subst e3
  rfl

private theorem tripleEqb_refl (a : Int × Int × Int) : tripleEqb a a = true := by
  unfold tripleEqb
  rw [intEqb_refl a.1, intEqb_refl a.2.1, intEqb_refl a.2.2]
  rfl

private def allN (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allN k p

private theorem allN_spec (n : Nat) (p : Nat → Bool) (h : allN n p = true) :
    ∀ (i : Nat), i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    unfold allN at h
    cases hp : p k <;> cases ha : allN k p
    · rw [hp, ha] at h; cases h
    · rw [hp, ha] at h; cases h
    · rw [hp, ha] at h; cases h
    · by_cases hik : i = k
      · rw [hik]; exact hp
      · exact ih ha i (by omega)

private theorem checkParity14_ok :
    allN 14 (fun i => isEven ((sTriple i).1 - (sTriple i).2.2)) = true := by decide

private theorem sTriple_parity (i : Nat) (hi : i < 14) :
    isEven ((sTriple i).1 - (sTriple i).2.2) = true :=
  allN_spec 14 (fun k => isEven ((sTriple k).1 - (sTriple k).2.2)) checkParity14_ok i hi

private theorem checkDistinct14_ok :
    allN 14 (fun i => allN 14 (fun j => natEqb i j || !(tripleEqb (sTriple i) (sTriple j)))) =
      true := by decide

private theorem sTriple_inj {i j : Nat} (hi : i < 14) (hj : j < 14)
    (heq : sTriple i = sTriple j) : i = j := by
  have h1 := allN_spec 14
    (fun a => allN 14 (fun b => natEqb a b || !(tripleEqb (sTriple a) (sTriple b))))
    checkDistinct14_ok i hi
  have h2 := allN_spec 14
    (fun b => natEqb i b || !(tripleEqb (sTriple i) (sTriple b))) h1 j hj
  rcases orb_elim h2 with hij | hne
  · exact natEqb_eq i j hij
  · exfalso
    rw [heq, tripleEqb_refl (sTriple j)] at hne
    cases hne

private theorem checkMates196_ok :
    allN 14 (fun i => allN 14 (fun j =>
      let p := mateOf i j
      natLtb p.1 14 && natLtb p.2 14 &&
        ((!(natEqb p.1 i)) || (!(natEqb p.2 j))) &&
        tripleEqb (rawQMul (sTriple i) (sTriple j)) (rawQMul (sTriple p.1) (sTriple p.2)))) =
      true := by decide

private def sQEl (i : Nat) (hi : i < 14) : QEl :=
  ⟨(sTriple i).1, (sTriple i).2.1, (sTriple i).2.2, sTriple_parity i hi⟩

private def mkPromislowAux : (n : Nat) → n ≤ 14 → List QEl
  | 0, _ => []
  | n + 1, h => sQEl n h :: mkPromislowAux n (Nat.le_of_lt h)

def promislowQ : List QEl := mkPromislowAux 14 (Nat.le_refl 14)

private theorem promislowQ_nonempty : promislowQ ≠ [] := by
  unfold promislowQ mkPromislowAux
  intro h
  cases h

private theorem triple_ext {a b : Int × Int × Int}
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2 = b.2.2) : a = b := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  dsimp only at h1 h2 h3
  subst h1
  subst h2
  subst h3
  rfl

private theorem mem_mkPromislowAux_of_lt :
    ∀ (n : Nat) (hn : n ≤ 14) (i : Nat) (hi : i < n),
      sQEl i (by omega) ∈ mkPromislowAux n hn
  | 0, _, _, hi => by omega
  | k + 1, hn, i, hi => by
    unfold mkPromislowAux
    by_cases hik : i = k
    · subst hik; simp
    · simp [mem_mkPromislowAux_of_lt k (Nat.le_of_lt hn) i (by omega)]

private theorem exists_of_mem_mkPromislowAux :
    ∀ (n : Nat) (hn : n ≤ 14) {q : QEl},
      q ∈ mkPromislowAux n hn → ∃ (i : Nat), ∃ (hi : i < 14), q = sQEl i hi
  | 0, _, _, hq => by unfold mkPromislowAux at hq; simp at hq
  | k + 1, hn, _, hq => by
    unfold mkPromislowAux at hq
    simp at hq
    cases hq with
    | inl heq => exact ⟨k, hn, heq⟩
    | inr htail => exact exists_of_mem_mkPromislowAux k (Nat.le_of_lt hn) htail

theorem promislowQ_no_unique_product : ¬ HasUniqueProduct promislowQ promislowQ := by
  intro ⟨x, y, hx, hy, huniq⟩
  obtain ⟨i, hi, hix⟩ := exists_of_mem_mkPromislowAux 14 (Nat.le_refl 14) hx
  obtain ⟨j, hj, hjy⟩ := exists_of_mem_mkPromislowAux 14 (Nat.le_refl 14) hy
  have hrow := allN_spec 14
    (fun a => allN 14 (fun b =>
      let p := mateOf a b
      natLtb p.1 14 && natLtb p.2 14 &&
        ((!(natEqb p.1 a)) || (!(natEqb p.2 b))) &&
        tripleEqb (rawQMul (sTriple a) (sTriple b)) (rawQMul (sTriple p.1) (sTriple p.2))))
    checkMates196_ok i hi
  have hcell := allN_spec 14
    (fun b =>
      let p := mateOf i b
      natLtb p.1 14 && natLtb p.2 14 &&
        ((!(natEqb p.1 i)) || (!(natEqb p.2 b))) &&
        tripleEqb (rawQMul (sTriple i) (sTriple b)) (rawQMul (sTriple p.1) (sTriple p.2)))
    hrow j hj
  dsimp only at hcell
  let i' := (mateOf i j).1
  let j' := (mateOf i j).2
  have hi' : i' < 14 := natLtb_lt i' 14 (andb_left (andb_left (andb_left hcell)))
  have hj' : j' < 14 := natLtb_lt j' 14 (andb_right (andb_left (andb_left hcell)))
  have hdiff_idx : i' ≠ i ∨ j' ≠ j := by
    rcases orb_elim (andb_right (andb_left hcell)) with hne1 | hne2
    · exact Or.inl (natNeqb_ne hne1)
    · exact Or.inr (natNeqb_ne hne2)
  have hprod_raw : rawQMul (sTriple i) (sTriple j) = rawQMul (sTriple i') (sTriple j') :=
    tripleEqb_eq (andb_right hcell)
  let x' := sQEl i' hi'
  let y' := sQEl j' hj'
  have hx' : x' ∈ promislowQ := mem_mkPromislowAux_of_lt 14 (Nat.le_refl 14) i' hi'
  have hy' : y' ∈ promislowQ := mem_mkPromislowAux_of_lt 14 (Nat.le_refl 14) j' hj'
  have hprod : x' * y' = x * y := by
    rw [hix, hjy]
    have hm := hprod_raw.symm
    apply qEl_ext
    · exact congrArg Prod.fst hm
    · exact congrArg (fun t => t.2.1) hm
    · exact congrArg (fun t => t.2.2) hm
  obtain ⟨hxe, hye⟩ := huniq x' y' hx' hy' hprod
  rw [hix] at hxe
  rw [hjy] at hye
  have hsi : sTriple i' = sTriple i :=
    triple_ext (congrArg QEl.u hxe) (congrArg QEl.v hxe) (congrArg QEl.w hxe)
  have hsj : sTriple j' = sTriple j :=
    triple_ext (congrArg QEl.u hye) (congrArg QEl.v hye) (congrArg QEl.w hye)
  rcases hdiff_idx with hne1 | hne2
  · exact hne1 (sTriple_inj hi' hi hsi)
  · exact hne2 (sTriple_inj hj' hj hsj)

def promislowGSharp : List GSharp := promislowQ.map (fun q => (0, q))

private theorem mem_map_of_mem {α β : Type} (f : α → β) {L : List α} {a : α}
    (ha : a ∈ L) : f a ∈ L.map f := by
  induction L with
  | nil => simp at ha
  | cons hd tl ih =>
    simp at ha
    cases ha with
    | inl h => subst h; simp
    | inr h => simp [ih h]

private theorem exists_of_mem_map {α β : Type} (f : α → β) {L : List α} {b : β}
    (hb : b ∈ L.map f) : ∃ (a : α), a ∈ L ∧ f a = b := by
  induction L with
  | nil => simp at hb
  | cons hd tl _ =>
    simp at hb
    cases hb with
    | inl h => exact ⟨hd, by simp, h.symm⟩
    | inr h =>
      obtain ⟨a, ha, hab⟩ := h
      exact ⟨a, by simp [ha], hab⟩

theorem promislowGSharp_nonempty : promislowGSharp ≠ [] := by
  unfold promislowGSharp promislowQ mkPromislowAux
  intro hc
  cases hc

theorem promislowGSharp_no_unique_product :
    ¬ HasUniqueProduct promislowGSharp promislowGSharp := by
  intro ⟨x, y, hx, hy, huniq⟩
  apply promislowQ_no_unique_product
  obtain ⟨qx, hqx_mem, hqx_eq⟩ := exists_of_mem_map (fun q => ((0 : RatQ), q)) hx
  obtain ⟨qy, hqy_mem, hqy_eq⟩ := exists_of_mem_map (fun q => ((0 : RatQ), q)) hy
  refine ⟨qx, qy, hqx_mem, hqy_mem, fun qx' qy' hqx' hqy' hmul => ?_⟩
  have hx' : ((0 : RatQ), qx') ∈ promislowGSharp := mem_map_of_mem (fun q => ((0 : RatQ), q)) hqx'
  have hy' : ((0 : RatQ), qy') ∈ promislowGSharp := mem_map_of_mem (fun q => ((0 : RatQ), q)) hqy'
  have hprod : ((0 : RatQ), qx') * ((0 : RatQ), qy') = x * y := by
    rw [← hqx_eq, ← hqy_eq]
    apply gSharp_ext
    · change (0 : RatQ) + 0 = 0 + 0; rfl
    · exact hmul
  obtain ⟨hxEq, hyEq⟩ := huniq ((0 : RatQ), qx') ((0 : RatQ), qy') hx' hy' hprod
  rw [← hqx_eq] at hxEq
  rw [← hqy_eq] at hyEq
  exact ⟨congrArg Prod.snd hxEq, congrArg Prod.snd hyEq⟩

theorem gSharp_not_rightOrderable : ¬ RightOrderable GSharp := by
  intro ⟨ro⟩
  exact promislowGSharp_no_unique_product
    (rightOrder_hasUniqueProduct ro promislowGSharp promislowGSharp
      promislowGSharp_nonempty promislowGSharp_nonempty)

-- ============================================================================
-- Main Bundled Counterexample Theorem for Problem 2.31*
-- ============================================================================

/-- Complete refutation of Problem 2.31* (V. V. Bludov) in arXiv:0906.2621:
    there exists a right-orderable subgroup `GSub ≤ GSharp` with normal abelian
    subgroup `ASub ◁ GSub` and minimal divisible completion `ASharp` of `ASub`
    (with `ASharp ◁ GSharp`) satisfying `GSharp = ASharp * GSub` and
    `GSharp / ASharp ≅ GSub / ASub`, yet `GSharp` is torsion-free and NOT
    right-orderable. -/
theorem problem_2_31_counterexample :
    RightOrderable GSub ∧
    IsAbelian ASub ∧
    (∀ (x : GSharp), InA x → InG x) ∧
    (∀ (g : GSub) (a : GSub), InA a.1 → InA (g * a * g⁻¹).1) ∧
    (∀ (x : GSharp), InA x → InASharp x) ∧
    IsAbelian ASharp ∧
    IsTorsionFree ASharp ∧
    IsDivisible ASharp ∧
    (∀ (a : ASharp), ∃ (n : Nat), 0 < n ∧ InA (grpPow a n).1) ∧
    (∀ (D : ASharp → Prop), IsSubgroup D → (∀ (a : ASharp), InA a.1 → D a) →
      (∀ (a : ASharp) (n : Int), n ≠ 0 → D a → ∃ (b : ASharp), D b ∧ grpZPow b n = a) →
      ∀ (a : ASharp), D a) ∧
    IsNormalSubgroup InASharp ∧
    (∀ (x : GSharp), ∃ (a : GSharp) (g : GSharp), InASharp a ∧ InG g ∧ x = a * g) ∧
    Nonempty (GrpIso (QuotGrp nsASharp) (QuotGrp nsAInG)) ∧
    IsTorsionFree GSharp ∧
    ¬ RightOrderable GSharp :=
  ⟨G_rightOrderable,
   aSub_abelian,
   fun _ h => inA_implies_inG h,
   fun g a ha => nsAInG.conj_mem g a ha,
   fun _ h => inA_implies_inASharp h,
   aSharp_abelian,
   aSharp_torsionFree,
   aSharp_divisible,
   aSharp_isolator_of_A,
   aSharp_minimal_divisible,
   inASharp_normal,
   gSharp_eq_aSharp_mul_G,
   quot_iso,
   gSharp_torsionFree,
   gSharp_not_rightOrderable⟩

end FORM21557
