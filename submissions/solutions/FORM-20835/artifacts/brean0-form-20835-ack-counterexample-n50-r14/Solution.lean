/-
  FORM-20835 · Disproof of Problem 1.2 (ACK Row-Space Conjecture)
  Reference: "Open Problems on the Null Space and Image Space of the Adjacency Matrix",
    arXiv:2611.08244 (https://arxiv.org/abs/2611.08244).

  Verbatim Problem Statement (Problem 1.2 / \label{conj2}):
    "Given any graph G with at least one edge, there exists a nonzero (0, 1)-vector
     in the row space of its adjacency matrix A (over the real numbers), which does
     not occur as a row of A."

  Formalized Result:
    We construct an explicit simple connected graph G on n = 50 vertices (551 edges,
    adjacency rank 14, diameter 3, degrees in [11, 32]) and prove over EVERY
    characteristic-zero commutative ring K (in particular R and Q) that no nonzero
    (0,1)-vector in the row space of A(G) fails to occur as a row of A(G).

  Proof Architecture (pure Lean 4.36.0 Init only, zero Mathlib, standard kernel only):
    1. Exact integer pivot-row certificate B_u * A_{P,:} = D_u * A_{14+u,:} with
       D_u in {1, 3} verified by kernel `decide` without indexing overhead.
    2. Lifting of the pivot identity to any `CharZeroCommRing K` and injectivity of
       `ofIntK` force every (0,1)-vector in R_K(A) to restrict on P = {0..13} to
       a Boolean vector satisfying all 36 integer constraints in {0, D_u}.
    3. A static 807-node interval-pruned branch-and-bound tree `certTree`, verified
       by kernel `decide`, shows the only surviving assignments on P are 0 and the
       prefixes of the 50 rows of A, which uniquely determine the remaining 36
       coordinates via D_u > 0.

  Explicit Scope:
    - Settled: Problem 1.2 (ACK Row-Space Conjecture) is FALSE.
    - Unaddressed: Problem 1.1 ({-1,0,1}-nullspace basis), m(r) = n(r), strict
      monotonicity of m(r), and the Collatz-Sinogowitz problem.
-/

namespace FORM20835

abbrev N : Nat := 50
abbrev R : Nat := 14
abbrev S : Nat := 36

theorem R_le_N : R ≤ N := by decide

theorem lt_N_of_lt_R {k : Nat} (h : k < R) : k < N := by
  change k < 14 at h
  change k < 50
  omega

theorem add_lt_N_of_lt_S {u : Nat} (h : u < S) : R + u < N := by
  change u < 36 at h
  change 14 + u < 50
  omega

theorem sub_R_lt_S {j : Nat} (hj : j < N) (hge : ¬ j < R) : j - R < S := by
  change j < 50 at hj
  change ¬ j < 14 at hge
  change j - 14 < 36
  omega

theorem add_sub_R_eq {j : Nat} (hge : ¬ j < R) : R + (j - R) = j := by
  change ¬ j < 14 at hge
  change 14 + (j - 14) = j
  omega

abbrev AdjMat (n : Nat) : Type := Fin n → Fin n → Bool

def ValidSimpleGraph {n : Nat} (G : AdjMat n) : Prop :=
  (∀ i : Fin n, G i i = false) ∧ (∀ i j : Fin n, G i j = G j i)

def HasEdge {n : Nat} (G : AdjMat n) : Prop :=
  ∃ i j : Fin n, G i j = true

/-! ### Characteristic-Zero Commutative Rings -/

def ringNat {K : Type} (z o : K) (a : K → K → K) : Nat → K
  | 0 => z
  | n + 1 => a (ringNat z o a n) o

class CharZeroCommRing (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_neg : ∀ a : K, add a (neg a) = zero
  add_comm : ∀ a b : K, add a b = add b a
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  nat_succ_ne_zero : ∀ n : Nat, ringNat zero one add (n + 1) ≠ zero

def boolToK (K : Type) [Inst : CharZeroCommRing K] (b : Bool) : K :=
  match b with
  | false => Inst.zero
  | true => Inst.one

def boolToInt (b : Bool) : Int :=
  match b with
  | false => 0
  | true => 1

theorem fin_ext {n : Nat} {a b : Fin n} (h : a.val = b.val) : a = b :=
  match a, b, h with
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem nat_zero_lt_succ (n : Nat) : 0 < n + 1 := by omega

theorem nat_succ_lt_succ {a b : Nat} (h : a < b) : a + 1 < b + 1 := by omega

def sumFin {α : Type} (add : α → α → α) (zero : α) : (n : Nat) → (Fin n → α) → α
  | 0, _ => zero
  | n + 1, f => add (f ⟨0, nat_zero_lt_succ n⟩)
      (sumFin add zero n (fun i : Fin n => f ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩))

def InRowSpace {n : Nat} (G : AdjMat n) (K : Type) [Inst : CharZeroCommRing K]
    (y : Fin n → K) : Prop :=
  ∃ c : Fin n → K, ∀ j : Fin n,
    y j = sumFin Inst.add Inst.zero n (fun i : Fin n => Inst.mul (c i) (boolToK K (G i j)))

def IsBoolVec {n : Nat} (K : Type) [Inst : CharZeroCommRing K] (y : Fin n → K) : Prop :=
  ∀ j : Fin n, y j = Inst.zero ∨ y j = Inst.one

def IsNonzeroVec {n : Nat} (K : Type) [Inst : CharZeroCommRing K] (y : Fin n → K) : Prop :=
  ∃ j : Fin n, y j ≠ Inst.zero

def NotRowOf {n : Nat} (G : AdjMat n) (K : Type) [Inst : CharZeroCommRing K]
    (y : Fin n → K) : Prop :=
  ∀ i : Fin n, y ≠ (fun j : Fin n => boolToK K (G i j))

def HasExtraBoolRowSpaceVec {n : Nat} (G : AdjMat n) (K : Type) [Inst : CharZeroCommRing K] : Prop :=
  ∃ y : Fin n → K, InRowSpace G K y ∧ IsBoolVec K y ∧ IsNonzeroVec K y ∧ NotRowOf G K y

/-! ### Elementary Ring and Integer Embedding Lemmas -/

section RingAlgebra

theorem radd_zero {K : Type} [Inst : CharZeroCommRing K] (a : K) :
    Inst.add a Inst.zero = a := by
  rw [Inst.add_comm, Inst.zero_add]

theorem rmul_one {K : Type} [Inst : CharZeroCommRing K] (a : K) :
    Inst.mul a Inst.one = a := by
  rw [Inst.mul_comm, Inst.one_mul]

theorem rneg_add {K : Type} [Inst : CharZeroCommRing K] (a : K) :
    Inst.add (Inst.neg a) a = Inst.zero := by
  rw [Inst.add_comm, Inst.add_neg]

theorem rright_distrib {K : Type} [Inst : CharZeroCommRing K] (a b c : K) :
    Inst.mul (Inst.add a b) c = Inst.add (Inst.mul a c) (Inst.mul b c) := by
  rw [Inst.mul_comm, Inst.left_distrib, Inst.mul_comm c a, Inst.mul_comm c b]

theorem radd_cancel_right {K : Type} [Inst : CharZeroCommRing K] {a b c : K}
    (h : Inst.add a c = Inst.add b c) : a = b := by
  have h1 : Inst.add (Inst.add a c) (Inst.neg c) = Inst.add (Inst.add b c) (Inst.neg c) :=
    congrArg (fun t : K => Inst.add t (Inst.neg c)) h
  rw [Inst.add_assoc, Inst.add_assoc, Inst.add_neg, radd_zero, radd_zero] at h1
  exact h1

theorem rzero_mul {K : Type} [Inst : CharZeroCommRing K] (a : K) :
    Inst.mul Inst.zero a = Inst.zero := by
  have h1 : Inst.add (Inst.mul Inst.zero a) (Inst.mul Inst.zero a) =
      Inst.add Inst.zero (Inst.mul Inst.zero a) := by
    calc Inst.add (Inst.mul Inst.zero a) (Inst.mul Inst.zero a)
      _ = Inst.mul (Inst.add Inst.zero Inst.zero) a := (rright_distrib Inst.zero Inst.zero a).symm
      _ = Inst.mul Inst.zero a := by rw [Inst.zero_add]
      _ = Inst.add Inst.zero (Inst.mul Inst.zero a) := (Inst.zero_add (Inst.mul Inst.zero a)).symm
  exact radd_cancel_right h1

theorem rmul_zero {K : Type} [Inst : CharZeroCommRing K] (a : K) :
    Inst.mul a Inst.zero = Inst.zero := by
  rw [Inst.mul_comm]
  exact rzero_mul a

theorem rneg_unique {K : Type} [Inst : CharZeroCommRing K] {a b : K}
    (h : Inst.add a b = Inst.zero) : b = Inst.neg a := by
  calc b
    _ = Inst.add Inst.zero b := (Inst.zero_add b).symm
    _ = Inst.add (Inst.add (Inst.neg a) a) b := by rw [rneg_add]
    _ = Inst.add (Inst.neg a) (Inst.add a b) := Inst.add_assoc (Inst.neg a) a b
    _ = Inst.add (Inst.neg a) Inst.zero := by rw [h]
    _ = Inst.neg a := radd_zero (Inst.neg a)

theorem rneg_zero {K : Type} [Inst : CharZeroCommRing K] :
    Inst.neg Inst.zero = Inst.zero :=
  (rneg_unique (Inst.zero_add Inst.zero)).symm

theorem rneg_neg {K : Type} [Inst : CharZeroCommRing K] (a : K) :
    Inst.neg (Inst.neg a) = a :=
  (rneg_unique (rneg_add a)).symm

theorem rneg_add_distrib {K : Type} [Inst : CharZeroCommRing K] (a b : K) :
    Inst.neg (Inst.add a b) = Inst.add (Inst.neg a) (Inst.neg b) := by
  have h : Inst.add (Inst.add a b) (Inst.add (Inst.neg a) (Inst.neg b)) = Inst.zero := by
    calc Inst.add (Inst.add a b) (Inst.add (Inst.neg a) (Inst.neg b))
      _ = Inst.add a (Inst.add b (Inst.add (Inst.neg a) (Inst.neg b))) :=
          Inst.add_assoc a b (Inst.add (Inst.neg a) (Inst.neg b))
      _ = Inst.add a (Inst.add (Inst.add b (Inst.neg a)) (Inst.neg b)) := by
          rw [← Inst.add_assoc b (Inst.neg a) (Inst.neg b)]
      _ = Inst.add a (Inst.add (Inst.add (Inst.neg a) b) (Inst.neg b)) := by
          rw [Inst.add_comm b (Inst.neg a)]
      _ = Inst.add a (Inst.add (Inst.neg a) (Inst.add b (Inst.neg b))) := by
          rw [Inst.add_assoc (Inst.neg a) b (Inst.neg b)]
      _ = Inst.add a (Inst.add (Inst.neg a) Inst.zero) := by rw [Inst.add_neg]
      _ = Inst.add a (Inst.neg a) := by rw [radd_zero]
      _ = Inst.zero := Inst.add_neg a
  exact (rneg_unique h).symm

theorem radd_four_swap {K : Type} [Inst : CharZeroCommRing K] (a b c d : K) :
    Inst.add (Inst.add a b) (Inst.add c d) = Inst.add (Inst.add a c) (Inst.add b d) := by
  calc Inst.add (Inst.add a b) (Inst.add c d)
    _ = Inst.add a (Inst.add b (Inst.add c d)) := Inst.add_assoc a b (Inst.add c d)
    _ = Inst.add a (Inst.add (Inst.add b c) d) := by rw [← Inst.add_assoc b c d]
    _ = Inst.add a (Inst.add (Inst.add c b) d) := by rw [Inst.add_comm b c]
    _ = Inst.add a (Inst.add c (Inst.add b d)) := by rw [Inst.add_assoc c b d]
    _ = Inst.add (Inst.add a c) (Inst.add b d) := (Inst.add_assoc a c (Inst.add b d)).symm

def ofNatK (K : Type) [Inst : CharZeroCommRing K] : Nat → K :=
  ringNat Inst.zero Inst.one Inst.add

def ofIntK (K : Type) [Inst : CharZeroCommRing K] : Int → K
  | Int.ofNat n => ofNatK K n
  | Int.negSucc n => Inst.neg (ofNatK K (n + 1))

theorem ofNatK_add {K : Type} [Inst : CharZeroCommRing K] (m n : Nat) :
    ofNatK K (m + n) = Inst.add (ofNatK K m) (ofNatK K n) := by
  induction n with
  | zero =>
    have h0 : m + 0 = m := by omega
    rw [h0]
    change ofNatK K m = Inst.add (ofNatK K m) Inst.zero
    exact (radd_zero (ofNatK K m)).symm
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1]
    change Inst.add (ofNatK K (m + k)) Inst.one = Inst.add (ofNatK K m) (Inst.add (ofNatK K k) Inst.one)
    rw [ih, Inst.add_assoc]

theorem ofIntK_zero {K : Type} [Inst : CharZeroCommRing K] :
    ofIntK K 0 = Inst.zero := rfl

theorem ofIntK_neg {K : Type} [Inst : CharZeroCommRing K] (x : Int) :
    ofIntK K (-x) = Inst.neg (ofIntK K x) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero =>
      change Inst.zero = Inst.neg Inst.zero
      exact rneg_zero.symm
    | succ k => rfl
  | negSucc k =>
    change ofNatK K (k + 1) = Inst.neg (Inst.neg (ofNatK K (k + 1)))
    exact (rneg_neg (ofNatK K (k + 1))).symm

theorem ofIntK_add {K : Type} [Inst : CharZeroCommRing K] (x y : Int) :
    ofIntK K (x + y) = Inst.add (ofIntK K x) (ofIntK K y) := by
  cases hz : x + y with
  | ofNat p =>
    cases x with
    | ofNat m =>
      cases y with
      | ofNat n =>
        change (m : Int) + (n : Int) = (p : Int) at hz
        have hp : p = m + n := by omega
        rw [hp]
        exact ofNatK_add m n
      | negSucc n =>
        change (m : Int) + Int.negSucc n = (p : Int) at hz
        have hm : m = p + (n + 1) := by omega
        change ofNatK K p = Inst.add (ofNatK K m) (Inst.neg (ofNatK K (n + 1)))
        rw [hm, ofNatK_add p (n + 1), Inst.add_assoc, Inst.add_neg, radd_zero]
    | negSucc m =>
      cases y with
      | ofNat n =>
        change Int.negSucc m + (n : Int) = (p : Int) at hz
        have hn : n = p + (m + 1) := by omega
        change ofNatK K p = Inst.add (Inst.neg (ofNatK K (m + 1))) (ofNatK K n)
        rw [hn, ofNatK_add p (m + 1), Inst.add_comm (ofNatK K p), ← Inst.add_assoc, rneg_add, Inst.zero_add]
      | negSucc n =>
        change Int.negSucc m + Int.negSucc n = (p : Int) at hz
        omega
  | negSucc p =>
    cases x with
    | ofNat m =>
      cases y with
      | ofNat n =>
        change (m : Int) + (n : Int) = Int.negSucc p at hz
        omega
      | negSucc n =>
        change (m : Int) + Int.negSucc n = Int.negSucc p at hz
        have hn : n + 1 = m + (p + 1) := by omega
        change Inst.neg (ofNatK K (p + 1)) = Inst.add (ofNatK K m) (Inst.neg (ofNatK K (n + 1)))
        rw [hn, ofNatK_add m (p + 1), rneg_add_distrib, ← Inst.add_assoc, Inst.add_neg, Inst.zero_add]
    | negSucc m =>
      cases y with
      | ofNat n =>
        change Int.negSucc m + (n : Int) = Int.negSucc p at hz
        have hm : m + 1 = n + (p + 1) := by omega
        change Inst.neg (ofNatK K (p + 1)) = Inst.add (Inst.neg (ofNatK K (m + 1))) (ofNatK K n)
        rw [hm, ofNatK_add n (p + 1), rneg_add_distrib, Inst.add_comm (Inst.neg (ofNatK K n)),
            Inst.add_assoc, rneg_add, radd_zero]
      | negSucc n =>
        change Int.negSucc m + Int.negSucc n = Int.negSucc p at hz
        have hp : p + 1 = (m + 1) + (n + 1) := by omega
        change Inst.neg (ofNatK K (p + 1)) = Inst.add (Inst.neg (ofNatK K (m + 1))) (Inst.neg (ofNatK K (n + 1)))
        rw [hp, ofNatK_add (m + 1) (n + 1), rneg_add_distrib]

theorem ofIntK_mul_bool {K : Type} [Inst : CharZeroCommRing K] (a : Int) (b : Bool) :
    ofIntK K (a * boolToInt b) = Inst.mul (ofIntK K a) (boolToK K b) := by
  cases b
  · have h : a * boolToInt false = 0 := by change a * 0 = 0; omega
    rw [h, ofIntK_zero]
    change Inst.zero = Inst.mul (ofIntK K a) Inst.zero
    exact (rmul_zero (ofIntK K a)).symm
  · have h : a * boolToInt true = a := by change a * 1 = a; omega
    rw [h]
    change ofIntK K a = Inst.mul (ofIntK K a) Inst.one
    exact (rmul_one (ofIntK K a)).symm

theorem ofIntK_inj {K : Type} [Inst : CharZeroCommRing K] {x y : Int}
    (h : ofIntK K x = ofIntK K y) : x = y := by
  have hsub : ofIntK K (x + -y) = Inst.zero := by
    rw [ofIntK_add, ofIntK_neg, h, Inst.add_neg]
  cases hz : x + -y with
  | ofNat n =>
    cases n with
    | zero =>
      change x + -y = 0 at hz
      omega
    | succ k =>
      rw [hz] at hsub
      change ofNatK K (k + 1) = Inst.zero at hsub
      exact absurd hsub (Inst.nat_succ_ne_zero k)
  | negSucc k =>
    rw [hz] at hsub
    change Inst.neg (ofNatK K (k + 1)) = Inst.zero at hsub
    have hpos : ofNatK K (k + 1) = Inst.zero := by
      calc ofNatK K (k + 1)
        _ = Inst.neg (Inst.neg (ofNatK K (k + 1))) := (rneg_neg (ofNatK K (k + 1))).symm
        _ = Inst.neg Inst.zero := by rw [hsub]
        _ = Inst.zero := rneg_zero
    exact absurd hpos (Inst.nat_succ_ne_zero k)

theorem int_mul_boolToInt_inj {d : Int} (hd : 0 < d) {b1 b2 : Bool}
    (h : d * boolToInt b1 = d * boolToInt b2) : b1 = b2 := by
  cases b1 <;> cases b2
  · rfl
  · have h1 : d * boolToInt false = 0 := by change d * 0 = 0; omega
    have h2 : d * boolToInt true = d := by change d * 1 = d; omega
    rw [h1, h2] at h
    omega
  · have h1 : d * boolToInt true = d := by change d * 1 = d; omega
    have h2 : d * boolToInt false = 0 := by change d * 0 = 0; omega
    rw [h1, h2] at h
    omega
  · rfl

end RingAlgebra

/-! ### Finite Sum Lemmas -/

section SumLemmas

theorem sumFin_congr {α : Type} (add : α → α → α) (zero : α) :
    ∀ (n : Nat) (f g : Fin n → α), (∀ i : Fin n, f i = g i) →
    sumFin add zero n f = sumFin add zero n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, hfg => by
    simp only [sumFin]
    rw [hfg ⟨0, nat_zero_lt_succ n⟩]
    rw [sumFin_congr add zero n (fun i : Fin n => f ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩)
      (fun i : Fin n => g ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩)
      (fun i : Fin n => hfg ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩)]

theorem sumFin_eq_of_eq {α : Type} (add : α → α → α) (zero : α) :
    ∀ (m n : Nat), m = n → ∀ (f : Fin m → α) (g : Fin n → α),
    (∀ (i : Nat) (hm : i < m) (hn : i < n), f ⟨i, hm⟩ = g ⟨i, hn⟩) →
    sumFin add zero m f = sumFin add zero n g := by
  intro m n h
  subst h
  intro f g hfg
  exact sumFin_congr add zero m f g (fun i : Fin m => hfg i.val i.isLt i.isLt)

theorem sumK_zero {K : Type} [Inst : CharZeroCommRing K] :
    ∀ n : Nat, sumFin Inst.add Inst.zero n (fun _ : Fin n => Inst.zero) = Inst.zero
  | 0 => rfl
  | n + 1 => by
    simp only [sumFin]
    rw [sumK_zero n, Inst.zero_add]

theorem sumK_add {K : Type} [Inst : CharZeroCommRing K] :
    ∀ (n : Nat) (f g : Fin n → K),
    sumFin Inst.add Inst.zero n (fun i : Fin n => Inst.add (f i) (g i)) =
    Inst.add (sumFin Inst.add Inst.zero n f) (sumFin Inst.add Inst.zero n g)
  | 0, _, _ => (Inst.zero_add Inst.zero).symm
  | n + 1, f, g => by
    simp only [sumFin]
    rw [sumK_add n]
    exact radd_four_swap (f ⟨0, nat_zero_lt_succ n⟩) (g ⟨0, nat_zero_lt_succ n⟩)
      (sumFin Inst.add Inst.zero n (fun i : Fin n => f ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩))
      (sumFin Inst.add Inst.zero n (fun i : Fin n => g ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩))

theorem sumK_mul_left {K : Type} [Inst : CharZeroCommRing K] (a : K) :
    ∀ (n : Nat) (f : Fin n → K),
    Inst.mul a (sumFin Inst.add Inst.zero n f) =
    sumFin Inst.add Inst.zero n (fun i : Fin n => Inst.mul a (f i))
  | 0, _ => rmul_zero a
  | n + 1, f => by
    simp only [sumFin]
    rw [Inst.left_distrib, sumK_mul_left a n]

theorem sumK_swap {K : Type} [Inst : CharZeroCommRing K] :
    ∀ (m n : Nat) (g : Fin m → Fin n → K),
    sumFin Inst.add Inst.zero m (fun i : Fin m => sumFin Inst.add Inst.zero n (fun j : Fin n => g i j)) =
    sumFin Inst.add Inst.zero n (fun j : Fin n => sumFin Inst.add Inst.zero m (fun i : Fin m => g i j))
  | 0, n, _ => (sumK_zero n).symm
  | m + 1, n, g => by
    simp only [sumFin]
    rw [sumK_swap m n (fun i : Fin m => fun j : Fin n => g ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩ j)]
    rw [← sumK_add n]

theorem ofIntK_sumInt {K : Type} [Inst : CharZeroCommRing K] :
    ∀ (n : Nat) (f : Fin n → Int),
    ofIntK K (sumFin (fun a b : Int => a + b) 0 n f) = sumFin Inst.add Inst.zero n (fun i : Fin n => ofIntK K (f i))
  | 0, _ => ofIntK_zero
  | n + 1, f => by
    simp only [sumFin]
    rw [ofIntK_add, ofIntK_sumInt n]

theorem sumInt_all_zero :
    ∀ (n : Nat) (f : Fin n → Int), (∀ i : Fin n, f i = 0) → sumFin (fun a b : Int => a + b) 0 n f = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    simp only [sumFin]
    rw [hf ⟨0, nat_zero_lt_succ n⟩]
    rw [sumInt_all_zero n (fun i : Fin n => f ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩)
      (fun i : Fin n => hf ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩)]
    rfl

end SumLemmas

/-! ### Self-Contained List Helpers and Certificate Checkers -/

section ListHelpers

def llen {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => llen xs + 1

def lget {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, k + 1 => lget d xs k

def lset {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: lset xs k v

def ltake {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, x :: xs => x :: ltake k xs

def ldrop {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, _ :: xs => ldrop k xs

def repZeroInt : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: repZeroInt n

def repNone : Nat → List (Option Bool)
  | 0 => []
  | n + 1 => none :: repNone n

def finToList : (n : Nat) → (Fin n → Bool) → List Bool
  | 0, _ => []
  | n + 1, f => f ⟨0, nat_zero_lt_succ n⟩ ::
      finToList n (fun i : Fin n => f ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩)

def dotListInt : List Int → List Bool → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, b :: bs => x * boolToInt b + dotListInt xs bs

def allNat (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allNat p n

def checkAllLen {α : Type} (len : Nat) : List (List α) → Bool
  | [] => true
  | x :: xs => (if llen x = len then true else false) && checkAllLen len xs

def zipAddScaled (c : Int) : List Bool → List Int → List Int
  | [], _ => []
  | _, [] => []
  | b :: bs, acc :: accs => (c * boolToInt b + acc) :: zipAddScaled c bs accs

def linComb (ncols : Nat) : List Int → List (List Bool) → List Int
  | [], _ => repZeroInt ncols
  | _, [] => repZeroInt ncols
  | c :: cs, row :: rows => zipAddScaled c row (linComb ncols cs rows)

def listEqInt : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => (if x = y then true else false) && listEqInt xs ys
  | _, _ => false

def mapScaleBool (d : Int) : List Bool → List Int
  | [] => []
  | b :: bs => (d * boolToInt b) :: mapScaleBool d bs

def checkPivotRows (ncols : Nat) (ap : List (List Bool)) :
    List (List Int) → List Int → List (List Bool) → Bool
  | [], [], [] => true
  | bRow :: bRows, d :: ds, aRow :: aRows =>
    listEqInt (linComb ncols bRow ap) (mapScaleBool d aRow) &&
    checkPivotRows ncols ap bRows ds aRows
  | _, _, _ => false

theorem and_true_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem or_true_split {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

theorem allNat_sound (p : Nat → Bool) :
    ∀ n : Nat, allNat p n = true → ∀ k : Nat, k < n → p k = true
  | 0, _, _, hk => by omega
  | n + 1, h, k, hk => by
    have hsplit : p n = true ∧ allNat p n = true := and_true_split h
    by_cases hkn : k = n
    · rw [hkn]; exact hsplit.1
    · exact allNat_sound p n hsplit.2 k (by omega)

theorem checkAllLen_sound {α : Type} (len : Nat) :
    ∀ (xs : List (List α)), checkAllLen len xs = true →
    ∀ k : Nat, k < llen xs → llen (lget [] xs k) = len
  | [], _, _, hk => by simp only [llen] at hk; omega
  | x :: xs, h, k, hk => by
    have hsplit : (if llen x = len then true else false) = true ∧ checkAllLen len xs = true :=
      and_true_split h
    cases k with
    | zero =>
      have hl : (if llen x = len then true else false) = true := hsplit.1
      split at hl
      · assumption
      · cases hl
    | succ m =>
      simp only [llen] at hk
      exact checkAllLen_sound len xs hsplit.2 m (by omega)

theorem lget_lset_self {α : Type} (d : α) :
    ∀ (xs : List α) (k : Nat) (v : α), k < llen xs → lget d (lset xs k v) k = v
  | [], _, _, hk => by simp only [llen] at hk; omega
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, v, hk => by
    simp only [llen] at hk
    exact lget_lset_self d xs k v (by omega)

theorem lget_lset_ne {α : Type} (d : α) :
    ∀ (xs : List α) (k j : Nat) (v : α), k ≠ j → lget d (lset xs k v) j = lget d xs j
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, hne => by omega
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, k + 1, j + 1, v, hne => lget_lset_ne d xs k j v (by omega)

theorem llen_lset {α : Type} :
    ∀ (xs : List α) (k : Nat) (v : α), llen (lset xs k v) = llen xs
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, v => by
    simp only [lset, llen]
    rw [llen_lset xs k v]

theorem llen_ltake {α : Type} :
    ∀ (m : Nat) (xs : List α), m ≤ llen xs → llen (ltake m xs) = m
  | 0, _, _ => rfl
  | _ + 1, [], hm => by simp only [llen] at hm; omega
  | m + 1, _ :: xs, hm => by
    simp only [ltake, llen]
    simp only [llen] at hm
    rw [llen_ltake m xs (by omega)]

theorem llen_ldrop {α : Type} :
    ∀ (m : Nat) (xs : List α), llen (ldrop m xs) = llen xs - m
  | 0, _ => rfl
  | _ + 1, [] => by simp only [ldrop, llen]; omega
  | m + 1, _ :: xs => by
    simp only [ldrop, llen]
    rw [llen_ldrop m xs]
    omega

theorem lget_ltake {α : Type} (d : α) :
    ∀ (m : Nat) (xs : List α) (k : Nat), k < m → lget d (ltake m xs) k = lget d xs k
  | 0, _, _, hk => by omega
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | m + 1, _ :: xs, k + 1, hk => lget_ltake d m xs k (by omega)

theorem lget_ldrop {α : Type} (d : α) :
    ∀ (m : Nat) (xs : List α) (k : Nat), lget d (ldrop m xs) k = lget d xs (m + k)
  | 0, xs, k => by
    have h0 : 0 + k = k := by omega
    rw [h0]; rfl
  | _ + 1, [], _ => rfl
  | m + 1, _ :: xs, k => by
    have h1 : (m + 1) + k = (m + k) + 1 := by omega
    rw [h1]
    simp only [ldrop, lget]
    exact lget_ldrop d m xs k

theorem llen_repZeroInt : ∀ n : Nat, llen (repZeroInt n) = n
  | 0 => rfl
  | n + 1 => by simp only [repZeroInt, llen]; rw [llen_repZeroInt n]

theorem lget_repZeroInt : ∀ (n j : Nat), lget 0 (repZeroInt n) j = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, j + 1 => lget_repZeroInt n j

theorem llen_repNone : ∀ n : Nat, llen (repNone n) = n
  | 0 => rfl
  | n + 1 => by simp only [repNone, llen]; rw [llen_repNone n]

theorem lget_repNone : ∀ (n k : Nat), lget none (repNone n) k = none
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => lget_repNone n k

theorem llen_finToList : ∀ (n : Nat) (f : Fin n → Bool), llen (finToList n f) = n
  | 0, _ => rfl
  | n + 1, f => by
    simp only [finToList, llen]
    rw [llen_finToList n]

theorem lget_finToList :
    ∀ (n : Nat) (f : Fin n → Bool) (k : Nat) (hk : k < n),
    lget false (finToList n f) k = f ⟨k, hk⟩
  | 0, _, _, hk => by omega
  | _ + 1, _, 0, _ => rfl
  | n + 1, f, k + 1, hk => by
    simp only [finToList, lget]
    exact lget_finToList n (fun i : Fin n => f ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩) k (by omega)

theorem int_zero_mul_bool (b : Bool) : (0 : Int) * boolToInt b = 0 := by
  cases b <;> rfl

theorem sumFin_lget_eq_dotListInt :
    ∀ (n : Nat) (xs : List Int) (f : Fin n → Bool),
    sumFin (fun a b : Int => a + b) 0 n (fun i : Fin n => lget 0 xs i.val * boolToInt (f i)) =
    dotListInt xs (finToList n f)
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | n + 1, [], f => by
    simp only [sumFin, dotListInt]
    have hz : lget 0 ([] : List Int) 0 * boolToInt (f ⟨0, nat_zero_lt_succ n⟩) = 0 :=
      int_zero_mul_bool (f ⟨0, nat_zero_lt_succ n⟩)
    rw [hz]
    have hrest : sumFin (fun a b : Int => a + b) 0 n
        (fun i : Fin n => lget 0 ([] : List Int) (i.val + 1) * boolToInt (f ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩)) = 0 :=
      sumInt_all_zero n (fun i : Fin n => lget 0 ([] : List Int) (i.val + 1) * boolToInt (f ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩))
        (fun i : Fin n => int_zero_mul_bool (f ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩))
    rw [hrest]; rfl
  | n + 1, x :: xs, f => by
    simp only [sumFin, finToList, dotListInt, lget]
    rw [sumFin_lget_eq_dotListInt n xs (fun i : Fin n => f ⟨i.val + 1, nat_succ_lt_succ i.isLt⟩)]

theorem llen_zipAddScaled (c : Int) :
    ∀ (bs : List Bool) (acc : List Int), llen bs = llen acc →
    llen (zipAddScaled c bs acc) = llen bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [llen] at h; omega
  | _ :: _, [], h => by simp only [llen] at h; omega
  | _ :: bs, _ :: acc, h => by
    simp only [zipAddScaled, llen]
    simp only [llen] at h
    rw [llen_zipAddScaled c bs acc (by omega)]

theorem lget_zipAddScaled (c : Int) :
    ∀ (bs : List Bool) (acc : List Int) (j : Nat),
    llen bs = llen acc →
    lget 0 (zipAddScaled c bs acc) j = c * boolToInt (lget false bs j) + lget 0 acc j
  | [], [], _, _ => by simp only [zipAddScaled, lget, boolToInt]; omega
  | [], _ :: _, _, h => by simp only [llen] at h; omega
  | _ :: _, [], _, h => by simp only [llen] at h; omega
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: bs, _ :: acc, j + 1, h => by
    simp only [zipAddScaled, lget]
    simp only [llen] at h
    exact lget_zipAddScaled c bs acc j (by omega)

theorem llen_linComb (ncols : Nat) :
    ∀ (cs : List Int) (rows : List (List Bool)),
    llen cs = llen rows →
    (∀ k : Nat, k < llen rows → llen (lget [] rows k) = ncols) →
    llen (linComb ncols cs rows) = ncols
  | [], [], _, _ => llen_repZeroInt ncols
  | [], _ :: _, h, _ => by simp only [llen] at h; omega
  | _ :: _, [], h, _ => by simp only [llen] at h; omega
  | c :: cs, r :: rows, h, hlen => by
    have hr : llen r = ncols := hlen 0 (by simp only [llen]; omega)
    have hrest : ∀ k : Nat, k < llen rows → llen (lget [] rows k) = ncols :=
      fun k hk => hlen (k + 1) (by simp only [llen]; omega)
    have hacc : llen (linComb ncols cs rows) = ncols :=
      llen_linComb ncols cs rows (by simp only [llen] at h; omega) hrest
    simp only [linComb]
    rw [llen_zipAddScaled c r (linComb ncols cs rows) (by omega)]
    exact hr

theorem lget_linComb (ncols : Nat) :
    ∀ (cs : List Int) (rows : List (List Bool)) (j : Nat),
    llen cs = llen rows →
    (∀ k : Nat, k < llen rows → llen (lget [] rows k) = ncols) →
    lget 0 (linComb ncols cs rows) j =
      sumFin (fun a b : Int => a + b) 0 (llen rows)
        (fun i : Fin (llen rows) => lget 0 cs i.val * boolToInt (lget false (lget [] rows i.val) j))
  | [], [], _, _, _ => by
    simp only [linComb, llen, sumFin]
    exact lget_repZeroInt ncols _
  | [], _ :: _, _, h, _ => by simp only [llen] at h; omega
  | _ :: _, [], _, h, _ => by simp only [llen] at h; omega
  | c :: cs, r :: rows, j, h, hlen => by
    have hr : llen r = ncols := hlen 0 (by simp only [llen]; omega)
    have hrest : ∀ k : Nat, k < llen rows → llen (lget [] rows k) = ncols :=
      fun k hk => hlen (k + 1) (by simp only [llen]; omega)
    have hacc_len : llen (linComb ncols cs rows) = ncols :=
      llen_linComb ncols cs rows (by simp only [llen] at h; omega) hrest
    simp only [linComb, llen, sumFin, lget]
    rw [lget_zipAddScaled c r (linComb ncols cs rows) j (by omega)]
    rw [lget_linComb ncols cs rows j (by simp only [llen] at h; omega) hrest]

theorem listEqInt_sound :
    ∀ (xs ys : List Int), listEqInt xs ys = true →
    ∀ j : Nat, lget 0 xs j = lget 0 ys j
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, h, j => by
    have hsplit : (if x = y then true else false) = true ∧ listEqInt xs ys = true :=
      and_true_split h
    have hxy : x = y := by
      have htmp : (if x = y then true else false) = true := hsplit.1
      split at htmp
      · assumption
      · cases htmp
    cases j with
    | zero => exact hxy
    | succ m => exact listEqInt_sound xs ys hsplit.2 m

theorem lget_mapScaleBool (d : Int) :
    ∀ (bs : List Bool) (j : Nat), lget 0 (mapScaleBool d bs) j = d * boolToInt (lget false bs j)
  | [], _ => by simp only [mapScaleBool, lget, boolToInt]; omega
  | _ :: _, 0 => rfl
  | _ :: bs, j + 1 => lget_mapScaleBool d bs j

theorem checkPivotRows_sound (ncols : Nat) (ap : List (List Bool))
    (hap : ∀ k : Nat, k < llen ap → llen (lget [] ap k) = ncols) :
    ∀ (bRows : List (List Int)) (dList : List Int) (aPbar : List (List Bool)),
      checkPivotRows ncols ap bRows dList aPbar = true →
      (∀ u : Nat, u < llen bRows → llen (lget [] bRows u) = llen ap) →
      ∀ (u : Nat), u < llen bRows → ∀ (j : Nat),
        sumFin (fun a b : Int => a + b) 0 (llen ap)
          (fun i : Fin (llen ap) => lget 0 (lget [] bRows u) i.val * boolToInt (lget false (lget [] ap i.val) j)) =
        lget 0 dList u * boolToInt (lget false (lget [] aPbar u) j)
  | [], [], [], _, _, u, hu, _ => by simp only [llen] at hu; omega
  | [], [], _ :: _, h, _, _, _, _ => by cases h
  | [], _ :: _, _, h, _, _, _, _ => by cases h
  | _ :: _, [], _, h, _, _, _, _ => by cases h
  | _ :: _, _ :: _, [], h, _, _, _, _ => by cases h
  | bRow :: bRows, d :: ds, aRow :: aRows, h, hblen, u, hu, j => by
    have hsplit : listEqInt (linComb ncols bRow ap) (mapScaleBool d aRow) = true ∧
        checkPivotRows ncols ap bRows ds aRows = true := and_true_split h
    cases u with
    | zero =>
      have hb0 : llen bRow = llen ap := hblen 0 (by simp only [llen]; omega)
      have heq : lget 0 (linComb ncols bRow ap) j = lget 0 (mapScaleBool d aRow) j :=
        listEqInt_sound (linComb ncols bRow ap) (mapScaleBool d aRow) hsplit.1 j
      rw [lget_linComb ncols bRow ap j hb0 hap, lget_mapScaleBool] at heq
      exact heq
    | succ m =>
      have hbrest : ∀ u' : Nat, u' < llen bRows → llen (lget [] bRows u') = llen ap :=
        fun u' hu' => hblen (u' + 1) (by simp only [llen]; omega)
      simp only [llen] at hu
      exact checkPivotRows_sound ncols ap hap bRows ds aRows hsplit.2 hbrest m (by omega) j

end ListHelpers

/-! ### Branch-and-Bound Tree and Soundness -/

section BnBCertificate

inductive BnBTree where
  | prune (u : Nat) : BnBTree
  | leaf (rowOpt : Option Nat) : BnBTree
  | branch (var : Nat) (fBranch tBranch : BnBTree) : BnBTree

def rowLo : List Int → List (Option Bool) → Int
  | [], _ => 0
  | _, [] => 0
  | b :: bs, none :: as => (if b < 0 then b else 0) + rowLo bs as
  | _ :: bs, some false :: as => rowLo bs as
  | b :: bs, some true :: as => b + rowLo bs as

def rowHi : List Int → List (Option Bool) → Int
  | [], _ => 0
  | _, [] => 0
  | b :: bs, none :: as => (if b > 0 then b else 0) + rowHi bs as
  | _ :: bs, some false :: as => rowHi bs as
  | b :: bs, some true :: as => b + rowHi bs as

def allSomeFalse : List (Option Bool) → Bool
  | [] => true
  | some false :: xs => allSomeFalse xs
  | _ :: _ => false

def eqPrefixBool : List (Option Bool) → List Bool → Bool
  | [], _ => true
  | some b :: xs, y :: ys => (if b = y then true else false) && eqPrefixBool xs ys
  | _, _ => false

def checkBnB (bRows : List (List Int)) (dList : List Int) (aRows : List (List Bool))
    (nVars nRowsB nRowsA : Nat) : List (Option Bool) → BnBTree → Bool
  | assign, BnBTree.prune u =>
    if u < nRowsB then
      let bRow := lget [] bRows u
      let d := lget 0 dList u
      let lo := rowLo bRow assign
      let hi := rowHi bRow assign
      ((if 0 < d then true else false) &&
       (if llen bRow = nVars then true else false)) &&
      (((if hi < 0 then true else false) ||
        (if lo > d then true else false)) ||
       ((if lo > 0 then true else false) && (if hi < d then true else false)))
    else false
  | assign, BnBTree.leaf none =>
    allSomeFalse assign
  | assign, BnBTree.leaf (some k) =>
    if k < nRowsA then
      eqPrefixBool assign (lget [] aRows k)
    else false
  | assign, BnBTree.branch var fBr tBr =>
    if var < nVars then
      checkBnB bRows dList aRows nVars nRowsB nRowsA (lset assign var (some false)) fBr &&
      checkBnB bRows dList aRows nVars nRowsB nRowsA (lset assign var (some true)) tBr
    else false

def agreeList (assign : List (Option Bool)) (ws : List Bool) : Prop :=
  ∀ (k : Nat) (b : Bool), lget none assign k = some b → lget false ws k = b

theorem agreeList_repNone (n : Nat) (ws : List Bool) : agreeList (repNone n) ws := by
  intro k b hk
  rw [lget_repNone n k] at hk
  cases hk

theorem agreeList_lset (assign : List (Option Bool)) (ws : List Bool) (var : Nat) (val : Bool)
    (hvar : var < llen assign) (hagree : agreeList assign ws) (hws : lget false ws var = val) :
    agreeList (lset assign var (some val)) ws := by
  intro k b hk
  by_cases hkv : var = k
  · rw [← hkv] at hk
    rw [lget_lset_self none assign var (some val) hvar] at hk
    cases hk
    rw [← hkv]
    exact hws
  · rw [lget_lset_ne none assign var k (some val) hkv] at hk
    exact hagree k b hk

theorem rowLo_sound :
    ∀ (bs : List Int) (assign : List (Option Bool)) (ws : List Bool),
      llen bs = llen assign →
      llen ws = llen assign →
      agreeList assign ws →
      rowLo bs assign ≤ dotListInt bs ws
  | [], [], [], _, _, _ => by decide
  | [], [], _ :: _, _, h2, _ => by simp only [llen] at h2; omega
  | [], _ :: _, _, h1, _, _ => by simp only [llen] at h1; omega
  | _ :: _, [], _, h1, _, _ => by simp only [llen] at h1; omega
  | _ :: _, _ :: _, [], _, h2, _ => by simp only [llen] at h2; omega
  | b :: bs, a :: as, x :: xs, h1, h2, hagree => by
    have hrest_agree : agreeList as xs :=
      fun k b' hk => hagree (k + 1) b' hk
    have ih : rowLo bs as ≤ dotListInt bs xs :=
      rowLo_sound bs as xs
        (by simp only [llen] at h1; omega)
        (by simp only [llen] at h2; omega)
        hrest_agree
    cases a with
    | none =>
      simp only [rowLo, dotListInt]
      cases x
      · have hmul : b * boolToInt false = 0 := by change b * 0 = 0; omega
        rw [hmul]
        split <;> omega
      · have hmul : b * boolToInt true = b := by change b * 1 = b; omega
        rw [hmul]
        split <;> omega
    | some aval =>
      have hx : x = aval := hagree 0 aval rfl
      rw [hx]
      cases aval
      · simp only [rowLo, dotListInt]
        have hmul : b * boolToInt false = 0 := by change b * 0 = 0; omega
        rw [hmul]
        omega
      · simp only [rowLo, dotListInt]
        have hmul : b * boolToInt true = b := by change b * 1 = b; omega
        rw [hmul]
        omega

theorem rowHi_sound :
    ∀ (bs : List Int) (assign : List (Option Bool)) (ws : List Bool),
      llen bs = llen assign →
      llen ws = llen assign →
      agreeList assign ws →
      dotListInt bs ws ≤ rowHi bs assign
  | [], [], [], _, _, _ => by decide
  | [], [], _ :: _, _, h2, _ => by simp only [llen] at h2; omega
  | [], _ :: _, _, h1, _, _ => by simp only [llen] at h1; omega
  | _ :: _, [], _, h1, _, _ => by simp only [llen] at h1; omega
  | _ :: _, _ :: _, [], _, h2, _ => by simp only [llen] at h2; omega
  | b :: bs, a :: as, x :: xs, h1, h2, hagree => by
    have hrest_agree : agreeList as xs :=
      fun k b' hk => hagree (k + 1) b' hk
    have ih : dotListInt bs xs ≤ rowHi bs as :=
      rowHi_sound bs as xs
        (by simp only [llen] at h1; omega)
        (by simp only [llen] at h2; omega)
        hrest_agree
    cases a with
    | none =>
      simp only [rowHi, dotListInt]
      cases x
      · have hmul : b * boolToInt false = 0 := by change b * 0 = 0; omega
        rw [hmul]
        split <;> omega
      · have hmul : b * boolToInt true = b := by change b * 1 = b; omega
        rw [hmul]
        split <;> omega
    | some aval =>
      have hx : x = aval := hagree 0 aval rfl
      rw [hx]
      cases aval
      · simp only [rowHi, dotListInt]
        have hmul : b * boolToInt false = 0 := by change b * 0 = 0; omega
        rw [hmul]
        omega
      · simp only [rowHi, dotListInt]
        have hmul : b * boolToInt true = b := by change b * 1 = b; omega
        rw [hmul]
        omega

theorem allSomeFalse_sound :
    ∀ (assign : List (Option Bool)) (ws : List Bool),
      allSomeFalse assign = true →
      llen ws = llen assign →
      agreeList assign ws →
      ∀ k : Nat, lget false ws k = false
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, hlen, _, _ => by simp only [llen] at hlen; omega
  | _ :: _, [], _, hlen, _, _ => by simp only [llen] at hlen; omega
  | none :: _, _ :: _, h, _, _, _ => by cases h
  | some true :: _, _ :: _, h, _, _, _ => by cases h
  | some false :: as, x :: xs, h, hlen, hagree, k => by
    have hx : x = false := hagree 0 false rfl
    have hrest : ∀ m : Nat, lget false xs m = false :=
      allSomeFalse_sound as xs h
        (by simp only [llen] at hlen; omega)
        (fun m b' hm => hagree (m + 1) b' hm)
    cases k with
    | zero => exact hx
    | succ m => exact hrest m

theorem eqPrefixBool_sound :
    ∀ (assign : List (Option Bool)) (rowK : List Bool) (ws : List Bool),
      eqPrefixBool assign rowK = true →
      llen ws = llen assign →
      agreeList assign ws →
      ∀ i : Nat, i < llen assign → lget false ws i = lget false rowK i
  | [], _, _, _, _, _, i, hi => by simp only [llen] at hi; omega
  | none :: _, _, _, h, _, _, _, _ => by cases h
  | some _ :: _, [], _, h, _, _, _, _ => by cases h
  | some _ :: _, _ :: _, [], _, hlen, _, _, _ => by simp only [llen] at hlen; omega
  | some b :: as, y :: ys, x :: xs, h, hlen, hagree, i, hi => by
    have hsplit : (if b = y then true else false) = true ∧ eqPrefixBool as ys = true :=
      and_true_split h
    have hby : b = y := by
      have htmp : (if b = y then true else false) = true := hsplit.1
      split at htmp
      · assumption
      · cases htmp
    have hxb : x = b := hagree 0 b rfl
    cases i with
    | zero => change x = y; rw [hxb, hby]
    | succ m =>
      simp only [llen] at hi
      exact eqPrefixBool_sound as ys xs hsplit.2
        (by simp only [llen] at hlen; omega)
        (fun m' b' hm' => hagree (m' + 1) b' hm')
        m (by omega)

theorem prune_contra {lo hi dot d : Int} (hlo : lo ≤ dot) (hhi : dot ≤ hi)
    (hd : 0 < d) (hdot : dot = 0 ∨ dot = d)
    (hbad : (((if hi < 0 then true else false) || (if lo > d then true else false)) ||
      ((if lo > 0 then true else false) && (if hi < d then true else false))) = true) : False := by
  have h1 : ((if hi < 0 then true else false) || (if lo > d then true else false)) = true ∨
      ((if lo > 0 then true else false) && (if hi < d then true else false)) = true :=
    or_true_split hbad
  cases hdot with
  | inl h0 =>
    rw [h0] at hlo hhi
    cases h1 with
    | inl h2 =>
      cases or_true_split h2 with
      | inl hlt =>
        have ht : (if hi < 0 then true else false) = true := hlt
        split at ht <;> first | omega | cases ht
      | inr hgt =>
        have ht : (if lo > d then true else false) = true := hgt
        split at ht <;> first | omega | cases ht
    | inr hand =>
      have hp : (if lo > 0 then true else false) = true ∧ (if hi < d then true else false) = true :=
        and_true_split hand
      have hp1 : (if lo > 0 then true else false) = true := hp.1
      have hp2 : (if hi < d then true else false) = true := hp.2
      split at hp1
      · split at hp2 <;> first | omega | cases hp2
      · cases hp1
  | inr hdd =>
    rw [hdd] at hlo hhi
    cases h1 with
    | inl h2 =>
      cases or_true_split h2 with
      | inl hlt =>
        have ht : (if hi < 0 then true else false) = true := hlt
        split at ht <;> first | omega | cases ht
      | inr hgt =>
        have ht : (if lo > d then true else false) = true := hgt
        split at ht <;> first | omega | cases ht
    | inr hand =>
      have hp : (if lo > 0 then true else false) = true ∧ (if hi < d then true else false) = true :=
        and_true_split hand
      have hp1 : (if lo > 0 then true else false) = true := hp.1
      have hp2 : (if hi < d then true else false) = true := hp.2
      split at hp1
      · split at hp2 <;> first | omega | cases hp2
      · cases hp1

theorem checkBnB_sound (bRows : List (List Int)) (dList : List Int) (aRows : List (List Bool))
    (nVars nRowsB nRowsA : Nat) :
    ∀ (t : BnBTree) (assign : List (Option Bool)) (ws : List Bool),
      checkBnB bRows dList aRows nVars nRowsB nRowsA assign t = true →
      llen ws = nVars →
      llen assign = nVars →
      agreeList assign ws →
      (∀ u : Nat, u < nRowsB →
        dotListInt (lget [] bRows u) ws = 0 ∨ dotListInt (lget [] bRows u) ws = lget 0 dList u) →
      (∀ k : Nat, lget false ws k = false) ∨
      (∃ k : Nat, k < nRowsA ∧ ∀ i : Nat, i < nVars → lget false ws i = lget false (lget [] aRows k) i)
  | BnBTree.prune u, assign, ws, hchk, hws, hass, hagree, hsat => by
    exfalso
    simp only [checkBnB] at hchk
    split at hchk
    · rename_i hu
      have h12 : ((if 0 < lget 0 dList u then true else false) &&
          (if llen (lget [] bRows u) = nVars then true else false)) = true ∧
          (((if rowHi (lget [] bRows u) assign < 0 then true else false) ||
            (if rowLo (lget [] bRows u) assign > lget 0 dList u then true else false)) ||
           ((if rowLo (lget [] bRows u) assign > 0 then true else false) &&
            (if rowHi (lget [] bRows u) assign < lget 0 dList u then true else false))) = true :=
        and_true_split hchk
      have h1b : (if 0 < lget 0 dList u then true else false) = true ∧
          (if llen (lget [] bRows u) = nVars then true else false) = true := and_true_split h12.1
      have hdpos : 0 < lget 0 dList u := by
        have ht : (if 0 < lget 0 dList u then true else false) = true := h1b.1
        split at ht <;> first | assumption | cases ht
      have hblen : llen (lget [] bRows u) = nVars := by
        have ht : (if llen (lget [] bRows u) = nVars then true else false) = true := h1b.2
        split at ht <;> first | assumption | cases ht
      have hlo : rowLo (lget [] bRows u) assign ≤ dotListInt (lget [] bRows u) ws :=
        rowLo_sound (lget [] bRows u) assign ws (by omega) (by omega) hagree
      have hhi : dotListInt (lget [] bRows u) ws ≤ rowHi (lget [] bRows u) assign :=
        rowHi_sound (lget [] bRows u) assign ws (by omega) (by omega) hagree
      exact prune_contra hlo hhi hdpos (hsat u hu) h12.2
    · cases hchk
  | BnBTree.leaf none, assign, ws, hchk, hws, hass, hagree, _ => by
    simp only [checkBnB] at hchk
    exact Or.inl (allSomeFalse_sound assign ws hchk (by omega) hagree)
  | BnBTree.leaf (some k), assign, ws, hchk, hws, hass, hagree, _ => by
    simp only [checkBnB] at hchk
    split at hchk
    · rename_i hk
      refine Or.inr ⟨k, hk, fun i hi => ?_⟩
      exact eqPrefixBool_sound assign (lget [] aRows k) ws hchk (by omega) hagree i (by omega)
    · cases hchk
  | BnBTree.branch var fBr tBr, assign, ws, hchk, hws, hass, hagree, hsat => by
    simp only [checkBnB] at hchk
    split at hchk
    · rename_i hvar
      have hsplit : checkBnB bRows dList aRows nVars nRowsB nRowsA (lset assign var (some false)) fBr = true ∧
          checkBnB bRows dList aRows nVars nRowsB nRowsA (lset assign var (some true)) tBr = true :=
        and_true_split hchk
      cases hval : lget false ws var
      · exact checkBnB_sound bRows dList aRows nVars nRowsB nRowsA fBr (lset assign var (some false)) ws
          hsplit.1 hws (by rw [llen_lset]; exact hass)
          (agreeList_lset assign ws var false (by omega) hagree hval) hsat
      · exact checkBnB_sound bRows dList aRows nVars nRowsB nRowsA tBr (lset assign var (some true)) ws
          hsplit.2 hws (by rw [llen_lset]; exact hass)
          (agreeList_lset assign ws var true (by omega) hagree hval) hsat
    · cases hchk

end BnBCertificate

/-! ### Explicit 50-Vertex Rank-14 Counterexample Data & Certificates -/

def A_rows : List (List Bool) := [
  [false, true, false, false, true, true, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true, true, false, false, false, true, true, false, false, false],
  [true, false, false, false, false, true, true, false, false, false, true, true, false, false, true, true, false, true, false, true, true, true, true, false, false, false, false, true, true, false, false, true, true, false, true, true, true, false, false, false, true, true, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, true, false, true, false, false, true, false, true, true, true, false, false, true, false, false, false, false, false, false, true, false, false, true, true, true, true, false, false, true, false, false, false, false, false, false, true, true, false, false, false, true, true, false],
  [false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, true, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [true, false, false, true, false, false, false, true, true, false, true, false, true, false, false, false, false, true, true, false, false, false, true, false, true, true, true, true, true, false, false, true, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false],
  [true, true, false, true, false, false, false, true, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, true, false],
  [false, true, true, true, false, false, false, true, true, true, true, false, true, false, false, false, true, false, true, false, false, false, true, true, true, true, true, false, true, true, true, false, true, true, true, false, false, true, true, false, false, true, false, false, false, false, true, true, true, false],
  [false, false, true, true, true, true, true, false, false, false, true, true, true, false, false, false, true, true, true, false, false, true, false, false, true, false, true, false, true, true, false, false, true, true, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false, true],
  [true, false, false, false, true, false, true, false, false, false, true, true, false, true, false, false, false, true, false, false, true, true, false, false, true, false, false, true, false, false, false, true, false, false, false, false, true, false, true, true, true, false, true, false, true, false, true, false, false, true],
  [true, false, true, false, false, false, true, false, false, false, true, false, true, true, false, true, true, true, true, false, false, true, false, true, true, false, true, true, true, true, false, true, false, false, false, true, true, true, true, true, false, false, true, true, true, false, false, true, false, true],
  [false, true, false, false, true, false, true, true, true, true, false, true, true, true, false, false, false, true, true, false, false, true, false, false, false, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, false, true, false, true, true, true, true, false],
  [true, true, false, false, false, false, false, true, true, false, true, false, true, false, false, true, false, false, true, false, false, true, true, true, false, true, false, true, true, true, true, true, false, false, false, true, false, true, true, false, false, true, false, false, false, true, false, true, false, false],
  [false, false, true, false, true, true, true, true, false, true, true, true, false, false, false, false, false, true, true, false, true, true, false, false, true, true, false, true, false, false, false, true, false, true, false, true, true, false, false, false, true, true, true, false, true, true, true, false, false, true],
  [false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, true, true, false, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false],
  [false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true, false, false, false, false],
  [false, true, true, true, false, true, false, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, false, true, true, true, false, true, false, false, false, true, true, true, false, true, false, false, false, true, true, true, false, false, false, true, false, true, false],
  [false, false, true, false, false, false, true, true, false, true, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, true, true, true, false, false, false, true, false, true, false, true, true, false, false, false, true, false, true, true, true, false, true, true, true, false],
  [true, true, false, false, true, false, false, true, true, true, true, false, true, false, false, true, true, false, false, false, true, true, false, true, true, true, false, false, false, true, true, true, false, false, false, false, false, false, true, false, false, true, true, false, true, true, true, true, false, true],
  [false, false, false, true, true, false, true, true, false, true, true, true, true, false, true, false, true, false, false, true, true, false, false, false, true, false, true, false, false, true, true, true, true, false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, true, true],
  [false, true, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, true, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, true, false, true, false],
  [true, true, false, false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, true, false, false, true, false, true, false, true, true, true, true, true, false, true, false, false, false, true, true, true, true, true, false, false, false, true, false, true, false, true, false, false],
  [true, true, false, true, false, false, false, true, true, true, true, true, true, false, true, false, false, true, false, false, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, false, false, true, false, true, true, true, false, false, false, true, true, true, false],
  [false, true, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, true, true, true, true, false, false, false, false, false, true, false, true, false],
  [false, false, false, false, false, false, true, false, false, true, false, true, false, true, true, false, false, true, false, true, true, false, false, false, false, false, true, true, false, false, false, true, true, false, false, true, true, false, false, true, true, false, true, true, false, false, true, false, true, false],
  [false, false, false, false, true, true, true, true, true, true, false, false, true, false, false, true, true, true, true, true, false, true, false, false, false, true, true, false, false, true, false, true, true, true, true, true, true, false, false, false, false, false, false, true, false, true, false, true, false, false],
  [true, false, false, true, true, true, true, false, false, false, true, true, true, false, true, true, true, true, false, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false, true],
  [false, false, true, false, true, true, true, true, false, true, true, false, false, false, false, true, true, false, true, true, true, true, false, true, true, true, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, true, true, false, true, true, true, false, false, true],
  [false, true, false, false, true, false, false, false, true, true, true, true, true, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, true, true, true, false, true, false, false, false, true, true, false, false, true],
  [false, true, false, false, true, true, true, true, false, true, false, true, false, false, true, true, false, false, false, true, true, true, false, false, false, true, false, false, false, true, true, true, true, false, false, true, true, false, false, false, true, true, true, false, false, true, true, false, true, false],
  [false, false, true, true, false, true, true, true, false, true, true, true, false, false, true, false, false, true, true, true, true, false, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, false, false, false, true, true, true, false, false, false, true, false, true, false],
  [false, false, true, false, false, true, true, false, false, false, true, true, false, false, false, false, false, true, true, false, false, true, true, false, false, false, false, true, true, false, false, false, true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, false, false, false],
  [false, true, true, true, true, true, false, false, true, true, true, true, true, false, false, false, true, true, true, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true, true, false, true, true, true, true, false, true, false, false, false, true, true, false, false, true],
  [true, true, true, false, false, false, true, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, true, true, true, true, false, true, true, true, true, true, false, false, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, false],
  [true, false, false, false, true, false, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, true, false, true],
  [true, true, false, false, true, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, true, true, false, false, false, true, true, true, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false],
  [false, true, true, true, false, false, false, false, false, true, true, true, true, false, true, false, true, false, false, false, true, false, false, true, true, false, true, false, true, true, true, false, true, false, false, false, false, true, true, true, false, true, true, false, false, false, true, false, true, true],
  [true, true, false, true, false, false, false, true, true, true, true, false, true, false, true, true, true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, false, false, false, true, false, false, true, true, false, false, false, true, true, true, false],
  [false, false, false, false, false, false, true, true, false, true, true, true, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, true, false, false, true, true, true, false, false, true, false, false, false, false, true, true, true, false, false, false, true, false, true, false],
  [false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, false, false, true, false, true, false, false, false, true, true, true, true, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, true, true, true, false, true, true, false, true, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false],
  [true, true, false, false, false, false, false, false, true, false, true, false, true, false, false, true, true, false, false, false, false, true, true, true, false, false, false, false, true, true, true, false, true, false, true, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false],
  [true, true, false, false, false, false, true, false, false, false, false, true, true, true, true, true, false, true, false, false, false, true, false, false, false, false, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, false, true, true, false, false, false, true, true, false],
  [false, true, true, false, false, true, false, false, true, true, false, false, true, false, false, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, true, true, true, true, true, false, false, false, true, false, true, false, true, false, true, false, false],
  [false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, true],
  [false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false],
  [true, false, false, true, false, false, false, false, false, false, true, true, true, false, true, false, false, true, false, false, true, false, false, false, true, false, true, true, true, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true],
  [true, false, false, false, false, false, true, false, true, false, true, false, true, true, false, true, true, true, true, true, false, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, false, false, true, false, false, false, true, false, false],
  [false, false, true, false, true, true, true, false, false, true, true, true, false, false, false, false, true, true, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true, true, true, false, true, false, true, false, false, true],
  [false, false, true, false, false, true, true, false, false, false, true, false, false, false, false, true, true, false, true, true, false, true, true, true, false, false, false, false, true, true, false, false, true, false, true, true, true, true, false, false, false, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, true, true, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false]
]

def B_rows : List (List Int) := [
  [0, 1, -3, 1, -2, 2, 0, 0, -3, 2, 1, 0, 1, 1],
  [0, 2, -3, -1, -1, 4, 0, 0, -3, 1, 2, -3, 2, 2],
  [0, 1, 0, 1, 1, -1, 3, -3, 0, 2, 1, -3, 1, -2],
  [1, -1, 1, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0],
  [-3, -1, 0, -1, -1, 4, -3, 3, 0, -2, 2, 0, 2, 5],
  [-3, 1, -6, 1, -2, 5, 0, 0, -3, 2, 4, -3, 1, 4],
  [0, 0, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, 0, 1],
  [0, 1, 0, -2, 1, 2, 0, 0, 0, -1, 1, 0, 1, 1],
  [0, 1, 0, 1, -2, -1, 3, 0, 3, -1, 1, 0, -2, -2],
  [-3, 2, -3, -1, -1, 4, -3, 0, -3, 1, 5, -3, 2, 5],
  [3, -1, 3, 2, 2, -2, 0, 0, 0, 1, -1, 0, -1, -1],
  [0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 1],
  [0, -1, 0, 2, -1, 1, 0, 0, 0, 1, -1, 0, 2, 2],
  [0, -2, 0, -2, -2, 2, -3, 3, 0, -1, 1, 3, 1, 4],
  [0, 1, 0, 1, -2, 2, 0, 0, 0, -1, 1, 0, 1, 1],
  [-1, 1, -1, 0, 0, 1, 0, 0, -1, 0, 1, -1, 1, 1],
  [0, 1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1],
  [0, -1, -3, -1, -1, 4, -3, 3, -3, 1, 2, 0, 2, 5],
  [0, 2, 0, 2, -1, -2, 6, -3, 3, 1, -1, 0, -1, -4],
  [3, -2, 6, 1, 1, -4, 3, 0, 6, -1, -5, 3, -2, -5],
  [1, 0, 1, 1, 0, -1, 2, -1, 2, 0, -1, 0, -1, -2],
  [-1, 0, -1, -1, -1, 2, -1, 1, -1, 0, 1, 0, 1, 2],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  [-3, 2, 0, -1, -1, 1, 0, 0, 0, -2, 2, 0, 2, 2],
  [0, 1, 0, 1, 1, -1, 0, 0, 0, -1, 1, 0, 1, 1],
  [-1, 0, -1, 0, 0, 1, -1, 0, -1, 0, 1, 0, 1, 2],
  [1, 0, 1, 0, 0, -1, 1, 0, 1, 0, -1, 1, -1, -1],
  [0, 2, 0, -1, -1, 1, 0, 0, 0, 1, 2, 0, -1, -1],
  [1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [0, -1, 0, -1, -1, 1, 0, 0, 0, 1, -1, 0, 2, 2],
  [3, -1, 3, -1, 2, -2, 0, 0, 0, 1, -1, 0, -1, -1],
  [-1, 0, -1, -1, 0, 2, -2, 1, -1, 0, 1, 0, 1, 2],
  [0, 1, 0, 1, 1, -1, 0, 0, 0, 2, 1, 0, -2, 1],
  [1, 0, 1, 0, 0, -1, 1, 0, 1, 0, -1, 0, 0, -1],
  [0, 2, 0, 2, -1, -2, 3, 0, 0, 1, -1, 0, -1, -1],
  [0, -1, 0, -1, 2, 1, -3, 0, -3, 1, 2, 0, 2, 2]
]

def D_list : List Int := [3, 3, 3, 1, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 1, 1, 3, 3, 3, 1, 1, 1, 3, 3, 1, 1, 3, 1, 3, 3, 1, 3, 1, 3, 3]

def certTree : BnBTree :=
  (BnBTree.branch 13
    (BnBTree.branch 5
      (BnBTree.branch 6
        (BnBTree.branch 8
          (BnBTree.branch 10
            (BnBTree.branch 2
              (BnBTree.branch 0
                (BnBTree.branch 12
                  (BnBTree.branch 1
                    (BnBTree.branch 3
                      (BnBTree.branch 9
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.branch 11
                              (BnBTree.leaf none)
                              (BnBTree.prune 1))
                            (BnBTree.prune 2))
                          (BnBTree.prune 0))
                        (BnBTree.prune 8))
                      (BnBTree.prune 7))
                    (BnBTree.branch 3
                      (BnBTree.branch 7
                        (BnBTree.prune 4)
                        (BnBTree.prune 20))
                      (BnBTree.prune 29)))
                  (BnBTree.branch 1
                    (BnBTree.prune 8)
                    (BnBTree.branch 4
                      (BnBTree.prune 30)
                      (BnBTree.prune 8))))
                (BnBTree.branch 12
                  (BnBTree.prune 23)
                  (BnBTree.branch 1
                    (BnBTree.prune 8)
                    (BnBTree.branch 3
                      (BnBTree.prune 8)
                      (BnBTree.branch 9
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.prune 4)
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 5))
                              (BnBTree.prune 2)))
                          (BnBTree.prune 0))
                        (BnBTree.prune 4))))))
              (BnBTree.prune 5))
            (BnBTree.branch 2
              (BnBTree.branch 0
                (BnBTree.prune 33)
                (BnBTree.branch 9
                  (BnBTree.branch 12
                    (BnBTree.prune 29)
                    (BnBTree.branch 1
                      (BnBTree.branch 3
                        (BnBTree.prune 8)
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.branch 11
                              (BnBTree.prune 19)
                              (BnBTree.leaf (some 45)))
                            (BnBTree.prune 17))
                          (BnBTree.prune 0)))
                      (BnBTree.prune 19)))
                  (BnBTree.prune 6)))
              (BnBTree.branch 0
                (BnBTree.branch 12
                  (BnBTree.branch 1
                    (BnBTree.branch 3
                      (BnBTree.branch 9
                        (BnBTree.prune 0)
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 43))
                              (BnBTree.prune 1))
                            (BnBTree.prune 18))
                          (BnBTree.prune 0)))
                      (BnBTree.prune 1))
                    (BnBTree.prune 29))
                  (BnBTree.branch 3
                    (BnBTree.prune 20)
                    (BnBTree.branch 4
                      (BnBTree.branch 7
                        (BnBTree.branch 11
                          (BnBTree.prune 26)
                          (BnBTree.branch 1
                            (BnBTree.prune 1)
                            (BnBTree.branch 9
                              (BnBTree.prune 0)
                              (BnBTree.leaf (some 35)))))
                        (BnBTree.prune 20))
                      (BnBTree.prune 8))))
                (BnBTree.branch 3
                  (BnBTree.prune 5)
                  (BnBTree.prune 10)))))
          (BnBTree.branch 10
            (BnBTree.branch 2
              (BnBTree.branch 0
                (BnBTree.branch 12
                  (BnBTree.prune 25)
                  (BnBTree.branch 9
                    (BnBTree.prune 6)
                    (BnBTree.branch 11
                      (BnBTree.branch 1
                        (BnBTree.branch 3
                          (BnBTree.branch 4
                            (BnBTree.branch 7
                              (BnBTree.leaf (some 44))
                              (BnBTree.leaf (some 49)))
                            (BnBTree.prune 0))
                          (BnBTree.prune 1))
                        (BnBTree.branch 3
                          (BnBTree.prune 1)
                          (BnBTree.prune 13)))
                      (BnBTree.prune 1))))
                (BnBTree.prune 5))
              (BnBTree.prune 0))
            (BnBTree.branch 2
              (BnBTree.branch 0
                (BnBTree.branch 9
                  (BnBTree.prune 28)
                  (BnBTree.branch 12
                    (BnBTree.branch 1
                      (BnBTree.branch 3
                        (BnBTree.branch 4
                          (BnBTree.branch 11
                            (BnBTree.branch 7
                              (BnBTree.leaf (some 13))
                              (BnBTree.leaf (some 39)))
                            (BnBTree.prune 1))
                          (BnBTree.prune 0))
                        (BnBTree.prune 1))
                      (BnBTree.prune 29))
                    (BnBTree.branch 4
                      (BnBTree.prune 30)
                      (BnBTree.branch 11
                        (BnBTree.prune 26)
                        (BnBTree.branch 1
                          (BnBTree.prune 1)
                          (BnBTree.branch 3
                            (BnBTree.branch 7
                              (BnBTree.leaf (some 27))
                              (BnBTree.prune 20))
                            (BnBTree.prune 0)))))))
                (BnBTree.branch 12
                  (BnBTree.prune 25)
                  (BnBTree.branch 1
                    (BnBTree.branch 3
                      (BnBTree.prune 34)
                      (BnBTree.branch 9
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.prune 20)
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 4))
                              (BnBTree.prune 1)))
                          (BnBTree.prune 0))
                        (BnBTree.prune 10)))
                    (BnBTree.branch 3
                      (BnBTree.branch 11
                        (BnBTree.branch 9
                          (BnBTree.branch 4
                            (BnBTree.branch 7
                              (BnBTree.leaf (some 40))
                              (BnBTree.leaf (some 11)))
                            (BnBTree.prune 0))
                          (BnBTree.branch 4
                            (BnBTree.prune 0)
                            (BnBTree.branch 7
                              (BnBTree.prune 2)
                              (BnBTree.leaf (some 17)))))
                        (BnBTree.prune 5))
                      (BnBTree.branch 9
                        (BnBTree.prune 7)
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.prune 4)
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 36))
                              (BnBTree.leaf (some 21))))
                          (BnBTree.prune 0)))))))
              (BnBTree.branch 0
                (BnBTree.branch 12
                  (BnBTree.prune 0)
                  (BnBTree.branch 1
                    (BnBTree.prune 0)
                    (BnBTree.branch 3
                      (BnBTree.prune 0)
                      (BnBTree.branch 9
                        (BnBTree.prune 0)
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.prune 17)
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 6))
                              (BnBTree.prune 1)))
                          (BnBTree.prune 0))))))
                (BnBTree.prune 5)))))
        (BnBTree.branch 1
          (BnBTree.branch 7
            (BnBTree.prune 11)
            (BnBTree.branch 10
              (BnBTree.branch 8
                (BnBTree.branch 2
                  (BnBTree.branch 0
                    (BnBTree.branch 12
                      (BnBTree.prune 9)
                      (BnBTree.branch 3
                        (BnBTree.branch 9
                          (BnBTree.prune 4)
                          (BnBTree.branch 4
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 2))
                              (BnBTree.prune 9))
                            (BnBTree.prune 0)))
                        (BnBTree.prune 9)))
                    (BnBTree.prune 4))
                  (BnBTree.prune 5))
                (BnBTree.prune 6))
              (BnBTree.branch 8
                (BnBTree.branch 2
                  (BnBTree.branch 0
                    (BnBTree.branch 11
                      (BnBTree.prune 3)
                      (BnBTree.branch 12
                        (BnBTree.branch 3
                          (BnBTree.branch 9
                            (BnBTree.prune 1)
                            (BnBTree.branch 4
                              (BnBTree.leaf (some 37))
                              (BnBTree.prune 0)))
                          (BnBTree.prune 1))
                        (BnBTree.branch 3
                          (BnBTree.prune 20)
                          (BnBTree.branch 9
                            (BnBTree.prune 30)
                            (BnBTree.branch 4
                              (BnBTree.prune 0)
                              (BnBTree.leaf (some 18)))))))
                    (BnBTree.branch 12
                      (BnBTree.prune 4)
                      (BnBTree.branch 3
                        (BnBTree.branch 9
                          (BnBTree.branch 4
                            (BnBTree.prune 0)
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 33))
                              (BnBTree.prune 5)))
                          (BnBTree.prune 4))
                        (BnBTree.prune 31))))
                  (BnBTree.branch 0
                    (BnBTree.branch 12
                      (BnBTree.prune 25)
                      (BnBTree.branch 3
                        (BnBTree.branch 9
                          (BnBTree.prune 0)
                          (BnBTree.prune 4))
                        (BnBTree.prune 31)))
                    (BnBTree.prune 5)))
                (BnBTree.branch 9
                  (BnBTree.prune 6)
                  (BnBTree.prune 18)))))
          (BnBTree.prune 16)))
      (BnBTree.branch 6
        (BnBTree.branch 1
          (BnBTree.prune 16)
          (BnBTree.branch 7
            (BnBTree.branch 10
              (BnBTree.branch 8
                (BnBTree.branch 12
                  (BnBTree.branch 4
                    (BnBTree.branch 2
                      (BnBTree.branch 0
                        (BnBTree.prune 19)
                        (BnBTree.branch 3
                          (BnBTree.branch 11
                            (BnBTree.prune 1)
                            (BnBTree.prune 2))
                          (BnBTree.prune 0)))
                      (BnBTree.branch 0
                        (BnBTree.branch 3
                          (BnBTree.branch 9
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 14))
                              (BnBTree.prune 2))
                            (BnBTree.prune 0))
                          (BnBTree.branch 9
                            (BnBTree.prune 0)
                            (BnBTree.branch 11
                              (BnBTree.prune 13)
                              (BnBTree.leaf (some 15)))))
                        (BnBTree.prune 25)))
                    (BnBTree.prune 8))
                  (BnBTree.prune 8))
                (BnBTree.branch 2
                  (BnBTree.branch 0
                    (BnBTree.branch 12
                      (BnBTree.branch 3
                        (BnBTree.branch 9
                          (BnBTree.prune 10)
                          (BnBTree.branch 4
                            (BnBTree.prune 0)
                            (BnBTree.branch 11
                              (BnBTree.prune 13)
                              (BnBTree.leaf (some 0)))))
                        (BnBTree.prune 18))
                      (BnBTree.prune 30))
                    (BnBTree.branch 12
                      (BnBTree.prune 20)
                      (BnBTree.branch 3
                        (BnBTree.branch 11
                          (BnBTree.prune 1)
                          (BnBTree.prune 3))
                        (BnBTree.prune 20))))
                  (BnBTree.branch 0
                    (BnBTree.branch 12
                      (BnBTree.prune 17)
                      (BnBTree.branch 3
                        (BnBTree.branch 9
                          (BnBTree.prune 0)
                          (BnBTree.branch 4
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 42))
                              (BnBTree.prune 3))
                            (BnBTree.prune 0)))
                        (BnBTree.prune 17)))
                    (BnBTree.prune 3))))
              (BnBTree.branch 8
                (BnBTree.branch 2
                  (BnBTree.prune 6)
                  (BnBTree.branch 0
                    (BnBTree.prune 33)
                    (BnBTree.branch 9
                      (BnBTree.branch 12
                        (BnBTree.prune 29)
                        (BnBTree.branch 3
                          (BnBTree.prune 7)
                          (BnBTree.prune 14)))
                      (BnBTree.prune 6))))
                (BnBTree.branch 2
                  (BnBTree.branch 0
                    (BnBTree.prune 30)
                    (BnBTree.branch 9
                      (BnBTree.branch 12
                        (BnBTree.prune 29)
                        (BnBTree.branch 3
                          (BnBTree.prune 7)
                          (BnBTree.prune 14)))
                      (BnBTree.prune 6)))
                  (BnBTree.branch 0
                    (BnBTree.branch 9
                      (BnBTree.prune 28)
                      (BnBTree.branch 12
                        (BnBTree.prune 27)
                        (BnBTree.branch 3
                          (BnBTree.prune 4)
                          (BnBTree.branch 4
                            (BnBTree.prune 0)
                            (BnBTree.branch 11
                              (BnBTree.prune 2)
                              (BnBTree.leaf (some 31)))))))
                    (BnBTree.branch 12
                      (BnBTree.prune 20)
                      (BnBTree.branch 3
                        (BnBTree.prune 7)
                        (BnBTree.prune 20)))))))
            (BnBTree.prune 11)))
        (BnBTree.branch 8
          (BnBTree.branch 10
            (BnBTree.branch 2
              (BnBTree.branch 0
                (BnBTree.branch 4
                  (BnBTree.prune 30)
                  (BnBTree.branch 12
                    (BnBTree.branch 1
                      (BnBTree.branch 3
                        (BnBTree.branch 9
                          (BnBTree.branch 11
                            (BnBTree.branch 7
                              (BnBTree.prune 13)
                              (BnBTree.leaf (some 3)))
                            (BnBTree.prune 9))
                          (BnBTree.prune 0))
                        (BnBTree.prune 23))
                      (BnBTree.branch 3
                        (BnBTree.branch 9
                          (BnBTree.prune 0)
                          (BnBTree.branch 7
                            (BnBTree.prune 4)
                            (BnBTree.branch 11
                              (BnBTree.prune 1)
                              (BnBTree.leaf (some 28)))))
                        (BnBTree.prune 7)))
                    (BnBTree.branch 1
                      (BnBTree.prune 8)
                      (BnBTree.prune 15))))
                (BnBTree.branch 12
                  (BnBTree.prune 25)
                  (BnBTree.branch 9
                    (BnBTree.branch 11
                      (BnBTree.prune 1)
                      (BnBTree.prune 9))
                    (BnBTree.prune 28))))
              (BnBTree.branch 0
                (BnBTree.branch 12
                  (BnBTree.prune 25)
                  (BnBTree.branch 9
                    (BnBTree.prune 6)
                    (BnBTree.branch 3
                      (BnBTree.branch 1
                        (BnBTree.prune 8)
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.prune 18)
                            (BnBTree.prune 21))
                          (BnBTree.prune 0)))
                      (BnBTree.prune 12))))
                (BnBTree.prune 25)))
            (BnBTree.branch 2
              (BnBTree.branch 0
                (BnBTree.prune 5)
                (BnBTree.branch 9
                  (BnBTree.branch 11
                    (BnBTree.prune 1)
                    (BnBTree.branch 12
                      (BnBTree.branch 1
                        (BnBTree.branch 3
                          (BnBTree.branch 4
                            (BnBTree.branch 7
                              (BnBTree.leaf (some 1))
                              (BnBTree.prune 2))
                            (BnBTree.prune 0))
                          (BnBTree.prune 1))
                        (BnBTree.prune 29))
                      (BnBTree.branch 1
                        (BnBTree.branch 3
                          (BnBTree.prune 1)
                          (BnBTree.branch 4
                            (BnBTree.prune 0)
                            (BnBTree.branch 7
                              (BnBTree.leaf (some 25))
                              (BnBTree.prune 17))))
                        (BnBTree.prune 1))))
                  (BnBTree.prune 6)))
              (BnBTree.branch 0
                (BnBTree.branch 12
                  (BnBTree.branch 1
                    (BnBTree.branch 3
                      (BnBTree.branch 9
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 48))
                              (BnBTree.leaf (some 30)))
                            (BnBTree.prune 4))
                          (BnBTree.prune 0))
                        (BnBTree.branch 4
                          (BnBTree.prune 0)
                          (BnBTree.branch 7
                            (BnBTree.branch 11
                              (BnBTree.prune 2)
                              (BnBTree.leaf (some 47)))
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 26))
                              (BnBTree.leaf (some 12))))))
                      (BnBTree.branch 9
                        (BnBTree.prune 7)
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.prune 18)
                            (BnBTree.branch 11
                              (BnBTree.prune 5)
                              (BnBTree.leaf (some 29))))
                          (BnBTree.prune 0))))
                    (BnBTree.branch 3
                      (BnBTree.prune 27)
                      (BnBTree.prune 29)))
                  (BnBTree.branch 1
                    (BnBTree.branch 7
                      (BnBTree.branch 11
                        (BnBTree.prune 2)
                        (BnBTree.branch 3
                          (BnBTree.branch 4
                            (BnBTree.prune 21)
                            (BnBTree.prune 1))
                          (BnBTree.branch 9
                            (BnBTree.branch 4
                              (BnBTree.prune 0)
                              (BnBTree.leaf (some 7)))
                            (BnBTree.prune 1))))
                      (BnBTree.prune 4))
                    (BnBTree.prune 15)))
                (BnBTree.branch 12
                  (BnBTree.prune 25)
                  (BnBTree.branch 9
                    (BnBTree.branch 3
                      (BnBTree.prune 7)
                      (BnBTree.branch 1
                        (BnBTree.prune 10)
                        (BnBTree.prune 14)))
                    (BnBTree.prune 28))))))
          (BnBTree.branch 7
            (BnBTree.prune 18)
            (BnBTree.branch 10
              (BnBTree.branch 2
                (BnBTree.branch 0
                  (BnBTree.branch 12
                    (BnBTree.prune 20)
                    (BnBTree.branch 3
                      (BnBTree.branch 1
                        (BnBTree.branch 9
                          (BnBTree.prune 4)
                          (BnBTree.branch 4
                            (BnBTree.prune 0)
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 24))
                              (BnBTree.prune 3))))
                        (BnBTree.prune 10))
                      (BnBTree.prune 18)))
                  (BnBTree.prune 20))
                (BnBTree.prune 6))
              (BnBTree.branch 2
                (BnBTree.branch 0
                  (BnBTree.branch 12
                    (BnBTree.branch 3
                      (BnBTree.branch 1
                        (BnBTree.branch 9
                          (BnBTree.prune 4)
                          (BnBTree.branch 4
                            (BnBTree.prune 0)
                            (BnBTree.branch 11
                              (BnBTree.prune 5)
                              (BnBTree.leaf (some 38)))))
                        (BnBTree.prune 8))
                      (BnBTree.prune 8))
                    (BnBTree.prune 30))
                  (BnBTree.branch 12
                    (BnBTree.prune 20)
                    (BnBTree.branch 3
                      (BnBTree.branch 1
                        (BnBTree.prune 17)
                        (BnBTree.prune 7))
                      (BnBTree.prune 20))))
                (BnBTree.branch 0
                  (BnBTree.branch 12
                    (BnBTree.prune 20)
                    (BnBTree.branch 3
                      (BnBTree.prune 4)
                      (BnBTree.prune 20)))
                  (BnBTree.prune 19))))))))
    (BnBTree.branch 5
      (BnBTree.branch 6
        (BnBTree.branch 1
          (BnBTree.prune 16)
          (BnBTree.branch 7
            (BnBTree.branch 10
              (BnBTree.branch 8
                (BnBTree.branch 12
                  (BnBTree.branch 3
                    (BnBTree.prune 8)
                    (BnBTree.branch 9
                      (BnBTree.branch 4
                        (BnBTree.branch 11
                          (BnBTree.branch 2
                            (BnBTree.prune 19)
                            (BnBTree.branch 0
                              (BnBTree.leaf (some 19))
                              (BnBTree.prune 5)))
                          (BnBTree.prune 2))
                        (BnBTree.prune 7))
                      (BnBTree.prune 8)))
                  (BnBTree.prune 8))
                (BnBTree.branch 2
                  (BnBTree.branch 0
                    (BnBTree.branch 12
                      (BnBTree.branch 9
                        (BnBTree.prune 28)
                        (BnBTree.prune 32))
                      (BnBTree.prune 25))
                    (BnBTree.branch 11
                      (BnBTree.branch 12
                        (BnBTree.branch 4
                          (BnBTree.prune 35)
                          (BnBTree.prune 21))
                        (BnBTree.branch 3
                          (BnBTree.branch 9
                            (BnBTree.branch 4
                              (BnBTree.leaf (some 20))
                              (BnBTree.prune 0))
                            (BnBTree.prune 8))
                          (BnBTree.prune 12)))
                      (BnBTree.prune 3)))
                  (BnBTree.branch 0
                    (BnBTree.branch 12
                      (BnBTree.prune 0)
                      (BnBTree.branch 3
                        (BnBTree.prune 0)
                        (BnBTree.prune 12)))
                    (BnBTree.prune 3))))
              (BnBTree.branch 8
                (BnBTree.branch 9
                  (BnBTree.prune 18)
                  (BnBTree.prune 6))
                (BnBTree.branch 2
                  (BnBTree.branch 0
                    (BnBTree.prune 9)
                    (BnBTree.branch 12
                      (BnBTree.branch 3
                        (BnBTree.branch 9
                          (BnBTree.branch 11
                            (BnBTree.prune 9)
                            (BnBTree.prune 2))
                          (BnBTree.prune 6))
                        (BnBTree.prune 32))
                      (BnBTree.prune 25)))
                  (BnBTree.branch 9
                    (BnBTree.prune 0)
                    (BnBTree.branch 12
                      (BnBTree.prune 32)
                      (BnBTree.branch 0
                        (BnBTree.prune 4)
                        (BnBTree.branch 11
                          (BnBTree.prune 9)
                          (BnBTree.prune 3))))))))
            (BnBTree.prune 11)))
        (BnBTree.branch 8
          (BnBTree.branch 10
            (BnBTree.branch 2
              (BnBTree.branch 0
                (BnBTree.branch 12
                  (BnBTree.branch 1
                    (BnBTree.branch 3
                      (BnBTree.branch 9
                        (BnBTree.prune 7)
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.branch 11
                              (BnBTree.prune 5)
                              (BnBTree.leaf (some 23)))
                            (BnBTree.prune 17))
                          (BnBTree.prune 0)))
                      (BnBTree.prune 27))
                    (BnBTree.branch 3
                      (BnBTree.branch 9
                        (BnBTree.branch 4
                          (BnBTree.prune 0)
                          (BnBTree.branch 7
                            (BnBTree.branch 11
                              (BnBTree.prune 3)
                              (BnBTree.leaf (some 22)))
                            (BnBTree.prune 20)))
                        (BnBTree.prune 7))
                      (BnBTree.prune 34)))
                  (BnBTree.prune 25))
                (BnBTree.branch 9
                  (BnBTree.branch 1
                    (BnBTree.prune 27)
                    (BnBTree.branch 3
                      (BnBTree.branch 12
                        (BnBTree.branch 4
                          (BnBTree.prune 0)
                          (BnBTree.branch 7
                            (BnBTree.prune 4)
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 34))
                              (BnBTree.prune 2))))
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.branch 11
                              (BnBTree.prune 1)
                              (BnBTree.leaf (some 41)))
                            (BnBTree.prune 17))
                          (BnBTree.prune 0)))
                      (BnBTree.prune 34)))
                  (BnBTree.prune 28)))
              (BnBTree.branch 0
                (BnBTree.branch 9
                  (BnBTree.prune 6)
                  (BnBTree.branch 12
                    (BnBTree.branch 1
                      (BnBTree.branch 3
                        (BnBTree.branch 4
                          (BnBTree.branch 7
                            (BnBTree.prune 31)
                            (BnBTree.branch 11
                              (BnBTree.leaf (some 16))
                              (BnBTree.prune 1)))
                          (BnBTree.prune 0))
                        (BnBTree.prune 1))
                      (BnBTree.prune 32))
                    (BnBTree.branch 3
                      (BnBTree.prune 8)
                      (BnBTree.prune 12))))
                (BnBTree.prune 33)))
            (BnBTree.branch 2
              (BnBTree.branch 0
                (BnBTree.prune 19)
                (BnBTree.branch 12
                  (BnBTree.branch 1
                    (BnBTree.branch 9
                      (BnBTree.branch 7
                        (BnBTree.branch 3
                          (BnBTree.branch 4
                            (BnBTree.prune 0)
                            (BnBTree.branch 11
                              (BnBTree.prune 19)
                              (BnBTree.leaf (some 8))))
                          (BnBTree.prune 31))
                        (BnBTree.prune 17))
                      (BnBTree.prune 6))
                    (BnBTree.prune 19))
                  (BnBTree.prune 19)))
              (BnBTree.branch 0
                (BnBTree.branch 12
                  (BnBTree.branch 9
                    (BnBTree.branch 1
                      (BnBTree.branch 3
                        (BnBTree.prune 0)
                        (BnBTree.branch 7
                          (BnBTree.prune 31)
                          (BnBTree.prune 4)))
                      (BnBTree.prune 23))
                    (BnBTree.prune 32))
                  (BnBTree.prune 25))
                (BnBTree.branch 3
                  (BnBTree.branch 9
                    (BnBTree.branch 4
                      (BnBTree.branch 11
                        (BnBTree.branch 12
                          (BnBTree.branch 1
                            (BnBTree.prune 0)
                            (BnBTree.branch 7
                              (BnBTree.prune 31)
                              (BnBTree.leaf (some 32))))
                          (BnBTree.branch 1
                            (BnBTree.branch 7
                              (BnBTree.leaf (some 9))
                              (BnBTree.prune 4))
                            (BnBTree.prune 0)))
                        (BnBTree.prune 5))
                      (BnBTree.prune 0))
                    (BnBTree.prune 28))
                  (BnBTree.prune 10)))))
          (BnBTree.branch 10
            (BnBTree.branch 2
              (BnBTree.branch 0
                (BnBTree.branch 12
                  (BnBTree.prune 35)
                  (BnBTree.branch 1
                    (BnBTree.prune 27)
                    (BnBTree.branch 3
                      (BnBTree.branch 9
                        (BnBTree.prune 6)
                        (BnBTree.branch 4
                          (BnBTree.prune 0)
                          (BnBTree.branch 7
                            (BnBTree.prune 18)
                            (BnBTree.branch 11
                              (BnBTree.prune 15)
                              (BnBTree.leaf (some 10))))))
                      (BnBTree.prune 12))))
                (BnBTree.prune 33))
              (BnBTree.prune 6))
            (BnBTree.branch 2
              (BnBTree.branch 0
                (BnBTree.branch 12
                  (BnBTree.branch 9
                    (BnBTree.prune 28)
                    (BnBTree.prune 32))
                  (BnBTree.prune 25))
                (BnBTree.branch 12
                  (BnBTree.branch 3
                    (BnBTree.branch 9
                      (BnBTree.branch 1
                        (BnBTree.prune 0)
                        (BnBTree.prune 8))
                      (BnBTree.prune 32))
                    (BnBTree.prune 20))
                  (BnBTree.branch 1
                    (BnBTree.branch 3
                      (BnBTree.branch 7
                        (BnBTree.branch 11
                          (BnBTree.branch 9
                            (BnBTree.branch 4
                              (BnBTree.leaf (some 46))
                              (BnBTree.prune 0))
                            (BnBTree.prune 2))
                          (BnBTree.prune 3))
                        (BnBTree.prune 17))
                      (BnBTree.prune 12))
                    (BnBTree.branch 3
                      (BnBTree.branch 7
                        (BnBTree.prune 18)
                        (BnBTree.prune 17))
                      (BnBTree.prune 24)))))
              (BnBTree.branch 0
                (BnBTree.branch 9
                  (BnBTree.prune 0)
                  (BnBTree.branch 12
                    (BnBTree.prune 32)
                    (BnBTree.branch 1
                      (BnBTree.branch 3
                        (BnBTree.prune 0)
                        (BnBTree.prune 12))
                      (BnBTree.prune 23))))
                (BnBTree.prune 33))))))
      (BnBTree.prune 22)))

def G50 (i j : Fin N) : Bool := lget false (lget [] A_rows i.val) j.val

def getBoolA (i j : Nat) : Bool := lget false (lget [] A_rows i) j

theorem A_rows_len : llen A_rows = N := by decide
theorem A_rows_each_len : checkAllLen N A_rows = true := by decide
theorem B_rows_len : llen B_rows = S := by decide
theorem B_rows_each_len : checkAllLen R B_rows = true := by decide
theorem D_list_len : llen D_list = S := by decide

theorem D_list_pos : allNat (fun u : Nat => if 0 < lget 0 D_list u then true else false) S = true := by
  decide

theorem G50_diag_check : allNat (fun i : Nat => if getBoolA i i = false then true else false) N = true := by
  decide

theorem G50_symm_check :
    allNat (fun i : Nat => allNat (fun j : Nat => if getBoolA i j = getBoolA j i then true else false) N) N = true := by
  decide

theorem G50_edge_01 : G50 ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide

theorem pivot_cert_ok :
    checkPivotRows N (ltake R A_rows) B_rows D_list (ldrop R A_rows) = true := by
  decide

theorem bnb_cert_ok :
    checkBnB B_rows D_list A_rows R S N (repNone R) certTree = true := by
  decide

theorem G50_valid : ValidSimpleGraph G50 := by
  constructor
  · intro i
    have hdiag : (if getBoolA i.val i.val = false then true else false) = true :=
      allNat_sound (fun k : Nat => if getBoolA k k = false then true else false) N G50_diag_check i.val i.isLt
    split at hdiag
    · assumption
    · cases hdiag
  · intro i j
    have hrow : allNat (fun j0 : Nat => if getBoolA i.val j0 = getBoolA j0 i.val then true else false) N = true :=
      allNat_sound (fun k : Nat => allNat (fun j0 : Nat => if getBoolA k j0 = getBoolA j0 k then true else false) N)
        N G50_symm_check i.val i.isLt
    have hcol : (if getBoolA i.val j.val = getBoolA j.val i.val then true else false) = true :=
      allNat_sound (fun j0 : Nat => if getBoolA i.val j0 = getBoolA j0 i.val then true else false) N hrow j.val j.isLt
    split at hcol
    · assumption
    · cases hcol

theorem G50_has_edge : HasEdge G50 :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, G50_edge_01⟩

theorem G50_fin_congr_right (k i1 i2 : Fin N) (h : i1.val = i2.val) : G50 k i1 = G50 k i2 := by
  have heq : i1 = i2 := fin_ext h
  rw [heq]

theorem D_fn_pos (u : Fin S) : 0 < lget 0 D_list u.val := by
  have h : (if 0 < lget 0 D_list u.val then true else false) = true :=
    allNat_sound (fun u0 : Nat => if 0 < lget 0 D_list u0 then true else false) S D_list_pos u.val u.isLt
  split at h
  · assumption
  · cases h

theorem pivot_identity (u : Fin S) (j : Fin N) :
    sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R =>
      lget 0 (lget [] B_rows u.val) i.val *
      boolToInt (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j)) =
    lget 0 D_list u.val *
    boolToInt (G50 ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩ j) := by
  have hAp_len : llen (ltake R A_rows) = R :=
    llen_ltake R A_rows (by rw [A_rows_len]; exact R_le_N)
  have hAp_each : ∀ k : Nat, k < llen (ltake R A_rows) → llen (lget [] (ltake R A_rows) k) = N := by
    intro k hk
    rw [hAp_len] at hk
    rw [lget_ltake [] R A_rows k hk]
    exact checkAllLen_sound N A_rows A_rows_each_len k (by rw [A_rows_len]; exact lt_N_of_lt_R hk)
  have hB_each : ∀ u' : Nat, u' < llen B_rows → llen (lget [] B_rows u') = llen (ltake R A_rows) := by
    intro u' hu'
    rw [hAp_len]
    exact checkAllLen_sound R B_rows B_rows_each_len u' hu'
  have hraw : sumFin (fun a b : Int => a + b) 0 (llen (ltake R A_rows)) (fun i : Fin (llen (ltake R A_rows)) =>
        lget 0 (lget [] B_rows u.val) i.val * boolToInt (lget false (lget [] (ltake R A_rows) i.val) j.val)) =
      lget 0 D_list u.val * boolToInt (lget false (lget [] (ldrop R A_rows) u.val) j.val) :=
    checkPivotRows_sound N (ltake R A_rows) hAp_each B_rows D_list (ldrop R A_rows)
      pivot_cert_ok hB_each u.val (by rw [B_rows_len]; exact u.isLt) j.val
  rw [lget_ldrop [] R A_rows u.val] at hraw
  have hsum_eq : sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R =>
      lget 0 (lget [] B_rows u.val) i.val *
      boolToInt (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j)) =
      sumFin (fun a b : Int => a + b) 0 (llen (ltake R A_rows)) (fun i : Fin (llen (ltake R A_rows)) =>
      lget 0 (lget [] B_rows u.val) i.val *
      boolToInt (lget false (lget [] (ltake R A_rows) i.val) j.val)) := by
    apply sumFin_eq_of_eq (fun a b : Int => a + b) 0 R (llen (ltake R A_rows)) hAp_len.symm
    intro i hi1 hi2
    rw [lget_ltake [] R A_rows i hi1]
    rfl
  rw [hsum_eq, hraw]
  rfl

/-! ### Main Disproof Theorem -/

theorem G50_no_extra_bool_row_vec (K : Type) [Inst : CharZeroCommRing K] :
    ¬ HasExtraBoolRowSpaceVec G50 K := by
  intro ⟨y, ⟨c, hc⟩, hbool, hnz, hnrow⟩
  have hex_bool : ∀ j : Fin N, ∃ b : Bool, y j = boolToK K b := by
    intro j
    cases hbool j with
    | inl h0 => exact ⟨false, h0⟩
    | inr h1 => exact ⟨true, h1⟩
  let yBool : Fin N → Bool := fun j : Fin N => Classical.choose (hex_bool j)
  have hyBool : ∀ j : Fin N, y j = boolToK K (yBool j) :=
    fun j : Fin N => Classical.choose_spec (hex_bool j)
  let w : Fin R → Bool := fun i : Fin R => yBool ⟨i.val, lt_N_of_lt_R i.isLt⟩
  let z : Fin S → Bool := fun u : Fin S => yBool ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩
  have hpivot_int : ∀ u : Fin S,
      sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R => lget 0 (lget [] B_rows u.val) i.val * boolToInt (w i)) =
      lget 0 D_list u.val * boolToInt (z u) := by
    intro u
    have hK_eq : ofIntK K (sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R =>
        lget 0 (lget [] B_rows u.val) i.val * boolToInt (w i))) =
        ofIntK K (lget 0 D_list u.val * boolToInt (z u)) := by
      have hLHS : ofIntK K (sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R =>
          lget 0 (lget [] B_rows u.val) i.val * boolToInt (w i))) =
          sumFin Inst.add Inst.zero R (fun i : Fin R =>
            Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
              (y ⟨i.val, lt_N_of_lt_R i.isLt⟩)) := by
        rw [ofIntK_sumInt]
        apply sumFin_congr
        intro i
        have hwi : boolToK K (w i) = y ⟨i.val, lt_N_of_lt_R i.isLt⟩ :=
          (hyBool ⟨i.val, lt_N_of_lt_R i.isLt⟩).symm
        rw [ofIntK_mul_bool, hwi]
      have hRHS : ofIntK K (lget 0 D_list u.val * boolToInt (z u)) =
          Inst.mul (ofIntK K (lget 0 D_list u.val))
            (y ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩) := by
        have hzu : boolToK K (z u) = y ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩ :=
          (hyBool ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩).symm
        rw [ofIntK_mul_bool, hzu]
      rw [hLHS, hRHS]
      have hExpandLHS : sumFin Inst.add Inst.zero R (fun i : Fin R =>
          Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
            (y ⟨i.val, lt_N_of_lt_R i.isLt⟩)) =
          sumFin Inst.add Inst.zero N (fun j : Fin N =>
            Inst.mul (c j) (sumFin Inst.add Inst.zero R (fun i : Fin R =>
              Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
                (boolToK K (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j))))) := by
        calc sumFin Inst.add Inst.zero R (fun i : Fin R =>
              Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
                (y ⟨i.val, lt_N_of_lt_R i.isLt⟩))
          _ = sumFin Inst.add Inst.zero R (fun i : Fin R =>
              Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
                (sumFin Inst.add Inst.zero N (fun j : Fin N =>
                  Inst.mul (c j) (boolToK K (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j))))) := by
              apply sumFin_congr; intro i
              rw [hc ⟨i.val, lt_N_of_lt_R i.isLt⟩]
              apply congrArg (Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val)))
              apply sumFin_congr; intro j
              rw [G50_valid.2 j ⟨i.val, lt_N_of_lt_R i.isLt⟩]
          _ = sumFin Inst.add Inst.zero R (fun i : Fin R =>
              sumFin Inst.add Inst.zero N (fun j : Fin N =>
                Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
                  (Inst.mul (c j) (boolToK K (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j))))) := by
              apply sumFin_congr; intro i
              exact sumK_mul_left (ofIntK K (lget 0 (lget [] B_rows u.val) i.val)) N
                (fun j : Fin N => Inst.mul (c j) (boolToK K (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j)))
          _ = sumFin Inst.add Inst.zero N (fun j : Fin N =>
              sumFin Inst.add Inst.zero R (fun i : Fin R =>
                Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
                  (Inst.mul (c j) (boolToK K (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j))))) :=
              sumK_swap R N (fun i : Fin R => fun j : Fin N =>
                Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
                  (Inst.mul (c j) (boolToK K (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j))))
          _ = sumFin Inst.add Inst.zero N (fun j : Fin N =>
              sumFin Inst.add Inst.zero R (fun i : Fin R =>
                Inst.mul (c j) (Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
                  (boolToK K (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j))))) := by
              apply sumFin_congr; intro j; apply sumFin_congr; intro i
              rw [← Inst.mul_assoc, Inst.mul_comm (ofIntK K (lget 0 (lget [] B_rows u.val) i.val)) (c j), Inst.mul_assoc]
          _ = sumFin Inst.add Inst.zero N (fun j : Fin N =>
              Inst.mul (c j) (sumFin Inst.add Inst.zero R (fun i : Fin R =>
                Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
                  (boolToK K (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j))))) := by
              apply sumFin_congr; intro j
              exact (sumK_mul_left (c j) R (fun i : Fin R =>
                Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
                  (boolToK K (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j)))).symm
      have hExpandRHS : Inst.mul (ofIntK K (lget 0 D_list u.val))
          (y ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩) =
          sumFin Inst.add Inst.zero N (fun j : Fin N =>
            Inst.mul (c j) (Inst.mul (ofIntK K (lget 0 D_list u.val))
              (boolToK K (G50 ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩ j)))) := by
        rw [hc ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩, sumK_mul_left]
        apply sumFin_congr
        intro j
        rw [G50_valid.2 j ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩]
        rw [← Inst.mul_assoc, Inst.mul_comm (ofIntK K (lget 0 D_list u.val)) (c j), Inst.mul_assoc]
      rw [hExpandLHS, hExpandRHS]
      apply sumFin_congr
      intro j
      have hInner : sumFin Inst.add Inst.zero R (fun i : Fin R =>
          Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
            (boolToK K (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j))) =
          Inst.mul (ofIntK K (lget 0 D_list u.val))
            (boolToK K (G50 ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩ j)) := by
        have hp : ofIntK K (sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R =>
            lget 0 (lget [] B_rows u.val) i.val *
            boolToInt (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j))) =
            ofIntK K (lget 0 D_list u.val *
            boolToInt (G50 ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩ j)) :=
          congrArg (ofIntK K) (pivot_identity u j)
        rw [ofIntK_sumInt, ofIntK_mul_bool] at hp
        have hcongr : sumFin Inst.add Inst.zero R (fun i : Fin R =>
            ofIntK K (lget 0 (lget [] B_rows u.val) i.val *
              boolToInt (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j))) =
            sumFin Inst.add Inst.zero R (fun i : Fin R =>
              Inst.mul (ofIntK K (lget 0 (lget [] B_rows u.val) i.val))
                (boolToK K (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j))) := by
          apply sumFin_congr; intro i
          exact ofIntK_mul_bool (lget 0 (lget [] B_rows u.val) i.val)
            (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ j)
        rw [hcongr] at hp
        exact hp
      rw [hInner]
    exact ofIntK_inj hK_eq
  have hbnb_sat : ∀ u : Nat, u < S →
      dotListInt (lget [] B_rows u) (finToList R w) = 0 ∨
      dotListInt (lget [] B_rows u) (finToList R w) = lget 0 D_list u := by
    intro u hu
    have hu_eq : lget 0 D_list u * boolToInt (z ⟨u, hu⟩) =
        dotListInt (lget [] B_rows u) (finToList R w) := by
      have h1 : lget 0 D_list (⟨u, hu⟩ : Fin S).val * boolToInt (z ⟨u, hu⟩) =
          sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R =>
            lget 0 (lget [] B_rows (⟨u, hu⟩ : Fin S).val) i.val * boolToInt (w i)) :=
        (hpivot_int ⟨u, hu⟩).symm
      dsimp only at h1
      rw [sumFin_lget_eq_dotListInt R (lget [] B_rows u) w] at h1
      exact h1
    cases hzval : z ⟨u, hu⟩
    · left
      rw [← hu_eq, hzval]
      change lget 0 D_list u * 0 = 0
      omega
    · right
      rw [← hu_eq, hzval]
      change lget 0 D_list u * 1 = lget 0 D_list u
      omega
  have hcases : (∀ k : Nat, lget false (finToList R w) k = false) ∨
      (∃ k : Nat, k < N ∧ ∀ i : Nat, i < R →
        lget false (finToList R w) i = lget false (lget [] A_rows k) i) :=
    checkBnB_sound B_rows D_list A_rows R S N certTree (repNone R) (finToList R w)
      bnb_cert_ok (llen_finToList R w) (llen_repNone R) (agreeList_repNone R (finToList R w)) hbnb_sat
  cases hcases with
  | inl hzero =>
    have hw_false : ∀ i : Fin R, w i = false := by
      intro i
      rw [← lget_finToList R w i.val i.isLt]
      exact hzero i.val
    have hz_false : ∀ u : Fin S, z u = false := by
      intro u
      have hsum0 : sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R =>
          lget 0 (lget [] B_rows u.val) i.val * boolToInt (w i)) = 0 := by
        apply sumInt_all_zero
        intro i
        rw [hw_false i]
        change lget 0 (lget [] B_rows u.val) i.val * 0 = 0
        omega
      have hdu : sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R =>
          lget 0 (lget [] B_rows u.val) i.val * boolToInt (w i)) =
          lget 0 D_list u.val * boolToInt (z u) := hpivot_int u
      rw [hsum0] at hdu
      have hmul : lget 0 D_list u.val * boolToInt (z u) = lget 0 D_list u.val * boolToInt false := by
        change lget 0 D_list u.val * boolToInt (z u) = lget 0 D_list u.val * 0
        omega
      exact int_mul_boolToInt_inj (D_fn_pos u) hmul
    obtain ⟨j, hj⟩ := hnz
    apply hj
    by_cases hjr : j.val < R
    · rw [hyBool j]
      have hwb : yBool j = w ⟨j.val, hjr⟩ := rfl
      rw [hwb, hw_false ⟨j.val, hjr⟩]
      rfl
    · have hju : j.val - R < S := sub_R_lt_S j.isLt hjr
      have hjs : R + (j.val - R) = j.val := add_sub_R_eq hjr
      have hj_eq : j = ⟨R + (j.val - R), add_lt_N_of_lt_S hju⟩ := fin_ext hjs.symm
      rw [hyBool j]
      have hzb : yBool j = z ⟨j.val - R, hju⟩ := congrArg yBool hj_eq
      rw [hzb, hz_false ⟨j.val - R, hju⟩]
      rfl
  | inr hrow =>
    obtain ⟨k, hk, hmatch⟩ := hrow
    let kFin : Fin N := ⟨k, hk⟩
    have hw_eq : ∀ i : Fin R, w i = G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ kFin := by
      intro i
      have hi : i.val < R := i.isLt
      have h1 : w i = lget false (finToList R w) i.val := (lget_finToList R w i.val hi).symm
      have h2 : lget false (finToList R w) i.val = lget false (lget [] A_rows k) i.val := hmatch i.val hi
      have h3 : lget false (lget [] A_rows k) i.val = G50 kFin ⟨i.val, lt_N_of_lt_R hi⟩ := rfl
      have hsym : G50 kFin ⟨i.val, lt_N_of_lt_R hi⟩ = G50 ⟨i.val, lt_N_of_lt_R hi⟩ kFin :=
        G50_valid.2 kFin ⟨i.val, lt_N_of_lt_R hi⟩
      rw [h1, h2, h3, hsym]
    have hz_eq : ∀ u : Fin S, z u = G50 ⟨R + u.val, add_lt_N_of_lt_S u.isLt⟩ kFin := by
      intro u
      have h1 : sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R => lget 0 (lget [] B_rows u.val) i.val * boolToInt (w i)) =
          lget 0 D_list u.val * boolToInt (z u) := hpivot_int u
      have h2 : sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R => lget 0 (lget [] B_rows u.val) i.val * boolToInt (w i)) =
          sumFin (fun a b : Int => a + b) 0 R (fun i : Fin R => lget 0 (lget [] B_rows u.val) i.val *
            boolToInt (G50 ⟨i.val, lt_N_of_lt_R i.isLt⟩ kFin)) := by
        apply sumFin_congr
        intro i
        rw [hw_eq i]
      rw [h2, pivot_identity u kFin] at h1
      exact int_mul_boolToInt_inj (D_fn_pos u) h1.symm
    have hy_row : y = (fun j : Fin N => boolToK K (G50 kFin j)) := by
      funext j
      rw [hyBool j]
      by_cases hjr : j.val < R
      · have hwb : yBool j = w ⟨j.val, hjr⟩ := rfl
        rw [hwb, hw_eq ⟨j.val, hjr⟩]
        have hsym : G50 ⟨j.val, lt_N_of_lt_R hjr⟩ kFin = G50 kFin ⟨j.val, lt_N_of_lt_R hjr⟩ :=
          G50_valid.2 ⟨j.val, lt_N_of_lt_R hjr⟩ kFin
        exact congrArg (boolToK K) (Eq.trans hsym (G50_fin_congr_right kFin ⟨j.val, lt_N_of_lt_R hjr⟩ j rfl))
      · have hju : j.val - R < S := sub_R_lt_S j.isLt hjr
        have hjs : R + (j.val - R) = j.val := add_sub_R_eq hjr
        have hj_eq : j = ⟨R + (j.val - R), add_lt_N_of_lt_S hju⟩ := fin_ext hjs.symm
        have hzb : yBool j = z ⟨j.val - R, hju⟩ := congrArg yBool hj_eq
        rw [hzb, hz_eq ⟨j.val - R, hju⟩]
        have hsym : G50 ⟨R + (j.val - R), add_lt_N_of_lt_S hju⟩ kFin = G50 kFin ⟨R + (j.val - R), add_lt_N_of_lt_S hju⟩ :=
          G50_valid.2 ⟨R + (j.val - R), add_lt_N_of_lt_S hju⟩ kFin
        exact congrArg (boolToK K) (Eq.trans hsym (G50_fin_congr_right kFin ⟨R + (j.val - R), add_lt_N_of_lt_S hju⟩ j hjs))
    exact hnrow kFin hy_row

theorem ack_row_space_counterexample :
    ∃ (n : Nat) (G : AdjMat n),
      ValidSimpleGraph G ∧ HasEdge G ∧
      ∀ (K : Type) [CharZeroCommRing K], ¬ HasExtraBoolRowSpaceVec G K :=
  ⟨N, G50, G50_valid, G50_has_edge, fun K _Inst => G50_no_extra_bool_row_vec K⟩

end FORM20835
