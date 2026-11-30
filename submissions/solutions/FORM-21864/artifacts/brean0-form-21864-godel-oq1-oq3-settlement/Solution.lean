/-!
# Settlement of Open Questions of Benzmüller (arXiv:2609.36279)

Paper: Christoph Benzmüller, "Proofs Without Nominals: Gödel's Ontological Argument,
its Shallow Embedding, and the Open Questions of the Monatshefte Notes",
arXiv:2609.36279 (2026).

This self-contained Lean 4.36.0 file (pure Lean core `Init` only) settles:
1. OQ-1a (`Ax1GenTwoVariant3Th4`): Unconditional hybrid-free proofs in logic K (dropping
   the side condition `someNonGod` and avoiding `OneWorld`) of `G_ex`, `Th3`, `Th5`, `MC`,
   `AllExist`, `Reach_K`, `EssMemI_K`, `UniqueEss1`, `UniqueEss2`, plus `Two_gives_Ax1Gen`.
2. OQ-1b (`Ax1GenTwoVariant3Plain` / Variant 3' under `Ax1GenBoxTwo`): Hybrid-free proofs
   in logic K of `G_ex`, `Th3`, `Th5`, `MC`, `AllExist`, `Reach_K`, `EssMemI_K`,
   `UniqueEss1`, `UniqueEss2`, and `Ax1GenBoxTwo -> Ax1GenTwo -> Ax1Gen`.
3. OQ-1c (`Ax1GenOneVariant3`): Hybrid-free proofs in logic K of `PTop`, `NotPBot`, `Th4`,
   `G_ex`, `Th3`, `Th5`, `MC`, `AllExist`, `Reach_K`, `EssMemI_K`, `UniqueEss1`,
   `UniqueEss2`, `One_gives_S` (`Ax1GenOne -> Ax1Gen`), and `One_gives_Box`.
4. Bonus ancillary targets:
   - `Ax1GenBoxVariant3`: `G_ex`, `MC`, `Ax1GenBox -> Ax1Gen`, `Ax1GenBox -> Ax1GenOne` in K.
   - `Ax1GenOneVariant2`: `Ax1GenOne -> Ax1Gen`, `Ax1GenOne -> Ax1GenBox` in K.
   - `Ax1GenTwoVariant3`: `L_Two` (unconditional) and `Th4_Two_actual`, `G_ex_Two_actual`
     (given world-nonempty actual domain) hybrid-free in K.
   - Possibilist/mixed `Ax1GenTwo -> Ax1Gen` in `Ax1GenTwoVariant2Poss`,
     `Ax1GenTwoVariant2AndersonQuant`, `Ax1GenTwoVariant3PlainPoss`, and
     `Ax1GenTwoVariant3PlainAndersonQuant` hybrid-free in K.
5. OQ-3 (Separating L-general model for Variant 3):
   - Part A: Formalization of `LGeneralModelV3` and `LGeneralModelV3Prime` closed under
     all typed L-terms with parameters, proof that `P_sigma` collapses to `{bot, top}`,
     and proof that `everyWorldAnAtom` holds in every L-general model of Variant 3 + `Ax1Gen`
     and Variant 3' + `Ax1GenTwo`.
   - Part B: Typed deep embedding + 1-world Fraenkel-Mostowski model `M_FM` over
     `D = Option (Nat x Bool)` with computable finite flip supports, verification of all
     Variant 3 + `Ax1Gen` postulates in `M_FM`, standard HOL proof of choice sentence
     `theta_AC`, and proof of `¬ sat_FM theta_AC`.

Scope note: All proofs in Sections 2-5 use pure object-language witnesses
(no nominals, no `OneWorld`, no `R`-access witnesses, no frame conditions: logic K).
-/

set_option autoImplicit false
attribute [instance] Classical.propDecidable

namespace HOML

/-- Signature of the shallow embedding of HOML in HOL (logic K: no frame condition). -/
structure Sig where
  i : Type
  e : Type
  [iNonempty : Nonempty i]
  [eNonempty : Nonempty e]
  R : i → i → Prop
  existsAt : e → i → Prop
  P : (e → i → Prop) → i → Prop

attribute [instance] Sig.iNonempty Sig.eNonempty

abbrev σ (S : Sig) := S.i → Prop
abbrev τ (S : Sig) := S.e → σ S

section Connectives
variable {S : Sig}

@[simp] def Mbot : σ S := fun _ => False
@[simp] def Mtop : σ S := fun _ => True
@[simp] def Mneg (φ : σ S) : σ S := fun w => ¬ φ w
@[simp] def Mand (φ ψ : σ S) : σ S := fun w => φ w ∧ ψ w
@[simp] def Mor (φ ψ : σ S) : σ S := fun w => φ w ∨ ψ w
@[simp] def Mimp (φ ψ : σ S) : σ S := fun w => φ w → ψ w
@[simp] def Mequiv (φ ψ : σ S) : σ S := fun w => φ w ↔ ψ w
@[simp] def Mbox (φ : σ S) : σ S := fun w => ∀ v, S.R w v → φ v
@[simp] def Mdia (φ : σ S) : σ S := fun w => ∃ v, S.R w v ∧ φ v
@[simp] def Mprimeq {α : Type} (x y : α) : σ S := fun _ => x = y
@[simp] def Mprimneg {α : Type} (x y : α) : σ S := fun _ => x ≠ y
@[simp] def Mnegpred (φ : τ S) : τ S := fun x w => ¬ φ x w
@[simp] def Mconpred (φ ψ : τ S) : τ S := fun x w => φ x w ∧ ψ x w
@[simp] def Mexclor (φ ψ : σ S) : σ S := Mand (Mor φ ψ) (Mneg (Mand φ ψ))

@[simp] def Mallposs {α : Type} (Φ : α → σ S) : σ S := fun w => ∀ x, Φ x w
@[simp] def Mexiposs {α : Type} (Φ : α → σ S) : σ S := fun w => ∃ x, Φ x w
@[simp] def Mallact (Φ : S.e → σ S) : σ S := fun w => ∀ x, S.existsAt x w → Φ x w
@[simp] def Mexiact (Φ : S.e → σ S) : σ S := fun w => ∃ x, S.existsAt x w ∧ Φ x w

@[simp] def Mleibeq {α : Type} (x y : α) : σ S := Mallposs (fun (Q : α → σ S) => Mimp (Q x) (Q y))
@[simp] def Mvalid (ψ : σ S) : Prop := ∀ w, ψ w

end Connectives

section SharedDefs
variable (S : Sig)

def G (x : S.e) : σ S := Mallposs (fun (φ : τ S) => Mimp (S.P φ) (φ x))

/-- Variant 3 non-empty actualist property inclusion. -/
@[simp] def PIncV3 (φ ψ : τ S) : σ S :=
  Mbox (Mand (Mprimneg φ (fun _ => Mbot)) (Mallact (fun y => Mimp (φ y) (ψ y))))

/-- Variant 2 / Variant 3' plain actualist property inclusion. -/
@[simp] def PIncPlain (φ ψ : τ S) : σ S :=
  Mbox (Mallact (fun y => Mimp (φ y) (ψ y)))

/-- Possibilist plain property inclusion (Variant 2/3' poss/mixed). -/
@[simp] def PIncPlainPoss (φ ψ : τ S) : σ S :=
  Mbox (Mallposs (fun y => Mimp (φ y) (ψ y)))

/-- Possibilist non-empty property inclusion (Variant 3' poss/mixed essence). -/
@[simp] def PIncV3Poss (φ ψ : τ S) : σ S :=
  Mbox (Mand (Mprimneg φ (fun _ => Mbot)) (Mallposs (fun y => Mimp (φ y) (ψ y))))

def EssV3 (φ : τ S) (x : S.e) : σ S := Mallposs (fun (ψ : τ S) => Mimp (ψ x) (PIncV3 S φ ψ))
def EssV2 (φ : τ S) (x : S.e) : σ S := Mand (φ x) (Mallposs (fun (ψ : τ S) => Mimp (ψ x) (PIncPlain S φ ψ)))
def EssV3Poss (φ : τ S) (x : S.e) : σ S := Mallposs (fun (ψ : τ S) => Mimp (ψ x) (PIncV3Poss S φ ψ))
def EssV2Poss (φ : τ S) (x : S.e) : σ S := Mand (φ x) (Mallposs (fun (ψ : τ S) => Mimp (ψ x) (PIncPlainPoss S φ ψ)))

def E_act (ess : τ S → S.e → σ S) (x : S.e) : σ S :=
  Mallposs (fun (φ : τ S) => Mimp (ess φ x) (Mbox (Mexiact φ)))

def E_poss (ess : τ S → S.e → σ S) (x : S.e) : σ S :=
  Mallposs (fun (φ : τ S) => Mimp (ess φ x) (Mbox (Mexiposs φ)))

@[simp] def PosProps (Φ : τ S → σ S) : σ S := Mallposs (fun φ => Mimp (Φ φ) (S.P φ))
@[simp] def ConjOfPropsFrom (φ : τ S) (Φ : τ S → σ S) : σ S :=
  Mbox (Mallact (fun z => Mequiv (φ z) (Mallposs (fun ψ => Mimp (Φ ψ) (ψ z)))))
@[simp] def ConjOfPropsFromPoss (φ : τ S) (Φ : τ S → σ S) : σ S :=
  Mbox (Mallposs (fun z => Mequiv (φ z) (Mallposs (fun ψ => Mimp (Φ ψ) (ψ z)))))
@[simp] def TwoMembers (Φ : τ S → σ S) : σ S :=
  fun w => ∃ ψ₁ ψ₂, Φ ψ₁ w ∧ Φ ψ₂ w ∧ ψ₁ ≠ ψ₂
@[simp] def NonEmptyS (Φ : τ S → σ S) : σ S :=
  fun w => ∃ ψ, Φ ψ w

end SharedDefs

/-! ## Shared Variant 3 / Variant 3' Core (logic K, hybrid-free) -/

/-- Base postulates of Variant 3 (essence uses `PIncV3`, `Ax4` uses `PIncV3`). -/
structure V3Base where
  S : Sig
  Ax1 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (S.P ψ)) (S.P (Mconpred φ ψ)))
  Ax2a : ∀ φ : τ S, Mvalid (Mexclor (S.P φ) (S.P (Mnegpred φ)))
  Ax2b : ∀ φ : τ S, Mvalid (Mimp (S.P φ) (Mbox (S.P φ)))
  Ax3 : Mvalid (S.P (E_act S (EssV3 S)))
  Ax4 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (PIncV3 S φ ψ)) (S.P ψ))

/-- Base postulates of Variant 3' (essence uses `PIncV3`, `Ax4` uses plain `PIncPlain`). -/
structure V3PlainBase where
  S : Sig
  Ax1 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (S.P ψ)) (S.P (Mconpred φ ψ)))
  Ax2a : ∀ φ : τ S, Mvalid (Mexclor (S.P φ) (S.P (Mnegpred φ)))
  Ax2b : ∀ φ : τ S, Mvalid (Mimp (S.P φ) (Mbox (S.P φ)))
  Ax3 : Mvalid (S.P (E_act S (EssV3 S)))
  Ax4 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (PIncPlain S φ ψ)) (S.P ψ))

def V3PlainBase.toV3Base (B : V3PlainBase) : V3Base where
  S := B.S
  Ax1 := B.Ax1
  Ax2a := B.Ax2a
  Ax2b := B.Ax2b
  Ax3 := B.Ax3
  Ax4 := fun φ ψ w ⟨hp, hi⟩ => B.Ax4 φ ψ w ⟨hp, fun v hv y hy hφ => (hi v hv).2 y hy hφ⟩

section V3Core
variable (B : V3Base)

theorem V3_Ax2a' (φ : τ B.S) : Mvalid (Mequiv (Mneg (B.S.P φ)) (B.S.P (Mnegpred φ))) :=
  fun w => ⟨(B.Ax2a φ w).1.resolve_left, fun hp hq => (B.Ax2a φ w).2 ⟨hq, hp⟩⟩

theorem V3_PosOfGod {x : B.S.e} {ψ : τ B.S} {w : B.S.i}
    (hG : G B.S x w) (h : ψ x w) : B.S.P ψ w :=
  Classical.byContradiction fun hn => hG (Mnegpred ψ) ((V3_Ax2a' B ψ w).1 hn) h

theorem V3_Th1 (x : B.S.e) : Mvalid (Mimp (G B.S x) (EssV3 B.S (G B.S) x)) := by
  intro w hG ψ hψ v hv
  refine ⟨fun heq => ?_, fun y _ hGy => hGy ψ (B.Ax2b ψ w (V3_PosOfGod B hG hψ) v hv)⟩
  exact Eq.mp (congrFun (congrFun heq x) w) hG

theorem V3_Th2 (x : B.S.e) : Mvalid (Mimp (G B.S x) (Mbox (Mexiact (G B.S)))) :=
  fun w hG => hG (E_act B.S (EssV3 B.S)) (B.Ax3 w) (G B.S) (V3_Th1 B x w hG)

theorem V3_Serial (w : B.S.i) : ∃ v, B.S.R w v :=
  Classical.byContradiction fun dead =>
    have all : ∀ ψ : τ B.S, B.S.P ψ w := fun ψ =>
      B.Ax4 (E_act B.S (EssV3 B.S)) ψ w ⟨B.Ax3 w, fun v hv => absurd ⟨v, hv⟩ dead⟩
    (B.Ax2a (fun _ => Mtop) w).2 ⟨all _, all _⟩

/-- Key OQ-1 lemma: In Variant 3 (and Variant 3'), `Th4` alone yields `G_ex`
hybrid-free in logic K without any conjunction postulate or side condition. -/
theorem V3_G_ex_of_Th4 (hTh4 : Mvalid (Mdia (Mexiact (G B.S)))) :
    Mvalid (Mexiact (G B.S)) := fun w =>
  Classical.byContradiction fun hn =>
    let χ : τ B.S := fun _ => Mneg (Mexiact (G B.S))
    let ⟨v, _, x, _, hGx⟩ := hTh4 w
    have hχ_ne : χ ≠ (fun _ : B.S.e => Mbot) := fun h =>
      Eq.mp (congrFun (congrFun h (Classical.ofNonempty : B.S.e)) w) (hn : χ _ w)
    have hess : EssV3 B.S χ x v := fun _ _ u hu =>
      ⟨hχ_ne, fun _ _ hχ => (hχ (V3_Th2 B x v hGx u hu)).elim⟩
    have hEx : E_act B.S (EssV3 B.S) x v := hGx (E_act B.S (EssV3 B.S)) (B.Ax3 v)
    let ⟨u, hu⟩ := V3_Serial B v
    let ⟨_, _, hχu⟩ := hEx χ hess u hu
    hχu (V3_Th2 B x v hGx u hu)

theorem V3_Th5_of_G_ex (hGex : Mvalid (Mexiact (G B.S))) :
    Mvalid (Mbox (Mexiact (G B.S))) := fun _ v _ => hGex v

theorem V3_Th3_of_G_ex (hGex : Mvalid (Mexiact (G B.S))) :
    Mvalid (Mimp (Mdia (Mexiact (G B.S))) (Mbox (Mexiact (G B.S)))) :=
  fun w _ => V3_Th5_of_G_ex B hGex w

theorem V3_MC_of_G_ex (hGex : Mvalid (Mexiact (G B.S))) (φ : σ B.S) :
    Mvalid (Mimp φ (Mbox φ)) := fun w hφ v hv =>
  let ⟨g, _, hGg⟩ := hGex w
  let ⟨z, hz, hGz⟩ := hGex v
  (V3_Th1 B g w hGg (fun _ => φ) hφ v hv).2 z hz hGz

theorem V3_AllExist_of_G_ex (hGex : Mvalid (Mexiact (G B.S))) :
    Mvalid (Mallposs B.S.existsAt) := fun w y =>
  Classical.byContradiction fun ny =>
    let ⟨g, _, hG⟩ := hGex w
    have Eg : E_act B.S (EssV3 B.S) g w := hG (E_act B.S (EssV3 B.S)) (B.Ax3 w)
    let φ : τ B.S := fun z => Mand (Mprimeq z y) (Mneg (Mexiact (Mprimeq z)))
    have hφy : φ y w := ⟨rfl, fun ⟨_, hz, heq⟩ => ny (heq ▸ hz)⟩
    have ess : EssV3 B.S φ g w := fun _ _ _ _ =>
      ⟨fun h => Eq.mp (congrFun (congrFun h y) w) hφy,
       fun z hz ⟨_, hnz⟩ => (hnz ⟨z, hz, (rfl : z = z)⟩).elim⟩
    let ⟨v, hv⟩ := V3_Serial B w
    let ⟨z, hz, _, hnz⟩ := Eg φ ess v hv
    hnz ⟨z, hz, (rfl : z = z)⟩

theorem V3_Reach_of_G_ex (hGex : Mvalid (Mexiact (G B.S)))
    (φ : τ B.S) (w : B.S.i) (hne : φ ≠ (fun _ : B.S.e => Mbot)) :
    ∃ v, B.S.R w v ∧ ∃ y, φ y v :=
  Classical.byContradiction fun hn =>
    have hex : ∃ z t, φ z t := Classical.byContradiction fun h =>
      hne (funext fun z => funext fun t => propext ⟨fun hφ => h ⟨z, t, hφ⟩, False.elim⟩)
    let ⟨z, t, hzt⟩ := hex
    let χ : τ B.S := fun _ => φ z
    let ⟨g, _, hG⟩ := hGex w
    have ess : EssV3 B.S χ g w := fun _ _ v hv =>
      ⟨fun h => Eq.mp (congrFun (congrFun h z) t) hzt,
       fun _ _ hχ => (hn ⟨v, hv, z, hχ⟩).elim⟩
    let ⟨v, hv⟩ := V3_Serial B w
    let ⟨_, _, hχ⟩ := hG (E_act B.S (EssV3 B.S)) (B.Ax3 w) χ ess v hv
    hn ⟨v, hv, z, hχ⟩

theorem V3_EssMemI_of_G_ex (hGex : Mvalid (Mexiact (G B.S)))
    {φ : τ B.S} {x : B.S.e} {w : B.S.i} (h : EssV3 B.S φ x w) : φ x w :=
  Classical.byContradiction fun hn =>
    let ⟨u, hu⟩ := V3_Serial B w
    let ⟨hne, _⟩ := h (Mnegpred φ) hn u hu
    let ⟨v, hv, y, hy⟩ := V3_Reach_of_G_ex B hGex φ w hne
    (h (Mnegpred φ) hn v hv).2 y (V3_AllExist_of_G_ex B hGex v y) hy hy

theorem V3_UniqueEss1_of_G_ex (hGex : Mvalid (Mexiact (G B.S)))
    (φ ψ : τ B.S) (x : B.S.e) :
    Mvalid (Mimp (Mand (EssV3 B.S φ x) (EssV3 B.S ψ x))
      (Mbox (Mallact (fun y => Mequiv (φ y) (ψ y))))) :=
  fun w ⟨hφ, hψ⟩ v hv y hy =>
    have tr : ∀ (φ' ψ' : τ B.S), EssV3 B.S φ' x w → EssV3 B.S ψ' x w → φ' y v → ψ' y v :=
      fun _ ψ' hφ hψ hφy =>
        have hyx : Mleibeq y x v := (hφ (fun z => Mleibeq z x) (fun _ hp => hp) v hv).2 y hy hφy
        have hψx : ψ' x v := V3_MC_of_G_ex B hGex (ψ' x) w (V3_EssMemI_of_G_ex B hGex hψ) v hv
        hyx (fun z => Mimp (ψ' z) (ψ' y)) (fun h => h) hψx
    ⟨tr φ ψ hφ hψ, tr ψ φ hψ hφ⟩

theorem V3_UniqueEss2_of_G_ex (hGex : Mvalid (Mexiact (G B.S)))
    (φ ψ : τ B.S) (x : B.S.e) :
    Mvalid (Mimp (Mand (EssV3 B.S φ x) (EssV3 B.S ψ x)) (Mbox (Mleibeq φ ψ))) :=
  fun w h _ _ _ hQ =>
    have half : ∀ (φ' ψ' : τ B.S), EssV3 B.S φ' x w → EssV3 B.S ψ' x w → ∀ z t, φ' z t → ψ' z t :=
      fun φ' ψ' hφ hψ z t hzt => Classical.byContradiction fun hn =>
        let χ : τ B.S := fun _ => Mand (φ' z) (Mneg (ψ' z))
        have hne : χ ≠ (fun _ : B.S.e => Mbot) := fun e =>
          Eq.mp (congrFun (congrFun e z) t) ⟨hzt, hn⟩
        let ⟨u, hu, _, hφz, hnψz⟩ := V3_Reach_of_G_ex B hGex χ w hne
        hnψz ((V3_UniqueEss1_of_G_ex B hGex φ' ψ' x w ⟨hφ, hψ⟩ u hu z
          (V3_AllExist_of_G_ex B hGex u z)).1 hφz)
    have heq : φ = ψ := funext fun z => funext fun t =>
      propext ⟨half φ ψ h.1 h.2 z t, half ψ φ h.2 h.1 z t⟩
    heq ▸ hQ

theorem V3_NotPBot_of_PTop (hPTop : Mvalid (B.S.P (fun _ : B.S.e => Mtop))) :
    Mvalid (Mneg (B.S.P (fun _ : B.S.e => Mbot))) := fun w hb =>
  have hntop : (Mnegpred (fun _ : B.S.e => Mbot)) = (fun _ : B.S.e => Mtop) := by
    funext _ _; apply propext; simp
  (B.Ax2a (fun _ => Mbot) w).2 ⟨hb, hntop ▸ hPTop w⟩

/-- General hybrid-free upgrade from `Ax1GenTwo` to `Ax1Gen` in Variant 3, given `PTop` and `MC`. -/
theorem V3_Two_gives_Ax1Gen
    (hTwo : ∀ (Φ : τ B.S → σ B.S) (φ : τ B.S),
      Mvalid (Mimp (Mand (TwoMembers B.S Φ) (Mand (PosProps B.S Φ) (ConjOfPropsFrom B.S φ Φ))) (B.S.P φ)))
    (hPTop : Mvalid (B.S.P (fun _ : B.S.e => Mtop)))
    (hMC : ∀ φ : σ B.S, Mvalid (Mimp φ (Mbox φ)))
    (Φ : τ B.S → σ B.S) (φ : τ B.S) :
    Mvalid (Mimp (Mand (PosProps B.S Φ) (ConjOfPropsFrom B.S φ Φ)) (B.S.P φ)) :=
  fun w ⟨hpos, hconj⟩ =>
    Classical.byCases (p := TwoMembers B.S Φ w)
      (fun htwo => hTwo Φ φ w ⟨htwo, hpos, hconj⟩)
      (fun hntwo =>
        Classical.byCases (p := ∃ ψ, Φ ψ w)
          (fun ⟨ψ₀, hψ₀⟩ =>
            have uniq : ∀ ψ, Φ ψ w → ψ = ψ₀ := fun ψ hψ =>
              Classical.byContradiction fun hne => hntwo ⟨ψ, ψ₀, hψ, hψ₀, hne⟩
            have hne : ψ₀ ≠ (fun _ : B.S.e => Mbot) := fun hb =>
              V3_NotPBot_of_PTop B hPTop w (hb ▸ hpos ψ₀ hψ₀)
            have incl : PIncV3 B.S ψ₀ φ w := fun v hv =>
              ⟨hne, fun y hy hψ₀y =>
                (hconj v hv y hy).2 fun ψ hψv =>
                  have hψw : Φ ψ w := Classical.byContradiction fun hnψ =>
                    hMC (Mneg (Φ ψ)) w hnψ v hv hψv
                  (uniq ψ hψw) ▸ hψ₀y⟩
            B.Ax4 ψ₀ φ w ⟨hpos ψ₀ hψ₀, incl⟩)
          (fun hnmem =>
            have top_ne : (fun _ : B.S.e => Mtop) ≠ (fun _ : B.S.e => Mbot) := fun hb =>
              Eq.mp (congrFun (congrFun hb (Classical.ofNonempty : B.S.e)) w) trivial
            have incl : PIncV3 B.S (fun _ => Mtop) φ w := fun v hv =>
              ⟨top_ne, fun y hy _ =>
                (hconj v hv y hy).2 fun ψ hψv =>
                  (hMC (Mneg (Mexiposs Φ)) w hnmem v hv ⟨ψ, hψv⟩).elim⟩
            B.Ax4 (fun _ => Mtop) φ w ⟨hPTop w, incl⟩))

end V3Core

end HOML

/-! ## OQ-1a: `Ax1GenTwoVariant3Th4` (dropping side condition † hybrid-free in K) -/
namespace OQ1a_V3_Two_Th4
open HOML

structure Theory extends V3Base where
  Ax1GenTwo : ∀ (Φ : τ S → σ S) (φ : τ S),
    Mvalid (Mimp (Mand (TwoMembers S Φ) (Mand (PosProps S Φ) (ConjOfPropsFrom S φ Φ))) (S.P φ))
  Th4 : Mvalid (Mdia (Mexiact (G S)))

section
variable (T : Theory)

theorem G_ne : G T.S ≠ (fun _ : T.S.e => Mbot) := fun h =>
  let ⟨v, _, x, _, hG⟩ := T.Th4 (Classical.ofNonempty : T.S.i)
  Eq.mp (congrFun (congrFun h x) v) hG

theorem E_ne : E_act T.S (EssV3 T.S) ≠ (fun _ : T.S.e => Mbot) := fun h =>
  let ⟨v, _, x, _, hG⟩ := T.Th4 (Classical.ofNonempty : T.S.i)
  have hE : E_act T.S (EssV3 T.S) x v := hG (E_act T.S (EssV3 T.S)) (T.Ax3 v)
  Eq.mp (congrFun (congrFun h x) v) hE

theorem PTop : Mvalid (T.S.P (fun _ : T.S.e => Mtop)) := fun w =>
  T.Ax4 (E_act T.S (EssV3 T.S)) (fun _ => Mtop) w ⟨T.Ax3 w, fun _ _ => ⟨E_ne T, fun _ _ _ => trivial⟩⟩

theorem NotPBot : Mvalid (Mneg (T.S.P (fun _ : T.S.e => Mbot))) :=
  V3_NotPBot_of_PTop T.toV3Base (PTop T)

theorem L_Two : Mvalid (T.S.P (G T.S)) := fun w =>
  Classical.byCases (p := ∃ ψ₁ ψ₂ : τ T.S, T.S.P ψ₁ w ∧ T.S.P ψ₂ w ∧ ψ₁ ≠ ψ₂)
    (fun ⟨ψ₁, ψ₂, h1, h2, hne⟩ =>
      T.Ax1GenTwo T.S.P (G T.S) w ⟨⟨ψ₁, ψ₂, h1, h2, hne⟩, ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl⟩⟩)
    (fun hno =>
      have one : ∀ φ : τ T.S, T.S.P φ w → φ = (fun _ => Mtop) := fun φ hφ =>
        Classical.byContradiction fun hne => hno ⟨φ, (fun _ => Mtop), hφ, PTop T w, hne⟩
      have Gw : ∀ x, G T.S x w := fun x φ hφ => by rw [one φ hφ]; trivial
      (T.Ax2a (G T.S) w).1.elim id (fun hnG =>
        have h := congrFun (congrFun (one _ hnG) (Classical.ofNonempty : T.S.e)) w
        absurd (Gw Classical.ofNonempty) (Eq.mpr h trivial)))

theorem Serial (w : T.S.i) : ∃ v, T.S.R w v := V3_Serial T.toV3Base w
theorem G_ex : Mvalid (Mexiact (G T.S)) := V3_G_ex_of_Th4 T.toV3Base T.Th4
theorem Th5 : Mvalid (Mbox (Mexiact (G T.S))) := V3_Th5_of_G_ex T.toV3Base (G_ex T)
theorem Th3 : Mvalid (Mimp (Mdia (Mexiact (G T.S))) (Mbox (Mexiact (G T.S)))) :=
  V3_Th3_of_G_ex T.toV3Base (G_ex T)
theorem MC (φ : σ T.S) : Mvalid (Mimp φ (Mbox φ)) := V3_MC_of_G_ex T.toV3Base (G_ex T) φ
theorem AllExist : Mvalid (Mallposs T.S.existsAt) := V3_AllExist_of_G_ex T.toV3Base (G_ex T)
theorem Reach_K (φ : τ T.S) (w : T.S.i) (hne : φ ≠ (fun _ : T.S.e => Mbot)) :
    ∃ v, T.S.R w v ∧ ∃ y, φ y v := V3_Reach_of_G_ex T.toV3Base (G_ex T) φ w hne
theorem EssMemI_K {φ : τ T.S} {x : T.S.e} {w : T.S.i} (h : EssV3 T.S φ x w) : φ x w :=
  V3_EssMemI_of_G_ex T.toV3Base (G_ex T) h
theorem UniqueEss1 (φ ψ : τ T.S) (x : T.S.e) :
    Mvalid (Mimp (Mand (EssV3 T.S φ x) (EssV3 T.S ψ x))
      (Mbox (Mallact (fun y => Mequiv (φ y) (ψ y))))) :=
  V3_UniqueEss1_of_G_ex T.toV3Base (G_ex T) φ ψ x
theorem UniqueEss2 (φ ψ : τ T.S) (x : T.S.e) :
    Mvalid (Mimp (Mand (EssV3 T.S φ x) (EssV3 T.S ψ x)) (Mbox (Mleibeq φ ψ))) :=
  V3_UniqueEss2_of_G_ex T.toV3Base (G_ex T) φ ψ x
theorem Two_gives_Ax1Gen (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (ConjOfPropsFrom T.S φ Φ)) (T.S.P φ)) :=
  V3_Two_gives_Ax1Gen T.toV3Base T.Ax1GenTwo (PTop T) (MC T) Φ φ

end
end OQ1a_V3_Two_Th4

/-! ## OQ-1b: Variant 3' under `Ax1GenBoxTwo`, hybrid-free in K -/
namespace OQ1b_V3Plain_BoxTwo
open HOML

structure Theory extends V3PlainBase where
  Ax1GenBoxTwo : ∀ (Φ : τ S → σ S) (φ : τ S),
    Mvalid (Mimp (Mand (TwoMembers S Φ) (Mand (PosProps S Φ)
      (Mand (Mbox (PosProps S Φ)) (ConjOfPropsFrom S φ Φ)))) (S.P φ))

section
variable (T : Theory)

theorem PTop : Mvalid (T.S.P (fun _ : T.S.e => Mtop)) := fun w =>
  T.Ax4 (E_act T.S (EssV3 T.S)) (fun _ => Mtop) w ⟨T.Ax3 w, fun _ _ _ _ _ => trivial⟩

theorem NotPBot : Mvalid (Mneg (T.S.P (fun _ : T.S.e => Mbot))) :=
  V3_NotPBot_of_PTop T.toV3Base (PTop T)

theorem L_BoxTwo : Mvalid (T.S.P (G T.S)) := fun w =>
  Classical.byCases (p := ∃ ψ₁ ψ₂ : τ T.S, T.S.P ψ₁ w ∧ T.S.P ψ₂ w ∧ ψ₁ ≠ ψ₂)
    (fun ⟨ψ₁, ψ₂, h1, h2, hne⟩ =>
      T.Ax1GenBoxTwo T.S.P (G T.S) w
        ⟨⟨ψ₁, ψ₂, h1, h2, hne⟩, ⟨fun _ hp => hp, ⟨fun _ _ _ hp => hp, fun _ _ _ _ => Iff.rfl⟩⟩⟩)
    (fun hno =>
      have one : ∀ φ : τ T.S, T.S.P φ w → φ = (fun _ => Mtop) := fun φ hφ =>
        Classical.byContradiction fun hne => hno ⟨φ, (fun _ => Mtop), hφ, PTop T w, hne⟩
      have Gw : ∀ x, G T.S x w := fun x φ hφ => by rw [one φ hφ]; trivial
      (T.Ax2a (G T.S) w).1.elim id (fun hnG =>
        have h := congrFun (congrFun (one _ hnG) (Classical.ofNonempty : T.S.e)) w
        absurd (Gw Classical.ofNonempty) (Eq.mpr h trivial)))

theorem Th4_BoxTwo : Mvalid (Mdia (Mexiact (G T.S))) := fun w =>
  Classical.byContradiction fun hn =>
    (V3_Ax2a' T.toV3Base (G T.S) w).2
      (T.Ax4 (G T.S) (Mnegpred (G T.S)) w ⟨L_BoxTwo T w, fun v hv y hy hg _ => hn ⟨v, hv, y, hy, hg⟩⟩)
      (L_BoxTwo T w)

theorem Serial (w : T.S.i) : ∃ v, T.S.R w v := V3_Serial T.toV3Base w
theorem G_ex : Mvalid (Mexiact (G T.S)) := V3_G_ex_of_Th4 T.toV3Base (Th4_BoxTwo T)
theorem Th5 : Mvalid (Mbox (Mexiact (G T.S))) := V3_Th5_of_G_ex T.toV3Base (G_ex T)
theorem Th3 : Mvalid (Mimp (Mdia (Mexiact (G T.S))) (Mbox (Mexiact (G T.S)))) :=
  V3_Th3_of_G_ex T.toV3Base (G_ex T)
theorem MC (φ : σ T.S) : Mvalid (Mimp φ (Mbox φ)) := V3_MC_of_G_ex T.toV3Base (G_ex T) φ
theorem AllExist : Mvalid (Mallposs T.S.existsAt) := V3_AllExist_of_G_ex T.toV3Base (G_ex T)
theorem Reach_K (φ : τ T.S) (w : T.S.i) (hne : φ ≠ (fun _ : T.S.e => Mbot)) :
    ∃ v, T.S.R w v ∧ ∃ y, φ y v := V3_Reach_of_G_ex T.toV3Base (G_ex T) φ w hne
theorem EssMemI_K {φ : τ T.S} {x : T.S.e} {w : T.S.i} (h : EssV3 T.S φ x w) : φ x w :=
  V3_EssMemI_of_G_ex T.toV3Base (G_ex T) h
theorem UniqueEss1 (φ ψ : τ T.S) (x : T.S.e) :
    Mvalid (Mimp (Mand (EssV3 T.S φ x) (EssV3 T.S ψ x))
      (Mbox (Mallact (fun y => Mequiv (φ y) (ψ y))))) :=
  V3_UniqueEss1_of_G_ex T.toV3Base (G_ex T) φ ψ x
theorem UniqueEss2 (φ ψ : τ T.S) (x : T.S.e) :
    Mvalid (Mimp (Mand (EssV3 T.S φ x) (EssV3 T.S ψ x)) (Mbox (Mleibeq φ ψ))) :=
  V3_UniqueEss2_of_G_ex T.toV3Base (G_ex T) φ ψ x

theorem BoxTwo_gives_Two (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (TwoMembers T.S Φ) (Mand (PosProps T.S Φ) (ConjOfPropsFrom T.S φ Φ))) (T.S.P φ)) :=
  fun w ⟨htwo, hpos, hconj⟩ =>
    T.Ax1GenBoxTwo Φ φ w ⟨htwo, hpos, MC T (PosProps T.S Φ) w hpos, hconj⟩

theorem Two_gives_Ax1Gen (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (ConjOfPropsFrom T.S φ Φ)) (T.S.P φ)) :=
  fun w ⟨hpos, hconj⟩ =>
    Classical.byCases (p := TwoMembers T.S Φ w)
      (fun htwo => BoxTwo_gives_Two T Φ φ w ⟨htwo, hpos, hconj⟩)
      (fun hntwo =>
        Classical.byCases (p := ∃ ψ, Φ ψ w)
          (fun ⟨ψ₀, hψ₀⟩ =>
            have uniq : ∀ ψ, Φ ψ w → ψ = ψ₀ := fun ψ hψ =>
              Classical.byContradiction fun hne => hntwo ⟨ψ, ψ₀, hψ, hψ₀, hne⟩
            have incl : PIncPlain T.S ψ₀ φ w := fun v hv y hy hψ₀y =>
              (hconj v hv y hy).2 fun ψ hψv =>
                have hψw : Φ ψ w := Classical.byContradiction fun hnψ =>
                  MC T (Mneg (Φ ψ)) w hnψ v hv hψv
                (uniq ψ hψw) ▸ hψ₀y
            T.Ax4 ψ₀ φ w ⟨hpos ψ₀ hψ₀, incl⟩)
          (fun hnmem =>
            have incl : PIncPlain T.S (fun _ => Mtop) φ w := fun v hv y hy _ =>
              (hconj v hv y hy).2 fun ψ hψv =>
                (MC T (Mneg (Mexiposs Φ)) w hnmem v hv ⟨ψ, hψv⟩).elim
            T.Ax4 (fun _ => Mtop) φ w ⟨PTop T w, incl⟩))

theorem BoxTwo_gives_Ax1Gen (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (ConjOfPropsFrom T.S φ Φ)) (T.S.P φ)) :=
  Two_gives_Ax1Gen T Φ φ

end
end OQ1b_V3Plain_BoxTwo

/-! ## OQ-1c: `Ax1GenOneVariant3` (all results hybrid-free in K) -/
namespace OQ1c_V3_One
open HOML

structure Theory extends V3Base where
  Ax1GenOne : ∀ (Φ : τ S → σ S) (φ : τ S),
    Mvalid (Mimp (Mand (NonEmptyS S Φ) (Mand (PosProps S Φ) (ConjOfPropsFrom S φ Φ))) (S.P φ))

section
variable (T : Theory)

theorem L_One : Mvalid (T.S.P (G T.S)) := fun w =>
  T.Ax1GenOne T.S.P (G T.S) w ⟨⟨E_act T.S (EssV3 T.S), T.Ax3 w⟩, ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl⟩⟩

theorem Serial (w : T.S.i) : ∃ v, T.S.R w v := V3_Serial T.toV3Base w

/-- If `⊥` is positive at `w`, every individual is actual everywhere (hybrid-free, object-language witness). -/
theorem AllActual_of_PBot {w : T.S.i} (pb : T.S.P (fun _ : T.S.e => Mbot) w) :
    ∀ (z : T.S.e) (u : T.S.i), T.S.existsAt z u :=
  Classical.byContradiction fun h =>
    let ν : τ T.S := fun z => Mneg (Mexiact (Mprimeq z))
    have Pν : T.S.P ν w := T.Ax1GenOne (fun ψ' _ => ψ' = (fun _ : T.S.e => Mbot)) ν w
      ⟨⟨_, rfl⟩, ⟨fun _ hψ => hψ ▸ pb,
        fun _ _ z hz => ⟨fun hν => (hν ⟨z, hz, rfl⟩).elim, fun all _ => all (fun _ => Mbot) rfl⟩⟩⟩
    have ne : ν ≠ (fun _ => Mbot) := fun e => h fun z u =>
      Classical.byContradiction fun hn =>
        Eq.mp (congrFun (congrFun e z) u) (fun ⟨_, hz, heq⟩ => hn (heq ▸ hz))
    have all : ∀ ψ : τ T.S, T.S.P ψ w := fun ψ =>
      T.Ax4 ν ψ w ⟨Pν, fun _ _ => ⟨ne, fun _ hy hν => (hν ⟨_, hy, rfl⟩).elim⟩⟩
    (T.Ax2a (fun _ => Mtop) w).2 ⟨all _, all _⟩

/-- If `⊥` is positive at `w`, every property is globally `⊤` or `⊥` (no `OneWorld`). -/
theorem OnlyTop_of_PBot {w : T.S.i} (pb : T.S.P (fun _ : T.S.e => Mbot) w) (φ : τ T.S) :
    φ = (fun _ : T.S.e => Mtop) ∨ φ = (fun _ : T.S.e => Mbot) :=
  have ntop : ¬ T.S.P (fun _ : T.S.e => Mtop) w := fun pt =>
    have hntop : (Mnegpred (fun _ : T.S.e => Mbot)) = (fun _ : T.S.e => Mtop) := by
      funext _ _; apply propext; simp
    (T.Ax2a (fun _ => Mbot) w).2 ⟨pb, hntop ▸ pt⟩
  have pbot : ∀ ψ : τ T.S, T.S.P ψ w → ψ = (fun _ : T.S.e => Mbot) := fun ψ hψ =>
    Classical.byContradiction fun hne =>
      ntop (T.Ax4 ψ (fun _ => Mtop) w ⟨hψ, fun _ _ => ⟨hne, fun _ _ _ => trivial⟩⟩)
  (T.Ax2a φ w).1.elim
    (fun hp => Or.inr (pbot φ hp))
    (fun hnp =>
      have hnbot : Mnegpred φ = (fun _ : T.S.e => Mbot) := pbot _ hnp
      Or.inl (funext fun x => funext fun u => propext ⟨fun _ => trivial, fun _ =>
        Classical.byContradiction fun hn => Eq.mp (congrFun (congrFun hnbot x) u) hn⟩))

theorem NotPBot : Mvalid (Mneg (T.S.P (fun _ : T.S.e => Mbot))) := fun w pb =>
  have act := AllActual_of_PBot T pb
  have Ebot : E_act T.S (EssV3 T.S) = (fun _ : T.S.e => Mbot) :=
    (OnlyTop_of_PBot T pb (E_act T.S (EssV3 T.S))).resolve_left fun etop =>
      have ntop : ¬ T.S.P (fun _ : T.S.e => Mtop) w := fun pt =>
        have hntop : (Mnegpred (fun _ : T.S.e => Mbot)) = (fun _ : T.S.e => Mtop) := by
          funext _ _; apply propext; simp
        (T.Ax2a (fun _ => Mbot) w).2 ⟨pb, hntop ▸ pt⟩
      ntop (etop ▸ T.Ax3 w)
  have Ex : E_act T.S (EssV3 T.S) (Classical.ofNonempty : T.S.e) w := by
    intro φ hess u hu
    have hne : φ ≠ (fun _ : T.S.e => Mbot) := (hess (fun _ => Mtop) trivial u hu).1
    have φtop : φ = (fun _ : T.S.e => Mtop) := (OnlyTop_of_PBot T pb φ).resolve_right hne
    refine ⟨Classical.ofNonempty, act _ u, ?_⟩
    rw [φtop]; trivial
  Eq.mp (congrFun (congrFun Ebot (Classical.ofNonempty : T.S.e)) w) Ex

theorem PTop : Mvalid (T.S.P (fun _ : T.S.e => Mtop)) := fun w =>
  have hntop : (Mnegpred (fun _ : T.S.e => Mbot)) = (fun _ : T.S.e => Mtop) := by
    funext _ _; apply propext; simp
  hntop ▸ (T.Ax2a (fun _ => Mbot) w).1.resolve_left (NotPBot T w)

theorem G_ne : G T.S ≠ (fun _ : T.S.e => Mbot) := fun h =>
  NotPBot T (Classical.ofNonempty : T.S.i) (h ▸ L_One T (Classical.ofNonempty : T.S.i))

theorem Th4 : Mvalid (Mdia (Mexiact (G T.S))) := fun w =>
  Classical.byContradiction fun hn =>
    (V3_Ax2a' T.toV3Base (G T.S) w).2
      (T.Ax4 (G T.S) (Mnegpred (G T.S)) w
        ⟨L_One T w, fun v hv => ⟨G_ne T, fun y hy hg _ => hn ⟨v, hv, y, hy, hg⟩⟩⟩)
      (L_One T w)

theorem G_ex : Mvalid (Mexiact (G T.S)) := V3_G_ex_of_Th4 T.toV3Base (Th4 T)
theorem Th5 : Mvalid (Mbox (Mexiact (G T.S))) := V3_Th5_of_G_ex T.toV3Base (G_ex T)
theorem Th3 : Mvalid (Mimp (Mdia (Mexiact (G T.S))) (Mbox (Mexiact (G T.S)))) :=
  V3_Th3_of_G_ex T.toV3Base (G_ex T)
theorem MC (φ : σ T.S) : Mvalid (Mimp φ (Mbox φ)) := V3_MC_of_G_ex T.toV3Base (G_ex T) φ
theorem AllExist : Mvalid (Mallposs T.S.existsAt) := V3_AllExist_of_G_ex T.toV3Base (G_ex T)
theorem Reach_K (φ : τ T.S) (w : T.S.i) (hne : φ ≠ (fun _ : T.S.e => Mbot)) :
    ∃ v, T.S.R w v ∧ ∃ y, φ y v := V3_Reach_of_G_ex T.toV3Base (G_ex T) φ w hne
theorem EssMemI_K {φ : τ T.S} {x : T.S.e} {w : T.S.i} (h : EssV3 T.S φ x w) : φ x w :=
  V3_EssMemI_of_G_ex T.toV3Base (G_ex T) h
theorem UniqueEss1 (φ ψ : τ T.S) (x : T.S.e) :
    Mvalid (Mimp (Mand (EssV3 T.S φ x) (EssV3 T.S ψ x))
      (Mbox (Mallact (fun y => Mequiv (φ y) (ψ y))))) :=
  V3_UniqueEss1_of_G_ex T.toV3Base (G_ex T) φ ψ x
theorem UniqueEss2 (φ ψ : τ T.S) (x : T.S.e) :
    Mvalid (Mimp (Mand (EssV3 T.S φ x) (EssV3 T.S ψ x)) (Mbox (Mleibeq φ ψ))) :=
  V3_UniqueEss2_of_G_ex T.toV3Base (G_ex T) φ ψ x

theorem One_gives_S (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (ConjOfPropsFrom T.S φ Φ)) (T.S.P φ)) :=
  fun w ⟨hpos, hconj⟩ =>
    Classical.byCases (p := ∃ ψ, Φ ψ w)
      (fun hex => T.Ax1GenOne Φ φ w ⟨hex, hpos, hconj⟩)
      (fun hnmem =>
        have top_ne : (fun _ : T.S.e => Mtop) ≠ (fun _ : T.S.e => Mbot) := fun hb =>
          Eq.mp (congrFun (congrFun hb (Classical.ofNonempty : T.S.e)) w) trivial
        have incl : PIncV3 T.S (fun _ => Mtop) φ w := fun v hv =>
          ⟨top_ne, fun y hy _ =>
            (hconj v hv y hy).2 fun ψ hψv =>
              (MC T (Mneg (Mexiposs Φ)) w hnmem v hv ⟨ψ, hψv⟩).elim⟩
        T.Ax4 (fun _ => Mtop) φ w ⟨PTop T w, incl⟩)

theorem One_gives_Box (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (Mand (Mbox (PosProps T.S Φ)) (ConjOfPropsFrom T.S φ Φ))) (T.S.P φ)) :=
  fun w ⟨hpos, _, hconj⟩ => One_gives_S T Φ φ w ⟨hpos, hconj⟩

end
end OQ1c_V3_One

/-! ## Bonus Ancillary Targets (all hybrid-free in K) -/
namespace Bonus
open HOML

/-! ### 4a. `Ax1GenBoxVariant3`: `G_ex`, `MC`, `Ax1GenBox -> Ax1Gen`, `Ax1GenBox -> Ax1GenOne` -/
namespace V3_Box

structure Theory extends V3Base where
  Ax1GenBox : ∀ (Φ : τ S → σ S) (φ : τ S),
    Mvalid (Mimp (Mand (PosProps S Φ) (Mand (Mbox (PosProps S Φ)) (ConjOfPropsFrom S φ Φ))) (S.P φ))

section
variable (T : Theory)

theorem L : Mvalid (T.S.P (G T.S)) := fun w =>
  T.Ax1GenBox T.S.P (G T.S) w ⟨fun _ h => h, ⟨fun _ _ _ h => h, fun _ _ _ _ => Iff.rfl⟩⟩

theorem PTop : Mvalid (T.S.P (fun _ : T.S.e => Mtop)) := fun w =>
  T.Ax1GenBox (fun _ => Mbot) (fun _ => Mtop) w
    ⟨fun _ h => h.elim, ⟨fun _ _ _ h => h.elim, fun _ _ _ _ => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩⟩

theorem NotPBot : Mvalid (Mneg (T.S.P (fun _ : T.S.e => Mbot))) :=
  V3_NotPBot_of_PTop T.toV3Base (PTop T)

theorem Th4 : Mvalid (Mdia (Mexiact (G T.S))) := fun w =>
  Classical.byContradiction fun hn =>
    have hbot : T.S.P (fun _ : T.S.e => Mbot) w :=
      T.Ax1GenBox (fun ψ => Mprimeq ψ (G T.S)) (fun _ => Mbot) w
        ⟨fun _ hψ => by subst hψ; exact L T w,
         ⟨fun v _ _ hψ => by subst hψ; exact L T v,
          fun v hv z hz => ⟨False.elim, fun h => hn ⟨v, hv, z, hz, h (G T.S) rfl⟩⟩⟩⟩
    NotPBot T w hbot

theorem Serial (w : T.S.i) : ∃ v, T.S.R w v := V3_Serial T.toV3Base w
theorem G_ex : Mvalid (Mexiact (G T.S)) := V3_G_ex_of_Th4 T.toV3Base (Th4 T)
theorem Th5 : Mvalid (Mbox (Mexiact (G T.S))) := V3_Th5_of_G_ex T.toV3Base (G_ex T)
theorem Th3 : Mvalid (Mimp (Mdia (Mexiact (G T.S))) (Mbox (Mexiact (G T.S)))) :=
  V3_Th3_of_G_ex T.toV3Base (G_ex T)
theorem MC (φ : σ T.S) : Mvalid (Mimp φ (Mbox φ)) := V3_MC_of_G_ex T.toV3Base (G_ex T) φ
theorem AllExist : Mvalid (Mallposs T.S.existsAt) := V3_AllExist_of_G_ex T.toV3Base (G_ex T)
theorem Reach_K (φ : τ T.S) (w : T.S.i) (hne : φ ≠ (fun _ : T.S.e => Mbot)) :
    ∃ v, T.S.R w v ∧ ∃ y, φ y v := V3_Reach_of_G_ex T.toV3Base (G_ex T) φ w hne
theorem EssMemI_K {φ : τ T.S} {x : T.S.e} {w : T.S.i} (h : EssV3 T.S φ x w) : φ x w :=
  V3_EssMemI_of_G_ex T.toV3Base (G_ex T) h
theorem UniqueEss1 (φ ψ : τ T.S) (x : T.S.e) :
    Mvalid (Mimp (Mand (EssV3 T.S φ x) (EssV3 T.S ψ x))
      (Mbox (Mallact (fun y => Mequiv (φ y) (ψ y))))) :=
  V3_UniqueEss1_of_G_ex T.toV3Base (G_ex T) φ ψ x
theorem UniqueEss2 (φ ψ : τ T.S) (x : T.S.e) :
    Mvalid (Mimp (Mand (EssV3 T.S φ x) (EssV3 T.S ψ x)) (Mbox (Mleibeq φ ψ))) :=
  V3_UniqueEss2_of_G_ex T.toV3Base (G_ex T) φ ψ x

theorem Box_gives_Ax1Gen (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (ConjOfPropsFrom T.S φ Φ)) (T.S.P φ)) :=
  fun w ⟨hpos, hconj⟩ =>
    T.Ax1GenBox Φ φ w ⟨hpos, MC T (PosProps T.S Φ) w hpos, hconj⟩

theorem Box_gives_One (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (NonEmptyS T.S Φ) (Mand (PosProps T.S Φ) (ConjOfPropsFrom T.S φ Φ))) (T.S.P φ)) :=
  fun w ⟨_, hpos, hconj⟩ => Box_gives_Ax1Gen T Φ φ w ⟨hpos, hconj⟩

end
end V3_Box

/-! ### 4b. `Ax1GenOneVariant2`: `Ax1GenOne -> Ax1Gen` and `-> Ax1GenBox` in K -/
namespace V2_One

structure Theory where
  S : Sig
  Ax1 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (S.P ψ)) (S.P (Mconpred φ ψ)))
  Ax2a : ∀ φ : τ S, Mvalid (Mexclor (S.P φ) (S.P (Mnegpred φ)))
  Ax2b : ∀ φ : τ S, Mvalid (Mimp (S.P φ) (Mbox (S.P φ)))
  Ax3 : Mvalid (S.P (E_act S (EssV2 S)))
  Ax4 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (PIncPlain S φ ψ)) (S.P ψ))
  Ax1GenOne : ∀ (Φ : τ S → σ S) (φ : τ S),
    Mvalid (Mimp (Mand (NonEmptyS S Φ) (Mand (PosProps S Φ) (ConjOfPropsFrom S φ Φ))) (S.P φ))

section
variable (T : Theory)

theorem Ax2a' (φ : τ T.S) : Mvalid (Mequiv (Mneg (T.S.P φ)) (T.S.P (Mnegpred φ))) :=
  fun w => ⟨(T.Ax2a φ w).1.resolve_left, fun hp hq => (T.Ax2a φ w).2 ⟨hq, hp⟩⟩

theorem PosOfGod {x : T.S.e} {ψ : τ T.S} {w : T.S.i} (hG : G T.S x w) (h : ψ x w) : T.S.P ψ w :=
  Classical.byContradiction fun hn => hG (Mnegpred ψ) ((Ax2a' T ψ w).1 hn) h

theorem Th1 (x : T.S.e) : Mvalid (Mimp (G T.S x) (EssV2 T.S (G T.S) x)) := fun w hG =>
  ⟨hG, fun ψ hψ v hv _ _ hGy => hGy ψ (T.Ax2b ψ w (PosOfGod T hG hψ) v hv)⟩

theorem L_One : Mvalid (T.S.P (G T.S)) := fun w =>
  T.Ax1GenOne T.S.P (G T.S) w ⟨⟨E_act T.S (EssV2 T.S), T.Ax3 w⟩, ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl⟩⟩

theorem PTop_One : Mvalid (T.S.P (fun _ : T.S.e => Mtop)) := fun w =>
  T.Ax4 (E_act T.S (EssV2 T.S)) (fun _ => Mtop) w ⟨T.Ax3 w, fun _ _ _ _ _ => trivial⟩

theorem G_ex_One : Mvalid (Mexiact (G T.S)) := fun w => Classical.byContradiction fun hN =>
  let χ : τ T.S := fun _ => Mneg (Mexiact (G T.S))
  let Φ : τ T.S → σ T.S := fun ψ =>
    Mor (Mprimeq ψ (fun _ : T.S.e => Mtop))
        (Mand (Mexiact (G T.S)) (Mor (T.S.P ψ) (Mbox (Mallposs (fun z => Mequiv (ψ z) (Mneg (G T.S z)))))))
  have ne : NonEmptyS T.S Φ w := ⟨fun _ => Mtop, Or.inl rfl⟩
  have pos : PosProps T.S Φ w := fun ψ hψ =>
    hψ.elim (fun h => by subst h; exact PTop_One T w) (fun h => (hN h.1).elim)
  have conj : ConjOfPropsFrom T.S χ Φ w := fun v _ z _ =>
    ⟨fun hχ ψ hψ => hψ.elim (fun h => by subst h; trivial) (fun h => (hχ h.1).elim),
     fun all ex =>
       have g : G T.S z v := all (G T.S) (Or.inr ⟨ex, Or.inl (L_One T v)⟩)
       have ng : Mnegpred (G T.S) z v := all (Mnegpred (G T.S)) (Or.inr ⟨ex, Or.inr (fun _ _ _ => Iff.rfl)⟩)
       ng g⟩
  have Pχ : T.S.P χ w := T.Ax1GenOne Φ χ w ⟨ne, pos, conj⟩
  have incl : PIncPlain T.S χ (Mnegpred (G T.S)) w := fun _ _ y hy hχ hG => hχ ⟨y, hy, hG⟩
  (T.Ax2a (G T.S) w).2 ⟨L_One T w, T.Ax4 χ (Mnegpred (G T.S)) w ⟨Pχ, incl⟩⟩

theorem MC_One (φ : σ T.S) : Mvalid (Mimp φ (Mbox φ)) := fun w hφ v hv =>
  let ⟨g, _, hGg⟩ := G_ex_One T w
  let ⟨z, hz, hGz⟩ := G_ex_One T v
  (Th1 T g w hGg).2 (fun _ => φ) hφ v hv z hz hGz

theorem One_gives_S (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (ConjOfPropsFrom T.S φ Φ)) (T.S.P φ)) :=
  fun w ⟨hpos, hconj⟩ =>
    Classical.byCases (p := ∃ ψ, Φ ψ w)
      (fun hex => T.Ax1GenOne Φ φ w ⟨hex, hpos, hconj⟩)
      (fun hnmem =>
        have incl : PIncPlain T.S (fun _ => Mtop) φ w := fun v hv y hy _ =>
          (hconj v hv y hy).2 fun ψ hψv =>
            (MC_One T (Mneg (Mexiposs Φ)) w hnmem v hv ⟨ψ, hψv⟩).elim
        T.Ax4 (fun _ => Mtop) φ w ⟨PTop_One T w, incl⟩)

theorem One_gives_Box (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (Mand (Mbox (PosProps T.S Φ)) (ConjOfPropsFrom T.S φ Φ))) (T.S.P φ)) :=
  fun w ⟨hpos, _, hconj⟩ => One_gives_S T Φ φ w ⟨hpos, hconj⟩

end
end V2_One

/-! ### 4c. `Ax1GenTwoVariant3`: `L_Two` (unconditional) & `Th4_Two_actual` (under `ae`), hybrid-free in K -/
namespace V3_Two

structure Theory extends V3Base where
  Ax1GenTwo : ∀ (Φ : τ S → σ S) (φ : τ S),
    Mvalid (Mimp (Mand (TwoMembers S Φ) (Mand (PosProps S Φ) (ConjOfPropsFrom S φ Φ))) (S.P φ))

section
variable (T : Theory)

private theorem pbot_dichotomy {w : T.S.i} (hb : T.S.P (fun _ : T.S.e => Mbot) w) (φ : τ T.S) :
    φ = (fun _ : T.S.e => Mtop) ∨ φ = (fun _ : T.S.e => Mbot) :=
  have ntop : ¬ T.S.P (fun _ : T.S.e => Mtop) w := fun pt =>
    have hntop : (Mnegpred (fun _ : T.S.e => Mbot)) = (fun _ : T.S.e => Mtop) := by
      funext _ _; apply propext; simp
    (T.Ax2a (fun _ => Mbot) w).2 ⟨hb, hntop ▸ pt⟩
  have allbot : ∀ ψ : τ T.S, T.S.P ψ w → ψ = (fun _ : T.S.e => Mbot) := fun ψ hψ =>
    Classical.byContradiction fun hne =>
      ntop (T.Ax4 ψ (fun _ => Mtop) w ⟨hψ, fun _ _ => ⟨hne, fun _ _ _ => trivial⟩⟩)
  (T.Ax2a φ w).1.elim
    (fun hp => Or.inr (allbot φ hp))
    (fun hnp =>
      have hnbot : Mnegpred φ = (fun _ : T.S.e => Mbot) := allbot _ hnp
      Or.inl (funext fun x => funext fun u => propext ⟨fun _ => trivial, fun _ =>
        Classical.byContradiction fun hn => Eq.mp (congrFun (congrFun hnbot x) u) hn⟩))

/-- `L_Two` holds unconditionally in Variant 3 + `Ax1GenTwo`, hybrid-free in logic K. -/
theorem L_Two : Mvalid (T.S.P (G T.S)) := fun w =>
  if hb : T.S.P (fun _ : T.S.e => Mbot) w then
    have Gbot : G T.S = (fun _ : T.S.e => Mbot) :=
      (pbot_dichotomy T hb (G T.S)).resolve_left fun htop =>
        have hg : G T.S (Classical.ofNonempty : T.S.e) w := by rw [htop]; trivial
        hg (fun _ => Mbot) hb
    Gbot ▸ hb
  else
    have top : T.S.P (fun _ : T.S.e => Mtop) w :=
      have hntop : (Mnegpred (fun _ : T.S.e => Mbot)) = (fun _ : T.S.e => Mtop) := by
        funext _ _; apply propext; simp
      hntop ▸ (T.Ax2a (fun _ => Mbot) w).1.resolve_left hb
    Classical.byCases (p := ∃ ψ₁ ψ₂ : τ T.S, T.S.P ψ₁ w ∧ T.S.P ψ₂ w ∧ ψ₁ ≠ ψ₂)
      (fun ⟨ψ₁, ψ₂, h1, h2, hne⟩ =>
        T.Ax1GenTwo T.S.P (G T.S) w ⟨⟨ψ₁, ψ₂, h1, h2, hne⟩, ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl⟩⟩)
      (fun hno =>
        have one : ∀ φ : τ T.S, T.S.P φ w → φ = (fun _ => Mtop) := fun φ hφ =>
          Classical.byContradiction fun hne => hno ⟨φ, (fun _ => Mtop), hφ, top, hne⟩
        have Gw : ∀ x, G T.S x w := fun x φ hφ => by rw [one φ hφ]; trivial
        (T.Ax2a (G T.S) w).1.elim id (fun hnG =>
          have h := congrFun (congrFun (one _ hnG) (Classical.ofNonempty : T.S.e)) w
          absurd (Gw Classical.ofNonempty) (Eq.mpr h trivial)))

theorem Serial (w : T.S.i) : ∃ v, T.S.R w v := V3_Serial T.toV3Base w

section Actual

theorem NotPBot_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w) :
    Mvalid (Mneg (T.S.P (fun _ : T.S.e => Mbot))) := fun w hb =>
  have Ebot : E_act T.S (EssV3 T.S) = (fun _ : T.S.e => Mbot) :=
    (pbot_dichotomy T hb (E_act T.S (EssV3 T.S))).resolve_left fun etop =>
      have ntop : ¬ T.S.P (fun _ : T.S.e => Mtop) w := fun pt =>
        have hntop : (Mnegpred (fun _ : T.S.e => Mbot)) = (fun _ : T.S.e => Mtop) := by
          funext _ _; apply propext; simp
        (T.Ax2a (fun _ => Mbot) w).2 ⟨hb, hntop ▸ pt⟩
      ntop (etop ▸ T.Ax3 w)
  let ⟨a, _⟩ := ae w
  have Ea : E_act T.S (EssV3 T.S) a w := fun φ hess u hu =>
    have hne : φ ≠ (fun _ : T.S.e => Mbot) := (hess (fun _ => Mtop) trivial u hu).1
    have φtop : φ = (fun _ : T.S.e => Mtop) := (pbot_dichotomy T hb φ).resolve_right hne
    let ⟨z, hz⟩ := ae u
    ⟨z, hz, by rw [φtop]; trivial⟩
  Eq.mp (congrFun (congrFun Ebot a) w) Ea

theorem PTop_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w) :
    Mvalid (T.S.P (fun _ : T.S.e => Mtop)) := fun w =>
  have hntop : (Mnegpred (fun _ : T.S.e => Mbot)) = (fun _ : T.S.e => Mtop) := by
    funext _ _; apply propext; simp
  hntop ▸ (T.Ax2a (fun _ => Mbot) w).1.resolve_left (NotPBot_actual T ae w)

theorem G_ne_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w) :
    G T.S ≠ (fun _ : T.S.e => Mbot) := fun h =>
  NotPBot_actual T ae (Classical.ofNonempty : T.S.i) (h ▸ L_Two T (Classical.ofNonempty : T.S.i))

theorem Th4_Two_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w) :
    Mvalid (Mdia (Mexiact (G T.S))) := fun w =>
  Classical.byContradiction fun hn =>
    (V3_Ax2a' T.toV3Base (G T.S) w).2
      (T.Ax4 (G T.S) (Mnegpred (G T.S)) w
        ⟨L_Two T w, fun v hv => ⟨G_ne_actual T ae, fun y hy hg _ => hn ⟨v, hv, y, hy, hg⟩⟩⟩)
      (L_Two T w)

theorem G_ex_Two_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w) :
    Mvalid (Mexiact (G T.S)) :=
  V3_G_ex_of_Th4 T.toV3Base (Th4_Two_actual T ae)

theorem MC_Two_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w) (φ : σ T.S) :
    Mvalid (Mimp φ (Mbox φ)) :=
  V3_MC_of_G_ex T.toV3Base (G_ex_Two_actual T ae) φ

theorem Two_gives_Ax1Gen_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w)
    (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (ConjOfPropsFrom T.S φ Φ)) (T.S.P φ)) :=
  V3_Two_gives_Ax1Gen T.toV3Base T.Ax1GenTwo (PTop_actual T ae) (MC_Two_actual T ae) Φ φ

theorem Th5_Two_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w) :
    Mvalid (Mbox (Mexiact (G T.S))) :=
  V3_Th5_of_G_ex T.toV3Base (G_ex_Two_actual T ae)

theorem Th3_Two_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w) :
    Mvalid (Mimp (Mdia (Mexiact (G T.S))) (Mbox (Mexiact (G T.S)))) :=
  V3_Th3_of_G_ex T.toV3Base (G_ex_Two_actual T ae)

theorem AllExist_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w) :
    Mvalid (Mallposs T.S.existsAt) :=
  V3_AllExist_of_G_ex T.toV3Base (G_ex_Two_actual T ae)

theorem Reach_K_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w)
    (φ : τ T.S) (w : T.S.i) (hne : φ ≠ (fun _ : T.S.e => Mbot)) :
    ∃ v, T.S.R w v ∧ ∃ y, φ y v :=
  V3_Reach_of_G_ex T.toV3Base (G_ex_Two_actual T ae) φ w hne

theorem EssMemI_K_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w)
    {φ : τ T.S} {x : T.S.e} {w : T.S.i} (h : EssV3 T.S φ x w) : φ x w :=
  V3_EssMemI_of_G_ex T.toV3Base (G_ex_Two_actual T ae) h

theorem UniqueEss1_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w)
    (φ ψ : τ T.S) (x : T.S.e) :
    Mvalid (Mimp (Mand (EssV3 T.S φ x) (EssV3 T.S ψ x))
      (Mbox (Mallact (fun y => Mequiv (φ y) (ψ y))))) :=
  V3_UniqueEss1_of_G_ex T.toV3Base (G_ex_Two_actual T ae) φ ψ x

theorem UniqueEss2_actual (ae : ∀ w : T.S.i, ∃ x : T.S.e, T.S.existsAt x w)
    (φ ψ : τ T.S) (x : T.S.e) :
    Mvalid (Mimp (Mand (EssV3 T.S φ x) (EssV3 T.S ψ x)) (Mbox (Mleibeq φ ψ))) :=
  V3_UniqueEss2_of_G_ex T.toV3Base (G_ex_Two_actual T ae) φ ψ x

end Actual
end
end V3_Two

/-! ### 4d. Four Possibilist & Mixed `Ax1GenTwo -> Ax1Gen` targets, hybrid-free in K -/

namespace V2Poss_Two
structure Theory where
  S : Sig
  Ax1 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (S.P ψ)) (S.P (Mconpred φ ψ)))
  Ax2a : ∀ φ : τ S, Mvalid (Mexclor (S.P φ) (S.P (Mnegpred φ)))
  Ax2b : ∀ φ : τ S, Mvalid (Mimp (S.P φ) (Mbox (S.P φ)))
  Ax3 : Mvalid (S.P (E_poss S (EssV2Poss S)))
  Ax4 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (PIncPlainPoss S φ ψ)) (S.P ψ))
  Ax1GenTwo : ∀ (Φ : τ S → σ S) (φ : τ S),
    Mvalid (Mimp (Mand (TwoMembers S Φ) (Mand (PosProps S Φ) (ConjOfPropsFromPoss S φ Φ))) (S.P φ))

section
variable (T : Theory)
theorem Ax2a' (φ : τ T.S) : Mvalid (Mequiv (Mneg (T.S.P φ)) (T.S.P (Mnegpred φ))) :=
  fun w => ⟨(T.Ax2a φ w).1.resolve_left, fun hp hq => (T.Ax2a φ w).2 ⟨hq, hp⟩⟩
theorem PosOfGod {x : T.S.e} {ψ : τ T.S} {w : T.S.i} (hG : G T.S x w) (h : ψ x w) : T.S.P ψ w :=
  Classical.byContradiction fun hn => hG (Mnegpred ψ) ((Ax2a' T ψ w).1 hn) h
theorem Th1 (x : T.S.e) : Mvalid (Mimp (G T.S x) (EssV2Poss T.S (G T.S) x)) := fun w hG =>
  ⟨hG, fun ψ hψ v hv _ hGy => hGy ψ (T.Ax2b ψ w (PosOfGod T hG hψ) v hv)⟩
theorem PTop_Two : Mvalid (T.S.P (fun _ : T.S.e => Mtop)) := fun w =>
  T.Ax4 (E_poss T.S (EssV2Poss T.S)) (fun _ => Mtop) w ⟨T.Ax3 w, fun _ _ _ _ => trivial⟩
theorem L_Two : Mvalid (T.S.P (G T.S)) := fun w =>
  Classical.byCases (p := ∃ ψ₁ ψ₂ : τ T.S, T.S.P ψ₁ w ∧ T.S.P ψ₂ w ∧ ψ₁ ≠ ψ₂)
    (fun ⟨ψ₁, ψ₂, h1, h2, hne⟩ =>
      T.Ax1GenTwo T.S.P (G T.S) w ⟨⟨ψ₁, ψ₂, h1, h2, hne⟩, ⟨fun _ h => h, fun _ _ _ => Iff.rfl⟩⟩)
    (fun hno =>
      have one : ∀ φ : τ T.S, T.S.P φ w → φ = (fun _ => Mtop) := fun φ hφ =>
        Classical.byContradiction fun hne => hno ⟨φ, (fun _ => Mtop), hφ, PTop_Two T w, hne⟩
      have Gw : ∀ x, G T.S x w := fun x φ hφ => by rw [one φ hφ]; trivial
      (T.Ax2a (G T.S) w).1.elim id (fun hnG =>
        have h := congrFun (congrFun (one _ hnG) (Classical.ofNonempty : T.S.e)) w
        absurd (Gw Classical.ofNonempty) (Eq.mpr h trivial)))
theorem G_ex_Two_at {w : T.S.i} (h2 : ∃ ψ : τ T.S, T.S.P ψ w ∧ ψ ≠ (fun _ : T.S.e => Mtop)) :
    Mexiposs (G T.S) w :=
  Classical.byContradiction fun hn =>
    let ⟨ψ, hPψ, hψ⟩ := h2
    let χ : τ T.S := fun z => Mand (Mneg (Mexiposs (G T.S))) (ψ z)
    let Φ : τ T.S → σ T.S := fun ψ' =>
      Mor (Mand (Mneg (Mexiposs (G T.S))) (Mor (Mprimeq ψ' (fun _ : T.S.e => Mtop)) (Mprimeq ψ' ψ)))
          (Mand (Mexiposs (G T.S)) (Mprimeq ψ' (fun _ : T.S.e => Mbot)))
    have two : TwoMembers T.S Φ w :=
      ⟨(fun _ => Mtop), ψ, Or.inl ⟨hn, Or.inl rfl⟩, Or.inl ⟨hn, Or.inr rfl⟩, fun h => hψ h.symm⟩
    have pos : PosProps T.S Φ w := fun ψ' hψ' => by
      rcases hψ' with ⟨_, h | h⟩ | ⟨hex, _⟩
      · simp only [Mprimeq] at h; subst h; exact PTop_Two T w
      · simp only [Mprimeq] at h; subst h; exact hPψ
      · exact (hn hex).elim
    have conj : ConjOfPropsFromPoss T.S χ Φ w := fun v _ z => by
      by_cases hg : Mexiposs (G T.S) v
      · constructor
        · intro ⟨hnot, _⟩; exact (hnot hg).elim
        · intro hall; exact (hall (fun _ => Mbot) (Or.inr ⟨hg, rfl⟩)).elim
      · constructor
        · intro ⟨_, hψz⟩ ψ' hψ'
          rcases hψ' with ⟨_, h | h⟩ | ⟨hg', _⟩
          · simp only [Mprimeq] at h; subst h; trivial
          · simp only [Mprimeq] at h; subst h; exact hψz
          · exact (hg hg').elim
        · intro hall; exact ⟨hg, hall ψ (Or.inl ⟨hg, Or.inr rfl⟩)⟩
    have Pχ : T.S.P χ w := T.Ax1GenTwo Φ χ w ⟨two, pos, conj⟩
    have incl : PIncPlainPoss T.S χ (Mnegpred (G T.S)) w := fun _ _ _ ⟨hnot, _⟩ hGy => hnot ⟨_, hGy⟩
    (T.Ax2a (G T.S) w).2 ⟨L_Two T w, T.Ax4 χ (Mnegpred (G T.S)) w ⟨Pχ, incl⟩⟩
theorem G_ex_Two : Mvalid (Mexiposs (G T.S)) := fun w =>
  if h2 : ∃ ψ : τ T.S, T.S.P ψ w ∧ ψ ≠ (fun _ : T.S.e => Mtop) then G_ex_Two_at T h2
  else ⟨Classical.ofNonempty, fun φ hφ => by
    have htop : φ = (fun _ => Mtop) := Classical.byContradiction fun hne => h2 ⟨φ, hφ, hne⟩
    rw [htop]; trivial⟩
theorem MC_Two (φ : σ T.S) : Mvalid (Mimp φ (Mbox φ)) := fun w hφ v hv =>
  let ⟨g, hGg⟩ := G_ex_Two T w
  let ⟨h, hGh⟩ := G_ex_Two T v
  (Th1 T g w hGg).2 (fun _ => φ) hφ v hv h hGh
theorem Two_gives_Ax1Gen (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (ConjOfPropsFromPoss T.S φ Φ)) (T.S.P φ)) :=
  fun w ⟨hpos, hconj⟩ =>
    Classical.byCases (p := TwoMembers T.S Φ w)
      (fun htwo => T.Ax1GenTwo Φ φ w ⟨htwo, hpos, hconj⟩)
      (fun hntwo =>
        Classical.byCases (p := ∃ ψ, Φ ψ w)
          (fun ⟨ψ₀, hψ₀⟩ =>
            have uniq : ∀ ψ, Φ ψ w → ψ = ψ₀ := fun ψ hψ =>
              Classical.byContradiction fun hne => hntwo ⟨ψ, ψ₀, hψ, hψ₀, hne⟩
            have incl : PIncPlainPoss T.S ψ₀ φ w := fun v hv y hψ₀y =>
              (hconj v hv y).2 fun ψ hψv =>
                have hψw : Φ ψ w := Classical.byContradiction fun hnψ =>
                  MC_Two T (Mneg (Φ ψ)) w hnψ v hv hψv
                (uniq ψ hψw) ▸ hψ₀y
            T.Ax4 ψ₀ φ w ⟨hpos ψ₀ hψ₀, incl⟩)
          (fun hnmem =>
            have incl : PIncPlainPoss T.S (fun _ => Mtop) φ w := fun v hv y _ =>
              (hconj v hv y).2 fun ψ hψv =>
                (MC_Two T (Mneg (Mexiposs Φ)) w hnmem v hv ⟨ψ, hψv⟩).elim
            T.Ax4 (fun _ => Mtop) φ w ⟨PTop_Two T w, incl⟩))
end
end V2Poss_Two

namespace V2Mixed_Two
structure Theory where
  S : Sig
  Ax1 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (S.P ψ)) (S.P (Mconpred φ ψ)))
  Ax2a : ∀ φ : τ S, Mvalid (Mexclor (S.P φ) (S.P (Mnegpred φ)))
  Ax2b : ∀ φ : τ S, Mvalid (Mimp (S.P φ) (Mbox (S.P φ)))
  Ax3 : Mvalid (S.P (E_act S (EssV2Poss S)))
  Ax4 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (PIncPlainPoss S φ ψ)) (S.P ψ))
  Ax1GenTwo : ∀ (Φ : τ S → σ S) (φ : τ S),
    Mvalid (Mimp (Mand (TwoMembers S Φ) (Mand (PosProps S Φ) (ConjOfPropsFrom S φ Φ))) (S.P φ))

section
variable (T : Theory)
theorem Ax2a' (φ : τ T.S) : Mvalid (Mequiv (Mneg (T.S.P φ)) (T.S.P (Mnegpred φ))) :=
  fun w => ⟨(T.Ax2a φ w).1.resolve_left, fun hp hq => (T.Ax2a φ w).2 ⟨hq, hp⟩⟩
theorem PosOfGod {x : T.S.e} {ψ : τ T.S} {w : T.S.i} (hG : G T.S x w) (h : ψ x w) : T.S.P ψ w :=
  Classical.byContradiction fun hn => hG (Mnegpred ψ) ((Ax2a' T ψ w).1 hn) h
theorem Th1 (x : T.S.e) : Mvalid (Mimp (G T.S x) (EssV2Poss T.S (G T.S) x)) := fun w hG =>
  ⟨hG, fun ψ hψ v hv _ hGy => hGy ψ (T.Ax2b ψ w (PosOfGod T hG hψ) v hv)⟩
theorem PTop_Two : Mvalid (T.S.P (fun _ : T.S.e => Mtop)) := fun w =>
  T.Ax4 (E_act T.S (EssV2Poss T.S)) (fun _ => Mtop) w ⟨T.Ax3 w, fun _ _ _ _ => trivial⟩
theorem L_Two : Mvalid (T.S.P (G T.S)) := fun w =>
  Classical.byCases (p := ∃ ψ₁ ψ₂ : τ T.S, T.S.P ψ₁ w ∧ T.S.P ψ₂ w ∧ ψ₁ ≠ ψ₂)
    (fun ⟨ψ₁, ψ₂, h1, h2, hne⟩ =>
      T.Ax1GenTwo T.S.P (G T.S) w ⟨⟨ψ₁, ψ₂, h1, h2, hne⟩, ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl⟩⟩)
    (fun hno =>
      have one : ∀ φ : τ T.S, T.S.P φ w → φ = (fun _ => Mtop) := fun φ hφ =>
        Classical.byContradiction fun hne => hno ⟨φ, (fun _ => Mtop), hφ, PTop_Two T w, hne⟩
      have Gw : ∀ x, G T.S x w := fun x φ hφ => by rw [one φ hφ]; trivial
      (T.Ax2a (G T.S) w).1.elim id (fun hnG =>
        have h := congrFun (congrFun (one _ hnG) (Classical.ofNonempty : T.S.e)) w
        absurd (Gw Classical.ofNonempty) (Eq.mpr h trivial)))
theorem Serial (w : T.S.i) : ∃ v, T.S.R w v := Classical.byContradiction fun dead =>
  have all : ∀ ψ : τ T.S, T.S.P ψ w := fun ψ =>
    T.Ax4 (E_act T.S (EssV2Poss T.S)) ψ w ⟨T.Ax3 w, fun v hv => absurd ⟨v, hv⟩ dead⟩
  (T.Ax2a (fun _ => Mtop) w).2 ⟨all _, all _⟩
theorem PossGod_at {w : T.S.i} (h2 : ∃ ψ : τ T.S, T.S.P ψ w ∧ ψ ≠ (fun _ : T.S.e => Mtop)) :
    Mexiposs (G T.S) w :=
  Classical.byContradiction fun hn =>
    let ⟨ψ, hPψ, hψ⟩ := h2
    let χ : τ T.S := fun z => Mand (Mneg (Mexiposs (G T.S))) (ψ z)
    let Φ : τ T.S → σ T.S := fun ψ' =>
      Mor (Mand (Mneg (Mexiposs (G T.S))) (Mor (Mprimeq ψ' (fun _ : T.S.e => Mtop)) (Mprimeq ψ' ψ)))
          (Mand (Mexiposs (G T.S)) (Mprimeq ψ' (fun _ : T.S.e => Mbot)))
    have two : TwoMembers T.S Φ w :=
      ⟨(fun _ => Mtop), ψ, Or.inl ⟨hn, Or.inl rfl⟩, Or.inl ⟨hn, Or.inr rfl⟩, fun h => hψ h.symm⟩
    have pos : PosProps T.S Φ w := fun ψ' hψ' => by
      rcases hψ' with ⟨_, h | h⟩ | ⟨hex, _⟩
      · simp only [Mprimeq] at h; subst h; exact PTop_Two T w
      · simp only [Mprimeq] at h; subst h; exact hPψ
      · exact (hn hex).elim
    have conj : ConjOfPropsFrom T.S χ Φ w := fun v _ z _ => by
      by_cases hg : Mexiposs (G T.S) v
      · constructor
        · intro ⟨hnot, _⟩; exact (hnot hg).elim
        · intro hall; exact (hall (fun _ => Mbot) (Or.inr ⟨hg, rfl⟩)).elim
      · constructor
        · intro ⟨_, hψz⟩ ψ' hψ'
          rcases hψ' with ⟨_, h | h⟩ | ⟨hg', _⟩
          · simp only [Mprimeq] at h; subst h; trivial
          · simp only [Mprimeq] at h; subst h; exact hψz
          · exact (hg hg').elim
        · intro hall; exact ⟨hg, hall ψ (Or.inl ⟨hg, Or.inr rfl⟩)⟩
    have Pχ : T.S.P χ w := T.Ax1GenTwo Φ χ w ⟨two, pos, conj⟩
    have incl : PIncPlainPoss T.S χ (Mnegpred (G T.S)) w := fun _ _ _ ⟨hnot, _⟩ hGy => hnot ⟨_, hGy⟩
    (T.Ax2a (G T.S) w).2 ⟨L_Two T w, T.Ax4 χ (Mnegpred (G T.S)) w ⟨Pχ, incl⟩⟩
theorem PossGod : Mvalid (Mexiposs (G T.S)) := fun w =>
  if h2 : ∃ ψ : τ T.S, T.S.P ψ w ∧ ψ ≠ (fun _ : T.S.e => Mtop) then PossGod_at T h2
  else ⟨Classical.ofNonempty, fun φ hφ => by
    have htop : φ = (fun _ => Mtop) := Classical.byContradiction fun hne => h2 ⟨φ, hφ, hne⟩
    rw [htop]; trivial⟩
theorem Th5_Two : Mvalid (Mbox (Mexiact (G T.S))) := fun w =>
  let ⟨g, hGg⟩ := PossGod T w
  hGg (E_act T.S (EssV2Poss T.S)) (T.Ax3 w) (G T.S) (Th1 T g w hGg)
theorem Th4_Two : Mvalid (Mdia (Mexiact (G T.S))) := fun w =>
  let ⟨v, hv⟩ := Serial T w; ⟨v, hv, Th5_Two T w v hv⟩
theorem MC_Two (φ : σ T.S) : Mvalid (Mimp φ (Mbox φ)) := fun w hφ v hv =>
  let ⟨g, hGg⟩ := PossGod T w
  let ⟨h, hGh⟩ := PossGod T v
  (Th1 T g w hGg).2 (fun _ => φ) hφ v hv h hGh
theorem PosClosureAct {φ ψ : τ T.S} {w : T.S.i}
    (p : T.S.P φ w) (incl : PIncPlain T.S φ ψ w) : T.S.P ψ w :=
  Classical.byContradiction fun hn =>
    have Pn : T.S.P (Mnegpred ψ) w := (T.Ax2a ψ w).1.resolve_left hn
    let ⟨v, hv, x, hx, Gx⟩ := Th4_Two T w
    have hφ : φ x v := Gx φ (T.Ax2b φ w p v hv)
    have hnψ : Mnegpred ψ x v := Gx (Mnegpred ψ) (T.Ax2b (Mnegpred ψ) w Pn v hv)
    hnψ (incl v hv x hx hφ)
theorem Two_gives_Ax1Gen (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (ConjOfPropsFrom T.S φ Φ)) (T.S.P φ)) :=
  fun w ⟨hpos, hconj⟩ =>
    Classical.byCases (p := TwoMembers T.S Φ w)
      (fun htwo => T.Ax1GenTwo Φ φ w ⟨htwo, hpos, hconj⟩)
      (fun hntwo =>
        Classical.byCases (p := ∃ ψ, Φ ψ w)
          (fun ⟨ψ₀, hψ₀⟩ =>
            have uniq : ∀ ψ, Φ ψ w → ψ = ψ₀ := fun ψ hψ =>
              Classical.byContradiction fun hne => hntwo ⟨ψ, ψ₀, hψ, hψ₀, hne⟩
            have incl : PIncPlain T.S ψ₀ φ w := fun v hv y hy hψ₀y =>
              (hconj v hv y hy).2 fun ψ hψv =>
                have hψw : Φ ψ w := Classical.byContradiction fun hnψ =>
                  MC_Two T (Mneg (Φ ψ)) w hnψ v hv hψv
                (uniq ψ hψw) ▸ hψ₀y
            PosClosureAct T (hpos ψ₀ hψ₀) incl)
          (fun hnmem =>
            have incl : PIncPlain T.S (fun _ => Mtop) φ w := fun v hv y hy _ =>
              (hconj v hv y hy).2 fun ψ hψv =>
                (MC_Two T (Mneg (Mexiposs Φ)) w hnmem v hv ⟨ψ, hψv⟩).elim
            PosClosureAct T (PTop_Two T w) incl))
end
end V2Mixed_Two

namespace V3PlainPoss_Two
structure Theory where
  S : Sig
  Ax1 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (S.P ψ)) (S.P (Mconpred φ ψ)))
  Ax2a : ∀ φ : τ S, Mvalid (Mexclor (S.P φ) (S.P (Mnegpred φ)))
  Ax2b : ∀ φ : τ S, Mvalid (Mimp (S.P φ) (Mbox (S.P φ)))
  Ax3 : Mvalid (S.P (E_poss S (EssV3Poss S)))
  Ax4 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (PIncPlainPoss S φ ψ)) (S.P ψ))
  Ax1GenTwo : ∀ (Φ : τ S → σ S) (φ : τ S),
    Mvalid (Mimp (Mand (TwoMembers S Φ) (Mand (PosProps S Φ) (ConjOfPropsFromPoss S φ Φ))) (S.P φ))

section
variable (T : Theory)
theorem Ax2a' (φ : τ T.S) : Mvalid (Mequiv (Mneg (T.S.P φ)) (T.S.P (Mnegpred φ))) :=
  fun w => ⟨(T.Ax2a φ w).1.resolve_left, fun hp hq => (T.Ax2a φ w).2 ⟨hq, hp⟩⟩
theorem PosOfGod {x : T.S.e} {ψ : τ T.S} {w : T.S.i} (hG : G T.S x w) (h : ψ x w) : T.S.P ψ w :=
  Classical.byContradiction fun hn => hG (Mnegpred ψ) ((Ax2a' T ψ w).1 hn) h
theorem Th1 (x : T.S.e) : Mvalid (Mimp (G T.S x) (EssV3Poss T.S (G T.S) x)) := by
  intro w hG ψ hψ v hv
  refine ⟨fun heq => ?_, fun _ hGy => hGy ψ (T.Ax2b ψ w (PosOfGod T hG hψ) v hv)⟩
  exact Eq.mp (congrFun (congrFun heq x) w) hG
theorem PTop_Two : Mvalid (T.S.P (fun _ : T.S.e => Mtop)) := fun w =>
  T.Ax4 (E_poss T.S (EssV3Poss T.S)) (fun _ => Mtop) w ⟨T.Ax3 w, fun _ _ _ _ => trivial⟩
theorem L_Two : Mvalid (T.S.P (G T.S)) := fun w =>
  Classical.byCases (p := ∃ ψ₁ ψ₂ : τ T.S, T.S.P ψ₁ w ∧ T.S.P ψ₂ w ∧ ψ₁ ≠ ψ₂)
    (fun ⟨ψ₁, ψ₂, h1, h2, hne⟩ =>
      T.Ax1GenTwo T.S.P (G T.S) w ⟨⟨ψ₁, ψ₂, h1, h2, hne⟩, ⟨fun _ h => h, fun _ _ _ => Iff.rfl⟩⟩)
    (fun hno =>
      have one : ∀ φ : τ T.S, T.S.P φ w → φ = (fun _ => Mtop) := fun φ hφ =>
        Classical.byContradiction fun hne => hno ⟨φ, (fun _ => Mtop), hφ, PTop_Two T w, hne⟩
      have Gw : ∀ x, G T.S x w := fun x φ hφ => by rw [one φ hφ]; trivial
      (T.Ax2a (G T.S) w).1.elim id (fun hnG =>
        have h := congrFun (congrFun (one _ hnG) (Classical.ofNonempty : T.S.e)) w
        absurd (Gw Classical.ofNonempty) (Eq.mpr h trivial)))
theorem G_ex_Two_at {w : T.S.i} (h2 : ∃ ψ : τ T.S, T.S.P ψ w ∧ ψ ≠ (fun _ : T.S.e => Mtop)) :
    Mexiposs (G T.S) w :=
  Classical.byContradiction fun hn =>
    let ⟨ψ, hPψ, hψ⟩ := h2
    let χ : τ T.S := fun z => Mand (Mneg (Mexiposs (G T.S))) (ψ z)
    let Φ : τ T.S → σ T.S := fun ψ' =>
      Mor (Mand (Mneg (Mexiposs (G T.S))) (Mor (Mprimeq ψ' (fun _ : T.S.e => Mtop)) (Mprimeq ψ' ψ)))
          (Mand (Mexiposs (G T.S)) (Mprimeq ψ' (fun _ : T.S.e => Mbot)))
    have two : TwoMembers T.S Φ w :=
      ⟨(fun _ => Mtop), ψ, Or.inl ⟨hn, Or.inl rfl⟩, Or.inl ⟨hn, Or.inr rfl⟩, fun h => hψ h.symm⟩
    have pos : PosProps T.S Φ w := fun ψ' hψ' => by
      rcases hψ' with ⟨_, h | h⟩ | ⟨hex, _⟩
      · simp only [Mprimeq] at h; subst h; exact PTop_Two T w
      · simp only [Mprimeq] at h; subst h; exact hPψ
      · exact (hn hex).elim
    have conj : ConjOfPropsFromPoss T.S χ Φ w := fun v _ z => by
      by_cases hg : Mexiposs (G T.S) v
      · constructor
        · intro ⟨hnot, _⟩; exact (hnot hg).elim
        · intro hall; exact (hall (fun _ => Mbot) (Or.inr ⟨hg, rfl⟩)).elim
      · constructor
        · intro ⟨_, hψz⟩ ψ' hψ'
          rcases hψ' with ⟨_, h | h⟩ | ⟨hg', _⟩
          · simp only [Mprimeq] at h; subst h; trivial
          · simp only [Mprimeq] at h; subst h; exact hψz
          · exact (hg hg').elim
        · intro hall; exact ⟨hg, hall ψ (Or.inl ⟨hg, Or.inr rfl⟩)⟩
    have Pχ : T.S.P χ w := T.Ax1GenTwo Φ χ w ⟨two, pos, conj⟩
    have incl : PIncPlainPoss T.S χ (Mnegpred (G T.S)) w := fun _ _ _ ⟨hnot, _⟩ hGy => hnot ⟨_, hGy⟩
    (T.Ax2a (G T.S) w).2 ⟨L_Two T w, T.Ax4 χ (Mnegpred (G T.S)) w ⟨Pχ, incl⟩⟩
theorem G_ex_Two : Mvalid (Mexiposs (G T.S)) := fun w =>
  if h2 : ∃ ψ : τ T.S, T.S.P ψ w ∧ ψ ≠ (fun _ : T.S.e => Mtop) then G_ex_Two_at T h2
  else ⟨Classical.ofNonempty, fun φ hφ => by
    have htop : φ = (fun _ => Mtop) := Classical.byContradiction fun hne => h2 ⟨φ, hφ, hne⟩
    rw [htop]; trivial⟩
theorem MC_Two (φ : σ T.S) : Mvalid (Mimp φ (Mbox φ)) := fun w hφ v hv =>
  let ⟨g, hGg⟩ := G_ex_Two T w
  let ⟨h, hGh⟩ := G_ex_Two T v
  ((Th1 T g w hGg) (fun _ => φ) hφ v hv).2 h hGh
theorem Two_gives_Ax1Gen (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (ConjOfPropsFromPoss T.S φ Φ)) (T.S.P φ)) :=
  fun w ⟨hpos, hconj⟩ =>
    Classical.byCases (p := TwoMembers T.S Φ w)
      (fun htwo => T.Ax1GenTwo Φ φ w ⟨htwo, hpos, hconj⟩)
      (fun hntwo =>
        Classical.byCases (p := ∃ ψ, Φ ψ w)
          (fun ⟨ψ₀, hψ₀⟩ =>
            have uniq : ∀ ψ, Φ ψ w → ψ = ψ₀ := fun ψ hψ =>
              Classical.byContradiction fun hne => hntwo ⟨ψ, ψ₀, hψ, hψ₀, hne⟩
            have incl : PIncPlainPoss T.S ψ₀ φ w := fun v hv y hψ₀y =>
              (hconj v hv y).2 fun ψ hψv =>
                have hψw : Φ ψ w := Classical.byContradiction fun hnψ =>
                  MC_Two T (Mneg (Φ ψ)) w hnψ v hv hψv
                (uniq ψ hψw) ▸ hψ₀y
            T.Ax4 ψ₀ φ w ⟨hpos ψ₀ hψ₀, incl⟩)
          (fun hnmem =>
            have incl : PIncPlainPoss T.S (fun _ => Mtop) φ w := fun v hv y _ =>
              (hconj v hv y).2 fun ψ hψv =>
                (MC_Two T (Mneg (Mexiposs Φ)) w hnmem v hv ⟨ψ, hψv⟩).elim
            T.Ax4 (fun _ => Mtop) φ w ⟨PTop_Two T w, incl⟩))
end
end V3PlainPoss_Two

namespace V3PlainMixed_Two
structure Theory where
  S : Sig
  Ax1 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (S.P ψ)) (S.P (Mconpred φ ψ)))
  Ax2a : ∀ φ : τ S, Mvalid (Mexclor (S.P φ) (S.P (Mnegpred φ)))
  Ax2b : ∀ φ : τ S, Mvalid (Mimp (S.P φ) (Mbox (S.P φ)))
  Ax3 : Mvalid (S.P (E_act S (EssV3Poss S)))
  Ax4 : ∀ φ ψ : τ S, Mvalid (Mimp (Mand (S.P φ) (PIncPlainPoss S φ ψ)) (S.P ψ))
  Ax1GenTwo : ∀ (Φ : τ S → σ S) (φ : τ S),
    Mvalid (Mimp (Mand (TwoMembers S Φ) (Mand (PosProps S Φ) (ConjOfPropsFrom S φ Φ))) (S.P φ))

section
variable (T : Theory)
theorem Ax2a' (φ : τ T.S) : Mvalid (Mequiv (Mneg (T.S.P φ)) (T.S.P (Mnegpred φ))) :=
  fun w => ⟨(T.Ax2a φ w).1.resolve_left, fun hp hq => (T.Ax2a φ w).2 ⟨hq, hp⟩⟩
theorem PosOfGod {x : T.S.e} {ψ : τ T.S} {w : T.S.i} (hG : G T.S x w) (h : ψ x w) : T.S.P ψ w :=
  Classical.byContradiction fun hn => hG (Mnegpred ψ) ((Ax2a' T ψ w).1 hn) h
theorem Th1 (x : T.S.e) : Mvalid (Mimp (G T.S x) (EssV3Poss T.S (G T.S) x)) := by
  intro w hG ψ hψ v hv
  refine ⟨fun heq => ?_, fun _ hGy => hGy ψ (T.Ax2b ψ w (PosOfGod T hG hψ) v hv)⟩
  exact Eq.mp (congrFun (congrFun heq x) w) hG
theorem PTop_Two : Mvalid (T.S.P (fun _ : T.S.e => Mtop)) := fun w =>
  T.Ax4 (E_act T.S (EssV3Poss T.S)) (fun _ => Mtop) w ⟨T.Ax3 w, fun _ _ _ _ => trivial⟩
theorem L_Two : Mvalid (T.S.P (G T.S)) := fun w =>
  Classical.byCases (p := ∃ ψ₁ ψ₂ : τ T.S, T.S.P ψ₁ w ∧ T.S.P ψ₂ w ∧ ψ₁ ≠ ψ₂)
    (fun ⟨ψ₁, ψ₂, h1, h2, hne⟩ =>
      T.Ax1GenTwo T.S.P (G T.S) w ⟨⟨ψ₁, ψ₂, h1, h2, hne⟩, ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl⟩⟩)
    (fun hno =>
      have one : ∀ φ : τ T.S, T.S.P φ w → φ = (fun _ => Mtop) := fun φ hφ =>
        Classical.byContradiction fun hne => hno ⟨φ, (fun _ => Mtop), hφ, PTop_Two T w, hne⟩
      have Gw : ∀ x, G T.S x w := fun x φ hφ => by rw [one φ hφ]; trivial
      (T.Ax2a (G T.S) w).1.elim id (fun hnG =>
        have h := congrFun (congrFun (one _ hnG) (Classical.ofNonempty : T.S.e)) w
        absurd (Gw Classical.ofNonempty) (Eq.mpr h trivial)))
theorem Serial (w : T.S.i) : ∃ v, T.S.R w v := Classical.byContradiction fun dead =>
  have all : ∀ ψ : τ T.S, T.S.P ψ w := fun ψ =>
    T.Ax4 (E_act T.S (EssV3Poss T.S)) ψ w ⟨T.Ax3 w, fun v hv => absurd ⟨v, hv⟩ dead⟩
  (T.Ax2a (fun _ => Mtop) w).2 ⟨all _, all _⟩
theorem PossGod_at {w : T.S.i} (h2 : ∃ ψ : τ T.S, T.S.P ψ w ∧ ψ ≠ (fun _ : T.S.e => Mtop)) :
    Mexiposs (G T.S) w :=
  Classical.byContradiction fun hn =>
    let ⟨ψ, hPψ, hψ⟩ := h2
    let χ : τ T.S := fun z => Mand (Mneg (Mexiposs (G T.S))) (ψ z)
    let Φ : τ T.S → σ T.S := fun ψ' =>
      Mor (Mand (Mneg (Mexiposs (G T.S))) (Mor (Mprimeq ψ' (fun _ : T.S.e => Mtop)) (Mprimeq ψ' ψ)))
          (Mand (Mexiposs (G T.S)) (Mprimeq ψ' (fun _ : T.S.e => Mbot)))
    have two : TwoMembers T.S Φ w :=
      ⟨(fun _ => Mtop), ψ, Or.inl ⟨hn, Or.inl rfl⟩, Or.inl ⟨hn, Or.inr rfl⟩, fun h => hψ h.symm⟩
    have pos : PosProps T.S Φ w := fun ψ' hψ' => by
      rcases hψ' with ⟨_, h | h⟩ | ⟨hex, _⟩
      · simp only [Mprimeq] at h; subst h; exact PTop_Two T w
      · simp only [Mprimeq] at h; subst h; exact hPψ
      · exact (hn hex).elim
    have conj : ConjOfPropsFrom T.S χ Φ w := fun v _ z _ => by
      by_cases hg : Mexiposs (G T.S) v
      · constructor
        · intro ⟨hnot, _⟩; exact (hnot hg).elim
        · intro hall; exact (hall (fun _ => Mbot) (Or.inr ⟨hg, rfl⟩)).elim
      · constructor
        · intro ⟨_, hψz⟩ ψ' hψ'
          rcases hψ' with ⟨_, h | h⟩ | ⟨hg', _⟩
          · simp only [Mprimeq] at h; subst h; trivial
          · simp only [Mprimeq] at h; subst h; exact hψz
          · exact (hg hg').elim
        · intro hall; exact ⟨hg, hall ψ (Or.inl ⟨hg, Or.inr rfl⟩)⟩
    have Pχ : T.S.P χ w := T.Ax1GenTwo Φ χ w ⟨two, pos, conj⟩
    have incl : PIncPlainPoss T.S χ (Mnegpred (G T.S)) w := fun _ _ _ ⟨hnot, _⟩ hGy => hnot ⟨_, hGy⟩
    (T.Ax2a (G T.S) w).2 ⟨L_Two T w, T.Ax4 χ (Mnegpred (G T.S)) w ⟨Pχ, incl⟩⟩
theorem PossGod : Mvalid (Mexiposs (G T.S)) := fun w =>
  if h2 : ∃ ψ : τ T.S, T.S.P ψ w ∧ ψ ≠ (fun _ : T.S.e => Mtop) then PossGod_at T h2
  else ⟨Classical.ofNonempty, fun φ hφ => by
    have htop : φ = (fun _ => Mtop) := Classical.byContradiction fun hne => h2 ⟨φ, hφ, hne⟩
    rw [htop]; trivial⟩
theorem Th5_Two : Mvalid (Mbox (Mexiact (G T.S))) := fun w =>
  let ⟨g, hGg⟩ := PossGod T w
  hGg (E_act T.S (EssV3Poss T.S)) (T.Ax3 w) (G T.S) (Th1 T g w hGg)
theorem Th4_Two : Mvalid (Mdia (Mexiact (G T.S))) := fun w =>
  let ⟨v, hv⟩ := Serial T w; ⟨v, hv, Th5_Two T w v hv⟩
theorem MC_Two (φ : σ T.S) : Mvalid (Mimp φ (Mbox φ)) := fun w hφ v hv =>
  let ⟨g, hGg⟩ := PossGod T w
  let ⟨h, hGh⟩ := PossGod T v
  ((Th1 T g w hGg) (fun _ => φ) hφ v hv).2 h hGh
theorem PosClosureAct {φ ψ : τ T.S} {w : T.S.i}
    (p : T.S.P φ w) (incl : PIncPlain T.S φ ψ w) : T.S.P ψ w :=
  Classical.byContradiction fun hn =>
    have Pn : T.S.P (Mnegpred ψ) w := (T.Ax2a ψ w).1.resolve_left hn
    let ⟨v, hv, x, hx, Gx⟩ := Th4_Two T w
    have hφ : φ x v := Gx φ (T.Ax2b φ w p v hv)
    have hnψ : Mnegpred ψ x v := Gx (Mnegpred ψ) (T.Ax2b (Mnegpred ψ) w Pn v hv)
    hnψ (incl v hv x hx hφ)
theorem Two_gives_Ax1Gen (Φ : τ T.S → σ T.S) (φ : τ T.S) :
    Mvalid (Mimp (Mand (PosProps T.S Φ) (ConjOfPropsFrom T.S φ Φ)) (T.S.P φ)) :=
  fun w ⟨hpos, hconj⟩ =>
    Classical.byCases (p := TwoMembers T.S Φ w)
      (fun htwo => T.Ax1GenTwo Φ φ w ⟨htwo, hpos, hconj⟩)
      (fun hntwo =>
        Classical.byCases (p := ∃ ψ, Φ ψ w)
          (fun ⟨ψ₀, hψ₀⟩ =>
            have uniq : ∀ ψ, Φ ψ w → ψ = ψ₀ := fun ψ hψ =>
              Classical.byContradiction fun hne => hntwo ⟨ψ, ψ₀, hψ, hψ₀, hne⟩
            have incl : PIncPlain T.S ψ₀ φ w := fun v hv y hy hψ₀y =>
              (hconj v hv y hy).2 fun ψ hψv =>
                have hψw : Φ ψ w := Classical.byContradiction fun hnψ =>
                  MC_Two T (Mneg (Φ ψ)) w hnψ v hv hψv
                (uniq ψ hψw) ▸ hψ₀y
            PosClosureAct T (hpos ψ₀ hψ₀) incl)
          (fun hnmem =>
            have incl : PIncPlain T.S (fun _ => Mtop) φ w := fun v hv y hy _ =>
              (hconj v hv y hy).2 fun ψ hψv =>
                (MC_Two T (Mneg (Mexiposs Φ)) w hnmem v hv ⟨ψ, hψv⟩).elim
            PosClosureAct T (PTop_Two T w) incl))
end
end V3PlainMixed_Two

end Bonus


/-! ## OQ-3: Separating L-general model for Variant 3 (Part A & Part B) -/
namespace OQ3

/-! ### Typed Deep Embedding of the Modal Object Language L -/

inductive Ty where
  | ind : Ty
  | prop : Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq

abbrev τTy : Ty := .arr .ind .prop
abbrev τSetTy : Ty := .arr τTy .prop
abbrev relTy : Ty := .arr .ind (.arr .ind .prop)

inductive Mem : Ty → List Ty → Type where
  | here {α : Ty} {Γ : List Ty} : Mem α (α :: Γ)
  | there {α β : Ty} {Γ : List Ty} : Mem α Γ → Mem α (β :: Γ)

inductive Term : List Ty → Ty → Type where
  | var {Γ : List Ty} {α : Ty} : Mem α Γ → Term Γ α
  | lam {Γ : List Ty} {α β : Ty} : Term (α :: Γ) β → Term Γ (.arr α β)
  | app {Γ : List Ty} {α β : Ty} : Term Γ (.arr α β) → Term Γ α → Term Γ β
  | P_pos {Γ : List Ty} : Term Γ τSetTy
  | exAt {Γ : List Ty} : Term Γ τTy
  | bot {Γ : List Ty} : Term Γ .prop
  | neg {Γ : List Ty} : Term Γ .prop → Term Γ .prop
  | conj {Γ : List Ty} : Term Γ .prop → Term Γ .prop → Term Γ .prop
  | box {Γ : List Ty} : Term Γ .prop → Term Γ .prop
  | dia {Γ : List Ty} : Term Γ .prop → Term Γ .prop
  | glob {Γ : List Ty} : Term Γ .prop → Term Γ .prop
  | primeq {Γ : List Ty} (α : Ty) : Term Γ α → Term Γ α → Term Γ .prop
  | all {Γ : List Ty} (α : Ty) : Term (α :: Γ) .prop → Term Γ .prop

def Ren (Γ Δ : List Ty) := ∀ {α : Ty}, Mem α Γ → Mem α Δ

def Ren.lift {Γ Δ : List Ty} {β : Ty} (r : Ren Γ Δ) : Ren (β :: Γ) (β :: Δ)
  | _, .here => .here
  | _, .there m => .there (r m)

def Term.ren {Γ Δ : List Ty} (r : Ren Γ Δ) : {α : Ty} → Term Γ α → Term Δ α
  | _, .var m => .var (r m)
  | _, .lam b => .lam (b.ren r.lift)
  | _, .app f a => .app (f.ren r) (a.ren r)
  | _, .P_pos => .P_pos
  | _, .exAt => .exAt
  | _, .bot => .bot
  | _, .neg t => .neg (t.ren r)
  | _, .conj s t => .conj (s.ren r) (t.ren r)
  | _, .box t => .box (t.ren r)
  | _, .dia t => .dia (t.ren r)
  | _, .glob t => .glob (t.ren r)
  | _, .primeq α s t => .primeq α (s.ren r) (t.ren r)
  | _, .all α b => .all α (b.ren r.lift)

def wk {Γ : List Ty} {β α : Ty} (t : Term Γ α) : Term (β :: Γ) α :=
  t.ren (fun m => .there m)

abbrev FullDom (W D : Type) : Ty → Type
  | .ind => D
  | .prop => W → Prop
  | .arr α β => FullDom W D α → FullDom W D β

structure KripkeBase where
  W : Type
  D : Type
  [iNonempty : Nonempty W]
  [eNonempty : Nonempty D]
  R : W → W → Prop
  exAt : D → W → Prop
  P_pos : (D → W → Prop) → W → Prop
  P_dom : (α : Ty) → FullDom W D α → Prop

attribute [instance] KripkeBase.iNonempty KripkeBase.eNonempty

inductive Env (W D : Type) : List Ty → Type where
  | nil : Env W D []
  | cons {α : Ty} {Γ : List Ty} : FullDom W D α → Env W D Γ → Env W D (α :: Γ)

def Env.lookup {W D : Type} : {Γ : List Ty} → {α : Ty} → Env W D Γ → Mem α Γ → FullDom W D α
  | _, _, .cons x _, .here => x
  | _, _, .cons _ env, .there m => env.lookup m

def EnvInDom {W D : Type} (P_dom : (α : Ty) → FullDom W D α → Prop) :
    {Γ : List Ty} → Env W D Γ → Prop
  | [], .nil => True
  | _ :: _, .cons x env => P_dom _ x ∧ EnvInDom P_dom env

def eqDom {W D : Type} (P_dom : (α : Ty) → FullDom W D α → Prop) :
    (α : Ty) → FullDom W D α → FullDom W D α → Prop
  | .ind, x, y => x = y
  | .prop, p, q => p = q
  | .arr α β, f, g => ∀ x, P_dom α x → eqDom P_dom β (f x) (g x)

def eval (K : KripkeBase) : {Γ : List Ty} → {α : Ty} → Term Γ α → Env K.W K.D Γ → FullDom K.W K.D α
  | _, _, .var m, env => env.lookup m
  | _, _, .lam body, env => fun x => eval K body (.cons x env)
  | _, _, .app f a, env => eval K f env (eval K a env)
  | _, _, .P_pos, _ => K.P_pos
  | _, _, .exAt, _ => K.exAt
  | _, _, .bot, _ => fun _ => False
  | _, _, .neg t, env => fun w => ¬ eval K t env w
  | _, _, .conj s t, env => fun w => eval K s env w ∧ eval K t env w
  | _, _, .box t, env => fun w => ∀ v, K.R w v → eval K t env v
  | _, _, .dia t, env => fun w => ∃ v, K.R w v ∧ eval K t env v
  | _, _, .glob t, env => fun _ => ∀ v, eval K t env v
  | _, _, .primeq α s t, env => fun _ => eqDom K.P_dom α (eval K s env) (eval K t env)
  | _, _, .all α body, env => fun w => ∀ x, K.P_dom α x → eval K body (.cons x env) w

theorem eval_ren (K : KripkeBase) :
    ∀ {Γ Δ : List Ty} {α : Ty} (r : Ren Γ Δ) (t : Term Γ α)
      (env₁ : Env K.W K.D Γ) (env₂ : Env K.W K.D Δ),
      (∀ {β : Ty} (m : Mem β Γ), env₁.lookup m = env₂.lookup (r m)) →
      eval K (t.ren r) env₂ = eval K t env₁
  | _, _, _, _, .var m, _, _, h => (h m).symm
  | _, _, _, r, .lam body, env₁, env₂, h => by
    funext x
    apply eval_ren K r.lift body (.cons x env₁) (.cons x env₂)
    intro β m
    cases m with
    | here => rfl
    | there m' => exact h m'
  | _, _, _, r, .app f a, env₁, env₂, h => by
    simp only [Term.ren, eval]
    rw [eval_ren K r f env₁ env₂ h, eval_ren K r a env₁ env₂ h]
  | _, _, _, _, .P_pos, _, _, _ => rfl
  | _, _, _, _, .exAt, _, _, _ => rfl
  | _, _, _, _, .bot, _, _, _ => rfl
  | _, _, _, r, .neg t, env₁, env₂, h => by
    simp only [Term.ren, eval]; rw [eval_ren K r t env₁ env₂ h]
  | _, _, _, r, .conj s t, env₁, env₂, h => by
    simp only [Term.ren, eval]; rw [eval_ren K r s env₁ env₂ h, eval_ren K r t env₁ env₂ h]
  | _, _, _, r, .box t, env₁, env₂, h => by
    simp only [Term.ren, eval]; rw [eval_ren K r t env₁ env₂ h]
  | _, _, _, r, .dia t, env₁, env₂, h => by
    simp only [Term.ren, eval]; rw [eval_ren K r t env₁ env₂ h]
  | _, _, _, r, .glob t, env₁, env₂, h => by
    simp only [Term.ren, eval]; rw [eval_ren K r t env₁ env₂ h]
  | _, _, _, r, .primeq α s t, env₁, env₂, h => by
    simp only [Term.ren, eval]; rw [eval_ren K r s env₁ env₂ h, eval_ren K r t env₁ env₂ h]
  | _, _, _, r, .all α body, env₁, env₂, h => by
    simp only [Term.ren, eval]
    funext w; apply propext
    constructor
    · intro hall x hx
      have heq := eval_ren K r.lift body (.cons x env₁) (.cons x env₂) (fun {β} m => by
        cases m with | here => rfl | there m' => exact h m')
      exact Eq.mp (congrFun heq w) (hall x hx)
    · intro hall x hx
      have heq := eval_ren K r.lift body (.cons x env₁) (.cons x env₂) (fun {β} m => by
        cases m with | here => rfl | there m' => exact h m')
      exact Eq.mpr (congrFun heq w) (hall x hx)

@[simp] theorem eval_wk (K : KripkeBase) {Γ : List Ty} {β α : Ty}
    (t : Term Γ α) (x : FullDom K.W K.D β) (env : Env K.W K.D Γ) :
    eval K (wk t) (.cons x env) = eval K t env :=
  eval_ren K _ t env (.cons x env) (fun _ => rfl)

@[simp] theorem lookup_here {W D : Type} {α : Ty} {Γ : List Ty}
    (x : FullDom W D α) (env : Env W D Γ) : Env.lookup (.cons x env) .here = x := rfl

@[simp] theorem lookup_there {W D : Type} {α β : Ty} {Γ : List Ty}
    (y : FullDom W D β) (env : Env W D Γ) (m : Mem α Γ) :
    Env.lookup (.cons y env) (.there m) = Env.lookup env m := rfl

/-! ### Derived Object-Language Combinators and Key Terms of L -/

def tTop {Γ : List Ty} : Term Γ .prop := .neg .bot
def tImp {Γ : List Ty} (s t : Term Γ .prop) : Term Γ .prop := .neg (.conj s (.neg t))
def tOr {Γ : List Ty} (s t : Term Γ .prop) : Term Γ .prop := .neg (.conj (.neg s) (.neg t))
def tIff {Γ : List Ty} (s t : Term Γ .prop) : Term Γ .prop := .conj (tImp s t) (tImp t s)
def tEx {Γ : List Ty} (α : Ty) (b : Term (α :: Γ) .prop) : Term Γ .prop := .neg (.all α (.neg b))
def tNeq {Γ : List Ty} (α : Ty) (s t : Term Γ α) : Term Γ .prop := .neg (.primeq α s t)

def tNegPred {Γ : List Ty} (φ : Term Γ τTy) : Term Γ τTy :=
  .lam (.neg (.app (wk φ) (.var .here)))

def tAllAct {Γ : List Ty} (b : Term (.ind :: Γ) .prop) : Term Γ .prop :=
  .all .ind (tImp (.app .exAt (.var .here)) b)

def tExAct {Γ : List Ty} (b : Term (.ind :: Γ) .prop) : Term Γ .prop :=
  tEx .ind (.conj (.app .exAt (.var .here)) b)

def tG {Γ : List Ty} : Term Γ τTy :=
  .lam (.all τTy (tImp (.app .P_pos (.var .here)) (.app (.var .here) (.var (.there .here)))))

def tPIncV3 {Γ : List Ty} (φ ψ : Term Γ τTy) : Term Γ .prop :=
  .box (.conj (tNeq τTy φ (.lam .bot))
    (tAllAct (tImp (.app (wk φ) (.var .here)) (.app (wk ψ) (.var .here)))))

def tEssV3 {Γ : List Ty} (φ : Term Γ τTy) (x : Term Γ .ind) : Term Γ .prop :=
  .all τTy (tImp (.app (.var .here) (wk x)) (tPIncV3 (wk φ) (.var .here)))

def tE_V3 {Γ : List Ty} : Term Γ τTy :=
  .lam (.all τTy (tImp (tEssV3 (.var .here) (.var (.there .here)))
    (.box (tExAct (.app (.var (.there .here)) (.var .here))))))

def tExActG {Γ : List Ty} : Term Γ .prop :=
  tExAct (.app tG (.var .here))

def tGexChi {Γ : List Ty} : Term Γ τTy :=
  .lam (.neg tExActG)

def tGexPhi {Γ : List Ty} : Term Γ τSetTy :=
  .lam (.conj tExActG
    (tOr (.app .P_pos (.var .here))
         (.box (.all .ind (tIff (.app (.var (.there .here)) (.var .here))
           (.neg (.app tG (.var .here))))))))

def tConstProp {Γ : List Ty} : Term (.prop :: Γ) τTy :=
  .lam (.var (.there .here))

def tNegProp {Γ : List Ty} : Term (.prop :: Γ) .prop :=
  .neg (.var .here)

/-! Separating modal sentence `everyWorldAnAtom` (`φ_sep`) -/
def tEM {Γ : List Ty} (φ : Term Γ .prop) : Term Γ .prop := .neg (.glob (.neg φ))
def tDM {Γ : List Ty} (φ : Term (.prop :: Γ) .prop) : Term (.prop :: Γ) .prop :=
  tEx .prop (.conj (.neg (.var .here)) (tEM (.conj (.var .here) (wk φ))))
def tAtom {Γ : List Ty} : Term (.prop :: Γ) .prop :=
  .conj (tEM (.var .here)) (.neg (tEM (.conj (.var .here) (tDM (.var .here)))))
def tEveryWorldAnAtom : Term [] .prop :=
  .glob (tEx .prop (.conj tAtom (.var .here)))

/-! Choice sentence `theta_AC` over `relTy = e -> e -> σ` -/
def tIsEquiv : Term [relTy] .prop :=
  .conj (.all .ind (.app (.app (.var (.there .here)) (.var .here)) (.var .here)))
    (.conj
      (.all .ind (.all .ind (tImp
        (.app (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here))
        (.app (.app (.var (.there (.there .here))) (.var .here)) (.var (.there .here))))))
      (.all .ind (.all .ind (.all .ind (tImp
        (.conj
          (.app (.app (.var (.there (.there (.there .here)))) (.var (.there (.there .here)))) (.var (.there .here)))
          (.app (.app (.var (.there (.there (.there .here)))) (.var (.there .here))) (.var .here)))
        (.app (.app (.var (.there (.there (.there .here)))) (.var (.there (.there .here)))) (.var .here)))))))

def tIsSelector : Term [τTy, relTy] .prop :=
  .all .ind (tEx .ind
    (.conj (.app (.app (.var (.there (.there (.there .here)))) (.var (.there .here))) (.var .here))
      (.conj (.app (.var (.there (.there .here))) (.var .here))
        (.all .ind (tImp
          (.conj
            (.app (.app (.var (.there (.there (.there (.there .here))))) (.var (.there (.there .here)))) (.var .here))
            (.app (.var (.there (.there (.there .here)))) (.var .here)))
          (.primeq .ind (.var .here) (.var (.there .here))))))))

def tThetaAC : Term [] .prop :=
  .all relTy (tImp tIsEquiv (tEx τTy tIsSelector))

/-! Evaluation simp lemmas for derived combinators -/
section EvalLemmas
variable (K : KripkeBase)

@[simp] theorem eval_tTop {Γ : List Ty} (env : Env K.W K.D Γ) (w : K.W) :
    eval K tTop env w ↔ True := by simp [tTop, eval]

@[simp] theorem eval_tImp {Γ : List Ty} (s t : Term Γ .prop) (env : Env K.W K.D Γ) (w : K.W) :
    eval K (tImp s t) env w ↔ (eval K s env w → eval K t env w) := by
  simp only [tImp, eval]; exact ⟨fun h hs => Classical.byContradiction fun hn => h ⟨hs, hn⟩, fun h ⟨hs, hn⟩ => hn (h hs)⟩

@[simp] theorem eval_tOr {Γ : List Ty} (s t : Term Γ .prop) (env : Env K.W K.D Γ) (w : K.W) :
    eval K (tOr s t) env w ↔ (eval K s env w ∨ eval K t env w) := by
  simp only [tOr, eval]
  exact ⟨fun h => Classical.byCases (p := eval K s env w) Or.inl fun hns =>
    Or.inr (Classical.byContradiction fun hnt => h ⟨hns, hnt⟩),
    fun h ⟨hns, hnt⟩ => h.elim hns hnt⟩

@[simp] theorem eval_tIff {Γ : List Ty} (s t : Term Γ .prop) (env : Env K.W K.D Γ) (w : K.W) :
    eval K (tIff s t) env w ↔ (eval K s env w ↔ eval K t env w) := by
  simp only [tIff, eval, eval_tImp]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

@[simp] theorem eval_tEx {Γ : List Ty} (α : Ty) (b : Term (α :: Γ) .prop)
    (env : Env K.W K.D Γ) (w : K.W) :
    eval K (tEx α b) env w ↔ ∃ x, K.P_dom α x ∧ eval K b (.cons x env) w := by
  simp only [tEx, eval]
  exact ⟨fun h => Classical.byContradiction fun hc => h fun x hx hb => hc ⟨x, hx, hb⟩,
         fun ⟨x, hx, hb⟩ h => h x hx hb⟩

@[simp] theorem eval_tNeq {Γ : List Ty} (α : Ty) (s t : Term Γ α)
    (env : Env K.W K.D Γ) (w : K.W) :
    eval K (tNeq α s t) env w ↔ ¬ eqDom K.P_dom α (eval K s env) (eval K t env) := by
  simp [tNeq, eval]

@[simp] theorem eval_tEM {Γ : List Ty} (φ : Term Γ .prop) (env : Env K.W K.D Γ) (w : K.W) :
    eval K (tEM φ) env w ↔ ∃ v, eval K φ env v := by
  simp only [tEM, eval]
  exact ⟨fun h => Classical.byContradiction fun hc => h fun v hv => hc ⟨v, hv⟩,
         fun ⟨v, hv⟩ h => h v hv⟩

@[simp] theorem eval_tDM {Γ : List Ty} (φ : Term (.prop :: Γ) .prop)
    (env : Env K.W K.D (.prop :: Γ)) (w : K.W) :
    eval K (tDM φ) env w ↔
      ∃ q, K.P_dom .prop q ∧ ¬ q w ∧ ∃ v, q v ∧ eval K φ env v := by
  simp only [tDM, eval_tEx, eval, eval_tEM, eval_wk]
  constructor
  · rintro ⟨q, hq, hnq, v, hqv, hv⟩; exact ⟨q, hq, hnq, v, hqv, hv⟩
  · rintro ⟨q, hq, hnq, v, hqv, hv⟩; exact ⟨q, hq, hnq, v, hqv, hv⟩

end EvalLemmas

/-! ### Semantic Counterparts on `KripkeBase` and Part A Theorems -/

def G_M (K : KripkeBase) (x : K.D) (w : K.W) : Prop :=
  ∀ φ : K.D → K.W → Prop, K.P_dom τTy φ → K.P_pos φ w → φ x w

def PIncV3_M (K : KripkeBase) (φ ψ : K.D → K.W → Prop) (w : K.W) : Prop :=
  ∀ v, K.R w v → (φ ≠ fun _ _ => False) ∧ ∀ y, K.exAt y v → φ y v → ψ y v

def PIncPlain_M (K : KripkeBase) (φ ψ : K.D → K.W → Prop) (w : K.W) : Prop :=
  ∀ v, K.R w v → ∀ y, K.exAt y v → φ y v → ψ y v

def EssV3_M (K : KripkeBase) (φ : K.D → K.W → Prop) (x : K.D) (w : K.W) : Prop :=
  ∀ ψ : K.D → K.W → Prop, K.P_dom τTy ψ → ψ x w → PIncV3_M K φ ψ w

def E_M (K : KripkeBase) (x : K.D) (w : K.W) : Prop :=
  ∀ φ : K.D → K.W → Prop, K.P_dom τTy φ → EssV3_M K φ x w →
    ∀ v, K.R w v → ∃ y, K.exAt y v ∧ φ y v

def PosProps_M (K : KripkeBase) (Φ : (K.D → K.W → Prop) → K.W → Prop) (w : K.W) : Prop :=
  ∀ φ, K.P_dom τTy φ → Φ φ w → K.P_pos φ w

def ConjOfPropsFrom_M (K : KripkeBase) (φ : K.D → K.W → Prop)
    (Φ : (K.D → K.W → Prop) → K.W → Prop) (w : K.W) : Prop :=
  ∀ v, K.R w v → ∀ z, K.exAt z v →
    (φ z v ↔ ∀ ψ, K.P_dom τTy ψ → Φ ψ v → ψ z v)

def TwoMembers_M (K : KripkeBase) (Φ : (K.D → K.W → Prop) → K.W → Prop) (w : K.W) : Prop :=
  ∃ ψ₁ ψ₂, K.P_dom τTy ψ₁ ∧ K.P_dom τTy ψ₂ ∧ Φ ψ₁ w ∧ Φ ψ₂ w ∧ ψ₁ ≠ ψ₂

theorem eqDom_tau_bot_iff {K : KripkeBase} (h_ind : ∀ x : K.D, K.P_dom .ind x)
    (φ : K.D → K.W → Prop) :
    eqDom K.P_dom τTy φ (fun _ _ => False) ↔ φ = (fun _ _ => False) := by
  constructor
  · intro h; funext x w
    exact congrFun (h x (h_ind x)) w
  · intro h x _; rw [h]; rfl

@[simp] theorem eval_tG_eq (K : KripkeBase) {Γ : List Ty} (env : Env K.W K.D Γ) :
    eval K tG env = G_M K := by
  funext x w; apply propext
  simp only [tG, eval, eval_tImp, lookup_here, lookup_there]; rfl

theorem eval_tE_V3_eq (K : KripkeBase) (h_ind : ∀ x : K.D, K.P_dom .ind x)
    {Γ : List Ty} (env : Env K.W K.D Γ) :
    eval K tE_V3 env = E_M K := by
  funext x w; apply propext
  simp only [tE_V3, eval, eval_tImp, tEssV3, tPIncV3,
    tExAct, tAllAct, eval_tEx, eval_tNeq, eval_wk, lookup_here, lookup_there]
  constructor
  · intro h φ hφ hess v hv
    have hess' : ∀ ψ, K.P_dom τTy ψ → ψ x w → ∀ u, K.R w u →
        ¬ eqDom K.P_dom τTy φ (fun _ _ => False) ∧
        ∀ y, K.P_dom .ind y → K.exAt y u → φ y u → ψ y u := fun ψ hψ hψx u hu =>
      ⟨fun heq => (hess ψ hψ hψx u hu).1 ((eqDom_tau_bot_iff h_ind φ).1 heq),
       fun y _ => (hess ψ hψ hψx u hu).2 y⟩
    obtain ⟨y, _, hy, hφy⟩ := h φ hφ hess' v hv
    exact ⟨y, hy, hφy⟩
  · intro h φ hφ hess v hv
    have hess' : EssV3_M K φ x w := fun ψ hψ hψx u hu =>
      ⟨fun heq => (hess ψ hψ hψx u hu).1 ((eqDom_tau_bot_iff h_ind φ).2 heq),
       fun y hy => (hess ψ hψ hψx u hu).2 y (h_ind y) hy⟩
    obtain ⟨y, hy, hφy⟩ := h φ hφ hess' v hv
    exact ⟨y, h_ind y, hy, hφy⟩

theorem eval_tGexChi_eq (K : KripkeBase) (h_ind : ∀ x : K.D, K.P_dom .ind x) :
    eval K tGexChi .nil = fun _ w => ¬ ∃ y, K.exAt y w ∧ G_M K y w := by
  funext _ w; apply propext
  simp only [tGexChi, tExActG, tExAct, eval, eval_tEx, eval_tG_eq, lookup_here]
  constructor
  · rintro h ⟨y, hy, hG⟩; exact h ⟨y, h_ind y, hy, hG⟩
  · rintro h ⟨y, _, hy, hG⟩; exact h ⟨y, hy, hG⟩

theorem eval_tGexPhi_eq (K : KripkeBase) (h_ind : ∀ x : K.D, K.P_dom .ind x) :
    eval K tGexPhi .nil = fun ψ w =>
      (∃ y, K.exAt y w ∧ G_M K y w) ∧
      (K.P_pos ψ w ∨ ∀ v, K.R w v → ∀ z, ψ z v ↔ ¬ G_M K z v) := by
  funext ψ w; apply propext
  simp only [tGexPhi, tExActG, tExAct, eval, eval_tEx, eval_tOr, eval_tIff, eval_tG_eq,
    lookup_here, lookup_there]
  constructor
  · rintro ⟨⟨y, _, hy, hG⟩, hp | hbox⟩
    · exact ⟨⟨y, hy, hG⟩, Or.inl hp⟩
    · exact ⟨⟨y, hy, hG⟩, Or.inr fun v hv z => hbox v hv z (h_ind z)⟩
  · rintro ⟨⟨y, hy, hG⟩, hp | hbox⟩
    · exact ⟨⟨y, h_ind y, hy, hG⟩, Or.inl hp⟩
    · exact ⟨⟨y, h_ind y, hy, hG⟩, Or.inr fun v hv z _ => hbox v hv z⟩

/-- An L-general model of Variant 3 + `Ax1Gen`. -/
structure LGeneralModelV3 where
  K : KripkeBase
  dom_ind : ∀ x : K.D, K.P_dom .ind x
  dom_closed : ∀ {Γ : List Ty} {α : Ty} (t : Term Γ α) (env : Env K.W K.D Γ),
    EnvInDom K.P_dom env → K.P_dom α (eval K t env)
  Ax1 : ∀ φ ψ : K.D → K.W → Prop, K.P_dom τTy φ → K.P_dom τTy ψ →
    ∀ w, K.P_pos φ w ∧ K.P_pos ψ w → K.P_pos (fun x u => φ x u ∧ ψ x u) w
  Ax2a : ∀ φ : K.D → K.W → Prop, K.P_dom τTy φ →
    ∀ w, (K.P_pos φ w ∨ K.P_pos (fun x u => ¬ φ x u) w) ∧
         ¬ (K.P_pos φ w ∧ K.P_pos (fun x u => ¬ φ x u) w)
  Ax2b : ∀ φ : K.D → K.W → Prop, K.P_dom τTy φ →
    ∀ w, K.P_pos φ w → ∀ v, K.R w v → K.P_pos φ v
  Ax3 : ∀ w, K.P_pos (E_M K) w
  Ax4 : ∀ φ ψ : K.D → K.W → Prop, K.P_dom τTy φ → K.P_dom τTy ψ →
    ∀ w, K.P_pos φ w ∧ PIncV3_M K φ ψ w → K.P_pos ψ w
  Ax1Gen : ∀ (Φ : (K.D → K.W → Prop) → K.W → Prop) (φ : K.D → K.W → Prop),
    K.P_dom τSetTy Φ → K.P_dom τTy φ →
    ∀ w, PosProps_M K Φ w ∧ ConjOfPropsFrom_M K φ Φ w → K.P_pos φ w

section PartA_V3
variable (M : LGeneralModelV3)

theorem dom_top : M.K.P_dom τTy (fun _ _ => True) := by
  have heq : (fun (_ : M.K.D) (_ : M.K.W) => True) = eval M.K (.lam (α := .ind) tTop) .nil := by
    funext _ _; apply propext; simp [eval]
  exact heq ▸ M.dom_closed (.lam (α := .ind) tTop) .nil trivial

theorem dom_bot : M.K.P_dom τTy (fun _ _ => False) :=
  M.dom_closed (.lam .bot) .nil trivial

theorem dom_negpred {φ : M.K.D → M.K.W → Prop} (hφ : M.K.P_dom τTy φ) :
    M.K.P_dom τTy (fun x w => ¬ φ x w) := by
  have heq : (fun x w => ¬ φ x w) = eval M.K (tNegPred (.var .here)) (.cons φ .nil) := rfl
  exact heq ▸ M.dom_closed (tNegPred (.var .here)) (.cons φ .nil) ⟨hφ, trivial⟩

theorem dom_Ppos : M.K.P_dom τSetTy M.K.P_pos :=
  M.dom_closed .P_pos .nil trivial

theorem dom_G : M.K.P_dom τTy (G_M M.K) := by
  have heq := eval_tG_eq M.K .nil
  exact heq ▸ M.dom_closed tG .nil trivial

theorem dom_E : M.K.P_dom τTy (E_M M.K) := by
  have heq := eval_tE_V3_eq M.K M.dom_ind .nil
  exact heq ▸ M.dom_closed tE_V3 .nil trivial

theorem dom_const_prop {p : M.K.W → Prop} (hp : M.K.P_dom .prop p) :
    M.K.P_dom τTy (fun _ => p) := by
  have heq : (fun (_ : M.K.D) => p) = eval M.K (tConstProp (Γ := [])) (.cons p .nil) := rfl
  exact heq ▸ M.dom_closed (tConstProp (Γ := [])) (.cons p .nil) ⟨hp, trivial⟩

theorem dom_neg_prop {p : M.K.W → Prop} (hp : M.K.P_dom .prop p) :
    M.K.P_dom .prop (fun w => ¬ p w) := by
  have heq : (fun w => ¬ p w) = eval M.K (tNegProp (Γ := [])) (.cons p .nil) := rfl
  exact heq ▸ M.dom_closed (tNegProp (Γ := [])) (.cons p .nil) ⟨hp, trivial⟩

theorem Serial_M (w : M.K.W) : ∃ v, M.K.R w v :=
  Classical.byContradiction fun dead =>
    have all : ∀ ψ, M.K.P_dom τTy ψ → M.K.P_pos ψ w := fun ψ hψ =>
      M.Ax4 (E_M M.K) ψ (dom_E M) hψ w ⟨M.Ax3 w, fun v hv => absurd ⟨v, hv⟩ dead⟩
    (M.Ax2a (fun _ _ => True) (dom_top M) w).2
      ⟨all _ (dom_top M), all _ (dom_negpred M (dom_top M))⟩

theorem PTop_M (w : M.K.W) : M.K.P_pos (fun _ _ => True) w :=
  have hΦ : M.K.P_dom τSetTy (fun _ _ => False) :=
    M.dom_closed (.lam .bot) .nil trivial
  M.Ax1Gen (fun _ _ => False) (fun _ _ => True) hΦ (dom_top M) w
    ⟨fun _ _ hf => hf.elim, fun _ _ _ _ => ⟨fun _ _ _ hf => hf.elim, fun _ => trivial⟩⟩

theorem L_M (w : M.K.W) : M.K.P_pos (G_M M.K) w :=
  M.Ax1Gen M.K.P_pos (G_M M.K) (dom_Ppos M) (dom_G M) w
    ⟨fun _ _ h => h, fun _ _ _ _ => Iff.rfl⟩

theorem Th1_M (x : M.K.D) (w : M.K.W) (hG : G_M M.K x w) : EssV3_M M.K (G_M M.K) x w := by
  intro ψ hψ hψx v hv
  have posψ : M.K.P_pos ψ w := Classical.byContradiction fun hn =>
    have hnp : M.K.P_pos (fun z u => ¬ ψ z u) w := (M.Ax2a ψ hψ w).1.resolve_left hn
    hG _ (dom_negpred M hψ) hnp hψx
  refine ⟨fun heq => ?_, fun y _ hGy => hGy ψ hψ (M.Ax2b ψ hψ w posψ v hv)⟩
  exact Eq.mp (congrFun (congrFun heq x) w) hG

theorem G_ex_M (w : M.K.W) : ∃ x, M.K.exAt x w ∧ G_M M.K x w :=
  Classical.byContradiction fun hn =>
    let χ : M.K.D → M.K.W → Prop := fun _ u => ¬ ∃ y, M.K.exAt y u ∧ G_M M.K y u
    let Φ : (M.K.D → M.K.W → Prop) → M.K.W → Prop := fun ψ u =>
      (∃ y, M.K.exAt y u ∧ G_M M.K y u) ∧
      (M.K.P_pos ψ u ∨ ∀ v, M.K.R u v → ∀ z, ψ z v ↔ ¬ G_M M.K z v)
    have hχ_eq : χ = eval M.K tGexChi .nil := (eval_tGexChi_eq M.K M.dom_ind).symm
    have hχ_dom : M.K.P_dom τTy χ := hχ_eq ▸ M.dom_closed tGexChi .nil trivial
    have hΦ_eq : Φ = eval M.K tGexPhi .nil := (eval_tGexPhi_eq M.K M.dom_ind).symm
    have hΦ_dom : M.K.P_dom τSetTy Φ := hΦ_eq ▸ M.dom_closed tGexPhi .nil trivial
    have pos : PosProps_M M.K Φ w := fun _ _ ⟨hex, _⟩ => (hn hex).elim
    have conj : ConjOfPropsFrom_M M.K χ Φ w := fun v _ _ _ =>
      ⟨fun hχ _ _ ⟨hex, _⟩ => (hχ hex).elim,
       fun hall hex =>
         have hg := hall (G_M M.K) (dom_G M) ⟨hex, Or.inl (L_M M v)⟩
         have hng := hall (fun z u => ¬ G_M M.K z u) (dom_negpred M (dom_G M))
           ⟨hex, Or.inr fun _ _ _ => Iff.rfl⟩
         hng hg⟩
    have Pχ : M.K.P_pos χ w := M.Ax1Gen Φ χ hΦ_dom hχ_dom w ⟨pos, conj⟩
    have hχ_ne : χ ≠ (fun _ _ => False) := fun h =>
      Eq.mp (congrFun (congrFun h (Classical.ofNonempty : M.K.D)) w) hn
    have incl : PIncV3_M M.K χ (fun z u => ¬ G_M M.K z u) w :=
      fun _ _ => ⟨hχ_ne, fun y hy hχ hg => hχ ⟨y, hy, hg⟩⟩
    (M.Ax2a (G_M M.K) (dom_G M) w).2
      ⟨L_M M w, M.Ax4 χ (fun z u => ¬ G_M M.K z u) hχ_dom (dom_negpred M (dom_G M)) w ⟨Pχ, incl⟩⟩

theorem MC_M {p : M.K.W → Prop} (hp : M.K.P_dom .prop p) (w : M.K.W) (hpw : p w)
    {v : M.K.W} (hv : M.K.R w v) : p v :=
  let ⟨g, _, hGg⟩ := G_ex_M M w
  let ⟨z, hz, hGz⟩ := G_ex_M M v
  (Th1_M M g w hGg (fun _ => p) (dom_const_prop M hp) hpw v hv).2 z hz hGz

/-- Part A main theorem: in every L-general model of Variant 3 + `Ax1Gen`,
`P_sigma` collapses to `{bot, top}`. -/
theorem Pσ_dichotomy (p : M.K.W → Prop) (hp : M.K.P_dom .prop p) :
    p = (fun _ => False) ∨ p = (fun _ => True) := by
  by_cases h1 : ∃ w₁, p w₁
  · by_cases h2 : ∃ w₂, ¬ p w₂
    · obtain ⟨w₁, hw₁⟩ := h1
      obtain ⟨w₂, hw₂⟩ := h2
      obtain ⟨g, _, hGg⟩ := G_ex_M M w₂
      have Eg : E_M M.K g w₂ := hGg (E_M M.K) (dom_E M) (M.Ax3 w₂)
      let φ : M.K.D → M.K.W → Prop := fun _ => p
      have hφ_dom : M.K.P_dom τTy φ := dom_const_prop M hp
      have hφ_ne : φ ≠ (fun _ _ => False) := fun heq =>
        Eq.mp (congrFun (congrFun heq (Classical.ofNonempty : M.K.D)) w₁) hw₁
      have hnotp : ∀ v, M.K.R w₂ v → ¬ p v := fun v hv =>
        MC_M M (dom_neg_prop M hp) w₂ hw₂ hv
      have hess : EssV3_M M.K φ g w₂ := fun _ _ _ v hv =>
        ⟨hφ_ne, fun _ _ hpv => (hnotp v hv hpv).elim⟩
      obtain ⟨v, hv⟩ := Serial_M M w₂
      obtain ⟨_, _, hpv⟩ := Eg φ hφ_dom hess v hv
      exact (hnotp v hv hpv).elim
    · right; funext w; apply propext
      exact ⟨fun _ => trivial, fun _ => Classical.byContradiction fun hn => h2 ⟨w, hn⟩⟩
  · left; funext w; apply propext
    exact ⟨fun hw => h1 ⟨w, hw⟩, False.elim⟩

/-- Therefore `everyWorldAnAtom` (`φ_sep`) holds in EVERY L-general model of Variant 3 + `Ax1Gen`. -/
theorem everyWorldAnAtom_holds (w : M.K.W) : eval M.K tEveryWorldAnAtom .nil w := by
  simp only [tEveryWorldAnAtom, tAtom, eval, eval_tEx, eval_tEM, eval_tDM, lookup_here]
  intro v
  have htop_dom : M.K.P_dom .prop (fun _ => True) := by
    have heq : (fun (_ : M.K.W) => True) = eval M.K tTop .nil := by
      funext _; apply propext; simp only [eval_tTop]
    exact heq ▸ M.dom_closed tTop .nil trivial
  refine ⟨fun _ => True, htop_dom, ⟨⟨⟨v, trivial⟩, ?_⟩, trivial⟩⟩
  rintro ⟨u, -, q, hq, hnq, v', hqv', -⟩
  rcases Pσ_dichotomy M q hq with hbot | htop
  · subst hbot; exact hqv'
  · subst htop; exact hnq trivial

end PartA_V3

/-! ### Part A for Variant 3' + `Ax1GenTwo` (`LGeneralModelV3Prime`) -/

structure LGeneralModelV3Prime where
  K : KripkeBase
  dom_ind : ∀ x : K.D, K.P_dom .ind x
  dom_closed : ∀ {Γ : List Ty} {α : Ty} (t : Term Γ α) (env : Env K.W K.D Γ),
    EnvInDom K.P_dom env → K.P_dom α (eval K t env)
  Ax1 : ∀ φ ψ : K.D → K.W → Prop, K.P_dom τTy φ → K.P_dom τTy ψ →
    ∀ w, K.P_pos φ w ∧ K.P_pos ψ w → K.P_pos (fun x u => φ x u ∧ ψ x u) w
  Ax2a : ∀ φ : K.D → K.W → Prop, K.P_dom τTy φ →
    ∀ w, (K.P_pos φ w ∨ K.P_pos (fun x u => ¬ φ x u) w) ∧
         ¬ (K.P_pos φ w ∧ K.P_pos (fun x u => ¬ φ x u) w)
  Ax2b : ∀ φ : K.D → K.W → Prop, K.P_dom τTy φ →
    ∀ w, K.P_pos φ w → ∀ v, K.R w v → K.P_pos φ v
  Ax3 : ∀ w, K.P_pos (E_M K) w
  Ax4 : ∀ φ ψ : K.D → K.W → Prop, K.P_dom τTy φ → K.P_dom τTy ψ →
    ∀ w, K.P_pos φ w ∧ PIncPlain_M K φ ψ w → K.P_pos ψ w
  Ax1GenTwo : ∀ (Φ : (K.D → K.W → Prop) → K.W → Prop) (φ : K.D → K.W → Prop),
    K.P_dom τSetTy Φ → K.P_dom τTy φ →
    ∀ w, TwoMembers_M K Φ w ∧ PosProps_M K Φ w ∧ ConjOfPropsFrom_M K φ Φ w → K.P_pos φ w

section PartA_V3Prime
variable (M : LGeneralModelV3Prime)

private theorem dom_top' : M.K.P_dom τTy (fun _ _ => True) := by
  have heq : (fun (_ : M.K.D) (_ : M.K.W) => True) = eval M.K (.lam (α := .ind) tTop) .nil := by
    funext _ _; apply propext; simp [eval]
  exact heq ▸ M.dom_closed (.lam (α := .ind) tTop) .nil trivial

private theorem dom_negpred' {φ : M.K.D → M.K.W → Prop} (hφ : M.K.P_dom τTy φ) :
    M.K.P_dom τTy (fun x w => ¬ φ x w) := by
  have heq : (fun x w => ¬ φ x w) = eval M.K (tNegPred (.var .here)) (.cons φ .nil) := rfl
  exact heq ▸ M.dom_closed (tNegPred (.var .here)) (.cons φ .nil) ⟨hφ, trivial⟩

private theorem dom_Ppos' : M.K.P_dom τSetTy M.K.P_pos := M.dom_closed .P_pos .nil trivial
private theorem dom_G' : M.K.P_dom τTy (G_M M.K) :=
  (eval_tG_eq M.K .nil).symm ▸ M.dom_closed tG .nil trivial
private theorem dom_E' : M.K.P_dom τTy (E_M M.K) :=
  (eval_tE_V3_eq M.K M.dom_ind .nil).symm ▸ M.dom_closed tE_V3 .nil trivial
private theorem dom_const_prop' {p : M.K.W → Prop} (hp : M.K.P_dom .prop p) :
    M.K.P_dom τTy (fun _ => p) := by
  have heq : (fun (_ : M.K.D) => p) = eval M.K (tConstProp (Γ := [])) (.cons p .nil) := rfl
  exact heq ▸ M.dom_closed (tConstProp (Γ := [])) (.cons p .nil) ⟨hp, trivial⟩
private theorem dom_neg_prop' {p : M.K.W → Prop} (hp : M.K.P_dom .prop p) :
    M.K.P_dom .prop (fun w => ¬ p w) := by
  have heq : (fun w => ¬ p w) = eval M.K (tNegProp (Γ := [])) (.cons p .nil) := rfl
  exact heq ▸ M.dom_closed (tNegProp (Γ := [])) (.cons p .nil) ⟨hp, trivial⟩

theorem Serial_V3Prime (w : M.K.W) : ∃ v, M.K.R w v :=
  Classical.byContradiction fun dead =>
    have all : ∀ ψ, M.K.P_dom τTy ψ → M.K.P_pos ψ w := fun ψ hψ =>
      M.Ax4 (E_M M.K) ψ (dom_E' M) hψ w ⟨M.Ax3 w, fun v hv => absurd ⟨v, hv⟩ dead⟩
    (M.Ax2a (fun _ _ => True) (dom_top' M) w).2
      ⟨all _ (dom_top' M), all _ (dom_negpred' M (dom_top' M))⟩

theorem PTop_V3Prime (w : M.K.W) : M.K.P_pos (fun _ _ => True) w :=
  M.Ax4 (E_M M.K) (fun _ _ => True) (dom_E' M) (dom_top' M) w
    ⟨M.Ax3 w, fun _ _ _ _ _ => trivial⟩

theorem L_Two_V3Prime (w : M.K.W) : M.K.P_pos (G_M M.K) w :=
  Classical.byCases (p := TwoMembers_M M.K M.K.P_pos w)
    (fun htwo =>
      M.Ax1GenTwo M.K.P_pos (G_M M.K) (dom_Ppos' M) (dom_G' M) w
        ⟨htwo, fun _ _ h => h, fun _ _ _ _ => Iff.rfl⟩)
    (fun hno =>
      have one : ∀ φ, M.K.P_dom τTy φ → M.K.P_pos φ w → φ = (fun _ _ => True) := fun φ hφ hP =>
        Classical.byContradiction fun hne =>
          hno ⟨φ, (fun _ _ => True), hφ, dom_top' M, hP, PTop_V3Prime M w, hne⟩
      have Gw : ∀ x, G_M M.K x w := fun x φ hφ hP => by rw [one φ hφ hP]; trivial
      (M.Ax2a (G_M M.K) (dom_G' M) w).1.elim id (fun hnG =>
        have h := congrFun (congrFun (one _ (dom_negpred' M (dom_G' M)) hnG)
          (Classical.ofNonempty : M.K.D)) w
        absurd (Gw Classical.ofNonempty) (Eq.mpr h trivial)))

theorem Th4_Two_V3Prime (w : M.K.W) : ∃ v, M.K.R w v ∧ ∃ x, M.K.exAt x v ∧ G_M M.K x v :=
  Classical.byContradiction fun hn =>
    (M.Ax2a (G_M M.K) (dom_G' M) w).2
      ⟨L_Two_V3Prime M w,
       M.Ax4 (G_M M.K) (fun z u => ¬ G_M M.K z u) (dom_G' M) (dom_negpred' M (dom_G' M)) w
         ⟨L_Two_V3Prime M w, fun v hv y hy hg _ => hn ⟨v, hv, y, hy, hg⟩⟩⟩

theorem Th1_V3Prime (x : M.K.D) (w : M.K.W) (hG : G_M M.K x w) : EssV3_M M.K (G_M M.K) x w := by
  intro ψ hψ hψx v hv
  have posψ : M.K.P_pos ψ w := Classical.byContradiction fun hn =>
    have hnp : M.K.P_pos (fun z u => ¬ ψ z u) w := (M.Ax2a ψ hψ w).1.resolve_left hn
    hG _ (dom_negpred' M hψ) hnp hψx
  refine ⟨fun heq => ?_, fun y _ hGy => hGy ψ hψ (M.Ax2b ψ hψ w posψ v hv)⟩
  exact Eq.mp (congrFun (congrFun heq x) w) hG

theorem G_ex_V3Prime (w : M.K.W) : ∃ x, M.K.exAt x w ∧ G_M M.K x w :=
  Classical.byContradiction fun hn =>
    let χ : M.K.D → M.K.W → Prop := fun _ u => ¬ ∃ y, M.K.exAt y u ∧ G_M M.K y u
    have hχ_eq : χ = eval M.K tGexChi .nil := (eval_tGexChi_eq M.K M.dom_ind).symm
    have hχ_dom : M.K.P_dom τTy χ := hχ_eq ▸ M.dom_closed tGexChi .nil trivial
    let ⟨v, _, x, _, hGx⟩ := Th4_Two_V3Prime M w
    have hχ_ne : χ ≠ (fun _ _ => False) := fun h =>
      Eq.mp (congrFun (congrFun h (Classical.ofNonempty : M.K.D)) w) hn
    have hTh2 : ∀ u, M.K.R v u → ∃ y, M.K.exAt y u ∧ G_M M.K y u := fun u hu =>
      hGx (E_M M.K) (dom_E' M) (M.Ax3 v) (G_M M.K) (dom_G' M) (Th1_V3Prime M x v hGx) u hu
    have hess : EssV3_M M.K χ x v := fun _ _ _ u hu =>
      ⟨hχ_ne, fun _ _ hχ => (hχ (hTh2 u hu)).elim⟩
    have hEx : E_M M.K x v := hGx (E_M M.K) (dom_E' M) (M.Ax3 v)
    let ⟨u, hu⟩ := Serial_V3Prime M v
    let ⟨_, _, hχu⟩ := hEx χ hχ_dom hess u hu
    hχu (hTh2 u hu)

theorem MC_V3Prime {p : M.K.W → Prop} (hp : M.K.P_dom .prop p) (w : M.K.W) (hpw : p w)
    {v : M.K.W} (hv : M.K.R w v) : p v :=
  let ⟨g, _, hGg⟩ := G_ex_V3Prime M w
  let ⟨z, hz, hGz⟩ := G_ex_V3Prime M v
  (Th1_V3Prime M g w hGg (fun _ => p) (dom_const_prop' M hp) hpw v hv).2 z hz hGz

theorem Pσ_dichotomy_V3Prime (p : M.K.W → Prop) (hp : M.K.P_dom .prop p) :
    p = (fun _ => False) ∨ p = (fun _ => True) := by
  by_cases h1 : ∃ w₁, p w₁
  · by_cases h2 : ∃ w₂, ¬ p w₂
    · obtain ⟨w₁, hw₁⟩ := h1
      obtain ⟨w₂, hw₂⟩ := h2
      obtain ⟨g, _, hGg⟩ := G_ex_V3Prime M w₂
      have Eg : E_M M.K g w₂ := hGg (E_M M.K) (dom_E' M) (M.Ax3 w₂)
      let φ : M.K.D → M.K.W → Prop := fun _ => p
      have hφ_dom : M.K.P_dom τTy φ := dom_const_prop' M hp
      have hφ_ne : φ ≠ (fun _ _ => False) := fun heq =>
        Eq.mp (congrFun (congrFun heq (Classical.ofNonempty : M.K.D)) w₁) hw₁
      have hnotp : ∀ v, M.K.R w₂ v → ¬ p v := fun v hv =>
        MC_V3Prime M (dom_neg_prop' M hp) w₂ hw₂ hv
      have hess : EssV3_M M.K φ g w₂ := fun _ _ _ v hv =>
        ⟨hφ_ne, fun _ _ hpv => (hnotp v hv hpv).elim⟩
      obtain ⟨v, hv⟩ := Serial_V3Prime M w₂
      obtain ⟨_, _, hpv⟩ := Eg φ hφ_dom hess v hv
      exact (hnotp v hv hpv).elim
    · right; funext w; apply propext
      exact ⟨fun _ => trivial, fun _ => Classical.byContradiction fun hn => h2 ⟨w, hn⟩⟩
  · left; funext w; apply propext
    exact ⟨fun hw => h1 ⟨w, hw⟩, False.elim⟩

theorem everyWorldAnAtom_holds_V3Prime (w : M.K.W) : eval M.K tEveryWorldAnAtom .nil w := by
  simp only [tEveryWorldAnAtom, tAtom, eval, eval_tEx, eval_tEM, eval_tDM, lookup_here]
  intro v
  have htop_dom : M.K.P_dom .prop (fun _ => True) := by
    have heq : (fun (_ : M.K.W) => True) = eval M.K tTop .nil := by
      funext _; apply propext; simp only [eval_tTop]
    exact heq ▸ M.dom_closed tTop .nil trivial
  refine ⟨fun _ => True, htop_dom, ⟨⟨⟨v, trivial⟩, ?_⟩, trivial⟩⟩
  rintro ⟨u, -, q, hq, hnq, v', hqv', -⟩
  rcases Pσ_dichotomy_V3Prime M q hq with hbot | htop
  · subst hbot; exact hqv'
  · subst htop; exact hnq trivial

end PartA_V3Prime

/-! ### Part B: Choice Sentence `theta_AC` in Standard HOL and 1-World Fraenkel-Mostowski Model `M_FM` -/

theorem eval_tThetaAC (K : KripkeBase) (w : K.W) :
    eval K tThetaAC .nil w ↔
      ∀ (Req : K.D → K.D → K.W → Prop), K.P_dom relTy Req →
        ((∀ x, K.P_dom .ind x → Req x x w) ∧
         (∀ x, K.P_dom .ind x → ∀ y, K.P_dom .ind y → Req x y w → Req y x w) ∧
         (∀ x, K.P_dom .ind x → ∀ y, K.P_dom .ind y → ∀ z, K.P_dom .ind z →
           Req x y w → Req y z w → Req x z w)) →
        ∃ (S : K.D → K.W → Prop), K.P_dom τTy S ∧
          ∀ x, K.P_dom .ind x →
            ∃ y, K.P_dom .ind y ∧ Req x y w ∧ S y w ∧
              ∀ z, K.P_dom .ind z → Req x z w → S z w → z = y := by
  simp only [tThetaAC, tIsEquiv, tIsSelector, eval, eval_tImp, eval_tEx, lookup_here, lookup_there]
  constructor
  · intro h Req hReq ⟨hrefl, hsymm, htrans⟩
    obtain ⟨S, hS, hsel⟩ := h Req hReq
      ⟨hrefl, hsymm, fun x hx y hy z hz ⟨hxy, hyz⟩ => htrans x hx y hy z hz hxy hyz⟩
    refine ⟨S, hS, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy, hSy, huniq⟩ := hsel x hx
    exact ⟨y, hy, hxy, hSy, fun z hz hxz hSz => huniq z hz ⟨hxz, hSz⟩⟩
  · intro h Req hReq ⟨hrefl, hsymm, htrans⟩
    obtain ⟨S, hS, hsel⟩ := h Req hReq
      ⟨hrefl, hsymm, fun x hx y hy z hz hxy hyz => htrans x hx y hy z hz ⟨hxy, hyz⟩⟩
    refine ⟨S, hS, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy, hSy, huniq⟩ := hsel x hx
    exact ⟨y, hy, hxy, hSy, fun z hz ⟨hxz, hSz⟩ => huniq z hz hxz hSz⟩

/-- In EVERY standard HOL model (`P_dom _ _ := True`), `theta_AC` holds via `Classical.choose`. -/
theorem theta_AC_standard (K : KripkeBase) (hstd : ∀ α (x : FullDom K.W K.D α), K.P_dom α x)
    (w : K.W) : eval K tThetaAC .nil w := by
  rw [eval_tThetaAC]
  intro Req _ ⟨hrefl, hsymm, htrans⟩
  let pick : K.D → K.D := fun x => Classical.choose (⟨x, hrefl x (hstd .ind x)⟩ : ∃ z, Req x z w)
  have pick_rel : ∀ x, Req x (pick x) w := fun x =>
    Classical.choose_spec (⟨x, hrefl x (hstd .ind x)⟩ : ∃ z, Req x z w)
  have pick_cong : ∀ x y, Req x y w → pick x = pick y := fun x y hxy => by
    have heq : (fun z => Req x z w) = (fun z => Req y z w) := funext fun z => propext
      ⟨fun hxz => htrans y (hstd .ind y) x (hstd .ind x) z (hstd .ind z)
          (hsymm x (hstd .ind x) y (hstd .ind y) hxy) hxz,
       fun hyz => htrans x (hstd .ind x) y (hstd .ind y) z (hstd .ind z) hxy hyz⟩
    simp only [pick, heq]
  let S : K.D → K.W → Prop := fun y _ => y = pick y
  refine ⟨S, hstd τTy S, fun x _ => ?_⟩
  have hxp : Req x (pick x) w := pick_rel x
  have hpp : pick x = pick (pick x) := pick_cong x (pick x) hxp
  refine ⟨pick x, hstd .ind (pick x), hxp, ?_, fun z _ hxz hSz => ?_⟩
  · show pick x = pick (pick x)
    exact hpp
  · have hzeq : z = pick z := hSz
    exact hzeq.trans (pick_cong x z hxz).symm

/-! #### 1-World Fraenkel-Mostowski Model `M_FM` over `D = Option (Nat x Bool)` -/

abbrev D_FM := Option (Nat × Bool)
abbrev Flip := Nat → Bool

def actD (π : Flip) : D_FM → D_FM
  | none => none
  | some (n, b) => some (n, b ^^ π n)

def suppD : D_FM → Nat
  | none => 0
  | some (n, _) => n + 1

def above (N : Nat) (π : Flip) : Prop := ∀ k, k < N → π k = false

def singleFlip (n : Nat) : Flip := fun k => decide (k = n)

theorem singleFlip_above (N : Nat) : above N (singleFlip N) := by
  intro k hk; simp [singleFlip, Nat.ne_of_lt hk]

def act (π : Flip) : (α : Ty) → FullDom Unit D_FM α → FullDom Unit D_FM α
  | .ind, d => actD π d
  | .prop, p => p
  | .arr α β, f => fun x => act π β (f (act π α x))

theorem xor_xor_bool (a b : Bool) : ((a ^^ b) ^^ b) = a := by cases a <;> cases b <;> rfl

theorem xor_comm_bool (a b c : Bool) : ((a ^^ b) ^^ c) = ((a ^^ c) ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem act_inv (π : Flip) : ∀ (α : Ty) (x : FullDom Unit D_FM α), act π α (act π α x) = x
  | .ind, none => rfl
  | .ind, some (n, b) => by simp only [act, actD]; rw [xor_xor_bool]
  | .prop, _ => rfl
  | .arr α β, f => by
    funext x; simp only [act]
    rw [act_inv π α x, act_inv π β (f x)]

theorem act_comm (π₁ π₂ : Flip) :
    ∀ (α : Ty) (x : FullDom Unit D_FM α), act π₁ α (act π₂ α x) = act π₂ α (act π₁ α x)
  | .ind, none => rfl
  | .ind, some (n, b) => by simp only [act, actD]; rw [xor_comm_bool]
  | .prop, _ => rfl
  | .arr α β, f => by
    funext x; simp only [act]
    rw [act_comm π₁ π₂ α x, act_comm π₁ π₂ β]

theorem actD_above_supp (d : D_FM) (π : Flip) (h : above (suppD d) π) : actD π d = d := by
  cases d with
  | none => rfl
  | some nb =>
    rcases nb with ⟨n, b⟩
    have hn : π n = false := h n (Nat.lt_succ_self n)
    simp [actD, hn]

def FMRel : (α : Ty) →
    (FullDom Unit D_FM α → Prop) × (FullDom Unit D_FM α → FullDom Unit D_FM α → Prop)
  | .ind => (fun _ => True, fun x y => x = y)
  | .prop => (fun _ => True, fun p q => p = q)
  | .arr α β =>
    let domα := (FMRel α).1
    let eqα := (FMRel α).2
    let domβ := (FMRel β).1
    let eqβ := (FMRel β).2
    (fun f =>
       (∀ x, domα x → domβ (f x)) ∧
       (∀ x y, domα x → domα y → eqα x y → eqβ (f x) (f y)) ∧
       (∃ N : Nat, ∀ π : Flip, above N π → ∀ x, domα x → eqβ (act π β (f (act π α x))) (f x)),
     fun f g => ∀ x, domα x → eqβ (f x) (g x))

def FSupp (α : Ty) : FullDom Unit D_FM α → Prop := (FMRel α).1

theorem eqDom_FSupp : ∀ (α : Ty) (x y : FullDom Unit D_FM α),
    eqDom FSupp α x y ↔ (FMRel α).2 x y
  | .ind, _, _ => Iff.rfl
  | .prop, _, _ => Iff.rfl
  | .arr α β, f, g => by
    simp only [eqDom, FMRel]
    constructor
    · intro h x hx; exact (eqDom_FSupp β (f x) (g x)).1 (h x hx)
    · intro h x hx; exact (eqDom_FSupp β (f x) (g x)).2 (h x hx)

def hasSupp (α : Ty) (x : FullDom Unit D_FM α) (N : Nat) : Prop :=
  ∀ π : Flip, above N π → eqDom FSupp α (act π α x) x

theorem fsupp_hasSupp : ∀ (α : Ty) (x : FullDom Unit D_FM α), FSupp α x → ∃ N, hasSupp α x N
  | .ind, d, _ => ⟨suppD d, fun π h => actD_above_supp d π h⟩
  | .prop, _, _ => ⟨0, fun _ _ => rfl⟩
  | .arr α β, _f, ⟨_, _, N, hN⟩ => ⟨N, fun π hπ => (eqDom_FSupp (.arr α β) _ _).2 fun x hx =>
      hN π hπ x hx⟩

theorem eqDom_refl : ∀ (α : Ty) (x : FullDom Unit D_FM α), FSupp α x → eqDom FSupp α x x
  | .ind, _, _ => rfl
  | .prop, _, _ => rfl
  | .arr _ β, f, ⟨hpres, _, _⟩ => fun x hx => eqDom_refl β (f x) (hpres x hx)

theorem eqDom_symm : ∀ (α : Ty) (x y : FullDom Unit D_FM α),
    eqDom FSupp α x y → eqDom FSupp α y x
  | .ind, _, _, h => h.symm
  | .prop, _, _, h => h.symm
  | .arr _ β, _, _, h => fun x hx => eqDom_symm β _ _ (h x hx)

theorem eqDom_trans : ∀ (α : Ty) (x y z : FullDom Unit D_FM α),
    eqDom FSupp α x y → eqDom FSupp α y z → eqDom FSupp α x z
  | .ind, _, _, _, h1, h2 => h1.trans h2
  | .prop, _, _, _, h1, h2 => h1.trans h2
  | .arr _ β, _, _, _, h1, h2 => fun x hx => eqDom_trans β _ _ _ (h1 x hx) (h2 x hx)

theorem fsupp_and_eqDom_act (π : Flip) :
    ∀ (α : Ty),
      (∀ x, FSupp α x → FSupp α (act π α x)) ∧
      (∀ x y, eqDom FSupp α x y → eqDom FSupp α (act π α x) (act π α y))
  | .ind => ⟨fun _ _ => trivial, fun _ _ h => congrArg (actD π) h⟩
  | .prop => ⟨fun _ _ => trivial, fun _ _ h => h⟩
  | .arr α β => by
    have ⟨ih_fsα, ih_eqα⟩ := fsupp_and_eqDom_act π α
    have ⟨ih_fsβ, ih_eqβ⟩ := fsupp_and_eqDom_act π β
    refine ⟨?_, ?_⟩
    · rintro f ⟨h1, h2, N, hN⟩
      refine ⟨fun x hx => ih_fsβ _ (h1 _ (ih_fsα _ hx)),
              fun x y hx hy hxy => (eqDom_FSupp β _ _).1
                (ih_eqβ _ _ ((eqDom_FSupp β _ _).2
                  (h2 _ _ (ih_fsα _ hx) (ih_fsα _ hy)
                    ((eqDom_FSupp α _ _).1 (ih_eqα _ _ ((eqDom_FSupp α x y).2 hxy)))))),
              N, fun π' hπ' x hx => ?_⟩
      have hcomm : act π' β (act π (.arr α β) f (act π' α x)) =
          act π (.arr α β) (act π' (.arr α β) f) x :=
        congrFun (act_comm π' π (.arr α β) f) x
      rw [hcomm]
      exact (eqDom_FSupp β _ _).1
        (ih_eqβ _ _ ((eqDom_FSupp β _ _).2 (hN π' hπ' (act π α x) (ih_fsα _ hx))))
    · intro f g hfg x hx
      exact ih_eqβ _ _ (hfg (act π α x) (ih_fsα _ hx))

theorem fsupp_act {π : Flip} {α : Ty} {x : FullDom Unit D_FM α} (hx : FSupp α x) :
    FSupp α (act π α x) := (fsupp_and_eqDom_act π α).1 x hx

theorem eqDom_act {π : Flip} {α : Ty} {x y : FullDom Unit D_FM α} (h : eqDom FSupp α x y) :
    eqDom FSupp α (act π α x) (act π α y) := (fsupp_and_eqDom_act π α).2 x y h

abbrev K_FM : KripkeBase where
  W := Unit
  D := D_FM
  R := fun _ _ => True
  exAt := fun _ _ => True
  P_pos := fun φ _ => φ none ()
  P_dom := FSupp

def actEnv (π : Flip) : {Γ : List Ty} → Env K_FM.W K_FM.D Γ → Env K_FM.W K_FM.D Γ
  | [], .nil => .nil
  | _ :: _, .cons x env => .cons (act π _ x) (actEnv π env)

theorem actEnv_lookup (π : Flip) :
    ∀ {Γ : List Ty} {α : Ty} (env : Env K_FM.W K_FM.D Γ) (m : Mem α Γ),
      (actEnv π env).lookup m = act π α (env.lookup m)
  | _ :: _, _, .cons _ _, .here => rfl
  | _ :: _, _, .cons _ env, .there m => actEnv_lookup π env m

theorem envInDom_lookup {W D : Type} {P_dom : (α : Ty) → FullDom W D α → Prop} :
    ∀ {Γ : List Ty} {α : Ty} {env : Env W D Γ}, EnvInDom P_dom env → (m : Mem α Γ) →
      P_dom α (env.lookup m)
  | _ :: _, _, .cons _ _, h, .here => h.1
  | _ :: _, _, .cons _ _, h, .there m => envInDom_lookup h.2 m

theorem envInDom_act (π : Flip) :
    ∀ {Γ : List Ty} {env : Env K_FM.W K_FM.D Γ}, EnvInDom FSupp env → EnvInDom FSupp (actEnv π env)
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, h => And.intro (fsupp_act h.1) (envInDom_act π h.2)

def EqEnv {Γ : List Ty} (env₁ env₂ : Env K_FM.W K_FM.D Γ) : Prop :=
  ∀ {α : Ty} (m : Mem α Γ), eqDom FSupp α (env₁.lookup m) (env₂.lookup m)

theorem eqEnv_cons {Γ : List Ty} {α : Ty} {x₁ x₂ : FullDom K_FM.W K_FM.D α}
    {env₁ env₂ : Env K_FM.W K_FM.D Γ} (hx : eqDom FSupp α x₁ x₂) (henv : EqEnv env₁ env₂) :
    EqEnv (.cons x₁ env₁) (.cons x₂ env₂) := fun m => by
  cases m with
  | here => exact hx
  | there m' => exact henv m'

theorem env_above_supp :
    ∀ {Γ : List Ty} (env : Env K_FM.W K_FM.D Γ), EnvInDom FSupp env →
      ∃ N : Nat, ∀ {α : Ty} (m : Mem α Γ) (π : Flip), above N π →
        eqDom FSupp α (act π α (env.lookup m)) (env.lookup m)
  | [], .nil, _ => ⟨0, fun m => nomatch m⟩
  | α :: _, .cons x env, h => by
    obtain ⟨Nx, hNx⟩ := fsupp_hasSupp α x h.1
    obtain ⟨Nenv, hNenv⟩ := env_above_supp env h.2
    refine ⟨max Nx Nenv, fun {β} m π hπ => ?_⟩
    cases m with
    | here => exact hNx π (fun k hk => hπ k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)))
    | there m' => exact hNenv m' π (fun k hk => hπ k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)))

/-- Fundamental Theorem of FM Supports:
Every L-term with finitely supported parameters denotes in `FSupp`, respects `eqDom`,
and is equivariant under all flips `π`. -/
theorem eval_fm_props :
    ∀ {Γ : List Ty} {α : Ty} (t : Term Γ α),
      (∀ (env : Env K_FM.W K_FM.D Γ), EnvInDom FSupp env → FSupp α (eval K_FM t env)) ∧
      (∀ (env₁ env₂ : Env K_FM.W K_FM.D Γ),
        EnvInDom FSupp env₁ → EnvInDom FSupp env₂ → EqEnv env₁ env₂ →
        eqDom FSupp α (eval K_FM t env₁) (eval K_FM t env₂)) ∧
      (∀ (π : Flip) (env : Env K_FM.W K_FM.D Γ),
        EnvInDom FSupp env →
        eqDom FSupp α (act π α (eval K_FM t env)) (eval K_FM t (actEnv π env)))
  | _, _, .var m => ⟨
      fun _ henv => envInDom_lookup henv m,
      fun _ _ _ _ heq => heq m,
      fun π env henv => by
        simp only [eval]
        rw [actEnv_lookup]
        exact eqDom_refl _ _ (fsupp_act (envInDom_lookup henv m))⟩
  | Γ, .arr α β, .lam body => by
    have ⟨ih_fs, ih_cg, ih_eq⟩ := eval_fm_props body
    refine ⟨?_, ?_, ?_⟩
    · intro env henv
      refine ⟨fun x hx => ih_fs (.cons x env) (And.intro hx henv),
              fun x y hx hy hxy => (eqDom_FSupp β _ _).1
                (ih_cg (.cons x env) (.cons y env) (And.intro hx henv) (And.intro hy henv)
                  (eqEnv_cons ((eqDom_FSupp α x y).2 hxy)
                    (fun m => eqDom_refl _ _ (envInDom_lookup henv m)))),
              ?_⟩
      obtain ⟨N, hN⟩ := env_above_supp env henv
      refine ⟨N, fun π hπ x hx => ?_⟩
      have h1 : eqDom FSupp β (act π β (eval K_FM body (.cons (act π α x) env)))
          (eval K_FM body (.cons x (actEnv π env))) := by
        have hstep := ih_eq π (.cons (act π α x) env) (And.intro (fsupp_act hx) henv)
        have hcons : actEnv π (.cons (act π α x) env) = .cons (act π α (act π α x)) (actEnv π env) := rfl
        rw [hcons, act_inv] at hstep
        exact hstep
      have h2 : eqDom FSupp β (eval K_FM body (.cons x (actEnv π env)))
          (eval K_FM body (.cons x env)) := by
        apply ih_cg (.cons x (actEnv π env)) (.cons x env)
          (And.intro hx (envInDom_act π henv)) (And.intro hx henv)
        apply eqEnv_cons (eqDom_refl α x hx)
        intro _ m
        rw [actEnv_lookup]
        exact hN m π hπ
      exact (eqDom_FSupp β _ _).1 (eqDom_trans β _ _ _ h1 h2)
    · intro env₁ env₂ h1 h2 heq x hx
      exact ih_cg (.cons x env₁) (.cons x env₂) (And.intro hx h1) (And.intro hx h2)
        (eqEnv_cons (eqDom_refl α x hx) heq)
    · intro π env henv x hx
      have hstep := ih_eq π (.cons (act π α x) env) (And.intro (fsupp_act hx) henv)
      have hcons : actEnv π (.cons (act π α x) env) = .cons (act π α (act π α x)) (actEnv π env) := rfl
      rw [hcons, act_inv] at hstep
      exact hstep
  | _, _, .app f a => by
    have ⟨ih_fsf, ih_cgf, ih_eqf⟩ := eval_fm_props f
    have ⟨ih_fsa, ih_cga, ih_eqa⟩ := eval_fm_props a
    refine ⟨?_, ?_, ?_⟩
    · intro env henv
      exact (ih_fsf env henv).1 (eval K_FM a env) (ih_fsa env henv)
    · intro env₁ env₂ h1 h2 heq
      have hfa1 : eqDom FSupp _ (eval K_FM f env₁ (eval K_FM a env₁))
          (eval K_FM f env₂ (eval K_FM a env₁)) :=
        ih_cgf env₁ env₂ h1 h2 heq (eval K_FM a env₁) (ih_fsa env₁ h1)
      have hfa2 : eqDom FSupp _ (eval K_FM f env₂ (eval K_FM a env₁))
          (eval K_FM f env₂ (eval K_FM a env₂)) :=
        (eqDom_FSupp _ _ _).2 ((ih_fsf env₂ h2).2.1 _ _ (ih_fsa env₁ h1) (ih_fsa env₂ h2)
          ((eqDom_FSupp _ _ _).1 (ih_cga env₁ env₂ h1 h2 heq)))
      exact eqDom_trans _ _ _ _ hfa1 hfa2
    · intro π env henv
      have ha_act : FSupp _ (act π _ (eval K_FM a env)) := fsupp_act (ih_fsa env henv)
      have hact_f : eqDom FSupp _
          (act π _ (eval K_FM f env (eval K_FM a env)))
          (eval K_FM f (actEnv π env) (act π _ (eval K_FM a env))) := by
        have hstep := ih_eqf π env henv (act π _ (eval K_FM a env)) ha_act
        simp only [act] at hstep
        rw [act_inv] at hstep
        exact hstep
      have harg : eqDom FSupp _
          (eval K_FM f (actEnv π env) (act π _ (eval K_FM a env)))
          (eval K_FM f (actEnv π env) (eval K_FM a (actEnv π env))) :=
        (eqDom_FSupp _ _ _).2
          ((ih_fsf (actEnv π env) (envInDom_act π henv)).2.1 _ _ ha_act
            (ih_fsa (actEnv π env) (envInDom_act π henv))
            ((eqDom_FSupp _ _ _).1 (ih_eqa π env henv)))
      exact eqDom_trans _ _ _ _ hact_f harg
  | _, _, .P_pos => ⟨
      fun _ _ =>
        ⟨fun _ _ => trivial,
         fun φ₁ φ₂ _ _ h => by funext _; exact congrFun (h none trivial) (),
         0, fun π _ φ _ => rfl⟩,
      fun _ _ _ _ _ _ _ => rfl,
      fun π _ _ φ _ => rfl⟩
  | _, _, .exAt => ⟨
      fun _ _ => ⟨fun _ _ => trivial, fun _ _ _ _ _ => rfl, 0, fun _ _ _ _ => rfl⟩,
      fun _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl⟩
  | _, _, .bot => ⟨fun _ _ => trivial, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  | _, _, .neg t => by
    have ⟨_, ih_cg, ih_eq⟩ := eval_fm_props t
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · intro env₁ env₂ h1 h2 heq
      funext w; exact congrArg Not (congrFun (ih_cg env₁ env₂ h1 h2 heq) w)
    · intro π env henv
      funext w; exact congrArg Not (congrFun (ih_eq π env henv) w)
  | _, _, .conj s t => by
    have ⟨_, ih_cgs, ih_eqs⟩ := eval_fm_props s
    have ⟨_, ih_cgt, ih_eqt⟩ := eval_fm_props t
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · intro env₁ env₂ h1 h2 heq
      funext w
      have hs := congrFun (ih_cgs env₁ env₂ h1 h2 heq) w
      have ht := congrFun (ih_cgt env₁ env₂ h1 h2 heq) w
      simp only [eval]
      exact congrArg (fun a => a ∧ _) hs |>.trans (congrArg (And _) ht)
    · intro π env henv
      funext w
      have hs := congrFun (ih_eqs π env henv) w
      have ht := congrFun (ih_eqt π env henv) w
      simp only [act, eval] at hs ht ⊢
      exact congrArg (fun a => a ∧ _) hs |>.trans (congrArg (And _) ht)
  | _, _, .box t => by
    have ⟨_, ih_cg, ih_eq⟩ := eval_fm_props t
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · intro env₁ env₂ h1 h2 heq
      funext w; simp only [eval]; rw [ih_cg env₁ env₂ h1 h2 heq]
    · intro π env henv
      funext w; simp only [act, eval]
      have ht := ih_eq π env henv
      simp only [act] at ht; rw [ht]
  | _, _, .dia t => by
    have ⟨_, ih_cg, ih_eq⟩ := eval_fm_props t
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · intro env₁ env₂ h1 h2 heq
      funext w; simp only [eval]; rw [ih_cg env₁ env₂ h1 h2 heq]
    · intro π env henv
      funext w; simp only [act, eval]
      have ht := ih_eq π env henv
      simp only [act] at ht; rw [ht]
  | _, _, .glob t => by
    have ⟨_, ih_cg, ih_eq⟩ := eval_fm_props t
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · intro env₁ env₂ h1 h2 heq
      funext w; simp only [eval]; rw [ih_cg env₁ env₂ h1 h2 heq]
    · intro π env henv
      funext w; simp only [act, eval]
      have ht := ih_eq π env henv
      simp only [act] at ht; rw [ht]
  | _, _, .primeq α s t => by
    have ⟨_, ih_cgs, ih_eqs⟩ := eval_fm_props s
    have ⟨_, ih_cgt, ih_eqt⟩ := eval_fm_props t
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · intro env₁ env₂ h1 h2 heq
      funext _; apply propext
      have hs := ih_cgs env₁ env₂ h1 h2 heq
      have ht := ih_cgt env₁ env₂ h1 h2 heq
      exact ⟨fun h => eqDom_trans α _ _ _ (eqDom_symm α _ _ hs) (eqDom_trans α _ _ _ h ht),
             fun h => eqDom_trans α _ _ _ hs (eqDom_trans α _ _ _ h (eqDom_symm α _ _ ht))⟩
    · intro π env henv
      funext _; apply propext
      have hs := ih_eqs π env henv
      have ht := ih_eqt π env henv
      constructor
      · intro h
        have hact := eqDom_act (π := π) h
        exact eqDom_trans α _ _ _ (eqDom_symm α _ _ hs) (eqDom_trans α _ _ _ hact ht)
      · intro h
        have h1 : eqDom FSupp α (act π α (eval K_FM s env)) (act π α (eval K_FM t env)) :=
          eqDom_trans α _ _ _ hs (eqDom_trans α _ _ _ h (eqDom_symm α _ _ ht))
        have h2 := eqDom_act (π := π) h1
        rw [act_inv, act_inv] at h2
        exact h2
  | _, _, .all α body => by
    have ⟨_, ih_cg, ih_eq⟩ := eval_fm_props body
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · intro env₁ env₂ h1 h2 heq
      funext w; apply propext
      constructor
      · intro hall x hx
        have hbody := ih_cg (.cons x env₁) (.cons x env₂) (And.intro hx h1) (And.intro hx h2)
          (eqEnv_cons (eqDom_refl α x hx) heq)
        exact Eq.mp (congrFun hbody w) (hall x hx)
      · intro hall x hx
        have hbody := ih_cg (.cons x env₁) (.cons x env₂) (And.intro hx h1) (And.intro hx h2)
          (eqEnv_cons (eqDom_refl α x hx) heq)
        exact Eq.mpr (congrFun hbody w) (hall x hx)
    · intro π env henv
      funext w; apply propext
      constructor
      · intro hall x hx
        have hbody := ih_eq π (.cons (act π α x) env) (And.intro (fsupp_act hx) henv)
        have h' : eval K_FM body (.cons (act π α x) env) w := hall (act π α x) (fsupp_act hx)
        have h'' := Eq.mp (congrFun hbody w) h'
        have hcons : actEnv π (.cons (act π α x) env) = .cons (act π α (act π α x)) (actEnv π env) := rfl
        rw [hcons, act_inv] at h''
        exact h''
      · intro hall x hx
        have hbody := ih_eq π (.cons x env) (And.intro hx henv)
        exact Eq.mpr (congrFun hbody w) (hall (act π α x) (fsupp_act hx))

/-- Verification that `M_FM` is a genuine `LGeneralModelV3` satisfying all Variant 3 + `Ax1Gen` postulates! -/
def M_FM : LGeneralModelV3 where
  K := K_FM
  dom_ind := fun _ => trivial
  dom_closed := fun t env henv => (eval_fm_props t).1 env henv
  Ax1 := fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, h2⟩
  Ax2a := fun φ _ _ => ⟨Classical.em (φ none ()), fun ⟨h1, h2⟩ => h2 h1⟩
  Ax2b := fun _ _ _ h _ _ => h
  Ax3 := fun _ => by
    intro φ hφ hess _ _
    let ψ : D_FM → Unit → Prop := fun z _ => z = none
    have hψ_dom : FSupp τTy ψ := ⟨fun _ _ => trivial, fun _ _ _ _ h => congrArg (fun d _ => d = none) h,
      0, fun π _ z _ => by funext _; apply propext; cases z <;> simp [act, actD, ψ]⟩
    obtain ⟨hneq, himp⟩ := hess ψ hψ_dom rfl () trivial
    have hex : ∃ y, φ y () := Classical.byContradiction fun hno =>
      hneq (funext fun y => funext fun u => by cases u; exact propext ⟨fun h => hno ⟨y, h⟩, False.elim⟩)
    obtain ⟨y, hy⟩ := hex
    have hynone : y = none := himp y trivial hy
    exact ⟨none, trivial, hynone ▸ hy⟩
  Ax4 := fun φ ψ _ _ _ ⟨hP, hinc⟩ => (hinc () trivial).2 none trivial hP
  Ax1Gen := fun Φ φ _ hφ _ ⟨hpos, hconj⟩ =>
    (hconj () trivial none trivial).2 (fun ψ hψ hΦ => hpos ψ hψ hΦ)

/-- Equivalence relation `R_eq_FM` in `M_FM` pairing `(n, false)` with `(n, true)`, and `{none}` singleton. -/
def R_eq_FM : D_FM → D_FM → Unit → Prop := fun x y _ =>
  match x, y with
  | none, none => True
  | some (n, _), some (m, _) => n = m
  | _, _ => False

theorem R_eq_FM_fsupp : FSupp relTy R_eq_FM := by
  refine ⟨fun x _ => ⟨fun _ _ => trivial, fun _ _ _ _ h => by subst h; rfl, 0, fun π _ y _ => ?_⟩,
    fun x y _ _ h => by subst h; intro _ _; rfl, 0, fun π _ x _ y _ => ?_⟩
  · funext u; apply propext
    cases x <;> cases y <;> simp [act, actD, R_eq_FM]
  · funext u; apply propext
    cases x <;> cases y <;> simp [act, actD, R_eq_FM]

theorem R_eq_FM_equiv :
    (∀ x : D_FM, True → R_eq_FM x x ()) ∧
    (∀ x : D_FM, True → ∀ y : D_FM, True → R_eq_FM x y () → R_eq_FM y x ()) ∧
    (∀ x : D_FM, True → ∀ y : D_FM, True → ∀ z : D_FM, True →
      R_eq_FM x y () → R_eq_FM y z () → R_eq_FM x z ()) := by
  refine ⟨fun x _ => ?_, fun x _ y _ h => ?_, fun x _ y _ z _ hxy hyz => ?_⟩
  · cases x <;> simp [R_eq_FM]
  · cases x <;> cases y <;> simp_all [R_eq_FM]
  · cases x <;> cases y <;> cases z <;> simp_all [R_eq_FM]

/-- Part B main theorem: `theta_AC` FAILS in `M_FM` (while holding in every standard HOL model). -/
theorem not_sat_FM_theta_AC : ¬ eval M_FM.K tThetaAC .nil () := by
  intro hev
  have h := (eval_tThetaAC K_FM ()).1 hev
  obtain ⟨S, hS, hsel⟩ := h R_eq_FM R_eq_FM_fsupp R_eq_FM_equiv
  obtain ⟨N, hN⟩ := fsupp_hasSupp τTy S hS
  obtain ⟨y, _, hxy, hSy, huniq⟩ := hsel (some (N, false)) trivial
  cases y with
  | none => simp [R_eq_FM] at hxy
  | some nb =>
    rcases nb with ⟨m, b⟩
    have hm : N = m := by simpa [R_eq_FM] using hxy
    subst hm
    let π : Flip := singleFlip N
    have hπ_above : above N π := singleFlip_above N
    have hS_inv := congrFun (hN π hπ_above (some (N, !b)) trivial) ()
    have hact_eq : actD π (some (N, !b)) = some (N, b) := by
      simp [actD, π, singleFlip]
    have hS_opp : S (some (N, !b)) () := by
      have h1 : act π .prop (S (act π .ind (some (N, !b)))) () = S (some (N, !b)) () := hS_inv
      simp only [act, hact_eq] at h1
      exact h1 ▸ hSy
    have hneq : some (N, !b) = some (N, b) :=
      huniq (some (N, !b)) trivial (by simp [R_eq_FM]) hS_opp
    cases b <;> simp at hneq

end OQ3
