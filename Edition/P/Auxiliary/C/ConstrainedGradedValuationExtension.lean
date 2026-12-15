/- Reading edition
Constructs a supremum of weighted exponential values and uses its bounds to extend a
tensor valuation to a graded valuation satisfying prescribed upper bounds.
-/

module

public import P.Auxiliary.G.GradedFamiliesAndSubadditiveFunctionals
public import P.Auxiliary.F.FiberContractionValuationBounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def copyIndex (B J : Type) (R : LabeledTensor P₀) : LabeledGradedFamily (P₀ ⊕ J) B := ⟨Unit, Unit, R.V, R.X,
    StructuralData.trivialGrading B R.T, Sum.inl ∘ R.y⟩

structure AdmissibleBounds (F : TensorValuation P₀) (𝒲 : Set (LabeledGradedFamily (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : LabeledTensor P₀, R.T ≠ 0 → (copyIndex B J R).Le w.1 → F.val R ≤ w.2

def extensionCandidates (F : TensorValuation P₀) (G : ℝ) (𝒲 : Set (LabeledGradedFamily (P₀ ⊕ J) B × ℝ)) (U :
    LabeledGradedFamily (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : LabeledTensor P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (copyIndex B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def extensionSup (F : TensorValuation P₀) (G : ℝ) (𝒲 : Set (LabeledGradedFamily (P₀ ⊕ J) B × ℝ)) (U :
    LabeledGradedFamily (P₀ ⊕ J) B) : ℝ := sSup (extensionCandidates F G 𝒲 U)

theorem unit_grading_eq_trivialGrading {V : Type} {X : V → Type} (T : StructuralData B Unit Unit V X) : T =
    StructuralData.trivialGrading B (T default default) :=
  funext fun z => funext fun w => by rw [Subsingleton.elim z default, Subsingleton.elim w default]; rfl

theorem gradedOuterProduct_sum_left {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → StructuralData B Z W V X) (U : StructuralData B Z' W' V' X') : gradedOuterProduct (∑ i ∈ s,
        T i) U = ∑ i ∈ s, gradedOuterProduct (T i) U := by
  funext z w x; simp only [gradedOuterProduct, tensorProduct, Finset.sum_apply, sum_mul]

theorem gradedOuterProduct_add_left {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : StructuralData B Z W V X)
    (U : StructuralData B Z' W' V' X') : gradedOuterProduct (S + T) U = gradedOuterProduct S U + gradedOuterProduct T U := by
  funext z w x; simp only [gradedOuterProduct, tensorProduct, Pi.add_apply, add_mul]

variable {F : TensorValuation P₀} {𝒲 : Set (LabeledGradedFamily (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (hGPos3 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (hLabelCondition : AdmissibleBounds F 𝒲)

theorem extensionSup_nonneg (U : LabeledGradedFamily (P₀ ⊕ J) B) : 0 ≤ extensionSup F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem extensionSup_le {U : LabeledGradedFamily (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : LabeledTensor P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (copyIndex B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) : extensionSup F G 𝒲 U ≤ a :=
  Real.sSup_le (fun _ ⟨R, w, hw, h0, H, e⟩ => e ▸ h R w hw h0 H) ha

include p₀ hGPos3 hG hLabelCondition

theorem extensionCandidates_bddAbove (U : LabeledGradedFamily (P₀ ⊕ J) B) : BddAbove (extensionCandidates F G 𝒲 U) := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : LocallyRestricts (StructuralData.trivialGrading B R.T) (Sum.inl ∘ R.y) (gradedOuterProduct U.T w.1.T)
      (Sum.elim U.y w.1.y) := H
  rw [eq_sum_single_entries U.T, gradedOuterProduct_sum_left] at H'
  obtain ⟨S, hS, H'⟩ := H'.decompose_sum2
  have hR : R.T = ∑ i, S i default default :=
    (congrFun (congrFun hS default) default).trans (by simp only [Finset.sum_apply])
  have key := F.val_sum_le_log_card (fun i => S i default default) R.y (s := w.2) (fun i hi => hLabelCondition.bound w hw
    (mkLabeled (S i default default) R.y) hi (LabeledGradedFamily.Le.trans (T :=
        U.withTensor (int_matrix_ext_of_mod_mul_vec i _) * w.1) (by
      have := H' i
      rwa [unit_grading_eq_trivialGrading (S i)] at this) (((U.single_entry_le_one i _).mul_right2 _).trans w.1.one_mul_le))) (hR ▸ h0)
  rw [← hR] at key
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ hGPos3]
  have := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  have e : F.val R ≤ w.2 + F.g R.y * Real.log U.size := key
  linarith

theorem candidate_le_extensionSup {U : LabeledGradedFamily (P₀ ⊕ J) B} (R : LabeledTensor P₀) {w} (hw :
    w ∈ 𝒲) (h0 : R.T ≠ 0) (H : (copyIndex B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ extensionSup F G 𝒲 U :=
  le_csSup (extensionCandidates_bddAbove p₀ hGPos3 hG hLabelCondition U) ⟨R, w, hw, h0, H, rfl⟩

theorem extensionSup_isMonotoneSubadditive : IsMonotoneSubadditive (extensionSup F G 𝒲) where
  nonneg := extensionSup_nonneg
  mono S T h := extensionSup_le (extensionSup_nonneg T) fun R w hw h0 H =>
      candidate_le_extensionSup p₀ hGPos3 hG hLabelCondition R hw h0 (H.trans (h.mul_right2 _))
  add S T T' := by
    refine extensionSup_le (add_nonneg (extensionSup_nonneg _) (extensionSup_nonneg _)) fun R w hw h0 H => ?_
    have H' : LocallyRestricts (StructuralData.trivialGrading B R.T) (Sum.inl ∘ R.y) (gradedOuterProduct (T +
        T') w.1.T) (Sum.elim S.y w.1.y) := H
    rw [gradedOuterProduct_add_left] at H'
    obtain ⟨R₁, R₂, hR, H₁, H₂⟩ := H'.decompose_add2
    rw [unit_grading_eq_trivialGrading R₁] at H₁
    rw [unit_grading_eq_trivialGrading R₂] at H₂
    have hR' : R.T = R₁ default default + R₂ default default := congrFun (congrFun hR default) default
    have b₁ := fun h => candidate_le_extensionSup p₀ hGPos3 hG hLabelCondition (U :=
        S.withTensor T) (mkLabeled (R₁ default default) R.y) hw h H₁
    have b₂ := fun h => candidate_le_extensionSup p₀ hGPos3 hG hLabelCondition (U :=
        S.withTensor T') (mkLabeled (R₂ default default) R.y) hw h H₂
    have e : F.val R = F.val (mkLabeled (R₁ default default + R₂ default default) R.y) :=
      congrArg (fun T => F.val (mkLabeled T R.y)) hR'
    rw [e]
    by_cases h₁ : R₁ default default = 0
    · rw [h₁, zero_add] at hR' ⊢
      exact le_add_of_nonneg_of_le (extensionSup_nonneg _) (b₂ (hR' ▸ h0))
    by_cases h₂ : R₂ default default = 0
    · rw [h₂, add_zero]
      exact le_add_of_le_of_nonneg (b₁ h₁) (extensionSup_nonneg _)
    have := mul_le_mul_of_nonneg_right (F.exp_val_add_le _ _ R.y (hG _ _) hGPos3 h₁ h₂) (Real.exp_pos (-w.2 / G)).le
    linarith [b₁ h₁, b₂ h₂]

theorem extensionSup_one : extensionSup F G 𝒲 1 = 1 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (extensionSup_le zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hLabelCondition.bound w hw R h0 (H.trans w.1.one_mul_le)]) hGPos3.le
  · obtain ⟨w, hw, h0, hs⟩ := hLabelCondition.one
    have H := (LabeledGradedFamily.one_le_height h0).trans w.1.le_one_mul
    refine le_trans ?_ (candidate_le_extensionSup p₀ hGPos3 hG hLabelCondition (mkLabeled (X := fun _ => Unit) (fun _ => 1) Empty.elim) hw
      (fun h => one_ne_zero (congrFun h default)) (LocallyRestricts.trans
        (LocallyRestricts.reindex_pullback (.refl _) id (g := id) (fun v => v.elim) fun _ _ _ => rfl) H))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.nonneg2 _) hGPos3.le))
      (Real.one_le_exp (div_nonneg (neg_nonneg.2 hs) hGPos3.le))

theorem extensionSup_embedded_mul_le (A : LabeledTensor P₀) (U : LabeledGradedFamily (P₀ ⊕ J) B) :
    extensionSup F G 𝒲 (copyIndex B J A * U) ≤ Real.exp (F.val A / G) * extensionSup F G 𝒲 U := by
  refine extensionSup_le (mul_nonneg (Real.exp_pos _).le (extensionSup_nonneg _)) fun R w hw h0 H => ?_
  obtain ⟨R', hRPrimeSpec, H', hle⟩ := exists_restriction_val_le_add F p₀ (H.trans (LabeledGradedFamily.mul_assoc_le ..)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (candidate_le_extensionSup p₀ hGPos3 hG hLabelCondition
      (mkLabeled R' _) hw hRPrimeSpec H') (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add (F.val A / G), ← add_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle hGPos3.le)) (Real.exp_pos _).le

theorem le_extensionSup_embedded_mul (A : LabeledTensor P₀) (hA : A.T ≠ 0) (U : LabeledGradedFamily (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * extensionSup F G 𝒲 U ≤ extensionSup F G 𝒲 (copyIndex B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine extensionSup_le (div_nonneg (extensionSup_nonneg _) (Real.exp_pos _).le) fun R w hw h0 H => ?_
  have H' : (copyIndex B J (mkLabeled (tensorProduct A.T R.T) (Sum.elim A.y R.y))).Le (copyIndex B J A * copyIndex B J R) :=
    LocallyRestricts.reindex_pullback (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id) (fun v _ _ h => h v (by cases v <;> rfl))
      fun _ _ _ => rfl
  have := candidate_le_extensionSup p₀ hGPos3 hG hLabelCondition _ hw (outerProduct_ne_zero hA h0)
      (H'.trans ((H.mul_left2 _).trans (LabeledGradedFamily.le_mul_assoc ..)))
  rwa [val_vectorTimesRow F hA h0, add_div, Real.exp_add, mul_assoc, ← le_div_iff₀' (Real.exp_pos _)] at this

theorem extensionSup_constraint_mul_le {w} (hw : w ∈ 𝒲) (U : LabeledGradedFamily (P₀ ⊕ J) B) :
    extensionSup F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * extensionSup F G 𝒲 U := by
  refine extensionSup_le (mul_nonneg (Real.exp_pos _).le (extensionSup_nonneg _)) fun R w' hw' h0 H => ?_
  obtain ⟨w'', hw'', H', hs⟩ := hLabelCondition.mul w hw w' hw'
  have := candidate_le_extensionSup p₀ hGPos3 hG hLabelCondition R hw'' h0
    (H.trans ((LabeledGradedFamily.mul_assoc_le ..).trans ((LabeledGradedFamily.mul_left_comm_le ..).trans (H'.mul_left2 U))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add (w.2 / G), ← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hGPos3.le))
    (Real.exp_pos _).le

theorem exists_graded_extension_with_bounds : ∃ ψ : GradedValuation (P₀ ⊕ J) B G, ψ.ExtendsTensorValuation F id Sum.inl ∧
    ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := extensionSup_isMonotoneSubadditive p₀ hGPos3 hG hLabelCondition
  have h1 : ∀ U, extensionSup F G 𝒲 (1 * U) = extensionSup F G 𝒲 U := fun U => hm.congr U.one_mul_le U.le_one_mul
  let R : Set (ℝ × LabeledGradedFamily (P₀ ⊕ J) B × ℝ × LabeledGradedFamily (P₀ ⊕ J) B) := {r |
    (∃ A : LabeledTensor P₀, r = (1, copyIndex B J A, Real.exp (F.val A / G), 1)) ∨
    (∃ A : LabeledTensor P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, copyIndex B J A)) ∨
    ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}
  obtain ⟨g, ⟨hg, hR⟩, g1, hgSpec⟩ := (monotoneSubadditiveCone.cut2 R).convolveMatrix (f := extensionSup F G 𝒲) ⟨hm, by
    rintro _ (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;> simp only [one_mul, h1]
    exacts [extensionSup_embedded_mul_le p₀ hGPos3 hG hLabelCondition A U,
        le_extensionSup_embedded_mul p₀ hGPos3 hG hLabelCondition A hA U,
        extensionSup_constraint_mul_le p₀ hGPos3 hG hLabelCondition hw U]⟩
    (extensionSup_one p₀ hGPos3 hG hLabelCondition)
  obtain ⟨ψ, hψ⟩ := exists_gradedValuation_of_mul hGPos3 hg g1 hgSpec
  refine ⟨ψ, fun T y => ?_, fun w hw h0 => ?_⟩
  · by_cases h0 : T = 0
    · rw [h0, trivialGrading_zero, ψ.zero, F.zero]
    have a := hR _ (.inl ⟨mkLabeled T y, rfl⟩) 1
    have b := hR _ (.inr (.inl ⟨mkLabeled T y, h0, rfl⟩)) 1
    simp only [hgSpec, g1, one_mul, mul_one] at a b
    refine (hψ (copyIndex B J (mkLabeled T y)) (trivialGrading_ne_zero_iff.2 h0)).trans ?_
    rw [le_antisymm a b, Real.log_exp, mul_div_cancel₀ _ hGPos3.ne']
    rfl
  · have a := hR _ (.inr (.inr ⟨w, hw, rfl⟩)) 1
    simp only [hgSpec, g1, one_mul, mul_one] at a
    have hp : 0 < g w.1 := zero_lt_one.trans_le (g1 ▸ IsMonotoneSubadditive.mono hg _ _ (LabeledGradedFamily.one_le_height h0))
    rw [hψ _ h0, ← le_div_iff₀' hGPos3, Real.log_le_iff_le_exp hp]
    exact a

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
