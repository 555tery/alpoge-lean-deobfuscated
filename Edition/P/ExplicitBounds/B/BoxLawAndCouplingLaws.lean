/- Reading edition
Proves basic laws for families whose joint law is close in total variation to uniform
boxes, and for couplings differing with small probability, including restriction,
renaming, symmetry, transitivity, tails and monotonicity.
-/

import P.ExplicitBounds.I.IntegerRandomFamilyApproximations
import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
import P.Auxiliary.P.ProductMeasuresAndUniformIntegerBoxes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

def BoxLawRestrict : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → IntRandomVariable)
  (z : σ → ℝ) (π : ℝ), ApproxProductUniform Z z π → ∀ e : τ ↪ σ, ApproxProductUniform (Z ∘ e) (z ∘ e) π

def BoxLawCoord : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IntRandomVariable)
  (z : σ → ℝ) (π : ℝ), ApproxProductUniform Z z π → ∀ α, ApproxUniform (Z α) (z α) π

def BoxLawRename : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IntRandomVariable)
  (z : σ → ℝ) (π : ℝ), ApproxProductUniform Z z π → ∀ g : finiteRenamingGroup, ApproxProductUniform (renameFamily g Z) z π

def BoxLawOfCoupled : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntRandomVariable)
  (z : σ → ℝ) (π π' : ℝ), ApproxProductUniform Z z π → (∀ α, Loc (Z' α)) → FamilyDisagreementBound Z Z' π' →
  ApproxProductUniform Z' z (π + π')

def CoupledMap : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → IntRandomVariable) (π : ℝ),
  FamilyDisagreementBound Z Z' π → ∀ f : τ → (σ → ℤ) → ℤ,
  FamilyDisagreementBound (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def BoxLawTail : Prop := ∀ (X : IntRandomVariable) (x π : ℝ), ApproxUniform X x π →
  prob (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def CoupledSymm : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntRandomVariable) (π : ℝ),
  FamilyDisagreementBound Z Z' π → FamilyDisagreementBound Z' Z π

def CoupledTrans : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → IntRandomVariable) (π π' : ℝ),
  FamilyDisagreementBound Z Z' π → FamilyDisagreementBound Z' Z'' π' → FamilyDisagreementBound Z Z'' (π + π')

def ModApproxMono : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → IntRandomVariable) (E : σ → SampleDomain → ZMod q) (p p' : ℝ), NondegenerateModApprox q Z E p →
      p ≤ p' → NondegenerateModApprox q Z E p'

def CoupledRename : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntRandomVariable) (π : ℝ)
  (g : finiteRenamingGroup), (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → FamilyDisagreementBound Z Z' π →
  FamilyDisagreementBound (renameFamily g Z) (renameFamily g Z') π

def RenameMul : Prop := ∀ {σ : Type} (g g' : finiteRenamingGroup) (Z : σ → IntRandomVariable),
  renameFamily (g * g') Z = renameFamily g (renameFamily g' Z)

def BoxLawMono : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IntRandomVariable) (z : σ → ℝ)
  (π π' : ℝ), ApproxProductUniform Z z π → π ≤ π' → ApproxProductUniform Z z π'

private theorem law_isProbabilityMeasure {σ : Type} [Finite σ] {Z : σ → IntRandomVariable}
    (l : ∀ α, Loc (Z α)) : IsProbabilityMeasure (jointLaw Z) :=
  have := Fintype.ofFinite σ
  (Measure.isProbabilityMeasure_map_iff (measurable_local_family l).aemeasurable).2 inferInstance

private def renamingMeasEquiv (g : finiteRenamingGroup) : SampleDomain ≃ᵐ SampleDomain where
  toEquiv := g.1.symm
  measurable_toFun := measurable_renaming g⁻¹
  measurable_invFun := measurable_renaming g

theorem box_law_restrict : BoxLawRestrict := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have := law_isProbabilityMeasure h.1
  have h1 : jointLaw (Z ∘ e) = (jointLaw Z).map fun x b => x (e b) := by
    rw [jointLaw, jointLaw, Measure.map_map Measurable.of_discrete (measurable_local_family h.1)]
    rfl
  rw [h1, show (Measure.pi fun b => box_estimate_of_components ((z ∘ e) b)) = _ from
    (map_pi_comp_embedding (fun α => box_estimate_of_components (z α)) e).symm]
  exact (total_variation_map_le _ _ _).trans h.2

theorem box_law_coord : BoxLawCoord := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have := law_isProbabilityMeasure h.1
  have h1 : pairConsistencyIndicator.map (Z α) = (jointLaw Z).map fun x => x α := by
    rw [jointLaw, Measure.map_map Measurable.of_discrete (measurable_local_family h.1)]
    rfl
  rw [h1, ← (measurePreserving_eval (fun α => box_estimate_of_components (z α)) α).map_eq]
  exact (total_variation_map_le _ _ _).trans h.2

theorem box_law_rename : BoxLawRename := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).rename2 g, ?_⟩
  have e : jointLaw (renameFamily g Z) = jointLaw Z := by
    have h' := Measure.map_map (μ := pairConsistencyIndicator) (measurable_local_family h.1) (measurable_renaming g⁻¹)
    rw [map_renaming_eq_self] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem box_law_of_coupled : BoxLawOfCoupled := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := law_isProbabilityMeasure h.1
  have := law_isProbabilityMeasure l'
  have h1 : totalVariationDistance (jointLaw Z') (jointLaw Z) ≤ π' := by
    refine (total_variation_le_disagreement (PrimeCoordinates.Loc.stack l') (PrimeCoordinates.Loc.stack h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  linarith [h.2, total_variation_triangle (jointLaw Z') (jointLaw Z) (Measure.pi fun α => box_estimate_of_components (z α))]

theorem coupled_map : CoupledMap := by
  intro σ τ _ Z Z' π h f
  refine le_trans (measureReal_mono fun ω ⟨β, hβ⟩ => ?_) h
  by_contra hc
  exact hβ (congrArg (f β) (funext fun α => not_not.1 fun hα => hc ⟨α, hα⟩))

theorem box_law_tail : BoxLawTail := by
  intro X x π ⟨hl, ht⟩
  have key := abs_sub_le_total_variation (pairConsistencyIndicator.map X) (box_estimate_of_components x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (measurable_of_local hl) MeasurableSet.of_discrete,
    measureReal_def (box_estimate_of_components _), PiMeasureBox.box_measure_outside_zero, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem coupled_symm : CoupledSymm := by
  intro σ _ Z Z' π h
  refine le_trans (measureReal_mono fun ω ⟨α, hα⟩ => ?_) h
  exact ⟨α, Ne.symm hα⟩

theorem coupled_trans : CoupledTrans := by
  intro σ _ Z Z' Z'' π π' h h'
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (measureReal_mono fun ω (hω : ∃ α, Z α ω ≠ Z'' α ω) => ?_)
    (measureReal_union_le (μ := pairConsistencyIndicator) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω})
  obtain ⟨α, hα⟩ := hω
  by_cases h1 : Z α ω = Z' α ω
  · exact Or.inr ⟨α, h1 ▸ hα⟩
  · exact Or.inl ⟨α, h1⟩

theorem mod_approx_mono : ModApproxMono := fun _ _ _ _ _ _ h hp => ⟨h.1, h.2.trans hp⟩

theorem coupled_rename : CoupledRename := by
  intro σ _ Z Z' π g _ _ h
  have hP : pairConsistencyIndicator.map (renamingMeasEquiv g) = pairConsistencyIndicator := map_renaming_eq_self g⁻¹
  refine le_of_eq_of_le ?_ h
  change pairConsistencyIndicator.real (renamingMeasEquiv g ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = _
  rw [measureReal_def, ← (renamingMeasEquiv g).map_apply, hP]
  rfl

theorem rename_mul2 : RenameMul := fun _ _ _ => rfl

theorem box_law_mono : BoxLawMono :=
  fun _ _ _ _ h le => ⟨h.1, h.2.trans le⟩

end ArithBounds
