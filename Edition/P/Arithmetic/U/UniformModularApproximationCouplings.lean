/- Reading edition
Constructs modular approximations from distributional bounds using uniform couplings, with
an option to choose additional coordinates disjoint from a prescribed set.
-/

import P.Arithmetic.I.IntegerCoordinateApproximationLaws

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.CoordIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ModularEquidistribution ArithmeticCore.E

theorem exists_uniform_modular_coupling : modApproxExistence := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := AuxiliaryTheory.EffectiveMixedShimuraModelForm.ModularEquidistribution.exists_uniform_coupling (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem exists_disjoint_modular_coupling : modApproxWithFreshSupport := by
  intro σ _ _ q _ Z I K π hPi hR
  obtain ⟨E₀, J, hd, hUnif, hBound⟩ := AuxiliaryTheory.PrimeCoordinates.exists_disjoint_uniform_copy (σ → ZMod q) (I ∪ K)
  have hDependsOnUnion : DependsOn E₀ ((I ∪ J : Finset CoordSlot) : Set CoordSlot) :=
    (AuxiliaryTheory.PrimeCoordinates.Locality.dependsOn_of_copySupport_is hBound).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset CoordSlot) : Set CoordSlot) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (hPi α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, hPi α⟩
  have hModLoc : Loc fun ω α => Z α ω % (q : ℤ) := (AuxiliaryTheory.PrimeCoordinates.Loc.stack l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := hUnif.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := AuxiliaryTheory.PrimeCoordinates.exists_renaming_mismatch_le hDependsOnUnion hZc
    (ε := totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniformMod q)) fun A => by
      rw [← map_val_eq_uniform hUnif, total_variation_symm]
      have h := (abs_sub_le_iff.1 (abs_sub_le_total_variation (pairConsistencyIndicator.map fun ω α => ((E₀ ω α).val : ℤ))
        (pairConsistencyIndicator.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_of_local lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_of_local hModLoc) MeasurableSet.of_discrete] at h
      simpa [prob] using h
  have hLocalAux := AuxiliaryTheory.PrimeCoordinates.Locality.dependsOn_rename hg hDependsOnUnion
  refine ⟨fun α ω => rename2 g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ => Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (hLocalAux fun i hi => e i (by simpa using hi)) α,
    hUnif.rename2 g, (prob_mono fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

end ArithmeticCore.E.CoordIndex
