/- Reading edition
Combines projective models, cotangent realizations, and bounded logarithmic form
reconstruction to transfer a finite-place approximation estimate to abelian varieties.
-/

import P.AdditionalResults.B.BoundedLogFormModelConstruction
import P.AdditionalResults.E.EffectiveAbelianBoundTransfers
import P.Vojta.N.NormalizedBoundsFromFrameEstimates

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial ArithmeticResults.LogCotangent2
  ArithmeticCore.V.Vojta

open BoundedLogFormModels in
theorem finite_place_bound_of_log_bound : FinitePlaceProximityTransfer := by
  intro hProjModel presentation closed_locus_and_inclusion_properties G G' hIndexJ resize approx g K _ θ A r c hc n σ e hn hSigmaHalf hSigmaAux5 F _ h P z hz hNonzero V
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, hData4, hGrowthAux3, hgen, hf⟩ :=
    exists_bounded_log_form_model hProjModel presentation closed_locus_and_inclusion_properties resize hc
  letI : Algebra K F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hHasPt := (hf P _).2 hz
  have hZero : z ≠ 0 := fun h0 => hHasPt.ne_zero_of_ne_zero (funext fun l => by simp [h0])
  have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have h1 := hHasPt.satisfies_equations hρ i
    rw [show (fun l => (z l : Algebraic2)) = algebraMap F Algebraic2 ∘ z from rfl, aeval_algebraMap_apply] at h1
    exact (algebraMap F Algebraic2).injective (h1.trans (map_zero _).symm)
  have hg := le_self_of_iteratedLift hIndexJ g
  have hA := approx (G g) K θ r (Fin m) ρ hρ ω G₁ span closed hΛ hData4 (laws_of_size_mono hg hGrowthAux3) L o ζ hgen
    (Fin n) σ e hSigmaHalf (by rw [Fintype.card_fin]; omega) (fun i => sized_mono hg (hSigmaAux5 i)) F z hZero hzρ hNonzero V
  refine hA.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (logHeight_nonneg z))
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _)))
    (mul_le_mul_of_nonneg_right ?_ (by linarith [ArithmeticCore.V.CenteredGaussianCombinations.log_abs_discr_nonneg36 F])))
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hg 1)
  · exact_mod_cast double_apply_le_lift hIndexJ g
  · exact_mod_cast comp_add_le_of_iteratedLift hIndexJ g _

end AbelianSetting2
