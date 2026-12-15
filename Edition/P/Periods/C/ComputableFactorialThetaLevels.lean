/- Reading edition
Derives theta estimates at factorially scaled levels from weighted tangent height bounds
and proves computability of the levels and associated height constants.
-/

import P.AdditionalResults.T.TorsionDensityAndMatrixDescent
import P.Periods.T.ThetaHeightComparisonAssembly
import P.Periods.T.ThetaDerivativesAndDivisionHeights
import P.Periods.H.HeightBoundsForThetaRelations

open ArithBounds.EffectiveBounds
namespace Reduction24

open HeightFunctions BoundedFourierSystems

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

private theorem reductionConstant_ne_zero (g : ℕ) : reductionConstant g ≠ 0 := by
  unfold reductionConstant
  positivity

theorem eight_dvd_base_level (g : ℕ) : 8 ∣ reductionConstant g :=
  Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _

theorem scaled_degree_factorial_ne_zero (e : ℕ → ℕ) (g : ℕ) : scaledDegreeFactorial e g ≠ 0 :=
  mul_ne_zero (reductionConstant_ne_zero g) (Nat.factorial_ne_zero _)

theorem level_height_of_weighted_tangent (h : EliminationBound e C) {g M : ℕ} (hM : M ≠ 0) (hd : scaledDegreeFactorial e g ∣ M) :
    ThetaHeightBound2 g M (parameterizedHeightSumBound e C g M) :=
  thetaHeightBound_of_density h relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing
    (projective_chart_bounds_hold relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing)
    (even_iff_two_dvd.2 ((show 2 ∣ 8 by norm_num).trans (eight_dvd_base_level g)))
    ((theta_reduction_domain_explicit g).theta_nonvanishing_of_reduction theta_first_jet_translation_law exists_change_of_forward_steps (reductionConstant_ne_zero g)) hM hd
    ((theta_reduction_domain_explicit g).height_comparison_of_reduction_domain theta_first_jet_translation_law exists_change_of_forward_steps exists_nonzero_theta_level_two jet_norm_le_of_reduced bounded_theta_coordinate_expansion (by
      positivity) hM
      ((show 4 ∣ 8 by norm_num).trans (eight_dvd_base_level g)) ((dvd_mul_right _ _).trans hd))

theorem level_bounds_of_weighted_tangent2 (h : EliminationBound e C) : UniformThetaHeightBound (scaledDegreeFactorial e) (specializedHeightSumBound e C) :=
  fun g =>
  ⟨scaled_degree_factorial_ne_zero e g, (eight_dvd_base_level g).mul_right _,
    level_height_of_weighted_tangent h (scaled_degree_factorial_ne_zero e g) dvd_rfl⟩

private theorem computable_reductionConstant :
    Computable reductionConstant ∧ Computable fun g => projectionBoundConstant g (reductionConstant g) :=
  have h : Computable reductionConstant := by
    unfold reductionConstant
    fun_prop
  ⟨h, computable_projectionBound.comp .id h⟩

theorem computable_dimension_iteration_bound (he : Computable e) : Computable (dimensionIterationBound e) := by
  have h := (IteratedDegreeBounds.bound_computable he).comp
    ((computable_replicate_and_iterationBound computable_projectionBound).2.comp
      (Computable.id.pair computable_reductionConstant.1))
  unfold dimensionIterationBound
  simpa only [id] using h

theorem computable_scaled_degree_factorial (he : Computable e) : Computable (scaledDegreeFactorial e) := by
  have ⟨h₁, h₂⟩ := computable_reductionConstant
  have h₃ := (computable_replicate_and_iterationBound computable_projectionBound).1.comp (Computable.id.pair h₁)
  have h := BasicComputability.computable_nat_mul4 h₁ (BasicComputability.computable_factorial2
    (BasicComputability.computable_nat_add4 (BasicComputability.computable_nat_add4 (computable_dimension_iteration_bound he)
    (BasicComputability.computable_nat_mul4 (BasicComputability.computable_nat_mul4 h₃
      (BasicComputability.computable_nat_pow4 h₁ (BasicComputability.computable_nat_mul4 (.const 2) .id))) h₂))
      h₂))
  unfold scaledDegreeFactorial separationBound3
  simpa only [id, dimensionIterationBound] using h

theorem computable_specialized_height_sum (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (specializedHeightSumBound e C) := by
  have h₁ : Computable fun x : ℕ × ℕ => dimensionIterationBound e x.1 := (computable_dimension_iteration_bound he).comp .fst
  have h₂ : Computable fun g =>
    logHeightComparisonConstant (combinedCoordinateBound g (scaledDegreeFactorial e g) (4 * (g + 1).factorial)) :=
    computable_log_height_comparison.comp (computable_combinedCoordinateBound .id (computable_scaled_degree_factorial he) (by fun_prop))
  exact BasicComputability.computable_nat_add4 (BasicComputability.computable_nat_mul4
    (BasicComputability.computable_nat_mul4 h₁ (BasicComputability.computable_nat_add4 (h₂.comp .fst)
    (.const 1))) .snd)
    (BasicComputability.computable_list_nat_sum (BasicComputability.computable_list_map
      (BasicComputability.computable_list_range h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end Reduction24
