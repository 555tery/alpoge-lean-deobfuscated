/- Reading edition
Combines nonnegativity of analytic disc energy with homogeneous polynomial certificates
and the supplied size and rank estimates for cones.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.R.RestrictedWeightAnalyticPositivity
import P.Hyperbolicity.F.FrameReductionOnUnitCircle
import P.Hyperbolicity.A.AnalyticDiskNormBound
import P.Hyperbolicity.C.CertifiedRestrictedMatrixPositivity
import P.Hyperbolicity.L.LossWeightFrameBounds
import P.Hyperbolicity.L.LogLeviBoundsForRestrictedWeights
import P.Hyperbolicity.W.WeightedProjectiveLeviComparison
import P.Hyperbolicity.L.LossWeightLeviIntegralBound
import P.Hyperbolicity.G.GaussianWitnessFrameBounds

noncomputable section

open MeasureTheory Metric Set

namespace ArithmeticCore.Hyperbolic2

open FrameWeightRestriction LossWeightDefinitions CertifiedRestrictedMatrixPositivity LossWeightFrameBounds RestrictedWeightLeviBounds WeightedLeviComparison LossWeightLeviIntegralBound
  Applications6 RestrictedWeightPositivity FrameReductionOnCircle AnalyticDiskNormBound

private theorem disk_energy_nonneg2 {N : ℕ} (X : ℂ → ComplexVec N) : 0 ≤ diskEnergy X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem disc_energy_certificate_step : NormalizedDiscFrameEstimatesStep := by
  intro hL hG hInitial4 hIdem3 _ hSizeAux5 hExistsHom hRankMul2 N n C δ φ hφ
  obtain ⟨R, e, σ, c, hc⟩ := hExistsHom N n C δ φ hφ
  obtain ⟨β, hBetaLe, hβ⟩ := exists_log_quad_form_levi_lower_bound hInitial4 hIdem3 hRankMul2 hc
  obtain ⟨A₀, hA₀⟩ := exists_loss_weight_bound_on_unit_sphere hIdem3 C.toCone σ c
  obtain ⟨A₁, hA₁⟩ := integral_levi_potential_le hL σ hc.1 c hBetaLe
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := exists_uniform_bound_reduced_frame (C := C.toCone) hL hG σ c β T
  refine ⟨T', fun X B L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := restrictedWeight_analytic_posDef hc hX hX1
  obtain ⟨U, hAnalytic20, hDetAux4, hHeightLe⟩ := hSizeAux5 n (restrictedWeightMatrix σ c L X) han hpd
  obtain ⟨hframe, hBoundary3⟩ := frameReduction_preserves_boundary_bounds hIdem3 hc hX hX1 hAnalytic20 hDetAux4 hHeightLe
  have hσ := certified_fields_tangent hIdem3 hc
  have hcmp := weighted_quad_form_le_norm_sq_mul_vec (C := C.toCone) hL hG hInitial4 hβ hX hX1
    (fun z hz => restricted_weight_matrix_posDef hIdem3 hc hX hz) hAnalytic20 hDetAux4 hHeightLe
  refine ⟨transformedFrame U B, hT' X B L U hX hX1 hAnalytic20 hHeightLe hcmp, hframe, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hBoundary3 z hz
    refine ⟨h1, ?_, h2⟩
    rw [projective_sum_eq_loss_weight c hσ hIdem3 hX.1 (sphere_subset_closedBall hz) (hHeightLe z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1.1 (hX1 z hz)).trans (le_max_left _ _)
  · have hLeOne2 := sq_norm_le_one_of_boundary hL hG hInitial4 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1.1) hX1
    refine (integral_fubiniStudy_le_integral_leviForm hG c hX hAnalytic20
      (fun z hz => weighted_loss_le_projective_sum c hσ hIdem3 hX.1 (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        projective_sum_eq_loss_weight c hσ hIdem3 hX.1 (sphere_subset_closedBall hz) (hHeightLe z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1.1, hLeOne2 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [disk_energy_nonneg2 X])

end ArithmeticCore.Hyperbolic2
