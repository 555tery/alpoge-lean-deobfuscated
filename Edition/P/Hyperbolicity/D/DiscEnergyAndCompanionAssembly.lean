/- Reading edition
Proves nonnegativity of the integral of the squared derivative divided by the squared
position norm and combines the supplied companion hypotheses.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.R.RestrictedFrameMatrices
import P.Hyperbolicity.C.CertifiedLogLeviLowerBound
import P.Hyperbolicity.C.CertificateMatrixRegularity
import P.Hyperbolicity.T.TransformedFrameBoundaryBounds
import P.Hyperbolicity.P.ProjectiveLossWeightComparison
import P.Hyperbolicity.F.FactorizationLowerBound
import P.Hyperbolicity.I.IntegratedLeviComparison
import P.Hyperbolicity.A.AnalyticMatrixFactorDiscBounds
import P.Hyperbolicity.L.LossWeightFrameBounds
import P.Hyperbolicity.L.LossWeightLeviIntegralBound
import P.Hyperbolicity.A.AnalyticDiskNormBound

noncomputable section

open MeasureTheory Metric Set

namespace ArithmeticCore.Hyperbolic2.Log2

open RestrictedFrameMatrices

variable {N : ℕ}

private theorem disc_energy_nonneg (X : ℂ → ComplexVec N) : 0 ≤ diskEnergy X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem disc_energy_companion_step : CorrectionBoundStep := by
  intro hL hG hInitial4 hIdem3 hSizeAux5 hRankMul2 hPL _ hExistsHom N n C δ φ hφ
  obtain ⟨h, hc⟩ := hExistsHom N n C δ φ hφ
  obtain ⟨β, hBetaLe, hβ⟩ := CertifiedLogLeviLowerBound.exists_log_levi_lower_bound hInitial4 hIdem3 hRankMul2 hc
  obtain ⟨A₀, hA₀⟩ := LossWeightFrameBounds.exists_loss_weight_bound_on_unit_sphere hIdem3 C.toCone C.field h
  obtain ⟨A₁, hA₁⟩ := LossWeightLeviIntegralBound.integral_levi_potential_le hL C.field C.degrees.1 h hBetaLe
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := MatrixFactorDiscBounds.exists_transformed_disc_bound hL hG C.toPair h β T
  refine ⟨T', fun X c L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := CertificateMatrixRegularity.certificate_matrix_analytic_posDef hIdem3 hc hX
  obtain ⟨U, hAnalytic20, hDetAux4, hHeightLe⟩ := hSizeAux5 n (restrictedWeightMatrix C.value h L X) han
    fun z hz => hpd z (sphere_subset_closedBall hz)
  obtain ⟨hbasis, hBoundary3⟩ := TransformedFrameBoundaryBounds.transformed_frame_boundary_bounds hPL hc hX hX1 hDetAux4 hHeightLe
  have hcmp := FactorizationLowerBound.weighted_quadric_le_factor_sq_norm hL hG hInitial4 hβ hX hX1 hpd hAnalytic20 hDetAux4 hHeightLe
  refine ⟨subspaceBasisVec U c, hT' X c L U hX hX1 hAnalytic20 hHeightLe hcmp, hbasis, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hBoundary3 z hz
    refine ⟨h1, ?_, h2⟩
    rw [ProjectiveLossWeightComparison.projective_sum_eq_loss_weight hPL hX (sphere_subset_closedBall hz) (hHeightLe z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1 (hX1 z hz)).trans (le_max_left _ _)
  · have hLeOne2 := AnalyticDiskNormBound.sq_norm_le_one_of_boundary hL hG hInitial4 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1) hX1
    refine (IntegratedLeviComparison.sum_integral_levi_le_loss_integral hG h hX hAnalytic20
      (fun z hz => ProjectiveLossWeightComparison.weighted_loss_le_projective_sum hPL hX (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        ProjectiveLossWeightComparison.projective_sum_eq_loss_weight hPL hX (sphere_subset_closedBall hz) (hHeightLe z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1, hLeOne2 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [disc_energy_nonneg X])

end ArithmeticCore.Hyperbolic2.Log2
