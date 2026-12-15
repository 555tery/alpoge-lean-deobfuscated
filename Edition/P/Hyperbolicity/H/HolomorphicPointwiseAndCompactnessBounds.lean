/- Reading edition
Establishes analyticity and the squared modulus mean inequality for holomorphic functions,
together with locally uniform subsequence convergence under the stated bounds.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolydiscCauchyIntegralFormula
import P.Hyperbolicity.A.AnalyticityFromTorusRepresentation
import P.Hyperbolicity.H.HolomorphicSquaredNormMeanInequality
import P.Hyperbolicity.H.HolomorphicSubsequenceCompactness

open MeasureTheory Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2

open ComplexBranchEstimates.holomorphicMeanValueAndMontel in
private theorem analyticOnNhd_of_differentiableOn4 {n : ℕ} {Ω : Set (ComplexVec n)} (hOpen26 : IsOpen Ω)
    {f : ComplexVec n → ℂ} (hf : DifferentiableOn ℂ f Ω) : AnalyticOnNhd ℂ f Ω := by
  intro y hy
  obtain ⟨R, hR, hRAux10⟩ := nhds_basis_closedBall.mem_iff.1 (hOpen26.mem_nhds hy)
  have hd := hf.mono hRAux10
  exact AnalyticityFromTorusRepresentation.analyticOnNhd_of_torus_representation hR hd.continuousOn
    (fun z hz => PolydiscCauchyIntegralFormula.eq_cauchy_torus_integral hR hd hz) y (mem_ball_self hR)

open ComplexBranchEstimates.holomorphicMeanValueAndMontel in
theorem holomorphic_pointwise_input : holomorphicMeanValueAndMontel := by
  intro n Ω hOpen26
  refine ⟨fun h hh => ⟨analyticOnNhd_of_differentiableOn4 hOpen26 hh, fun y s hs hsub =>
    HolomorphicSquaredNormMeanInequality.sq_norm_mul_volume_le_ball_lintegral hs (hh.mono hsub)⟩,
    fun h hb => Holomorphic.exists_locally_uniform_holo_subseq hOpen26 h hb⟩

end ArithmeticCore.Hyperbolic2
