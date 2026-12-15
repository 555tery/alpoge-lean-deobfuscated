/- Reading edition
Assembles a bound on the triple form of a cone by building a polar homomorphism from it,
using disc formulas, initial and idempotence inputs.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.T.TripleFormScalingAndBounds
import P.Hyperbolicity.H.HermitianPolarizationOfForms
import P.Hyperbolicity.A.AnalyticFramePersistence
import P.Hyperbolicity.L.LeviIdentityForAnalyticFramePotentials

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

theorem triple_form_bound_step : FormInputOfBaseAndIdempotence := by
  intro hL hG hInitial4 hIdem3 N n C δ φ hφ
  refine ⟨⟨fun y => HermitianPolarization.polarizationEntry fun V => C.tripleForm δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X B z hX hB hF =>
    AnalyticFrameLeviIdentity.cont_diff_at_and_levi_form_of_analytic_frame hL hInitial4 C δ hφ X B z hX hB hF, fun X B hX hB hF => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => HermitianPolarization.continuous_on_triple_form C δ hφ V
    unfold HermitianPolarization.polarizationEntry
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, hEvalEq6⟩ := HermitianPolarization.exists_hermitian_matrix_triple_form hL hInitial4 C δ hφ hy
    have hq : Matrix.of (HermitianPolarization.polarizationEntry fun V => C.tripleForm δ φ y V) = A := by
      rw [← HermitianPolarization.polarization_quad_form_eq_of_hermitian hA]; congr 2; funext V; exact hEvalEq6 V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (HermitianPolarization.polarizationEntry fun V => C.tripleForm δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.tripleForm δ φ y V = realQuadraticForm (Matrix.of (HermitianPolarization.polarizationEntry fun V => C.tripleForm δ φ y V)) V
      rw [hq, hEvalEq6]
  · obtain ⟨b, hb⟩ := TripleFormScalingBounds.exists_uniform_weight_metric_levi_bound hL hInitial4 hIdem3 C hφ
    have hbSq : b ≤ |b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg ((n : ℝ) + 1 - δ), le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ|, fun y hy => ?_⟩
    obtain ⟨hPhiBasis, hV⟩ := hb y hy
    refine ⟨hPhiBasis.trans hbSq, fun V => ⟨?_, ?_, fun c a hc => TripleFormScalingBounds.triple_form_smul_add_radial hL hInitial4 C δ hφ hy V hc a⟩⟩
    · obtain ⟨hK, hl⟩ := hV V
      have hf : 0 ≤ projectiveMetricSq y V := (((hInitial4 N 0).2 y hy.1).2 V).2.1
      unfold MetricCone3.tripleForm
      calc |(1 + δ) * realQuadraticForm (Matrix.of (C.centeredComb y)) V - ((n : ℝ) + 1 - δ) * projectiveMetricSq y V + leviForm2 φ y V|
          ≤ |1 + δ| * |realQuadraticForm (Matrix.of (C.centeredComb y)) V| + |(n : ℝ) + 1 - δ| * projectiveMetricSq y V + |leviForm2 φ y V| := by
            have h1 := abs_add_le ((1 + δ) * realQuadraticForm (Matrix.of (C.centeredComb y)) V - ((n : ℝ) + 1 - δ) * projectiveMetricSq y V)
              (leviForm2 φ y V)
            have h2 := abs_sub ((1 + δ) * realQuadraticForm (Matrix.of (C.centeredComb y)) V) (((n : ℝ) + 1 - δ) * projectiveMetricSq y V)
            rw [abs_mul, abs_mul, abs_of_nonneg hf] at h2
            linarith
        _ ≤ |1 + δ| * (b * projectiveMetricSq y V) + |(n : ℝ) + 1 - δ| * projectiveMetricSq y V + b * projectiveMetricSq y V := by
            gcongr
        _ ≤ _ := by
            nlinarith [abs_nonneg (1 + δ), le_abs_self b, mul_nonneg (abs_nonneg (1 + δ)) hf,
              mul_le_mul_of_nonneg_left (le_abs_self b) (mul_nonneg (abs_nonneg (1 + δ)) hf)]
    · have hf : 0 ≤ projectiveMetricSq y V := (((hInitial4 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right hbSq hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => weightedLogGramPotential δ φ (X t) (B t)) z := fun z hz =>
      (AnalyticFrameLeviIdentity.cont_diff_at_and_levi_form_of_analytic_frame hL hInitial4 C δ hφ X B z (hX z hz) (hB z hz)
        (AnalyticFramePersistence.eventually_isFrame hInitial4 C.toCone hX hB hF hz)).1
    rw [hG.1 _ hu, MetricCone3.weightedGreenEnergy]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(AnalyticFrameLeviIdentity.cont_diff_at_and_levi_form_of_analytic_frame hL hInitial4 C δ hφ X B z (hX z hz') (hB z hz')
        (AnalyticFramePersistence.eventually_isFrame hInitial4 C.toCone hX hB hF hz')).2]

end ArithmeticCore.Hyperbolic2
