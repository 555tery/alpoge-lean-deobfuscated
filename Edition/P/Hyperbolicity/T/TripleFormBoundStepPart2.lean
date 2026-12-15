/- Reading edition
Proves an elementary absolute-value estimate for a linear combination of bounded
quantities and uses it to establish a uniform bound on the triple form.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.A.AnalyticFrameNeighborhoodExtension
import P.Hyperbolicity.P.PotentialLeviComputationVariant
import P.Hyperbolicity.U.UniformTripleFormBounds
import P.Hyperbolicity.H.HermitianTripleFormPolarization

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2

private lemma abs_combination_le_mul {a κ q f l b : ℝ} (hf : 0 ≤ f) (hq : |q| ≤ b * f) (hl : |l| ≤ b * f) :
    |a * q - κ * f + l| ≤ (|b| + |a| * |b| + |κ|) * f := by
  have hb : b * f ≤ |b| * f := mul_le_mul_of_nonneg_right (le_abs_self b) hf
  have h1 : |a * q| ≤ |a| * (|b| * f) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq.trans hb) (abs_nonneg a)
  have h2 : |κ * f| = |κ| * f := by rw [abs_mul, abs_of_nonneg hf]
  calc |a * q - κ * f + l| ≤ |a * q| + |κ * f| + |l| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ |a| * (|b| * f) + |κ| * f + |b| * f := by rw [h2]; linarith
    _ = _ := by ring

theorem triple_form_bound_step : FormInputOfBaseAndIdempotence2 := by
  intro hL hG hInitial hStep N n C δ φ hφ
  refine ⟨⟨fun y => HermitianTripleFormPolarization.polarizationCoeff fun V => C.tripleForm δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X c z hX hc hB =>
    PotentialLeviComputation.levi_potential_eq_triple_form hL hInitial C δ hφ X c z hX hc hB, fun X c hX hc hB => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => HermitianTripleFormPolarization.continuousOn_tripleForm C δ hφ V
    unfold HermitianTripleFormPolarization.polarizationCoeff
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, hASpec⟩ := HermitianTripleFormPolarization.exists_hermitian_triple_form hL hInitial C δ hφ hy
    have hq : Matrix.of (HermitianTripleFormPolarization.polarizationCoeff fun V => C.tripleForm δ φ y V) = A := by
      rw [← HermitianTripleFormPolarization.polar_quadratic_form_eq_matrix hA]; congr 2; funext V; exact hASpec V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (HermitianTripleFormPolarization.polarizationCoeff fun V => C.tripleForm δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.tripleForm δ φ y V = realQuadraticForm (Matrix.of (HermitianTripleFormPolarization.polarizationCoeff fun V => C.tripleForm δ φ y V)) V
      rw [hq, hASpec]
  · obtain ⟨b, hb⟩ := UniformTripleFormBounds.exists_bound_on_periodPoints hL hInitial hStep C hφ
    set κ : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ
    have hBLeAbs : b ≤ |b| + |1 + δ| * |b| + |κ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg κ, le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |κ|, fun y hy => ?_⟩
    obtain ⟨hBound, hV⟩ := hb y hy
    refine ⟨hBound.trans hBLeAbs, fun V => ⟨?_, ?_, fun c a hc => UniformTripleFormBounds.triple_form_projective_invariant hL hInitial C δ hφ hy V hc a⟩⟩
    · have hf : 0 ≤ projectiveMetricSq y V := (((hInitial N 0).2 y hy.1).2 V).2.1
      exact abs_combination_le_mul hf (hV V).1 (hV V).2
    · have hf : 0 ≤ projectiveMetricSq y V := (((hInitial N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right hBLeAbs hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => C.weightedLogGramPotential δ φ (X t) (c t)) z := fun z hz =>
      (PotentialLeviComputation.levi_potential_eq_triple_form hL hInitial C δ hφ X c z (hX z hz) (hc z hz)
        (AnalyticFrameNeighborhoodExtension.eventually_valid_frame_of_analytic hInitial C.toPair hX hc hB hz)).1
    rw [hG.1 _ hu, MetricCone3.weightedGreenEnergy]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(PotentialLeviComputation.levi_potential_eq_triple_form hL hInitial C δ hφ X c z (hX z hz') (hc z hz')
        (AnalyticFrameNeighborhoodExtension.eventually_valid_frame_of_analytic hInitial C.toPair hX hc hB hz')).2]

end ArithmeticCore.Hyperbolic2.Log2
