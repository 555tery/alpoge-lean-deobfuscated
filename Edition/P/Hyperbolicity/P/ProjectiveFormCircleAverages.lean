/- Reading edition
Computes the circle average of the projective quadratic form along an affine complex line
and combines it with two auxiliary average bounds.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.ProjectiveFormAverages

open ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private lemma sum_norm_sq_smul9 (c : ℂ) (V : ComplexVec N) : normSq2 (c • V) = ‖c‖ ^ 2 * normSq2 V := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma sq_norm_parallelogram2 (W V : ComplexVec N) : normSq2 (W + V) + normSq2 (W - V) = 2 * normSq2 W + 2 * normSq2 V := by
  simp only [normSq2, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := parallelogram_law_with_norm ℝ (W i) (V i)
  simp only [sq]
  linarith

private lemma complex_norm_sq_parallelogram (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ a b
  simp only [sq]
  linarith

theorem projective_form_smul (y V : ComplexVec N) (c : ℂ) : projectiveMetricSq y (c • V) = ‖c‖ ^ 2 * projectiveMetricSq y V := by
  simp only [projectiveMetricSq, sum_norm_sq_smul9, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma projective_form_parallelogram (y W V : ComplexVec N) :
    projectiveMetricSq y (W + V) + projectiveMetricSq y (W - V) = 2 * projectiveMetricSq y W + 2 * projectiveMetricSq y V := by
  have hn := sq_norm_parallelogram2 W V
  have hd := complex_norm_sq_parallelogram (star y ⬝ᵥ W) (star y ⬝ᵥ V)
  rw [← dotProduct_add, ← dotProduct_sub] at hd
  simp only [projectiveMetricSq, div_eq_mul_inv]
  linear_combination (normSq2 y * (normSq2 y ^ 2)⁻¹) * hn - (normSq2 y ^ 2)⁻¹ * hd

private lemma continuous_projective_form_vector (y : ComplexVec N) : Continuous fun V : ComplexVec N => projectiveMetricSq y V := by
  unfold projectiveMetricSq normSq2
  refine Continuous.div_const (Continuous.sub ?_ ?_) _
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
  · exact ((Continuous.dotProduct continuous_const continuous_id).norm).pow 2

private lemma circleAverage_neg_arg (f : ℂ → ℝ) (s : ℝ) :
    Real.circleAverage (fun t => f (-t)) 0 s = Real.circleAverage f 0 s := by
  have h : ∀ θ : ℝ, circleMap 0 s (θ + Real.pi) = -circleMap 0 s θ := by
    intro θ
    simp only [circleMap, zero_add]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [Real.circleAverage_eq_integral_add Real.pi (f := f), Real.circleAverage_def]
  simp_rw [h]

theorem circleAverage_projective_form (y W U : ComplexVec N) (s : ℝ) :
    CircleIntegrable (fun t : ℂ => projectiveMetricSq y (W + t • U)) 0 s ∧
    Real.circleAverage (fun t : ℂ => projectiveMetricSq y (W + t • U)) 0 s = projectiveMetricSq y W + s ^ 2 * projectiveMetricSq y U := by
  set f : ℂ → ℝ := fun t => projectiveMetricSq y (W + t • U) with hf
  have hcont : Continuous f := (continuous_projective_form_vector y).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint : ∀ g : ℂ → ℝ, Continuous g → CircleIntegrable g 0 s := fun g hg =>
    hg.continuousOn.circleIntegrable'
  refine ⟨hint f hcont, ?_⟩
  have hsum : Real.circleAverage (fun t => f t + f (-t)) 0 s = 2 * projectiveMetricSq y W + 2 * s ^ 2 * projectiveMetricSq y U := by
    refine Real.circleAverage_const_on_circle fun t ht => ?_
    have htSpec : ‖t‖ = |s| := by simpa using ht
    have h1 : f (-t) = projectiveMetricSq y (W - t • U) := by simp only [hf, neg_smul, ← sub_eq_add_neg]
    rw [h1, hf]
    simp only
    rw [projective_form_parallelogram, projective_form_smul, htSpec, sq_abs]
    ring
  rw [Real.circleAverage_fun_add (hint f hcont) (hint (fun t => f (-t)) (hcont.comp continuous_neg)),
    circleAverage_neg_arg f s] at hsum
  linarith

theorem projective_form_le_of_average_bounds {y W U : ComplexVec N} {c e : ℂ → ℝ} {s ε G θ c₀ e₀ K₁ K₂ : ℝ} (hε : 0 ≤ ε)
    (hc : CircleIntegrable c 0 s) (he : CircleIntegrable e 0 s)
    (hSphereLe : ∀ t ∈ sphere (0 : ℂ) |s|, projectiveMetricSq y (W + t • U) - c t - ε * e t ≤ G + θ)
    (hcAvg : Real.circleAverage c 0 s ≤ c₀ + s ^ 2 * K₁) (hLe7 : Real.circleAverage e 0 s ≤ e₀ + s ^ 2 * K₂) :
    projectiveMetricSq y W + s ^ 2 * projectiveMetricSq y U - c₀ - s ^ 2 * K₁ - ε * (e₀ + s ^ 2 * K₂) ≤ G + θ := by
  obtain ⟨hf, hCircleAverage⟩ := circleAverage_projective_form y W U s
  have heAux8 : CircleIntegrable (fun t => ε * e t) 0 s := by
    exact IntervalIntegrable.const_mul he ε
  have hfc : CircleIntegrable (fun t => projectiveMetricSq y (W + t • U) - c t) 0 s := hf.sub hc
  have hg : CircleIntegrable (fun t => projectiveMetricSq y (W + t • U) - c t - ε * e t) 0 s := hfc.sub heAux8
  have hle := Real.circleAverage_mono_on_of_le_circle hg hSphereLe
  rw [Real.circleAverage_fun_sub hfc heAux8, Real.circleAverage_fun_sub hf hc, hCircleAverage] at hle
  have hOff2 : Real.circleAverage (fun t => ε * e t) 0 s = ε * Real.circleAverage e 0 s := by
    simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (a := ε) (f := e) (c := 0) (R := s)
  rw [hOff2] at hle
  have := mul_le_mul_of_nonneg_left hLe7 hε
  linarith

end ArithmeticCore.Hyperbolic2.ProjectiveFormAverages
