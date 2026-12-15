/- Reading edition
Bounds the integral of a nonnegative function over the unit ball of ℂⁿ by a constant times
a uniform bound on its integrals along complex discs through points, using determinant
scaling of complex dilations.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace ArithmeticCore.Hyperbolic2.Hypotheses3.RightBaseConditionStep.ComplexLineSlicingBound

open ArithmeticCore.Hyperbolic2

variable {n : ℕ}

private def complexSmulRealLinearMap (n : ℕ) (ζ : ℂ) : ComplexVec n →ₗ[ℝ] ComplexVec n :=
  ((ζ • LinearMap.id : ComplexVec n →ₗ[ℂ] ComplexVec n)).restrictScalars ℝ

private lemma scalarMap_apply (ζ : ℂ) (x : ComplexVec n) : complexSmulRealLinearMap n ζ x = ζ • x := rfl

private lemma det_scalarMap (ζ : ℂ) : LinearMap.det (complexSmulRealLinearMap n ζ) = Complex.normSq ζ ^ n := by
  rw [complexSmulRealLinearMap, LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow,
    Algebra.norm_complex_eq]
  simp

private lemma lintegral_ball_le_scaled {F : ComplexVec n → ℝ≥0∞} (hF : Measurable F) {ζ : ℂ}
    (h1 : 1 / 2 < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    ∫⁻ y in ball (0 : ComplexVec n) 1, F y ≤ ∫⁻ x in ball (0 : ComplexVec n) 2, F (ζ • x) := by
  have hζ : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; norm_num at h1
  have hpos : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hζ
  have hDetAux4 : LinearMap.det (complexSmulRealLinearMap n ζ) ≠ 0 := by
    rw [det_scalarMap]; positivity
  have hMapEq12 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ComplexVec n)) hDetAux4
  have hmeas : Measurable (complexSmulRealLinearMap n ζ) :=
    (LinearMap.continuous_of_finiteDimensional (complexSmulRealLinearMap n ζ)).measurable
  have key : ∫⁻ x, (ball (0 : ComplexVec n) 1).indicator F (complexSmulRealLinearMap n ζ x) =
      ENNReal.ofReal |(LinearMap.det (complexSmulRealLinearMap n ζ))⁻¹| * ∫⁻ y in ball (0 : ComplexVec n) 1, F y := by
    rw [← lintegral_map (hF.indicator measurableSet_ball) hmeas, hMapEq12, lintegral_smul_measure,
      lintegral_indicator measurableSet_ball, smul_eq_mul]
  rw [det_scalarMap] at key
  set d : ℝ := Complex.normSq ζ ^ n with hd
  have hdNonneg : 0 < d := by positivity
  have hBasicBound : d ≤ 1 := by
    rw [hd]
    apply pow_le_one₀ hpos.le
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  have hIndexJ : ∫⁻ x, (ball (0 : ComplexVec n) 1).indicator F (complexSmulRealLinearMap n ζ x) ≤
      ∫⁻ x in ball (0 : ComplexVec n) 2, F (ζ • x) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : ζ • x ∈ ball (0 : ComplexVec n) 1
    · have hx2 : x ∈ ball (0 : ComplexVec n) 2 := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_smul] at hx
        nlinarith [norm_nonneg x]
      rw [scalarMap_apply, indicator_of_mem hx, indicator_of_mem hx2]
    · rw [scalarMap_apply, indicator_of_notMem hx]
      exact bot_le
  have habs : |d⁻¹| = d⁻¹ := abs_of_pos (inv_pos.mpr hdNonneg)
  rw [habs] at key
  calc ∫⁻ y in ball (0 : ComplexVec n) 1, F y
      = ENNReal.ofReal d * (ENNReal.ofReal d⁻¹ * ∫⁻ y in ball (0 : ComplexVec n) 1, F y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hdNonneg.le, mul_inv_cancel₀ hdNonneg.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ 1 * ∫⁻ x in ball (0 : ComplexVec n) 2, F (ζ • x) := by
        rw [← key]
        gcongr
        exact ENNReal.ofReal_le_one.mpr hBasicBound
    _ = _ := one_mul _

theorem exists_ball_bound_of_complex_line_bounds (n : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : ComplexVec n → ℝ≥0∞) (B : ℝ≥0∞),
    Measurable F → (∀ x ∈ ball (0 : ComplexVec n) 2, ∫⁻ ζ in ball (0 : ℂ) 1, F (ζ • x) ≤ B) →
      ∫⁻ y in ball (0 : ComplexVec n) 1, F y ≤ K * B := by
  set A : Set ℂ := ball (0 : ℂ) 1 ∩ (closedBall (0 : ℂ) (1 / 2))ᶜ with hA
  have hAOpen : IsOpen A := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have hBetaPos2 : MeasurableSet A := hAOpen.measurableSet
  have hASubset2 : A ⊆ ball (0 : ℂ) 1 := inter_subset_left
  have hNonneg : volume A ≠ 0 := by
    refine hAOpen.measure_ne_zero volume ⟨(3 / 4 : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff]; norm_num
    · rw [mem_compl_iff, mem_closedBall_zero_iff]; norm_num
  have hTop5 : volume A ≠ ⊤ :=
    ((measure_mono hASubset2).trans_lt measure_ball_lt_top).ne
  refine ⟨volume (ball (0 : ComplexVec n) 2) / volume A, (ENNReal.div_lt_top measure_ball_lt_top.ne hNonneg).ne,
    fun F B hF hB => ?_⟩
  have hmeas : Measurable (Function.uncurry fun (ζ : ℂ) (x : ComplexVec n) => F (ζ • x)) :=
    hF.comp (continuous_fst.smul continuous_snd).measurable
  have h1 : (∫⁻ y in ball (0 : ComplexVec n) 1, F y) * volume A ≤ volume (ball (0 : ComplexVec n) 2) * B := by
    calc (∫⁻ y in ball (0 : ComplexVec n) 1, F y) * volume A
        = ∫⁻ _ in A, ∫⁻ y in ball (0 : ComplexVec n) 1, F y := (setLIntegral_const A _).symm
      _ ≤ ∫⁻ ζ in A, ∫⁻ x in ball (0 : ComplexVec n) 2, F (ζ • x) := by
          refine setLIntegral_mono' hBetaPos2 fun ζ hζ => lintegral_ball_le_scaled hF ?_ ?_
          · have := hζ.2
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at this
            exact this
          · exact mem_ball_zero_iff.mp hζ.1
      _ = ∫⁻ x in ball (0 : ComplexVec n) 2, ∫⁻ ζ in A, F (ζ • x) :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ _ in ball (0 : ComplexVec n) 2, B :=
          setLIntegral_mono' measurableSet_ball fun x hx => (lintegral_mono_set hASubset2).trans (hB x hx)
      _ = volume (ball (0 : ComplexVec n) 2) * B := by rw [setLIntegral_const, mul_comm]
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hNonneg) (Or.inl hTop5)] at h1
  rwa [ENNReal.mul_div_right_comm] at h1

end ArithmeticCore.Hyperbolic2.Hypotheses3.RightBaseConditionStep.ComplexLineSlicingBound
