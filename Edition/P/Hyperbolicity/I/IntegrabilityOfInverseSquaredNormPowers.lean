/- Reading edition
Proves that the negative s-th power of the sum of squared coordinate norms has finite
integral on the complex unit ball whenever 0 ≤ s < n.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

open MeasureTheory Metric Set

namespace ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.InverseNormPowerIntegrability

open ArithmeticCore.Hyperbolic2

private theorem norm_sq_le_sum_norm_sq4 {n : ℕ} (y : ComplexVec n) : ‖y‖ ^ 2 ≤ normSq2 y := by
  have h0 : 0 ≤ normSq2 y := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hle : ‖y‖ ≤ Real.sqrt (normSq2 y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (normSq2 y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = normSq2 y := Real.sq_sqrt h0

private theorem finrank_real_space (n : ℕ) : Module.finrank ℝ (ComplexVec n) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

theorem lintegral_sq_norm_neg_rpow_lt_top {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs : s < n) :
    ∫⁻ y in ball (0 : ComplexVec n) 1, ENNReal.ofReal (normSq2 y ^ (-s)) < ⊤ := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hs; linarith
    · exact h
  have hd : 1 ≤ Module.finrank ℝ (ComplexVec n) := by rw [finrank_real_space]; omega
  have hα : 2 * s < (Module.finrank ℝ (ComplexVec n) : ℝ) := by
    rw [finrank_real_space]; push_cast; linarith
  have hcont : Continuous fun y : ComplexVec n => normSq2 y := by
    unfold normSq2; fun_prop
  have hmeas : AEStronglyMeasurable (fun y : ComplexVec n => normSq2 y ^ (-s)) volume :=
    (hcont.measurable.pow_const (-s)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (ball (0 : ComplexVec n) 1)),
      ‖normSq2 x ^ (-s)‖ ≤ 1 * ‖x‖ ^ (-(2 * s)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have h0 : 0 ≤ normSq2 x := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _), one_mul]
    rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
    · have hx0 : x = 0 := norm_eq_zero.1 hx.symm
      subst hx0
      have : normSq2 (0 : ComplexVec n) = 0 := by simp [normSq2]
      rw [this, norm_zero]
      rcases eq_or_lt_of_le hs0 with h | h
      · subst h; simp
      · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    · have h2 : ‖x‖ ^ (-(2 * s)) = (‖x‖ ^ 2) ^ (-s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      rw [h2]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (norm_sq_le_sum_norm_sq4 x) (by linarith)
  have hint : IntegrableOn (fun y : ComplexVec n => normSq2 y ^ (-s)) (ball 0 1) volume :=
    integrableOn_ball_of_norm_le_rpow hd hα hbound hmeas
  exact hint.lintegral_lt_top

end ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.InverseNormPowerIntegrability
