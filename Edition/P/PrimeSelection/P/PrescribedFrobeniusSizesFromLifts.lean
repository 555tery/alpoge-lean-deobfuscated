/- Reading edition
Derives a logarithmic bound from the square-root scale condition and uses the resulting
spacing estimate to construct Frobenius systems with prescribed sizes from lifts.
-/

import P.PrimeSelection.P.PrimeSelectionGrowthReductionsPart2
import P.Arithmetic.S.ScaleHypothesisParameterChoice

noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone E E.scaleParams E.PrimeLifting

theorem containsSpecialLinear_of_bounds {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t) (hIndexJ : t ^ (levelParameter2 n * 530) ≤ J)
    (hLogBound28 : Real.log J ≤ t) : ContainsSpecialLinear2 n (levelParameter2 n) (levelParameter2 n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ hWMeasurable 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ hWMeasurable 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have hLeMax : 2000 ≤ hWMeasurable 2000 n := le_max_right _ _
  have ResidueVector : (hWMeasurable 2000 n : ℝ) + 1 ≤ ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have scale2 : ∀ k ≤ levelParameter2 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hIndexJ
  have hTLeJ : t ≤ J := by simpa using scale2 1 (by unfold levelParameter2; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (levelParameter2 n * 530) ≤ J := hIndexJ
  have hGrowthMulLeT : ((levelParameter2 n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((levelParameter2 n * 530 : ℕ) : ℝ) ≤ (levelParameter2 n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (levelParameter2 n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := hLogBound28
  exact ⟨hLogBound28, by linarith, by unfold levelParameter2; omega, ⟨hGrowthMulLeT, by linarith, by nlinarith⟩, hC,
    scale2 _ (by unfold levelParameter2; omega)⟩

theorem log_le_of_sqrt_bound {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t) (hIndexJ : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ hWMeasurable 2000 n := Nat.cast_nonneg _
  have ResidueVector : (1 : ℝ) ≤ ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have hLogJNonneg : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans hIndexJ)
  have scale2 : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem realize_sizes_of_lifts : PrimeFrameOfLifts := by
  intro hL A d hc n J t 𝔖 hn hT hIndexJ hGrowthAux h𝔖 card
  have hB := containsSpecialLinear_of_bounds hT hIndexJ (log_le_of_sqrt_bound hn hT hIndexJ hGrowthAux)
  have hTwentyLe : (20 : ℝ) ≤ t := by linarith [hB.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]
  have scale2 : ∀ k ≤ levelParameter2 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hIndexJ
  have lifts := hL d hc n J t hn hT hB.t_pow_c_le hGrowthAux
  have small : 3 * scaleParams.etaOfScale t < 1 - 1 / 2 := by
    have : scaleParams.etaOfScale t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hTwentyLe) 2
    linarith
  obtain ⟨ζ, ζ', hZeta, hZetaSpec⟩ := scale_estimates_of_approx_property (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.twenty_le_b])
    (by linarith) small (scale2 _ (by unfold levelParameter2; omega)) (by linarith [hB.powerBound3]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := scaleParams.Setup2.exists_frobeniusData_of_ingredients (ArithmeticCore.E.Setup2.isWindowWeight.interval_selection_of_prime_count ArithmeticCore.E.Setup2.isWindowWeight.prime_count_lower_bound)
    (scaleParams.Setup2.coordinateApprox_of_certificate scaleParams.Setup2.centeredCoordinateCertificates_holds) (scaleParams.Setup2.updateGramBound_of_fiberEstimate ArithmeticCore.E.Setup2.fiber_identity_gram_estimate)
    scaleParams.Setup2.primeIntervalLocalLaws_holds scaleParams.Setup2.MomentComparison.scaleMomentBounds_holds
    ⟨levelParameter2 n, levelParameter2 n * 530, 2000, J, t, hc, hB, ζ, ζ', hZeta, hZetaSpec⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end ArithmeticCore.PrimeBounds
