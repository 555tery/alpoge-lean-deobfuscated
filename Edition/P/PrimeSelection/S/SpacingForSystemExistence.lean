/- Reading edition
Derives a logarithmic bound from the intermediate scale inequality and uses it to
establish the spacing conditions needed for system existence.
-/

import P.PrimeSelection.T.TowerBoundAssembly
import P.ExplicitBounds.C.CoordinateUpdateGramBounds
import P.ExplicitBounds.P.PrimeWindowCounting
import P.Arithmetic.Q.QuadraticScaleMomentComparison
import P.Arithmetic.C.CenteredCoordinateCertificateTransfer
import P.Arithmetic.C.CoordinateUpdateGramErrorBounds
import P.Arithmetic.S.ScalePrimeFrameProperties
import P.Arithmetic.G.GoodApproximationSystemAssembly

noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone E E.ScaleApproximation E.PrimeLifting

theorem spacing_of_log_le_scale {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((ArithBounds.orderCutoff 2000 n :
    ℝ) + 1) ^ 3 ≤ t) (hScalePowerLeJ : t ^ (growthParameter n * 530) ≤ J)
    (hLogBound28 : Real.log J ≤ t) : ArithBounds.LargeScaleConditions n (growthParameter n) (growthParameter n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ ArithBounds.orderCutoff 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ ArithBounds.orderCutoff 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have hTwoThousandLeMax : 2000 ≤ ArithBounds.orderCutoff 2000 n := le_max_right _ _
  have ResidueVector : (ArithBounds.orderCutoff 2000 n : ℝ) + 1 ≤ ((ArithBounds.orderCutoff 2000 n : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((ArithBounds.orderCutoff 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have scale2 : ∀ k ≤ growthParameter n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hScalePowerLeJ
  have hTLeJ : t ≤ J := by simpa using scale2 1 (by unfold growthParameter; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (growthParameter n * 530) ≤ J := hScalePowerLeJ
  have hGrowthMulLeT : ((growthParameter n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((growthParameter n * 530 : ℕ) : ℝ) ≤ (growthParameter n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (growthParameter n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := hLogBound28
  exact ⟨hLogBound28, by linarith, by unfold growthParameter; omega, ⟨hGrowthMulLeT, by linarith, by nlinarith⟩, hC,
    scale2 _ (by unfold growthParameter; omega)⟩

theorem log_le_of_sqrt_scale_bound {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((ArithBounds.orderCutoff 2000 n :
    ℝ) + 1) ^ 3 ≤ t) (hScalePowerLeJ : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ ArithBounds.orderCutoff 2000 n := Nat.cast_nonneg _
  have ResidueVector : (1 : ℝ) ≤ ((ArithBounds.orderCutoff 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have hLogJNonneg : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans hScalePowerLeJ)
  have scale2 : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem realize_sizes_of_lifts : PrimeFrameOfLifts := by
  intro hL A d hc n J t 𝔖 hn hT hScalePowerLeJ hGrowthAux h𝔖 card
  have hB := spacing_of_log_le_scale hT hScalePowerLeJ (log_le_of_sqrt_scale_bound hn hT hScalePowerLeJ hGrowthAux)
  have hTwentyLeT : (20 : ℝ) ≤ t := by linarith [hB.htLarge.2.1, Nat.cast_nonneg (α := ℝ) n]
  have scale2 : ∀ k ≤ growthParameter n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hScalePowerLeJ
  have lifts := hL d hc n J t hn hT hB.hPowC hGrowthAux
  have small : 3 * ScaleApproximation.etaOfScale t < 1 - 1 / 2 := by
    have : ScaleApproximation.etaOfScale t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hTwentyLeT) 2
    linarith
  obtain ⟨ζ, ζ', hZetaSpec, hZetaPrimeSpec⟩ := scale_estimates_of_approx_property (θ :=
      1 / 2) le_rfl (by norm_num) (by linarith [hB.hbLarge])
    (by linarith) small (scale2 _ (by unfold growthParameter; omega)) (by linarith [hB.hJLarge]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := ScaleApproximation.Setup2.good_system_assembly
      (ArithBounds.prime_window_avoid_of_card ArithBounds.prime_window_card_lower)
    (ScaleApproximation.Setup2.coordinate_approx_of_certificates ScaleApproximation.Setup2.centered_coordinate_certificates)
        (ScaleApproximation.Setup2.coordinate_update_reduction ArithBounds.gram_bound_generic)
    ScaleApproximation.Setup2.prime_frame_properties ScaleApproximation.Setup2.MomentComparison.scale_moment_bounds
    ⟨growthParameter n, growthParameter n * 530, 2000, J, t, hc, hB, ζ, ζ', hZetaSpec, hZetaPrimeSpec⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end ArithmeticCore.PrimeBounds
