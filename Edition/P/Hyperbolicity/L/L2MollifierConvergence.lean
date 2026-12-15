/- Reading edition
Shows convolution with normalized smooth bumps is an L² contraction producing continuous
L² functions, and that shrinking bumps with bounded eccentricity converge to the original
function in L² norm.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Convolution ENNReal

namespace ArithmeticCore.Hyperbolic2.L2MollifierConvergence

variable {n : ℕ}

private theorem rpow_two_eq_sq (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ 2 := by
  rw [← ENNReal.rpow_natCast]; norm_num

private theorem lintegral_jensen_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w h : α → ℝ≥0∞} (hw : AEMeasurable w μ) (hh : AEMeasurable h μ) (h1 : ∫⁻ a, w a ∂μ = 1) :
    (∫⁻ a, w a * h a ∂μ) ^ 2 ≤ ∫⁻ a, w a * h a ^ 2 ∂μ := by
  have hPoint4 : ∀ a, w a * h a = w a ^ (1 / 2 : ℝ) * (w a * h a ^ 2) ^ (1 / 2 : ℝ) := by
    intro a
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ← rpow_two_eq_sq,
      ← ENNReal.rpow_mul]
    norm_num
  have key := ENNReal.lintegral_mul_norm_pow_le hw (hw.mul (hh.pow_const 2)) (p := 1 / 2) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [h1, ENNReal.one_rpow, one_mul] at key
  calc (∫⁻ a, w a * h a ∂μ) ^ 2 = (∫⁻ a, w a ^ (1 / 2 : ℝ) * (w a * h a ^ 2) ^ (1 / 2 : ℝ) ∂μ) ^ 2 := by
        simp_rw [← hPoint4]
    _ ≤ ((∫⁻ a, w a * h a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
        simpa only [Pi.mul_apply] using key
    _ = ∫⁻ a, w a * h a ^ 2 ∂μ := by
        rw [← rpow_two_eq_sq, ← ENNReal.rpow_mul]; norm_num

private theorem lintegral_sq_conv_le {ρ : ComplexVec n → ℝ} (hRhoNonneg15 : ∀ t, 0 ≤ ρ t)
    (hRhoInt : Integrable ρ) (hRhoIntegralOne : ∫ t, ρ t = 1) {f : ComplexVec n → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ y, ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) y‖ₑ ^ 2 ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have hw1 : ∫⁻ t, ENNReal.ofReal (ρ t) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hRhoInt (Eventually.of_forall hRhoNonneg15), hRhoIntegralOne,
      ENNReal.ofReal_one]
  have hw2 : AEMeasurable (fun t => ENNReal.ofReal (ρ t)) volume := hRhoInt.aemeasurable.ennreal_ofReal
  have hProdBound : AEStronglyMeasurable (fun p : ComplexVec n × ComplexVec n => (lsmul ℝ ℝ) ((fun _ => (1 : ℝ)) p.2) (f (p.1 - p.2)))
      (volume.prod volume) :=
    aestronglyMeasurable_const.convolution_integrand (lsmul ℝ ℝ) hf
  have hH : AEMeasurable (Function.uncurry fun y t => ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ ^ 2)
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : ComplexVec n × ComplexVec n => ENNReal.ofReal (ρ p.2))
        (volume.prod volume) := hw2.comp_snd
    have h2 : AEMeasurable (fun p : ComplexVec n × ComplexVec n => ‖f (p.1 - p.2)‖ₑ ^ 2)
        (volume.prod volume) := by simpa using hProdBound.enorm.pow_const 2
    exact h1.mul h2
  calc ∫⁻ y, ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) y‖ₑ ^ 2
      ≤ ∫⁻ y, ∫⁻ t, ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ ^ 2 := by
        refine lintegral_mono fun y => ?_
        have hb : ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) y‖ₑ ≤ ∫⁻ t, ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ := by
          rw [convolution_def]
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
          rw [lsmul_apply, enorm_smul, Real.enorm_eq_ofReal (hRhoNonneg15 t)]
        have hfy : AEMeasurable (fun t => ‖f (y - t)‖ₑ) volume :=
          (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume y)).enorm
        exact le_trans (pow_le_pow_left₀ (by positivity) hb 2) (lintegral_jensen_sq hw2 hfy hw1)
    _ = ∫⁻ t, ∫⁻ y, ENNReal.ofReal (ρ t) * ‖f (y - t)‖ₑ ^ 2 := lintegral_lintegral_swap hH
    _ = ∫⁻ t, ENNReal.ofReal (ρ t) * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun y => ‖f y‖ₑ ^ 2) t]
    _ = ∫⁻ y, ‖f y‖ₑ ^ 2 := by rw [lintegral_mul_const'' _ hw2, hw1, one_mul]

private theorem eLpNorm_two_eq {g : ComplexVec n → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume = (∫⁻ y, ‖g y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simp

private theorem continuous_bump_conv (φ : ContDiffBump (0 : ComplexVec n)) {f : ComplexVec n → ℂ}
    (hf : MemLp f 2) : Continuous (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
  φ.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ) φ.continuous_normed
    (hf.locallyIntegrable one_le_two)

theorem eLpNorm_bump_conv_le (φ : ContDiffBump (0 : ComplexVec n)) {f : ComplexVec n → ℂ} (hf : MemLp f 2) :
    eLpNorm (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 volume ≤ eLpNorm f 2 volume := by
  rw [eLpNorm_two_eq (continuous_bump_conv φ hf).aestronglyMeasurable,
    eLpNorm_two_eq hf.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (lintegral_sq_conv_le (ρ := φ.normed volume)
    (fun t => φ.nonneg_normed t) φ.integrable_normed φ.integral_normed hf.aestronglyMeasurable)
    (by norm_num)

theorem memLp_bump_conv (φ : ContDiffBump (0 : ComplexVec n)) {f : ComplexVec n → ℂ} (hf : MemLp f 2) :
    MemLp (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 := by
  have hlt : eLpNorm (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 volume < ⊤ :=
    (eLpNorm_bump_conv_le φ hf).trans_lt hf.eLpNorm_lt_top
  exact hlt

private theorem enorm_parallelogram (a b : ℂ) :
    ‖a - b‖ₑ ^ 2 + ‖a + b‖ₑ ^ 2 = 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ a b
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  nlinarith [h]

theorem tendsto_bump_conv_L2 {φ : ℕ → ContDiffBump (0 : ComplexVec n)} {K : ℝ}
    (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0)) (h'φ : ∀ k, (φ k).rOut ≤ K * (φ k).rIn)
    {f : ComplexVec n → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k => eLpNorm ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f - f) 2 volume) atTop
      (𝓝 0) := by
  set a : ℕ → ComplexVec n → ℂ := fun k => (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hae : ∀ᵐ y, Tendsto (fun k => a k y) atTop (𝓝 (f y)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ (Eventually.of_forall h'φ)
      (hf.locallyIntegrable one_le_two)
  have hFrameEstimate : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have has_transfer : ∀ k, AEStronglyMeasurable (a k) volume := fun k =>
    (continuous_bump_conv (φ k) hf).aestronglyMeasurable
  set A := ∫⁻ y, ‖f y‖ₑ ^ 2 with hADef
  have hA : A ≠ ⊤ := by
    have h := hf.eLpNorm_lt_top
    rw [eLpNorm_two_eq hFrameEstimate] at h
    have h2 : ∀ x : ℝ≥0∞, x = (x ^ (1 / 2 : ℝ)) ^ 2 := fun x => by
      rw [← rpow_two_eq_sq, ← ENNReal.rpow_mul]; norm_num
    rw [h2 A]
    exact ENNReal.pow_ne_top h.ne
  have hPowEstimate : ∀ k, ∫⁻ y, ‖a k y‖ₑ ^ 2 ≤ A := fun k =>
    lintegral_sq_conv_le (ρ := (φ k).normed volume) (fun t => (φ k).nonneg_normed t)
      (φ k).integrable_normed (φ k).integral_normed hFrameEstimate
  have growthLabelVertex : ∀ k, (∫⁻ y, ‖a k y - f y‖ₑ ^ 2) + ∫⁻ y, ‖a k y + f y‖ₑ ^ 2 ≤ 4 * A := by
    intro k
    have hm : AEMeasurable (fun y => ‖a k y - f y‖ₑ ^ 2) volume :=
      ((has_transfer k).sub hFrameEstimate).enorm.pow_const 2
    rw [← lintegral_add_left' hm]
    calc ∫⁻ y, (‖a k y - f y‖ₑ ^ 2 + ‖a k y + f y‖ₑ ^ 2)
        = ∫⁻ y, (2 * ‖a k y‖ₑ ^ 2 + 2 * ‖f y‖ₑ ^ 2) :=
          lintegral_congr fun y => enorm_parallelogram (a k y) (f y)
      _ = 2 * (∫⁻ y, ‖a k y‖ₑ ^ 2) + 2 * A := by
          rw [lintegral_add_left' (((has_transfer k).enorm.pow_const 2).const_mul 2),
            lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * A + 2 * A := by gcongr; exact hPowEstimate k
      _ = 4 * A := by ring
  have hIntegralBound5 : 4 * A ≤ liminf (fun k => ∫⁻ y, ‖a k y + f y‖ₑ ^ 2) atTop := by
    calc 4 * A = ∫⁻ y, liminf (fun k => ‖a k y + f y‖ₑ ^ 2) atTop := by
          rw [hADef, ← lintegral_const_mul' _ _ (by norm_num)]
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with y hy
          have ht : Tendsto (fun k => ‖a k y + f y‖ₑ ^ 2) atTop (𝓝 (‖f y + f y‖ₑ ^ 2)) :=
            ((ENNReal.continuous_pow 2).tendsto _).comp
              ((continuous_enorm.tendsto _).comp (hy.add tendsto_const_nhds))
          rw [ht.liminf_eq, ← two_mul, enorm_mul]
          have : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm]; norm_num
          rw [this, mul_pow]; norm_num
      _ ≤ _ := lintegral_liminf_le' fun k => ((has_transfer k).add hFrameEstimate).enorm.pow_const 2
  have hX : Tendsto (fun k => ∫⁻ y, ‖a k y - f y‖ₑ ^ 2) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h4 : 4 * A ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hA
    rcases eq_or_ne A 0 with hNonneg | hNonneg
    · refine Eventually.of_forall fun k => ?_
      have h := growthLabelVertex k
      rw [hNonneg, mul_zero] at h
      exact (le_self_add.trans h).trans (by positivity)
    have hlt : 4 * A - ε < liminf (fun k => ∫⁻ y, ‖a k y + f y‖ₑ ^ 2) atTop :=
      lt_of_lt_of_le (ENNReal.sub_lt_self h4 (by simp [hNonneg]) hε.ne') hIntegralBound5
    filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
    have hY : ∫⁻ y, ‖a k y + f y‖ₑ ^ 2 ≠ ⊤ := ne_top_of_le_ne_top h4 (le_add_self.trans (growthLabelVertex k))
    have h1 : 4 * A ≤ ε + ∫⁻ y, ‖a k y + f y‖ₑ ^ 2 := by
      rw [add_comm]; exact tsub_le_iff_right.mp hk.le
    exact (ENNReal.add_le_add_iff_right hY).mp ((growthLabelVertex k).trans h1)
  have heq : ∀ k, eLpNorm (a k - f) 2 volume = (∫⁻ y, ‖a k y - f y‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
    fun k => eLpNorm_two_eq ((has_transfer k).sub hFrameEstimate)
  refine (tendsto_congr heq).mpr ?_
  have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hX
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

end ArithmeticCore.Hyperbolic2.L2MollifierConvergence
