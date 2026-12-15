/- Reading edition
Uses smooth extension and polarization of symmetric real bilinear forms to bound mixed
Hessian differences in terms of a diagonal Levi form estimate.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.S.SmoothParameterIntervalIntegrals

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

variable {n : ℕ}

private theorem exists_smooth_extension_on_ball_two {v : ComplexVec n → ℝ} (hWitness : ContDiffOn ℝ ∞ v (ball 0 3)) :
    ∃ w : ComplexVec n → ℝ, ContDiff ℝ ∞ w ∧ EqOn w v (ball 0 2) := by
  let f : ContDiffBump (0 : ComplexVec n) := ⟨2, 5 / 2, by norm_num, by norm_num⟩
  refine ⟨fun x => f x * v x, ?_, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ ball (0 : ComplexVec n) 3
    · exact f.contDiff.contDiffAt.mul (hWitness.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hxs : x ∉ tsupport f := by
        rw [f.tsupport_eq]
        exact fun h => hx (closedBall_subset_ball (by norm_num : (5 / 2 : ℝ) < 3) h)
      have h0 : (fun x => f x * v x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxs] with z hz
        simp [hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · have : f x = 1 := f.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [this]

private theorem sup_norm_sq_le_norm_sq2 (a : ComplexVec n) : ‖a‖ ^ 2 ≤ normSq2 a := by
  have h : ‖a‖ ≤ Real.sqrt (normSq2 a) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖a‖ ^ 2 ≤ Real.sqrt (normSq2 a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = normSq2 a := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)

private theorem norm_sq_le_dim_mul_sup_norm_sq2 (a : ComplexVec n) : normSq2 a ≤ n * ‖a‖ ^ 2 := by
  calc normSq2 a ≤ ∑ _i : Fin n, ‖a‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a i) 2
    _ = n * ‖a‖ ^ 2 := by simp

private theorem sq_norm_parallelogram (a c : ComplexVec n) : normSq2 (a + c) + normSq2 (a - c) = 2 * normSq2 a + 2 * normSq2 c := by
  unfold normSq2
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := parallelogram_law_with_norm ℝ (a i) (c i)
  simp only [Pi.add_apply, Pi.sub_apply, sq]
  linarith

private theorem sq_norm_I_smul (b : ComplexVec n) : normSq2 (I • b) = normSq2 b := by
  simp [normSq2]

private theorem nonneg_of_abs_le_mul_sq_norm {Λ r : ℝ} {a : ComplexVec n} (h : |r| ≤ Λ * normSq2 a) (ha : a ≠ 0) :
    0 ≤ Λ := by
  have h1 : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.2 ha) 2
  have h2 := sup_norm_sq_le_norm_sq2 a
  by_contra hneg
  nlinarith [abs_nonneg r, not_le.mp hneg]

private theorem mixed_difference_le_of_levi_bound {S : ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ} (hS : ∀ a b, S a b = S b a)
    {Λ : ℝ} (hΛ : ∀ a, |(S a a + S (I • a) (I • a)) / 4| ≤ Λ * normSq2 a) (u y : ComplexVec n) :
    |S u (I • y) - S (I • u) y| ≤ 4 * n * Λ * ‖u‖ * ‖y‖ := by
  set L : ComplexVec n → ℝ := fun a => (S a a + S (I • a) (I • a)) / 4 with hL
  have key : ∀ a b : ComplexVec n, S a (I • b) - S (I • a) b = L (a + I • b) - L (a - I • b) := by
    intro a b
    have e1 : I • (a + I • b) = I • a - b := by
      rw [smul_add, smul_smul, I_mul_I, neg_one_smul, sub_eq_add_neg]
    have e2 : I • (a - I • b) = I • a + b := by
      rw [smul_sub, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add]
    simp only [hL, e1, e2, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    rw [hS (I • b) a, hS b (I • a)]
    ring
  have bound : ∀ a b : ComplexVec n, |S a (I • b) - S (I • a) b| ≤ 2 * Λ * (normSq2 a + normSq2 b) := by
    intro a b
    rw [key]
    have hp := sq_norm_parallelogram a (I • b)
    rw [sq_norm_I_smul] at hp
    calc |L (a + I • b) - L (a - I • b)| ≤ |L (a + I • b)| + |L (a - I • b)| := abs_sub _ _
      _ ≤ Λ * normSq2 (a + I • b) + Λ * normSq2 (a - I • b) := add_le_add (hΛ _) (hΛ _)
      _ = 2 * Λ * (normSq2 a + normSq2 b) := by rw [← mul_add, hp]; ring
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hUnit : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hLamNonneg4 : 0 ≤ Λ := nonneg_of_abs_le_mul_sq_norm (hΛ u) hu
  set a : ComplexVec n := ‖u‖⁻¹ • u with haDef
  set b : ComplexVec n := ‖y‖⁻¹ • y with hbDef2
  have ha : ‖a‖ = 1 := by rw [haDef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hUnit.ne']
  have hb : ‖b‖ = 1 := by rw [hbDef2, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny.ne']
  have hu' : u = ‖u‖ • a := by rw [haDef, smul_smul, mul_inv_cancel₀ hUnit.ne', one_smul]
  have hy' : y = ‖y‖ • b := by rw [hbDef2, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
  have hScale9 : S u (I • y) - S (I • u) y = ‖u‖ * ‖y‖ * (S a (I • b) - S (I • a) b) := by
    conv_lhs => rw [hu', hy', smul_comm I ‖u‖ a, smul_comm I ‖y‖ b]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hna := norm_sq_le_dim_mul_sup_norm_sq2 a
  have hnb := norm_sq_le_dim_mul_sup_norm_sq2 b
  rw [ha] at hna
  rw [hb] at hnb
  rw [hScale9, abs_mul, abs_of_pos (mul_pos hUnit hny)]
  calc ‖u‖ * ‖y‖ * |S a (I • b) - S (I • a) b| ≤ ‖u‖ * ‖y‖ * (2 * Λ * (normSq2 a + normSq2 b)) := by
        gcongr; exact bound a b
    _ ≤ ‖u‖ * ‖y‖ * (2 * Λ * (n + n)) := by
        gcongr <;> nlinarith
    _ = 4 * n * Λ * ‖u‖ * ‖y‖ := by ring

theorem paired_input_of_mixed_hessian_bound : PairedInputConditionStep := by
  intro _ _ n
  refine ⟨4 * n, fun v Λ hWitness hΛ => ?_⟩
  obtain ⟨w, hw, hwv⟩ := exists_smooth_extension_on_ball_two hWitness
  have hw1 : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (m := ∞) (by simp)
  have hWeightAux4 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ w)) := hw1.fderiv_right (m := ∞) (by simp)
  have hc1 : Continuous (fderiv ℝ w) := hw1.continuous
  have hcBound3 : Continuous (fderiv ℝ (fderiv ℝ w)) := hWeightAux4.continuous
  have hD1 : ∀ z, HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) z) z := fun z =>
    (hw1.differentiable (by simp) z).hasFDerivAt
  have hLevi : ∀ z ∈ ball (0 : ComplexVec n) 2, ∀ a : ComplexVec n,
      |(fderiv ℝ (fderiv ℝ w) z a a + fderiv ℝ (fderiv ℝ w) z (I • a) (I • a)) / 4| ≤ Λ * normSq2 a := by
    intro z hz a
    have heq : fderiv ℝ (fderiv ℝ w) z = fderiv ℝ (fderiv ℝ v) z :=
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hwv).fderiv.fderiv_eq
    rw [heq]
    exact hΛ z (ball_subset_ball (by norm_num) hz) a
  have hsymm : ∀ z a b, fderiv ℝ (fderiv ℝ w) z a b = fderiv ℝ (fderiv ℝ w) z b a := fun z a b =>
    (hw.contDiffAt.isSymmSndFDerivAt (by simp)) a b
  set F : ComplexVec n → ℝ → ℝ := fun y t => fderiv ℝ w (t • y) (I • y) with hFDef3
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    (hw1.comp (contDiff_snd.smul contDiff_fst)).clm_apply (contDiff_fst.const_smul I)
  set Q : ComplexVec n → ℝ := fun y => ∫ t in (0 : ℝ)..1, F y t with hQEq2
  have hQ : ContDiff ℝ ∞ Q := SmoothIntervalIntegrals.contDiff_infty_interval_integral hF 0 1
  have hwAux8 : ContDiff ℝ ∞ (fun y => (w y : ℂ)) := ofRealCLM.contDiff.comp hw
  have hQCAux : ContDiff ℝ ∞ (fun y => (Q y : ℂ)) := ofRealCLM.contDiff.comp hQ
  refine ⟨fun y => (w y : ℂ) - I * (Q y : ℂ), (hwAux8.sub (contDiff_const.mul hQCAux)).contDiffOn,
    fun y hy => ⟨?_, fun u => ?_⟩⟩
  · have hy2 : y ∈ ball (0 : ComplexVec n) 2 := ball_subset_ball (by norm_num) hy
    have hTailBound : ((w y : ℂ) - I * (Q y : ℂ)).re = v y := by simp [hwv hy2]
    show |((w y : ℂ) - I * (Q y : ℂ)).re - v y| ≤ _
    rw [hTailBound, sub_self, abs_zero]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hLamNonneg4 : 0 ≤ Λ := nonneg_of_abs_le_mul_sq_norm (hΛ y (ball_subset_ball (by norm_num) hy) y) hy0
    positivity
  have hScaledY : ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ ball (0 : ComplexVec n) 2 := by
    intro t ht
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have := mem_ball_zero_iff.1 hy
    nlinarith [ht.2, norm_nonneg y]
  have hSlice : ∀ t : ℝ, fderiv ℝ (fun z => F z t) y =
      (fderiv ℝ (Function.uncurry F) (y, t)).comp (ContinuousLinearMap.inl ℝ (ComplexVec n) ℝ) := by
    intro t
    have h1 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (y, t)) (y, t) :=
      (hF.differentiable (by simp) (y, t)).hasFDerivAt
    exact (h1.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y t)).fderiv
  have hint : IntervalIntegrable (fun t => fderiv ℝ (fun z => F z t) y) volume 0 1 := by
    simp_rw [hSlice]
    exact (((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const).intervalIntegrable 0 1
  have hE : ∀ u', |fderiv ℝ Q y u' - fderiv ℝ w y (I • u')| ≤ 4 * n * Λ * ‖u'‖ * ‖y‖ := by
    intro u'
    have hK : ∀ t : ℝ, HasFDerivAt (fun z => F z t)
        ((fderiv ℝ w (t • y)).comp (I • ContinuousLinearMap.id ℝ (ComplexVec n)) +
          ((fderiv ℝ (fderiv ℝ w) (t • y)).comp (t • ContinuousLinearMap.id ℝ (ComplexVec n))).flip (I • y)) y :=
      fun t => ((hD1 (t • y)).comp y ((hasFDerivAt_id y).const_smul t)).clm_apply
        ((hasFDerivAt_id y).const_smul I)
    have hPairAux3 : fderiv ℝ Q y u' = ∫ t in (0 : ℝ)..1,
        (fderiv ℝ w (t • y) (I • u') + t * fderiv ℝ (fderiv ℝ w) (t • y) u' (I • y)) := by
      rw [(SmoothIntervalIntegrals.has_fderiv_at_interval_integral (hF.of_le (by simp)) 0 1 y).fderiv,
        ContinuousLinearMap.intervalIntegral_apply hint]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [(hK t).fderiv]
    have hG : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s * fderiv ℝ w (s • y) (I • u'))
        (fderiv ℝ w (t • y) (I • u') + t * fderiv ℝ (fderiv ℝ w) (t • y) y (I • u')) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ w (s • y))
          (fderiv ℝ (fderiv ℝ w) (t • y) ((1 : ℝ) • y)) t :=
        (hD1 (t • y)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const y)
      have h3 := (hasDerivAt_id t).mul (h1.clm_apply (hasDerivAt_const t (I • u')))
      convert h3 using 1
      · rfl
      · simp
    have hMemA : Continuous fun t : ℝ =>
        fderiv ℝ w (t • y) (I • u') + t * fderiv ℝ (fderiv ℝ w) (t • y) u' (I • y) := by fun_prop
    have hB3 : Continuous fun t : ℝ =>
        fderiv ℝ w (t • y) (I • u') + t * fderiv ℝ (fderiv ℝ w) (t • y) y (I • u') := by fun_prop
    have hwu : fderiv ℝ w y (I • u') = ∫ t in (0 : ℝ)..1,
        (fderiv ℝ w (t • y) (I • u') + t * fderiv ℝ (fderiv ℝ w) (t • y) y (I • u')) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) (hB3.intervalIntegrable 0 1)]
      simp
    rw [hPairAux3, hwu, ← intervalIntegral.integral_sub (hMemA.intervalIntegrable 0 1) (hB3.intervalIntegrable 0 1)]
    have hEq2 : ∫ t in (0 : ℝ)..1, ((fderiv ℝ w (t • y) (I • u') +
          t * fderiv ℝ (fderiv ℝ w) (t • y) u' (I • y)) -
        (fderiv ℝ w (t • y) (I • u') + t * fderiv ℝ (fderiv ℝ w) (t • y) y (I • u'))) =
        ∫ t in (0 : ℝ)..1, t * (fderiv ℝ (fderiv ℝ w) (t • y) u' (I • y) -
          fderiv ℝ (fderiv ℝ w) (t • y) (I • u') y) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hsymm (t • y) y (I • u')]
      ring
    rw [hEq2]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 4 * n * Λ * ‖u'‖ * ‖y‖) (f := fun t => t * (fderiv ℝ (fderiv ℝ w) (t • y) u' (I • y) -
          fderiv ℝ (fderiv ℝ w) (t • y) (I • u') y)) ?_
    · simpa using hb
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hB := mixed_difference_le_of_levi_bound (hsymm (t • y)) (hLevi _ (hScaledY t ⟨ht.1.le, ht.2⟩)) u' y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
    calc t * |fderiv ℝ (fderiv ℝ w) (t • y) u' (I • y) - fderiv ℝ (fderiv ℝ w) (t • y) (I • u') y|
        ≤ 1 * |fderiv ℝ (fderiv ℝ w) (t • y) u' (I • y) - fderiv ℝ (fderiv ℝ w) (t • y) (I • u') y| := by
          gcongr; exact ht.2
      _ ≤ 4 * n * Λ * ‖u'‖ * ‖y‖ := by rw [one_mul]; exact hB
  have hNatDegEq : fderiv ℝ (fun y => (w y : ℂ) - I * (Q y : ℂ)) y =
      ofRealCLM.comp (fderiv ℝ w y) - I • ofRealCLM.comp (fderiv ℝ Q y) :=
    ((ofRealCLM.hasFDerivAt.comp y (hw.differentiable (by simp) y).hasFDerivAt).sub
      ((ofRealCLM.hasFDerivAt.comp y (hQ.differentiable (by simp) y).hasFDerivAt).const_mul I)).fderiv
  have hConeMeasurable : I • I • u = -u := by rw [smul_smul, I_mul_I, neg_one_smul]
  have h1 := hE u
  have h2 := hE (I • u)
  rw [hConeMeasurable, map_neg, sub_neg_eq_add, norm_smul, norm_I, one_mul] at h2
  unfold wirtingerDbar
  rw [hNatDegEq]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ofRealCLM_apply, smul_eq_mul]
  have hexpr : ((fderiv ℝ w y u : ℂ) - I * (fderiv ℝ Q y u : ℂ) +
      I * ((fderiv ℝ w y (I • u) : ℂ) - I * (fderiv ℝ Q y (I • u) : ℂ))) / 2 =
      (((fderiv ℝ Q y (I • u) + fderiv ℝ w y u : ℝ) : ℂ) -
        I * ((fderiv ℝ Q y u - fderiv ℝ w y (I • u) : ℝ) : ℂ)) / 2 := by
    push_cast
    linear_combination (-(fderiv ℝ Q y (I • u) : ℂ) / 2) * I_sq
  rw [hexpr, norm_div, RCLike.norm_ofNat]
  calc ‖(((fderiv ℝ Q y (I • u) + fderiv ℝ w y u : ℝ) : ℂ) -
        I * ((fderiv ℝ Q y u - fderiv ℝ w y (I • u) : ℝ) : ℂ))‖ / 2
      ≤ (|fderiv ℝ Q y (I • u) + fderiv ℝ w y u| + |fderiv ℝ Q y u - fderiv ℝ w y (I • u)|) / 2 := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ 4 * n * Λ * ‖y‖ * ‖u‖ := by linarith

end ArithmeticCore.Hyperbolic2
