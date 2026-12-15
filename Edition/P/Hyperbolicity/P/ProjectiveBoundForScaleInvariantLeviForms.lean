/- Reading edition
Uses invariance under simultaneous scaling and radial shifts to bound the absolute Levi
form of a smooth scale-invariant function by a constant times the projective form.
-/

import P.Hyperbolicity.C.ConeDiscVariationConditions

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.ScaleInvariantLeviBounds

variable {N : ℕ}

private lemma levi_form_congr_of_eventually_eq6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : leviForm2 f y v = leviForm2 g y v := by
  unfold leviForm2
  rw [h.fderiv.fderiv_eq]

private lemma cont_diff_at_weight_of_ne_zero2 {ψ : ComplexVec N → ℝ} (hψ : isScaleInvariantSmooth ψ) {y : ComplexVec N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 ψ y :=
  (hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma levi_smul_point_vector (hL : leviFormCalculus) {ψ : ComplexVec N → ℝ} (hψ : isScaleInvariantSmooth ψ) {y : ComplexVec N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : ComplexVec N) : leviForm2 ψ (c • y) (c • V) = leviForm2 ψ y V := by
  set L : ComplexVec N →L[ℂ] ComplexVec N := c • ContinuousLinearMap.id ℂ (ComplexVec N) with hLDef
  have hLSmul : ∀ z, L z = c • z := fun z => by simp [hLDef]
  have hcomp : ψ ∘ L = ψ := funext fun z => by simp [hLSmul, hψ.2 c z hc]
  have key := hL.2.1 (ComplexVec N) (ComplexVec N) ψ L y V (by rw [hLSmul]; exact cont_diff_at_weight_of_ne_zero2 hψ (smul_ne_zero hc hy))
    (L.analyticAt y)
  rw [hcomp, L.fderiv, hLSmul, hLSmul] at key
  exact key.symm

private lemma levi_add_radial (hL : leviFormCalculus) {ψ : ComplexVec N → ℝ} (hψ : isScaleInvariantSmooth ψ) {y : ComplexVec N}
    (hy : y ≠ 0) (a : ℂ) (V : ComplexVec N) : leviForm2 ψ y (a • y + V) = leviForm2 ψ y V := by
  set Φ : ℂ × ℂ → ComplexVec N := fun q => (1 + q.1) • y + ((1 + q.1) * q.2) • V with hΦ
  set P : ℂ × ℂ → ComplexVec N := fun q => y + q.2 • V with hP
  have hPhiDeriv : HasFDerivAt Φ ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight y +
      ((1 + (0 : ℂ × ℂ).1) • ContinuousLinearMap.snd ℂ ℂ ℂ +
        (0 : ℂ × ℂ).2 • ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) := by
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => 1 + q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ) :=
      (hasFDerivAt_fst).const_add 1
    exact (h1.smul_const y).add ((h1.mul hasFDerivAt_snd).smul_const V)
  have hPDeriv : HasFDerivAt P ((ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) :=
    (hasFDerivAt_snd.smul_const V).const_add y
  have hu : AnalyticAt ℂ (fun q : ℂ × ℂ => 1 + q.1) 0 := analyticAt_const.add analyticAt_fst
  have hPhiAnalytic : AnalyticAt ℂ Φ 0 :=
    (hu.smul analyticAt_const).add ((hu.mul analyticAt_snd).smul analyticAt_const)
  have hPa : AnalyticAt ℂ P 0 := analyticAt_const.add (analyticAt_snd.smul analyticAt_const)
  have hPhiZero : Φ 0 = y := by simp [hΦ]
  have hP0 : P 0 = y := by simp [hP]
  have e1 := hL.2.1 (ℂ × ℂ) (ComplexVec N) ψ Φ 0 (a, 1) (by rw [hPhiZero]; exact cont_diff_at_weight_of_ne_zero2 hψ hy) hPhiAnalytic
  have e2 := hL.2.1 (ℂ × ℂ) (ComplexVec N) ψ P 0 (a, 1) (by rw [hP0]; exact cont_diff_at_weight_of_ne_zero2 hψ hy) hPa
  rw [hPhiDeriv.fderiv, hPhiZero] at e1
  rw [hPDeriv.fderiv, hP0] at e2
  have hCompEq : ψ ∘ Φ =ᶠ[𝓝 0] ψ ∘ P := by
    have hDenomNe : ∀ᶠ q : ℂ × ℂ in 𝓝 0, 1 + q.1 ≠ 0 :=
      (continuous_const.add continuous_fst).continuousAt.eventually_ne (by simp)
    filter_upwards [hDenomNe] with q hq
    have : Φ q = (1 + q.1) • P q := by
      simp only [hΦ, hP, smul_add, mul_smul]
    simp only [Function.comp, this, hψ.2 _ _ hq]
  have hEval := levi_form_congr_of_eventually_eq6 hCompEq (a, 1)
  simp at e1 e2
  rw [← e1, ← e2, hEval]

private lemma norm_sq_le_sum_norm_sq5 (V : ComplexVec N) : ‖V‖ ^ 2 ≤ normSq2 V := by
  have h0 : 0 ≤ normSq2 V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ‖V‖ ≤ Real.sqrt (normSq2 V) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖V j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖V‖ ^ 2 ≤ Real.sqrt (normSq2 V) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = normSq2 V := Real.sq_sqrt h0

private lemma sum_norm_sq_smul10 (c : ℂ) (y : ComplexVec N) : normSq2 (c • y) = ‖c‖ ^ 2 * normSq2 y := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma star_dot_product_self_eq_sum_norm_sq5 (y : ComplexVec N) : star y ⬝ᵥ y = (normSq2 y : ℂ) := by
  simp only [dotProduct, normSq2, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Complex.conj_mul' (y i)

private lemma sum_norm_sq_pos5 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have : 0 < ‖y i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem exists_levi_bound_by_projective_form (hL : leviFormCalculus) (hG : GramExistenceAndDeterminantChange) {N : ℕ} (ψ : ComplexVec N → ℝ)
    (hψ : isScaleInvariantSmooth ψ) : ∃ K : ℝ, ∀ y : ComplexVec N, y ≠ 0 → ∀ V, |leviForm2 ψ y V| ≤ K * projectiveMetricSq y V := by
  set S : Set (ComplexVec N) := {y | normSq2 y = 1} with hS4
  have hNormCont : Continuous (fun y : ComplexVec N => normSq2 y) := by
    unfold normSq2; fun_prop
  have hS : IsCompact S := by
    refine isCompact_of_isClosed_isBounded (isClosed_eq hNormCont continuous_const) ?_
    refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ComplexVec N) 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖y‖ ^ 2 ≤ 1 := (norm_sq_le_sum_norm_sq5 y).trans (le_of_eq hy)
    nlinarith [norm_nonneg y]
  have hS0 : S ⊆ {0}ᶜ := fun y hy h0 => by
    simp only [mem_singleton_iff] at h0
    simp [hS4, h0, normSq2] at hy
  have hcont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ ψ) y) {0}ᶜ :=
    (hψ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by simp)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton (by simp)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hcont.mono hS0)
  have hFormBound : ∀ y ∈ S, ∀ W : ComplexVec N, |leviForm2 ψ y W| ≤ M / 2 * normSq2 W := by
    intro y hy W
    set D := fderiv ℝ (fderiv ℝ ψ) y
    have hNormIW : ‖(I • W : ComplexVec N)‖ = ‖W‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : |D W W| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs]; exact D.le_opNorm₂ W W
    have h2 : |D (I • W) (I • W)| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs, ← hNormIW]; exact D.le_opNorm₂ _ _
    have hD : ‖D‖ ≤ M := hM y hy
    have hW := norm_sq_le_sum_norm_sq5 W
    have hFormEq : leviForm2 ψ y W = (D W W + D (I • W) (I • W)) / 4 := rfl
    rw [hFormEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h3 : |D W W + D (I • W) (I • W)| ≤ 2 * (‖D‖ * ‖W‖ ^ 2) := by
      calc _ ≤ |D W W| + |D (I • W) (I • W)| := abs_add_le _ _
        _ ≤ _ := by nlinarith
    have h4 : ‖D‖ * ‖W‖ ^ 2 ≤ M * normSq2 W := by
      have : 0 ≤ ‖D‖ := norm_nonneg _
      calc ‖D‖ * ‖W‖ ^ 2 ≤ ‖D‖ * normSq2 W := mul_le_mul_of_nonneg_left hW this
        _ ≤ M * normSq2 W := mul_le_mul_of_nonneg_right hD ((sq_nonneg _).trans hW)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hPsiBound6 : ∀ y ∈ S, ∀ V : ComplexVec N, |leviForm2 ψ y V| ≤ M / 2 * projectiveMetricSq y V := by
    intro y hy V
    have hy0 : y ≠ 0 := fun h => hS0 hy (by simp [h])
    set a := star y ⬝ᵥ V
    set W := V - a • y with hW
    have hVW : V = a • y + W := by rw [hW]; abel
    have hOrth : star y ⬝ᵥ W = 0 := by
      rw [hW, dotProduct_sub, dotProduct_smul, star_dot_product_self_eq_sum_norm_sq5, show normSq2 y = 1 from hy]
      simp [a]
    have hGEq : projectiveMetricSq y V = normSq2 W := by
      have := (hG N 0).2 y hy0
      have e := (this.2 W).2.2.2 1 a one_ne_zero
      rw [one_smul, one_smul, add_comm] at e
      rw [hVW, e]
      simp only [projectiveMetricSq, hOrth, norm_zero, show normSq2 y = 1 from hy]
      ring
    rw [hGEq, hVW, levi_add_radial hL hψ hy0]
    exact hFormBound y hy W
  refine ⟨M / 2, fun y hy V => ?_⟩
  have hp := sum_norm_sq_pos5 hy
  set r := Real.sqrt (normSq2 y)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have hcyMem : c • y ∈ S := by
    show normSq2 (c • y) = 1
    rw [sum_norm_sq_smul10]
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_pow,
      Real.sq_sqrt hp.le, r]
    exact inv_mul_cancel₀ hp.ne'
  have e1 := levi_smul_point_vector hL hψ hy hc V
  have e2 := (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc
  rw [zero_smul, add_zero] at e2
  rw [← e1, ← e2]
  exact hPsiBound6 _ hcyMem _

end ArithmeticCore.Hyperbolic2.ScaleInvariantLeviBounds
