/- Reading edition
Uses polar coordinates on the unit disc to show the circle average minus the centre value
equals a log weighted Levi integral, and that a disc integral of ∂̄g equals a circle
average.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2

private lemma continuous_circleMap_uncurry : Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
  unfold circleMap; fun_prop

private lemma circleMap_mem_closedBall_one {r : ℝ} (θ : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    circleMap 0 r θ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hr.1]
  exact hr.2

private lemma integral_ball_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) : ∫ z in ball (0 : ℂ) 1, F z =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, p.1 • F (circleMap 0 p.1 p.2) := by
  have hS : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := measurableSet_Ioo.prod MeasurableSet.univ
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    (g := (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator (fun p => p.1 • F (circleMap 0 p.1 p.2)))]
  · have hLevelSet : (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ∩ (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =
        Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
      ext p
      simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_univ, and_true]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h1, h3⟩
    rw [setIntegral_indicator hS, hLevelSet]
  · rintro p ⟨hp1, -⟩
    have hsymm : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
      rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [hsymm]
    have hn : ‖circleMap 0 p.1 p.2‖ = p.1 := by
      rw [norm_circleMap_zero, abs_of_pos (mem_Ioi.mp hp1)]
    by_cases h : p.1 < 1
    · rw [indicator_of_mem (by simpa [mem_ball, hn] using h),
        indicator_of_mem (show p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) from ⟨⟨hp1, h⟩, mem_univ _⟩)]
    · rw [indicator_of_notMem (by simpa [mem_ball, hn] using h), smul_zero,
        indicator_of_notMem (fun hp => h hp.1.2)]

private lemma integral_polar_eq_iter_radius_angle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (hf : IntegrableOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)) :
    ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, f p =
      ∫ r in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi, f (r, θ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [Measure.volume_eq_prod] at hf ⊢
  rw [setIntegral_prod f hf, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  rw [intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo]

private lemma integral_polar_eq_iter_angle_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (hf : IntegrableOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)) :
    ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, f p =
      ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..1, f (r, θ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hf' : Integrable (f ∘ Prod.swap) ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod
      (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
    exact hf.swap
  rw [Measure.prod_restrict] at hf'
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod (fun z => f z.swap) hf',
    intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rfl

private lemma integrableOn_polar_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {K : ℝ × ℝ → E} (hK : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi)) :
    IntegrableOn K (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
  exact (hK.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private lemma integrableOn_log_mul_polar {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi)) :
    IntegrableOn (fun p => Real.log p.1 * K p) (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hlog : Integrable (fun p : ℝ × ℝ => Real.log p.1)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    refine Integrable.comp_fst ?_ _
    have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1
    exact this.mono_set Ioo_subset_Ioc_self
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have := hlog.bdd_mul (f := K) (c := C) ?_ ?_
  · simpa only [mul_comm] using this
  · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hK.mono hsub).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
  · rw [Measure.prod_restrict]
    exact ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      fun p hp => hC p (hsub hp)

private lemma circleAverage_eq_interval_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : Real.circleAverage f 0 1 =
      (2 * Real.pi)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ) := by
  rw [Real.circleAverage_def]
  congr 1
  have h := ((periodic_circleMap 0 1).comp f).intervalIntegral_add_eq 0 (-Real.pi)
  simp only [Function.comp_def, zero_add] at h
  rw [h]
  congr 1
  ring

private lemma bilinear_diag_sum_unit_rotation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℂ →L[ℝ] ℂ →L[ℝ] F) {e : ℂ} (he : ‖e‖ = 1) :
    L e e + L (e * I) (e * I) = L 1 1 + L I I := by
  have hn : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq e
    rw [he, Complex.normSq_apply] at this
    nlinarith
  have h1 : e.re • (1 : ℂ) + e.im • I = e := by apply Complex.ext <;> simp
  have h2 : e.re • I - e.im • (1 : ℂ) = e * I := by apply Complex.ext <;> simp
  have key : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → L (a • (1 : ℂ) + b • I) (a • (1 : ℂ) + b • I) +
      L (a • I - b • (1 : ℂ)) (a • I - b • (1 : ℂ)) = L 1 1 + L I I := by
    intro a b hab
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply]
    calc _ = (a ^ 2 + b ^ 2) • (L 1 1 + L I I) := by module
      _ = _ := by rw [hab, one_smul]
  have := key e.re e.im hn
  rwa [h1, h2] at this

private lemma unit_mul_wirtinger_combination (L : ℂ →L[ℝ] ℂ) {e : ℂ} (he : ‖e‖ = 1) :
    e * (L e + I * L (e * I)) = L 1 + I * L I := by
  have hn : (e.re : ℂ) ^ 2 + (e.im : ℂ) ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq e
    rw [he, Complex.normSq_apply] at this
    exact_mod_cast (by nlinarith : e.re ^ 2 + e.im ^ 2 = 1)
  have h1 : e.re • (1 : ℂ) + e.im • I = e := by apply Complex.ext <;> simp
  have h2 : e.re • I - e.im • (1 : ℂ) = e * I := by apply Complex.ext <;> simp
  have key : ∀ a b : ℝ, (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 → ((a : ℂ) + b * I) *
      (L (a • (1 : ℂ) + b • I) + I * L (a • I - b • (1 : ℂ))) = L 1 + I * L I := by
    intro a b hab
    simp only [map_add, map_sub, map_smul]
    simp only [Complex.real_smul]
    linear_combination (L 1 + I * L I) * hab + ((a : ℂ) * b * L I - (b : ℂ) ^ 2 * L 1) * Complex.I_sq
  have := key e.re e.im hn
  rwa [h1, h2, Complex.re_add_im] at this

private lemma contDiffAt_two_fderiv_regularity {u : ℂ → ℝ} {z : ℂ} (h : ContDiffAt ℝ 2 u z) :
    ContinuousAt (fderiv ℝ u) z ∧ DifferentiableAt ℝ (fderiv ℝ u) z ∧
      ContinuousAt (fderiv ℝ (fderiv ℝ u)) z := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) z := h.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ u)) z := h1.fderiv_right (by norm_num)
  exact ⟨h1.continuousAt, h1.differentiableAt (by norm_num), h2.continuousAt⟩

section Jensen

variable {u : ℂ → ℝ}

private def radialIntegrand (u : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ u (circleMap 0 p.1 p.2) (circleMap 0 1 p.2) +
    p.1 * fderiv ℝ (fderiv ℝ u) (circleMap 0 p.1 p.2) (circleMap 0 1 p.2) (circleMap 0 1 p.2)

private def angularIntegrand (u : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * fderiv ℝ (fderiv ℝ u) (circleMap 0 p.1 p.2) (circleMap 0 1 p.2 * I) (circleMap 0 1 p.2 * I) -
    fderiv ℝ u (circleMap 0 p.1 p.2) (circleMap 0 1 p.2)

private lemma hasDerivAt_circleMap_radius (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => circleMap 0 s θ) (circleMap 0 1 θ) r := by
  simpa [circleMap] using ((hasDerivAt_id r).ofReal_comp).mul_const (exp (θ * I))

private lemma continuousOn_polar_fderivs (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ u (circleMap 0 p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ u) (circleMap 0 p.1 p.2))
        (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hreg : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), _ := fun p hp =>
    contDiffAt_two_fderiv_regularity (hu _ (circleMap_mem_closedBall_one p.2 hp.1))
  exact ⟨fun p hp => ((hreg p hp).1.comp (f := fun q : ℝ × ℝ => circleMap 0 q.1 q.2)
      continuous_circleMap_uncurry.continuousAt).continuousWithinAt,
    fun p hp => ((hreg p hp).2.2.comp (f := fun q : ℝ × ℝ => circleMap 0 q.1 q.2)
      continuous_circleMap_uncurry.continuousAt).continuousWithinAt⟩

private lemma integral_neg_log_radial_eq (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z)
    (θ : ℝ) : ∫ r in (0 : ℝ)..1, -Real.log r * radialIntegrand u (r, θ) =
      u (circleMap 0 1 θ) - u 0 := by
  obtain ⟨h1, h2⟩ := continuousOn_polar_fderivs hu
  have hRay : ∀ r ∈ Icc (0 : ℝ) 1, ((r, θ) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hMapsTo19 : MapsTo (fun r : ℝ => ((r, θ) : ℝ × ℝ)) (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ univ) := hRay
  have hD1 : ContinuousOn (fun r : ℝ => fderiv ℝ u (circleMap 0 r θ)) (Icc 0 1) :=
    h1.comp (Continuous.continuousOn (by fun_prop)) hMapsTo19
  have hContHess : ContinuousOn (fun r : ℝ => fderiv ℝ (fderiv ℝ u) (circleMap 0 r θ)) (Icc 0 1) :=
    h2.comp (Continuous.continuousOn (by fun_prop)) hMapsTo19
  have hu0 : ContinuousOn (fun r : ℝ => u (circleMap 0 r θ)) (Icc 0 1) := fun r hr =>
    ((hu _ (circleMap_mem_closedBall_one θ hr)).continuousAt.comp (f := fun s : ℝ => circleMap 0 s θ)
      (continuous_circleMap_uncurry.comp (by fun_prop : Continuous fun s : ℝ => (s, θ))).continuousAt).continuousWithinAt
  have hF : ContinuousOn (fun r : ℝ => -(r * Real.log r) * fderiv ℝ u (circleMap 0 r θ) (circleMap 0 1 θ) +
      u (circleMap 0 r θ)) (Icc 0 1) :=
    ((Real.continuous_mul_log.continuousOn.neg).mul (hD1.clm_apply continuousOn_const)).add hu0
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r : ℝ => -(r * Real.log r) *
      fderiv ℝ u (circleMap 0 r θ) (circleMap 0 1 θ) + u (circleMap 0 r θ))
      (-Real.log r * radialIntegrand u (r, θ)) r := by
    intro r hr
    have hz := hu _ (circleMap_mem_closedBall_one θ (Ioo_subset_Icc_self hr))
    obtain ⟨-, hdiff, -⟩ := contDiffAt_two_fderiv_regularity hz
    have hc := hasDerivAt_circleMap_radius r θ
    have hA1 : HasDerivAt (fun s : ℝ => fderiv ℝ u (circleMap 0 s θ))
        (fderiv ℝ (fderiv ℝ u) (circleMap 0 r θ) (circleMap 0 1 θ)) r :=
      hdiff.hasFDerivAt.comp_hasDerivAt r hc
    have hA : HasDerivAt (fun s : ℝ => fderiv ℝ u (circleMap 0 s θ) (circleMap 0 1 θ))
        (fderiv ℝ (fderiv ℝ u) (circleMap 0 r θ) (circleMap 0 1 θ) (circleMap 0 1 θ)) r := by
      have := hA1.clm_apply (hasDerivAt_const r (circleMap 0 1 θ))
      rwa [map_zero, add_zero] at this
    have hB : HasDerivAt (fun s : ℝ => u (circleMap 0 s θ))
        (fderiv ℝ u (circleMap 0 r θ) (circleMap 0 1 θ)) r :=
      (hz.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hc
    have hL := (Real.hasDerivAt_mul_log hr.1.ne').neg
    refine ((hL.mul hA).add hB).congr_deriv ?_
    unfold radialIntegrand
    simp only [Pi.neg_apply]
    ring
  have hint : IntervalIntegrable (fun r => -Real.log r * radialIntegrand u (r, θ)) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_log'.neg).mul_continuousOn ?_
    rw [uIcc_of_le zero_le_one]
    unfold radialIntegrand
    dsimp only
    exact (hD1.clm_apply continuousOn_const).add (continuousOn_id.mul
      ((hContHess.clm_apply continuousOn_const).clm_apply continuousOn_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF hderiv hint]
  simp [circleMap_zero_radius]

private lemma integral_angular_eq_zero (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∫ θ in (-Real.pi)..Real.pi, angularIntegrand u (r, θ) = 0 := by
  obtain ⟨h1, h2⟩ := continuousOn_polar_fderivs hu
  have hMapsTo19 : MapsTo (fun θ : ℝ => ((r, θ) : ℝ × ℝ)) univ (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun θ _ => ⟨hr, mem_univ _⟩
  have hD1 : Continuous fun θ : ℝ => fderiv ℝ u (circleMap 0 r θ) :=
    continuousOn_univ.mp (h1.comp (Continuous.continuousOn (by fun_prop)) hMapsTo19)
  have hContHess : Continuous fun θ : ℝ => fderiv ℝ (fderiv ℝ u) (circleMap 0 r θ) :=
    continuousOn_univ.mp (h2.comp (Continuous.continuousOn (by fun_prop)) hMapsTo19)
  have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt
      (fun θ : ℝ => fderiv ℝ u (circleMap 0 r θ) (circleMap 0 1 θ * I)) (angularIntegrand u (r, θ)) θ := by
    intro θ _
    obtain ⟨-, hdiff, -⟩ := contDiffAt_two_fderiv_regularity (hu _ (circleMap_mem_closedBall_one θ hr))
    have h := (hdiff.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 r θ)).clm_apply
      ((hasDerivAt_circleMap 0 1 θ).mul_const I)
    refine h.congr_deriv ?_
    have hrMem3 : circleMap 0 r θ * I = r • (circleMap 0 1 θ * I) := by
      simp only [circleMap, zero_add, Complex.real_smul, Complex.ofReal_one, one_mul]; ring
    have hConeMeasurable : circleMap 0 1 θ * I * I = -circleMap 0 1 θ := by
      rw [mul_assoc, I_mul_I, mul_neg_one]
    unfold angularIntegrand
    simp only [Function.comp_apply, hrMem3, hConeMeasurable, map_smul, map_neg, smul_apply, smul_eq_mul]
    ring
  have hint : IntervalIntegrable (fun θ => angularIntegrand u (r, θ)) volume (-Real.pi) Real.pi := by
    refine Continuous.intervalIntegrable ?_ _ _
    unfold angularIntegrand
    have hc : Continuous fun θ : ℝ => circleMap 0 1 θ := continuous_circleMap 0 1
    exact (continuous_const.mul (((hContHess.clm_apply (hc.mul continuous_const)).clm_apply
      (hc.mul continuous_const)))).sub (hD1.clm_apply hc)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hp : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have e1 := periodic_circleMap 0 r (-Real.pi)
  have e2 := periodic_circleMap 0 1 (-Real.pi)
  rw [hp] at e1 e2
  rw [e1, e2, sub_self]

private lemma circleAverage_sub_eq_levi_integral
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    Real.circleAverage u 0 1 - u 0 =
      ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * leviForm2 u z 1 := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨h1, h2⟩ := continuousOn_polar_fderivs hu
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    prod_mono subset_rfl (subset_univ _)
  have hc : ContinuousOn (fun p : ℝ × ℝ => circleMap 0 1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) :=
    ((continuous_circleMap 0 1).comp continuous_snd).continuousOn
  have hA : IntegrableOn (fun p => -(Real.log p.1 * radialIntegrand u p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) :=
    (integrableOn_log_mul_polar (((h1.mono hsub).clm_apply hc).add (continuousOn_fst.mul
      (((h2.mono hsub).clm_apply hc).clm_apply hc)))).neg
  have hB : IntegrableOn (fun p => -(Real.log p.1 * angularIntegrand u p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) :=
    (integrableOn_log_mul_polar ((continuousOn_fst.mul (((h2.mono hsub).clm_apply
      (hc.mul continuousOn_const)).clm_apply (hc.mul continuousOn_const))).sub
      ((h1.mono hsub).clm_apply hc))).neg
  have hEqOn9 : EqOn (fun p : ℝ × ℝ => p.1 • (2 / Real.pi * -Real.log ‖circleMap 0 p.1 p.2‖ *
      leviForm2 u (circleMap 0 p.1 p.2) 1))
      (fun p => (2 * Real.pi)⁻¹ * (-(Real.log p.1 * radialIntegrand u p) +
        -(Real.log p.1 * angularIntegrand u p))) (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hn : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
    have key := bilinear_diag_sum_unit_rotation (fderiv ℝ (fderiv ℝ u) (circleMap 0 r θ))
      (e := circleMap 0 1 θ) (by rw [norm_circleMap_zero, abs_one])
    unfold radialIntegrand angularIntegrand leviForm2
    simp only [hn, smul_eq_mul, mul_one]
    linear_combination (r * Real.log r / (2 * Real.pi)) * key
  rw [integral_ball_eq_polar, setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hEqOn9,
    integral_const_mul, integral_add hA hB, integral_polar_eq_iter_angle_radius _ hA,
    integral_polar_eq_iter_radius_angle _ hB]
  have eA : (∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..1, -(Real.log r * radialIntegrand u (r, θ))) =
      ∫ θ in (-Real.pi)..Real.pi, (u (circleMap 0 1 θ) - u 0) :=
    intervalIntegral.integral_congr fun θ _ => by
      simpa only [neg_mul] using integral_neg_log_radial_eq hu θ
  have eB : (∫ r in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi, -(Real.log r * angularIntegrand u (r, θ))) = 0 := by
    have h0 : EqOn (fun r : ℝ => ∫ θ in (-Real.pi)..Real.pi, -(Real.log r * angularIntegrand u (r, θ)))
        (fun _ => (0 : ℝ)) (uIcc 0 1) := fun r hr => by
      rw [uIcc_of_le zero_le_one] at hr
      simp only [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        integral_angular_eq_zero hu hr, mul_zero, neg_zero]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hcont : Continuous fun θ : ℝ => u (circleMap 0 1 θ) :=
    continuous_iff_continuousAt.mpr fun θ => (hu _ (circleMap_mem_closedBall_one θ
      ⟨zero_le_one, le_rfl⟩)).continuousAt.comp (continuous_circleMap 0 1).continuousAt
  simp only at eA eB ⊢
  rw [eA, eB, add_zero, intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, circleAverage_eq_interval_integral,
    smul_eq_mul, smul_eq_mul]
  field_simp
  ring

end Jensen

section Transcendence2

variable {g : ℂ → ℂ}

private def radialDbarIntegrand (g : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  circleMap 0 1 p.2 * g (circleMap 0 p.1 p.2) +
    p.1 * circleMap 0 1 p.2 * fderiv ℝ g (circleMap 0 p.1 p.2) (circleMap 0 1 p.2)

private def angularDbarIntegrand (g : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  I * (circleMap 0 1 p.2 * I * g (circleMap 0 p.1 p.2) +
    circleMap 0 1 p.2 * fderiv ℝ g (circleMap 0 p.1 p.2) (circleMap 0 p.1 p.2 * I))

private lemma continuousOn_polar_comp_fderiv (hg : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) :
    ContinuousOn (fun p : ℝ × ℝ => g (circleMap 0 p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ g (circleMap 0 p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hreg : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ContDiffAt ℝ 1 g (circleMap 0 p.1 p.2) :=
    fun p hp => hg _ (circleMap_mem_closedBall_one p.2 hp.1)
  exact ⟨fun p hp => ((hreg p hp).continuousAt.comp (f := fun q : ℝ × ℝ => circleMap 0 q.1 q.2)
      continuous_circleMap_uncurry.continuousAt).continuousWithinAt,
    fun p hp => (((hreg p hp).fderiv_right (m := 0) le_rfl).continuousAt.comp
      (f := fun q : ℝ × ℝ => circleMap 0 q.1 q.2) continuous_circleMap_uncurry.continuousAt).continuousWithinAt⟩

private lemma integral_radial_dbar_eq (hg : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) (θ : ℝ) :
    ∫ r in (0 : ℝ)..1, radialDbarIntegrand g (r, θ) = circleMap 0 1 θ * g (circleMap 0 1 θ) := by
  obtain ⟨h1, h2⟩ := continuousOn_polar_comp_fderiv hg
  have hMapsTo19 : MapsTo (fun r : ℝ => ((r, θ) : ℝ × ℝ)) (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hG : ContinuousOn (fun r : ℝ => g (circleMap 0 r θ)) (Icc 0 1) :=
    h1.comp (Continuous.continuousOn (by fun_prop)) hMapsTo19
  have hD : ContinuousOn (fun r : ℝ => fderiv ℝ g (circleMap 0 r θ)) (Icc 0 1) :=
    h2.comp (Continuous.continuousOn (by fun_prop)) hMapsTo19
  have hF : ContinuousOn (fun r : ℝ => (r : ℂ) * circleMap 0 1 θ * g (circleMap 0 r θ)) (Icc 0 1) :=
    ((Complex.continuous_ofReal.continuousOn).mul continuousOn_const).mul hG
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun r : ℝ => (r : ℂ) * circleMap 0 1 θ * g (circleMap 0 r θ)) (radialDbarIntegrand g (r, θ)) r := by
    intro r hr
    have hz := hg _ (circleMap_mem_closedBall_one θ (Ioo_subset_Icc_self hr))
    have hB : HasDerivAt (fun s : ℝ => g (circleMap 0 s θ))
        (fderiv ℝ g (circleMap 0 r θ) (circleMap 0 1 θ)) r :=
      (hz.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_circleMap_radius r θ)
    have hA : HasDerivAt (fun s : ℝ => (s : ℂ) * circleMap 0 1 θ) (1 * circleMap 0 1 θ) r :=
      ((hasDerivAt_id r).ofReal_comp).mul_const _
    refine (hA.mul hB).congr_deriv ?_
    unfold radialDbarIntegrand
    ring
  have hint : IntervalIntegrable (fun r => radialDbarIntegrand g (r, θ)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    unfold radialDbarIntegrand
    dsimp only
    exact (continuousOn_const.mul hG).add (((Complex.continuous_ofReal.continuousOn).mul
      continuousOn_const).mul (hD.clm_apply continuousOn_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF hderiv hint]
  simp

private lemma integral_angular_dbar_eq_zero (hg : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∫ θ in (-Real.pi)..Real.pi, angularDbarIntegrand g (r, θ) = 0 := by
  obtain ⟨h1, h2⟩ := continuousOn_polar_comp_fderiv hg
  have hMapsTo19 : MapsTo (fun θ : ℝ => ((r, θ) : ℝ × ℝ)) univ (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun θ _ => ⟨hr, mem_univ _⟩
  have hG : Continuous fun θ : ℝ => g (circleMap 0 r θ) :=
    continuousOn_univ.mp (h1.comp (Continuous.continuousOn (by fun_prop)) hMapsTo19)
  have hD : Continuous fun θ : ℝ => fderiv ℝ g (circleMap 0 r θ) :=
    continuousOn_univ.mp (h2.comp (Continuous.continuousOn (by fun_prop)) hMapsTo19)
  have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt
      (fun θ : ℝ => circleMap 0 1 θ * g (circleMap 0 r θ))
      (circleMap 0 1 θ * I * g (circleMap 0 r θ) +
        circleMap 0 1 θ * fderiv ℝ g (circleMap 0 r θ) (circleMap 0 r θ * I)) θ := by
    intro θ _
    have hz := hg _ (circleMap_mem_closedBall_one θ hr)
    exact (hasDerivAt_circleMap 0 1 θ).mul
      ((hz.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 r θ))
  have hc : Continuous fun θ : ℝ => circleMap 0 1 θ := continuous_circleMap 0 1
  have hint : IntervalIntegrable (fun θ => circleMap 0 1 θ * I * g (circleMap 0 r θ) +
      circleMap 0 1 θ * fderiv ℝ g (circleMap 0 r θ) (circleMap 0 r θ * I)) volume
      (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (((hc.mul continuous_const).mul hG).add
      (hc.mul (hD.clm_apply ((continuous_circleMap 0 r).mul continuous_const)))) _ _
  unfold angularDbarIntegrand
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hp : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have e1 := periodic_circleMap 0 r (-Real.pi)
  have e2 := periodic_circleMap 0 1 (-Real.pi)
  rw [hp] at e1 e2
  rw [e1, e2, sub_self, mul_zero]

private lemma integral_dbar_eq_circleAverage
    (hg : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) :
    ∫ z in ball (0 : ℂ) 1, wirtingerDbar g z 1 = Real.pi * Real.circleAverage (fun z => g z * z) 0 1 := by
  obtain ⟨h1, h2⟩ := continuousOn_polar_comp_fderiv hg
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    prod_mono subset_rfl (subset_univ _)
  have hc : ContinuousOn (fun p : ℝ × ℝ => circleMap 0 1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) :=
    ((continuous_circleMap 0 1).comp continuous_snd).continuousOn
  have hr : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn
  have hA : IntegrableOn (radialDbarIntegrand g) (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    refine integrableOn_polar_of_continuousOn ?_
    unfold radialDbarIntegrand
    exact (hc.mul (h1.mono hsub)).add ((hr.mul hc).mul ((h2.mono hsub).clm_apply hc))
  have hB : IntegrableOn (angularDbarIntegrand g) (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    refine integrableOn_polar_of_continuousOn ?_
    unfold angularDbarIntegrand
    exact continuousOn_const.mul (((hc.mul continuousOn_const).mul (h1.mono hsub)).add
      (hc.mul ((h2.mono hsub).clm_apply (continuous_circleMap_uncurry.continuousOn.mul
        continuousOn_const))))
  have hEqOn9 : EqOn (fun p : ℝ × ℝ => p.1 • wirtingerDbar g (circleMap 0 p.1 p.2) 1)
      (fun p => (1 / 2 : ℂ) * (radialDbarIntegrand g p + angularDbarIntegrand g p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ -
    have key := unit_mul_wirtinger_combination (fderiv ℝ g (circleMap 0 r θ)) (e := circleMap 0 1 θ)
      (by rw [norm_circleMap_zero, abs_one])
    have hrMem3 : circleMap 0 r θ * I = r • (circleMap 0 1 θ * I) := by
      simp only [circleMap, zero_add, Complex.real_smul, Complex.ofReal_one, one_mul]; ring
    unfold radialDbarIntegrand angularDbarIntegrand wirtingerDbar
    dsimp only
    rw [hrMem3, map_smul (fderiv ℝ g (circleMap 0 r θ)) r (circleMap 0 1 θ * I)]
    simp only [Complex.real_smul, smul_eq_mul, mul_one]
    linear_combination (-(r : ℂ) / 2) * key -
      (circleMap 0 1 θ * g (circleMap 0 r θ) / 2) * Complex.I_sq
  rw [integral_ball_eq_polar, setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hEqOn9,
    integral_const_mul, integral_add hA hB, integral_polar_eq_iter_angle_radius _ hA,
    integral_polar_eq_iter_radius_angle _ hB]
  have eA : (∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..1, radialDbarIntegrand g (r, θ)) =
      ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 1 θ) * circleMap 0 1 θ :=
    intervalIntegral.integral_congr fun θ _ => by
      rw [integral_radial_dbar_eq hg θ, mul_comm]
  have h0 : EqOn (fun r : ℝ => ∫ θ in (-Real.pi)..Real.pi, angularDbarIntegrand g (r, θ))
      (fun _ => (0 : ℂ)) (uIcc 0 1) := fun r hr => by
    rw [uIcc_of_le zero_le_one] at hr
    exact integral_angular_dbar_eq_zero hg hr
  rw [eA, intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, add_zero,
    circleAverage_eq_interval_integral, Complex.real_smul]
  push_cast
  field_simp

end Transcendence2

theorem disc_integral_formulas : diskGreenFormulas :=
  ⟨fun _ hu => circleAverage_sub_eq_levi_integral hu,
    fun _ hg => integral_dbar_eq_circleAverage hg⟩

end ArithmeticCore.Hyperbolic2
