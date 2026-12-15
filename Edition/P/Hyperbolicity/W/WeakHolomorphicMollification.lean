/- Reading edition
Shows that mollifying a locally integrable function whose weak ∂̄ derivatives vanish
against test functions yields a function complex differentiable at points whose
mollification ball lies inside the domain.
-/

import P.Hyperbolicity.S.ScaledRadialMollifierKernels

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.WeakHolomorphicMollification
open ArithmeticCore.Hyperbolic2.RadialMollifierKernels
variable {n : ℕ}

private theorem integrableOn_indicator_of_compact {Ω : Set (ComplexVec n)} (hOpen23 : IsOpen Ω) {u : ComplexVec n → ℂ}
    (hu : LocallyIntegrableOn u Ω) {K : Set (ComplexVec n)} (hK : IsCompact K) (hSubset55 : K ⊆ Ω) :
    IntegrableOn (Ω.indicator u) K := by
  rw [IntegrableOn, integrable_indicator_iff hOpen23.measurableSet, IntegrableOn,
    Measure.restrict_restrict hOpen23.measurableSet, inter_eq_right.2 hSubset55]
  exact hu.integrableOn_compact_subset hSubset55 hK

private theorem aestronglyMeasurable_indicator {Ω : Set (ComplexVec n)} (hOpen23 : IsOpen Ω) {u : ComplexVec n → ℂ}
    (hu : LocallyIntegrableOn u Ω) : AEStronglyMeasurable (Ω.indicator u) volume :=
  (aestronglyMeasurable_indicator_iff hOpen23.measurableSet).2 hu.aestronglyMeasurable

theorem integrable_kernel_smul_indicator {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) {Ω : Set (ComplexVec n)}
    (hOpen23 : IsOpen Ω) {u : ComplexVec n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s) {y : ComplexVec n}
    (hy : closedBall y s ⊆ Ω) : Integrable fun x => scaledKernel ρ s y x • Ω.indicator u x := by
  have hK := (integrableOn_indicator_of_compact hOpen23 hu (isCompact_closedBall y s) hy).continuousOn_smul
    ((continuous_scaled_kernel hρ s).comp (Continuous.prodMk_right y)).continuousOn (isCompact_closedBall y s)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hK
  intro x hx
  by_contra hxb
  rw [mem_closedBall, not_le] at hxb
  exact hx (by simp [scaled_kernel_eq_zero_of_le_dist hρ hs hxb.le])

theorem integral_mollify_eq_kernel_swap {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) {Ω : Set (ComplexVec n)}
    (hOpen23 : IsOpen Ω) {u : ComplexVec n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s)
    {φ : ComplexVec n → ℝ} (hφ : Continuous φ) (hCompact10 : HasCompactSupport φ) (hThickeningSubset : cthickening s (tsupport φ) ⊆ Ω) :
    ∫ z, φ z • mollify4 ρ s (Ω.indicator u) z =
      ∫ x, (∫ z, φ z * scaledKernel ρ s z x) • Ω.indicator u x := by
  set K := tsupport φ
  set L := cthickening s K
  have hL : IsCompact L := hCompact10.isCompact.cthickening
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hCompact10
  obtain ⟨C, hC⟩ := scaled_kernel_bounded_above hρ s
  have hg : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrableOn_indicator_of_compact hOpen23 hu hL hThickeningSubset)).norm
  have hf : Integrable (K.indicator fun _ => M * C) :=
    (integrable_indicator_iff hCompact10.isCompact.measurableSet).2
      (integrableOn_const hCompact10.isCompact.measure_lt_top.ne)
  have hint : Integrable (Function.uncurry fun z x => (φ z * scaledKernel ρ s z x) • Ω.indicator u x)
      (volume.prod volume) := by
    refine (hf.mul_prod hg).mono' ?_ (Eventually.of_forall fun p => ?_)
    · show AEStronglyMeasurable (fun p : ComplexVec n × ComplexVec n =>
        (φ p.1 * scaledKernel ρ s p.1 p.2) • Ω.indicator u p.2) (volume.prod volume)
      exact (((hφ.comp continuous_fst).mul (continuous_scaled_kernel hρ s)).aestronglyMeasurable).smul
        (aestronglyMeasurable_indicator hOpen23 hu).comp_snd
    · obtain ⟨z, x⟩ := p
      simp only [Function.uncurry_apply_pair]
      by_cases hz : z ∈ K
      · by_cases hx : dist x z < s
        · have hxL : x ∈ L := mem_cthickening_of_dist_le x z s K hz hx.le
          have h0 : 0 ≤ scaledKernel ρ s z x := scaled_kernel_nonneg hρ s z x
          rw [indicator_of_mem hz, indicator_of_mem hxL, norm_smul, norm_mul, Real.norm_of_nonneg h0]
          gcongr
          · exact (norm_nonneg _).trans (hM z)
          · exact hM z
          · exact hC z x
        · rw [scaled_kernel_eq_zero_of_le_dist hρ hs (not_lt.1 hx)]
          simp only [mul_zero, zero_smul, norm_zero]
          have hMNonneg : 0 ≤ M := (norm_nonneg _).trans (hM z)
          have hCNonneg : 0 ≤ C := (scaled_kernel_nonneg hρ s z z).trans (hC z z)
          exact mul_nonneg (indicator_nonneg (fun _ _ => mul_nonneg hMNonneg hCNonneg) _) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hz]
        simp only [zero_mul, zero_smul, norm_zero]
        rw [indicator_of_notMem hz, zero_mul]
  calc ∫ z, φ z • mollify4 ρ s (Ω.indicator u) z
        = ∫ z, ∫ x, (φ z * scaledKernel ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [mollify4, ← integral_smul, smul_smul]
    _ = ∫ x, ∫ z, (φ z * scaledKernel ρ s z x) • Ω.indicator u x := integral_integral_swap hint
    _ = ∫ x, (∫ z, φ z * scaledKernel ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact integral_smul_const _ _

private theorem differentiableAt_complex_of_I_linear {g : ComplexVec n → ℂ} {L : ComplexVec n →L[ℝ] ℂ}
    {y : ComplexVec n} (hg : HasFDerivAt g L y) (hL : ∀ j, L (I • restrictToVar j) = I * L (restrictToVar j)) :
    DifferentiableAt ℂ g y := by
  let L' : ComplexVec n →L[ℂ] ℂ := ∑ j, L (restrictToVar j) • ContinuousLinearMap.proj j
  have hLinearSum2 : ∀ v : ComplexVec n, L v = ∑ j, v j * L (restrictToVar j) := by
    intro v
    have hWitness : v = ∑ j, ((v j).re • restrictToVar j + (v j).im • (I • restrictToVar j)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, restrictToVar]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    conv_lhs => rw [hWitness]
    simp only [map_sum, map_add, map_smul, hL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (v j)]
    ring
  have hres : L'.restrictScalars ℝ = L := by
    ext v
    simp [L', hLinearSum2 v, mul_comm]
  exact (hasFDerivAt_of_restrictScalars ℝ hg hres).differentiableAt

theorem mollify_differentiable_of_weak_dbar {ρ : ComplexVec n → ℝ} (hρ : isRadialMollifier ρ) {Ω : Set (ComplexVec n)}
    (hOpen23 : IsOpen Ω) {u : ComplexVec n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (hOrthogonal11 : ∀ θ, isTestFunctionOn Ω θ → ∀ j, ∫ y in Ω, u y * wirtingerDbar θ y (restrictToVar j) = 0) {s : ℝ} (hs : 0 < s)
    {y : ComplexVec n} (hy : closedBall y s ⊆ Ω) : DifferentiableAt ℂ (mollify4 ρ s (Ω.indicator u)) y := by
  obtain ⟨δ, hδ, hThick⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open hOpen23 hy
  rw [cthickening_closedBall hδ.le hs.le] at hThick
  set L := closedBall y (δ + s) with hLDef
  have hL : IsCompact L := isCompact_closedBall y _
  have hRhoSupp : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have hRhoDiff : Differentiable ℝ ρ := hρ.1.differentiable (by simp)
  have hRhoCont : Continuous (fderiv ℝ ρ) := hρ.1.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := hRhoCont.bounded_above_of_compact_support (hRhoSupp.fderiv (𝕜 := ℝ))
  set c : ℝ := (s ^ (2 * n))⁻¹ with hc
  set D : ComplexVec n → ComplexVec n → ComplexVec n →L[ℝ] ℝ := fun w x =>
    c • (fderiv ℝ ρ (s⁻¹ • (x - w))).comp (s⁻¹ • ContinuousLinearMap.id ℝ (ComplexVec n)) with hD
  have hDerivX : ∀ w x, HasFDerivAt (fun x => scaledKernel ρ s w x) (D w x) x := by
    intro w x
    exact ((hRhoDiff _).hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const w).const_smul s⁻¹)).const_mul c
  have hDerivW : ∀ w x, HasFDerivAt (fun w => scaledKernel ρ s w x) (-D w x) w := by
    intro w x
    have := ((hRhoDiff _).hasFDerivAt.comp w (((hasFDerivAt_id w).const_sub x).const_smul s⁻¹)).const_mul c
    convert this using 1
    · ext v
      rfl
    · ext v
      simp [hD, Pi.smul_apply]
  have hDZero5 : ∀ w x, s ≤ dist x w → D w x = 0 := by
    intro w x hwx
    have hnot : s⁻¹ • (x - w) ∉ tsupport ρ := by
      intro hmem
      have h1 := hρ.2.2.1 hmem
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), ← dist_eq_norm] at h1
      have : 1 ≤ s⁻¹ * dist x w := by
        rw [le_inv_mul_iff₀ hs]
        simpa using hwx
      linarith
    have : fderiv ℝ ρ (s⁻¹ • (x - w)) = 0 :=
      Function.notMem_support.1 fun h => hnot (support_fderiv_subset ℝ h)
    simp [hD, this]
  set derivBound : ℝ := |c| * (B * |s⁻¹|)
  have hDBound : ∀ w x, ‖D w x‖ ≤ derivBound := by
    intro w x
    simp only [hD]
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hB _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have hIntegrable : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrableOn_indicator_of_compact hOpen23 hu hL hThick)).norm
  have hum := aestronglyMeasurable_indicator hOpen23 hu
  have hDCont : ∀ w, Continuous fun x => D w x := by
    intro w
    exact ((hRhoCont.comp ((continuous_id.sub continuous_const).const_smul s⁻¹)).clm_comp
      continuous_const).const_smul c
  set F' : ComplexVec n → ComplexVec n → ComplexVec n →L[ℝ] ℂ := fun w x => (-D w x).smulRight (Ω.indicator u x)
  have hMeas : ∀ w, AEStronglyMeasurable (F' w) volume := by
    intro w
    have hg : Continuous (Function.uncurry fun (A : ComplexVec n →L[ℝ] ℝ) (z : ℂ) => A.smulRight z) :=
      (ContinuousLinearMap.smulRightL ℝ (ComplexVec n) ℂ).continuous₂
    exact hg.comp_aestronglyMeasurable₂ (hDCont w).neg.aestronglyMeasurable hum
  have hbound : ∀ x, ∀ w ∈ ball y δ, ‖F' w x‖ ≤ derivBound * ‖L.indicator (Ω.indicator u) x‖ := by
    intro x w hw
    simp only [F', ContinuousLinearMap.norm_smulRight_apply, norm_neg]
    by_cases hx : dist x w < s
    · have hxL : x ∈ L := by
        rw [hLDef, mem_closedBall]
        rw [mem_ball] at hw
        linarith [dist_triangle x w y]
      rw [indicator_of_mem hxL]
      gcongr
      exact hDBound w x
    · rw [hDZero5 w x (not_lt.1 hx), norm_zero, zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans (hDBound w x)) (norm_nonneg _)
  have hFIntegrable : Integrable (F' y) :=
    (hIntegrable.const_mul derivBound).mono' (hMeas y)
      (Eventually.of_forall fun x => hbound x y (mem_ball_self hδ))
  have hderiv : HasFDerivAt (mollify4 ρ s (Ω.indicator u)) (∫ x, F' y x) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y hδ)
      (Eventually.of_forall fun w => ?_) (integrable_kernel_smul_indicator hρ hOpen23 hu hs hy)
      (hMeas y) (Eventually.of_forall hbound) (hIntegrable.const_mul derivBound)
      (Eventually.of_forall fun x w _ => (hDerivW w x).smul_const _)
    exact ((continuous_scaled_kernel hρ s).comp (Continuous.prodMk_right w)).aestronglyMeasurable.smul hum
  refine differentiableAt_complex_of_I_linear hderiv fun j => ?_
  set θ : ComplexVec n → ℂ := fun x => ((scaledKernel ρ s y x : ℝ) : ℂ) with hθ
  have hfd : ∀ x, fderiv ℝ θ x = Complex.ofRealCLM.comp (D y x) := fun x =>
    (Complex.ofRealCLM.hasFDerivAt.comp x (hDerivX y x)).fderiv
  have hsupp : tsupport θ ⊆ closedBall y s := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hxb
    rw [mem_closedBall, not_le] at hxb
    exact hx (by simp [hθ, scaled_kernel_eq_zero_of_le_dist hρ hs hxb.le])
  have hTheta : isTestFunctionOn Ω θ := by
    refine ⟨?_, IsCompact.of_isClosed_subset (isCompact_closedBall y s) (isClosed_tsupport θ) hsupp,
      hsupp.trans hy⟩
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (hρ.1.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)))
  have hw := hOrthogonal11 θ hTheta j
  rw [← integral_indicator hOpen23.measurableSet] at hw
  simp_rw [indicator_mul_left, wirtingerDbar, hfd] at hw
  have hav : ∀ v, Integrable fun x => Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    refine (hFIntegrable.apply_continuousLinearMap v).neg.congr (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have hLinearSum2 : ∀ v, (∫ x, F' y x) v = -∫ x, Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    rw [ContinuousLinearMap.integral_apply hFIntegrable, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have hsplit : (fun x => Ω.indicator u x *
      (((Complex.ofRealCLM.comp (D y x)) (restrictToVar j) + I * (Complex.ofRealCLM.comp (D y x)) (I • restrictToVar j)) / 2)) =
      fun x => (1 / 2 : ℂ) * (Ω.indicator u x * ((D y x (restrictToVar j) : ℝ) : ℂ)) +
        (I / 2) * (Ω.indicator u x * ((D y x (I • restrictToVar j) : ℝ) : ℂ)) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    ring
  rw [hsplit, integral_add ((hav _).const_mul _) ((hav _).const_mul _), integral_const_mul,
    integral_const_mul] at hw
  rw [hLinearSum2, hLinearSum2]
  linear_combination (2 * I) * hw - (∫ x, Ω.indicator u x * ((D y x (I • restrictToVar j) : ℝ) : ℂ)) * Complex.I_sq

end ArithmeticCore.Hyperbolic2.WeakHolomorphicMollification
