/- Reading edition
Establishes scaling invariance of the triple form under nonzero rescaling and shifts along
the base point, and combines compactness of the unit slice to bound φ, the cone metric
form, and the Levi form.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.TripleFormScalingBounds

open ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private lemma sum_norm_sq_nonneg27 (v : ComplexVec N) : 0 ≤ normSq2 v := Finset.sum_nonneg fun i _ => by positivity

private lemma sum_norm_sq_smul7 (c : ℂ) (v : ComplexVec N) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma star_dot_product_self_eq_sum_norm_sq4 (y : ComplexVec N) : star y ⬝ᵥ y = (normSq2 y : ℂ) := by
  simp only [dotProduct, Pi.star_apply, normSq2, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private lemma sum_norm_sq_pos3 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma norm_sq_le_sum_norm_sq9 (u : ComplexVec N) : ‖u‖ ^ 2 ≤ normSq2 u := by
  have h : ‖u‖ ≤ Real.sqrt (normSq2 u) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)))
  calc ‖u‖ ^ 2 ≤ Real.sqrt (normSq2 u) ^ 2 := by gcongr
    _ = normSq2 u := Real.sq_sqrt (sum_norm_sq_nonneg27 u)

private lemma abs_levi_form_le_norm_second_fderiv_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) :
    |leviForm2 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 / 2 := by
  have h1 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at h2
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  unfold leviForm2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith

private lemma levi_form_congr_of_eventually_eq5 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : leviForm2 f y v = leviForm2 g y v := by
  unfold leviForm2
  rw [h.fderiv.fderiv_eq]

private lemma cont_diff_at_weight_of_ne_zero {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 φ y :=
  (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma levi_form_weight_add_radial (hL : leviFormCalculus) {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ≠ 0)
    (V : ComplexVec N) (a : ℂ) : leviForm2 φ y (V + a • y) = leviForm2 φ y V := by
  let g : ℂ × ComplexVec N → ComplexVec N := fun p => (1 + p.1) • p.2
  have hg : HasFDerivAt g ((1 + (0 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ (ComplexVec N) +
      (ContinuousLinearMap.fst ℂ ℂ (ComplexVec N)).smulRight y) ((0 : ℂ), y) :=
    ((hasFDerivAt_const (1 : ℂ) ((0 : ℂ), y)).add hasFDerivAt_fst).smul hasFDerivAt_snd |>.congr_fderiv
      (by ext <;> simp)
  have hga : AnalyticAt ℂ g ((0 : ℂ), y) := (analyticAt_const.add analyticAt_fst).smul analyticAt_snd
  have heq : φ ∘ g =ᶠ[𝓝 ((0 : ℂ), y)] φ ∘ Prod.snd := by
    have hc : Continuous fun p : ℂ × ComplexVec N => 1 + p.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (by simp : (1 : ℂ) + ((0 : ℂ), y).1 ≠ 0)] with p hp
    exact hφ.2 _ _ hp
  have hgy : g ((0 : ℂ), y) = y := by simp [g]
  have h1 := hL.2.1 (ℂ × ComplexVec N) (ComplexVec N) φ g ((0 : ℂ), y) (a, V) (by rw [hgy]; exact cont_diff_at_weight_of_ne_zero hφ hy) hga
  have h2 := hL.2.1 (ℂ × ComplexVec N) (ComplexVec N) φ Prod.snd ((0 : ℂ), y) (a, V) (cont_diff_at_weight_of_ne_zero hφ hy)
    analyticAt_snd
  rw [levi_form_congr_of_eventually_eq5 heq, h2, hg.fderiv, hgy] at h1
  simpa [fderiv_snd] using h1.symm

private lemma levi_form_weight_smul_smul (hL : leviFormCalculus) {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : ComplexVec N) : leviForm2 φ (c • y) (c • V) = leviForm2 φ y V := by
  have hcomp : φ ∘ (fun z : ComplexVec N => c • z) = φ := funext fun z => hφ.2 c z hc
  have hd : HasFDerivAt (fun z : ComplexVec N => c • z) (c • ContinuousLinearMap.id ℂ (ComplexVec N)) y :=
    (hasFDerivAt_id y).const_smul c
  have h := hL.2.1 (ComplexVec N) (ComplexVec N) φ (fun z => c • z) y V
    (cont_diff_at_weight_of_ne_zero hφ (smul_ne_zero hc hy)) (by fun_prop)
  rw [hcomp, hd.fderiv] at h
  simpa using h.symm

private lemma hermitian_form_add_smul_of_mul_vec_eq_zero {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) {y : ComplexVec N}
    (hMulVecZero4 : M.mulVec y = 0) (V : ComplexVec N) (a : ℂ) : realQuadraticForm M (V + a • y) = realQuadraticForm M V := by
  have h1 : Matrix.vecMul (star y) M = 0 := by
    have := congrArg star hMulVecZero4
    rwa [Matrix.star_mulVec, hM.eq, star_zero] at this
  unfold realQuadraticForm
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMulVecZero4, smul_zero, add_zero, star_add, add_dotProduct, star_smul,
    smul_dotProduct, Matrix.dotProduct_mulVec (star y) M V, h1, zero_dotProduct, smul_zero, add_zero]

private lemma hermitian_form_smul2 (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (V : ComplexVec N) :
    realQuadraticForm M (c • V) = ‖c‖ ^ 2 * realQuadraticForm M V := by
  unfold realQuadraticForm
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma hermitian_form_real_smul_matrix (M : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (V : ComplexVec N) :
    realQuadraticForm (r • M) V = r * realQuadraticForm M V := by
  unfold realQuadraticForm
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

private lemma cone_metric_form_smul_smul (C : MetricCone3 N n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) {c : ℂ} (hc : c ≠ 0)
    (V : ComplexVec N) : realQuadraticForm (Matrix.of (C.centeredComb (c • y))) (c • V) = realQuadraticForm (Matrix.of (C.centeredComb y)) V := by
  rw [hermitian_form_smul2, (C.isGaussUnit.2.1 y hy).2.2 c hc]
  change _ = realQuadraticForm ((‖c‖ ^ 2 : ℝ) • Matrix.of (C.centeredComb (c • y))) V
  rw [hermitian_form_real_smul_matrix]

private lemma abs_hermitian_form_le_sum_norm_mul (M : Matrix (Fin N) (Fin N) ℂ) (u : ComplexVec N) :
    |realQuadraticForm M u| ≤ (∑ i, ∑ j, ‖M i j‖) * normSq2 u := by
  have hs : 0 ≤ ∑ i, ∑ j, ‖M i j‖ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  calc |realQuadraticForm M u| ≤ ‖star u ⬝ᵥ M.mulVec u‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖M i j‖ * ‖u‖ ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have h1 := norm_le_pi_norm u i
        have h2 := norm_le_pi_norm u j
        have h3 : ‖u i‖ * ‖u j‖ ≤ ‖u‖ ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        nlinarith [norm_nonneg (u i), norm_nonneg (u j), norm_nonneg (M i j)]
    _ = (∑ i, ∑ j, ‖M i j‖) * ‖u‖ ^ 2 := by simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sq_le_sum_norm_sq9 u) hs

theorem triple_form_smul_add_radial (hL : leviFormCalculus) (gramInput : GramExistenceAndDeterminantChange) (C : MetricCone3 N n) (δ : ℝ) {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (V : ComplexVec N) {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    C.tripleForm δ φ (c • y) (c • V + a • y) = C.tripleForm δ φ y V := by
  have hy0 : y ≠ 0 := hy.1
  have hSmulFactor : c • V + a • y = c • (V + (a / c) • y) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ a hc]
  have hK := C.isGaussUnit.2.1 y hy
  unfold MetricCone3.tripleForm
  rw [(((gramInput N 0).2 y hy0).2 V).2.2.2 c a hc, hSmulFactor, cone_metric_form_smul_smul C hy hc, hermitian_form_add_smul_of_mul_vec_eq_zero hK.1.1 hK.2.1,
    levi_form_weight_smul_smul hL hφ hy0 hc, levi_form_weight_add_radial hL hφ hy0]

private lemma exists_unit_representative_preserving_forms (hL : leviFormCalculus) (gramInput : GramExistenceAndDeterminantChange) (idempotence : ConeGeometry3) (C : MetricCone3 N n)
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (V : ComplexVec N) :
    ∃ y₀ ∈ {x ∈ C.periodPoints2 | normSq2 x = 1}, ∃ u : ComplexVec N, normSq2 u = projectiveMetricSq y V ∧ φ y = φ y₀ ∧
      realQuadraticForm (Matrix.of (C.centeredComb y)) V = realQuadraticForm (Matrix.of (C.centeredComb y₀)) u ∧ leviForm2 φ y V = leviForm2 φ y₀ u := by
  have hy0 : y ≠ 0 := hy.1
  have hpos := sum_norm_sq_pos3 hy0
  obtain ⟨r, hRPos, hRSq⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = normSq2 y :=
    ⟨Real.sqrt (normSq2 y), Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hRPos.ne'
  have hRInvNe : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero hrc
  have hnc : (normSq2 y : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  set y₀ := (r : ℂ)⁻¹ • y with hYZeroDef
  have hYScaled : y = (r : ℂ) • y₀ := by rw [hYZeroDef, smul_smul, mul_inv_cancel₀ hrc, one_smul]
  set t : ℂ := (star y ⬝ᵥ V) / (normSq2 y : ℂ)
  set W := V - t • y with hWDef4
  have hW : star y ⬝ᵥ W = 0 := by
    rw [hWDef4, dotProduct_sub, dotProduct_smul, star_dot_product_self_eq_sum_norm_sq4, smul_eq_mul, div_mul_cancel₀ _ hnc, sub_self]
  have hVW : V = W + t • y := by rw [hWDef4, sub_add_cancel]
  have hMassEq : projectiveMetricSq y V = normSq2 W / normSq2 y := by
    have h := (((gramInput N 0).2 y hy0).2 W).2.2.2 1 t one_ne_zero
    rw [one_smul, one_smul, ← hVW] at h
    rw [h]; unfold projectiveMetricSq; rw [hW, norm_zero]; field_simp; ring
  have hy₀ : y₀ ∈ C.periodPoints2 := (((idempotence N n C.toCone).2.2 y hy).1 _ hRInvNe).1
  have hK := C.isGaussUnit.2.1 y hy
  have hWr : W = (r : ℂ) • ((r : ℂ)⁻¹ • W) := by rw [smul_smul, mul_inv_cancel₀ hrc, one_smul]
  have hnr : ‖(r : ℂ)⁻¹‖ ^ 2 = (r ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hRPos.le, inv_pow]
  refine ⟨y₀, ⟨hy₀, ?_⟩, (r : ℂ)⁻¹ • W, ?_, (hφ.2 _ y hRInvNe).symm, ?_, ?_⟩
  · rw [hYZeroDef, sum_norm_sq_smul7, hnr, hRSq, inv_mul_cancel₀ hpos.ne']
  · rw [sum_norm_sq_smul7, hnr, hRSq, hMassEq, div_eq_inv_mul]
  · rw [hVW, hermitian_form_add_smul_of_mul_vec_eq_zero hK.1.1 hK.2.1 W t]
    conv_lhs => rw [hWr, hYScaled]
    exact cone_metric_form_smul_smul C hy₀ hrc _
  · rw [hVW, levi_form_weight_add_radial hL hφ hy0 W t]
    conv_lhs => rw [hWr, hYScaled]
    exact levi_form_weight_smul_smul hL hφ hy₀.1 hrc _

theorem exists_uniform_weight_metric_levi_bound (hL : leviFormCalculus) (gramInput : GramExistenceAndDeterminantChange) (idempotence : ConeGeometry3) (C : MetricCone3 N n)
    {φ : ComplexVec N → ℝ} (hφ : isScaleInvariantSmooth φ) : ∃ b, ∀ y ∈ C.periodPoints2, |φ y| ≤ b ∧ ∀ V,
      |realQuadraticForm (Matrix.of (C.centeredComb y)) V| ≤ b * projectiveMetricSq y V ∧ |leviForm2 φ y V| ≤ b * projectiveMetricSq y V := by
  set S := {y ∈ C.periodPoints2 | normSq2 y = 1}
  have hS : IsCompact S := (idempotence N n C.toCone).1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => hy.1.1
  obtain ⟨b₁, hb₁⟩ := hS.exists_bound_of_continuousOn (hφ.1.continuousOn.mono hS0)
  have hφ2 : ContDiffOn ℝ 2 φ {0}ᶜ := hφ.1.of_le (by simp)
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton).1 hφ2).2.2.continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  obtain ⟨b₂, hb₂⟩ := hS.exists_bound_of_continuousOn (hD.mono hS0)
  have hKc : ContinuousOn C.centeredComb S := C.isGaussUnit.1.mono fun y hy => hy.1
  have hK : ContinuousOn (fun y => ∑ i, ∑ j, ‖C.centeredComb y i j‖) S :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hKc)).norm
  obtain ⟨b₃, hBound⟩ := hS.exists_bound_of_continuousOn hK
  refine ⟨max b₁ (max (b₂ / 2) b₃), fun y hy => ⟨?_, fun V => ?_⟩⟩
  · obtain ⟨y₀, hy₀, u, -, hUBound, -, -⟩ := exists_unit_representative_preserving_forms hL gramInput idempotence C hφ hy 0
    rw [hUBound, ← Real.norm_eq_abs]
    exact (hb₁ y₀ hy₀).trans (le_max_left _ _)
  · obtain ⟨y₀, hy₀, u, hu, -, hq, hl⟩ := exists_unit_representative_preserving_forms hL gramInput idempotence C hφ hy V
    have hf : 0 ≤ projectiveMetricSq y V := hu ▸ sum_norm_sq_nonneg27 u
    have hSumNormLe : ∑ i, ∑ j, ‖C.centeredComb y₀ i j‖ ≤ b₃ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBound y₀ hy₀)
    have hNormBound := hb₂ y₀ hy₀
    have hsq := norm_sq_le_sum_norm_sq9 u
    rw [← hu] at hf ⊢
    refine ⟨?_, ?_⟩
    · rw [hq]
      calc |realQuadraticForm (Matrix.of (C.centeredComb y₀)) u| ≤ (∑ i, ∑ j, ‖C.centeredComb y₀ i j‖) * normSq2 u := abs_hermitian_form_le_sum_norm_mul _ _
        _ ≤ b₃ * normSq2 u := mul_le_mul_of_nonneg_right hSumNormLe hf
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hf
    · rw [hl]
      calc |leviForm2 φ y₀ u| ≤ ‖fderiv ℝ (fderiv ℝ φ) y₀‖ * ‖u‖ ^ 2 / 2 := abs_levi_form_le_norm_second_fderiv_mul _ _ _
        _ ≤ b₂ / 2 * normSq2 u := by
            have := mul_le_mul hNormBound hsq (sq_nonneg _) ((norm_nonneg _).trans hNormBound)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hf

end ArithmeticCore.Hyperbolic2.TripleFormScalingBounds
