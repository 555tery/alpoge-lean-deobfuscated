/- Reading edition
Combines integrability of the logarithmic kernel with bounds on the triple form to prove
convergence of weighted Green energies after fixed radial contraction.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2.WeightedGreenEnergyConvergence

variable {N n : ℕ}

private lemma integrableOn_log_norm_unit_ball : IntegrableOn (fun z : ℂ => Real.log ‖z‖) (ball 0 1) := by
  have hd : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by rw [hd]; norm_num) (by rw [hd]; norm_num) ?_
    (Real.measurable_log.comp measurable_norm).aestronglyMeasurable
  refine (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun z hz => ?_)
  have hLt : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rcases (norm_nonneg z).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by norm_num)]; simp
  · rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (norm_nonneg z) hLt.le), Real.rpow_neg_one, one_mul]
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
    rw [Real.log_inv] at this
    linarith [inv_pos.2 hpos]

private lemma norm_sq_le_normSq3 (v : ComplexVec N) : ‖v‖ ^ 2 ≤ normSq2 v := by
  have h0 : 0 ≤ normSq2 v := Finset.sum_nonneg fun i _ => sq_nonneg _
  have : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (normSq2 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = normSq2 v := Real.sq_sqrt h0

private lemma normSq_le_card_mul_norm_sq (v : ComplexVec N) : normSq2 v ≤ N * ‖v‖ ^ 2 := by
  calc normSq2 v = ∑ i, ‖v i‖ ^ 2 := rfl
    _ ≤ ∑ _i : Fin N, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma norm_star_dotProduct_le (y V : ComplexVec N) : ‖star y ⬝ᵥ V‖ ≤ N * (‖y‖ * ‖V‖) := by
  calc ‖star y ⬝ᵥ V‖ = ‖∑ i, star (y i) * V i‖ := rfl
    _ ≤ ∑ i, ‖star (y i) * V i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖y‖ * ‖V‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, norm_star]
        exact mul_le_mul (norm_le_pi_norm y i) (norm_le_pi_norm V i) (norm_nonneg _) (norm_nonneg _)
    _ = N * (‖y‖ * ‖V‖) := by simp

private lemma abs_projective_form_le_norm_ratio {y : ComplexVec N} (hy : y ≠ 0) (V : ComplexVec N) :
    |projectiveMetricSq y V| ≤ (N + N ^ 2) * ‖V‖ ^ 2 / ‖y‖ ^ 2 := by
  have hpos : 0 < ‖y‖ ^ 2 := by positivity
  have ha : ‖y‖ ^ 2 ≤ normSq2 y := norm_sq_le_normSq3 y
  have haPos : 0 < normSq2 y := hpos.trans_le ha
  have hc : normSq2 V ≤ N * ‖V‖ ^ 2 := normSq_le_card_mul_norm_sq V
  have hc0 : 0 ≤ normSq2 V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hd : ‖star y ⬝ᵥ V‖ ^ 2 ≤ N ^ 2 * ‖y‖ ^ 2 * ‖V‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_star_dotProduct_le y V) 2
    nlinarith [this]
  have hsplit : projectiveMetricSq y V = normSq2 V / normSq2 y - ‖star y ⬝ᵥ V‖ ^ 2 / normSq2 y ^ 2 := by
    unfold projectiveMetricSq; field_simp
  have h1 : normSq2 V / normSq2 y ≤ N * ‖V‖ ^ 2 / ‖y‖ ^ 2 := div_le_div₀ (by positivity) hc hpos ha
  have h2 : ‖star y ⬝ᵥ V‖ ^ 2 / normSq2 y ^ 2 ≤ N ^ 2 * ‖V‖ ^ 2 / ‖y‖ ^ 2 := by
    calc ‖star y ⬝ᵥ V‖ ^ 2 / normSq2 y ^ 2 ≤ N ^ 2 * ‖y‖ ^ 2 * ‖V‖ ^ 2 / (‖y‖ ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) hd (by positivity) (pow_le_pow_left₀ hpos.le ha 2)
      _ = N ^ 2 * ‖V‖ ^ 2 / ‖y‖ ^ 2 := by field_simp
  rw [hsplit]
  have e1 : 0 ≤ normSq2 V / normSq2 y := div_nonneg hc0 haPos.le
  have e2 : 0 ≤ ‖star y ⬝ᵥ V‖ ^ 2 / normSq2 y ^ 2 := by positivity
  rw [abs_le]
  constructor
  · have : (↑N + ↑N ^ 2) * ‖V‖ ^ 2 / ‖y‖ ^ 2 = N * ‖V‖ ^ 2 / ‖y‖ ^ 2 + N ^ 2 * ‖V‖ ^ 2 / ‖y‖ ^ 2 := by ring
    linarith
  · have : (↑N + ↑N ^ 2) * ‖V‖ ^ 2 / ‖y‖ ^ 2 = N * ‖V‖ ^ 2 / ‖y‖ ^ 2 + N ^ 2 * ‖V‖ ^ 2 / ‖y‖ ^ 2 := by ring
    linarith

private lemma continuous_hermForm_uncurry :
    Continuous fun p : (Fin N → Fin N → ℂ) × ComplexVec N => realQuadraticForm (Matrix.of p.1) p.2 := by
  unfold realQuadraticForm
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  fun_prop


private lemma abs_triple_form_le_norm_ratio (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (b : ℝ)
    (hb : ∀ y ∈ C.periodPoints2, |φ y| ≤ b ∧ ∀ V, |C.tripleForm δ φ y V| ≤ b * projectiveMetricSq y V ∧ |leviForm2 φ y V| ≤ b * projectiveMetricSq y V ∧
      ∀ c a : ℂ, c ≠ 0 → C.tripleForm δ φ (c • y) (c • V + a • y) = C.tripleForm δ φ y V)
    {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (V : ComplexVec N) :
    |C.tripleForm δ φ y V| ≤ |b| * ((N + N ^ 2) * ‖V‖ ^ 2 / ‖y‖ ^ 2) := by
  calc |C.tripleForm δ φ y V| ≤ b * projectiveMetricSq y V := ((hb y hy).2 V).1
    _ ≤ |b * projectiveMetricSq y V| := le_abs_self _
    _ = |b| * |projectiveMetricSq y V| := abs_mul _ _
    _ ≤ |b| * ((N + N ^ 2) * ‖V‖ ^ 2 / ‖y‖ ^ 2) := by gcongr; exact abs_projective_form_le_norm_ratio hy.1 V

theorem tendsto_rescaled_weighted_green_energy (hF : FormRepresentationInput) (C : MetricCone3 N n) (δ : ℝ)
    (φ : ComplexVec N → ℝ) (hφ : isScaleInvariantSmooth φ) (X : ℕ → ℂ → ComplexVec N) (Y : ℂ → ComplexVec N) (hX : ∀ k, C.toPair.IsSmoothFormDisk (X k))
    (hY : C.toPair.IsSmoothFormDisk Y) (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => C.weightedGreenEnergy δ φ fun z => X k (r * z)) atTop
      (𝓝 (C.weightedGreenEnergy δ φ fun z => Y (r * z))) := by
  obtain ⟨⟨H, hHEstimate, hH⟩, ⟨b, hb⟩, -, -⟩ := hF N n C δ φ hφ
  have hS : IsCompact (closedBall (0 : ℂ) r) := isCompact_closedBall 0 r
  have hSuppSub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
  have hw : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ closedBall (0 : ℂ) r := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact mul_le_of_le_one_right hr.1.le (mem_ball_zero_iff.1 hz).le
  have hderiv : TendstoLocallyUniformlyOn (fun k => deriv (X k)) (deriv Y) atTop (ball 0 1) :=
    hconv.deriv (Eventually.of_forall fun k => (hX k).1) isOpen_ball
  have hu : TendstoUniformlyOn X Y atTop (closedBall 0 r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _ hSuppSub hS
  have hud : TendstoUniformlyOn (fun k => deriv (X k)) (deriv Y) atTop (closedBall 0 r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hderiv _ hSuppSub hS
  obtain ⟨μ, hμ, hNormLower4⟩ : ∃ μ > 0, ∀ z ∈ closedBall (0 : ℂ) r, μ ≤ ‖Y z‖ := by
    obtain ⟨z₀, hz₀, hMin2⟩ := hS.exists_isMinOn ⟨0, mem_closedBall_self hr.1.le⟩
      (continuous_norm.comp_continuousOn (hY.1.continuousOn.mono hSuppSub))
    exact ⟨‖Y z₀‖, norm_pos_iff.2 (hY.2 z₀ (hSuppSub hz₀)).1.1, fun z hz => hMin2 hz⟩
  have hXAnalytic2 : ∀ k, AnalyticOnNhd ℂ (X k) (ball 0 1) := fun k => (hX k).1.analyticOnNhd isOpen_ball
  have hYAnalytic : AnalyticOnNhd ℂ Y (ball 0 1) := hY.1.analyticOnNhd isOpen_ball
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv Y z‖ ≤ M :=
    hS.exists_bound_of_continuousOn (hYAnalytic.deriv.continuousOn.mono hSuppSub)
  have hMBound : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hr.1.le))
  have hEventually5 : ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) r, dist (Y z) (X k z) < μ / 2 :=
    Metric.tendstoUniformlyOn_iff.1 hu _ (half_pos hμ)
  have hLocalBound9 : ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) r, dist (deriv Y z) (deriv (X k) z) < 1 :=
    Metric.tendstoUniformlyOn_iff.1 hud _ one_pos
  have hd : ∀ (f : ℂ → ComplexVec N) (z : ℂ), deriv (fun z => f (r * z)) z = (r : ℂ) • deriv f (r * z) :=
    fun f z => deriv_comp_mul_left (r : ℂ) f z
  have hcont : ∀ f : ℂ → ComplexVec N, C.toPair.IsSmoothFormDisk f → ContinuousOn (fun z => C.tripleForm δ φ (f (r * z))
      (deriv (fun z => f (r * z)) z)) (ball 0 1) := by
    intro f hf
    have han : AnalyticOnNhd ℂ f (ball 0 1) := hf.1.analyticOnNhd isOpen_ball
    have hm : ContinuousOn (fun z : ℂ => (r : ℂ) * z) (ball 0 1) := by fun_prop
    have hmaps : MapsTo (fun z : ℂ => (r : ℂ) * z) (ball 0 1) (ball 0 1) := fun z hz => hSuppSub (hw z hz)
    have h1 : ContinuousOn (fun z => f (r * z)) (ball 0 1) := han.continuousOn.comp hm hmaps
    have h2 : ContinuousOn (fun z => H (f (r * z))) (ball 0 1) :=
      hHEstimate.comp h1 fun z hz => (hf.2 _ (hmaps hz)).1
    have h3 : ContinuousOn (fun z => (r : ℂ) • deriv f (r * z)) (ball 0 1) :=
      fun z hz => ((han.deriv.continuousOn.comp hm hmaps) z hz).const_smul (r : ℂ)
    refine (continuous_hermForm_uncurry.comp_continuousOn (h2.prodMk h3)).congr fun z hz => ?_
    simp only [Function.comp, hd]
    exact ((hH _ (hf.2 _ (hmaps hz)).1).2 _)
  unfold MetricCone3.weightedGreenEnergy
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => 2 / Real.pi * |Real.log ‖z‖| * (|b| * ((N + N ^ 2) * (M + 1) ^ 2 / (μ / 2) ^ 2)))
    (Eventually.of_forall fun k => ?_) ?_ ?_ ?_
  · exact ((measurable_const.mul (Real.measurable_log.comp measurable_norm).neg).aestronglyMeasurable).mul
      ((hcont _ (hX k)).aestronglyMeasurable measurableSet_ball)
  · filter_upwards [hEventually5, hLocalBound9] with k h1 h2
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
    have hwz := hw z hz
    have hy : X k (r * z) ∈ C.periodPoints2 := ((hX k).2 _ (hSuppSub hwz)).1
    have hXsAux : μ / 2 ≤ ‖X k (r * z)‖ := by
      have := h1 _ hwz
      rw [dist_eq_norm] at this
      have := norm_sub_norm_le (Y (r * z)) (X k (r * z))
      linarith [hNormLower4 _ hwz]
    have hV : ‖(r : ℂ) • deriv (X k) (r * z)‖ ≤ M + 1 := by
      have := h2 _ hwz
      rw [dist_eq_norm] at this
      have h3 := norm_sub_norm_le (deriv (X k) (r * z)) (deriv Y (r * z))
      rw [norm_sub_rev] at this
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h4 := hM _ hwz
      calc r * ‖deriv (X k) (r * z)‖ ≤ 1 * ‖deriv (X k) (r * z)‖ :=
            mul_le_mul_of_nonneg_right hr.2.le (norm_nonneg _)
        _ ≤ M + 1 := by linarith
    have hf := abs_triple_form_le_norm_ratio C δ φ b hb hy ((r : ℂ) • deriv (X k) (r * z))
    rw [hd, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    gcongr
    refine hf.trans ?_
    gcongr
  · exact ((integrableOn_log_norm_unit_ball.abs.const_mul (2 / Real.pi)).mul_const _)
  · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
    have hw1 := hSuppSub (hw z hz)
    simp only [hd]
    refine Tendsto.const_mul _ ?_
    have hHeightBound2 : Tendsto (fun k => H (X k (r * z))) atTop (𝓝 (H (Y (r * z)))) :=
      (hHEstimate _ (hY.2 _ hw1).1).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hconv.tendsto_at hw1, Eventually.of_forall fun k => ((hX k).2 _ hw1).1⟩)
    have hV6 : Tendsto (fun k => (r : ℂ) • deriv (X k) (r * z)) atTop (𝓝 ((r : ℂ) • deriv Y (r * z))) :=
      (hderiv.tendsto_at hw1).const_smul _
    have := (continuous_hermForm_uncurry.tendsto _).comp (hHeightBound2.prodMk_nhds hV6)
    rw [(hH _ (hY.2 _ hw1).1).2]
    refine this.congr fun k => ?_
    simp only [Function.comp]
    exact ((hH _ ((hX k).2 _ hw1).1).2 _).symm

end ArithmeticCore.Hyperbolic2.Log2.WeightedGreenEnergyConvergence
