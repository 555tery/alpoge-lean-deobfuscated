/- Reading edition
Combines disc rescaling and frame estimates with a lower length bound to obtain a uniform
lower bound for weighted Green energy over the specified discs.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.WeightedGreenEnergyBounds

variable {N n : ℕ}

private lemma sum_norm_sq_smul12 (c : ℂ) (v : ComplexVec N) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma norm_sq_nonneg10 (v : ComplexVec N) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_sq_ne_zero {v : ComplexVec N} (hWitness : v ≠ 0) : normSq2 v ≠ 0 := by
  intro h
  apply hWitness
  funext i
  have h0 : ∀ j ∈ Finset.univ, 0 ≤ ‖v j‖ ^ 2 := fun j _ => by positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h i (Finset.mem_univ i)
  simpa using this

private lemma continuous_sum_norm_sq8 : Continuous (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  fun_prop

private lemma continuous_block_min_gram3 : Continuous (fun B : Fin (n + 1) → ComplexVec N => blockMinGram B) := by
  unfold blockMinGram
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private lemma disk_functional_smul2 (hF : FormRepresentationInput) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ)
    (hφ : isScaleInvariantSmooth φ) (X : ℂ → ComplexVec N) (hX : C.IsSmoothFormDisk X) (c : ℂ) (hc : c ≠ 0) :
    C.weightedGreenEnergy δ φ (fun z => c • X z) = C.weightedGreenEnergy δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  unfold MetricCone3.weightedGreenEnergy
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have hd : DifferentiableAt ℂ X z := hX.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h := ((hb (X z) (hX.2 z hz)).2 (deriv X z)).2.2 c 0 hc
  simp only [zero_smul, add_zero] at h
  have hDerivSmul : deriv (fun z => c • X z) z = c • deriv X z := (hd.hasDerivAt.const_smul c).deriv
  simp only [hDerivSmul, h]

private lemma exists_smul_bounded_eq_at_zero (hC : ConeGeometry3) (C : MetricCone3 N n) (x : ComplexVec N) (X : ℂ → ComplexVec N)
    (hX : C.IsAdmissibleDisc x X) : ∃ c : ℂ, c ≠ 0 ∧ C.IsAdmissibleDisc x (fun z => c • X z) ∧ c • X 0 = x := by
  obtain ⟨hdisc, ⟨c0, hc0⟩, hint⟩ := hX
  have hX0Mem : X 0 ∈ C.periodPoints2 := hdisc.2 0 (mem_ball_self one_pos)
  have hc0NeZero : c0 ≠ 0 := by
    rintro rfl
    exact hX0Mem.1 (by simpa using hc0)
  have hcx : c0⁻¹ • X 0 = x := by rw [hc0, smul_smul, inv_mul_cancel₀ hc0NeZero, one_smul]
  refine ⟨c0⁻¹, inv_ne_zero hc0NeZero, ⟨⟨hdisc.1.const_smul c0⁻¹, fun z hz => ?_⟩, ⟨1, by rw [one_smul]; exact hcx⟩, ?_⟩,
    hcx⟩
  · exact (((hC N n C.toCone).2.2 (X z) (hdisc.2 z hz)).1 c0⁻¹ (inv_ne_zero hc0NeZero)).1
  · refine hint.congr_fun (fun z hz => ?_) measurableSet_ball
    have hd : DifferentiableAt ℂ X z := hdisc.1.differentiableAt (isOpen_ball.mem_nhds hz)
    have hDerivSmul : deriv (fun z => c0⁻¹ • X z) z = c0⁻¹ • deriv X z := (hd.hasDerivAt.const_smul c0⁻¹).deriv
    simp only [hDerivSmul, sum_norm_sq_smul12]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero hc0NeZero)))]

private lemma disk_regular_of_differentiable_on_dilation (X : ℂ → ComplexVec N) (hX : DifferentiableOn ℂ X (ball 0 1)) (r : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) 1) : IsAdmissibleFunction (fun z => X (r * z)) := by
  have hmaps : MapsTo (fun z : ℂ => (r : ℂ) * z) (ball (0 : ℂ) r⁻¹) (ball 0 1) := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1] at hz ⊢
    calc r * ‖z‖ < r * r⁻¹ := by gcongr; exact hr.1
      _ = 1 := mul_inv_cancel₀ hr.1.ne'
  have hd : DifferentiableOn ℂ (fun z => X (r * z)) (ball 0 r⁻¹) :=
    hX.comp (differentiableOn_id.const_mul _) hmaps
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 r⁻¹ := closedBall_subset_ball ((one_lt_inv₀ hr.1).2 hr.2)
  refine ⟨hd.continuousOn.mono hsub, hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
  have hDerivDiff : DifferentiableOn ℂ (deriv fun z => X (r * z)) (ball 0 r⁻¹) := hd.deriv isOpen_ball
  have hc : ContinuousOn (fun z => ‖deriv (fun z => X (r * z)) z‖ ^ 2) (closedBall 0 1) :=
    ((hDerivDiff.continuousOn.mono hsub).norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma analyticOnNhd_fin_cons {s : Set ℂ} (W : ℂ → ComplexVec N) (B : ℂ → Fin n → ComplexVec N)
    (hW : AnalyticOnNhd ℂ W s) (hB : AnalyticOnNhd ℂ B s) :
    AnalyticOnNhd ℂ (fun z => (Fin.cons (W z) (B z) : Fin (n + 1) → ComplexVec N)) s := by
  intro z hz
  rw [analyticAt_pi_iff]
  intro i
  induction i using Fin.cases with
  | zero => simpa using hW z hz
  | succ j => simpa using analyticAt_pi_iff.1 (hB z hz) j

private lemma continuous_on_frame_weight (hG : GramExistenceAndDeterminantChange) (C : Cone N n) (δ : ℝ) (ψ : ComplexVec N → ℝ)
    (hψ : ContinuousOn ψ {0}ᶜ) (W : ℂ → ComplexVec N) (B : ℂ → Fin (n + 1) → ComplexVec N) (s : Set ℂ)
    (hW : ContinuousOn W s) (hB : ContinuousOn B s) (hfr : ∀ z ∈ s, C.IsFrame2 (W z) (B z)) :
    ContinuousOn (fun z => weightedLogGramPotential δ ψ (W z) (B z)) s := by
  have hpos : ∀ z ∈ s, blockMinGram (B z) ≠ 0 := fun z hz =>
    (((hG N (n + 1)).1 (B z)).2.1.2 (hfr z hz).2.2).ne'
  have hNonzero : ∀ z ∈ s, W z ≠ 0 := fun z hz => (hfr z hz).1.1
  unfold weightedLogGramPotential
  refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
  · exact continuousOn_const.mul ((continuous_block_min_gram3.comp_continuousOn hB).log hpos)
  · exact continuousOn_const.mul
      ((continuous_sum_norm_sq8.comp_continuousOn hW).log fun z hz => norm_sq_ne_zero (hNonzero z hz))
  · exact hψ.comp hW fun z hz => hNonzero z hz

theorem exists_disk_functional_lower_bound (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) (hF : FormRepresentationInput)
    (hD : DiscRescalingEstimates) (hT : RescaledDiscFrameExistence) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (hφ : isScaleInvariantSmooth φ)
    (x : ComplexVec N) (hL : C.LowerBoundCondition δ x) :
    ∃ A, ∀ X, C.IsAdmissibleDisc x X → -A ≤ C.weightedGreenEnergy δ φ X := by
  obtain ⟨hLLeft, hLRight⟩ := hL
  have hFAux := hF N n C δ φ hφ
  obtain ⟨hFAuxLeft, hFAuxRight⟩ := hFAux.2.1
  obtain ⟨boundConst, hConstBound⟩ := hD N n C δ φ hφ
  refine ⟨hLLeft + 2 * hFAuxLeft, fun X hX => ?_⟩
  obtain ⟨c, hc, hX', hc0⟩ := exists_smul_bounded_eq_at_zero hC C x X hX
  rw [← disk_functional_smul2 hF C δ φ hφ X hX.1 c hc]
  set Y : ℂ → ComplexVec N := fun z => c • X z with hYDef
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, -(hLLeft + 2 * hFAuxLeft) ≤ C.weightedGreenEnergy δ φ (fun z => Y (↑(r * r) * z)) := by
    intro r hr
    have hRescaled := disk_regular_of_differentiable_on_dilation Y hX'.1.1 r hr
    have hMapsBall : ∀ z ∈ closedBall (0 : ℂ) 1, Y (↑r * z) ∈ C.periodPoints2 := by
      intro z hz
      refine hX'.1.2 _ ?_
      simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      simp only [mem_closedBall, dist_zero_right] at hz
      nlinarith [hr.1, hr.2, norm_nonneg z]
    obtain ⟨T, hT'⟩ := hT N n C.toCone _ hRescaled hMapsBall
    obtain ⟨B, L, hLift⟩ := hT' r hr
    have hCompScale : (fun z : ℂ => Y (↑(r * r) * z)) = fun z => (fun z => Y (↑r * z)) (↑r * z) := by
      funext z
      simp only [Complex.ofReal_mul, mul_assoc]
    rw [← hCompScale] at hLift
    set W : ℂ → ComplexVec N := fun z => Y (↑(r * r) * z) with hCast2
    set consFrame : ℂ → Fin (n + 1) → ComplexVec N := fun z => Fin.cons (W z) (B z) with hConsDef
    have hWAnalytic : AnalyticOnNhd ℂ W (closedBall 0 1) := hLift.2.1.1
    have hBf : AnalyticOnNhd ℂ consFrame (closedBall 0 1) := analyticOnNhd_fin_cons W B hWAnalytic hLift.2.2.1.1
    have hRelOnBall : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame2 (W z) (consFrame z) := fun z hz => (hLift.1 z hz).1
    have hW0 : W 0 = x := by
      show Y (↑(r * r) * 0) = x
      rw [mul_zero]
      exact hc0
    have hEstimate := hLRight W consFrame hWAnalytic hBf hW0 hRelOnBall
    have hchar := hFAux.2.2.2 W consFrame hWAnalytic hBf hRelOnBall
    have hWCont : ContinuousOn W (closedBall 0 1) := hWAnalytic.continuousOn
    have hBc : ContinuousOn consFrame (closedBall 0 1) := hBf.continuousOn
    have hp0 : CircleIntegrable (fun z => weightedLogGramPotential δ 0 (W z) (consFrame z)) 0 1 :=
      ((continuous_on_frame_weight hG C.toCone δ 0 continuousOn_const W consFrame _ hWCont hBc hRelOnBall).mono
        sphere_subset_closedBall).circleIntegrable zero_le_one
    have hNonzero : ∀ z ∈ closedBall (0 : ℂ) 1, W z ≠ 0 := fun z hz => (hRelOnBall z hz).1.1
    have hφc : CircleIntegrable (fun z => φ (W z)) 0 1 :=
      ((hφ.1.continuousOn.comp hWCont fun z hz => hNonzero z hz).mono sphere_subset_closedBall).circleIntegrable
        zero_le_one
    have hsplit : (fun z => weightedLogGramPotential δ φ (W z) (consFrame z)) = fun z => weightedLogGramPotential δ 0 (W z) (consFrame z) + φ (W z) := by
      funext z
      simp only [weightedLogGramPotential, Pi.zero_apply, add_zero]
    have hNormSplit : weightedLogGramPotential δ φ (W 0) (consFrame 0) = weightedLogGramPotential δ 0 (W 0) (consFrame 0) + φ (W 0) := by
      simp only [weightedLogGramPotential, Pi.zero_apply, add_zero]
    rw [hchar, hsplit, Real.circleAverage_fun_add hp0 hφc, hNormSplit]
    have hAvgLower : -hFAuxLeft ≤ Real.circleAverage (fun z => φ (W z)) 0 1 := by
      calc -hFAuxLeft = Real.circleAverage (fun _ => -hFAuxLeft) 0 1 := (Real.circleAverage_const _ _ _).symm
        _ ≤ _ := by
          refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hφc fun z hz => ?_
          rw [abs_one] at hz
          exact (abs_le.1 (hFAuxRight (W z) (hRelOnBall z (sphere_subset_closedBall hz)).1).1).1
    have hPhiW0Le : φ (W 0) ≤ hFAuxLeft := (abs_le.1 (hFAuxRight (W 0) (hRelOnBall 0 (mem_closedBall_self zero_le_one)).1).1).2
    rw [hW0] at hPhiW0Le ⊢
    linarith
  have hE : 0 ≤ diskEnergy Y := setIntegral_nonneg measurableSet_ball fun z _ =>
    div_nonneg (norm_sq_nonneg10 _) (norm_sq_nonneg10 _)
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  set K : ℝ := |boundConst| * diskEnergy Y with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) hE
  set t : ℝ := θ / (2 * (K + 1)) with ht
  have htPos : 0 < t := div_pos hθ (by linarith)
  have h2t : 2 * t * (K + 1) = θ := by
    rw [ht]
    field_simp
  set r : ℝ := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hs : r * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hr0 hr0, by nlinarith⟩
  have hLogRR : -Real.log (r * r) = 2 * t := by
    rw [Real.log_mul hr0.ne' hr0.ne', hr, Real.log_exp]
    ring
  have hBoundRR := (hConstBound x Y hX' (r * r) hs).2.2
  rw [hLogRR] at hBoundRR
  have hk := key r ⟨hr0, hr1⟩
  have hMulLe : boundConst * diskEnergy Y * (2 * t) ≤ K * (2 * t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hE) (by linarith)
  have hKTwoT : K * (2 * t) ≤ θ := by nlinarith
  have habs := (abs_sub_le_iff.1 hBoundRR).2
  linarith

end ArithmeticCore.Hyperbolic2.WeightedGreenEnergyBounds
