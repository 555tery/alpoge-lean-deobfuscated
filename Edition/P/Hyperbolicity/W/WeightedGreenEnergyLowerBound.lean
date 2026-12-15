/- Reading edition
Combines center normalization, radial rescaling estimates and bounded analytic frames to
derive a uniform lower bound for weighted Green energy from the length hypothesis.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2.WeightedGreenEnergyLowerBound

variable {N n : ℕ}

private lemma normSq_smul4 (c : ℂ) (v : ComplexVec N) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma normSq_nonneg9 (v : ComplexVec N) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma sq_norm_ne_zero_of_ne_zero {v : ComplexVec N} (hWitness : v ≠ 0) : normSq2 v ≠ 0 := by
  intro h
  apply hWitness
  funext i
  have h0 : ∀ j ∈ Finset.univ, 0 ≤ ‖v j‖ ^ 2 := fun j _ => by positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h i (Finset.mem_univ i)
  simpa using this

private lemma continuous_normSq3 : Continuous (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  fun_prop

private lemma continuous_blockMinGram2 {P : ℕ} : Continuous (fun B : Fin (n + 1) → ComplexVec P => blockMinGram B) := by
  unfold blockMinGram
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private lemma energy_smul_eq (hF : FormRepresentationInput) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ)
    (hφ : isScaleInvariantSmooth φ) (X : ℂ → ComplexVec N) (hX : C.toPair.IsSmoothFormDisk X) (c : ℂ) (hc : c ≠ 0) :
    C.weightedGreenEnergy δ φ (fun z => c • X z) = C.weightedGreenEnergy δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  unfold MetricCone3.weightedGreenEnergy
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have hd : DifferentiableAt ℂ X z := hX.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h := ((hb (X z) (hX.2 z hz).1).2 (deriv X z)).2.2 c 0 hc
  simp only [zero_smul, add_zero] at h
  have hDerivSmul : deriv (fun z => c • X z) z = c • deriv X z := (hd.hasDerivAt.const_smul c).deriv
  simp only [hDerivSmul, h]

private lemma exists_smul_disc_center_eq (hP : PairFrameProperties) (C : MetricCone3 N n) (x : ComplexVec N) (X : ℂ → ComplexVec N)
    (hX : C.IsAdmissibleDisc x X) : ∃ c : ℂ, c ≠ 0 ∧ C.IsAdmissibleDisc x (fun z => c • X z) ∧ c • X 0 = x := by
  obtain ⟨hdisc, ⟨c0, hc0⟩, hint⟩ := hX
  have hXZero : X 0 ∈ C.openLocus := hdisc.2 0 (mem_ball_self one_pos)
  have hc0NeZero : c0 ≠ 0 := by
    rintro rfl
    exact hXZero.1.1 (by simpa using hc0)
  have hcx : c0⁻¹ • X 0 = x := by rw [hc0, smul_smul, inv_mul_cancel₀ hc0NeZero, one_smul]
  refine ⟨c0⁻¹, inv_ne_zero hc0NeZero, ⟨⟨hdisc.1.const_smul c0⁻¹, fun z hz => ?_⟩, ⟨1, by rw [one_smul]; exact hcx⟩, ?_⟩,
    hcx⟩
  · exact ((hP N n C.toPair (X z) (hdisc.2 z hz).1).2.2.1 (hdisc.2 z hz)).1 c0⁻¹ (inv_ne_zero hc0NeZero)
  · refine hint.congr_fun (fun z hz => ?_) measurableSet_ball
    have hd : DifferentiableAt ℂ X z := hdisc.1.differentiableAt (isOpen_ball.mem_nhds hz)
    have hDerivSmul : deriv (fun z => c0⁻¹ • X z) z = c0⁻¹ • deriv X z := (hd.hasDerivAt.const_smul c0⁻¹).deriv
    simp only [hDerivSmul, normSq_smul4]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero hc0NeZero)))]

private lemma finite_energy_of_radial_contraction (X : ℂ → ComplexVec N) (hX : DifferentiableOn ℂ X (ball 0 1)) (r : ℝ)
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

private lemma linearIndependent_of_dual_family {P m : ℕ} (v L : Fin m → ComplexVec P)
    (h : ∀ a b, L a ⬝ᵥ v b = if a = b then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun w => L a ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma continuous_weierstrassCoords_uncurry (C : Pair N n) :
    Continuous fun p : ComplexVec N × (Fin n → ComplexVec C.R) => C.valueFrame p.1 p.2 := by
  refine continuous_pi fun a => ?_
  induction a using Fin.cases with
  | zero =>
    simp only [Pair.valueFrame, Fin.cons_zero]
    exact continuous_pi fun b => (MvPolynomial.continuous_eval _).comp continuous_fst
  | succ j =>
    simp only [Pair.valueFrame, Fin.cons_succ]
    refine continuous_pi fun l => ?_
    simp only [evalFieldCombination]
    have he : ∀ q : MvPolynomial (Fin N) ℂ, Continuous fun y : ComplexVec N => MvPolynomial.eval y q :=
      fun q => MvPolynomial.continuous_eval q
    have hc : ∀ i, Continuous fun p : ComplexVec N × (Fin n → ComplexVec C.R) => p.2 j i := fun i =>
      (continuous_apply i).comp ((continuous_apply j).comp continuous_snd)
    exact continuous_finsetSum _ fun i _ => (hc i).mul ((he _).comp continuous_fst)

private lemma continuousOn_proj_comp (hG : GramExistenceAndDeterminantChange) (C : Pair N n) (δ : ℝ) (ψ : ComplexVec N → ℝ)
    (hψ : ContinuousOn ψ {0}ᶜ) (W : ℂ → ComplexVec N) (c : ℂ → Fin n → ComplexVec C.R) (s : Set ℂ)
    (hW : ContinuousOn W s) (hc : ContinuousOn c s) (hb : ∀ z ∈ s, C.IsPolyBasis (W z) (c z)) :
    ContinuousOn (fun z => C.weightedLogGramPotential δ ψ (W z) (c z)) s := by
  have hpos : ∀ z ∈ s, blockMinGram (C.valueFrame (W z) (c z)) ≠ 0 := fun z hz =>
    (((hG C.P (n + 1)).1 (C.valueFrame (W z) (c z))).2.1.2 (hb z hz).2).ne'
  have hNonzero : ∀ z ∈ s, W z ≠ 0 := fun z hz => (hb z hz).1.1
  have hWitness : ContinuousOn (fun z => C.valueFrame (W z) (c z)) s :=
    (continuous_weierstrassCoords_uncurry C).comp_continuousOn (s := s) (f := fun z => (W z, c z)) (hW.prodMk hc)
  unfold Pair.weightedLogGramPotential
  refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
  · exact continuousOn_const.mul ((continuous_blockMinGram2.comp_continuousOn hWitness).log hpos)
  · exact continuousOn_const.mul
      ((continuous_normSq3.comp_continuousOn hW).log fun z hz => sq_norm_ne_zero_of_ne_zero (hNonzero z hz))
  · exact hψ.comp hW fun z hz => hNonzero z hz

theorem weighted_green_energy_bounded_below (hG : GramExistenceAndDeterminantChange) (hP : PairFrameProperties) (hF : FormRepresentationInput)
    (hD : DiscRescalingEstimates) (hT : UniformRescaledDiskFrames) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (hφ : isScaleInvariantSmooth φ)
    (x : ComplexVec N) (hL : C.toPair.LowerBoundCondition δ x) :
    ∃ A, ∀ X, C.IsAdmissibleDisc x X → -A ≤ C.weightedGreenEnergy δ φ X := by
  obtain ⟨hLLeft, hLRight⟩ := hL
  have hFAux := hF N n C δ φ hφ
  obtain ⟨hFAuxLeft, hFAuxRight⟩ := hFAux.2.1
  obtain ⟨boundConst, hConstBound⟩ := hD N n C δ φ hφ
  refine ⟨hLLeft + 2 * hFAuxLeft, fun X hX => ?_⟩
  obtain ⟨c, hc, hX', hc0⟩ := exists_smul_disc_center_eq hP C x X hX
  rw [← energy_smul_eq hF C δ φ hφ X hX.1 c hc]
  set Y : ℂ → ComplexVec N := fun z => c • X z with hYDef
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, -(hLLeft + 2 * hFAuxLeft) ≤ C.weightedGreenEnergy δ φ (fun z => Y (↑(r * r) * z)) := by
    intro r hr
    have hRescaled := finite_energy_of_radial_contraction Y hX'.1.1 r hr
    have hMapsBall : ∀ z ∈ closedBall (0 : ℂ) 1, Y (↑r * z) ∈ C.periodPoints2 := by
      intro z hz
      refine (hX'.1.2 _ ?_).1
      simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      simp only [mem_closedBall, dist_zero_right] at hz
      nlinarith [hr.1, hr.2, norm_nonneg z]
    obtain ⟨T, hT'⟩ := hT N n C.toPair _ hRescaled hMapsBall
    obtain ⟨finalCost, L, hPartitionAux⟩ := hT' r hr
    have hCompScale : (fun z : ℂ => Y (↑(r * r) * z)) = fun z => (fun z => Y (↑r * z)) (↑r * z) := by
      funext z
      simp only [Complex.ofReal_mul, mul_assoc]
    rw [← hCompScale] at hPartitionAux
    set W : ℂ → ComplexVec N := fun z => Y (↑(r * r) * z) with hCast2
    have hca : AnalyticOnNhd ℂ finalCost (closedBall 0 1) := hPartitionAux.2.2.1.1
    have hWAnalytic : AnalyticOnNhd ℂ W (closedBall 0 1) := hPartitionAux.2.1.1
    have hBallData : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsPolyBasis (W z) (finalCost z) := fun z hz =>
      ⟨(hPartitionAux.1 z hz).1, linearIndependent_of_dual_family _ (L z) (hPartitionAux.1 z hz).2⟩
    have hW0 : W 0 = x := by
      show Y (↑(r * r) * 0) = x
      rw [mul_zero]
      exact hc0
    have hLow4 := hLRight W finalCost hWAnalytic hca hW0 hBallData
    have hchar := hFAux.2.2.2 W finalCost hWAnalytic hca hBallData
    have hWCont : ContinuousOn W (closedBall 0 1) := hWAnalytic.continuousOn
    have hcc : ContinuousOn finalCost (closedBall 0 1) := hca.continuousOn
    have hp0 : CircleIntegrable (fun z => C.weightedLogGramPotential δ 0 (W z) (finalCost z)) 0 1 :=
      ((continuousOn_proj_comp hG C.toPair δ 0 continuousOn_const W finalCost _ hWCont hcc hBallData).mono
        sphere_subset_closedBall).circleIntegrable zero_le_one
    have hNonzero : ∀ z ∈ closedBall (0 : ℂ) 1, W z ≠ 0 := fun z hz => (hBallData z hz).1.1
    have hφc : CircleIntegrable (fun z => φ (W z)) 0 1 :=
      ((hφ.1.continuousOn.comp hWCont fun z hz => hNonzero z hz).mono sphere_subset_closedBall).circleIntegrable
        zero_le_one
    have hsplit : (fun z => C.weightedLogGramPotential δ φ (W z) (finalCost z)) = fun z => C.weightedLogGramPotential δ 0 (W z) (finalCost z) + φ (W z) := by
      funext z
      simp only [Pair.weightedLogGramPotential, Pi.zero_apply, add_zero]
    have hValueAdd : C.weightedLogGramPotential δ φ (W 0) (finalCost 0) = C.weightedLogGramPotential δ 0 (W 0) (finalCost 0) + φ (W 0) := by
      simp only [Pair.weightedLogGramPotential, Pi.zero_apply, add_zero]
    rw [hchar, hsplit, Real.circleAverage_fun_add hp0 hφc, hValueAdd]
    have hAvgLower : -hFAuxLeft ≤ Real.circleAverage (fun z => φ (W z)) 0 1 := by
      calc -hFAuxLeft = Real.circleAverage (fun _ => -hFAuxLeft) 0 1 := (Real.circleAverage_const _ _ _).symm
        _ ≤ _ := by
          refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hφc fun z hz => ?_
          rw [abs_one] at hz
          exact (abs_le.1 (hFAuxRight (W z) (hBallData z (sphere_subset_closedBall hz)).1).1).1
    have hPhiW0Le : φ (W 0) ≤ hFAuxLeft := (abs_le.1 (hFAuxRight (W 0) (hBallData 0 (mem_closedBall_self zero_le_one)).1).1).2
    rw [hW0] at hPhiW0Le ⊢
    linarith
  have hE : 0 ≤ diskEnergy Y := setIntegral_nonneg measurableSet_ball fun z _ =>
    div_nonneg (normSq_nonneg9 _) (normSq_nonneg9 _)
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

end ArithmeticCore.Hyperbolic2.Log2.WeightedGreenEnergyLowerBound
