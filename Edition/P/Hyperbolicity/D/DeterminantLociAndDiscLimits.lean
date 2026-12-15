/- Reading edition
Describes a locus locally by nonvanishing of a holomorphic determinant and proves a local
membership dichotomy for locally uniform limits of discs.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2.Log2

variable {N n : ℕ}

private theorem differentiable_det_linear_columns {m : ℕ} (M : ComplexVec N →ₗ[ℂ] ComplexVec m) :
    Differentiable ℂ fun B : Fin m → ComplexVec N => (Matrix.of fun a b => M (B b) a).det := by
  have hM : ∀ a b, Differentiable ℂ fun B : Fin m → ComplexVec N => M (B b) a := fun a b =>
    (differentiable_apply a).comp ((LinearMap.toContinuousLinearMap M).differentiable.comp (differentiable_apply b))
  have hProdBound : ∀ (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)),
      Differentiable ℂ fun B : Fin m → ComplexVec N => ∏ i ∈ s, M (B i) (σ i) := by
    intro σ s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hM _ _).mul ih
  simp only [Matrix.det_apply, Matrix.of_apply]
  exact Differentiable.fun_sum fun σ _ => (hProdBound σ Finset.univ).const_smul _

private theorem linearIndependent_iff_det_ne_zero {m : ℕ} (M : ComplexVec N →ₗ[ℂ] ComplexVec m)
    {J B : Fin m → ComplexVec N} (hIndexJ : (Matrix.of fun a b => M (J b) a).det ≠ 0)
    (hB : ∀ b, B b ∈ Submodule.span ℂ (Set.range J)) :
    LinearIndependent ℂ B ↔ (Matrix.of fun a b => M (B b) a).det ≠ 0 := by
  have key : ∀ A : Fin m → ComplexVec N,
      LinearIndependent ℂ (fun b => M (A b)) ↔ (Matrix.of fun a b => M (A b) a).det ≠ 0 := by
    intro A
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
    rfl
  have hIndep44 := (key J).2 hIndexJ
  rw [← key]
  refine ⟨fun hBi => hBi.map ?_, fun h => h.of_comp M⟩
  rw [Submodule.disjoint_def]
  intro v hWitness hMove
  have hVecMulZero : v ∈ Submodule.span ℂ (Set.range J) := Submodule.span_le.2 (Set.range_subset_iff.2 hB) hWitness
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hVecMulZero
  have hsum : ∑ i, w i • M (J i) = 0 := by simpa [map_sum, map_smul] using hMove
  have hw := Fintype.linearIndependent_iff.1 hIndep44 w hsum
  simp [hw]

private theorem exists_local_nonvanishing_test (hIdemInput : ConeGeometry3) (hCurveInput5 : PairFrameProperties) (C : Pair N n)
    {y₀ : ComplexVec N} (hy₀ : y₀ ∈ C.periodPoints2) :
    ∃ G : ComplexVec N → ℂ, Differentiable ℂ G ∧ ∀ᶠ y in 𝓝[C.periodPoints2] y₀, (y ∈ C.openLocus ↔ G y ≠ 0) := by
  obtain ⟨-, -, hcone⟩ := hIdemInput N n C.toCone
  obtain ⟨-, ⟨V, hV⟩, -, hRecover, hcover⟩ := hcone y₀ hy₀
  obtain ⟨χ, hχ, hJNonneg, hIndexJ⟩ := hRecover V hV
  have hChiNeZero : χ 0 = y₀ := by simpa [chartFrame2] using congrFun hJNonneg 0
  obtain ⟨⟨c₀, hc₀⟩, -⟩ := hCurveInput5 N n C y₀ hy₀
  have hIndep44 : LinearIndependent ℂ (chartFrame2 χ 0) := hJNonneg ▸ hV.2.2
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ (chartFrame2 χ 0))
    (LinearMap.ker_eq_bot'.2 fun w hw => funext (Fintype.linearIndependent_iff.1 hIndep44 w
      (by simpa [Fintype.linearCombination_apply] using hw)))
  set Φ : (Fin (n + 1) → ComplexVec N) → ℂ := fun B => (Matrix.of fun a b => M (B b) a).det with hΦ
  have hDeriv : Differentiable ℂ Φ := differentiable_det_linear_columns M
  have hPhi : Φ (chartFrame2 χ 0) ≠ 0 := by
    have h1 : (Matrix.of fun a b => M (chartFrame2 χ 0 b) a) = 1 := by
      ext a b
      have h := LinearMap.congr_fun hM (Pi.single b 1)
      simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        LinearMap.id_apply] at h
      simp [h, Matrix.one_apply, Pi.single_apply]
    simp [hΦ, h1]
  have hWitness2 : ContinuousAt (chartFrame2 χ) 0 := by
    refine continuousAt_pi.2 (Fin.cases ?_ fun j => ?_)
    · simpa [chartFrame2] using hχ.continuousAt
    · simp only [chartFrame2, Fin.cons_succ]
      exact hχ.fderiv.continuousAt.clm_apply continuousAt_const
  have hW : ∀ᶠ t in 𝓝 (0 : ComplexVec n), Φ (chartFrame2 χ t) ≠ 0 ∧ C.IsFrame2 (χ t) (chartFrame2 χ t) :=
    ((hDeriv.continuous.continuousAt.comp hWitness2).eventually_ne hPhi).and hIndexJ
  have hApproxDist := hcover χ 0 hχ hChiNeZero hIndexJ _ hW
  set F : ComplexVec N → Fin (n + 1) → ComplexVec N := fun y => Fin.cons y fun j => evalFieldCombination C.field y (c₀ j) with hF
  have hPolyBound4 : ∀ p : MvPolynomial (Fin N) ℂ, Differentiable ℂ fun y : ComplexVec N => MvPolynomial.eval y p :=
    fun p => differentiableOn_univ.1 (AnalyticOnNhd.eval_mvPolynomial p).differentiableOn
  have hDiff : Differentiable ℂ F := by
    refine differentiable_pi.2 (Fin.cases ?_ fun j => ?_)
    · simp [hF]
    · simp only [hF, Fin.cons_succ]
      exact differentiable_pi.2 fun l =>
        Differentiable.fun_sum fun i _ => (differentiable_const _).mul (hPolyBound4 _)
  have hcAux3 : ∀ᶠ y in 𝓝 y₀, LinearIndependent ℂ (C.valueFrame y c₀) := by
    have hcont : Continuous fun y => C.valueFrame y c₀ := by
      refine continuous_pi (Fin.cases ?_ fun j => ?_)
      · simp only [Pair.valueFrame, Fin.cons_zero]
        exact continuous_pi fun a => MvPolynomial.continuous_eval _
      · simp only [Pair.valueFrame, Fin.cons_succ]
        exact continuous_pi fun l =>
          continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)
    exact hcont.continuousAt.eventually hc₀.2.eventually
  refine ⟨fun y => Φ (F y), hDeriv.comp hDiff, ?_⟩
  filter_upwards [hApproxDist, nhdsWithin_le_nhds hcAux3, self_mem_nhdsWithin] with y ⟨t, ⟨hTimeMem, hTangent8⟩, c, hyc⟩ hli hy
  have hFiberSum := C.fibre y hy
  have htan : ∀ b, C.IsTangent2 y (F y b) := by
    refine Fin.cases ?_ fun j => ?_
    · obtain ⟨c', hc', -⟩ := hFiberSum.2.2.2.1
      have h := hFiberSum.1 c'
      rw [hc'] at h
      exact h
    · exact hFiberSum.1 (c₀ j)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (by simp [hyc])
  have hSpan : ∀ b, F y b ∈ Submodule.span ℂ (Set.range (chartFrame2 χ t)) := fun b => by
    have h1 : C.IsTangent2 (χ t) (F y b) := by
      have h := ((hcone y hy).1 c⁻¹ (inv_ne_zero hc)).2 _ (htan b)
      have h' : c⁻¹ • y = χ t := by rw [hyc, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rwa [h'] at h
    exact (hcone (χ t) hTangent8.1).2.2.1 _ hTangent8 _ h1
  rw [((hCurveInput5 N n C y hy).2.1 c₀ ⟨hy, hli⟩).2]
  show C.IsFrame2 y (F y) ↔ Φ (F y) ≠ 0
  rw [← linearIndependent_iff_det_ne_zero M hTimeMem hSpan]
  exact ⟨fun h => h.2.2, fun h => ⟨hy, htan, h⟩⟩

private theorem boundary_lower_bound_le_limit_norm {f : ℕ → ℂ → ℂ} {z₀ w : ℂ} {ρ m : ℝ} (hρ : 0 < ρ)
    (hf : ∀ᶠ i in atTop, DifferentiableOn ℂ (f i) (closedBall z₀ ρ) ∧ (∀ z ∈ closedBall z₀ ρ, f i z ≠ 0) ∧
      ∀ z ∈ sphere z₀ ρ, m ≤ ‖f i z‖)
    (hlim : Tendsto (fun i => f i z₀) atTop (𝓝 w)) : m ≤ ‖w‖ := by
  refine ge_of_tendsto hlim.norm ?_
  filter_upwards [hf] with i ⟨hd, hNonzero, hs⟩
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (norm_nonneg _)
  have hinv : DiffContOnCl ℂ (fun z => (f i z)⁻¹) (ball z₀ ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hρ.ne']
    exact hd.inv hNonzero
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv (C := m⁻¹)
    (fun z hz => by
      rw [frontier_ball z₀ hρ.ne'] at hz
      rw [norm_inv]
      exact inv_anti₀ hm (hs z hz))
    (subset_closure (mem_ball_self hρ))
  rw [norm_inv] at hle
  exact (inv_le_inv₀ (norm_pos_iff.2 (hNonzero z₀ (mem_closedBall_self hρ.le))) hm).1 hle

private theorem eventually_in_or_out_of_locus (hIdemInput : ConeGeometry3) (hCurveInput5 : PairFrameProperties)
    (C : Pair N n) {X : ℕ → ℂ → ComplexVec N} {Y : ℂ → ComplexVec N} (hX : ∀ i, C.IsSmoothFormDisk (X i))
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) (hYDiff4 : DifferentiableOn ℂ Y (ball 0 1))
    (hPeriodBall : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.periodPoints2) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (∀ᶠ z in 𝓝 z₀, Y z ∈ C.openLocus) ∨ ∀ᶠ z in 𝓝 z₀, Y z ∉ C.openLocus := by
  obtain ⟨G, hG, hGLocal⟩ := exists_local_nonvanishing_test hIdemInput hCurveInput5 C (hPeriodBall z₀ hz₀)
  obtain ⟨ε, hε, hComparison8⟩ := Metric.mem_nhdsWithin_iff.1 hGLocal
  have hYProperty : ContinuousAt Y z₀ := hYDiff4.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)
  obtain ⟨r', hr', hBallSub2⟩ := Metric.mem_nhds_iff.1
    (Filter.Eventually.and (isOpen_ball.mem_nhds hz₀ : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) 1)
      (hYProperty (ball_mem_nhds (Y z₀) (half_pos hε))))
  set r := r' / 2 with hrDef
  have hr : 0 < r := half_pos hr'
  have hsub : ∀ z ∈ closedBall z₀ r, z ∈ ball (0 : ℂ) 1 ∧ Y z ∈ ball (Y z₀) (ε / 2) := fun z hz =>
    hBallSub2 (closedBall_subset_ball (half_lt_self hr') hz)
  have hunif : TendstoUniformlyOn X Y atTop (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _ (fun z hz => (hsub z hz).1)
      (isCompact_closedBall _ _)
  have hiff : ∀ y ∈ C.periodPoints2, dist y (Y z₀) < ε → (y ∈ C.openLocus ↔ G y ≠ 0) := fun y hy hd => hComparison8 ⟨hd, hy⟩
  have hMemIff7 : ∀ z ∈ closedBall z₀ r, (Y z ∈ C.openLocus ↔ G (Y z) ≠ 0) := fun z hz =>
    hiff _ (hPeriodBall z (hsub z hz).1) ((mem_ball.1 (hsub z hz).2).trans (half_lt_self hε))
  have hAnalyticAt4 : AnalyticAt ℂ (fun z => G (Y z)) z₀ :=
    (hG.comp_differentiableOn hYDiff4).analyticAt (isOpen_ball.mem_nhds hz₀)
  rcases hAnalyticAt4.eventually_eq_zero_or_eventually_ne_zero with h0 | hNonzero
  · right
    filter_upwards [h0, closedBall_mem_nhds z₀ hr] with z hz hzr
    rw [hMemIff7 z hzr]
    simpa using hz
  left
  suffices hGNonneg : G (Y z₀) ≠ 0 by
    filter_upwards [(hG.continuous.continuousAt.comp hYProperty).eventually_ne hGNonneg, closedBall_mem_nhds z₀ hr]
      with z hz hzr
    exact (hMemIff7 z hzr).2 hz
  obtain ⟨δ, hδ, hDeltaSub⟩ := Metric.mem_nhdsWithin_iff.1 hNonzero
  set ρ := min (δ / 2) r with hRhoDef2
  have hρ : 0 < ρ := lt_min (half_pos hδ) hr
  have hSphereBound : ∀ z ∈ sphere z₀ ρ, G (Y z) ≠ 0 := by
    intro z hz
    have hzρ : dist z z₀ = ρ := mem_sphere.1 hz
    refine hDeltaSub ⟨?_, ?_⟩
    · rw [mem_ball, hzρ]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro h
      rw [mem_singleton_iff.1 h, dist_self] at hzρ
      exact hρ.ne hzρ
  have hρr : closedBall z₀ ρ ⊆ closedBall z₀ r := closedBall_subset_closedBall (min_le_right _ _)
  have hcont : ContinuousOn (fun z => ‖G (Y z)‖) (sphere z₀ ρ) :=
    (hG.continuous.comp_continuousOn (hYDiff4.continuousOn.mono fun z hz =>
      (hsub z (hρr (sphere_subset_closedBall hz))).1)).norm
  obtain ⟨w, hw, hMinOn⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ.le) hcont
  set m := ‖G (Y w)‖ with hValMul
  have hm : 0 < m := norm_pos_iff.2 (hSphereBound w hw)
  have hSwap3 : UniformContinuousOn G (closedBall (Y z₀) ε) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hG.continuous.continuousOn
  obtain ⟨η, hη, hUnifCont⟩ := Metric.uniformContinuousOn_iff.1 hSwap3 (m / 2) (half_pos hm)
  have hApprox2 := Metric.tendstoUniformlyOn_iff.1 hunif (min η (ε / 2)) (lt_min hη (half_pos hε))
  have hAux : m / 2 ≤ ‖G (Y z₀)‖ := by
    refine boundary_lower_bound_le_limit_norm (f := fun i z => G (X i z)) hρ ?_
      ((hG.continuous.tendsto _).comp (hconv.tendsto_at hz₀))
    filter_upwards [hApprox2] with i hi
    have hXCoordNondeg : ∀ z ∈ closedBall z₀ r, dist (X i z) (Y z₀) < ε := fun z hz =>
      calc dist (X i z) (Y z₀) ≤ dist (X i z) (Y z) + dist (Y z) (Y z₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          gcongr
          · rw [dist_comm]; exact (hi z hz).trans_le (min_le_right _ _)
          · exact mem_ball.1 (hsub z hz).2
        _ = ε := add_halves ε
    refine ⟨hG.comp_differentiableOn ((hX i).1.mono fun z hz => (hsub z (hρr hz)).1), fun z hz => ?_,
      fun z hz => ?_⟩
    · have hBounds2 := (hX i).2 z (hsub z (hρr hz)).1
      exact (hiff _ hBounds2.1 (hXCoordNondeg z (hρr hz))).1 hBounds2
    · have hz' := hρr (sphere_subset_closedBall hz)
      have hd : dist (G (Y z)) (G (X i z)) < m / 2 :=
        hUnifCont _ (mem_closedBall.2 ((mem_ball.1 (hsub z hz').2).le.trans (half_le_self hε.le))) _
          (mem_closedBall.2 (hXCoordNondeg z hz').le) ((hi z hz').trans_le (min_le_left _ _))
      have hZBound : m ≤ ‖G (Y z)‖ := hMinOn hz
      have := norm_sub_norm_le (G (Y z)) (G (X i z))
      rw [← dist_eq_norm] at this
      linarith
  exact norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm) hAux)

theorem disc_limit_locus_dichotomy : LimitClosureStep := by
  intro hIdemInput hCurveInput5 N n C X Y hX hconv hYNonneg hSumNonneg
  have hYDiff4 : DifferentiableOn ℂ Y (ball 0 1) :=
    hconv.differentiableOn (Eventually.of_forall fun i => (hX i).1) isOpen_ball
  have hPeriodBall : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.periodPoints2 := by
    intro z hz
    refine ⟨hYNonneg z hz, fun j => ?_⟩
    have h := ((MvPolynomial.continuous_eval (C.eqn j)).tendsto (Y z)).comp (hconv.tendsto_at hz)
    have h0 : ∀ i, MvPolynomial.eval (X i z) (C.eqn j) = 0 := fun i => ((hX i).2 z hz).1.2 j
    simp only [Function.comp_def, h0] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have hOrderGap := fun z (hz : z ∈ ball (0 : ℂ) 1) =>
    eventually_in_or_out_of_locus hIdemInput hCurveInput5 C hX hconv hYDiff4 hPeriodBall hz
  refine ⟨hYDiff4, fun z hz => ?_⟩
  by_contra hNotMem56
  have hValNe : ∀ᶠ w in 𝓝 z, Y w ∉ C.openLocus := (hOrderGap z hz).resolve_left fun h => hNotMem56 h.self_of_nhds
  have hEventually6 : ∀ᶠ w in 𝓝 (0 : ℂ), Y w ∈ C.openLocus :=
    (hOrderGap 0 (mem_ball_self one_pos)).resolve_right fun h => h.self_of_nhds hSumNonneg
  obtain ⟨w, -, hwu, hwv⟩ := (convex_ball (0 : ℂ) 1).isPreconnected _ _ (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∈ C.openLocus))
    (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∉ C.openLocus)) (fun z hz => hOrderGap z hz)
    ⟨0, mem_ball_self one_pos, hEventually6⟩ ⟨z, hz, hValNe⟩
  exact (hwv : ∀ᶠ w in 𝓝 w, Y w ∉ C.openLocus).self_of_nhds (hwu : ∀ᶠ w in 𝓝 w, Y w ∈ C.openLocus).self_of_nhds

end ArithmeticCore.Hyperbolic2.Log2
