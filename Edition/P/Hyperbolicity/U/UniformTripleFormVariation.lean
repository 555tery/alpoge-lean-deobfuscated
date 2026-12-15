/- Reading edition
Combines quadratic scaling and continuity estimates to bound the triple form along
admissible disc variations uniformly on the unit circle for sufficiently small parameters.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.WeightedDiscVariationBoundStep.UniformTripleFormVariation

theorem hermitian_form_real_smul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (V : ComplexVec k) (r : ℝ) :
    realQuadraticForm M (r • V) = r ^ 2 * realQuadraticForm M V := by
  unfold realQuadraticForm
  have h1 : star (r • V) = r • star V := by
    ext i; simp [Pi.smul_apply]
  rw [h1]
  have h2 : M.mulVec (r • V) = r • M.mulVec V := by
    rw [← Complex.coe_smul, Matrix.mulVec_smul, Complex.coe_smul]
  rw [h2, smul_dotProduct, dotProduct_smul, smul_smul, Complex.smul_re]
  ring

theorem sq_norm_real_smul {k : ℕ} (V : ComplexVec k) (r : ℝ) : normSq2 (r • V) = r ^ 2 * normSq2 V := by
  unfold normSq2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

theorem fubini_study_form_real_smul {N : ℕ} (y V : ComplexVec N) (r : ℝ) : projectiveMetricSq y (r • V) = r ^ 2 * projectiveMetricSq y V := by
  unfold projectiveMetricSq
  rw [sq_norm_real_smul, dotProduct_smul, norm_smul]
  simp [mul_pow]
  ring

theorem levi_form_real_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) (r : ℝ) :
    leviForm2 f y (r • v) = r ^ 2 * leviForm2 f y v := by
  unfold leviForm2
  rw [smul_comm I r v]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem triple_form_real_smul {N n : ℕ} (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (y V : ComplexVec N) (r : ℝ) :
    C.tripleForm δ φ y (r • V) = r ^ 2 * C.tripleForm δ φ y V := by
  unfold MetricCone3.tripleForm
  rw [hermitian_form_real_smul, fubini_study_form_real_smul, levi_form_real_smul]
  ring

theorem continuous_sum_norm_sq7 {k : ℕ} : Continuous (fun v : ComplexVec k => normSq2 v) := by
  unfold normSq2; fun_prop

theorem continuous_block_min_gram2 {N k : ℕ} : Continuous (fun B : Fin k → ComplexVec N => blockMinGram B) := by
  unfold blockMinGram
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

theorem continuousOn_pair_frame_quantity (hGram13 : GramExistenceAndDeterminantChange) {N n : ℕ} (C : Cone N n) (δ : ℝ) (φ : ComplexVec N → ℝ)
    (hφ : isScaleInvariantSmooth φ) (S : Set (ℂ × ℂ)) (Y : ℂ → ℂ → ComplexVec N) (F : ℂ → ℂ → Fin (n + 1) → ComplexVec N)
    (hY : ContinuousOn (fun p : ℂ × ℂ => Y p.1 p.2) S) (hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) S)
    (hfr : ∀ p ∈ S, C.IsFrame2 (Y p.1 p.2) (F p.1 p.2)) :
    ContinuousOn (fun p : ℂ × ℂ => weightedLogGramPotential δ φ (Y p.1 p.2) (F p.1 p.2)) S := by
  intro p hp
  obtain ⟨hy, -, hli⟩ := hfr p hp
  have hy0 : Y p.1 p.2 ≠ 0 := hy.1
  have hg : blockMinGram (F p.1 p.2) ≠ 0 := ((((hGram13 N (n + 1)).1 (F p.1 p.2)).2.1).2 hli).ne'
  have hn : normSq2 (Y p.1 p.2) ≠ 0 := by
    intro h0
    apply hy0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i (Finset.mem_univ i)
    simpa using this
  have hφc : ContinuousAt φ (Y p.1 p.2) :=
    (hφ.1.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hy0)
  unfold weightedLogGramPotential
  have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => blockMinGram (F q.1 q.2)) S p :=
    continuous_block_min_gram2.continuousAt.comp_continuousWithinAt (hF p hp)
  have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => normSq2 (Y q.1 q.2)) S p :=
    continuous_sum_norm_sq7.continuousAt.comp_continuousWithinAt (hY p hp)
  have h3 : ContinuousWithinAt (fun q : ℂ × ℂ => φ (Y q.1 q.2)) S p :=
    ContinuousAt.comp_continuousWithinAt (g := φ) (f := fun q : ℂ × ℂ => Y q.1 q.2) hφc (hY p hp)
  exact (((h1.log hg).const_mul _).sub ((h2.log hn).const_mul _)).add h3

theorem continuous_hermitian_form {N : ℕ} :
    Continuous (fun p : (Fin N → Fin N → ℂ) × ComplexVec N => realQuadraticForm (Matrix.of p.1) p.2) := by
  unfold realQuadraticForm
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  fun_prop

theorem continuousOn_tripleForm_sphere (hNormalization3 : FormRepresentationInput) {N n : ℕ} (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (T : ℝ)
    (hφ : isScaleInvariantSmooth φ) (X : ℂ → ComplexVec N) B L (V : ℂ → ComplexVec N) (hX : C.IsBoundedDualFrame T X B L) (hV : isBoundedAnalyticDisk T V) :
    ContinuousOn (fun z => C.tripleForm δ φ (X z) (V z)) (sphere 0 1) := by
  obtain ⟨⟨H, hWeight22, hH⟩, -⟩ := hNormalization3 N n C δ φ hφ
  have hPeriod : ∀ z ∈ sphere (0 : ℂ) 1, X z ∈ C.periodPoints2 := fun z hz =>
    ((hX.1 z (sphere_subset_closedBall hz)).1).1
  have hCoordNondeg : ContinuousOn X (sphere 0 1) := hX.2.1.1.continuousOn.mono sphere_subset_closedBall
  have hVc : ContinuousOn V (sphere 0 1) := hV.1.continuousOn.mono sphere_subset_closedBall
  have hHX : ContinuousOn (fun z => H (X z)) (sphere 0 1) := hWeight22.comp hCoordNondeg hPeriod
  have hq : ContinuousOn (fun z => realQuadraticForm (Matrix.of (H (X z))) (V z)) (sphere 0 1) :=
    continuous_hermitian_form.comp_continuousOn (f := fun z => (H (X z), V z)) (hHX.prodMk hVc)
  refine hq.congr fun z hz => ?_
  exact ((hH (X z) (hPeriod z hz)).2 (V z))

theorem uniform_tripleForm_variation_bound (hNormalization3 : FormRepresentationInput) {N n : ℕ} (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (ρ T : ℝ)
    (hφ : isScaleInvariantSmooth φ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ > 0, ∀ (X : ℂ → ComplexVec N) B L (V : ℂ → ComplexVec N) Y, C.IsBoundedDualFrame T X B L → isBoundedAnalyticDisk T V →
      C.IsRegularFamily ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₀, ∀ z ∈ sphere (0 : ℂ) 1,
        C.tripleForm δ φ (Y t z) (deriv (fun t' => Y t' z) t) ≤ C.tripleForm δ φ (X z) (V z) + η := by
  obtain ⟨⟨H, hWeight22, hH⟩, -⟩ := hNormalization3 N n C δ φ hφ
  set T₁ : ℝ := max T 1 with hT₁
  have hOneLeT3 : 1 ≤ T₁ := le_max_right _ _
  have hT1Pos : 0 < T₁ := by linarith
  have hTLe7 : T ≤ T₁ := le_max_left _ _
  set c₀ : ℝ := 1 / (2 * ((N : ℝ) + 1) * T₁) with hc₀
  have hNPos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hc0Pos : 0 < c₀ := by positivity
  have hDoubleC : 2 * c₀ = 1 / (((N : ℝ) + 1) * T₁) := by rw [hc₀]; field_simp
  have hcZeroLe2 : c₀ ≤ T₁ := by
    have h1 : 1 / (((N : ℝ) + 1) * T₁) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
      nlinarith
    linarith
  set K : Set (ComplexVec N) := {y | (∀ j, MvPolynomial.eval y (C.eqn j) = 0) ∧ c₀ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * T₁} with hK
  have hKSub2 : K ⊆ C.periodPoints2 := fun y hy => ⟨fun h0 => by
      have := hy.2.1; rw [h0, norm_zero] at this; linarith, hy.1⟩
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have hRecoveryEq : K = (⋂ j, {y : ComplexVec N | MvPolynomial.eval y (C.eqn j) = 0}) ∩
          ({y | c₀ ≤ ‖y‖} ∩ {y | ‖y‖ ≤ 2 * T₁}) := by
        ext y; simp [hK]
      rw [hRecoveryEq]
      exact (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    · exact (Metric.isBounded_closedBall (x := (0 : ComplexVec N)) (r := 2 * T₁)).subset fun y hy => by
        simpa using hy.2.2
  set S := K ×ˢ closedBall (0 : ComplexVec N) (T₁ + 1) with hS
  have hSc : IsCompact S := hKc.prod (isCompact_closedBall _ _)
  have hGAux : ContinuousOn (fun p : ComplexVec N × ComplexVec N => realQuadraticForm (Matrix.of (H p.1)) p.2) S :=
    continuous_hermitian_form.comp_continuousOn (f := fun p : ComplexVec N × ComplexVec N => (H p.1, p.2))
      (((hWeight22.mono hKSub2).comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  obtain ⟨δ₀, hδ₀, hU⟩ :=
    Metric.uniformContinuousOn_iff.1 (hSc.uniformContinuousOn_of_continuous hGAux) η hη
  set K1 : ℝ := T₁ * (1 + ρ + ρ ^ 2) with hRw2
  set K0 : ℝ := T₁ * (1 + ρ) with hKZeroSpec2
  have hK1 : 0 < K1 := by positivity
  have hK0 : 0 < K0 := by positivity
  set m : ℝ := min δ₀ (min c₀ 1) with hMulLe
  have hm : 0 < m := lt_min hδ₀ (lt_min hc0Pos one_pos)
  have hmDelta : m ≤ δ₀ := min_le_left _ _
  have aut_preserves_and_inverse : m ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (ρ / 2) (m / (2 * (K1 + 4 * K0))), lt_min (by positivity) (by positivity), ?_⟩
  intro X B L V Y hX hV hY t ht z hz
  set s₀ := min (ρ / 2) (m / (2 * (K1 + 4 * K0))) with hs₀
  have hs0Le : s₀ ≤ ρ / 2 := min_le_left _ _
  have hs0Mul : s₀ * (2 * (K1 + 4 * K0)) ≤ m := by
    have := min_le_right (ρ / 2) (m / (2 * (K1 + 4 * K0)))
    rwa [le_div_iff₀ (by positivity)] at this
  have hsZeroPos : 0 < s₀ := lt_min (by positivity) (by positivity)
  have ht' : ‖t‖ < s₀ := by simpa using ht
  have htMemBall : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
  have hzClosed : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨hYAnalytic, W, R, hW, hR⟩ := hY
  have hXNe : ‖X z‖ ≤ T := hX.2.1.2.1 z hzClosed
  have hV8 : ‖V z‖ ≤ T := hV.2.1 z hzClosed
  have hNormLe12 : ‖W z‖ ≤ T := hW.2.1 z hzClosed
  have hXPeriod : X z ∈ C.periodPoints2 := (hX.1 z hzClosed).1.1
  have hYMem3 : Y t z ∈ C.periodPoints2 := (hYAnalytic t htMemBall z hzClosed).2
  have hNormLower3 : 2 * c₀ ≤ ‖X z‖ := by
    have h1 := (hX.1 z hzClosed).2 0 0
    simp only [ite_true, Fin.cons_zero] at h1
    have hL : ‖L z‖ ≤ T := hX.2.2.2.2.1 z hzClosed
    have hle : (1 : ℝ) ≤ N * (T₁ * ‖X z‖) := by
      have h2 : ‖L z 0 ⬝ᵥ X z‖ ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
        unfold dotProduct
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
      rw [h1, norm_one] at h2
      refine h2.trans ?_
      calc ∑ i, ‖L z 0 i‖ * ‖X z i‖ ≤ ∑ _i : Fin N, T₁ * ‖X z‖ := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ (norm_le_pi_norm _ i) (norm_nonneg _) hT1Pos.le
            exact ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans (hL.trans hTLe7)
        _ = N * (T₁ * ‖X z‖) := by simp
    rw [hDoubleC, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (X z)]
  have hMain : ∀ w ∈ ball (0 : ℂ) ρ, ‖Y w z - X z - w • V z‖ ≤ ‖w‖ ^ 2 * K0 := by
    intro w hw
    obtain ⟨hRAux5, hYNe, -⟩ := hR w hw
    have hFiltration : ‖R w z‖ ≤ T := hRAux5.2.1 z hzClosed
    have hRhoAux17 : ‖w‖ < ρ := by simpa using hw
    rw [hYNe z hzClosed]
    have heq : X z + w • V z + w ^ 2 • W z + w ^ 3 • R w z - X z - w • V z = w ^ 2 • W z + w ^ 3 • R w z := by
      abel
    rw [heq]
    calc ‖w ^ 2 • W z + w ^ 3 • R w z‖ ≤ ‖w‖ ^ 2 * T + ‖w‖ ^ 3 * T := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left hNormLe12 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left hFiltration (by positivity)
      _ ≤ ‖w‖ ^ 2 * K0 := by
          rw [hKZeroSpec2]
          have h0 : 0 ≤ ‖w‖ := norm_nonneg _
          have h3 : ‖w‖ ^ 3 * T ≤ ‖w‖ ^ 3 * T₁ := mul_le_mul_of_nonneg_left hTLe7 (by positivity)
          have h4 : ‖w‖ ^ 3 * T₁ ≤ ‖w‖ ^ 2 * (ρ * T₁) := by
            calc ‖w‖ ^ 3 * T₁ = ‖w‖ ^ 2 * (‖w‖ * T₁) := by ring
              _ ≤ ‖w‖ ^ 2 * (ρ * T₁) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRhoAux17.le hT1Pos.le) (by positivity)
          have h5 : ‖w‖ ^ 2 * T ≤ ‖w‖ ^ 2 * T₁ := mul_le_mul_of_nonneg_left hTLe7 (by positivity)
          nlinarith [pow_nonneg h0 2]
  have hBasicBound : ‖Y t z - X z‖ ≤ ‖t‖ * K1 := by
    have h1 := hMain t htMemBall
    have h2 : ‖t • V z‖ ≤ ‖t‖ * T₁ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hV8.trans hTLe7) (norm_nonneg _)
    have h3 : ‖Y t z - X z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * K0 := by
      have : Y t z - X z = (Y t z - X z - t • V z) + t • V z := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have htNorm : ‖t‖ ≤ ρ := by linarith
    refine h3.trans ?_
    rw [hRw2, hKZeroSpec2]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left htNorm (by positivity : (0 : ℝ) ≤ ‖t‖ * T₁ * (1 + ρ))]
  have hYBound7 : ∀ w ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ (fun w => Y w z) w := fun w hw =>
    ((hYAnalytic w hw z hzClosed).1.comp (f := fun w : ℂ => (w, z)) (analyticAt_id.prod analyticAt_const)).differentiableAt
  have hderiv : deriv (fun w => Y w z - X z - w • V z) t = deriv (fun w => Y w z) t - V z := by
    have := (((hYBound7 t htMemBall).hasDerivAt.sub_const (X z)).sub ((hasDerivAt_id t).smul_const (V z)))
    rw [one_smul] at this
    exact this.deriv
  have hDistLe5 : ‖deriv (fun w => Y w z) t - V z‖ ≤ s₀ * (4 * K0) := by
    rw [← hderiv]
    have hdiff : DifferentiableOn ℂ (fun w => Y w z - X z - w • V z) (ball 0 ρ) := fun w hw =>
      (((hYBound7 w hw).sub_const (X z)).sub (differentiableAt_id.smul_const (V z))).differentiableWithinAt
    have hsub : closedBall t s₀ ⊆ ball (0 : ℂ) ρ := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_insert' w t
      linarith [norm_sub_norm_le w t]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hsZeroPos (hdiff.diffContOnCl_ball hsub)
      (C := (2 * s₀) ^ 2 * K0) (fun w hw => by
        have hwb := hsub (sphere_subset_closedBall hw)
        refine (hMain w hwb).trans (mul_le_mul_of_nonneg_right ?_ hK0.le)
        rw [mem_sphere, dist_eq_norm] at hw
        have : ‖w‖ ≤ 2 * s₀ := by linarith [norm_le_insert' w t, norm_sub_norm_le w t]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2)
    refine hc.trans (le_of_eq ?_)
    field_simp
    ring
  have hK1Half : s₀ * K1 ≤ m / 2 := by nlinarith
  have hK0Half : s₀ * (4 * K0) ≤ m / 2 := by nlinarith
  have htK1 : ‖t‖ * K1 ≤ m / 2 := (mul_le_mul_of_nonneg_right ht'.le hK1.le).trans hK1Half
  have hMem17 : (Y t z, deriv (fun w => Y w z) t) ∈ S := by
    refine ⟨⟨hYMem3.2, ?_, ?_⟩, ?_⟩
    · have := norm_sub_norm_le (X z) (Y t z)
      rw [norm_sub_rev] at this
      linarith
    · have := norm_le_insert' (Y t z) (X z)
      linarith
    · rw [mem_closedBall, dist_zero_right]
      have := norm_le_insert' (deriv (fun w => Y w z) t) (V z)
      linarith
  have hMembership2 : (X z, V z) ∈ S := by
    refine ⟨⟨hXPeriod.2, ?_, ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [mem_closedBall, dist_zero_right]; linarith
  have hdist : dist (Y t z, deriv (fun w => Y w z) t) (X z, V z) < δ₀ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (by linarith) (by linarith)
  have hlt := hU _ hMem17 _ hMembership2 hdist
  rw [Real.dist_eq] at hlt
  rw [(hH (Y t z) hYMem3).2, (hH (X z) hXPeriod).2]
  linarith [le_abs_self (realQuadraticForm (Matrix.of (H (Y t z))) (deriv (fun w => Y w z) t) - realQuadraticForm (Matrix.of (H (X z))) (V z))]

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.WeightedDiscVariationBoundStep.UniformTripleFormVariation
