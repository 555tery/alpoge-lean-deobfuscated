/- Reading edition
Establishes a uniform positive lower bound for disc norms and bounds the metric expression
along small variations on the unit circle up to arbitrary positive error.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.U.UniformTripleFormVariation

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.WeightedDiscVariationBoundStep

namespace ArithmeticCore.Hyperbolic2.Log2.ComplexBranchEstimates.WeightedDiscVariationBoundStep.DiscVariationEstimates

variable {N n : ℕ}

private theorem norm_dotProduct_le {m : ℕ} (u v : Fin m → ℂ) : ‖u ⬝ᵥ v‖ ≤ m * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  calc ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = m * (‖u‖ * ‖v‖) := by simp

theorem exists_uniform_disc_norm_lower_bound (C : Pair N n) (T : ℝ) :
    ∃ r₀ > 0, ∀ (X : ℂ → ComplexVec N) c L, C.isBoundedDiskWithDualFrame T X c L → ∀ z ∈ closedBall (0 : ℂ) 1, r₀ ≤ ‖X z‖ := by
  set T₁ : ℝ := max T 1 with hT₁
  have hT1Pos : 0 < T₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set e : ComplexVec N → ComplexVec C.P := fun y a => MvPolynomial.eval y (C.euler a) with he
  have hec : Continuous e := continuous_pi fun a => MvPolynomial.continuous_eval _
  have he0 : e 0 = 0 := by
    funext a
    show MvPolynomial.eval 0 (C.euler a) = 0
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact (C.degrees.2.2 a).coeff_eq_zero (by simp)
  set A : ℝ := (C.P : ℝ) * T₁ + 1 with hA
  have hNonneg : 0 < A := by positivity
  obtain ⟨r₀, hr₀, hr⟩ := Metric.continuousAt_iff.1 (hec.continuousAt (x := 0)) (1 / A) (by positivity)
  refine ⟨r₀, hr₀, fun X c L hX z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  have hEvalOne : ‖e (X z)‖ < 1 / A := by
    have := hr (x := X z) (by rw [dist_zero_right]; exact hlt)
    rwa [he0, dist_zero_right] at this
  have h1 := (hX.1 z hz).2 0 0
  simp only [ite_true] at h1
  have hWitness : C.valueFrame (X z) (c z) 0 = e (X z) := by simp [Pair.valueFrame, he]
  rw [hWitness] at h1
  have hL : ‖L z 0‖ ≤ T₁ := ((norm_le_pi_norm (L z) 0).trans (hX.2.2.2.2.1 z hz)).trans (le_max_left _ _)
  have h2 := norm_dotProduct_le (L z 0) (e (X z))
  rw [h1, norm_one] at h2
  have h3 : (C.P : ℝ) * (‖L z 0‖ * ‖e (X z)‖) ≤ C.P * (T₁ * (1 / A)) := by
    gcongr
  have h4 : (C.P : ℝ) * (T₁ * (1 / A)) < 1 := by
    have : (C.P : ℝ) * (T₁ * (1 / A)) = (C.P * T₁) / A := by ring
    rw [this, div_lt_one hNonneg, hA]; linarith
  linarith

theorem continuousOn_pair_frame_quantity (hGram13 : GramExistenceAndDeterminantChange) (C : Pair N n) (δ : ℝ) (φ : ComplexVec N → ℝ)
    (hφ : isScaleInvariantSmooth φ) (S : Set (ℂ × ℂ)) (Y : ℂ → ℂ → ComplexVec N) (c : ℂ → Fin n → ComplexVec C.R)
    (hY : ContinuousOn (fun p : ℂ × ℂ => Y p.1 p.2) S) (hc : ContinuousOn (fun p : ℂ × ℂ => c p.2) S)
    (hb : ∀ p ∈ S, C.IsPolyBasis (Y p.1 p.2) (c p.2)) :
    ContinuousOn (fun p : ℂ × ℂ => C.weightedLogGramPotential δ φ (Y p.1 p.2) (c p.2)) S := by
  have hVal2 : Continuous (fun q : ComplexVec N × (Fin n → ComplexVec C.R) => C.valueFrame q.1 q.2) := by
    refine continuous_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simp only [Pair.valueFrame, Fin.cons_zero]
      exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
    · show Continuous fun q : ComplexVec N × (Fin n → ComplexVec C.R) => evalFieldCombination C.value q.1 (q.2 j)
      unfold evalFieldCombination
      refine continuous_pi fun l => continuous_finsetSum _ fun i _ => ?_
      have h := MvPolynomial.continuous_eval (C.value i l)
      fun_prop
  intro p hp
  obtain ⟨hy, hli⟩ := hb p hp
  have hy0 : Y p.1 p.2 ≠ 0 := hy.1
  have hg : blockMinGram (C.valueFrame (Y p.1 p.2) (c p.2)) ≠ 0 := ((((hGram13 C.P (n + 1)).1 _).2.1).2 hli).ne'
  have hn : normSq2 (Y p.1 p.2) ≠ 0 := by
    intro h0
    apply hy0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i (Finset.mem_univ i)
    simpa using this
  have hφc : ContinuousAt φ (Y p.1 p.2) :=
    (hφ.1.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hy0)
  unfold Pair.weightedLogGramPotential
  have hCont4 : ContinuousOn (fun q : ℂ × ℂ => C.valueFrame (Y q.1 q.2) (c q.2)) S :=
    hVal2.comp_continuousOn (f := fun q : ℂ × ℂ => (Y q.1 q.2, c q.2)) (hY.prodMk hc)
  have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => blockMinGram (C.valueFrame (Y q.1 q.2) (c q.2))) S p :=
    ((UniformTripleFormVariation.continuous_block_min_gram2 (N := C.P) (k := n + 1)).comp_continuousOn hCont4) p hp
  have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => normSq2 (Y q.1 q.2)) S p :=
    UniformTripleFormVariation.continuous_sum_norm_sq7.continuousAt.comp_continuousWithinAt (hY p hp)
  have h3 : ContinuousWithinAt (fun q : ℂ × ℂ => φ (Y q.1 q.2)) S p :=
    ContinuousAt.comp_continuousWithinAt (g := φ) (f := fun q : ℂ × ℂ => Y q.1 q.2) hφc (hY p hp)
  exact (((h1.log hg).const_mul _).sub ((h2.log hn).const_mul _)).add h3

theorem continuousOn_tripleForm_sphere (hNormalization3 : FormRepresentationInput) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (T : ℝ)
    (hφ : isScaleInvariantSmooth φ) (X : ℂ → ComplexVec N) c L (V : ℂ → ComplexVec N) (hX : C.isBoundedDiskWithDualFrame T X c L) (hV : isBoundedAnalyticDisk T V) :
    ContinuousOn (fun z => C.tripleForm δ φ (X z) (V z)) (sphere 0 1) := by
  obtain ⟨⟨H, hWeight22, hH⟩, -⟩ := hNormalization3 N n C δ φ hφ
  have hPeriod : ∀ z ∈ sphere (0 : ℂ) 1, X z ∈ C.periodPoints2 := fun z hz => (hX.1 z (sphere_subset_closedBall hz)).1
  have hCoordNondeg : ContinuousOn X (sphere 0 1) := hX.2.1.1.continuousOn.mono sphere_subset_closedBall
  have hVc : ContinuousOn V (sphere 0 1) := hV.1.continuousOn.mono sphere_subset_closedBall
  have hHX : ContinuousOn (fun z => H (X z)) (sphere 0 1) := hWeight22.comp hCoordNondeg hPeriod
  have hq : ContinuousOn (fun z => realQuadraticForm (Matrix.of (H (X z))) (V z)) (sphere 0 1) :=
    UniformTripleFormVariation.continuous_hermitian_form.comp_continuousOn (f := fun z => (H (X z), V z)) (hHX.prodMk hVc)
  refine hq.congr fun z hz => ?_
  exact (hH (X z) (hPeriod z hz)).2 (V z)

theorem uniform_tripleForm_variation_bound (hNormalization3 : FormRepresentationInput) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (ρ T : ℝ)
    (hφ : isScaleInvariantSmooth φ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ > 0, ∀ (X : ℂ → ComplexVec N) c L (V : ℂ → ComplexVec N) Y, C.isBoundedDiskWithDualFrame T X c L → isBoundedAnalyticDisk T V →
      C.IsRegularFamily ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₀, ∀ z ∈ sphere (0 : ℂ) 1,
        C.tripleForm δ φ (Y t z) (deriv (fun t' => Y t' z) t) ≤ C.tripleForm δ φ (X z) (V z) + η := by
  obtain ⟨⟨H, hWeight22, hH⟩, -⟩ := hNormalization3 N n C δ φ hφ
  set T₁ : ℝ := max T 1 with hT₁
  have hOneLeT3 : 1 ≤ T₁ := le_max_right _ _
  have hT1Pos : 0 < T₁ := by linarith
  have hTLe7 : T ≤ T₁ := le_max_left _ _
  obtain ⟨r₀, hrZeroPos, hr₀⟩ := exists_uniform_disc_norm_lower_bound C.toPair T
  set c₀ : ℝ := min (r₀ / 2) T₁ with hc₀
  have hc0Pos : 0 < c₀ := lt_min (by positivity) hT1Pos
  have hcZeroLe2 : c₀ ≤ T₁ := min_le_right _ _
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
    UniformTripleFormVariation.continuous_hermitian_form.comp_continuousOn (f := fun p : ComplexVec N × ComplexVec N => (H p.1, p.2))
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
  intro X c L V Y hX hV hY t ht z hz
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
  have hXPeriod : X z ∈ C.periodPoints2 := (hX.1 z hzClosed).1
  have hYMem3 : Y t z ∈ C.periodPoints2 := (hYAnalytic t htMemBall z hzClosed).2
  have hNormLower3 : 2 * c₀ ≤ ‖X z‖ := by
    have := hr₀ X c L hX z hzClosed
    have : 2 * c₀ ≤ r₀ := by rw [hc₀]; linarith [min_le_left (r₀ / 2) T₁]
    linarith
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


end ArithmeticCore.Hyperbolic2.Log2.ComplexBranchEstimates.WeightedDiscVariationBoundStep.DiscVariationEstimates
