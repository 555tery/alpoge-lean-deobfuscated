/- Reading edition
Uses derivatives of analytic cone parametrizations to construct frames along admissible
disc variations on a uniform parameter neighborhood, with the central frame fixed.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.WeightedDiscVariationBoundStep.AnalyticFramesForDiscVariations

open ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private def dotProductMap (l : ComplexVec N) : ComplexVec N →L[ℂ] ℂ := ∑ i, l i • ContinuousLinearMap.proj i

private lemma dotProductMap_apply (l w : ComplexVec N) : dotProductMap l w = l ⬝ᵥ w := by
  simp [dotProductMap, dotProduct]

private lemma has_fderiv_at_mv_polynomial_eval (P : MvPolynomial (Fin N) ℂ) (y : ComplexVec N) :
    HasFDerivAt (fun x : ComplexVec N => MvPolynomial.eval x P) (dotProductMap (evalGradient P y)) y := by
  induction P using MvPolynomial.induction_on generalizing y with
  | C a =>
    have : dotProductMap (evalGradient (MvPolynomial.C a) y) = 0 := by
      ext w; simp [dotProductMap_apply, evalGradient, dotProduct]
    simpa [this] using hasFDerivAt_const a y
  | add p q hp hq =>
    convert (hp y).add (hq y) using 1
    · funext x; simp
    · ext w; simp [dotProductMap_apply, evalGradient, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : HasFDerivAt (fun x : ComplexVec N => x i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y :=
      hasFDerivAt_apply i y
    convert (hp y).mul h2 using 1
    · funext x; simp
    · ext w
      simp [dotProductMap_apply, evalGradient, dotProduct, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring

private lemma deriv_mem_tangent_of_maps_to_cone {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (C : Cone N n)
    {f : G → ComplexVec N} {f' : G →L[ℂ] ComplexVec N} {w : G} (hf : HasFDerivAt f f' w)
    (hEventuallyMem8 : ∀ᶠ w' in 𝓝 w, f w' ∈ C.periodPoints2) (e : G) : C.IsTangent2 (f w) (f' e) := by
  intro j
  have h1 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j))
      ((dotProductMap (evalGradient (C.eqn j) (f w))).comp f') w := (has_fderiv_at_mv_polynomial_eval _ _).comp w hf
  have h0 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j)) (0 : G →L[ℂ] ℂ) w := by
    apply (hasFDerivAt_const (0 : ℂ) w).congr_of_eventuallyEq
    filter_upwards [hEventuallyMem8] with w' hw' using hw'.2 j
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h0)
  simpa [dotProductMap_apply] using this

private lemma dot_deriv_eq_of_eventually_affine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : G → ComplexVec N} {f' : G →L[ℂ] ComplexVec N} {w : G} (hf : HasFDerivAt f f' w) (l : ComplexVec N)
    (μ : G →L[ℂ] ℂ) (k : ℂ) (h : ∀ᶠ w' in 𝓝 w, l ⬝ᵥ f w' = μ w' + k) (e : G) : l ⬝ᵥ f' e = μ e := by
  have h1 : HasFDerivAt (fun w' => l ⬝ᵥ f w') ((dotProductMap l).comp f') w := by
    convert (dotProductMap l).hasFDerivAt.comp w hf using 1
    funext w'; simp [dotProductMap_apply]
  have h2 : HasFDerivAt (fun w' => l ⬝ᵥ f w') μ w :=
    (μ.hasFDerivAt.add_const k).congr_of_eventuallyEq h
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h2)
  simpa [dotProductMap_apply] using this

private lemma is_frame_smul_of_ne_zero (idempotence3 : ConeGeometry3) (C : Cone N n) {p : ComplexVec N} {D : Fin (n + 1) → ComplexVec N}
    (h : C.IsFrame2 p D) {c : ℂ} (hc : c ≠ 0) : C.IsFrame2 (c • p) (c • D) := by
  obtain ⟨hp, htan, hli⟩ := h
  have hs := ((idempotence3 N n C).2.2 p hp).1 c hc
  refine ⟨hs.1, fun a => ?_, ?_⟩
  · intro j
    have := hs.2 (D a) (htan a) j
    simp [dotProduct_smul, this]
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg b
    have := hli (fun b => g b * c) (by simpa [mul_smul] using hg) b
    exact (mul_eq_zero.mp this).resolve_right hc

private lemma norm_dot_product_le_dim_mul_norm_mul_norm3 (l w : ComplexVec N) : ‖l ⬝ᵥ w‖ ≤ N * ‖l‖ * ‖w‖ := by
  calc ‖l ⬝ᵥ w‖ ≤ ∑ i, ‖l i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖l‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm l i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = N * ‖l‖ * ‖w‖ := by simp [mul_assoc]

private lemma analytic_at_dot_product {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {f g : G → ComplexVec N}
    {x : G} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun p => f p ⬝ᵥ g p) x := by
  have e : (fun p => f p ⬝ᵥ g p) = ∑ i : Fin N, fun p => f p i * g p i := by
    funext p; simp [dotProduct]
  rw [e]
  refine Finset.analyticAt_sum (𝕜 := ℂ) _ fun i _ => ?_
  have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt
  exact ((hp _).comp hf).mul ((hp _).comp hg)

private def prependZero : ComplexVec n →L[ℂ] ComplexVec (n + 1) :=
  ContinuousLinearMap.pi fun a => Fin.cases (motive := fun _ => ComplexVec n →L[ℂ] ℂ) 0
    (fun j => ContinuousLinearMap.proj j) a

private lemma prependZero_apply_zero (w : ComplexVec n) : prependZero w 0 = 0 := by simp [prependZero]

private lemma prependZero_apply_succ (w : ComplexVec n) (j : Fin n) : prependZero w j.succ = w j := by simp [prependZero]

private lemma norm_prependZero_le (w : ComplexVec n) : ‖prependZero w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun a => ?_
  cases a using Fin.cases with
  | zero => simp [prependZero_apply_zero]
  | succ j => rw [prependZero_apply_succ]; exact norm_le_pi_norm w j

private lemma hasFDerivAt_last_argument_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : ComplexVec N × (Fin (n + 1) → ComplexVec N) × ComplexVec (n + 1) → ComplexVec N} {y : ComplexVec N} {L : Fin (n + 1) → ComplexVec N}
    (ι : G →L[ℂ] ComplexVec (n + 1)) {w : G} (hE : DifferentiableAt ℂ E (y, L, ι w)) :
    HasFDerivAt (fun w' => E (y, L, ι w'))
      ((fderiv ℂ E (y, L, ι w)).comp ((0 : G →L[ℂ] ComplexVec N).prod ((0 : G →L[ℂ] (Fin (n + 1) → ComplexVec N)).prod ι)))
      w :=
  hE.hasFDerivAt.comp w (HasFDerivAt.prodMk (hasFDerivAt_const y w)
    (HasFDerivAt.prodMk (hasFDerivAt_const L w) ι.hasFDerivAt))

private lemma isFrame_of_parametrization_deriv (C : Cone N n) {radius22 : ℝ}
    {E : ComplexVec N × (Fin (n + 1) → ComplexVec N) × ComplexVec (n + 1) → ComplexVec N} {y : ComplexVec N} {L : Fin (n + 1) → ComplexVec N}
    (hE : ∀ v ∈ closedBall (0 : ComplexVec (n + 1)) radius22, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.periodPoints2 ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a)
    {v : ComplexVec (n + 1)} (hWitness : v ∈ ball (0 : ComplexVec (n + 1)) radius22) :
    C.IsFrame2 (E (y, L, v)) (fun a => fderiv ℂ E (y, L, v) (0, 0, Pi.single a 1)) := by
  have hd := hasFDerivAt_last_argument_comp (G := ComplexVec (n + 1)) (ContinuousLinearMap.id ℂ _)
    (hE v (ball_subset_closedBall hWitness)).1.differentiableAt
  have hApproxDist : ∀ᶠ v' in 𝓝 v, v' ∈ closedBall (0 : ComplexVec (n + 1)) radius22 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hWitness) ball_subset_closedBall
  have hDual : ∀ a b, L a ⬝ᵥ fderiv ℂ E (y, L, v) (0, 0, Pi.single b 1) = if a = b then 1 else 0 := by
    intro a b
    have := dot_deriv_eq_of_eventually_affine hd (L a) (ContinuousLinearMap.proj a) (L a ⬝ᵥ y)
      (hApproxDist.mono fun v' hv' => by
        have := (hE v' hv').2.2 a
        rw [dotProduct_sub] at this
        simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply]
        linear_combination this) (Pi.single b 1)
    simpa [Pi.single_apply] using this
  refine ⟨(hE v (ball_subset_closedBall hWitness)).2.1, fun a => ?_, ?_⟩
  · have := deriv_mem_tangent_of_maps_to_cone C hd (hApproxDist.mono fun v' hv' => (hE v' hv').2.1) (Pi.single a 1)
    simpa using this
  · rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := congrArg (dotProductMap (L a)) hg
    simpa [map_sum, dotProductMap_apply, hDual] using this

theorem exists_analytic_frame_for_variation (idempotence3 : ConeGeometry3) (gaussRay : AdmissibleCondition2) (C : Cone N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ∀ (X : ℂ → ComplexVec N) B L (V : ℂ → ComplexVec N) Y, C.IsBoundedDualFrame T X B L → isBoundedAnalyticDisk T V →
      C.IsRegularFamily ρ T X V Y → ∃ F : ℂ → ℂ → Fin (n + 1) → ComplexVec N, ∀ t ∈ ball (0 : ℂ) ρ₁,
        (∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) ∧
          C.IsFrame2 (Y t z) (F t z)) ∧ F t 0 = F 0 0 := by
  obtain ⟨radius22, hCoe, E, hE⟩ := gaussRay N n C (T + N * T + 1)
  set K : ℝ := (N + 1) * (|T| + 1) * ((|T| + 1) * (1 + ρ + ρ ^ 2)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min ρ (min (1 / (2 * K)) (radius22 / (4 * K))), by positivity, min_le_left _ _, ?_⟩
  intro X B L V Y hX hV hY
  set ρ₁ := min ρ (min (1 / (2 * K)) (radius22 / (4 * K))) with hRho6
  have hRhoOneSign : 0 < ρ₁ := by positivity
  have hsub : ball (0 : ℂ) ρ₁ ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  obtain ⟨hfr, hBAux2, hBb, hLUpper⟩ := hX
  obtain ⟨hYAnalytic, W, R, hW, hR⟩ := hY
  have hT : 0 ≤ T := le_trans (norm_nonneg _) (hV.2.1 0 (mem_closedBall_self zero_le_one))
  have hTBound : (0 : ℝ) ≤ N * T := mul_nonneg (Nat.cast_nonneg _) hT
  have hDual : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, L z a ⬝ᵥ X z = if a = 0 then 1 else 0 := by
    intro z hz a
    simpa using (hfr z hz).2 a 0
  have haAux2 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, ‖L z a‖ ≤ T := fun z hz a =>
    le_trans (norm_le_pi_norm (L z) a) (hLUpper.2.1 z hz)
  have hNormLower3 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ N * T * ‖X z‖ := by
    intro z hz
    have h1 := norm_dot_product_le_dim_mul_norm_mul_norm3 (L z 0) (X z)
    rw [hDual z hz 0] at h1
    simp only [↓reduceIte, norm_one] at h1
    calc (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := h1
      _ ≤ N * T * ‖X z‖ := by gcongr; exact haAux2 z hz 0
  have hRecover : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, L z, 0) = X z ∧ ∀ v ∈ closedBall (0 : ComplexVec (n + 1)) radius22,
      AnalyticAt ℂ E (X z, L z, v) ∧ E (X z, L z, v) ∈ C.periodPoints2 ∧ ∀ a, L z a ⬝ᵥ (E (X z, L z, v) - X z) = v a := by
    intro z hz
    have hXNe : ‖X z‖ ≤ T := hBAux2.2.1 z hz
    refine hE (X z) (Fin.cons (X z) (B z)) (L z) (hfr z hz).1 (by linarith)
      (by nlinarith [norm_nonneg (X z), hNormLower3 z hz]) ?_ (by linarith [hLUpper.2.1 z hz]) (hfr z hz).2
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => ?_
    cases a using Fin.cases with
    | zero => simp only [Fin.cons_zero]; linarith
    | succ j =>
      simp only [Fin.cons_succ]
      linarith [norm_le_pi_norm (B z) j, hBb.2.1 z hz]
  have hYX : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Y t z - X z‖ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ := by simpa using ht
    rw [(hR t ht).2.1 z hz]
    have e1 : ‖t • V z‖ ≤ ‖t‖ * T := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hV.2.1 z hz) (norm_nonneg _)
    have e2 : ‖t ^ 2 • W z‖ ≤ ‖t‖ ^ 2 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left (hW.2.1 z hz) (by positivity)
    have e3 : ‖t ^ 3 • R t z‖ ≤ ‖t‖ ^ 3 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left ((hR t ht).1.2.1 z hz) (by positivity)
    have e : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by abel
    rw [e]
    have h0 := norm_nonneg t
    have h1 : ‖t‖ ^ 2 ≤ ‖t‖ * ρ := by nlinarith
    have hsq : ‖t‖ ^ 2 ≤ ρ ^ 2 := by nlinarith
    have h2 : ‖t‖ ^ 3 ≤ ‖t‖ * ρ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsq h0]
    calc _ ≤ ‖t • V z‖ + ‖t ^ 2 • W z‖ + ‖t ^ 3 • R t z‖ := norm_add₃_le
      _ ≤ ‖t‖ * T + ‖t‖ ^ 2 * T + ‖t‖ ^ 3 * T := by linarith
      _ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hT, mul_le_mul_of_nonneg_right h2 hT]
  obtain ⟨c, hc⟩ : ∃ c : ℂ → ℂ → ℂ, ∀ t z, c t z = L z 0 ⬝ᵥ Y t z := ⟨_, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℂ → ComplexVec n, ∀ t z j, u t z j = L z j.succ ⬝ᵥ Y t z / c t z :=
    ⟨fun t z j => L z j.succ ⬝ᵥ Y t z / c t z, fun _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ → Fin (n + 1) → ComplexVec N, ∀ t z,
      F t z = c t z • fun a => fderiv ℂ E (X z, L z, prependZero (u t z)) (0, 0, Pi.single a 1) :=
    ⟨_, fun _ _ => rfl⟩
  have hYBound2 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      c t z ≠ 0 ∧ prependZero (u t z) ∈ ball (0 : ComplexVec (n + 1)) radius22 := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ₁ := by simpa using ht
    have h1 : ‖t‖ < 1 / (2 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : ‖t‖ < radius22 / (4 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1 h2
    have hLocal : ∀ a, ‖L z a ⬝ᵥ (Y t z - X z)‖ ≤ K * ‖t‖ := by
      intro a
      have hq : 0 ≤ 1 + ρ + ρ ^ 2 := by positivity
      have key : (N : ℝ) * T * T ≤ (N + 1) * (T + 1) * (T + 1) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hT, sq_nonneg T]
      calc _ ≤ N * ‖L z a‖ * ‖Y t z - X z‖ := norm_dot_product_le_dim_mul_norm_mul_norm3 _ _
        _ ≤ N * T * (‖t‖ * (T * (1 + ρ + ρ ^ 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (haAux2 z hz a) (Nat.cast_nonneg _)) (hYX t (hsub ht) z hz)
            (norm_nonneg _) hTBound
        _ = ‖t‖ * (1 + ρ + ρ ^ 2) * (N * T * T) := by ring
        _ ≤ ‖t‖ * (1 + ρ + ρ ^ 2) * ((N + 1) * (T + 1) * (T + 1)) := by gcongr
        _ = K * ‖t‖ := by rw [hK, abs_of_nonneg hT]; ring
    have hExpFactor : c t z - 1 = L z 0 ⬝ᵥ (Y t z - X z) := by
      rw [hc, dotProduct_sub, hDual z hz 0]; simp
    have hComparison5 : (1 : ℝ) / 2 ≤ ‖c t z‖ := by
      have h3 := hLocal 0
      rw [← hExpFactor] at h3
      have h4 := norm_sub_norm_le (1 : ℂ) (c t z)
      rw [norm_sub_rev, norm_one] at h4
      linarith
    have hcNeZero : c t z ≠ 0 := by
      intro h; rw [h, norm_zero] at hComparison5; linarith
    refine ⟨hcNeZero, ?_⟩
    have hUpperBound7 : ‖u t z‖ ≤ 2 * K * ‖t‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      have hj : L z j.succ ⬝ᵥ Y t z = L z j.succ ⬝ᵥ (Y t z - X z) := by
        rw [dotProduct_sub, hDual z hz j.succ]; simp [Fin.succ_ne_zero]
      rw [hu, norm_div, div_le_iff₀ (by linarith), hj]
      nlinarith [hLocal j.succ, mul_le_mul_of_nonneg_left hComparison5 (by positivity : (0 : ℝ) ≤ 2 * K * ‖t‖)]
    rw [mem_ball_zero_iff]
    linarith [norm_prependZero_le (u t z)]
  have hYBound : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2 • E (X p.2, L p.2, prependZero (u p.1 p.2))) (t, z) ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) := by
    intro t ht z hz
    obtain ⟨hcNeZero, hWitness⟩ := hYBound2 t ht z hz
    have hYAux3 : AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) := (hYAnalytic t (hsub ht) z hz).1
    have hAAux6 : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2) (t, z) := (hLUpper.1 z hz).comp analyticAt_snd
    have hXRange : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (t, z) := (hBAux2.1 z hz).comp analyticAt_snd
    have hL3 : ∀ a, AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2 a) (t, z) := fun a =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ComplexVec N) a).analyticAt _).comp hAAux6
    have hMemA : AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2) (t, z) := by
      simp only [hc]; exact analytic_at_dot_product (hL3 0) hYAux3
    have hUAux : AnalyticAt ℂ (fun p : ℂ × ℂ => u p.1 p.2) (t, z) := by
      have e : (fun p : ℂ × ℂ => u p.1 p.2) = fun p j => L p.2 j.succ ⬝ᵥ Y p.1 p.2 / c p.1 p.2 := by
        funext p j; exact hu _ _ _
      rw [e]
      exact AnalyticAt.pi fun j => (analytic_at_dot_product (hL3 j.succ) hYAux3).div hMemA hcNeZero
    have hProduct : AnalyticAt ℂ (fun p : ℂ × ℂ => (X p.2, L p.2, prependZero (u p.1 p.2))) (t, z) :=
      hXRange.prod (hAAux6.prod ((prependZero.analyticAt _).comp hUAux))
    have hEA : AnalyticAt ℂ E (X z, L z, prependZero (u t z)) := ((hRecover z hz).2 _ (ball_subset_closedBall hWitness)).1
    have hExpandEq : AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, L p.2, prependZero (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq hEA hProduct rfl
    have hDerivAux2 : AnalyticAt ℂ (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, prependZero (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq hEA.fderiv hProduct rfl
    refine ⟨hMemA.smul hExpandEq, ?_⟩
    have hD : ∀ a, AnalyticAt ℂ
        (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, prependZero (u p.1 p.2)) (0, 0, Pi.single a 1)) (t, z) :=
      fun a => ((ContinuousLinearMap.apply ℂ (ComplexVec N)
        (((0 : ComplexVec N), (0 : Fin (n + 1) → ComplexVec N), (Pi.single a 1 : ComplexVec (n + 1))))).analyticAt _).comp
          hDerivAux2
    have e : (fun p : ℂ × ℂ => F p.1 p.2) = fun p => c p.1 p.2 •
        fun a => fderiv ℂ E (X p.2, L p.2, prependZero (u p.1 p.2)) (0, 0, Pi.single a 1) := by
      funext p; exact hF _ _
    rw [e]
    exact hMemA.smul (AnalyticAt.pi hD)
  have auxiliaryBlockCompatibility : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ ball (0 : ℂ) ρ₁,
      Y t z = c t z • E (X z, L z, prependZero (u t z)) := by
    intro z hz
    have hXPeriod : X z ∈ C.periodPoints2 := (hfr z hz).1.1
    have hMemBall : ∀ w ∈ ball (0 : ComplexVec n) radius22, prependZero w ∈ closedBall (0 : ComplexVec (n + 1)) radius22 := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      rw [mem_closedBall_zero_iff]
      exact (norm_prependZero_le w).trans hw.le
    set χ : ComplexVec n → ComplexVec N := fun w => E (X z, L z, prependZero w) with hχ
    have hCompAnalytic : ∀ w ∈ ball (0 : ComplexVec n) radius22, ∀ a,
        L z a ⬝ᵥ χ w = prependZero w a + (if a = 0 then 1 else 0) := by
      intro w hw a
      have := ((hRecover z hz).2 _ (hMemBall w hw)).2.2 a
      rw [dotProduct_sub, hDual z hz a] at this
      show L z a ⬝ᵥ E (X z, L z, prependZero w) = _
      linear_combination this
    have hChiDeriv : ∀ w ∈ ball (0 : ComplexVec n) radius22, HasFDerivAt χ ((fderiv ℂ E (X z, L z, prependZero w)).comp
        ((0 : ComplexVec n →L[ℂ] ComplexVec N).prod ((0 : ComplexVec n →L[ℂ] (Fin (n + 1) → ComplexVec N)).prod prependZero))) w :=
      fun w hw => hasFDerivAt_last_argument_comp prependZero ((hRecover z hz).2 _ (hMemBall w hw)).1.differentiableAt
    have hChiAnalytic : AnalyticAt ℂ χ 0 := by
      have h0 := ((hRecover z hz).2 (prependZero 0) (hMemBall 0 (mem_ball_self hCoe))).1
      exact AnalyticAt.comp_of_eq h0 (analyticAt_const.prod (analyticAt_const.prod (prependZero.analyticAt 0))) rfl
    have hChiNeZero : χ 0 = X z := by
      show E (X z, L z, prependZero 0) = X z
      rw [map_zero]; exact (hRecover z hz).1
    have hEventually14 : ∀ᶠ w in 𝓝 (0 : ComplexVec n), C.IsFrame2 (χ w) (chartFrame2 χ w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hCoe)] with w hw
      have hEventuallyMem8 : ∀ᶠ w' in 𝓝 w, χ w' ∈ C.periodPoints2 := by
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using ((hRecover z hz).2 _ (hMemBall w' hw')).2.1
      have hPeriodAux2 : χ w ∈ C.periodPoints2 := hEventuallyMem8.self_of_nhds
      have hfd := hChiDeriv w hw
      have hWeightEq : ∀ e a, L z a ⬝ᵥ fderiv ℂ χ w e = prependZero e a := by
        intro e a
        rw [hfd.fderiv]
        refine dot_deriv_eq_of_eventually_affine hfd (L z a) ((ContinuousLinearMap.proj a).comp prependZero)
          (if a = 0 then 1 else 0) ?_ e
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
        rw [hCompAnalytic w' hw' a]; rfl
      refine ⟨hPeriodAux2, fun b => ?_, ?_⟩
      · cases b using Fin.cases with
        | zero =>
          obtain ⟨V', hV'⟩ := ((idempotence3 N n C).2.2 _ hPeriodAux2).2.1
          simpa [chartFrame2] using hV'.2.1 0
        | succ j =>
          simp only [chartFrame2, Fin.cons_succ]
          rw [hfd.fderiv]
          exact deriv_mem_tangent_of_maps_to_cone C hfd hEventuallyMem8 (restrictToVar j)
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have key : ∀ a, g 0 * (prependZero w a + if a = 0 then 1 else 0) +
            ∑ j : Fin n, g j.succ * prependZero (restrictToVar j) a = 0 := by
          intro a
          have := congrArg (dotProductMap (L z a)) hg
          rw [map_sum, Fin.sum_univ_succ] at this
          simpa [dotProductMap_apply, chartFrame2, hCompAnalytic w hw a, hWeightEq] using this
        have hg0 : g 0 = 0 := by simpa [prependZero_apply_zero] using key 0
        intro b
        cases b using Fin.cases with
        | zero => exact hg0
        | succ k =>
          have := key k.succ
          simpa [prependZero_apply_succ, hg0, restrictToVar, Pi.single_apply, Fin.succ_ne_zero] using this
    have hcov := ((idempotence3 N n C).2.2 (X z) hXPeriod).2.2.2.2 χ 0 hChiAnalytic hChiNeZero hEventually14 (ball (0 : ComplexVec n) radius22)
      (isOpen_ball.mem_nhds (mem_ball_self hCoe))
    have hAnalyticY : ∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ (fun t => Y t z) t := fun t ht =>
      AnalyticAt.comp_of_eq (hYAnalytic t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl
    have hYNonneg : Y 0 z = X z := by simpa using (hR 0 (mem_ball_self hρ)).2.1 z hz
    have htend : Tendsto (fun t => Y t z) (𝓝 0) (𝓝[C.periodPoints2] (X z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (hAnalyticY 0 (mem_ball_self hρ)).continuousAt
        rwa [ContinuousAt, hYNonneg] at this
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with t ht using (hYAnalytic t ht z hz).2
    have hRealization : (fun t => Y t z) =ᶠ[𝓝 0] fun t => c t z • E (X z, L z, prependZero (u t z)) := by
      filter_upwards [htend.eventually hcov, isOpen_ball.mem_nhds (mem_ball_self hρ)] with t hw ht
      obtain ⟨w, hw, c', hYNe⟩ := hw
      have hc' : c t z = c' := by
        rw [hc, hYNe, dotProduct_smul, hCompAnalytic w hw 0, prependZero_apply_zero]; simp
      have hcPrime : c' ≠ 0 := by
        rintro rfl
        have := (hYAnalytic t ht z hz).2.1
        rw [hYNe, zero_smul] at this
        exact this rfl
      have hu' : u t z = w := by
        funext j
        rw [hu, hc', hYNe, dotProduct_smul, hCompAnalytic w hw j.succ, prependZero_apply_succ]
        simp only [Fin.succ_ne_zero, ↓reduceIte, add_zero, smul_eq_mul]
        field_simp
      show Y t z = c t z • E (X z, L z, prependZero (u t z))
      rw [hu', hc', hYNe]
    intro t ht
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun t ht => hAnalyticY t (hsub ht))
      (fun t ht => AnalyticAt.comp_of_eq (hYBound t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl)
      (convex_ball 0 ρ₁).isPreconnected (mem_ball_self hRhoOneSign) hRealization ht
  have hYConst3 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = Y 0 0 := fun t ht =>
    ((hR t (hsub ht)).2.2.1).trans ((hR 0 (mem_ball_self hρ)).2.2.1).symm
  refine ⟨F, fun t ht => ⟨fun z hz => ⟨(hYBound t ht z hz).2, ?_⟩, ?_⟩⟩
  · obtain ⟨hcNeZero, hWitness⟩ := hYBound2 t ht z hz
    rw [hF, auxiliaryBlockCompatibility z hz t ht]
    exact is_frame_smul_of_ne_zero idempotence3 C (isFrame_of_parametrization_deriv C (hRecover z hz).2 hWitness) hcNeZero
  · have hc0 : c t 0 = c 0 0 := by rw [hc, hc, hYConst3 t ht]
    have hu0 : u t 0 = u 0 0 := by funext j; rw [hu, hu, hYConst3 t ht, hc0]
    rw [hF, hF, hc0, hu0]

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.WeightedDiscVariationBoundStep.AnalyticFramesForDiscVariations
