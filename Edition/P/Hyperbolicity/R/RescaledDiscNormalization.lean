/- Reading edition
Shows that a holomorphic disc in a set avoiding zero with initial projective derivative at
least 64M² can be rescaled to a disc of radius M with unit initial derivative and
derivative at most 16.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.RescaledDiscNormalization

private lemma norm_sq_smul5 {N : ℕ} (c : ℂ) (V : ComplexVec N) : normSq2 (c • V) = ‖c‖ ^ 2 * normSq2 V := by
  unfold normSq2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

private lemma projective_form_smul2 {N : ℕ} (y V : ComplexVec N) (c : ℂ) :
    projectiveMetricSq y (c • V) = ‖c‖ ^ 2 * projectiveMetricSq y V := by
  unfold projectiveMetricSq
  rw [norm_sq_smul5, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma norm_sq_pos5 {N : ℕ} {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by simpa using Function.ne_iff.mp hy
  unfold normSq2
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma continuous_on_projective_form {N : ℕ} {A : Set ℂ} {y V : ℂ → ComplexVec N} (hy : ContinuousOn y A)
    (hV : ContinuousOn V A) (h0 : ∀ z ∈ A, y z ≠ 0) :
    ContinuousOn (fun z => projectiveMetricSq (y z) (V z)) A := by
  have hn : ∀ {W : ℂ → ComplexVec N}, ContinuousOn W A → ContinuousOn (fun z => normSq2 (W z)) A := by
    intro W hW
    unfold normSq2
    exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hW).norm.pow 2
  have hd : ContinuousOn (fun z => star (y z) ⬝ᵥ V z) A := by
    unfold dotProduct
    exact continuousOn_finsetSum _ fun i _ =>
      (((continuous_apply i).comp_continuousOn hy).star).mul ((continuous_apply i).comp_continuousOn hV)
  unfold projectiveMetricSq
  refine ContinuousOn.div (((hn hy).mul (hn hV)).sub (hd.norm.pow 2)) ((hn hy).pow 2) ?_
  intro z hz
  exact pow_ne_zero _ (norm_sq_pos5 (h0 z hz)).ne'

theorem exists_normalized_rescaled_disc {N : ℕ} {S : Set (ComplexVec N)} (hS : 0 ∉ S) {X : ℂ → ComplexVec N}
    (hX : DifferentiableOn ℂ X (ball 0 1)) (hMapsTo18 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {M : ℝ} (hM : 0 < M)
    (hBoundLe13 : 64 * M ^ 2 ≤ projectiveMetricSq (X 0) (deriv X 0)) :
    ∃ g : ℂ → ComplexVec N, DifferentiableOn ℂ g (ball 0 M) ∧ (∀ z ∈ ball (0 : ℂ) M, g z ∈ S) ∧
      projectiveMetricSq (g 0) (deriv g 0) = 1 ∧ ∀ z ∈ ball (0 : ℂ) M, projectiveMetricSq (g z) (deriv g z) ≤ 16 := by
  classical
  obtain ⟨Y, hYDef⟩ : ∃ Y : ℂ → ComplexVec N, Y = fun z => X (z / 2) := ⟨_, rfl⟩
  have hHalf2 : ∀ z ∈ ball (0 : ℂ) 2, z / 2 ∈ ball (0 : ℂ) 1 := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_div] at hz ⊢
    rw [show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  have hYSpec18 : ∀ z ∈ ball (0 : ℂ) 2, Y z ∈ S := fun z hz => by rw [hYDef]; exact hMapsTo18 _ (hHalf2 z hz)
  have hYNonneg : ∀ z ∈ ball (0 : ℂ) 2, Y z ≠ 0 := fun z hz h => hS (h ▸ hYSpec18 z hz)
  have hYBound7 : ∀ z ∈ ball (0 : ℂ) 2, HasDerivAt Y ((1 / 2 : ℂ) • deriv X (z / 2)) z := by
    intro z hz
    have h1 : HasDerivAt X (deriv X (z / 2)) (z / 2) :=
      (hX.differentiableAt (isOpen_ball.mem_nhds (hHalf2 z hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id z).div_const (2 : ℂ)
    rw [hYDef]
    exact h1.scomp z h2
  have hYDiff : DifferentiableOn ℂ Y (ball 0 2) := fun z hz =>
    (hYBound7 z hz).differentiableAt.differentiableWithinAt
  have hDerivDiff : DifferentiableOn ℂ (deriv Y) (ball 0 2) := hYDiff.deriv isOpen_ball
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  set k : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) ^ 2 * projectiveMetricSq (Y z) (deriv Y z) with hDef18
  have hk : ContinuousOn k (closedBall 0 1) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact continuous_on_projective_form (hYDiff.continuousOn.mono hsub) (hDerivDiff.continuousOn.mono hsub)
      fun z hz => hYNonneg z (hsub hz)
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.2 zero_le_one) hk
  have hkReal : k 0 = (1 / 4) * projectiveMetricSq (X 0) (deriv X 0) := by
    have h := (hYBound7 0 (mem_ball_self (by norm_num))).deriv
    have hValPos11 : Y 0 = X 0 := by rw [hYDef]; simp
    simp only [hDef18]
    rw [h, projective_form_smul2, hValPos11, zero_div]
    norm_num
  set weights5 := k z₀ with hKEq6
  have hProdPos7 : 16 * M ^ 2 ≤ weights5 := by
    have : k 0 ≤ k z₀ := hmax (mem_closedBall_self zero_le_one)
    rw [hkReal] at this
    nlinarith
  have hScalePos7 : 0 < weights5 := by nlinarith
  have hNormZ : ‖z₀‖ ≤ 1 := by simpa using hz₀
  have hzInterior : ‖z₀‖ < 1 := by
    rcases hNormZ.lt_or_eq with h | h
    · exact h
    · exfalso
      have : weights5 = 0 := by simp [hKEq6, hDef18, h]
      linarith
  set a : ℝ := 1 - ‖z₀‖ ^ 2 with ha
  have haPos : 0 < a := by nlinarith [norm_nonneg z₀]
  have haAux6 : a ≤ 2 * (1 - ‖z₀‖) := by nlinarith [norm_nonneg z₀]
  set F₀ := projectiveMetricSq (Y z₀) (deriv Y z₀) with hF₀
  have hScaleEq16 : weights5 = a ^ 2 * F₀ := rfl
  set μ := Real.sqrt weights5 with hμ
  have hMuPos : 0 < μ := Real.sqrt_pos.2 hScalePos7
  have hMuSq : μ ^ 2 = weights5 := Real.sq_sqrt hScalePos7.le
  have hEstimate42 : 4 * M ≤ μ := Real.le_sqrt_of_sq_le (by nlinarith)
  set ρ : ℝ := a / μ with hρ
  have hRhoPos2 : 0 < ρ := div_pos haPos hMuPos
  have hRhoSq : ρ ^ 2 * weights5 = a ^ 2 := by
    rw [hρ, div_pow, hMuSq]; field_simp
  obtain ⟨g, hgDef⟩ : ∃ g : ℂ → ComplexVec N, g = fun w => Y (z₀ + (ρ : ℂ) * w) := ⟨_, rfl⟩
  have hPoint4 : ∀ w ∈ ball (0 : ℂ) M, ‖z₀ + (ρ : ℂ) * w‖ < 1 ∧ a / 4 ≤ 1 - ‖z₀ + (ρ : ℂ) * w‖ ^ 2 := by
    intro w hw
    have hw' : ‖w‖ < M := by simpa using hw
    have hRho2 : ‖(ρ : ℂ) * w‖ < a / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRhoPos2.le]
      have : ρ * ‖w‖ < ρ * (μ / 4) := mul_lt_mul_of_pos_left (by linarith) hRhoPos2
      calc ρ * ‖w‖ < ρ * (μ / 4) := this
        _ = a / 4 := by rw [hρ]; field_simp
    have hTriangle := norm_add_le z₀ ((ρ : ℂ) * w)
    set t := ‖z₀ + (ρ : ℂ) * w‖
    have hPos12 : 0 ≤ t := norm_nonneg _
    constructor
    · nlinarith
    · nlinarith
  have hgmem : ∀ w ∈ ball (0 : ℂ) M, z₀ + (ρ : ℂ) * w ∈ ball (0 : ℂ) 2 := by
    intro w hw
    have := (hPoint4 w hw).1
    simp only [mem_ball, dist_zero_right]
    linarith
  have hgd : ∀ w ∈ ball (0 : ℂ) M, HasDerivAt g ((ρ : ℂ) • deriv Y (z₀ + (ρ : ℂ) * w)) w := by
    intro w hw
    have h1 : HasDerivAt Y (deriv Y (z₀ + (ρ : ℂ) * w)) (z₀ + (ρ : ℂ) * w) :=
      (hYDiff.differentiableAt (isOpen_ball.mem_nhds (hgmem w hw))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => z₀ + (ρ : ℂ) * w) (ρ : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (ρ : ℂ)).const_add z₀
    rw [hgDef]
    exact h1.scomp w h2
  have hFormNonneg : ∀ w ∈ ball (0 : ℂ) M,
      projectiveMetricSq (g w) (deriv g w) = ρ ^ 2 * projectiveMetricSq (Y (z₀ + (ρ : ℂ) * w)) (deriv Y (z₀ + (ρ : ℂ) * w)) := by
    intro w hw
    rw [(hgd w hw).deriv, projective_form_smul2, Complex.norm_real, Real.norm_of_nonneg hRhoPos2.le, hgDef]
  have hZeroBall : (0 : ℂ) ∈ ball (0 : ℂ) M := mem_ball_self hM
  refine ⟨g, fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt,
    fun w hw => by rw [hgDef]; exact hYSpec18 _ (hgmem w hw), ?_, ?_⟩
  · rw [hFormNonneg 0 hZeroBall]
    simp only [mul_zero, add_zero]
    rw [← hF₀]
    have h3 : ρ ^ 2 * F₀ * weights5 = 1 * weights5 := by
      calc ρ ^ 2 * F₀ * weights5 = (ρ ^ 2 * weights5) * F₀ := by ring
        _ = a ^ 2 * F₀ := by rw [hRhoSq]
        _ = 1 * weights5 := by rw [hScaleEq16, one_mul]
    exact mul_right_cancel₀ hScalePos7.ne' h3
  · intro w hw
    rw [hFormNonneg w hw]
    obtain ⟨hLt, hza⟩ := hPoint4 w hw
    set z := z₀ + (ρ : ℂ) * w
    set F := projectiveMetricSq (Y z) (deriv Y z)
    have hkz : (1 - ‖z‖ ^ 2) ^ 2 * F ≤ weights5 := hmax (by simpa using hLt.le)
    have hb : a ^ 2 / 16 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
      have h4 : 0 ≤ a / 4 := by positivity
      have := pow_le_pow_left₀ h4 hza 2
      linarith [show (a / 4) ^ 2 = a ^ 2 / 16 by ring]
    rcases le_or_gt F 0 with hF | hF
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) hF]
    · have h1 : a ^ 2 * F ≤ 16 * weights5 := by
        have := mul_le_mul_of_nonneg_right hb hF.le
        linarith
      have h2 : ρ ^ 2 * F * weights5 ≤ 16 * weights5 := by
        calc ρ ^ 2 * F * weights5 = (ρ ^ 2 * weights5) * F := by ring
          _ = a ^ 2 * F := by rw [hRhoSq]
          _ ≤ 16 * weights5 := h1
      exact le_of_mul_le_mul_right (by linarith) hScalePos7

end ArithmeticCore.Hyperbolic2.RescaledDiscNormalization
