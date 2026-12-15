/- Reading edition
Combines a weighted degree lower bound with the existence of nearby integer levels
satisfying a step estimate to construct stage representatives.
-/

import P.ExplicitBounds.B.BlockGramDistanceEstimates
import P.ExplicitBounds.W.WeightedRepresentationEstimates
import P.ExplicitBounds.L.LocalDegreeEstimateAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace PrimeFrame
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeFrame K dep τ)

theorem weighted_mass_sub_error_le_degree (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (N : ℕ)
    (s t : SignedDigitExpansion dep → ℝ≥0) (y : A.M.F) (hN : 0 < N) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hy : K.representsWeights a.frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.levelLambdaDivPow 50) 10 (K.Q ^ 10)) :
    N * (K.weightedMass a.offset7 (G.wt dep s t) - 3 * K.levelLambdaDivPow 9 * K.lambdaScale * K.J) ≤
      d.D y := by
  have hTrace4 := a.auxiliary_structure_of_components N s t y hN hst hy
  have hRep3 : Symmetrization.NearFixedOfApprox K.level a.frame y (N * K.levelLambdaDivPow 50) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    simpa using hy.to_frame_control h
  have htop := a.top y _ (hy.1.to_test_filtration h le_rfl)
    (mul_nonneg N.cast_nonneg (h.scaled_lambda_pos 50).le) hRep3
  unfold LocalDegreeBounds.adjustedFiltrationDegree at htop
  have hFrame17 := (ScaleParameters.frame_conditions_of_size_bounds (Z' := a.frame) h 1 a.hCoordFamily (fun α => (a.size α).2)
    (card_indexTypes_le_pow h hs).2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.hundred_mul_q_pow_le_nat (show 10 < 59 by norm_num)
    omega
  have hGramBound6 := (abs_le.1 (hy.distance_gram_and_norm_bounds h hFrame17 hy le_rfl le_rfl hc).2.2.1).2
  have hgd := (gramNorm_and_sum_scaledWt_le h hs N s t hst).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hIndexJ := h.j_pos
  have hLamLowerBound := h.one_le_lambda
  have hP : 0 ≤ (N : ℝ) * K.J * K.lambdaScale := by positivity
  have hRelation15 : K.Q * K.levelLambdaDivPow 10 = K.levelLambdaDivPow 9 := h.q_mul_scaled_lambda_succ 9
  have hDiv2 := h.q_pow_mul_scaled_lambda (a := 11) (i := 39) (j := 50) rfl
  have hKappaFiftyLe : K.levelLambdaDivPow 50 ≤ K.lambdaScale := h.scaled_lambda_antitone (Nat.zero_le 50) |>.trans_eq
    K.scaled_lambda_zero
  have hKappaNineTen := h.hundred_mul_scaled_lambda_le (show 9 < 10 by norm_num)
  have hKappaNineThirtyNine := h.hundred_mul_scaled_lambda_le (show 9 < 39 by norm_num)
  have hKappaNineForty := h.hundred_mul_scaled_lambda_le (show 9 < 40 by norm_num)
  have hKappaTenSpec := h.scaled_lambda_pos 10
  have hKappaFortySpec := h.scaled_lambda_pos 40
  have a1 : K.levelLambdaDivPow 10 * K.J * norm2 y.center2 ≤
      9 / 10 * K.levelLambdaDivPow 9 * (N * K.J * K.lambdaScale) +
        K.levelLambdaDivPow 10 * (N * K.J * K.lambdaScale) :=
    calc K.levelLambdaDivPow 10 * K.J * norm2 y.center2
        ≤ K.levelLambdaDivPow 10 * K.J * (N * (9 / 10 * K.Q * K.lambdaScale) + N * K.lambdaScale) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left hKappaFiftyLe (N.cast_nonneg (α := ℝ))]
      _ = 9 / 10 * (K.Q * K.levelLambdaDivPow 10) * (N * K.J * K.lambdaScale) +
          K.levelLambdaDivPow 10 * (N * K.J * K.lambdaScale) := by ring
      _ = _ := by rw [hRelation15]
  have a2 : (K.Q : ℝ) ^ 11 * K.lambdaScale * K.J * (N * K.levelLambdaDivPow 50) =
      K.levelLambdaDivPow 39 * (N * K.J * K.lambdaScale) := by
    rw [← hDiv2]; ring
  have a3 : K.levelLambdaDivPow 40 * K.J ≤ K.levelLambdaDivPow 40 * (N * K.J * K.lambdaScale) :=
    mul_le_mul_of_nonneg_left (by nlinarith [one_le_mul_of_one_le_of_one_le hN1 hLamLowerBound]) hKappaFortySpec.le
  nlinarith [mul_le_mul_of_nonneg_right hKappaNineTen hP, mul_le_mul_of_nonneg_right hKappaNineThirtyNine hP,
    mul_le_mul_of_nonneg_right hKappaNineForty hP, mul_nonneg (h.scaled_lambda_pos 9).le hP]

theorem exists_nearby_integer_step (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ)
    (w : IsPlaneNorm dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ)
    (hx : K.representsWeights a.frame w x (K.levelLambdaDivPow 60) 100 1) (hn : norm2 x.center2 ≤ K.Q * K.lambdaScale)
    (hD : LocalDegreeBounds.adjustedFiltrationDegree d a.q a.Λ x ≤ 2 * K.levelLambdaDivPow 9 * K.lambdaScale * K.J) :
    ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.levelLambdaDivPow 4 ∧
      -(K.levelLambdaDivPow 4 * K.J) ≤ LocalDegreeBounds.adjustedDegree3 d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hCompAux, hComp⟩ :=
    Symmetrization.symmetrization_laws_hold coupling_laws_hold height_prime_laws_hold TowerApproximation2.general_approximation_statements
  obtain ⟨hMain, hL2, hLower, hKeyTerm⟩ := h.ceil_scaled_lambda_four_bounds
  set L : ℕ := ⌈K.levelLambdaDivPow 4⌉₊
  obtain ⟨hfin, hxAux, hxSpec⟩ := hx.1
  obtain ⟨hrf, hrAux, hrSpec, hrn, -, c, hc1, hcBound, hEstimate⟩ :=
    LocalDegreeBounds.local_degree_estimates.interval_removal_bounds A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.volume3 hfin hxAux hLower
  set r := UnitIntervalModel.combined_hypotheses ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr : K.boundedFiltration 2 r :=
    ⟨hrf, hrAux.mono (by omega), by push_cast at hxSpec ⊢; linarith [h.degree_budget_pos]⟩
  have hRep3 : Symmetrization.NearFixedOfApprox K.level a.frame r (K.levelLambdaDivPow 60) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine hCompAux K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (UnitIntervalModel.admissible_fold _ _) (UnitIntervalModel.lipschitz_fold _ _) (hx.to_frame_control h)) le_rfl ?_ ?_
    · push_cast; linarith [h.pi_lower_bounds.1]
    · push_cast; nlinarith [h.mu_nonneg, h.one_le_q_pow_real 10]
  have htop := a.top r _ (hr.to_test_filtration h
    (le_trans (by norm_num) (h.Q_lower_bound.trans (Nat.le_self_pow (by norm_num) _))))
    (h.scaled_lambda_pos 60).le hRep3
  have hIndexJ := h.j_pos
  have hLamLowerBound := h.one_le_lambda
  have hP : 0 ≤ K.lambdaScale * K.J := by positivity
  have hRelation15 : K.Q * K.levelLambdaDivPow 10 = K.levelLambdaDivPow 9 := h.q_mul_scaled_lambda_succ 9
  have hKappaSum := h.q_pow_mul_scaled_lambda (a := 11) (i := 49) (j := 60) rfl
  have hKappaFourProduct : K.levelLambdaDivPow 4 * K.levelLambdaDivPow 4 = K.levelLambdaDivPow 8 * K.lambdaScale :=
    K.scaled_lambda_mul 4 4
  have t1 : K.levelLambdaDivPow 10 * K.J * norm2 r.center2 ≤ K.levelLambdaDivPow 9 * (K.lambdaScale * K.J) :=
    calc K.levelLambdaDivPow 10 * K.J * norm2 r.center2 ≤ K.levelLambdaDivPow 10 * K.J * (K.Q * K.lambdaScale) := by
          gcongr
          · exact mul_nonneg (h.scaled_lambda_pos 10).le hIndexJ.le
          · exact hrn.trans hn
      _ = K.levelLambdaDivPow 9 * (K.lambdaScale * K.J) := by rw [← hRelation15]; ring
  have t2 : (K.Q : ℝ) ^ 11 * K.lambdaScale * K.J * K.levelLambdaDivPow 60 =
      K.levelLambdaDivPow 49 * (K.lambdaScale * K.J) := by
    rw [← hKappaSum]; ring
  have hKappaFortyMulJLe : K.levelLambdaDivPow 40 * K.J ≤ K.levelLambdaDivPow 40 * (K.lambdaScale * K.J) := by
    nlinarith [mul_le_mul_of_nonneg_left hLamLowerBound (mul_nonneg (h.scaled_lambda_pos 40).le hIndexJ.le)]
  have hKappaFortyNineMulLe := mul_le_mul_of_nonneg_right (h.hundred_mul_scaled_lambda_le (show 9 < 49 by norm_num)) hP
  have hKappaFortyMulLe := mul_le_mul_of_nonneg_right (h.hundred_mul_scaled_lambda_le (show 9 < 40 by norm_num)) hP
  have hKappaNineMulLe := mul_le_mul_of_nonneg_right (h.hundred_mul_scaled_lambda_le (show 8 < 9 by norm_num)) hP
  refine ⟨c, ?_, ?_, ?_⟩
  · have : (⌊b⌋ : ℝ) + 1 ≤ c := by exact_mod_cast hc1
    linarith [Int.lt_floor_add_one b]
  · have : (c : ℝ) ≤ ⌊b⌋ + L := by exact_mod_cast hcBound
    linarith [Int.floor_le b]
  · by_contra hlt
    push Not at hlt
    have hLPos : (0 : ℝ) < L := by exact_mod_cast hLower
    have h1 : (L : ℝ) * LocalDegreeBounds.adjustedDegree3 d a.q a.Λ (x.step c) ≤ -(K.levelLambdaDivPow 8 * (K.lambdaScale
        * K.J)) :=
      calc (L : ℝ) * LocalDegreeBounds.adjustedDegree3 d a.q a.Λ (x.step c) ≤ L * -(K.levelLambdaDivPow 4 * K.J) :=
          by gcongr
        _ ≤ K.levelLambdaDivPow 4 * -(K.levelLambdaDivPow 4 * K.J) :=
          mul_le_mul_of_nonpos_right hMain (by nlinarith [h.scaled_lambda_pos 4])
        _ = -(K.levelLambdaDivPow 4 * K.levelLambdaDivPow 4 * K.J) := by ring
        _ = _ := by rw [hKappaFourProduct]; ring
    unfold LocalDegreeBounds.adjustedFiltrationDegree at htop hD hEstimate
    linarith [mul_pos (h.scaled_lambda_pos 9) (mul_pos h.lambda_pos hIndexJ)]

private theorem exists_finite_basic_with_degree_bounds (h : K.ScaleHypotheses2) (hs : DepthWeightBounds K dep τ)
    (s t : SignedDigitExpansion dep → ℝ≥0) :
    ∃ y : A.M.F, A.isFiniteBasic y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.smallFiltration y ∧
      K.representsWeights a.frame (G.wt dep s t) y (K.levelLambdaDivPow 60) 100 1 ∧
      d.D y ≤ K.weightedMass a.offset7 (G.wt dep s t) + K.levelLambdaDivPow 60 * K.lambdaScale * K.J ∧
      norm2 y.center2 ≤ K.Q * K.lambdaScale ∧
      LocalDegreeBounds.adjustedFiltrationDegree d a.q a.Λ y ≤ 2 * K.levelLambdaDivPow 9 * K.lambdaScale * K.J) := by
  have hK := h.numerical_bounds
  by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
  swap
  · exact ⟨0, (ScaleParameters.bounded_zero2 hK).1, fun h' => absurd h' hst⟩
  have hw := gramNorm_and_sum_scaledWt_le hK hs 1 s t hst
  have hWeightSumLe : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have := hK.hundred_mul_q_pow_le_real (show 1 < 28 by norm_num)
    rw [pow_one] at this
    linarith [hw.2, hK.qpow_pos]
  have hcard := (card_indexTypes_le_pow hK hs).2.2
  obtain ⟨y, hyFrame, hy, hD⟩ := h.weightedMass_scale_spec a.frame a.offset7 (G.wt dep s t)
    (fun α => ⟨(a.size α).1, coupling_laws_hold.2.1 a.frame a.offset7 0 a.hCoordFamily α⟩) hcard hWeightSumLe
  have hFrame17 := (ScaleParameters.frame_conditions_of_size_bounds (Z' := a.frame) hK 1 a.hCoordFamily (fun α => (a.size α).2)
    hcard).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := hK.hundred_mul_q_pow_le_nat (show 0 < 59 by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hGramBound6 := (abs_le.1 (hy.distance_gram_and_norm_bounds hK hFrame17 hy (by norm_num) (by norm_num) hc).2.2.1).2
  have hgd : TowerApproximation2.coefficientDistance K.level (G.wt dep s t) 0 ≤ 9 / 10 * K.Q * K.lambdaScale :=
      by simpa using hw.1
  have hy' : K.representsWeights a.frame (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.levelLambdaDivPow 50) 10
      (K.Q ^ 10) := by
    simpa using hy.mono hK (hK.scaled_lambda_antitone (show 50 ≤ 60 by norm_num)) (by norm_num)
      (hK.one_le_q_pow_nat 10)
  have hTrace4 := a.auxiliary_structure_of_components 1 s t y one_pos hst hy'
  simp only [Nat.cast_one, one_mul] at hTrace4
  have hKappaSixtyLe : K.levelLambdaDivPow 60 ≤ K.lambdaScale :=
    (hK.scaled_lambda_antitone (Nat.zero_le 60)).trans_eq K.scaled_lambda_zero
  have hRatio4 : K.levelLambdaDivPow 60 * K.lambdaScale * K.J ≤ K.levelLambdaDivPow 9 * K.lambdaScale * K.J := by
    gcongr
    · exact hK.j_pos.le
    · exact hK.lambda_pos.le
    · exact hK.scaled_lambda_antitone (by norm_num)
  refine ⟨y, hy.1.1, fun _ => ⟨hyFrame, hy, hD, ?_, ?_⟩⟩
  · nlinarith [hK.hundred_le_q_real, hK.lambda_pos]
  · unfold LocalDegreeBounds.adjustedFiltrationDegree
    linarith

theorem nonempty_stage_representatives (h : K.ScaleHypotheses2) (hs : DepthWeightBounds K dep τ) : Nonempty a.StageRepresentatives := by
  choose x hxf hxr using a.exists_finite_basic_with_degree_bounds h hs
  have hl : ∀ s t (b : ℝ), ∃ l : ℤ, b * K.levelScale ≤ l ∧
      l ≤ b * K.levelScale + 2 * K.levelLambdaDivPow 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.levelLambdaDivPow 4 * K.J) ≤ LocalDegreeBounds.adjustedDegree3 d a.q a.Λ ((x s
          t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hy, -, hn, hD⟩ := hxr s t hst
      obtain ⟨l, hl⟩ := a.exists_nearby_integer_step h.numerical_bounds hs _ _ (b * K.levelScale) hy hn hD
      exact ⟨l, hl.1, hl.2.1, fun _ => hl.2.2⟩
    · refine ⟨⌈b * K.levelScale⌉, Int.le_ceil _, ?_, fun h' => absurd h' hst⟩
      linarith [Int.ceil_lt_add_one (b * K.levelScale),
        h.numerical_bounds.one_le_scaled_lambda (show 4 ≤ 60 by norm_num)]
  choose level hLower6 hUpper11 hSpec22 using hl
  exact ⟨⟨x, level, hxf, hxr, fun s t b => ⟨hLower6 s t b, hUpper11 s t b⟩, hSpec22⟩⟩

end PrimeFrame

end ArithBounds.InfiniteDepthScaling
