/- Reading edition
Uses an elementary square-root bound from a quadratic estimate to verify
weight-compatibility of the lifted point constructed from a chain realization and binary
weight vector.
-/

import P.ExplicitBounds.B.BlockGramDistanceEstimates
import P.ExplicitBounds.W.WeightedRepresentationEstimates
import P.ExplicitBounds.L.LocalDegreeEstimateAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem sqrt_two_mul_le_of_quad_bound {a b m c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hc : 2 * c ≤ 2 * m * a ^ 2 + m ^ 2 * b ^ 2) : √(2 * c) ≤ m * (2 * a + b) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (sub_nonneg.2 hm)]

namespace PrimeStepConditions
variable {R : ChainFrame K dep τ} {q : Nat.Primes} {m : ℕ}

theorem liftedPoint_weight_compat (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (hg : PrimeStepConditions R q m)
    (ω : ι → ℝ≥0) (hω : ∀ l, ω l = τ l ∨ ω l = 0) (hc : R.hasSmallPairing q ω) :
    supportsWeight K q (R.scaledBasePoint q m) R.eventual_base_mem ω (R.weightedPoint q m ω) := by
  intro x hx
  have hAuxBound := (ScaleParameters.frame_conditions_of_size_bounds h (Z' :=
      R.eventual_base_mem) 1 R.approxUniform (fun α => (scaleAt_mem_sizes_and_ge_base h _).2)
    (card_indexTypes_le_pow h hs).2.2).2.1
  have hWeightLeOne : ∀ β : SignedDigitExpansion dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.SignedDigitExpansion.slot β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.SignedDigitExpansion.slot β) with e | e <;> simp [e, hs.tauLeOne]⟩
  have hQPowSumLe : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.hundred_mul_q_pow_le_nat (show 23 < 59 by norm_num)
    have := h.one_le_q_pow_nat 10
    have : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [h.Q_lower_bound]) (by norm_num)
    have : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    linarith
  have hDoubleQPowLe : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.hundred_mul_q_pow_le_nat (show 10 < 59 by norm_num)
    omega
  have hWeightEstimate := ((R.extRepresents ω).distance_gram_and_norm_bounds h hAuxBound (hx.shift_nsmul h (K.Q ^ 13))
      (by norm_num) le_rfl hQPowSumLe).1
  have hxx := (hx.distance_gram_and_norm_bounds h hAuxBound hx le_rfl le_rfl hDoubleQPowLe).2.2.1
  have hOmegaEstimate := gramDist_targetWeight_scaledWt_le h hs ω hω
  have hwt := (gramNorm_and_sum_scaledWt_le h hs 1 0 _ hWeightLeOne).1
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have hParamBound := h.j_pos
  have hParamAux := h.one_le_lambda
  have hL := h.chain_spacing_pos
  have hQl {i : ℕ} (hi : 0 < i) : 100 * K.lambdaScale ≤ (K.Q : ℝ) ^ i * K.lambdaScale := by
    have := h.hundred_mul_q_pow_le_real hi
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hHeightErrorLe (i : ℕ) : K.levelLambdaDivPow i ≤ K.lambdaScale :=
    (h.scaled_lambda_antitone (Nat.zero_le i)).trans_eq K.scaled_lambda_zero
  have hQPowMulHeightError : ((K.Q ^ 13 : ℕ) : ℝ) * K.levelLambdaDivPow 50 = K.levelLambdaDivPow 37 := by
    rw [Nat.cast_pow]; exact h.q_pow_mul_scaled_lambda rfl
  have hScaleProductEq : K.chainSpacing * ((K.Q : ℝ) ^ 2 * K.lambdaScale) = K.levelLambdaDivPow 11 * K.J := by
    simp only [ScaleParameters.chainSpacing, ScaleParameters.scaled_lambda_eq_div_pow]; field_simp
  have hHundredScaleLeTen : 100 * K.levelLambdaDivPow 11 ≤ K.levelLambdaDivPow 10 := h.hundred_mul_scaled_lambda_le (by norm_num)
  have hHeightErrorEleven := h.scaled_lambda_pos 11
  have ha : norm2 x.center2 ≤ K.Q * K.lambdaScale := by
    linarith [(abs_le.1 hxx).2, hHeightErrorLe 50, pow_one (K.Q : ℝ) ▸ hQl one_pos]
  have hδ : dist (R.Θ ω).center2 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.center2) ≤ (K.Q : ℝ) ^ 2 * K.lambdaScale := by
    rw [← Filtration2.truncation_smul]
    refine (Filtration2.dist_truncation_le (show AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 hWeightEstimate).2, hHeightErrorLe 60, hHeightErrorLe 37, hQl two_pos]
  have ht : norm2 (R.Θ ω).center2 ≤ (K.Q : ℝ) ^ 13 * norm2 x.center2 + (K.Q : ℝ) ^ 2 * K.lambdaScale := by
    have h₁ : norm2 (R.Θ ω).center2 ≤ dist (R.Θ ω).center2 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.center2) +
        norm2 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.center2) := dist_triangle _ _ _
    rw [MetricCone.normOf_smul, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ
    linarith
  have hLogQPos : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have hMLogQLeScale : (m : ℝ) * Real.log (q : ℕ) ≤ K.chainSpacing :=
    hg.hi.trans (sub_le_self _ h.scaleWidthBound.1)
  have hQPowMulEqJ : (K.Q : ℝ) ^ 13 * K.chainSpacing = K.J := h.q_pow_mul_chain_spacing
  have hErrorMulJLe : K.levelLambdaDivPow 11 * K.J ≤ K.levelLambdaDivPow 10 * K.J :=
    mul_le_mul_of_nonneg_right (by linarith) hParamBound.le
  constructor
  ·
    have hd : dist (R.weightedPoint q m ω) (R.scaledBasePoint q m) ≤ m * norm2 (R.Θ ω).center2 := by
      unfold ChainFrame.weightedPoint ChainFrame.scaledBasePoint
      rw [MetricCone.smul_box]
      refine ((A.pl q).center_properties _ _).1.trans_eq ?_
      rw [← FiltrationCentering.centered_box_centered, dist_comm, MetricCone.dist_self_box, Filtration2.truncation_smul,
          MetricCone.normOf_smul,
        NNReal.coe_natCast]
    calc Real.log (q : ℕ) * dist (R.weightedPoint q m ω) (R.scaledBasePoint q m)
        ≤ m * Real.log (q : ℕ) * norm2 (R.Θ ω).center2 := by
          rw [mul_comm (m : ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd hLogQPos.le
      _ ≤ K.chainSpacing * ((K.Q : ℝ) ^ 13 * norm2 x.center2 + (K.Q : ℝ) ^ 2 * K.lambdaScale) :=
          mul_le_mul hMLogQLeScale ht (normOf_nonneg _) hL.le
      _ = K.J * norm2 x.center2 + K.levelLambdaDivPow 11 * K.J := by rw [mul_add, hScaleProductEq, ← hQPowMulEqJ]; ring
      _ ≤ K.J * (norm2 x.center2 + K.levelLambdaDivPow 10) := by linarith
  ·
    intro v
    have hCenteredVNonneg := normOf_nonneg v.center2
    unfold ChainFrame.weightedPoint ChainFrame.scaledBasePoint
    rw [MetricCone.smul_box]
    have g1 := LocalDegreeBounds.local_degree_estimates.upperRay A q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [Filtration2.truncation_smul, MetricCone.inner_smul_right2, NNReal.coe_natCast] at g1
    have g2 := LocalDegreeBounds.local_degree_estimates.busemannGramGap A d q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0)
        R.leftRepresents.1.1
      (R.extRepresents ω).1.1 R.leftRepresents.1.2.1 (R.extRepresents ω).1.2.1 (h.one_le_q_pow_nat 24)
    push_cast at g2
    have hcol : A.mapVector q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1 / (K.Q : ℝ) ^ 30) ^ 2 := by
      refine hc.trans (h.trace.2.trans_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd : 2 * LocalDegreeBounds.busemannGramGap q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (norm2 (R.Θ ω).center2 / (K.Q : ℝ) ^ 12) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m : ℝ) * norm2 (R.Θ ω).center2 ^ 2 / (2 * (K.Q : ℝ) ^ 24))) (Nat.cast_nonneg (α := ℝ) m)
      have e : 2 * ((m : ℝ) * ((1 / (K.Q : ℝ) ^ 30) ^ 2 +
          m * norm2 (R.Θ ω).center2 ^ 2 / (2 * (K.Q : ℝ) ^ 24))) =
          2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (norm2 (R.Θ ω).center2 / (K.Q : ℝ) ^ 12) ^ 2 := by
        field_simp
      linarith
    have hCenteredThetaNonneg := normOf_nonneg (R.Θ ω).center2
    have hsq := sqrt_two_mul_le_of_quad_bound (by positivity) (by positivity) hm1 hcd
    have hb : 2 * (1 / (K.Q : ℝ) ^ 30) + norm2 (R.Θ ω).center2 / (K.Q : ℝ) ^ 12 ≤
        3 * ((K.Q : ℝ) ^ 2 * K.lambdaScale) := by
      have hInvQPowLeOne : 1 / (K.Q : ℝ) ^ 30 ≤ 1 := (div_le_one (h.q_pow_pos 30)).2 (h.one_le_q_pow_real 30)
      have h12 : norm2 (R.Θ ω).center2 / (K.Q : ℝ) ^ 12 ≤ 2 * ((K.Q : ℝ) ^ 2 * K.lambdaScale) := by
        rw [div_le_iff₀ (h.q_pow_pos 12)]
        have := mul_le_mul_of_nonneg_left ha (h.q_pow_pos 13).le
        have := mul_le_mul_of_nonneg_right (h.q_pow_mono (show 2 ≤ 14 by norm_num))
          (show 0 ≤ K.lambdaScale by linarith)
        linarith
      linarith [hQl two_pos]
    have hLogMulNormSqrtLe :
        Real.log (q : ℕ) * (norm2 v.center2 * √(2 * LocalDegreeBounds.busemannGramGap q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0)
            • R.y₀))) ≤
          3 * (norm2 v.center2 * (K.levelLambdaDivPow 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg hLogQPos.le hCenteredVNonneg)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hMLogQLeScale hb (by positivity) hL.le) hCenteredVNonneg
      rw [← hScaleProductEq]
      linarith
    have hip := MetricCone.inner_sub_le_norm_mul_dist v.center2 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.center2) (R.Θ ω).center2
    rw [MetricCone.inner_smul_right2, NNReal.coe_natCast, dist_comm] at hip
    have hMulIp := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul hMLogQLeScale (mul_le_mul_of_nonneg_left hδ hCenteredVNonneg) (mul_nonneg hCenteredVNonneg dist_nonneg)
      hL.le).trans_eq (show _ = norm2 v.center2 * (K.levelLambdaDivPow 11 * K.J) by rw [← hScaleProductEq]; ring)
    have hN : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 := by
      have e : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
        h.q_pow_mul_div_q_pow _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.q_pow_pos 13).le
      have h₂ := mul_le_mul_of_nonneg_left hMLogQLeScale (h.q_pow_pos 13).le
      rw [mul_sub] at h₁
      rw [abs_le]; constructor <;> linarith
    have hε : K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.lambdaScale) ≤ K.levelLambdaDivPow 11 * K.J := by
      calc _ = K.levelLambdaDivPow 46 * K.J := by rw [ScaleParameters.scaled_lambda_eq_div_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.scaled_lambda_antitone (by norm_num)) hParamBound.le
    have hNegNormMulErrorLe : -(norm2 v.center2 * (K.levelLambdaDivPow 11 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * pairing2 v.center2 x.center2 := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J / (K.Q : ℝ) ^ 47 * (norm2 v.center2 * (K.Q * K.lambdaScale)) :=
            mul_le_mul hN ((MetricCone.abs_inner_le_norm_mul_norm _ _).trans (mul_le_mul_of_nonneg_left ha hCenteredVNonneg))
              (abs_nonneg _) (by positivity)
        _ = norm2 v.center2 * (K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.lambdaScale)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε hCenteredVNonneg
    have hNormJMulLe := mul_le_mul_of_nonneg_left hHundredScaleLeTen (mul_nonneg hCenteredVNonneg hParamBound.le)
    have hLogMulLe := mul_le_mul_of_nonneg_left g1 hLogQPos.le
    have hNormMulErrorJNonneg := mul_nonneg hCenteredVNonneg (mul_pos hHeightErrorEleven hParamBound).le
    push_cast at hMulIp hdist
    linarith

end PrimeStepConditions

end ArithBounds.InfiniteDepthScaling
