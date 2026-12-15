/- Reading edition
Combines initial estimates, distance bounds, a lower bound and filtration controls to
derive metric estimates for two representations.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination

theorem representation_metric_reduction : metricEstimatesReduction := by
  intro hMost hInitial hDistBound hLowerBoundAux hYStep A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.mu_nonneg
  have hKAux := hK.exceptionalPrimeBound_le_mu
  have hSqrtNonneg : 0 ≤ K.S.translateWitt := Real.sqrt_nonneg _
  have hQBound := hK.threshold_le_one
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.hundred_mul_pow_le_pow (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.one_le_lam_pow 59
    push_cast at h₁
    linarith
  have hWeightedSumLtCard : (c : ℝ) * K.μ + c' * K.μ + K.S.levelBounds3 < K.S.card := by
    refine hK.lt_card_of_le ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.levelBounds3 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hSumLeQPow : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.Q_lower_bound]) (by norm_num))
  have hLowY := (hYStep K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') hSumLeQPow)
  have hLowYPrime := (hYStep K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) hSumLeQPow)
  have hπ := hK.piBound2.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.WittRepresentable Z w d x f j m →
      K.S.IsWittRepresentation Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (hMost K.S).mono hx.2 le_rfl fun P hP hR => (hDistBound K.S P Z w d x f _ hP hR).controlled_approx_of_same_point x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := hLowerBoundAux K.S Z w a b y y' e e' _ _ _ hF hLowY hLowYPrime (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') hWeightedSumLtCard
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (hInitial K.S a b).2.2⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
