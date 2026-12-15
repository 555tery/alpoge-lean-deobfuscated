/- Reading edition
Combines the intermediate scale bound with existence of Frobenius systems of prescribed
sizes to establish the rule lifting bound for explicit growth.
-/

import P.PrimeSelection.P.PrescribedFrobeniusSizesFromLiftsPart2
import P.PrimeSelection.R.RuleExpressionApproximationBounds

noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm E E.InfiniteDepthScaling E.PrimeLifting

theorem rule_of_scale_and_sizes : RuleLiftOfScaleAndFrame := by
  intro scale hL T grading_rep s m J hyp hl hIndexJ
  obtain ⟨witness⟩ := G.bounded_plane_model_exists2
  obtain ⟨A⟩ := cone_input_of_imported_model witness
  obtain ⟨d⟩ := degreeTheory_nonempty A
  obtain ⟨-, n0, hQ, hNormEq2⟩ := stageHypotheses_bounds hyp
  have k1_2 : levelParameter2 T.n * 530 ≠ 0 := by unfold levelParameter2; omega
  have ResidueVector : 10 ^ 6 * (hWMeasurable 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ hNormEq2
    have h₁ : hWMeasurable 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold hWMeasurable; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (hWMeasurable 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, ht, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [explicitGrowth, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) hIndexJ)
  have hT : 10 ^ 6 * ((hWMeasurable 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ ht
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 ResidueVector)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := slope_one_ingredients.chartSize infinite_depth_scaling_laws T.n _ _ _ _ J t (containsSpecialLinear_of_bounds hT hK (log_le_of_sqrt_bound n0 hT hK depth)) hQ hNormEq2 ht
  obtain ⟨S, num, hundred_le_lam, sizes⟩ := hL d (DegreeConstants.degree_estimates_two_thousand d) T.n J t _ n0 hT hK depth s₁ s₂
  exact goodPrimeLift_of_frameReduction ⟨num, hundred_le_lam, hQ, n0, hNormEq2, ht, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans hIndexJ)
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow k1_2 _))

end ArithmeticCore.PrimeBounds
