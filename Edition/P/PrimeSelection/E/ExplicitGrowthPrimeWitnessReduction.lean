/- Reading edition
Combines intermediate scale bounds and system existence to obtain prime witnesses under
explicit growth and tolerance assumptions, yielding the rule bound reduction.
-/

import P.PrimeSelection.S.SpacingForSystemExistence
import P.PrimeSelection.R.RuleExpressionPrimeWitnesses
import P.ExplicitBounds.S.SizeGridAndDimensionBounds
import P.Abc.D.DegreeEstimateConstant

noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm E E.PrimeLifting

theorem prime_witness_of_explicit_growth (scale : IntermediateScaleBound) (hL : PrimeFrameWithPrescribedSizes)
    {T : RuleSystem} {vertexWeight : T.V → ℝ}
    {s : CoordinateModels.InfiniteDepthScaling} {m Q₀ : ℕ} {J : ℝ} (hyp :
        LiftedConstraints.satisfiesStageHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ vertexWeight r.z ∧
        vertexWeight r.z ≤ T.k)
    (hExplicitGrowthLeJ : explicitGrowth T.n m ≤ J) (hQLower : (100 * m ^ 3) ^ 12 ≤ Q₀) : goodPrimeLift T vertexWeight s m Q₀ J := by
  obtain ⟨witness⟩ := G.conclusion_of_existence_witness
  obtain ⟨A⟩ := cone_input_of_imported_model witness
  obtain ⟨d⟩ := degreeTheory_nonempty A
  obtain ⟨-, n0, hQ, hBound⟩ := ArithBounds.InfiniteDepthScaling.compat_dim_and_scale_bounds hyp
  have hExplicit : 10 ^ 6 * (ArithBounds.orderCutoff 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ hBound
    have h₁ : ArithBounds.orderCutoff 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold ArithBounds.orderCutoff; omega)
        (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (ArithBounds.orderCutoff 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, ht, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [explicitGrowth, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) hExplicitGrowthLeJ)
  have hT : 10 ^ 6 * ((ArithBounds.orderCutoff 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ ht
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 hExplicit)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := ArithBounds.InfiniteDepthScaling.sizeGrid_range_and_card_bound (spacing_of_log_le_scale hT hK
      (log_le_of_sqrt_scale_bound n0 hT hK depth)) hQ hBound ht
  obtain ⟨S, num, hLargeScaleConditions, sizes⟩ := hL d (ArithBounds.Abc.ExplicitConstants.degree_estimates_holds
      d) T.n J t _ n0 hT hK depth s₁ s₂
  exact prime_witness_of_canonical_scale ⟨num, hLargeScaleConditions, hQ, n0, hBound, ht,
      sizes⟩ hyp hl ((Nat.cast_nonneg _).trans hExplicitGrowthLeJ) hQLower

theorem rule_of_scale_and_sizes : RuleLiftOfScaleAndFrame := fun scale hL T _ _ m _ hyp hl hExplicitGrowthLeJ =>
  have hQ := (ArithBounds.InfiniteDepthScaling.compat_dim_and_scale_bounds hyp).2.2.1
  prime_witness_of_explicit_growth scale @hL hyp hl hExplicitGrowthLeJ
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow (by unfold growthParameter; omega) _))

end ArithmeticCore.PrimeBounds
