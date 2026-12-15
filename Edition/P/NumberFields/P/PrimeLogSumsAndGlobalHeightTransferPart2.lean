/- Reading edition
Shows that weighted prime sum bounds admit nonnegative scaling and larger upper bounds,
then derives global height transfer from the model hypotheses.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart2

open scoped NNReal BigOperators
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

private theorem prime_log_sum_bound_smul {g : Nat.Primes → ℝ} {X : ℝ} (h : logWeightedSumBound g X) {k : ℝ}
    (hk : 0 ≤ k) : logWeightedSumBound (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem prime_log_sum_bound_mono {g : Nat.Primes → ℝ} {X X' : ℝ} (h : logWeightedSumBound g X) (hX : X ≤ X') :
    logWeightedSumBound g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem global_height_reduction : SlopeEstimateImplication := by
  intro mk A n S y y' hy hy'
  obtain ⟨hYAdmissible, ly, hYBound⟩ := hy
  obtain ⟨hOtherYAdmissible, hOtherYStep, hOtherYBound⟩ := hy'
  have hc := S.additionLawsExistIff.nonneg
  have hR : (1 : ℝ) ≤ S.depth5 := by exact_mod_cast S.one_le
  have hη := S.inv_sq_pos
  obtain ⟨hcol, hdist, hip⟩ := S.additionLawsExistIff.box.box y y' S.depth5 S.one_le hYAdmissible hOtherYAdmissible ly hOtherYStep
  have hDYNonneg := A.D_nonneg hYAdmissible
  have hDOtherYNonneg := A.D_nonneg hOtherYAdmissible
  have hDBoxNonneg := A.D_nonneg (hYAdmissible.box hOtherYAdmissible)
  have hLogDoubleWidthLe : Real.log (2 * S.depth5) ≤ 2 * S.depth5 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hWidthLogBound : S.c₀ * S.depth5 * Real.log (2 * S.depth5) ≤ S.sizeLogCost := by
    calc S.c₀ * S.depth5 * Real.log (2 * S.depth5) ≤ S.c₀ * S.depth5 * (2 * S.depth5) := by gcongr
      _ = S.sizeLogCost := by rw [IntervalDimensionModel.sizeLogCost]; ring
  have hErrorNonneg : 0 ≤ S.sizeLogCost := by rw [IntervalDimensionModel.sizeLogCost]; positivity
  have hX : logWeightedSumBound (fun ℓ => A.B.mapVector ℓ y y') (2 * S.Db + S.sizeLogCost) := prime_log_sum_bound_mono hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have hRadicandPos : 0 < 8 * (S.depth5 : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.depth5 : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).bound_of_rel hdist (prime_log_sum_bound_smul hX (k := 8 * S.depth5) (by positivity)) hRadicandPos
  have m₃ := (mk S).bound_of_rel hip (prime_log_sum_bound_smul hX (k := 4 * S.depth5) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.depth5 * (2 * S.Db + S.sizeLogCost)) / (8 * S.depth5 * S.η) =
        2 * (2 * S.Db + S.sizeLogCost) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.depth5 * (2 * S.Db + S.sizeLogCost)) / (4 * S.depth5 * S.η) =
        2 * (2 * S.Db + S.sizeLogCost) / S.η := by
      field_simp
    rw [e₈, e₄, IntervalDimensionModel.levelBounds3, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have hSqrtTermSq : S.translateWitt ^ 2 = 8 * (S.depth5 : ℝ) * S.η := Real.sq_sqrt hRadicandPos.le
    have hSqrtTermNonneg : 0 ≤ S.translateWitt := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.restrictValue P y) (y := A.restrictValue P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [MetricCone.pairing2, LocalExpansionData.norm_reduce] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.restrictValue P y) (A.restrictValue P y') ^ 2 + S.translateWitt ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ hSqrtTermNonneg]

end ArithmeticCore.NumberFields.SlopeEstimates
