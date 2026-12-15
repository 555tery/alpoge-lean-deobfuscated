/- Reading edition
Combines the grid convolution inequality and index weight estimate to bound the
logarithmically weighted prime sum by the degree difference plus 96R log(2R).
-/

import P.NumberFields.I.IntegerStepBoxDefectConditionsPart2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Box
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace MapVectorSumBound

theorem map_vector_nonneg (A : LocalExpansionData) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.mapVector ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem summable_log_mul_map_vector (eq : MapVectorStepSumFormula) (fin : StepDefectLogSummability) {A : LocalExpansionData} {y z : A.M.F} {R : ℕ} (compatibility_of_successive_data : A.isFiniteBasic y)
    (hFixedPair : A.isFiniteBasic z) (hy : LocalModels.IsIntegerStep y R) (hz : LocalModels.IsIntegerStep z R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.mapVector ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i compatibility_of_successive_data hFixedPair hy hz).2

theorem integral_index_weight_eq_unit_sum {A : LocalExpansionData} {y : A.M.F} {R : ℝ} (hy : GridBounded y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.indexWeight (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.indexWeight (y.step (i * 1)) :=
  GridBounded.integral_eq_sum one_pos hy A.indexWeight A.deg_bot A.deg_top (by rwa [mul_one])

theorem tsum_log_mul_map_vector_le (merge : BoxBounds.WeightedGridConvolutionBound) (sup : JoinMeetEstimates.IndexWeightJoinMeetBound) {A : LocalExpansionData} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : LocalModels.IsIntegerStep y R) (hz : LocalModels.IsIntegerStep z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.mapVector ℓ y z ≤
      A.D y + A.D z - A.D (y ⊞₂ z) + 96 * R * Real.log (2 * R) := by
  have my : GridBounded y 1 R := grid_bounded_one_iff_integer_step.2 hy
  have hzBound : GridBounded z 1 R := grid_bounded_one_iff_integer_step.2 hz
  have h := merge A one_pos (by exact_mod_cast hR) compatibility_of_successive_data hFixedPair my hzBound A.indexWeight A.deg_bot (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => sup A S S' hS hS'
  have hfl : ⌊(R : ℝ) / 1⌋₊ = R := by rw [div_one, Nat.floor_natCast]
  rw [hfl, Finset.sum_add_distrib, div_one] at h
  have hWeightEq := integral_index_weight_eq_unit_sum my (r := R) le_rfl
  have hWeightScaled := integral_index_weight_eq_unit_sum hzBound (r := R) le_rfl
  have hWeightBox := integral_index_weight_eq_unit_sum (my.box one_pos hzBound) (r := 2 * R) (by push_cast; linarith)
  push_cast at hWeightBox
  simp only [LocalExpansionData.D, hWeightEq, hWeightScaled, hWeightBox]
  linarith

end MapVectorSumBound

open MapVectorSumBound in
theorem map_vector_sum_bound_of_merge (merge : BoxBounds.WeightedGridConvolutionBound) (sup : JoinMeetEstimates.IndexWeightJoinMeetBound) (eq : MapVectorStepSumFormula)
    (fin : StepDefectLogSummability) : MapVectorSumBound := by
  intro A y z R hR compatibility_of_successive_data hFixedPair hy hz
  refine ⟨fun ℓ => map_vector_nonneg A ℓ y z, fun s => ?_⟩
  have hs := (summable_log_mul_map_vector eq fin compatibility_of_successive_data hFixedPair hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (map_vector_nonneg A ℓ y z)
  have ht := tsum_log_mul_map_vector_le merge sup hR compatibility_of_successive_data hFixedPair hy hz
  have hRLogNonneg : 0 ≤ (R : ℝ) * Real.log (2 * R) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.mapVector _ y z)]
  nlinarith

end ArithmeticCore.NumberFields.BoxEstimates.Box
