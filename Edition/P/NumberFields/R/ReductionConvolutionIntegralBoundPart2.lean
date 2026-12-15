/- Reading edition
Expresses the absolute difference integral for reduced convolutions as twice a finite sum
of relative values and combines stepwise bounds to control it.
-/

import P.NumberFields.I.IntegerStepBoxDefectConditionsPart2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Box
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace ReductionConvolutionL1Bound

theorem gridBounded_reduceFiltration (A : LocalExpansionData) (P : A.pairConsistencyIndicator) {y : A.M.F} {δ R : ℝ} (hy : GridBounded y δ R) : GridBounded (A.restrictValue P y) δ R :=
  hy.map2 _ _ _

theorem integral_abs_sub_eq_twice_sum_rel (A : LocalExpansionData) (P : A.pairConsistencyIndicator) {y z : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) (hz : LocalModels.IsIntegerStep z R) :
    ∫ p, |p.1 - p.2| ∂Filtration2.jointMeasure (A.restrictValue P (y ⊞₂ z)) (A.restrictValue P y ⊞₂ A.restrictValue P z) =
      2 * ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R),
        ValuedLattice.rel ((A.restrictValue P (y ⊞₂ z)).step (i : ℝ)) ((A.restrictValue P y ⊞₂ A.restrictValue P z).step (i : ℝ)) := by
  have my : GridBounded y 1 R := grid_bounded_one_iff_integer_step.2 hy
  have hInBox : GridBounded z 1 R := grid_bounded_one_iff_integer_step.2 hz
  have hw := gridBounded_reduceFiltration A P (my.box one_pos hInBox)
  have hw' := (gridBounded_reduceFiltration A P my).box one_pos (gridBounded_reduceFiltration A P hInBox)
  have two : ((2 * R : ℕ) : ℝ) * 1 = (R : ℝ) + R := by push_cast; ring
  rw [Filtration2.integral_abs_sub_of_degree_eq (by simp only [LocalExpansionData.degree_reduce, Filtration2.degree_box]),
    integral_eq_sum_ceil_grid one_pos (r := 2 * R) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hw'.bounded2.low a (two ▸ ha)]; exact le_top))
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le)), one_mul]
  push_cast
  simp only [mul_one]

end ReductionConvolutionL1Bound

open ReductionConvolutionL1Bound in
theorem reduction_l1_bound_of_step_bound (step : ReductionConvolutionStepBound) (eq : MapVectorStepSumFormula) : ReductionConvolutionL1Bound := by
  intro A y z R P s hStepHyp hStepAux hy hz
  have bound := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R)) => step A y z R P s i hStepHyp hStepAux hy hz
  rw [← Finset.mul_sum] at bound
  simp only [integral_abs_sub_eq_twice_sum_rel A _ hy hz]
  rw [← Finset.mul_sum, Finset.sum_comm, eq A P y z R hy hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound zero_le_two

end ArithmeticCore.NumberFields.BoxEstimates.Box
