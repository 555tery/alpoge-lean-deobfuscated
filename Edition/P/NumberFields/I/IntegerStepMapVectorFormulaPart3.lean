/- Reading edition
Identifies the lifted convolution index on the unit grid with the step defect and
specializes the grid formula to integer step filtrations.
-/

import P.NumberFields.I.IntegerStepBoxDefectConditionsPart3
import P.NumberFields.G.GridFormulaForLiftedConvolutionPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Box
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace MapVectorStepSumFormula
variable {A : LocalExpansionData}

theorem lifted_index_eq_step_defect (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : GridBounded y 1 R) (hz : GridBounded z 1 R) (i : ℤ) :
    (LiftedConvolution.liftedConvolution R (fun j => y.step ((j : ℝ) * 1)) (fun j => z.step ((j : ℝ) * 1)) i).index ℓ =
      convolutionStepDefect A ℓ y z R i := by
  have h := hy.box_step_eq_iSup_int one_pos hz i
  simp only [div_one, Nat.floor_natCast, mul_one] at h
  simp only [mul_one]
  rw [LiftedConvolution.LocalLiftPair.index, LiftedConvolution.MapVectorGridSumFormula.liftedConvolution_fst,
      LiftedConvolution.MapVectorGridSumFormula.liftedConvolution_snd, convolutionStepDefect, h, LatticeConvolution.conv]

end MapVectorStepSumFormula

theorem map_vector_step_sum_of_grid_formula (clippedFloor : LiftedConvolution.MapVectorGridSumFormula) : MapVectorStepSumFormula := by
  intro A ℓ y z R hy hz
  have hy' : GridBounded y 1 R := grid_bounded_one_iff_integer_step.2 hy
  have hz' : GridBounded z 1 R := grid_bounded_one_iff_integer_step.2 hz
  rw [clippedFloor A ℓ one_pos hy' hz', one_mul]
  simp only [div_one, Nat.floor_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [MapVectorStepSumFormula.lifted_index_eq_step_defect ℓ hy' hz' i]

end ArithmeticCore.NumberFields.BoxEstimates.Box
