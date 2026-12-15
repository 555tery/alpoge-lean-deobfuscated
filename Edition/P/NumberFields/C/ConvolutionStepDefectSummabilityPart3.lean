/- Reading edition
Identifies each integer step defect with a lifted convolution index and uses growth
function properties to establish finiteness and logarithmic summability over primes.
-/

import P.NumberFields.I.IntegerStepBoxDefectConditionsPart3
import P.NumberFields.G.GridFormulaForLiftedConvolutionPart3
import P.NumberFields.W.WeightedGridConvolutionEstimatePart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Box
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution

namespace StepDefectLogSummability
variable {A : LocalExpansionData}

theorem step_defect_eq_lifted_index (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) (hz : LocalModels.IsIntegerStep z R)
    (i : ℤ) : convolutionStepDefect A ℓ y z R i =
      (liftedConvolution R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (grid_bounded_one_iff_integer_step.2 hy).box_step_eq_iSup_int one_pos (grid_bounded_one_iff_integer_step.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [convolutionStepDefect, LocalLiftPair.index, MapVectorGridSumFormula.liftedConvolution_fst, MapVectorGridSumFormula.liftedConvolution_snd, h, LatticeConvolution.conv]

end StepDefectLogSummability

open StepDefectLogSummability in
theorem step_defect_summable_of_growth_laws (good : LiftedConvolution.GrowthFunctionLatticeLaws) : StepDefectLogSummability := by
  intro A y z R i hRPos hiMem hy hz
  have hg := WeightedGridConvolutionBound.liftedConvolution_isGrowthFunction good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨hRPos.2 _, hiMem.2 _⟩) i
  simp only [step_defect_eq_lifted_index _ hy hz]
  exact ⟨hg.fin.apply_ne_top, hg.fin.summable_log_mul_toReal⟩

end ArithmeticCore.NumberFields.BoxEstimates.Box
