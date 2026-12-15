/- Reading edition
Shows an integer step filtration is constant on each interval (ℓ−1, ℓ] and uses
nonnegativity to compare the interval integral with the full degree.
-/

import P.NumberFields.B.BoxDefectStatementsCopy

open MeasureTheory
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory ArithmeticCore.NumberFields.SlopeEstimates

namespace StepDegreeLowerBound

theorem step_eq_right_endpoint_of_mem_Ioc {A : LocalExpansionData} {y : A.M.F} {R : ℕ} (hl :
    LocalModels.IsIntegerStep y R) (l : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((l : ℝ) - 1) l) : y.step a = y.step l := by
  rw [hl.1 a, Int.ceil_eq_iff.2 ha]

theorem integral_neg_index_weight_unit_Ioc {A : LocalExpansionData} {y : A.M.F} {R : ℕ} (hl : LocalModels.IsIntegerStep y R) (l : ℤ) :
    ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.indexWeight (y.step a) = -A.indexWeight (y.step l) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun a
      ha => by rw [step_eq_right_endpoint_of_mem_Ioc hl l ha], setIntegral_const]
  simp

end StepDegreeLowerBound

theorem neg_step_index_weight_le_degree : StepDegreeLowerBound := by
  intro A y R l hy hl
  have hnn : ∀ a, 0 ≤ -A.indexWeight (y.step a) := fun a => neg_nonneg.2 (A.score_nonpos_of_limit_norm_zero (hy.2 a))
  calc -A.indexWeight (y.step l) = ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.indexWeight (y.step a) :=
        (StepDegreeLowerBound.integral_neg_index_weight_unit_Ioc hl l).symm
    _ ≤ ∫ a, -A.indexWeight (y.step a) := setIntegral_le_integral (A.integrable_deg_step hy).neg
        (Filter.Eventually.of_forall hnn)
    _ = A.D y := by rw [LocalExpansionData.D, integral_neg]

end ArithmeticCore.NumberFields.BoxEstimates
