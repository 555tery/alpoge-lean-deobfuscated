/- Reading edition
Expresses the index weight function as a finite sum of unit interval indicators and
integrates to identify D with the negative sum of step weights.
-/

import P.NumberFields.Z.ZeroEvaluationDegreeAndDefectBoundsPart2

open MeasureTheory
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory ArithmeticCore.NumberFields.SlopeEstimates

namespace DegreeIndexWeightSum

theorem mem_unit_Ioc_iff_ceil_eq (a : ℝ) (i : ℤ) : a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]

theorem index_weight_eq_zero_outside_Ioc {A : LocalExpansionData} {y : A.M.F} {R : ℕ} (hl : LocalModels.IsIntegerStep y R) {n : ℤ}
    (hn : n ∉ Finset.Ioc (-(R : ℤ)) R) : A.indexWeight (y.step n) = 0 := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · have h : y.step n = ⊤ := top_le_iff.1 (hl.2.1 ▸ y.anti (by exact_mod_cast hn))
    rw [h, LocalExpansionData.deg_top]
  · have h : y.step n = ⊥ := le_bot_iff.1 (hl.2.2 ▸ y.anti (by exact_mod_cast hn))
    rw [h, LocalExpansionData.deg_bot]

theorem index_weight_eq_sum_indicators {A : LocalExpansionData} {y : A.M.F} {R : ℕ} (hl : LocalModels.IsIntegerStep y R) (a : ℝ) :
    A.indexWeight (y.step a) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.indexWeight (y.step i)) a := by
  simp only [Set.indicator_apply, mem_unit_Ioc_iff_ceil_eq, Finset.sum_ite_eq]
  rw [hl.1 a]
  split_ifs with h
  · rfl
  · exact index_weight_eq_zero_outside_Ioc hl h

theorem integral_unit_Ioc_indicator_const (i : ℤ) (c : ℝ) :
    ∫ a, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => c) a = c := by
  rw [integral_indicator_const c measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  simp

end DegreeIndexWeightSum

theorem degree_eq_neg_sum_index_weight : DegreeIndexWeightSum := by
  intro A y R _ hl
  have hint : ∀ i ∈ Finset.Ioc (-(R : ℤ)) R,
      Integrable ((Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.indexWeight (y.step i))) :=
    fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  rw [LocalExpansionData.D, funext (DegreeIndexWeightSum.index_weight_eq_sum_indicators hl), integral_finsetSum _ hint]
  simp only [DegreeIndexWeightSum.integral_unit_Ioc_indicator_const]

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
