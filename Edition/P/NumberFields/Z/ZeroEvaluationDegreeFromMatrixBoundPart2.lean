/- Reading edition
Shows that every entry of the evaluation row at zero has absolute value at most one and
specializes the general matrix degree inequality.
-/

import P.NumberFields.E.EvaluationAndDegreeBoundImportsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace Interp2

theorem ev_zero_entry_natAbs_le_one (e : ℕ) (k : Unit) (i : Fin e) : (EvaluationDefects.ev 0 e k i).natAbs ≤ 1 := by
  rw [EvaluationDefects.ev_apply]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end Interp2

theorem eval_degree_bound_holds : ∀ (_ : ArithmeticCore.NumberFields.BoxEstimates.Lengths.MatrixMapDegreeBound), ZeroEvalDegreeInequality := by
  intro hMain A e S hS
  have h := hMain A (EvaluationDefects.ev 0 e) S 1 hS one_ne_zero (Interp2.ev_zero_entry_natAbs_le_one e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit, Fintype.card_fin] at h
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
