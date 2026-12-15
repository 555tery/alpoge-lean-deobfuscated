/- Reading edition
Uses the left coordinate projection to bound the evaluation graph degree by the preimage
degree plus a logarithmic cost depending on the coordinate counts.
-/

import P.NumberFields.M.MatrixAndSectionDegreeEstimatesPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace EvaluationGraphDegreeBound

theorem cast_proj_left_eq_from_cols (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    intMatrixCast K (projLeft ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [projLeft, Matrix.one_apply, eq_comm]

theorem mul_log_two_le_sizeLogCost (m : ℕ) : m * Real.log 2 ≤ sizeLogCost m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sizeLogCost]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end EvaluationGraphDegreeBound

open EvaluationGraphDegreeBound in
theorem evaluation_graph_degree_bound : EvaluationGraphDegreeBound := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := SupportReduction.evalGraphClosure (intMatrixCast A.F t) Λ
  have hX : A.B.toEquivariantModel.Generated X :=
    SubmoduleModel.Generated.inf (SubmoduleModel.Generated.blockSum (SubmoduleModel.Generated.top ι) hΛ) (SubmoduleModel.Generated.comap _ (SubmoduleModel.Generated.bot κ))
  have cut := A.dg.cut X hX
  have hMapEq : X.map (intMatrixCast A.F (projLeft ι κ)) = Λ.comap2 (intMatrixCast A.F t) := by
    rw [cast_proj_left_eq_from_cols]; exact SupportReduction.map_fst_graph _ _
  have hbot : A.dg.deg (X.comap2 (intMatrixCast A.F (inclRight ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (SubmoduleModel.Generated.comap _ hX)
  have hTauNonneg : 0 ≤ A.B.tau2 (projLeft ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have hCut := mul_log_two_le_sizeLogCost (Fintype.card ι + Fintype.card κ)
  rw [hMapEq, Fintype.card_sum] at cut
  push_cast at hCut cut
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
