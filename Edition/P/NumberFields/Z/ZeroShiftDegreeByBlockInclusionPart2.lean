/- Reading edition
Factors the zero shift through a right block inclusion and a coordinate permutation to
bound the degree increase for generated submodules.
-/

import P.NumberFields.Z.ZeroEvaluationDegreeAndDefectBoundsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace ZeroShiftDegreeUpperBound
universe u

def finOneSumEquivSucc (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem equiv_mul_inclRight_eq_zeroShift (F : Type) [Field F] (e : ℕ) :
    equivMatrix F (finOneSumEquivSucc e) * intMatrixCast F (inclRight (Fin 1) (Fin e)) = intMatrixCast F (EvaluationDefects.zeroShift e) := by
  ext k j
  simp [Matrix.mul_apply, equivMatrix, inclRight, LocalModels.shiftMatrix, finOneSumEquivSucc]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem transpose_inclRight_mul_eq_one (F : Type) [Field F] (e : ℕ) :
    (intMatrixCast F (inclRight (Fin 1) (Fin e))).transpose * intMatrixCast F (inclRight (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRight, Matrix.one_apply, eq_comm]

theorem comap_map_of_left_inverse {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) : (A.map t).comap2 t = A := by
  rw [SubmoduleModel.Sub.comap_map_eq2]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).comap2 t = (((⊥ : M.Sub κ).comap2 t).map t).map s := by
        rw [SubmoduleModel.Sub.map_map2, h, SubmoduleModel.Sub.map_one2]
    _ ≤ (⊥ : M.Sub κ).map s := SubmoduleModel.Sub.map_mono2 s ((SubmoduleModel.Sub.gc_map_comap2 t).l_u_le ⊥)
    _ = ⊥ := SubmoduleModel.Sub.map_bot2 s

theorem card_sum_log_two_le_size_cost (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤ 2 * sizeLogCost (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, sizeLogCost]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end ZeroShiftDegreeUpperBound

open ZeroShiftDegreeUpperBound in
theorem zero_shift_degree_upper_bound : ZeroShiftDegreeUpperBound := by
  intro A e S hS
  have hY : A.B.toEquivariantModel.Generated (S.map (intMatrixCast A.F (inclRight (Fin 1) (Fin e)))) := SubmoduleModel.Generated.map _ hS
  have hX : S.map (intMatrixCast A.F (EvaluationDefects.zeroShift e)) =
      (S.map (intMatrixCast A.F (inclRight (Fin 1) (Fin e)))).map (equivMatrix A.F (finOneSumEquivSucc e)) := by
    rw [SubmoduleModel.Sub.map_map2, equiv_mul_inclRight_eq_zeroShift]
  have cut := A.dg.cut _ hY
  rw [comap_map_of_left_inverse (transpose_inclRight_mul_eq_one A.F e)] at cut
  have left := A.dg.nonpos _ (SubmoduleModel.Generated.map (intMatrixCast A.F (projLeft (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.tau2 (projLeft (Fin 1) (Fin e)) (S.map (intMatrixCast A.F (inclRight (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have card := card_sum_log_two_le_size_cost e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
