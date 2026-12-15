/- Reading edition
Shows that degrees of bottom and top submodules are invariant under index equivalences and
unchanged by adjoining a Unit summand. Induction on Fin n then proves that both degrees
vanish for every finite index type.
-/

import P.NumberFields.M.MatrixVolumeAndLocalDefectAxiomsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
open AuxiliaryTheory NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace DegBotTopZero

variable (A : LocalExpansionData)

private theorem equivMatrix_mul_symm {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    equivMatrix A.F e * equivMatrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [equivMatrix, Ne.symm hk])
    (by simp)]
  simp [equivMatrix, Matrix.one_apply, eq_comm]

theorem deg_bot_congr {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← SubmoduleModel.Sub.map_bot2 (equivMatrix A.F e), A.dg.reindex e ⊥ (SubmoduleModel.Generated.bot ι)]

theorem deg_top_congr_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← SubmoduleModel.Sub.map_top_of_rightInverse (equivMatrix_mul_symm A e), A.dg.reindex e ⊤ (SubmoduleModel.Generated.top ι)]

theorem deg_bot_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← SubmoduleModel.Sub.prod_bot_bot, A.dg.blockSum _ _ (SubmoduleModel.Generated.bot ι) (SubmoduleModel.Generated.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.deg_bot
  rw [unit, add_zero]

theorem deg_top_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SubmoduleModel.Sub.prod_top_top, A.dg.blockSum _ _ (SubmoduleModel.Generated.top ι) (SubmoduleModel.Generated.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.deg_top
  rw [unit, add_zero]

theorem deg_bot_top_fin_zero (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← deg_bot_sum_unit, deg_bot_congr A (Equiv.emptySum (Fin 0) Unit), ← deg_top_sum_unit,
      deg_top_congr_equiv A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.deg_bot, A.deg_top⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← deg_bot_congr A e, deg_bot_sum_unit, ← deg_top_congr_equiv A e, deg_top_sum_unit]
    exact ih

end DegBotTopZero

theorem deg_bot_top_zero : DegBotTopZero := fun A ι _ => by
  rw [DegBotTopZero.deg_bot_congr A (Fintype.equivFin ι), DegBotTopZero.deg_top_congr_equiv A (Fintype.equivFin ι)]
  exact DegBotTopZero.deg_bot_top_fin_zero A _

end ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
