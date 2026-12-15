/- Reading edition
Proves that every generated submodule indexed by the empty type Fin 0 has degree zero by
identifying it with the bottom submodule and using additivity of degree over sums.
-/

import P.NumberFields.M.MatrixAndSectionDegreeEstimatesPart2

noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

theorem degree_fin_zero_eq_zero : EmptyCoordinateDegreeZero := by
  intro A S
  rw [SubmoduleModel.Sub.eq_of_isEmpty S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.blockSum ⊥ ⊥ (SubmoduleModel.Generated.bot _) (SubmoduleModel.Generated.bot _), SubmoduleModel.Sub.prod_bot_bot]
  have hBotDegreeEq : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (SubmoduleModel.Generated.bot _), SubmoduleModel.Sub.map_bot2]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
