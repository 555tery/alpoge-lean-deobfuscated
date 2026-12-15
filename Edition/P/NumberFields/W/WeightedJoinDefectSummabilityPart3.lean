/- Reading edition
Identifies the local join defect with the real value of the addition map defect and
deduces logarithmically weighted summability for generated submodules.
-/

import P.NumberFields.J.JoinDefectAndIntervalRemovalStatementsPart3

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace WeightedJoinDefectSummability

theorem local_map_defect_add_eq_rel_lift_sup (A : LocalExpansionData) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localMapDefect ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.blockSum S') =
      (A.B.pl ℓ).T.rel (A.B.placeImage ℓ (S ⊔ S')) (A.B.placeImage ℓ S ⊔ A.B.placeImage ℓ S') := by
  have cast : intMatrixCast A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [ArithmeticModel2.localMapDefect, cast, A.B.blockSum3, SubmoduleModel.Sub.map_blockSum_fromCols,
      SubmoduleModel.Sub.map_blockSum_fromCols,
      SubmoduleModel.Sub.map_one2,
    SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2]

theorem log_mul_join_defect_eq_to_real (A : LocalExpansionData) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.localJoinDefect ℓ S S' =
      (ENNReal.ofReal (Real.log ℓ) *
        A.B.localMapDefect ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
            (S.blockSum S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), local_map_defect_add_eq_rel_lift_sup]
  rfl

end WeightedJoinDefectSummability

theorem summable_log_mul_local_join_defect : WeightedJoinDefectSummability := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (S.blockSum S')
    (SubmoduleModel.Generated.blockSum h h')
  simpa only [WeightedJoinDefectSummability.log_mul_join_defect_eq_to_real] using ENNReal.summable_toReal fin

end ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates
