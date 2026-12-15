/- Reading edition
Uses Frobenius lift compatibility to prove that the local map defect of an integer matrix
vanishes whenever the matrix has an exact integer left inverse.
-/

import P.NumberFields.M.MatrixVolumeAndLocalDefectAxiomsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates SubmoduleModel SubmoduleModel.Sub

theorem local_defect_split_of_lift (placeImage : frobeniusLiftCompat) : LocalDefectSplit := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : intMatrixCast A.F s * intMatrixCast A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - intMatrixCast A.F t * intMatrixCast A.F s = intMatrixCast A.F (1 - t * s) := by
    ext i j
    simp [intMatrixCast, Matrix.mul_apply, Matrix.one_apply]
  have hMapEqInf : S.map (intMatrixCast A.F t) = (⊤ ⊓ S.comap2 (intMatrixCast A.F s)) ⊓ Sub.comap2 (intMatrixCast A.F (1 - t * s)) ⊥ := by
    rw [map_eq_inf_comap_of_leftInverse hc, top_inf_eq, inf_comm, e]
  have hMapLe : A.B.placeImage ℓ (S.map (intMatrixCast A.F t)) ≤ (A.B.placeImage ℓ S).map t := by
    rw [hMapEqInf, (placeImage A ℓ (1 - t * s) _).2.2.1, A.B.frobeniusLift_comap, map_eq_inf_comap_of_leftInverse h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.bracket2 ℓ).T.rel_eq_zero_of_le hMapLe

end ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
