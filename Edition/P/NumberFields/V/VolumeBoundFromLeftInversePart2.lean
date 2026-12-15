/- Reading edition
Shows that an integer matrix with a nonzero scalar left inverse acts injectively and has
an explicit field inverse. Combines a commutant bound to estimate volume by dim · log q
plus the row support term.
-/

import P.NumberFields.M.MatrixVolumeAndLocalDefectAxiomsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates Matrix

namespace VolumeBoundOfLeftInv

theorem mulVec_injective_of_left_inv {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec := fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem scaled_left_inv_cast {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • intMatrixCast F s) * intMatrixCast F g = 1 := by
  have hmul : intMatrixCast F s * intMatrixCast F g = (c : F) • 1 := by
    calc intMatrixCast F s * intMatrixCast F g = intMatrixCast F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end VolumeBoundOfLeftInv

theorem volume_bound_of_left_inv (zero : DegBotTopZero) : VolumeBoundOfLeftInv := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have hDegreeBound := A.dg.commutant_bound_of_pow_sub g S hS (VolumeBoundOfLeftInv.mulVec_injective_of_left_inv hc hs)
  have hScaledLogBound := mul_le_mul_of_nonneg_left (MatrixAndDegreeTheory.log_entry_size_le_log_bound hq) (FiniteRankModel.dim_nonneg S)
  rw [mapDegreeDefect2, SubmoduleModel.Sub.comap_bot_of_leftInverse (VolumeBoundOfLeftInv.scaled_left_inv_cast hc hs), inf_bot_eq, (zero A).1]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
