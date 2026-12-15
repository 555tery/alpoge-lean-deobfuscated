/- Reading edition
Constructs a saturated filtration from distinct bounded integers and finite basic integer
step filtrations by verifying determinant, height, and first row independence conditions.
-/

import P.NumberFields.S.SaturatedFiltrationFiberBoundsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace IntegralSupportDataExist

theorem branch_matrix_det_one (N : ℤ) : (ClassWordReduction.branchSpace N).det = 1 := by
  simp [ClassWordReduction.branchSpace, Matrix.det_fin_two_of]

theorem branch_matrix_height_le {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) : matrixHeight (ClassWordReduction.branchSpace N) ≤ H := by
  unfold matrixHeight
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [ClassWordReduction.branchSpace]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem branch_first_rows_pairwise_independent {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) :
    Pairwise fun v w => intMatrixCast F (ClassWordReduction.branchSpace (N v)) 0 0 * intMatrixCast F
        (ClassWordReduction.branchSpace (N w)) 0 1 ≠
      intMatrixCast F (ClassWordReduction.branchSpace (N v)) 0 1 * intMatrixCast F (ClassWordReduction.branchSpace (N w)) 0 0 := by
  intro v w hvw h
  simp [ClassWordReduction.branchSpace, intMatrixCast] at h
  exact hvw (hN h).symm

end IntegralSupportDataExist

open IntegralSupportDataExist in
theorem exists_integral_support_data : IntegralSupportDataExist := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => intMatrixCast A.F (ClassWordReduction.branchSpace (N v))
                  det := fun v => by rw [← Int.cast_det, branch_matrix_det_one, Int.cast_one]; exact one_ne_zero
                  pairwise_first_rows_independent := branch_first_rows_pairwise_independent hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  mappedLift := fun v => ClassWordReduction.branchSpace (N v)
                  cast := fun _ => rfl
                  one := fun v => branch_matrix_det_one (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => branch_matrix_height_le (hle v) hH }
           mappedLift := fun _ => rfl
           component2 := fun _ => rfl
           range := fun _ => rfl
           H_eq_map_weight := rfl
           inj := hN
           le := hle }⟩

end ArithmeticCore.NumberFields.BoxEstimates
