/- Reading edition
Shows that paired Witt shears act by matrix multiplication and that negating the shear
parameter supplies an inverse, establishing the frame property.
-/

import P.NumberFields.S.StageFrameInvarianceCriteriaPart3

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2
open AuxiliaryTheory ArithmeticCore.NumberFields

namespace WittShearFrameLaws
variable {p : ℕ} [Fact p.Prime] {ι A : Type} [Fintype ι] [DecidableEq ι]

theorem sheared_rows_eq_matrix_mul (dep : ι → ℕ) (y : ι → ResidueClosureWittVectors p) (w : G.IsPlaneNorm dep →
    A → ResidueClosureWittVectors p) :
    Matrix.of (G.survives dep y w) = wittShearMatrix dep y * Matrix.of w := by
  ext ⟨β, b⟩ a
  cases b <;>
    simp [G.survives, wittShearMatrix, Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem shear_matrix_mul_neg_eq_one (dep : ι → ℕ) (y : ι → ResidueClosureWittVectors p) : wittShearMatrix dep y *
    wittShearMatrix dep (-y) = 1 := by
  refine (sheared_rows_eq_matrix_mul dep y (wittShearMatrix dep (-y))).symm.trans ?_
  ext ⟨β, b⟩ a
  cases b <;> simp [G.survives, wittShearMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]

end WittShearFrameLaws

theorem witt_shear_frame_laws : WittShearFrameLaws := by
  intro p _ _ ι A _ _ dep y w
  refine ⟨?_, WittShearFrameLaws.sheared_rows_eq_matrix_mul dep y w⟩
  set N := (wittShearMatrix dep y).map (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) with hN
  have hinv : N * (wittShearMatrix dep (-y)).map WittVector.constantCoeff = 1 := by
    rw [hN, ← Matrix.map_mul, WittShearFrameLaws.shear_matrix_mul_neg_eq_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have := invertibleOfRightInverse N _ hinv
  exact Matrix.linearIndependent_rows_of_invertible N

end ArithmeticCore.NumberFields.CMFieldProperties2
