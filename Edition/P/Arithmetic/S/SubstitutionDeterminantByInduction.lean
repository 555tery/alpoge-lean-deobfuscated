/- Reading edition
Combines multiplicativity with the diagonal and transvection cases by matrix induction to
derive the determinant power formula for homogeneous substitution.
-/

module
public import P.Arithmetic.H.HomogeneousInterpolationAndDeterminantLaws

public section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open Matrix MvPolynomial

theorem det_pow_subst_mul_of_det_pow (hMul : HomogeneousSubstitutionComposition) {K : Type} [Field K] {n N :
    ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (hA : LinearMap.det (homogeneousSubstitution5 A N) ^ n =
      A.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)))
    (hB : LinearMap.det (homogeneousSubstitution5 B N) ^ n =
      B.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))) :
    LinearMap.det (homogeneousSubstitution5 (A * B) N) ^ n =
      (A * B).det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)) := by
  rw [hMul K n N A B, LinearMap.det_comp, mul_pow, hA, hB, Matrix.det_mul, mul_pow, mul_comm]

theorem det_subst_pow_of_diagonal_transvection : SubstitutionDeterminantReduction := by
  intro hMul hKernelSpec hInput K _ _ n N G
  induction G using Matrix.diagonal_transvection_induction with
  | hdiag d _ => rw [hKernelSpec K n N d, Matrix.det_diagonal]
  | htransvec t =>
    rw [TransvectionStruct.det, one_pow]
    cases t with
    | mk i j hij c => rw [TransvectionStruct.toMatrix_mk, hInput K n N i j c hij, one_pow]
  | hmul A B hA hB => exact det_pow_subst_mul_of_det_pow hMul A B hA hB

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
