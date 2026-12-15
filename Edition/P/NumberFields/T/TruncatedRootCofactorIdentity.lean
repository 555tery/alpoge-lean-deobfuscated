/- Reading edition
Factors the evaluated split form into a chosen linear factor and its cofactor to derive a
truncated Witt identity from the cofactor inverse relation.
-/

import P.NumberFields.L.LocalWittApproximationConditions

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
    ArithmeticCore.NumberFields

namespace TruncatedRootCofactorIdentity

theorem evalAuxiliaryBinaryForm_eq_linear_mul_cofactor (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar - WittVector.map C (θ v) * wittVariables p
          (auxVarDepth r m) K Constraint.denominatorVar) *
        rootCofactor p K r m g₀ θ v := by
  simp only [evalAuxiliaryBinaryForm, rootCofactor, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, wittVariablePair,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end TruncatedRootCofactorIdentity

theorem cofactor_truncation_identity : TruncatedRootCofactorIdentity := by
  intro p _ K _ r m q g₀ θ v w h
  rw [TruncatedRootCofactorIdentity.evalAuxiliaryBinaryForm_eq_linear_mul_cofactor, mul_assoc, map_add,
      map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (CoordPolynomial K (auxVarDepth r m))) = t
  generalize wittVariables p (auxVarDepth r m) K Constraint.numeratorVar = b
  generalize wittVariables p (auxVarDepth r m) K Constraint.denominatorVar = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
