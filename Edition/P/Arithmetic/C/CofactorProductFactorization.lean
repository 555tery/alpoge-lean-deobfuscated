/- Reading edition
Factors the Frobenius lift of a product of linear forms as one linear factor times its
cofactor, then uses this to derive a truncated Witt-vector identity for the cofactor.
-/

module
public import P.Arithmetic.W.WittPerturbationAndDivisibilityStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace TruncatedRootCofactorIdentity

theorem frobeniusLift_product_factorization (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar - WittVector.map C (θ v) * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) *
        rootCofactor p K r m g₀ θ v := by
  simp only [evalAuxiliaryBinaryForm, rootCofactor, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, wittVariablePair,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end TruncatedRootCofactorIdentity

theorem cofactor_truncation_identity : TruncatedRootCofactorIdentity := by
  intro p _ K _ r m q g₀ θ v w h
  rw [TruncatedRootCofactorIdentity.frobeniusLift_product_factorization, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  congr 1
  ring

end ArithmeticCore.Gadget.MonicPolynomialData
