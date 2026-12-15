/- Reading edition
Combines matrix auxiliary existence and bounded derivative ideal certificates through two
reductions to obtain a root auxiliary polynomial family with explicit parameters.
-/

module
public import P.Arithmetic.M.MovingCoordinateReductionStatements
public import P.Arithmetic.R.RootConstraintReductionStatements

@[expose] public section

namespace ArithmeticCore.Gadget.LocalCertificateExistence

theorem auxiliary_family_exists_of_components (hA : MatrixToRootAuxiliaryExistence) (hC : RootAuxiliaryFromConstraintsAndElimination)
    (hAuxCert : ∀ q l : ℕ, MatrixAuxiliaryExistence 2 q (matrixAuxiliaryOffset q) (certificateDepth q l) l)
    (hDerivCert : ∀ m N : ℕ, 2 * m + 3 ≤ N → BoundedDerivativeIdealCertificate m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    auxiliaryPolynomialFamilyExists q (rootAuxiliaryOffset q) (certificateDepth q) (certificateSizeBound q) := fun l =>
  hC q (matrixAuxiliaryOffset q + 2) (certificateDepth q l) l (certificateSizeBound q l) (hA q (matrixAuxiliaryOffset q) (certificateDepth q l) l (hAuxCert q l))
    (hDerivCert _ _ (by nlinarith [Nat.zero_le ((certificateDepth q l + 1) ^ 2 * (l + matrixAuxiliaryOffset q))]))

end ArithmeticCore.Gadget.LocalCertificateExistence
