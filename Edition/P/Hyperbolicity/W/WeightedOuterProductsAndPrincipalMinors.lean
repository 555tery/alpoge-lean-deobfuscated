/- Reading edition
Defines a weighted sum of complex outer products, the matrix I − yyᴴ, and a
factorial-normalized sum of real parts of principal minors.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open Matrix

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.WeightedOuterProductsAndPrincipalMinors

variable {N R : ℕ}

def weightedOuterSum (s : Fin R → ComplexVec N) (c : Matrix (Fin R) (Fin R) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i, ∑ k, c i k • vecMulVec (s k) (star (s i))

def orthogonalProj (y : ComplexVec N) : Matrix (Fin N) (Fin N) ℂ := 1 - vecMulVec y (star y)

def principalMinorSum (n : ℕ) (L : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ α : Fin n → Fin N, (L.submatrix α α).det.re) / n.factorial

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.WeightedOuterProductsAndPrincipalMinors
