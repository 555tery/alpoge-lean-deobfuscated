/- Reading edition
Defines an index equivalence for four equal blocks and uses it to assemble four copies of
a complex matrix along the diagonal.
-/

import P.ExplicitBounds.A.AffineChartsAndArithmeticPoints
import P.ExplicitBounds.C.ComputabilityRulesAndIntegerEnumeration

namespace Reduction24

open Matrix

def fourBlockIndexEquiv (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def fourfoldBlockDiagonal {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (fourBlockIndexEquiv h) (fourBlockIndexEquiv h)

end Reduction24
