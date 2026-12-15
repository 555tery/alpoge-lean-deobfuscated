/- Reading edition
Shows that the constant Witt coefficient of the Witt lift of an integer binary polynomial
agrees with the lowest coordinate of its reduction modulo p.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem witt_constant_coeff_eq_lowest_reduction : FirstWittCoordinateFormula := by
  intro p _ Φ
  have hu : ∀ i : Fin 2, WittVector.constantCoeff (wittVariables p binaryDepthTwo (ResidueFieldClosure p) i) =
      X (depthTwoCoordIdx i 0) := fun i => by
    show (wittVariables p binaryDepthTwo (ResidueFieldClosure p) i).coeff 0 = _
    simp [wittVariables, WittVector.coeff_mk, depthTwoCoordIdx]
  show WittVector.constantCoeff (aeval (wittVariables p binaryDepthTwo (ResidueFieldClosure p)) Φ) = lo p (reducePolynomial p Φ)
  induction Φ using MvPolynomial.induction_on with
  | C n => simp [lo, reducePolynomial]
  | add f g hf hg => simp only [map_add, reducePolynomial] at hf hg ⊢; rw [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, reducePolynomial, aeval_X, hu] at hf ⊢
    rw [hf]
    simp [lo]

end ArithmeticCore.Roth2.MonicPolynomialData
