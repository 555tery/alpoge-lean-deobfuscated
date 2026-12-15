/- Reading edition
Shows that the Witt point evaluation of a constant polynomial equals ordinary evaluation
of that bivariate polynomial at the integer point cast into the field.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem witt_eval_const : CertificateEvaluationOnConstants := by
  intro p _ a b x f
  have hz : ∀ i : Fin 2, (integerWittPoint p (ResidueFieldClosure p) x i).coeff 0 = (x i : ResidueFieldClosure p) := fun i =>
    map_intCast (WittVector.constantCoeff (p := p) (R := ResidueFieldClosure p)) (x i)
  simp only [evalAuxiliaryAtIntegerWittPoint, copyIndex, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, lo, ev, aeval_rename]
  rw [show (fun i => (x i : ResidueFieldClosure p)) = fun i => (integerWittPoint p (ResidueFieldClosure p) x
      (depthTwoCoordIdx i 0).1.1).coeff (depthTwoCoordIdx i 0).1.2 from
    funext fun i => (hz i).symm]
  rfl

end ArithmeticCore.Roth2.MonicPolynomialData
