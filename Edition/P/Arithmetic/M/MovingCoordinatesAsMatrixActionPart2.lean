/- Reading edition
Shows that evaluating moving Witt coordinates agrees with the parameter matrix action by
simplifying both coordinates and identifying the images of constant Witt vectors.
-/

module
public import P.Arithmetic.M.MovingCoordinateReductionStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace MovingCoordinatesActionFormula

theorem map_constant_witt_vector {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S] [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end MovingCoordinatesActionFormula

theorem moving_coordinates_action_formula : MovingCoordinatesActionFormula := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [wittShear, parameterMatrix, WittAuxiliary.act2, WittAuxiliary.constantLift, Matrix.mulVec, dotProduct, CoordinateFamily.map, Fin.sum_univ_two]
  · simp [wittShear, parameterMatrix, WittAuxiliary.act2, WittAuxiliary.constantLift, Matrix.mulVec, dotProduct, CoordinateFamily.map, Fin.sum_univ_two,
      MovingCoordinatesActionFormula.map_constant_witt_vector]
    ring

end ArithmeticCore.Gadget.LocalCertificateExistence
