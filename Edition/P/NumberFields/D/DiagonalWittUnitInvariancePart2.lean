/- Reading edition
Factors each Witt unit into a Teichmüller lift and a principal unit, then combines their
invariance laws to handle diagonal unit actions on frames.
-/

import P.NumberFields.F.FrameTransportConsequencesPart2

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory ArithmeticCore.NumberFields

namespace UnitRowInvarianceOfDiagonalLaws

variable {p : ℕ} [Fact p.Prime]

theorem prime_dvd_of_coeff_zero_eq_zero {x : ResidueClosureWittVectors p} (hx : x.coeff 0 = 0) : (p :
    ResidueClosureWittVectors p) ∣ x := by
  have hXKer : x ∈ RingHom.ker (WittVector.constantCoeff : ResidueClosureWittVectors p →+* PrimeCoordinates.PrimeFieldClosure p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hXKer

def residueUnit {u : ResidueClosureWittVectors p} (hu : IsUnit u) : (PrimeCoordinates.PrimeFieldClosure p)ˣ :=
  (hu.map (WittVector.constantCoeff : ResidueClosureWittVectors p →+* PrimeCoordinates.PrimeFieldClosure p)).unit

theorem coe_residueUnit {u : ResidueClosureWittVectors p} (hu : IsUnit u) : (residueUnit hu :
    PrimeCoordinates.PrimeFieldClosure p) = u.coeff 0 := by
  simp [residueUnit, WittVector.constantCoeff_apply]

def principalUnitPart {u : ResidueClosureWittVectors p} (hu : IsUnit u) : ResidueClosureWittVectors p :=
  WittVector.teichmuller p (((residueUnit hu)⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p) * u

theorem teichmuller_mul_principalUnitPart {u : ResidueClosureWittVectors p} (hu : IsUnit u) :
    WittVector.teichmuller p (residueUnit hu : PrimeCoordinates.PrimeFieldClosure p) * principalUnitPart hu = u := by
  rw [principalUnitPart, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem principalUnitPart_coeff_zero {u : ResidueClosureWittVectors p} (hu : IsUnit u) : (principalUnitPart hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, principalUnitPart, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← coe_residueUnit hu, Units.inv_mul]

theorem p_dvd_principalUnitPart_sub_one {u : ResidueClosureWittVectors p} (hu : IsUnit u) : (p :
    ResidueClosureWittVectors p) ∣ principalUnitPart hu - 1 := by
  apply prime_dvd_of_coeff_zero_eq_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply, principalUnitPart_coeff_zero, sub_self]

theorem isUnit_principalUnitPart {u : ResidueClosureWittVectors p} (hu : IsUnit u) : IsUnit (principalUnitPart hu) :=
  ((residueUnit hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem isFrame_diagonal_mul_of_coeff_one {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → ResidueClosureWittVectors p}
    (hWitness : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) :
        IsFrame2 (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply, hWitness, one_mul,
      WittVector.constantCoeff_apply]
  unfold IsFrame2
  rw [hrows]
  exact hw

end UnitRowInvarianceOfDiagonalLaws

open UnitRowInvarianceOfDiagonalLaws in
theorem diagonal_unit_invariance : UnitRowInvarianceOfDiagonalLaws := by
  intro hNLe hVectorCard hExtensionAux hAux p _ _ W n ζ ξ κ hn hp2 hex hTorsion hT A σ _ _ _ Z w a u fibreInterpInt hw hu
  classical
  set t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ := fun α => residueUnit (hu α)
  set v : σ → ResidueClosureWittVectors p := fun α => principalUnitPart (hu α)
  have hMatrixFactor : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p)) * (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, teichmuller_mul_principalUnitPart]
  have hTeichDetUnit : IsUnit (Matrix.diagonal fun α => WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have hVDetUnit : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => isUnit_principalUnitPart (hu α)
  rw [hMatrixFactor, hVectorCard hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT _ a hTeichDetUnit
      (fun E hE => hExtensionAux hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT E a t hE) Z _ fibreInterpInt
      (isFrame_diagonal_mul_of_coeff_one (fun α => principalUnitPart_coeff_zero (hu α)) hw),
    hVectorCard hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT _ a hVDetUnit
      (fun E hE => hAux hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT E a v hE fun α =>
          p_dvd_principalUnitPart_sub_one (hu α)) Z w fibreInterpInt hw]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
