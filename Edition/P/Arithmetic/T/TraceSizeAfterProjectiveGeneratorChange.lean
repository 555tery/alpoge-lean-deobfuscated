/- Reading edition
Bounds the scaled size of a regular element’s trace polynomial using a bounded rational
expression and a compatible projective change of generators.
-/

module
public import P.Arithmetic.P.PolynomialOperationSizeBounds
public import P.Arithmetic.R.ResultantDenominatorsWithBoundedSize
public import P.Arithmetic.B.BoundedRationalBasisRepresentations
public import P.Arithmetic.A.ArithmeticTablePolynomialSizeBounds
public import P.Arithmetic.H.HeightControlledEquationTraceTables
public import P.Arithmetic.P.PolynomialDivisionSizeBounds
import all P.Arithmetic.H.HeightControlledEquationTraceTables

@[expose] public section

noncomputable section

open NumberField Polynomial
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : Good G)
  {i b : ℕ}
include hG

theorem PlaneCoordinateData.PolynomialSizeBound.trace_poly_size_le_jump {κ : Type} {L : PlaneCoordinateData κ F}
    (hL : L.PolynomialSizeBound (scaledHeightSize F J) (G^[i] b))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hShiftLift2 : L.GeneratorChangeConditions n m) {x y : K} (hxy : IsPlaneModel x y L.G)
    {η : Frame F K} (hη : η.T = L.coord2 x) {u : K} (hu : HasBoundedRationalExpression2 F J x y (G^[i] b) u)
    (hreg : η.IsIntegralOverParameter u) : (scaledHeightSize F J).doubleCoverPoly.size (η.tracePoly u) ≤ G^[i + 120] b := by
  obtain ⟨P, Q, hP, hQ, hQNonneg, hPQ⟩ := hu
  have hUpperBound11 : n ≤ G^[i] b := by
    rw [← hShiftLift2.hGSpec13.natDegree_eq3]
    exact (scaledHeightSize F J).doubleCoverPoly.natDegree_le2 hG hL.equation2
  have hmBound6 : m ≤ G^[i] b := by
    rw [← hShiftLift2.hPiSpec5.natDegree_eq3]
    exact (scaledHeightSize F J).natDegree_le2 hG hL.poly
  obtain ⟨U, D, hU, hD, hdvd, hD0⟩ := (scaledHeightSize F J).exists_coordinate_denominator2 hG hn hm
      hShiftLift2.hGSpec13 hShiftLift2.hPiSpec5 hShiftLift2.unit
    hUpperBound11 hmBound6 hL.equation2 hQ hL.poly hL.centre hL.radius hL.inverseOffset
  have hxy' : IsPlaneModel x y (L.G.map (mapRingHom (RingHom.id F))) := by simpa using hxy
  have hQMapNe2 : aevalAeval x y (Q.map (mapRingHom (RingHom.id F))) ≠ 0 := by simpa using hQNonneg
  have hDNe2 : D ≠ 0 := by simpa using hD0 F K (RingHom.id F) x y hxy' hQMapNe2
  have hEvalEq32 : aevalAeval x y (U * Q) = aeval (L.coord2 x) D := by
    obtain ⟨W, hW⟩ := hdvd
    have h := congrArg (aevalAeval x y) hW
    rw [map_sub, map_mul, map_mul, hxy.aeval_eq_zero, zero_mul, aevalAeval_C, sub_eq_zero] at h
    rw [map_mul, h, PlaneCoordinateData.coord2, PlaneCoordinateData.coordPoly3, aeval_comp]
  have hmul : aeval η.T D * u = aevalAeval x y (P * U) := by
    rw [hη, ← hEvalEq32, map_mul, map_mul, ← hPQ]
    ring
  have hStepError := Frame.tracePoly_aeval_mul hreg D
  rw [hmul, tracePoly_aevalAeval_change_generator hShiftLift2 hn hm hxy _ hη] at hStepError
  have hU4 : (scaledHeightSize F J).importedPlaneHeightTheorem.size (P * U) ≤ G^[i + 51] b :=
    (scaledHeightSize F J).importedPlaneHeightTheorem.val_prod_le_add hG (hG.up hP (by omega)) hU
  have hT : (scaledHeightSize F J).doubleCoverPoly.size (iteratedPolynomialTrace n m L.G L.π (P * U)) ≤ G^[i + 77] b :=
    (scaledHeightSize F J).bivariate_division_value_size_le hG (hG.up hUpperBound11 (by omega)) (hG.up hmBound6 (by omega))
      (hG.up hL.equation2 (by omega)) (hG.up hL.poly (by omega)) hU4
  have hLin2 : (scaledHeightSize F J).doubleCoverPoly.size (C L.ρ * X + C L.b) ≤ G^[i + 3] b :=
    (scaledHeightSize F J).doubleCoverPoly.val_add_le hG
      ((scaledHeightSize F J).doubleCoverPoly.val_prod_le_add hG (hG.up ((scaledHeightSize F J).polySize_C_le_iterate
          hG hL.radius) (by omega))
        ((scaledHeightSize F J).polySize_X_le_iterate hG))
      (hG.up ((scaledHeightSize F J).polySize_C_le_iterate hG hL.centre) (by omega))
  have hcomp : (scaledHeightSize F J).doubleCoverPoly.size ((iteratedPolynomialTrace n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) ≤
      G^[i + 81] b :=
    (scaledHeightSize F J).bounded_comp hG hT (hG.up hLin2 (by omega))
  exact hG.up (div_size_le hG hDNe2 (by rw [mul_comm]; exact hStepError.symm) hcomp
    (hG.up hD (by omega))) (by omega)

end ArithmeticCore.FrobeniusProjectiveFiltration
