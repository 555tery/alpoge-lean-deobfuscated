/- Reading edition
Defines normalized reciprocal x-coordinates of point multiples and derives a rational
recurrence from the coordinates of a sum and a difference.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.L.LegendrePointCoordinateIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.C.Rho

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {SampleDomain : Type} [Field SampleDomain] [DecidableEq SampleDomain]

def rhoAux (e w r : SampleDomain) : SampleDomain := (2 * (1 + e * r) * (r + 1) + 4 * w * r) / (1 - e * r) ^ 2

def rho2 {l : SampleDomain} (T : (legendreCurveAt l).toAffine.Point) (j : ℕ) : SampleDomain := pointX2 T * (pointX2 (j • T))⁻¹

theorem rho_zero {l : SampleDomain} (T : (legendreCurveAt l).toAffine.Point) : rho2 T 0 = 0 := by
  simp [rho2, LegendreCoordinates.point_x_zero]

theorem rho_one_of_pointX_ne_zero {l : SampleDomain} (T : (legendreCurveAt l).toAffine.Point) (h : pointX2 T ≠ 0) : rho2 T 1 = 1 := by
  simp [rho2, h]

theorem rho_eq_zero_of_nsmul_eq_zero {l : SampleDomain} (T : (legendreCurveAt l).toAffine.Point) (j : ℕ) (h : j • T = 0) :
    rho2 T j = 0 := by
  simp [rho2, h, LegendreCoordinates.point_x_zero]

theorem normalized_reciprocal_add_sub [CharZero SampleDomain] (l : SampleDomain) (hl : l ≠ 0) (hNeZero33 : l ≠ 1) (S T : (legendreCurveAt l).toAffine.Point)
    (hT : T ≠ 0) (hTNe3 : pointX2 T ≠ 0) (hS : S ≠ 0 → pointX2 S ≠ 0) (hNonzero : pointX2 S * pointX2 T ≠ l) :
    (S + T ≠ 0 → pointX2 (S + T) ≠ 0) ∧
      pointX2 T * (pointX2 (S + T))⁻¹ + pointX2 T * (pointX2 (S - T))⁻¹ =
        rhoAux (l * (pointX2 T)⁻¹ ^ 2) (legendreA2Coeff l * (pointX2 T)⁻¹) (pointX2 T * (pointX2 S)⁻¹) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [zero_add, zero_sub, LegendreCoordinates.point_x_neg2, LegendreCoordinates.point_x_zero, inv_zero, mul_zero]
    refine ⟨fun _ => hTNe3, ?_⟩
    rw [mul_inv_cancel₀ hTNe3]
    unfold rhoAux
    norm_num
  · have hxS := hS hS0
    obtain ⟨h1, -, hp⟩ := reciprocal_add_sub_factorization SampleDomain l hl hNeZero33 S T hS0 hT hNonzero
    refine ⟨h1, ?_⟩
    have hne' : pointX2 S * pointX2 T - l ≠ 0 := sub_ne_zero.mpr hNonzero
    have hc : (pointX2 S * pointX2 T - l) ^ 2 ≠ 0 := pow_ne_zero 2 hne'
    have hsum : (pointX2 S * pointX2 T - l) ^ 2 * ((pointX2 (S + T))⁻¹ + (pointX2 (S - T))⁻¹) =
        2 * (pointX2 S + pointX2 T) * (pointX2 S * pointX2 T + l) + 4 * legendreA2Coeff l * pointX2 S * pointX2 T := by
      have h := congrArg (fun p => Polynomial.coeff p 1) hp
      rw [LegendreCoordinates.C_mul_X_sub_mul_X_sub] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C] at h
      norm_num at h
      first | linear_combination h | linear_combination -h
    have hr : (pointX2 (S + T))⁻¹ + (pointX2 (S - T))⁻¹ =
        (2 * (pointX2 S + pointX2 T) * (pointX2 S * pointX2 T + l) + 4 * legendreA2Coeff l * pointX2 S * pointX2 T) /
          (pointX2 S * pointX2 T - l) ^ 2 := by
      rw [eq_div_iff hc]; linear_combination hsum
    rw [← mul_add, hr]
    have key : 1 - l * (pointX2 T)⁻¹ ^ 2 * (pointX2 T * (pointX2 S)⁻¹) = (pointX2 S * pointX2 T - l) / (pointX2 S * pointX2 T) := by
      field_simp
      try ring
    unfold rhoAux
    rw [key]
    field_simp
    try ring

end

end CyclicIsogenyBounds.C.Rho
