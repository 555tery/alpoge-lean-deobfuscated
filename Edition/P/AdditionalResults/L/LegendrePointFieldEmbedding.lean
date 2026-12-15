/- Reading edition
Constructs an injective additive map on Legendre curve points induced by a field
homomorphism and verifies its action on affine coordinates.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.W.WeierstrassCoordinatePointMaps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.C

open WeierstrassCurve.Affine CyclicIsogenyBounds.C.CoordinateMaps2

theorem exists_injective_legendre_point_map : CyclicIsogenyBounds.C.PointMapInjective := by
  intro baseField TargetField _ _ _ _ _ φ l
  have hW : (legendreCurveAt l).toAffine.map φ = (legendreCurveAt (φ l)).toAffine := by
    ext <;> simp [legendreCurveAt, legendreA2Coeff]
  have hNonsingMap : ∀ x y : baseField, (legendreCurveAt l).toAffine.Nonsingular x y →
      (legendreCurveAt (φ l)).toAffine.Nonsingular (φ x) ((fun _ y => φ y) x y) := by
    intro x y h
    rw [← hW]
    exact ((legendreCurveAt l).toAffine.map_nonsingular φ.injective x y).2 h
  have hneg : ∀ x y : baseField, (fun _ y => φ y) x ((legendreCurveAt l).toAffine.negY x y) =
      (legendreCurveAt (φ l)).toAffine.negY (φ x) ((fun _ y => φ y) x y) := by
    intro x y
    rw [← hW]
    exact ((legendreCurveAt l).toAffine.map_negY φ x y).symm
  have hEquationMap : ∀ x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2 : baseField, (legendreCurveAt l).toAffine.Equation x1 theta_mem_projective_cone →
      (legendreCurveAt l).toAffine.Equation scaled_C_zero_add_beta_le_C_zero_aux y2 → ¬(x1 = scaled_C_zero_add_beta_le_C_zero_aux ∧ theta_mem_projective_cone = (legendreCurveAt l).toAffine.negY scaled_C_zero_add_beta_le_C_zero_aux y2) →
      (legendreCurveAt (φ l)).toAffine.slope (φ x1) (φ scaled_C_zero_add_beta_le_C_zero_aux) ((fun _ y => φ y) x1 theta_mem_projective_cone) ((fun _ y => φ y) scaled_C_zero_add_beta_le_C_zero_aux y2) =
        φ ((legendreCurveAt l).toAffine.slope x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2) := by
    intro x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2 _ _ _
    rw [← hW]
    exact (legendreCurveAt l).toAffine.map_slope φ x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2
  have hAddX : ∀ x1 scaled_C_zero_add_beta_le_C_zero_aux t : baseField, φ ((legendreCurveAt l).toAffine.addX x1 scaled_C_zero_add_beta_le_C_zero_aux t) =
      (legendreCurveAt (φ l)).toAffine.addX (φ x1) (φ scaled_C_zero_add_beta_le_C_zero_aux) (φ t) := by
    intro x1 scaled_C_zero_add_beta_le_C_zero_aux t
    rw [← hW]
    exact ((legendreCurveAt l).toAffine.map_addX φ x1 scaled_C_zero_add_beta_le_C_zero_aux t).symm
  have hAddY : ∀ x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone t : baseField,
      (fun _ y => φ y) ((legendreCurveAt l).toAffine.addX x1 scaled_C_zero_add_beta_le_C_zero_aux t) ((legendreCurveAt l).toAffine.addY x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone t) =
        (legendreCurveAt (φ l)).toAffine.addY (φ x1) (φ scaled_C_zero_add_beta_le_C_zero_aux) ((fun _ y => φ y) x1 theta_mem_projective_cone) (φ t) := by
    intro x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone t
    rw [← hW]
    exact ((legendreCurveAt l).toAffine.map_addY φ x1 theta_mem_projective_cone scaled_C_zero_add_beta_le_C_zero_aux t).symm
  have hInj13 : ∀ x : baseField, Function.Injective ((fun _ y => φ y) x) := fun _ => φ.injective
  refine ⟨AddMonoidHom.mk' (mapPoint2 φ (fun _ y => φ y) hNonsingMap)
      (mapPoint_add φ (fun _ y => φ y) φ hNonsingMap hneg φ.injective hInj13 hEquationMap hAddX hAddY),
    mapPoint_injective φ (fun _ y => φ y) hNonsingMap φ.injective hInj13, fun x y h => ⟨hNonsingMap x y h, rfl⟩⟩

end CyclicIsogenyBounds.C
