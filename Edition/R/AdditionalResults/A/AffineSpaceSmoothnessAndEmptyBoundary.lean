/- Reading edition
Identifies the affine space projection with the spectrum map induced by polynomial
constants to establish smoothness and verifies simple normal crossings for the empty
boundary.
-/

import Mathlib
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem smooth_mv_polynomial_algebra (k : Type u) [Field k] (n : ℕ) :
    Algebra.Smooth k (MvPolynomial (ULift.{u} (Fin n)) k) :=
  ⟨inferInstance, inferInstance⟩

private theorem smooth_mv_polynomial_algebra_map (k : Type u) [Field k] (n : ℕ) :
    RingHom.Smooth (algebraMap k (MvPolynomial (ULift.{u} (Fin n)) k)) :=
  RingHom.smooth_algebraMap.mpr (smooth_mv_polynomial_algebra k n)

private theorem spec_iso_inv_comp_projection (k : Type u) [Field k] (n : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).inv ≫
        affineSpaceProjection k (ULift.{u} (Fin n)) =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k)) :=
  AffineSpace.SpecIso_inv_over _

private theorem projection_eq_spec_iso_comp_map (k : Type u) [Field k] (n : ℕ) :
    affineSpaceProjection k (ULift.{u} (Fin n)) =
      (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k)) := by
  rw [← spec_iso_inv_comp_projection k n, Iso.hom_inv_id_assoc]

theorem affine_space_projection_smooth : AffineSpaceProjectionSmooth.{u} := by
  intro k _ n
  have hC : AlgebraicGeometry.Smooth
      (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k))) :=
    (AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @AlgebraicGeometry.Smooth)).mpr (smooth_mv_polynomial_algebra_map k n)
  rw [projection_eq_spec_iso_comp_map k n]
  infer_instance

theorem affine_space_empty_boundary_snc : AffineSpaceEmptyBoundarySNC.{u} := by
  intro k _ n
  refine ⟨by simp, fun x => ⟨⊤, trivial, n,
    ⟨(⊤ : (affineSpaceOverField k (ULift.{u} (Fin n))).Opens).ι, rfl, ?_⟩,
    fun _ => none, by simp, by simp, by simp⟩⟩
  infer_instance

end SchemeGeometry
