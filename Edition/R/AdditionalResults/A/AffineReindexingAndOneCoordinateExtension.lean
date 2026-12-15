/- Reading edition
Constructs affine space reindexing isomorphisms and uses a block inclusion to extend an
affine ambient scheme by one coordinate while preserving its structure map.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.S.SmoothLocalEquationsCriterion
import R.AdditionalResults.S.SmoothLocalEquationTransport
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.A.AffineOriginAndBlockInclusionIdeals
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.H.HomogeneousAffineEmbeddings
import R.AdditionalResults.A.AffineCoordinateBlockClosedImmersions
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.B.BlowupSequenceIsoInvariance

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem reindex_symm_comp_reindex {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e.symm : m → n) S ≫ AffineSpace.reindex (e : n → m) S =
      𝟙 (AffineSpace n S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

private theorem reindex_comp_reindex_symm {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e : n → m) S ≫ AffineSpace.reindex (e.symm : m → n) S =
      𝟙 (AffineSpace m S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

def affineSpaceReindexIso {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace n S ≅ AffineSpace m S where
  hom := AffineSpace.reindex (e.symm : m → n) S
  inv := AffineSpace.reindex (e : n → m) S
  hom_inv_id := reindex_symm_comp_reindex e S
  inv_hom_id := reindex_comp_reindex_symm e S

@[simp]
theorem affine_reindex_iso_hom {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affineSpaceReindexIso e S).hom = AffineSpace.reindex (e.symm : m → n) S := rfl

@[simp]
theorem affine_reindex_iso_inv {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affineSpaceReindexIso e S).inv = AffineSpace.reindex (e : n → m) S := rfl

theorem reindex_iso_hom_comp_projection {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affineSpaceReindexIso e S).hom ≫ (AffineSpace m S ↘ S) = (AffineSpace n S ↘ S) := by
  simp [affineSpaceReindexIso, AffineSpace.reindex]

theorem reindex_iso_hom_comp_projection_assoc2 {n m : Type u} (e : n ≃ m) (S : Scheme.{u})
    {Z : Scheme.{u}} (g : S ⟶ Z) :
    (affineSpaceReindexIso e S).hom ≫ (AffineSpace m S ↘ S) ≫ g = (AffineSpace n S ↘ S) ≫ g := by
  rw [← Category.assoc, reindex_iso_hom_comp_projection]

theorem reindex_iso_hom_comp_field_projection (k : Type u) [Field k] {n m : Type u} (e : n ≃ m) :
    (affineSpaceReindexIso e (Spec (CommRingCat.of k))).hom ≫ affineSpaceProjection k m =
      affineSpaceProjection k n := by
  exact reindex_iso_hom_comp_projection e (Spec (CommRingCat.of k))

theorem reindex_field_projection_assoc (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) {Z : Scheme.{u}} (g : Spec (CommRingCat.of k) ⟶ Z) :
    (affineSpaceReindexIso e (Spec (CommRingCat.of k))).hom ≫ affineSpaceProjection k m ≫ g =
      affineSpaceProjection k n ≫ g := by
  rw [← Category.assoc, reindex_iso_hom_comp_field_projection]

def uliftFinSumOneEquivSucc (n : ℕ) : ULift.{u, 0} (Fin n ⊕ Fin 1) ≃ ULift.{u, 0} (Fin (n + 1)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

def ambientSuccInclusion {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : EmbeddingDatum k Y p) (n : ℕ)
    (φ : G.ambient2 ≅ affineSpaceOverField k (ULift.{u, 0} (Fin n))) :
    G.ambient2 ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin (n + 1))) :=
  φ.hom ≫ leftBlockInclusion k n 1 ≫
    (affineSpaceReindexIso (uliftFinSumOneEquivSucc.{u} n) (Spec (CommRingCat.of k))).hom

theorem ambient_succ_isClosedImmersion {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : EmbeddingDatum k Y p) (n : ℕ)
    (φ : G.ambient2 ≅ affineSpaceOverField k (ULift.{u, 0} (Fin n))) :
    AlgebraicGeometry.IsClosedImmersion (ambientSuccInclusion G n φ) := by
  have h : AlgebraicGeometry.IsClosedImmersion
      (φ.hom ≫ leftBlockInclusion k n 1 ≫
        (affineSpaceReindexIso (uliftFinSumOneEquivSucc.{u} n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  exact h

theorem ambient_succ_comp_projection {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : EmbeddingDatum k Y p) (n : ℕ)
    (φ : G.ambient2 ≅ affineSpaceOverField k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ affineSpaceProjection k (ULift.{u, 0} (Fin n)) = G.ambientStructureMap) :
    ambientSuccInclusion G n φ ≫ affineSpaceProjection k (ULift.{u, 0} (Fin (n + 1))) =
      G.ambientStructureMap := by
  have h : ambientSuccInclusion G n φ =
      φ.hom ≫ leftBlockInclusion k n 1 ≫
        (affineSpaceReindexIso (uliftFinSumOneEquivSucc.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [h]
  simp only [Category.assoc]
  rw [reindex_iso_hom_comp_field_projection, left_block_inclusion_over_base, hφ]

theorem ambient_succ_coordinate_cut (hSmooth31 : AffineSpaceProjectionSmooth.{u}) {k : Type u}
    [Field k] [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}
    (G : EmbeddingDatum k Y p) (n : ℕ)
    (φ : G.ambient2 ≅ affineSpaceOverField k (ULift.{u, 0} (Fin n))) :
    HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin (n + 1))))
      (ambientSuccInclusion G n φ) 1 := by
  have h1 : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin n ⊕ Fin 1)))
      (leftBlockInclusion k n 1) 1 := smooth_coordinates_leftBlockInclusion hSmooth31 k n 1
  have h2 : HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin (n + 1))))
      (leftBlockInclusion k n 1 ≫
        (affineSpaceReindexIso (uliftFinSumOneEquivSucc.{u} n) (Spec (CommRingCat.of k))).hom) 1 :=
    h1.postcomp_iso (affineSpaceReindexIso (uliftFinSumOneEquivSucc.{u} n) (Spec (CommRingCat.of k)))
      (affineSpaceProjection k (ULift.{u, 0} (Fin (n + 1))))
      (reindex_iso_hom_comp_field_projection k (uliftFinSumOneEquivSucc.{u} n))
  have hExpansion : ambientSuccInclusion G n φ =
      φ.hom ≫ leftBlockInclusion k n 1 ≫
        (affineSpaceReindexIso (uliftFinSumOneEquivSucc.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [hExpansion]
  exact h2.precomp_iso φ

def affineLiftOfAmbientIso (hSmooth31 : AffineSpaceProjectionSmooth.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (G : EmbeddingDatum k Y p) (n : ℕ)
    (φ : G.ambient2 ≅ affineSpaceOverField k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ affineSpaceProjection k (ULift.{u, 0} (Fin n)) = G.ambientStructureMap) :
    HomogeneousAffineEmbedding G where
  degree7 := 1
  dim := n + 1
  toAffine := ambientSuccInclusion G n φ
  degree_pos3 := le_rfl
  hDimPos2 := Nat.succ_le_succ (Nat.zero_le n)
  isClosedImmersion_toAffine := ambient_succ_isClosedImmersion G n φ
  toAffine_comp := ambient_succ_comp_projection G n φ hφ
  homogeneous3 := ambient_succ_coordinate_cut hSmooth31 G n φ

def affineEmbeddingDatumLift (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY] :
    HomogeneousAffineEmbedding (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) :=
  affineLiftOfAmbientIso hSmooth31 (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) ((hClosedEmbed k Y hDimY).choose)
    (Iso.refl _) (by exact Category.id_comp _)

end SchemeGeometry

end
