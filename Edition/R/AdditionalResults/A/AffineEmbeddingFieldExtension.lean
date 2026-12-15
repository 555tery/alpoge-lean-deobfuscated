/- Reading edition
Constructs an isomorphism between base-changed affine space and affine space over the
extension field, then uses it to equip base-changed embeddings with homogeneous affine
data.
-/

import Mathlib
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.A.AffineReindexingAndOneCoordinateExtension
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.H.HomogeneousAffineEmbeddings
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem exists_affine_space_base_change_iso (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    ∃ e : baseChange2 (affineSpaceProjection k n) K ≅ affineSpaceOverField K n,
      e.hom ≫ affineSpaceProjection K n = baseChangeStructureMap (affineSpaceProjection k n) K := by
  have h1 : IsPullback (baseChangeProjection (affineSpaceProjection k n) K)
      (baseChangeStructureMap (affineSpaceProjection k n) K) (affineSpaceProjection k n)
      (fieldExtensionMap k K) := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (AlgebraicGeometry.AffineSpace.map n (fieldExtensionMap k K))
      (affineSpaceProjection K n) (affineSpaceProjection k n) (fieldExtensionMap k K) :=
    AlgebraicGeometry.AffineSpace.isPullback_map (n := n) (fieldExtensionMap k K)
  exact ⟨h1.isoIsPullback _ _ h2, h1.isoIsPullback_hom_snd _ _ h2⟩

def affineSpaceBaseChangeIso (k K : Type u) [Field k] [Field K] [Algebra k K] (n : Type u) :
    baseChange2 (affineSpaceProjection k n) K ≅ affineSpaceOverField K n :=
  (exists_affine_space_base_change_iso k K n).choose

@[simp]
theorem affine_space_base_change_iso_proj (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    (affineSpaceBaseChangeIso k K n).hom ≫ affineSpaceProjection K n =
      baseChangeStructureMap (affineSpaceProjection k n) K :=
  (exists_affine_space_base_change_iso k K n).choose_spec

theorem affine_space_base_change_proj_assoc (k K : Type u) [Field k] [Field K]
    [Algebra k K] (n : Type u) {Z : Scheme.{u}} (g : Spec (CommRingCat.of K) ⟶ Z) :
    (affineSpaceBaseChangeIso k K n).hom ≫ affineSpaceProjection K n ≫ g =
      baseChangeStructureMap (affineSpaceProjection k n) K ≫ g := by
  rw [← Category.assoc, affine_space_base_change_iso_proj]

private theorem base_change_ambient_eq_affine_space
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    (hKerEq14 : SupportContainsNoComponent
      (Scheme.Hom.ker ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).baseChangeEmbedding K)))
    (hBaseChangeSpec : IsSimpleNormalCrossings
      (baseChangeStructureMap (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).ambientStructureMap K) []) :
    ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).baseChangeDatum K hKerEq14 hBaseChangeSpec).ambient2 =
      baseChange2 (affineSpaceProjection k (ULift.{u, 0} (Fin (hClosedEmbed k Y hDimY).choose))) K :=
  rfl

def baseChangeAmbientIso
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    (hKerEq14 : SupportContainsNoComponent
      (Scheme.Hom.ker ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).baseChangeEmbedding K)))
    (hBaseChangeSpec : IsSimpleNormalCrossings
      (baseChangeStructureMap (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).ambientStructureMap K) []) :
    ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).baseChangeDatum K hKerEq14 hBaseChangeSpec).ambient2 ≅
      affineSpaceOverField K (ULift.{u, 0} (Fin (hClosedEmbed k Y hDimY).choose)) :=
  eqToIso (base_change_ambient_eq_affine_space hClosedEmbed hNormalCrossings2 hSmooth31 k K Y hDimY hKerEq14 hBaseChangeSpec) ≪≫
    affineSpaceBaseChangeIso k K (ULift.{u, 0} (Fin (hClosedEmbed k Y hDimY).choose))

private theorem base_change_ambient_iso_proj
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    (hKerEq14 : SupportContainsNoComponent
      (Scheme.Hom.ker ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).baseChangeEmbedding K)))
    (hBaseChangeSpec : IsSimpleNormalCrossings
      (baseChangeStructureMap (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).ambientStructureMap K) []) :
    (baseChangeAmbientIso hClosedEmbed hNormalCrossings2 hSmooth31 k K Y hDimY hKerEq14 hBaseChangeSpec).hom ≫
        affineSpaceProjection K (ULift.{u, 0} (Fin (hClosedEmbed k Y hDimY).choose)) =
      ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).baseChangeDatum K hKerEq14 hBaseChangeSpec).ambientStructureMap := by
  have h2 : (affineSpaceBaseChangeIso k K (ULift.{u, 0} (Fin (hClosedEmbed k Y hDimY).choose))).hom ≫
      affineSpaceProjection K (ULift.{u, 0} (Fin (hClosedEmbed k Y hDimY).choose)) =
      ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).baseChangeDatum K hKerEq14 hBaseChangeSpec).ambientStructureMap :=
    affine_space_base_change_iso_proj k K _
  have h3 : (𝟙 (baseChange2 (affineSpaceProjection k (ULift.{u, 0} (Fin (hClosedEmbed k Y hDimY).choose))) K) ≫
        (affineSpaceBaseChangeIso k K (ULift.{u, 0} (Fin (hClosedEmbed k Y hDimY).choose))).hom) ≫
      affineSpaceProjection K (ULift.{u, 0} (Fin (hClosedEmbed k Y hDimY).choose)) =
      ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).baseChangeDatum K hKerEq14 hBaseChangeSpec).ambientStructureMap := by
    rw [Category.id_comp]
    exact h2
  exact h3

def baseChangeAffineEmbeddingLift
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    (hKerEq14 : SupportContainsNoComponent
      (Scheme.Hom.ker ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).baseChangeEmbedding K)))
    (hBaseChangeSpec : IsSimpleNormalCrossings
      (baseChangeStructureMap (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).ambientStructureMap K) []) :
    HomogeneousAffineEmbedding
      ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).baseChangeDatum K hKerEq14 hBaseChangeSpec) :=
  affineLiftOfAmbientIso hSmooth31
    ((affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).baseChangeDatum K hKerEq14 hBaseChangeSpec)
    (hClosedEmbed k Y hDimY).choose
    (baseChangeAmbientIso hClosedEmbed hNormalCrossings2 hSmooth31 k K Y hDimY hKerEq14 hBaseChangeSpec)
    (base_change_ambient_iso_proj hClosedEmbed hNormalCrossings2 hSmooth31 k K Y hDimY hKerEq14 hBaseChangeSpec)

end SchemeGeometry

end
