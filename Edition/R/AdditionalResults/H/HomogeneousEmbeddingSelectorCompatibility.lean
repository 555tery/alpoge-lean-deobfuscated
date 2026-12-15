/- Reading edition
Packages embedding selectors with homogeneous affine data before and after field extension
and derives field extension compatibility for embedding-independent algorithms.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.F.FlatBaseChangeOfBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.A.AffineEmbeddingFieldExtension
import R.AdditionalResults.A.AffineReindexingAndOneCoordinateExtension
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.C.ComponentAvoidanceUnderFlatPullback
import R.AdditionalResults.H.HomogeneousAffineEmbeddings
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure HomogeneousEmbeddingSelector where
  embeddingData4 : EmbeddingSelector.{u}
  embeddingDatum : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], HomogeneousAffineEmbedding (embeddingData4 k Y p)
  ker_baseChange : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    (hKerEq14 : SupportContainsNoComponent (Scheme.Hom.ker ((embeddingData4 k Y p).baseChangeEmbedding K)))
    (hNormalCrossings2 : IsSimpleNormalCrossings (baseChangeStructureMap (embeddingData4 k Y p).ambientStructureMap K) []),
    HomogeneousAffineEmbedding ((embeddingData4 k Y p).baseChangeDatum K hKerEq14 hNormalCrossings2)

theorem field_extension_compatible_selector (R : EmbeddedBlowupAlgorithm.{u})
    (C : HomogeneousEmbeddingSelector.{u}) (hinv : R.IsIndependentOfEmbedding)
    (hField : R.IsFieldExtensionCompatible)
    (hNormalCrossings2 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → IsSimpleNormalCrossings q []) :
    IsFieldExtensionCompatible (R.withEmbeddingSelector C.embeddingData4) := by
  intro k _ _ Y p _ _ _ _ K _ _ _ _ _
  have hLocallyFiniteType6 : AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructureMap p K) :=
    locally_finite_type_base_change p K
  have hBaseChangeQC : AlgebraicGeometry.QuasiCompact (baseChangeStructureMap p K) :=
    quasi_compact_base_change p K
  have hBaseChangeSpec : IsSimpleNormalCrossings
      (baseChangeStructureMap (C.embeddingData4 k Y p).ambientStructureMap K)
      ([] : List (baseChange2 (C.embeddingData4 k Y p).ambientStructureMap K).IdealSheafData) :=
    hNormalCrossings2 K (baseChange2 (C.embeddingData4 k Y p).ambientStructureMap K)
      (baseChangeStructureMap (C.embeddingData4 k Y p).ambientStructureMap K)
      (EmbeddingDatum.smooth_base_change_ambient (C.embeddingData4 k Y p) K)
  have hsq : IsPullback (baseChangeProjection p K) ((C.embeddingData4 k Y p).baseChangeEmbedding K)
      (C.embeddingData4 k Y p).emb (baseChangeProjection (C.embeddingData4 k Y p).ambientStructureMap K) :=
    (EmbeddingDatum.is_pullback_base_change_embedding (C.embeddingData4 k Y p) K).flip
  have hFlat3 : AlgebraicGeometry.Flat (baseChangeProjection (C.embeddingData4 k Y p).ambientStructureMap K) :=
    inferInstance
  have hEmbQC : AlgebraicGeometry.QuasiCompact (C.embeddingData4 k Y p).emb := inferInstance
  have hRestrictQC : AlgebraicGeometry.QuasiCompact ((C.embeddingData4 k Y p).baseChangeEmbedding K) :=
    quasi_compact_of_pullback hsq
  have hKerProperty : SupportContainsNoComponent (Scheme.Hom.ker ((C.embeddingData4 k Y p).baseChangeEmbedding K)) := by
    rw [ker_eq_comap_of_flat_pullback hsq]
    exact SupportContainsNoComponent.comap_of_flat2 (C.embeddingData4 k Y p).kernel_eq _
  exact IsSequencePullback.of_source_iso (hField k Y p (C.embeddingData4 k Y p) K hKerProperty hBaseChangeSpec)
    (hinv K (baseChange2 p K) (baseChangeStructureMap p K)
      ((C.embeddingData4 k Y p).baseChangeDatum K hKerProperty hBaseChangeSpec)
      (C.embeddingData4 K (baseChange2 p K) (baseChangeStructureMap p K))
      (C.ker_baseChange k Y p K hKerProperty hBaseChangeSpec)
      (C.embeddingDatum K (baseChange2 p K) (baseChangeStructureMap p K)))

def homogeneousAffineEmbeddingSelector (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hBoundary5 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    HomogeneousEmbeddingSelector.{u} where
  embeddingData4 := affineEmbeddingFamily hClosedEmbed hBoundary5 hSmooth31
  embeddingDatum := fun k _ _ Y p _ _ _ _ => affineEmbeddingDatumLift hClosedEmbed hBoundary5 hSmooth31 k Y p
  ker_baseChange := fun k _ _ Y p _ _ _ _ K _ _ _ hKerEq14 hBaseChangeSpec =>
    baseChangeAffineEmbeddingLift hClosedEmbed hBoundary5 hSmooth31 k K Y p hKerEq14 hBaseChangeSpec

@[simp]
theorem homogeneous_affine_selector_eq (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hBoundary5 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    (homogeneousAffineEmbeddingSelector hClosedEmbed hBoundary5 hSmooth31).embeddingData4 = affineEmbeddingFamily hClosedEmbed hBoundary5 hSmooth31 :=
  rfl

end SchemeGeometry

end
