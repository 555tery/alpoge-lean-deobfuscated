/- Reading edition
Proves smooth schemes have an empty simple normal crossings boundary, that induced reduced
algorithms use non-unit centers, and that selecting affine embeddings recovers the affine
resolution algorithm.
-/

import Mathlib
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.E.EmptyBoundaryOnSmoothSchemes
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def smoothHasEmptySncBoundary : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
    (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → IsSimpleNormalCrossings q []

theorem smooth_has_empty_snc_boundary : smoothHasEmptySncBoundary.{u} := by
  intro k _ _ A q hq
  have : AlgebraicGeometry.Smooth q := hq
  exact simple_normal_crossings_nil_of_smooth q

theorem induced_reduced_has_nonunit_centers (A : PrincipalizationAlgorithm.{u}) (h : inducesBlowups A) :
    (inducedReducedAlgorithm A h).HasNonunitCenters := by
  intro k _ _ Y p _ _ _ _ D i hi
  have hi' : i < ((D.toEmbeddedData A).inducedSequence (h k Y p D)).trimUnitCenters.length := hi
  exact BlowupSequence2.trim_unit_centers_center_ne_top _ hi'

theorem with_selector_eq_affine_resolution (A : PrincipalizationAlgorithm.{u}) (h : inducesBlowups A)
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (hw : affineTotalStepsAreBlowups A hClosedEmbed hNormalCrossings2 hSmooth31) :
    (inducedReducedAlgorithm A h).withEmbeddingSelector (affineEmbeddingFamily hClosedEmbed hNormalCrossings2 hSmooth31) =
      affineResolutionAlgorithm A hClosedEmbed hNormalCrossings2 hSmooth31 hw := by
  funext k _ _ Y p _ _ _ _
  rw [EmbeddedBlowupAlgorithm.with_embedding_selector_apply, affineEmbeddingFamily_apply]
  exact inducedReducedAlgorithm_affine_eq A h hClosedEmbed hNormalCrossings2 hSmooth31 hw k Y p

end SchemeGeometry

end
