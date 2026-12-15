/- Reading edition
Packages a closed embedding of the ambient space into affine space with positive degree
and dimension and smooth local homogeneous equations, and states that an algorithm's
output is independent of such embeddings.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.S.SmoothLocalEquationsCriterion
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure HomogeneousAffineEmbedding {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : EmbeddingDatum k Y p) where
  degree7 : ℕ
  dim : ℕ
  toAffine : G.ambient2 ⟶ affineSpaceOverField k (ULift.{u} (Fin dim))
  degree_pos3 : 1 ≤ degree7
  hDimPos2 : 1 ≤ dim
  isClosedImmersion_toAffine : AlgebraicGeometry.IsClosedImmersion toAffine
  toAffine_comp : toAffine ≫ affineSpaceProjection k (ULift.{u} (Fin dim)) = G.ambientStructureMap
  homogeneous3 :
    HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u} (Fin dim))) toAffine degree7

namespace HomogeneousAffineEmbedding

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)} {G : EmbeddingDatum k Y p}

instance instIsClosedImmersionToAffine (P : HomogeneousAffineEmbedding G) :
    AlgebraicGeometry.IsClosedImmersion P.toAffine :=
  P.isClosedImmersion_toAffine

end HomogeneousAffineEmbedding

def EmbeddedBlowupAlgorithm.IsIndependentOfEmbedding (R : EmbeddedBlowupAlgorithm.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D D' : EmbeddingDatum k Y p),
    HomogeneousAffineEmbedding D → HomogeneousAffineEmbedding D' →
    (R k Y p D).IsSequenceIso (R k Y p D')

end SchemeGeometry

end
