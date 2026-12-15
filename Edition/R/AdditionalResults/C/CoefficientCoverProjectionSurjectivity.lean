/- Reading edition
Deduces surjectivity of the coefficient cover projection from the existence of an adapted
coordinate cover for a standard resolution problem.
-/

import Mathlib
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace CoordinateCoverResolutionEquations

theorem coefficient_cover_projection_surjective (T : ResolutionProblem.{u}) (hWitness : T.IsStandard)
    (h : ∃ D : CoordinateCoverResolution.CoordinateCoverData T,
      CoordinateCoverResolution.IsAdaptedCoordinateCover T D hWitness.locallyOfFiniteType (problemCoefficientIdeal T hWitness) (problemCoefficientWeight T)) :
    Surjective (coefficientCoverProjection T hWitness) := by
  have hc := (coefficient_cover_adapted T hWitness h).covers
  rw [projection_eq_open_coproduct_map]
  exact surjective_open_coproduct_map T.scheme (coefficientCover T hWitness).opens hc

end CoordinateCoverResolutionEquations

end SchemeGeometry
