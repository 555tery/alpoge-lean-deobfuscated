/- Reading edition
Defines compatibility of a map between rational character spaces by requiring a complex
matrix to intertwine the corresponding period maps.
-/

import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace BoundedRepresentation

open AbelianVarietyArithmetic flagWeightsSatisfy Transcendence.K Matrix
open Hypotheses NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def IsPeriodLinear (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : RatCharSpace n → RatCharSpace n') : Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, remaining_condition Ω' (withTensor (φ a)) = N *ᵥ remaining_condition Ω (withTensor a)

end

end BoundedRepresentation
