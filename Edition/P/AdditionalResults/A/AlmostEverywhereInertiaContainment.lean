/- Reading edition
Shows that a subgroup containing the pointwise stabilizer of finitely many algebraic
numbers contains all inertia elements outside finitely many places.
-/

import P.AdditionalResults.F.FinitelyManyExceptionalInertiaPlaces

namespace Hypotheses

open NumberField AbelianVarietyArithmetic
variable {K : ComplexSubfield}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Group Γ] {ρ : Representation R (absoluteGaloisGroup K) M} {ρ' : Representation R (absoluteGaloisGroup K) M'}
  {e : M →+ M' →+ Additive AlgNumbersˣ} {i : Γ →* absoluteGaloisGroup K}
variable [NumberField K] [Finite M] {w : FinitePlace6 K} {E : CoordinateRankEmbedding w}

theorem finite_places_inertia_not_le {N : Subgroup (absoluteGaloisGroup K)} (ho : ContainsFiniteStabilizer N) :
    {w : FinitePlace6 K | ∃ g, isInertiaAt w g ∧ g ∉ N}.Finite :=
  InertiaFiniteness.finite_places_inertia_not_le ho

end

end Hypotheses
