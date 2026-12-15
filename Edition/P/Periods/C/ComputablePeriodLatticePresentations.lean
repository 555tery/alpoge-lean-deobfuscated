/- Reading edition
Defines when a lattice admits a period matrix with bounded theta height and theta ratio
relations, the existence of computable such presentations, and the implication from
effective tangent bounds.
-/

import P.Periods.E.EndomorphismRingsAndPeriodLattices
import P.Periods.E.EffectiveThetaConstantBounds

namespace PeriodLatticeRealization

open Matrix

def BoundedPeriodPresentation {g : ℕ} (H : ℕ) (R : List (List ℤ)) (Λ : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, Transcendence.K.CellAssignment Ω ∧ N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ periodLattice3 Ω) ∧
    (∀ z ∈ periodLattice3 Ω, H.factorial • N *ᵥ z ∈ Λ) ∧ HasBoundedThetaHeight H Ω ∧ HasThetaRatioPolynomials R Ω

def ComputablePeriodPresentations : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, HoldsForBoundedPeriodLattices n (BoundedPeriodPresentation (H n) (R n))

def TangentImpliesPeriodPresentations : Prop := HeightFunctions.IsEffective → ComputablePeriodPresentations ∧ FinitelyManyPeriodLattices

end PeriodLatticeRealization
