/- Reading edition
Defines continuous compatible Galois actions on torsion and families of rational maps with
a common denominator whose symplectic pairings sum to the original pairing.
-/

import P.AdditionalResults.T.ThetaTorsionActionCompatibility
import P.AdditionalResults.C.ComplexLinearityOnRationalPeriods

namespace BoundedRepresentation

open AbelianVarietyArithmetic ThetaArithmetic flagWeightsSatisfy Transcendence.K Matrix
open Hypotheses NumberField Height

structure Lw {n : Type} [Fintype n] [DecidableEq n] {M : ComplexSubfield} (E : ℚ → AlgNumbers) (θ : RatCharSpace n → AlgNumbers)
    (Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ flagWeightsSatisfy.intLattice n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, IsCompatibleTorsionAction E θ g.1 N U ∧ ∀ a : RatCharSpace n, N • a ∈ flagWeightsSatisfy.intLattice n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgNumbers, ∀ g : absoluteGaloisGroup M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure EquivariantBasisChanges {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace n') (N : ℕ) : Prop where
  lin : ∀ i, IsPeriodLinear Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, hyPolar (φ i a) (φ i b) = hyPolar a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ flagWeightsSatisfy.intLattice n, N • φ i a ∈ flagWeightsSatisfy.intLattice n'

variable {k M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {E : ℚ → AlgNumbers}
end BoundedRepresentation
