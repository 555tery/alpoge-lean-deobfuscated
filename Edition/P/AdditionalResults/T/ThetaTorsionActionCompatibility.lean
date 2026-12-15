/- Reading edition
Defines when a rational linear map preserves the lattice and realizes a field map on theta
values and pairing exponentials at torsion points.
-/

import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.A.AbelianVarietiesAndGeometricPoints
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules

namespace ThetaArithmetic

open AbelianVarietyArithmetic Height Torsion5 Transcendence.K Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def IsCompatibleTorsionAction {k : Type} [Field k] (E : ℚ → k) (θ : RatCharSpace n → k) (g : k → k) (N : ℕ)
    (U : RatCharSpace n →ₗ[ℚ] RatCharSpace n) : Prop :=
  (∀ l ∈ intLattice n, U l ∈ intLattice n) ∧ ∀ a, N • a ∈ intLattice n → g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ intLattice n → g (E (hyPolar a b)) = E (hyPolar (U a) (U b))

end

end ThetaArithmetic
