/- Reading edition
Defines Galois actions on rational characteristics modulo the integer lattice and requires
level four theta coordinates to transform equivariantly up to nonzero scalars.
-/

import P.AdditionalResults.T.TorusAndGaloisProjStructures
import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev GaloisTorsionAction (L : ComplexSubfield) (n : Type) := absoluteGaloisGroup L →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)

def IsThetaCompatibleAction {L : ComplexSubfield} (E : ℚ → AlgNumbers) (θ : RatCharSpace n → AlgNumbers) (Φ : GaloisTorsionAction L n) : Prop :=
  ∀ τ (a a' : RatCharSpace n), Φ τ a = a' → ∃ c : AlgNumbers, c ≠ 0 ∧ (fun b => τ.1 (levelThetaCoord 4 E θ a b)) = c • levelThetaCoord 4 E θ a'

end diagonalEqualizer.K

end
