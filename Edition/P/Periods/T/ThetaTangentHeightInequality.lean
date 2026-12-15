/- Reading edition
Formulates a lower bound for tangent determinant height in terms of theta point and
constant heights, with a computable error proportional to field degree.
-/

import P.Periods.S.SiegelReductionDefinitions

namespace PeriodLatticeRealization

open Transcendence.K Height Module

def ThetaTangentHeightBound (g N c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (a : V (Fin g)) y x w, CellAssignment Ω → LatticeDescription i y (thetaNullValue N Ω) → LatticeDescription i x (trivialAbelianVariety N Ω a) →
    LatticeDescription i w (tangent2 N Ω a) → (g + 1) * logHeight x + logHeight y ≤ logHeight w + c * finrank ℚ L

def ComputableHeightConstant : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ g N : ℕ, 2 * reductionConstant g ≤ N → 4 ∣ N → ThetaTangentHeightBound g N (c g N)

end PeriodLatticeRealization
