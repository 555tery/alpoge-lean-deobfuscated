/- Reading edition
Defines the statement that theta point heights over number fields are bounded by g+ε times
the normalized log conductor and discriminant, uniformly in degree and good reduction
data.
-/

import P.Periods.T.ThetaNullHeightStatements
import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints

namespace PeriodLatticeRealization

open NumberField Height Matrix Module Real AbelianVarietyGalois

def uniformHeightBoundStatement : Prop := ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k : ℕ, k ≠ 0 → ∃ (D : ℕ) (C : ℝ),
  ∀ (K : ComplexSubfield) [NumberField K] (X : AbelianVariety3 K) (S : Finset (FinitePlace6 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ CoordinateFamily X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, GoodReduction3 X w) → IsNormalizedExponential (U := U) t u → Transcendence.K.CellAssignment Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : ComplexSubfield) (_ : NumberField L) (z : AlgebraicThetaPoint (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      2 * (logHeight z.y / finrank ℚ L) ≤
        (g + ε) * ((∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K) + C

end PeriodLatticeRealization
