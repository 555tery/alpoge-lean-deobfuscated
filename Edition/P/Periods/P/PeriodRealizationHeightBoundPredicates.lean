/- Reading edition
Defines degree and height bounds for enlarged period realizations and prescribed Siegel
matrices, including computable transfer principles and uniform existence statements.
-/

import P.Periods.T.ThetaNullHeightStatements
import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints

namespace PeriodLatticeRealization

open NumberField Height Matrix Module Real AbelianVarietyGalois

def EnlargedPeriodHeightBound (g M d D A : ℕ) : Prop :=
  ∀ (K : ComplexSubfield) [NumberField K] (X : AbelianVariety3 K) (S : Finset (FinitePlace6 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ CoordinateFamily X σ), finrank ℚ K ≤ d → dim X = g → (∀ w ∉ S, GoodReduction3 X w) → IsNormalizedExponential (U := U) t u →
    ∃ (L : ComplexSubfield) (_ : NumberField L) (z : AlgebraicThetaPoint (8 * g) M L) (N : Matrix _ (Fin (dim X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def EffectiveEnlargedHeightTransfer : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  ThetaHeightBound2 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) → EnlargedPeriodHeightBound g M d (D (g + M + d)) (D (g + M + d) * A)

def FixedPeriodHeightBound (g M d k D A : ℕ) : Prop :=
  ∀ (K : ComplexSubfield) [NumberField K] (X : AbelianVariety3 K) (S : Finset (FinitePlace6 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ CoordinateFamily X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, GoodReduction3 X w) → IsNormalizedExponential (U := U) t u → Transcendence.K.CellAssignment Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : ComplexSubfield) (_ : NumberField L) (z : AlgebraicThetaPoint (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def EffectiveFixedPeriodTransfer : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  ThetaHeightBound2 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    FixedPeriodHeightBound g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def EnlargedPeriodBoundsExist : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, EnlargedPeriodHeightBound g M d D A

def ComputableEnlargedPeriodBounds : Prop := ∃ (M : ℕ → ℕ) (D : ℕ → ℕ → ℕ), Computable M ∧ Computable₂ D ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d, EnlargedPeriodHeightBound g (M g) d (D g d) (D g d)

end PeriodLatticeRealization
