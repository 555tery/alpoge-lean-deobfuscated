/- Reading edition
Defines computable height and polynomial bounds for level-eight theta constants and their
ratios, and formulates their transfer from enlarged and fixed period bounds.
-/

import P.Periods.P.PeriodRealizationHeightBoundPredicates

namespace PeriodLatticeRealization

open NumberField Height Matrix Module AbelianVarietyGalois

variable {g : ℕ}

noncomputable def thetaConstantsLevelEight (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def HasBoundedThetaHeight (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ (L : ComplexSubfield) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), thetaConstantsLevelEight Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

def HasThetaRatioPolynomials (R : List (List ℤ)) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ c c', ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧
  l.foldr (fun (a : ℤ) s => a + thetaConstantsLevelEight Ω c / thetaConstantsLevelEight Ω c' * s) 0 = 0

def ComputableEnlargedThetaBounds (P : ℕ → ℕ → Prop) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ CoordinateFamily A σ),
    P (dim A) (finrank ℚ K) → finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 A w) → IsNormalizedExponential (U := U) t u →
    ∃ (Ω : Matrix (Fin (8 * dim A)) (Fin (8 * dim A)) ℂ) (N : Matrix _ (Fin (dim A)) ℂ) (Q : Matrix _ _ ℂ),
      Transcendence.K.CellAssignment Ω ∧ (∀ z, u (Q *ᵥ N *ᵥ z) = u z) ∧
      (∀ m : _ ⊕ Fin (8 * dim A) → ℤ, u (Q *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ z, u z = 0 ↔ ∃ m : _ ⊕ Fin (8 * dim A) → ℤ, N *ᵥ z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      HasBoundedThetaHeight (H n) Ω ∧ HasThetaRatioPolynomials (R n) Ω

def ComputableFixedThetaBounds : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ CoordinateFamily A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ), finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 A w) → IsNormalizedExponential (U := U) t u → Transcendence.K.CellAssignment Ω → N.det ≠ 0 →
    (∀ z, u (N *ᵥ z) = 0 → ∃ m : _ ⊕ Fin (dim A) → ℤ, z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim A) → ℤ, n.factorial • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    HasBoundedThetaHeight (H n) Ω ∧ HasThetaRatioPolynomials (R n) Ω

def ThetaBoundTransferStatements : Prop :=
  (EnlargedPeriodBoundsExist → ∀ g d, ComputableEnlargedThetaBounds fun g' d' => g' = g ∧ d' ≤ d) ∧ (ComputableEnlargedPeriodBounds → ComputableEnlargedThetaBounds fun _ _ => True) ∧
    ∀ M C, EffectiveFixedPeriodTransfer → Computable M → Computable₂ C → UniformThetaHeightBound M C → ComputableFixedThetaBounds

end PeriodLatticeRealization
