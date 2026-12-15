/- Reading edition
Defines section conditions for all powers of a tuple and formulates corresponding
exceptional and global height inequalities with explicit error terms.
-/

import P.Arithmetic.E.ExplicitHeightTransferStatements

noncomputable section

namespace ArithmeticCore.HeightTransfer2

open MvPolynomial NumberField Module Height V.Vojta

variable {M r N : ℕ}

def ImportedHeightTransferSite.CombinedExplicitBoundsForm (X : ImportedHeightTransferSite M) (B : Fin r →
    MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (v : Fin N → X.K) : Prop :=
  ∃ (s : ℕ) (q : X.K), 0 < s ∧ q ≠ 0 ∧ ∀ i, X.CoordinateDomination B (m * s) (k * s) (v i ^ s * q)

def ImportedHeightTransferSite.HasAsymptoticSections (X : ImportedHeightTransferSite M) (B : Fin r →
    MvPolynomial (Fin (M + 1)) ℤ) (a b : ℕ) (v : Fin N → X.K) : Prop :=
  ∀ t, X.CombinedExplicitBoundsForm B (a * t) (b * t + 1) fun i => v i ^ t

def CombinedBoundsToCommonSectionMultiplier : Prop := ∀ (M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M +
    1)) ℤ) (e : Fin r → ℕ) (X : ImportedHeightTransferSite M)
  (v : Fin N → X.K), (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → X.CombinedExplicitBoundsForm B m k v →
    ∃ q ≠ (0 : X.K), ∀ i, X.CoordinateDomination B (m + 1) (k + (X.n + 1)) (v i * q)

variable (G : ℕ → ℕ)

def AsymptoticExceptionalHeightInequality : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ImportedHeightTransferSite M), Data2 g B e p → X.Size2 g → a + b ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → (X.HasAsymptoticSections B a b fun i => aeval X.x (p i)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises2 X.x y →
    Exceptional2 (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      (a + 1 / (g + 1) : ℝ) * (count2 B e y + Real.log |(discr F : ℝ)|) + (b + 1 / (g + 1) : ℝ) * logHeight y +
        G (g + finrank ℚ F)

def AsymptoticGlobalHeightInequality : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ), Data2 g B e p → a + b ≤ g →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : ImportedHeightTransferSite M, 0 < X.n → Specialises2 X.x y → (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      X.HasAsymptoticSections B a b fun i => aeval X.x (p i)) →
    logHeight (fun i => aeval y (p i)) ≤ (a + 1 / (g + 1) : ℝ) * (count2 B e y + Real.log |(discr F : ℝ)|) +
      (b + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def ExplicitAsymptoticHeightBounds : Prop := Computable (jump2 const) ∧ AsymptoticExceptionalHeightInequality
    (jump2 const) ∧ AsymptoticGlobalHeightInequality (jump2 const)

end ArithmeticCore.HeightTransfer2
