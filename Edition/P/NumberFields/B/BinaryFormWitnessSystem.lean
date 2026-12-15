/- Reading edition
Defines a polynomial witness system attached to a binary form, a height threshold, and the
conditional statement producing small solutions, then combines bound and transfer
hypotheses into growth conclusions.
-/

import P.NumberFields.N.NumberFieldWittVanishingReductions
import P.NumberFields.L.LatticeBoundsAndMultilinearInterpolation

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination Module
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

abbrev witnessIndex (r : ℕ) : Type := Fin 10 ⊕ Fin (r ^ 2 + 1)

def auxiliaryPolynomialSystem {R : Type} [CommRing R] (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) :
    Fin 5 → MvPolynomial (witnessIndex r) R :=
  ![C (s₀ ^ r) * rename ![.inl 0, .inl 1] G - X (.inl 2) ^ r * X (.inl 3),
    C n₀ * rename ![.inl 0, .inl 1] G - (∏ j, X (.inr j) ^ ex r j) * X (.inl 6),
    X (.inl 4) * X (.inl 2) + X (.inl 5) * X (.inl 7) - C s₀,
    X (.inl 7) - X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1),
    X (.inl 8) * X (.inl 0) + X (.inl 9) * X (.inl 1) - C M]

def shearPolynomial {R : Type} [CommRing R] (j : ℕ) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C (j : R) * X 1, X 1] G

structure FactorizationDataConditions {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (h N A o : ℝ)
    (z : witnessIndex r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (auxiliaryPolynomialSystem r K G s₀ n₀ M i) = 0
  lead : eval ![0, 1] G ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  hHeightBounds : r * logHouse s₀ ≤ o ∧ logHouse n₀ ≤ o ∧ logHouse M ≤ o ∧ ∀ i, logHouse (G.coeff i) ≤ o
  range : 0 ≤ A ∧ A ≤ q * h + o
  point : logHouse (z (.inl 0)) ≤ h + o ∧ logHouse (z (.inl 1)) ≤ h + o ∧ h - o ≤ logNorm2 (z (.inl 0))
  unit : r * logHouse (z (.inl 2)) ≤ q * h - A + o ∧ logHouse (z (.inl 3)) ≤ A + o
  auxiliary_structure_of_components : K * (h - o) + ((1 - 2 / r) * A - N - o) ≤ logNorm2 (z (.inl 7))
  all : ∀ l, logHouse (z l) ≤ (K + q + 1) * (h + o)

def heightThreshold7 (q r : ℕ) (F : Type) [Field F] [NumberField F] (H : ℝ) : ℝ :=
  100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (finrank ℚ F) + logRootDiscriminant F))

def WitnessSystemExistence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ) (a b : 𝓞 F), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 → eval ![a, b] G ≠ 0 →
    heightThreshold7 q r F H ≤ StatementData.ht ((a : F) / b) →
    ∃ (j : ℕ) (A : ℝ) (z : witnessIndex r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
      FactorizationDataConditions q r K (shearPolynomial j G) (StatementData.ht ((a : F) / b)) (binaryFormRadical q G a b) A (heightThreshold7 q r F H) z s₀ n₀ M

def BoundTransferLaw (Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop := ∀ B : ℕ → ℕ, nonzeroVanishingBound B → binaryFormRadicalBoundFamily (Φ B)

theorem growth_bounds_of_transfer {Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (hB : nonzeroVanishingBound B) (h₁ : BoundTransferLaw Φ)
    (h₂ : cubicRadicalImpliesHeightBound) (h₃ : heightRecursionDiscriminantBound) : heightRadicalBoundFamily (fun n => Φ B 3 (n + 1)) ∧
      uniformHeightConductorFamily fun n => 9 * Φ B 3 (n + 1) * (Φ B 3 (n + 1)).factorial :=
  have h : heightRadicalBoundFamily fun n => Φ B 3 (n + 1) := fun n => h₂ n _ (h₁ B hB 3 (n + 1) le_rfl)
  ⟨h, conductor_family_of_height_radical h₃ h⟩

end ArithmeticCore.NumberFields
