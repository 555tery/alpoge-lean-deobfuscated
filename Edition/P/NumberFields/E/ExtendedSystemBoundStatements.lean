/- Reading edition
States how adjoining pairs of factors changes coordinate heights, polynomial relations,
stage inequalities, and the logarithmic norm of the accumulated multiplier.
-/

import P.NumberFields.F.FactorExtensionRelationDefinitions

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory MvPolynomial NumberField HeightElimination

def ExtendedPointHeightBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * balanceConstant F) ≤ J / 4 →
    (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, logHouse (U j) ≤ logHouse (z (u j)) + Real.log (9 * balanceConstant F) ∧
      logHouse (V j) ≤ logHouse (z (u j)) + Real.log (9 * balanceConstant F)) →
    ∀ l, logHouse (extendedPoint4 z U V l) ≤ extendedWeight2 τ l * (2 * J) ∧ extendedWeight2 τ l ≤ 1 / 4

def ExtendedRelationBounds2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, hasDegreeAndHeightBound k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * logHouse (m j) ≤ 2 * J) →
    ∀ i, hasDegreeAndHeightBound (extendedDegreeBound2 k) Q' (2 * J) (extendedRelations4 ρ u m i) ∧
        eval (extendedPoint4 z U V) (extendedRelations4 ρ u m i) = 0

def ExtendedStageAndNormBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * balanceConstant F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (z (u j)) / J)) →
    M ≠ 0 → logNorm2 M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      logNorm2 (z (u j)) ≤ logNorm2 (U j) ∧ logNorm2 (m j) ≤ Real.log (9 * balanceConstant F ^ 2)) →
    (∀ j < s, g j ≤ extendedDegreeBound2 k ∧
      (∀ φ : F →+* ℂ, house ((extendedPoint4 z U V (extendedStageVariable u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((extendedPoint4 z U V (extendedStageVariable u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (extendedDegreeBound2 k : ℝ) ≤ g j * (logNorm2 (extendedPoint4 z U V
          (extendedStageVariable u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ logNorm2 (M * ∏ j, m j) ≤ (extendedDegreeBound2 k : ℝ) * (2 * J)

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
