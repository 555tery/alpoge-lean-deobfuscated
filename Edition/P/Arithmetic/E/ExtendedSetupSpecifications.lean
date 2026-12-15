/- Reading edition
States the propositions describing the extended setup, namely cardinality bounds,
arithmetic hypotheses for the extended data, height and exponent bounds for extended
coordinates, and bounded vanishing relation polynomials at the rescaled point.
-/

import P.Arithmetic.E.ExtendedWeightedPolynomialSystem

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial

def CardinalityBounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (ExtendedIndex2 ι φ s) ≤ hSecondCoord k ∧ Fintype.card (RelationIndex κ φ s) ≤ hSecondCoord k ∧ Fintype.card φ ≤ hSecondCoord k ∧ n ≤ hSecondCoord k ∧ s ≤ hSecondCoord k ∧
    k < hSecondCoord k ∧ 1 ≤ k

def HeightTransferBounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (count6 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), 0 < J → ConstantTuple2.arithmeticHypotheses s k count6 J z ρ u g τ γ → M ≠ 0 → integerLogHeight M ≤ k * J →
  (∀ l, 0 ≤ variableWeights (s := s) n k τ u l ∧ variableWeights (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, (∀ f, g j f ≤ hSecondCoord k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      integerLogHeight (eval z (u j f)) ≤ (weightDenominator k * J) / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ levelWeight3 k γ j ∧
    levelWeight3 k γ j + 1 / (hSecondCoord k : ℝ) ≤ ∑ f, g j f * (integerLogHeight (eval z (u j f)) / (weightDenominator k * J))) ∧
  M' s z u M ≠ 0 ∧ integerLogHeight (M' s z u M) ≤ (hSecondCoord k : ℝ) * (weightDenominator k * J)

def extendedCoordHeightBounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (count6 Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ count6 →
    ConstantTuple2.arithmeticHypotheses s k count6 J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (weightDenominator k * J) ^ 10 →
  ∀ l : ExtendedIndex2 ι φ s, e' n k q J τ z u l * Real.log q ≤ variableWeights n k τ u l * (weightDenominator k * J) ∧
    Q' * (integerLogHeight (y' n k q J z u l) - e' n k q J τ z u l * Real.log q) ≤ weightDenominator k * J

def relationPolysSpec : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (count6 Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ count6 →
    ConstantTuple2.arithmeticHypotheses s k count6 J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (weightDenominator k * J) ^ 10 →
  (∀ i : RelationIndex κ φ s, SmallHeight (hSecondCoord k) Q' (weightDenominator k * J) (relationPolys n k τ ρ u i) ∧
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (relationPolys n k τ ρ u i) = 0) ∧
  ∀ j < s, ∀ f, y' n k q J z u (stageChoice s j f) = eval z (u j f)

def WittVanishingDescent : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (count6 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), 0 < J → ConstantTuple2.arithmeticHypotheses s k count6 J z ρ u g τ γ →
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
    (∀ z', scaledCongruence q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
      ConstantTuple2.wittVanishingCondition n s (hSecondCoord k) p z' (relationPolys n k τ ρ u) (fun j f => X (stageChoice s j f)) g (variableWeights n k τ u) (levelWeight3 k γ)) →
    ConstantTuple2.wittVanishingCondition n s k p z ρ u g τ γ

end ArithmeticCore.E.PositivelyHomogeneous
