/- Reading edition
Defines an approximation constant for number fields and specifies the arithmetic,
coordinate and polynomial bounds required of the extended point and relations.
-/

import P.NumberFields.E.ExtendedWeightedPolynomialRelations

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice hQIndep)

def rootDiscriminantScale (F : Type) [Field F] [NumberField F] : ℝ := 2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)

def InfinitePlaceRemainderBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ rootDiscriminantScale F * w (u : F)

def HeightTransferBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (z (u j)) / J)) →
    M ≠ 0 → logNorm2 M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ extendedVariableWeights (s := s) n k τ u l ∧ extendedVariableWeights (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ hSecondCoord k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ large_level s z u M ∧ logNorm2 (z (u j)) ≤ weightDenominator k * J / 4 ∧
    0 ≤ levelWeight3 k γ j ∧ levelWeight3 k γ j + 1 / (hSecondCoord k : ℝ) ≤ g j * (logNorm2 (z (u j)) / (weightDenominator k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  large_level s z u M ≠ 0 ∧ logNorm2 (large_level s z u M) ≤ hSecondCoord k * (weightDenominator k * J)

def extendedCoordinateAndPrimeLogBounds : Prop := heightRecursionProperties → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    parameterBound4 ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (weightDenominator k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ rootDiscriminantScale F * w (z (u j) : F)) →
  (∀ l : ExtendedIndex2 ι Unit s, extendedDenominatorExponent n k q J τ z u l * Real.log q ≤ extendedVariableWeights n k τ u l * (weightDenominator k * J) ∧
    Q' * (logHouse (extendedNumerator n k q J z u c l) - extendedDenominatorExponent n k q J τ z u l * Real.log q) ≤ weightDenominator k * J) ∧
  (hSecondCoord k : ℝ) * (Q' + 1) * Real.log q ≤ weightDenominator k * J

def ExtendedRelationBoundsAndVanishing : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (count6 Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ count6 → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, hasDegreeAndHeightBound k count6 J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : RelationIndex κ Unit s, hasDegreeAndHeightBound (hSecondCoord k) Q' (weightDenominator k * J) (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u i) ∧
    aeval (fun l => (extendedNumerator n k q J z u c l : F) / (q : F) ^ extendedDenominatorExponent n k q J τ z u l) (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, extendedNumerator n k q J z u c (unitSlotIndex (ι := ι) s j) = z (u j)

def ExtendedRelationMapAndBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : RelationIndex κ Unit s, MvPolynomial.map σ (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u i) =
      extendedRelationPolys n k τ (relationWeightSup n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ relationWeightSup n k τ ρ i) ∧
    relationWeightSup n k τ ρ i ≤ (n + 1) * k ^ 3

end ArithmeticCore.NumberFields.PositivelyHomogeneous
