/- Reading edition
Formulates bounds for logarithmic norms, prime powers, extended coordinates and polynomial
relations, together with vanishing and compatibility under coefficient maps.
-/

import P.NumberFields.E.ExtendedPointAndRelationSpecifications

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount smallSlack ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice hQIndep)

def HouseAndLogNormLaws : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ logNorm2 x ∧ logNorm2 x ≤ logHouse x ∧ logNorm2 (x * y) ≤ logNorm2 x + logNorm2 y

def ScaleAndWeightBounds : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (stageCount n k : ℝ) * τ l ≤ ackermannBound2 n k τ l ∧ ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : ExtendedIndex2 ι Unit s, 0 ≤ extendedVariableWeights (s := s) n k τ u l ∧ extendedVariableWeights (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, extendedVariableWeights (s := s) n k τ u (hQBound8 j () 1) = ackermannBound2 n k τ (u j) * baseWeight3 n k

def selectedProductAndLevelBounds : Prop := HouseAndLogNormLaws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (z (u j)) / J)) →
    M ≠ 0 → logNorm2 M ≤ k * J →
  (∀ j < s, g j ≤ hSecondCoord k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ large_level s z u M ∧ logNorm2 (z (u j)) ≤ weightDenominator k * J / 4 ∧
    0 ≤ levelWeight3 k γ j ∧ levelWeight3 k γ j + 1 / (hSecondCoord k : ℝ) ≤ g j * (logNorm2 (z (u j)) / (weightDenominator k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  large_level s z u M ≠ 0 ∧ logNorm2 (large_level s z u M) ≤ hSecondCoord k * (weightDenominator k * J)

def primeLogBoundsOfHeightRecursion : Prop := heightRecursionProperties → ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  parameterBound4 ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (weightDenominator k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (hSecondCoord k : ℝ) * (Q' + 1) * Real.log q ≤ weightDenominator k * J ∧ Real.log q ≤ smallSlack k * J ∧
    Q' * Real.log q ≤ weightDenominator k * J ∧ Q' * Real.log (3 + rootDiscriminantScale F) ≤ weightDenominator k * J

def baseAndHomogenizingCoordinateBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ smallSlack k * J → (∀ l, logHouse (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, extendedDenominatorExponent (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤ extendedVariableWeights (s := s) n k τ u (Sum.inl l) * (weightDenominator k * J) ∧
    Q' * (logHouse (extendedNumerator (s := s) n k q J z u c (Sum.inl l)) - extendedDenominatorExponent (s := s) n k q J τ z u (Sum.inl l) * Real.log q) ≤
      weightDenominator k * J) ∧
  extendedDenominatorExponent (s := s) n k q J τ z u pairGradingTwist * Real.log q ≤ extendedVariableWeights (s := s) n k τ u pairGradingTwist * (weightDenominator k * J) ∧
    Q' * (logHouse (extendedNumerator (s := s) n k q J z u c pairGradingTwist) - extendedDenominatorExponent (s := s) n k q J τ z u pairGradingTwist * Real.log q) ≤ weightDenominator k * J

def factorSlotCoordinateBounds : Prop := HouseAndLogNormLaws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ smallSlack k * J → Q' * Real.log q ≤ weightDenominator k * J → (∀ l, logHouse (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    extendedDenominatorExponent (s := s) n k q J τ z u (hQBound8 j () a) * Real.log q ≤ extendedVariableWeights (s := s) n k τ u (hQBound8 j () a) * (weightDenominator k * J) ∧
    Q' * (logHouse (extendedNumerator (s := s) n k q J z u c (hQBound8 j () a)) - extendedDenominatorExponent (s := s) n k q J τ z u (hQBound8 j () a) * Real.log q) ≤
      weightDenominator k * J

def bezoutSlotCoordinateBounds : Prop := HouseAndLogNormLaws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ smallSlack k * J → Q' * Real.log q ≤ weightDenominator k * J → Q' * Real.log (3 + rootDiscriminantScale F) ≤ weightDenominator k * J →
    (∀ l, logHouse (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ rootDiscriminantScale F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    extendedDenominatorExponent (s := s) n k q J τ z u (hQBound8 j () a) * Real.log q ≤ extendedVariableWeights (s := s) n k τ u (hQBound8 j () a) * (weightDenominator k * J) ∧
    Q' * (logHouse (extendedNumerator (s := s) n k q J z u c (hQBound8 j () a)) - extendedDenominatorExponent (s := s) n k q J τ z u (hQBound8 j () a) * Real.log q) ≤
      weightDenominator k * J

def extendedRelationDegreeHeightBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (count6 Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J → Q' + 1 ≤ count6 →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, hasDegreeAndHeightBound k count6 J (ρ i)) →
  ∀ i : RelationIndex κ Unit s, hasDegreeAndHeightBound (hSecondCoord k) Q' (weightDenominator k * J) (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u i)

def extendedRelationVanishing : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : RelationIndex κ Unit s,
    aeval (fun l => (extendedNumerator n k q J z u c l : F) / (q : F) ^ extendedDenominatorExponent n k q J τ z u l) (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, extendedNumerator n k q J z u c (unitSlotIndex (ι := ι) s j) = z (u j)

def weightedHomogenizeMapLaw : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R') (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (weightedHomogenize2 (s := s) w E U) = weightedHomogenize2 (s := s) w E (MvPolynomial.map σ U)

def mappedRelationDegreeWeightBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ relationWeightSup n k τ ρ i) ∧
    relationWeightSup n k τ ρ i ≤ (n + 1) * k ^ 3

end ArithmeticCore.NumberFields.PositivelyHomogeneous
