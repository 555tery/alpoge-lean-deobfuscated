/- Reading edition
Defines weighted homogenization, extended coordinates and denominator exponents, and
states the bounds and vanishing conditions needed to recover the original Witt relations.
-/

import P.NumberFields.W.WittVanishingAndRuleInequalities
import P.Arithmetic.W.WittHomogenizationConstraintReduction
import P.NumberFields.L.LatticeReductionAndIdealApproximation
import P.Arithmetic.E.ExtendedIndexSetupAndConstants

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount
    ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice2 hQIndep)

section
variable {ι κ : Type} {s : ℕ}

def selectedVariableFamily (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def extendedVariableWeights (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : ExtendedIndex2 ι Unit s → ℝ :=
    variableWeights n k τ (selectedVariableFamily u)

def unitSlotIndex (s : ℕ) (j : ℕ) : ExtendedIndex2 ι Unit s := stageChoice2 s j ()

def weightedHomogenize2 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    MvPolynomial (ExtendedIndex2 ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (pairGradingTwist : ExtendedIndex2 ι Unit s)
      (E - Finsupp.weight w a))
    (U.coeff a)

def extendedRelationPolys {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R)
    (u : ℕ → ι) :
    RelationIndex κ Unit s → MvPolynomial (ExtendedIndex2 ι Unit s) R
  | Sum.inl i => weightedHomogenize2 (ackermannBound2 n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (hQBound8 j f 0) * X (hQBound8 j f 1),
      X (hQBound8 j f 2) * X pairGradingTwist + X (hQBound8 j f 3) * X (hQBound8 j f 0) - 1] : Fin 2 →
          MvPolynomial (ExtendedIndex2 ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def to_exp_poly (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def large_level (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def extendedNumerator (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : ExtendedIndex2 ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ to_exp_poly q (z (u j)),
      (q : 𝓞 F) ^ (hQIndep n k q J + to_exp_poly q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def extendedDenominatorExponent (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : ExtendedIndex2 ι Unit s → ℕ
  | Sum.inl l => hQIndep n k q J * ackermannBound2 n k τ l
  | Sum.inr (Sum.inl _) => hQIndep n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![to_exp_poly q (z (u j)), hQIndep n k q J * ackermannBound2 n k τ (u j),
                                       to_exp_poly q (z (u j)) + 1,
      hQIndep n k q J + 1] : Fin 4 → ℕ) a

def relationWeightSup (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (ackermannBound2 n k τ) a
end Field

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount
    ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice2 hQIndep)

def rootDiscriminantScale (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)

def InfinitePlaceRemainderBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ rootDiscriminantScale F * w (u : F)

def ExtendedSetup : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (z (u j)) / J)) →
    M ≠ 0 → logNorm2 M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ extendedVariableWeights (s := s) n k τ u l ∧ extendedVariableWeights (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ hSecondCoord k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ large_level s z u M ∧ logNorm2 (z (u j)) ≤ weightDenominator k * J / 4 ∧
    0 ≤ levelWeight3 k γ j ∧ levelWeight3 k γ j + 1 / (hSecondCoord k : ℝ) ≤ g j * (logNorm2 (z (u j)) /
        (weightDenominator k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  large_level s z u M ≠ 0 ∧ logNorm2 (large_level s z u M) ≤ hSecondCoord k * (weightDenominator k * J)

def ExtendedRelationBoundsAndVanishing : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (heightScale Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ heightScale → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, hasDegreeAndHeightBound k heightScale J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : RelationIndex κ Unit s, hasDegreeAndHeightBound (hSecondCoord k) Q' (weightDenominator k * J)
      (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u i) ∧
    aeval (fun l => (extendedNumerator n k q J z u c l : F) / (q : F) ^ extendedDenominatorExponent n k q J τ z u l)
        (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, extendedNumerator n k q J z u c (unitSlotIndex (ι := ι) s j) = z (u j)

def ExtendedRelationMapAndBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : RelationIndex κ Unit s, MvPolynomial.map σ (extendedRelationPolys n k τ (relationWeightSup n k τ ρ) ρ u i) =
      extendedRelationPolys n k τ (relationWeightSup n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ relationWeightSup n k τ ρ i) ∧
    relationWeightSup n k τ ρ i ≤ (n + 1) * k ^ 3

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount
    ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice2 hQIndep)

def WittNullSpaceDescent : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : ResidueClosureWittVectors p) (z' : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p), m * z' pairGradingTwist = 1 →
    vanishesOnWittNullSpace p n s (hSecondCoord k) z' (extendedRelationPolys n k τ E ρ u) (unitSlotIndex s) g
        (extendedVariableWeights n k τ u) (levelWeight3 k γ) →
    vanishesOnWittNullSpace p n s k (fun l => m ^ ackermannBound2 n k τ l * z' (Sum.inl l)) ρ u g τ γ

def CoprimeNatIsWittUnit : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : ResidueClosureWittVectors p)

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount
    ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 stageChoice2 hQIndep)

theorem infinite_place_remainder_of_bound (h : boundedIntegralRemainder) : InfinitePlaceRemainderBound :=
  fun F _ _ a u hu => h F a u hu

end ArithmeticCore.NumberFields.PositivelyHomogeneous

end

end
