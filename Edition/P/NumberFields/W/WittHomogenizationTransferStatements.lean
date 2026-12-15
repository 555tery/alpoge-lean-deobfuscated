/- Reading edition
Defines Witt relation families and selected Frobenius powers, then formulates
substitution, weight and Bézout conditions for transferring relations and null spaces
through homogenization.
-/

import P.NumberFields.H.HomogenizedWittEvaluationLaws

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 stageCount
    ackermannBound2 hSecondCoord weightDenominator baseWeight3 variableWeights levelWeight3 extendedWeight
    HeightNormalization scaledSubstitution scaledWeightExact HomogenizationLaws SubstitutionLaws2 InversePowCoeffBounds
    WittMulSupportWeights levelExponent
  degreeBudget2 truncatedInversePow unitShiftedVariables dehomogenize6 pivotFrobeniusPow)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def wittRelationFamily4 (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) : CoordinateFamily p κ
    (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)
def selectedFrobeniusPower (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n :=
  fun j _ => wittFrobeniusSubstitution p _ _ (X (u j)) ^ g j
end

def RelationDegreeWeightBounds {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ →
    MvPolynomial ι R) (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ E i) ∧ E i ≤ (n + 1) * k ^ 3

def NullSpaceHomogenizationTransfer : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    RelationDegreeWeightBounds n k τ ρ E →
  ∀ i < s, ∀ P ∈ ConstantTuple2.stageSubmodule p n k (wittRelationFamily4 p n ρ) τ γ (selectedFrobeniusPower p n u g) i,
    scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P ∈ weightAtMost p _
        (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight n k τ) (levelExponent n k γ i) ∧
    HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (levelExponent n k γ i)
        (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P) ∈
      null p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (wittRelationFamily4 p n
          (extendedRelationPolys n k τ E ρ u)) (extendedVariableWeights n k τ u) (levelWeight3 k γ)
        (selectedFrobeniusPower p n (unitSlotIndex s) g) (i + 1)

def RelationCoefficientSubstitutionLaws : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom
      (wittRelationFamily4 p n ρ i)).coeff j =
    (truncatedInversePow (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n (E i) *
      eval₂ (WittVector.map C) (unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) n)
          (weightedHomogenize2 (s := s) (ackermannBound2 n k τ) (E i) (ρ i))).coeff j ∧
  dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn ((wittRelationFamily4 p n (extendedRelationPolys (s :=
      s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) n) (weightedHomogenize2 (s :=
        s) (ackermannBound2 n k τ) (E i) (ρ i))).coeff j

def HomogenizedRelationExactWeights : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound2 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (wittRelationFamily4 p n (extendedRelationPolys (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ scaledWeightExact p
      (PrimeCoordinates.PrimeFieldClosure p) n k τ (E i * p ^ j)

def RelationProductTransfer : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → RelationDegreeWeightBounds n k τ ρ E →
  ∀ c ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittRelationFamily4 p n ρ),
      ∀ A ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k,
    scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (c * A) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight n k τ) (degreeBudget2 n k) ∧
    HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (degreeBudget2 n k) (scaledSubstitution (s :=
        s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (c * A)) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (wittRelationFamily4 p n
          (extendedRelationPolys n k τ E ρ u)) * weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (2 *
          (degreeBudget2 n k : ℝ))

def RelationProductTransferReduction : Prop := HomogenizationLaws → SubstitutionLaws2 → InversePowCoeffBounds →
    WittMulSupportWeights → RelationCoefficientSubstitutionLaws → HomogenizedRelationExactWeights →
    RelationProductTransfer

def SelectedFrobeniusPowerTransfer : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k,
    scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (selectedFrobeniusPower p n u g j () * A) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight n k τ) (degreeBudget2 n k) ∧
    HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (degreeBudget2 n k) (scaledSubstitution (s :=
        s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (selectedFrobeniusPower p n u g j () * A)) ∈
      (Submodule.span _ {selectedFrobeniusPower p n (unitSlotIndex (ι := ι) s) g j ()} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (wittRelationFamily4 p n
            (extendedRelationPolys n k τ E ρ u))) * weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (2 *
            (degreeBudget2 n k : ℝ))

def BoundedSlotBezoutIdentity : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ) (j : Fin s),
  ((wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (wittRelationFamily4 p n
          (extendedRelationPolys n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n),
    α ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧ β ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧ γ ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧
    1 = pivotFrobeniusPow p _ n hn ^ a * α + wittFrobeniusSubstitution p _ _ (X (hQBound8 j () 0)) ^ G * β +
      ((wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def LevelExponentAndDegreeBounds : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (ackermannBound2 n k τ l : ℝ) ≤ stageCount n k * τ l + 1 ∧ ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (stageCount n k : ℝ) * γ i + n * k ≤ levelExponent n k γ i ∧ n * k + levelExponent n k γ i ≤
      degreeBudget2 n k ∧ baseWeight3 n k * levelExponent n k γ i ≤ levelWeight3 k γ i) ∧
  4 * degreeBudget2 n k + 2 * k ≤ hSecondCoord k

def NullSpaceTransferReduction : Prop := HomogenizationLaws → SubstitutionLaws2 → RelationProductTransfer →
    SelectedFrobeniusPowerTransfer → BoundedSlotBezoutIdentity → LevelExponentAndDegreeBounds →
    NullSpaceHomogenizationTransfer

def WittNullSpaceDescentReduction : Prop := NullSpaceHomogenizationTransfer → HomogenizedVanishingDescent → WittVanishingDescent

end ArithmeticCore.NumberFields.PositivelyHomogeneous
