/- Reading edition
Formulates weighted homogenization identities, Witt coefficient and support bounds,
relation transfer, and auxiliary polynomial estimates sufficient for transferring stage
membership.
-/

import P.Arithmetic.W.WittStageHomogenizationTransfer

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def scaledWeightAtMost (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :=
  restrictSupport K {a | scaledCoordWeight p n k τ a ≤ N}
def scaledWeightExact (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :=
  restrictSupport K {a | scaledCoordWeight p n k τ a = N}
open Classical in
def dehomogenize6 (n : ℕ) (hn : 0 < n) : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) →ₐ[K] CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) :=
  aeval fun v => if v = special_sets_and_minimal_closure n hn then 1 else X v
def slotIndicatorWeight : ExtendedIndex2 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def pivotFrobeniusPow (n : ℕ) (hn : 0 < n) : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) := X (special_sets_and_minimal_closure n hn) ^ p ^ (n - 1)
def unitShiftedVariables (n : ℕ) : CoordinateFamily p (ExtendedIndex2 ι φ s) (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + pivotTailWitt p K n
  | l => wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K l
end

def degreeBudget2 (n k : ℕ) : ℕ := 3 * stageCount n k * k ^ 3

def HomogenizationLaws : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)),
  (F ∈ scaledWeightAtMost p K n k τ N → G ∈ scaledWeightAtMost p K n k τ N' → LocalModels p K n k hn τ (N + N') (F * G) = LocalModels p K n k hn τ N F * LocalModels p K n k hn τ N' G) ∧
  LocalModels (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (special_sets_and_minimal_closure n hn) ^ N' ∧
  LocalModels p K n k hn τ N (F + G) = LocalModels p K n k hn τ N F + LocalModels p K n k hn τ N G ∧
  (∀ c : K, LocalModels p K n k hn τ N (c • F) = c • LocalModels p K n k hn τ N F) ∧
  (F ∈ scaledWeightAtMost p K n k τ N → LocalModels p K n k hn τ N F ∈ scaledWeightExact p K n k τ N) ∧
  (∀ d : ℝ, F ∈ weightAtMost p _ K 1 d → LocalModels p K n k hn τ N F ∈ weightAtMost p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ weightAtMost p _ K (slotIndicatorWeight (ι := ι) (φ := φ) (s := s)) d → LocalModels p K n k hn τ N F ∈ weightAtMost p _ K slotIndicatorWeight d) ∧
  (∀ E : ℕ, F ∈ weightAtMost p _ K (extendedWeight n k τ) E ↔ F ∈ scaledWeightAtMost p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ scaledWeightExact p K n k τ N → LocalModels p K n k hn τ N (dehomogenize6 K n hn G) = G)

def SubstitutionLaws2 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : CoordPolynomial K (fun _ : ι => n)),
  scaledSubstitution (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (special_sets_and_minimal_closure n hn) = 0} ∧
  scaledSubstitution (s := s) (φ := φ) p K n k τ P ∈ weightAtMost p _ K slotIndicatorWeight 0 ∧
  (∀ d e : ℝ, P ∈ weightAtMost p _ K 1 d → P ∈ weightAtMost p _ K (fun l => (ackermannBound2 n k τ l : ℝ)) e →
    scaledSubstitution (s := s) (φ := φ) p K n k τ P ∈ weightAtMost p _ K (extendedWeight n k τ) (e + (n - 1) * d) ∧
    scaledSubstitution (s := s) (φ := φ) p K n k τ P ∈ weightAtMost p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, scaledSubstitution (s := s) (φ := φ) p K n k τ (wittFrobeniusSubstitution p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    wittFrobeniusSubstitution p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → ExtendedIndex2 ι φ s) U))

def wittRelationCoefficientIdentities : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (WittVector.map (scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).toRingHom (originalWittRelations p n ρ i)).coeff j =
    (truncatedInversePow p (PrimeCoordinates.PrimeFieldClosure p) n (weightedDegree2 (ackermannBound2 n k τ) (ρ i)) *
      aeval (unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) n) (hom (s := s) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (ρ i)) (ρ i))).coeff j ∧
  dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) n hn ((relationWittFamily (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
    (aeval (unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) n) (hom (s := s) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (ρ i)) (ρ i))).coeff j

def homogeneousWittRelationCoefficients : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (relationWittFamily (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈ scaledWeightExact p (PrimeCoordinates.PrimeFieldClosure p) n k τ (weightedDegree2 (ackermannBound2 n k τ) (ρ i) * p ^ j)

def relationProductTransfer : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ c ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (originalWittRelations p n ρ), ∀ A ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k,
    scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (c * A) ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight n k τ) (degreeBudget2 n k) ∧
    HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (degreeBudget2 n k) (scaledSubstitution (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (c * A)) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (relationWittFamily (s := s) p n k τ ρ u) * weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (2 * (degreeBudget2 n k : ℝ))

def InversePowCoeffBounds : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (levelStepCount : ℕ), ∀ j < n,
  (truncatedInversePow (ι := ι) (φ := φ) (s := s) p K n levelStepCount).coeff j ∈ scaledWeightAtMost p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = pairGradingTwist ∧ 0 < v.1.2}

def WittMulSupportWeights : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support, ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def deriveRelationProductTransfer : Prop := HomogenizationLaws → SubstitutionLaws2 → InversePowCoeffBounds → WittMulSupportWeights → wittRelationCoefficientIdentities → homogeneousWittRelationCoefficients → relationProductTransfer

def BoundedConstraintReduction : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k,
    scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (liftedConstraintPow p n u g j f * A) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight n k τ) (degreeBudget2 n k) ∧
    HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (degreeBudget2 n k) (scaledSubstitution (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (liftedConstraintPow p n u g j f * A)) ∈
      (Submodule.span _ {slotFrobeniusPow (s := s) p n g j f} ⊔ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (relationWittFamily (s := s) p n k τ ρ u)) *
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (2 * (degreeBudget2 n k : ℝ))

def SlotBezoutIdentity : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι φ s => n),
    α ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧ β ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧ γ ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧
    1 = pivotFrobeniusPow p _ n hn ^ a * α + wittFrobeniusSubstitution p _ _ (X (hQBound8 j f 0)) ^ G * β +
      ((relationWittFamily (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def RelationLiftMembership : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), 0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : RelationIndex κ φ s),
  ((relationWittFamily (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (relationPolys n k τ ρ u i)) ∧
    ((relationWittFamily (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (relationWittFamily (s := s) p n k τ ρ u)

def ConstraintReductionAssembly : Prop := HomogenizationLaws → SubstitutionLaws2 → RelationLiftMembership → BoundedConstraintReduction

def stageHomogenizationParameterBounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card φ ≤ k → 0 < n → n ≤ k →
  ∀ (count6 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → ConstantTuple2.arithmeticHypotheses s k count6 J z ρ u g τ γ →
  (∀ l, 0 ≤ τ l ∧ (ackermannBound2 n k τ l : ℝ) ≤ stageCount n k * τ l + 1 ∧ ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (stageCount n k : ℝ) * γ i + n * k ≤ levelExponent n k γ i ∧
    n * k + levelExponent n k γ i ≤ degreeBudget2 n k ∧ baseWeight3 n k * levelExponent n k γ i ≤ levelWeight3 k γ i) ∧
  4 * degreeBudget2 n k + 2 * k ≤ hSecondCoord k

def deriveStageHomogenizationTransfer : Prop := HomogenizationLaws → SubstitutionLaws2 → relationProductTransfer → BoundedConstraintReduction → SlotBezoutIdentity → RelationLiftMembership → stageHomogenizationParameterBounds → stageHomogenizationTransfer

end ArithmeticCore.E.PositivelyHomogeneous
