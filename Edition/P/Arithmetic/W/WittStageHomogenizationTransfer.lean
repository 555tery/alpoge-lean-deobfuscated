/- Reading edition
Defines weighted homogenization and substitution for Witt coordinate polynomials, then
formulates stage membership transfer and descent of vanishing along scaled congruences.
-/

import P.Arithmetic.E.ExtendedSetupSpecifications
import P.Arithmetic.C.ConstantTupleReductionStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def extendedWeight (n k : ℕ) (τ : ι → ℝ) : ExtendedIndex2 ι φ s → ℝ
  | Sum.inl l => ackermannBound2 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def special_sets_and_minimal_closure (n : ℕ) (hn : 0 < n) : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) := ⟨(pairGradingTwist, 0), hn⟩

def extendedWeightNat (n k : ℕ) (τ : ι → ℝ) : ExtendedIndex2 ι φ s → ℕ
  | Sum.inl l => ackermannBound2 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def scaledCoordWeight (n k : ℕ) (τ : ι → ℝ) (a : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) => extendedWeightNat n k τ v.1.1 * p ^ v.1.2) a

def LocalModels (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (special_sets_and_minimal_closure n hn) (N - scaledCoordWeight p n k τ a)) (F.coeff a)

def HeightNormalization (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) :=
  LocalModels p K n k hn τ (p ^ (n - 1) * E) F

def pivotTailWitt (n : ℕ) : WittVector p (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(pairGradingTwist, j), h.2⟩ else 0

def truncatedInversePow (n levelStepCount : ℕ) : WittVector p (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((levelStepCount + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n ^ i

def scaledSubstitution (n k : ℕ) (τ : ι → ℝ) : CoordPolynomial K (fun _ : ι => n) →ₐ[K] CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl l) * truncatedInversePow p K n (ackermannBound2 n k τ l))

def levelExponent (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(stageCount n k : ℝ) * γ j⌉₊ + n * k

def originalWittRelations (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :=
  fun i => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)
def liftedConstraintPow (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n :=
  fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def relationWittFamily (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    CoordinateFamily p (RelationIndex κ φ s) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι φ s => n) :=
  fun i => aeval (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p)) (relationPolys n k τ ρ u i)
def slotFrobeniusPow (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι φ s => n :=
  fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (X (stageChoice s j f))) ^ g j f
end

def stageHomogenizationTransfer : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → n ≤ k → s ≤ k →
  ∀ (count6 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → ConstantTuple2.arithmeticHypotheses s k count6 J z ρ u g τ γ →
  ∀ (p : ℕ) [Fact p.Prime], ∀ i < s,
  ∀ P ∈ ConstantTuple2.stageSubmodule p n k (originalWittRelations p n ρ) τ γ (liftedConstraintPow p n u g) i,
    scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight (s := s) n k τ) (levelExponent n k γ i) ∧
    HeightNormalization (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (levelExponent n k γ i) (scaledSubstitution (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P) ∈
      null p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k) (relationWittFamily (s := s) p n k τ ρ u) (variableWeights (s := s) n k τ u) (levelWeight3 k γ) (slotFrobeniusPow (s := s) p n g) (i + 1)

def homogenizedVanishingDescent : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
  (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) (q p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
  ∀ (E : ℕ) (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)),
    scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight (s := s) n k τ) E →
  ∀ z' : ExtendedIndex2 ι φ s → ℤ, scaledCongruence q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z') (HeightNormalization (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ E (scaledSubstitution (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P)) = 0 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P = 0

def deriveFromStageTransferAndDescent : Prop := stageHomogenizationTransfer → homogenizedVanishingDescent → WittVanishingDescent

end ArithmeticCore.E.PositivelyHomogeneous
