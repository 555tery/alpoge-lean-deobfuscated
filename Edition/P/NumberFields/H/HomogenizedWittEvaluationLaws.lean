/- Reading edition
Defines the propositions stating exact-weight scaling under Teichmüller multipliers,
evaluation of homogenized polynomials when the homogenizing coordinate is one, scaled
substitution evaluation, and vanishing descent through homogenization.
-/

import P.NumberFields.W.WittNullSpaceDescentStatement
import P.Arithmetic.W.WittHomogenizationTransferConditions

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist ackermannBound2 extendedWeight
    extendedWeightNat HeightNormalization scaledSubstitution scaledWeightExact HomogenizationLaws SubstitutionLaws2)

def ExactWeightScalingLaw : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s =>
      n)), F ∈ scaledWeightExact p (PrimeCoordinates.PrimeFieldClosure p) n k τ N →
  ∀ (x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p) (c : PrimeCoordinates.PrimeFieldClosure p),
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => WittVector.teichmuller p (c ^ extendedWeightNat n k τ l) *
        x l) F = c ^ N * ev (PrimeCoordinates.PrimeFieldClosure p) _ x F

def HomogenizedEvaluationAtOne : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s =>
      n)) (x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p), (x pairGradingTwist).coeff 0 = 1 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ x (HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ E F) =
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x F

def ScaledSubstitutionEvaluation : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)) (x : ExtendedIndex2 ι Unit s →
      ResidueClosureWittVectors p) (v : ResidueClosureWittVectors p), 0 < n →
    (x pairGradingTwist).coeff 0 = 1 → v * x pairGradingTwist = 1 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ x (scaledSubstitution (s := s) (φ :=
        Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P) =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => v ^ ackermannBound2 n k τ l * x (Sum.inl l)) P

def HomogenizedVanishingDescent : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)),
  scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P ∈ weightAtMost p _
      (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight n k τ) E →
  ∀ (m : ResidueClosureWittVectors p) (z' : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p), m * z' pairGradingTwist = 1 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ z' (HeightNormalization p (PrimeCoordinates.PrimeFieldClosure
        p) n k hn τ E (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P)) = 0 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => m ^ ackermannBound2 n k τ l * z' (Sum.inl l)) P = 0

def HomogenizationSubstitutionImplication : Prop := HomogenizationLaws → SubstitutionLaws2 → ExactWeightScalingLaw →
    HomogenizedEvaluationAtOne → ScaledSubstitutionEvaluation → HomogenizedVanishingDescent

end ArithmeticCore.NumberFields.PositivelyHomogeneous
