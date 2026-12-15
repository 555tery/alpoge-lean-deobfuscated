/- Reading edition
Defines linear Witt directions and exact weight spans of directional derivatives, then
formulates reductions for reconstructing and bounding segment coefficients.
-/

import P.Arithmetic.F.FilteredWittCoordinateInverseStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def linearWittDirections (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : CoordinateFamily p (σ ⊕ ν) (CoordPolynomial S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * wittVariables p (fun _ : κ => m + 1) S a

def translatedCoordinateDirections (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : CoordinateFamily p (σ ⊕ ν) (CoordPolynomial S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (linearWittDirections p m v) (translatedWittCoordinates p ρ x l)

def derivJacobian (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : CoordinateFamily p (ν × A) S :=
  fun i => ∑ l, evalWittPolynomial p K x (pderiv l (ρ i.1)) * v l i.2

def directionalDerivativeExactSpan (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (derivJacobian p ρ x v A)).toLinearMap
    (weightAtLeast p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      weightAtMost p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def SubstitutedJetFiltrationBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : JetCoeffIndex K (m + 1) (σ ⊕ ν))
  (x : CoordinateFamily p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ weightAtMost p _ K 1 k →
  (∀ l, WittWeightBound p K (m + 1) w c (x l)) →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (shiftedWittJetSubstitution p m x g Q).coeff I' ∈ evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def SegmentCoeffReconstruction : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : JetCoeffIndex K (m + 1) (σ ⊕ ν)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : WittMultiIndex fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ weightAtMost p _ K 1 k → IsBoundedTruncatedInverse p m K w d ((θ + k + 1) * p ^ m) (translatedWittCoordinates p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (segmentPoint p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (translatedCoordinateDirections p m ρ x v)
        (shiftedWittJetSubstitution p m x g Q)).coeff I

def DirectionalMonomialCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1) (I : WittMultiIndex fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, WittWeightBound p K (m + 1) w c (x l) ∧ ∀ a, WittWeightBound p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (translatedCoordinateDirections p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, slotDegree p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, slotDegree p I a + U ∧ U ≤ ∑ a ∈ A, slotDegree p I a),
        directionalDerivativeExactSpan p m ρ x v A U * evalSpace p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def SubstitutedJetFiltrationReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → SubstitutedJetFiltrationBound
def LinearSubstitutionIndexBound : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → SegmentCoeffReconstruction
def DirectionalMonomialCoeffReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → DirectionalMonomialCoeffBound
def DirectionalSegmentAssembly : Prop :=
  PeriodRepresentation.weightedSpanLawsStatement → SubstitutedJetFiltrationBound → SegmentCoeffReconstruction → DirectionalMonomialCoeffBound →
    DirectionalSegmentCoeffBound

end ArithmeticCore.FixedDegree2
