/- Reading edition
Defines translated Witt coordinates, bounded polynomial inverses through a prescribed
degree, and coefficient bound statements for inverse substitution, perturbation and
directional evaluation.
-/

import P.Arithmetic.W.WittSubstitutionInterfaceStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def translatedWittCoordinates (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (evalWittPolynomial p K x (ρ i))

def IsBoundedTruncatedInverse (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, WittWeightBound p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support, T < a.degree

def shiftedWittJetSubstitution (x : CoordinateFamily p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : JetCoeffIndex K (m + 1) (σ ⊕ ν)) : CoordPolynomial S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (wittVariables p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def BoundedWittTranslationInverse : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, WittWeightBound p K (m + 1) w c (x l)) →
  isBoundedUnit p m K w c (evalWittPolynomial p K x (jacobian5 ρ)) →
    ∃ g, IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g

def ActiveKeySubstitutionBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : JetCoeffIndex K (m + 1) (σ ⊕ ν)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : WittMultiIndex fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ weightAtMost p _ K 1 k →
  (∀ l, WittWeightBound p K (m + 1) w c (x l)) → IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g →
  ActiveKeysBounded p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (shiftedWittJetSubstitution p m x g Q).coeff I ∈ 𝔅 * evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def PerturbedWittJetBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : JetCoeffIndex K (m + 1) (σ ⊕ ν)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : WittMultiIndex fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ weightAtMost p _ K 1 k → JacobianMultipleInThickening p m ρ t k Q →
  (∀ l, WittWeightBound p K (m + 1) w c (x l)) → isBoundedUnit p m K w c (evalWittPolynomial p K x (jacobian5 ρ)) →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g → index p m Γ I ≤ T →
  ∑ i, slotDegree p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (shiftedWittJetSubstitution p m x g Q).coeff I ∈
      positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)) * evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def DirectionalSegmentCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : JetCoeffIndex K (m + 1) (σ ⊕ ν)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : WittMultiIndex fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ weightAtMost p _ K 1 k →
  (∀ l, WittWeightBound p K (m + 1) w c (x l) ∧ ∀ a, WittWeightBound p K (m + 1) w c (v l a)) →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (translatedWittCoordinates p ρ x) g →
  (∀ I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (shiftedWittJetSubstitution p m x g Q).coeff I' ∈ 𝔅 * evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, slotDegree p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (shiftedWittJetSubstitution p m x g Q).coeff I' ∈
      positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)) * evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, slotDegree p I a + 3 * p ^ m ≤ t * p ^ m → (segmentPoint p m x v Q).coeff I ∈
    (𝔅 ⊔ positiveFilteredSpan p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (evalWittPolynomial p K x (ρ i.1)) fun a => ∑ l, evalWittPolynomial p K x (pderiv l (ρ i.1)) * v l a) *
      evalSpace p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def JacobianThickeningVanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : JetCoeffIndex K (m + 1) (σ ⊕ ν)) (x : CoordinateFamily p (σ ⊕ ν) S),
  k < t → JacobianMultipleInThickening p m ρ t k Q → IsUnit (evalWittPolynomial p K x (jacobian5 ρ)) → Q = 0

def FilteredWittTranslationReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → FormalInverseWithGrowth → BoundedWittTranslationInverse
def PolynomialSubstitutionBound : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → ActiveKeySubstitutionBound
def PerturbedWittJetReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → PerturbedWittJetBound
def DirectionalSegmentCoeffReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → LinearSubstitutionCoeffFormula → DirectionalSegmentCoeffBound

end ArithmeticCore.FixedDegree2
