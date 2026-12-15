/- Reading edition
Defines perturbed Witt families and the ideal of high index polynomials, then formulates
congruence, coefficient filtration, and truncated Jacobian inverse bounds.
-/

import P.Arithmetic.F.FilteredWittCoordinateInverseStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def perturbedWittFamily {S σ ν : Type} [CommRing S] (x : CoordinateFamily p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    CoordinateFamily p (σ ⊕ ν) (CoordPolynomial S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (wittVariables p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def highIndexIdeal2 (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (CoordPolynomial S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)
end Defs

def PerturbedEquationCongruence : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : JetCoeffIndex K (m + 1) ν), 2 * m + 2 ≤ Γ →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g →
    ev K _ (fun i => evalWittPolynomial p K (perturbedWittFamily p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (evalWittPolynomial p K x (ρ i)) +
          wittVariables p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ highIndexIdeal2 p m Γ T (σ ⊕ ν) S

def ShiftedCoeffFilteredSpanBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : JetCoeffIndex K (m + 1) ν) (I : WittMultiIndex fun _ : σ ⊕ ν => m + 1),
  M ∈ weightAtLeast p (fun _ : ν => m + 1) K 1 t ⊓ weightAtMost p (fun _ : ν => m + 1) K 1 k →
  ∑ i, slotDegree p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + wittVariables p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ positiveFilteredSpan p K (m + 1) k r

def PerturbedEvaluationCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : JetCoeffIndex K (m + 1) (σ ⊕ ν)) (I : WittMultiIndex fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, WittWeightBound p K (m + 1) w c (x l)) →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g → B ∈ weightAtMost p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (perturbedWittFamily p m x g) B).coeff I ∈ evalSpace p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def TruncatedJacobianInverseBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, WittWeightBound p K (m + 1) w c (x l)) → isBoundedUnit p m K w c (evalWittPolynomial p K x (jacobian5 ρ)) →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g →
    ∃ V : CoordPolynomial S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ evalSpace p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (evalWittPolynomial p K (perturbedWittFamily p m x g) (jacobian5 ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        highIndexIdeal2 p m Γ T (σ ⊕ ν) S

def PerturbedEquationReduction : Prop := WittFiltrationCriterion → PerturbedEquationCongruence
def PerturbedEvaluationReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → PerturbedEvaluationCoeffBound
def JacobianInverseBoundReduction : Prop :=
  PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → TruncatedJacobianInverseBound

end ArithmeticCore.FixedDegree2
