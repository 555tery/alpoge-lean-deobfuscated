/- Reading edition
Defines weighted chains of holomorphic discs, projective separation outside an exceptional
set and a criterion for transferring local derivative bounds through polynomial maps.
-/

import P.Hyperbolicity.A.AdmissibleWeightsAndPeriodFrames

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2

variable {N : ℕ}

inductive ImportedChain (S : Set (ComplexVec N)) : ℝ → ComplexVec N → ComplexVec N → Prop
  | refl (p : ComplexVec N) (c : ℂ) : c ≠ 0 → ImportedChain S 0 p (c • p)
  | step (L : ℝ) (p : ComplexVec N) (X : ℂ → ComplexVec N) (a c : ℂ) : DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → ‖a‖ < 1 → c ≠ 0 → ImportedChain S L p (X 0) →
        ImportedChain S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)

def importedHyperbolicModulo (S Δ : Set (ComplexVec N)) : Prop := ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, ImportedChain S L p q) →
  (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)

def LocalBoundOfDiscChainSeparation : Prop := ∀ (N n M e e' : ℕ) (C : Cone N n) (S Δ : Set (ComplexVec M))
  (a : Fin M → MvPolynomial (Fin N) ℂ) (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ),
  IsPuncturedClosedCone S → importedHyperbolicModulo S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
  (∀ y ∈ C.periodPoints2, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.periodPoints2, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.hasTangentGrowthBound x D

def DiscChainBoundFromConeGeometry : Prop := GramExistenceAndDeterminantChange → ConeGeometry3 → LocalBoundOfDiscChainSeparation

end ArithmeticCore.Hyperbolic2
