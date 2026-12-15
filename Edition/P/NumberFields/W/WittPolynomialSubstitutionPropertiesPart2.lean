/- Reading edition
Defines substitution by Witt polynomials with coordinatewise Frobenius adjustments and
formulates its evaluation identity, degree bound, and translated weight preservation.
-/

import P.NumberFields.W.WittPolynomialGridEvaluationPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound.GridInterpolation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def composedWittFamily (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : CoordinateFamily p ι (CoordPolynomial K fun _ : Fin d => n) :=
  CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval₂ (WittVector.map C) (wittVariables p (fun _ : Fin d => n) K) (Ξ l)

def EvalComposeCompatible : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : CoordPolynomial K dep), (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (composedWittFamily p n K dep Ξ) R) =
      ev K dep (CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval z (Ξ l)) R

def ComposeWeightBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : CoordPolynomial K dep), (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ weightAtMost p dep K 1 N →
    ev K dep (composedWittFamily p n K dep Ξ) R ∈ weightAtMost p (fun _ : Fin d => n) K 1 (e₀ * N)

def ComposeVanishingTransfer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ) (R : CoordPolynomial K dep),
    (∀ l, dep l ≤ n) → R ∈ translatedWeightAbove dep K (CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (composedWittFamily p n K dep Ξ) R ∈ translatedWeightAbove (fun _ : Fin d => n) K y 1 θ

end ArithmeticCore.NumberFields.PrimeSelectionBound.GridInterpolation
