/- Reading edition
Formulates a principle extending translated weight bounds from a bounded integer grid to
arbitrary Witt vector inputs with a prescribed loss in threshold.
-/

import P.NumberFields.T.TruncatedConstraintAndVertexDataPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def GridInterpolationBound (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (ResidueClosureWittVectors p)) (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ weightAtMost p dep (PrimeCoordinates.PrimeFieldClosure p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p)
          (CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval (fun i =>
              ((ω i : ℤ) : ResidueClosureWittVectors p)) (Ξ l)) (indicatorWeight2 T) (θ' + θ)) →
      ∀ z : Fin d → ResidueClosureWittVectors p,
        Q ∈ translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) (CoordinateFamily.iterateFrobenius2 (fun l =>
            n - dep l) fun l => eval z (Ξ l)) (indicatorWeight2 T) θ'

abbrev FiltrationTransfer : Prop := GridInterpolationBound dimensionDepthBound

end ArithmeticCore.NumberFields.PrimeSelectionBound
