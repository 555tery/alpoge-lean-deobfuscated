/- Reading edition
Defines the constraint embedding, stage variables, vanishing orders, and split binary form
used to state a Frobenius power membership condition for the Witt null space.
-/

import P.NumberFields.G.GraphWittFamilyHeightSetup
import P.Arithmetic.S.SquarefreeFormStageWeightParameters

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
    ArithmeticCore.HeightElimination ArithmeticCore.SquarefreeHomogeneousForm

def embedSquarefreeConstraint (r : ℕ) : SquarefreeHomogeneousForm.Constraint r → witnessIndex r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr

def stageVariable (r : ℕ) : ℕ → witnessIndex r
  | 0 => .inl 7
  | _ + 1 => .inl 0

def stageOrder (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => initialVanishingOrder s l m
  | _ + 1 => stageVanishingOrder 1 q s l m κ 1

def splitBinaryForm {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)

def FrobeniusPowerInWittNullSpace : Prop :=
  ∀ q s l m κ r k : ℕ, rootAuxiliaryPolynomialExists q s l m κ → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l →
      annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : ResidueClosureWittVectors p) (θ : Fin q →
        ResidueClosureWittVectors p) (s₀ n₀ M : ResidueClosureWittVectors p),
        IsUnit g₀ →
      Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
      ∀ τ : witnessIndex r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ E : ℕ, wittFrobeniusSubstitution p (fun _ : witnessIndex r => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (.inl 0) ^ E) ∈
        wittNullSpace p (m + 1) k (auxiliaryPolynomialSystem r (numeratorPower q m) (splitBinaryForm g₀ θ) s₀ n₀ M) (stageVariable r)
          (stageOrder q s l m κ) τ (stageWeightBound 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r)) 2

end ArithmeticCore.NumberFields.CoordDual
