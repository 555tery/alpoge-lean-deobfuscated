/- Reading edition
Defines a doubly recursive numeric bound, the derived dimension depth bound, a Witt
vanishing condition on null spaces, and submodules of truncated spaces attached to
constraints and lattice expressions.
-/

import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def recursiveBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, M => 2 * M + recursiveBound l (8 * (2 * M + 1) ^ 2)

def dimensionDepthBound (d n M : ℕ) : ℕ := recursiveBound (n * d) M

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

def wittVanishingCondition (n s k p : ℕ) [Fact p.Prime] (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ F ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k (fun i =>
      aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)) τ γ
        (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) F = 0
end

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → ℤ)

def constraintSubmodule : Constraint ι V → Submodule (PrimeCoordinates.PrimeFieldClosure p) (truncatedSpace p dep
    (PrimeCoordinates.PrimeFieldClosure p) N)
  | .t z T θ => (translatedWeightAbove dep _ (integerWittPoint p _ (y z)) (indicatorWeight2 T) (θ * N)).comap
                  (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype
  | .c ω γ => (weightBelow p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (truncatedSpace p dep
      (PrimeCoordinates.PrimeFieldClosure p) N).subtype

def expressionSubmodule : LatticeExpression (Constraint ι V) → Submodule (PrimeCoordinates.PrimeFieldClosure p)
    (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N)
  | .atom a => constraintSubmodule p dep N y a
  | .sup x x' => expressionSubmodule x ⊓ expressionSubmodule x'
  | .inf x x' => expressionSubmodule x ⊔ expressionSubmodule x'
end

end ArithmeticCore.ConstantTuple2
