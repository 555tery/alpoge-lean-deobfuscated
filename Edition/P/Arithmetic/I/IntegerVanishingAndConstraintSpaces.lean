/- Reading edition
Defines recursive grid bounds, arithmetic hypotheses, and Witt polynomial vanishing, and
interprets lattice expressions as submodules of a truncated polynomial space.
-/

import P.Arithmetic.U.UniformHeightBoundsFromRuleExposure

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def importedConstantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

def recursiveBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, M => 2 * M + recursiveBound l (8 * (2 * M + 1) ^ 2)

def dimensionDepthBound (d n M : ℕ) : ℕ := recursiveBound (n * d) M

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

def arithmeticHypotheses (s k Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) ∧
  (∀ i, SmallHeight k Q J (ρ i) ∧ eval z (ρ i) = 0) ∧
  (∀ j < s, (∀ f, SmallHeight k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        integerLogHeight (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (integerLogHeight (eval z (u j f)) / J))

def wittVanishingCondition (n s k p : ℕ) [Fact p.Prime] (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ F ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k (fun i => aeval (wittVariables p (fun _ : ι =>
      n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)) τ γ
        (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) F = 0
end

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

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
