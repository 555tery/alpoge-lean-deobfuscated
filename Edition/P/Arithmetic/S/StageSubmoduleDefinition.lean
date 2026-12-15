/- Reading edition
Defines each stage submodule as weight-bounded polynomials whose multiples by span of a
stage generator, reduced ideal and previous null space stay within bounded weight.
-/

import P.Arithmetic.C.ConstantTupleParametersAndConstraints
import P.Arithmetic.R.RecursiveBoundsAndConstraintSpaces
import P.Arithmetic.R.RecursiveBoundSpecification

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def stageSubmodule (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : CoordinateFamily p κ (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
        Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :=
  weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ relationSpace p _ n k r ⊔ null p _ n k r τ γ U j) * weightAtMost p _ _ 1 k
end

end ArithmeticCore.ConstantTuple2
