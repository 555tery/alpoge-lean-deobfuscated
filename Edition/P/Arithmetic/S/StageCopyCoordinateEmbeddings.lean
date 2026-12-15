/- Reading edition
Defines the coordinate embedding into stage copy variables, the induced renaming algebra
map, the extended Witt variable family, and differences between original and copied Witt
variables.
-/

import P.Arithmetic.S.StageSubmoduleDefinition

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ)
  [Fact p.Prime] (N : ℝ)

variable (n) in
def copyCoordIndex (i : Fin s) (v : CoordIndex (fun _ : ι => n)) : CoordIndex (coordinateDepth ι κ φ n s) :=
  ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def copyRename (i : Fin s) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι =>
    n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (coordinateDepth ι κ φ n s) :=
  rename (copyCoordIndex (κ := κ) (φ := φ) n i)
def extendedWittVariables : CoordinateFamily p (AuxiliaryBounds ι κ φ s) (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) :=
  wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
def coordDifferenceWitt (i : Fin s) : CoordinateFamily p ι (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (coordinateDepth ι κ φ n s)) :=
  fun l => extendedWittVariables (κ := κ) (φ := φ) (n := n) p (.inl l) - extendedWittVariables (κ := κ) (φ := φ) (n := n) p
      (.inr (.inr (.inr (.inl (i, l)))))
end

end ArithmeticCore.ConstantTuple2
