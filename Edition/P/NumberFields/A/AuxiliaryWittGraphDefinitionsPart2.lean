/- Reading edition
Defines the witness variables, evaluated graph relations, auxiliary relation space, lifted
variables, binary Witt evaluation, root cofactors and a common binary weight bound.
-/

import P.NumberFields.B.BinaryFormWitnessSystemPart2
import P.Arithmetic.W.WittPerturbationAndDivisibilityStatements

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
    ArithmeticCore.NumberFields

abbrev Constraint (r : ℕ) : Type := witnessIndex r

namespace Constraint
variable {r : ℕ}
abbrev denominatorVar : Constraint r := .inl 0
abbrev numeratorVar : Constraint r := .inl 1
abbrev beta : Constraint r := .inl 2
abbrev normalize_with_positions : Constraint r := .inl 3
abbrev zeta : Constraint r := .inl 4
abbrev extraVar : Constraint r := .inl 5
abbrev combined_hypotheses : Constraint r := .inl 6
abbrev lead : Constraint r := .inl 7
abbrev bezoutFirst : Constraint r := .inl 8
abbrev bezoutSecond : Constraint r := .inl 9
abbrev coordinateSubmodule (j : Fin (r ^ 2 + 1)) : Constraint r := .inr j
end Constraint

abbrev auxVarDepth (r m : ℕ) : Constraint r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def evaluatedRelations (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) : CoordinateFamily p (Fin 5)
    (CoordPolynomial K (auxVarDepth r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m))) (wittVariables p (auxVarDepth r m) K) (ρ j)

def relationSubmodule2 (k : ℕ) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) :
    Submodule K (CoordPolynomial K (auxVarDepth r m)) :=
  relationSpace p K (m + 1) k (evaluatedRelations p K r m ρ)

def liftedVariable (y : Constraint r) : CoordPolynomial K (auxVarDepth r m) := wittFrobeniusSubstitution p (auxVarDepth r m) K (X y)

def wittVariablePair : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) :=
  ![wittVariables p (auxVarDepth r m) K Constraint.denominatorVar, wittVariables p (auxVarDepth r m) K Constraint.numeratorVar]

def wittRelationPolys (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (Constraint r) (WittVector p K) :=
  auxiliaryPolynomialSystem r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def evalAuxiliaryBinaryForm (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (CoordPolynomial K (auxVarDepth r m)) :=
  eval₂ (WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m))) (wittVariablePair p K r m) G

def rootCofactor {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (CoordPolynomial K (auxVarDepth r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar - WittVector.map C (θ w) * wittVariables p
        (auxVarDepth r m) K Constraint.denominatorVar)

end

def binaryWeightBound (q r : ℕ) (τ : Constraint r → ℝ) : ℝ :=
  max (τ Constraint.denominatorVar) (max (τ Constraint.numeratorVar) ((r * τ Constraint.beta +
      τ Constraint.normalize_with_positions) / q))

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
