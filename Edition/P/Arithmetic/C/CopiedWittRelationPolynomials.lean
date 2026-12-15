/- Reading edition
Defines Witt relation spaces, embeddings into indexed copies, polynomial and monomial
factors for successive stages, and the resulting numerator exponents.
-/

module
public import P.Arithmetic.S.SquarefreeFormFactorizationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

abbrev auxVarDepth (r m : ℕ) : Constraint r → ℕ := fun _ => m + 1

def frobeniusRootMatrix (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def evaluatedRelations (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) : CoordinateFamily p (Fin 5) (CoordPolynomial K (auxVarDepth r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m))) (wittVariables p (auxVarDepth r m) K) (ρ j)

def relationSubmodule2 (k : ℕ) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) : Submodule K (CoordPolynomial K (auxVarDepth r m)) :=
  relationSpace p K (m + 1) k (evaluatedRelations p K r m ρ)

def productRelationSpace (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) :
    Submodule K (CoordPolynomial K (constraintDepth d r m)) :=
  relationSpace p K (m + 1) k (wittRelationFamily3 p K d r m ρ)

def embedCopy (i : Fin d) : CoordPolynomial K (auxVarDepth r m) →ₐ[K] CoordPolynomial K (constraintDepth d r m) :=
  ev (p := p) K (auxVarDepth r m) (fun y => wittVariables p (constraintDepth d r m) K (y, i))

def liftedVariable (y : Constraint r) : CoordPolynomial K (auxVarDepth r m) := wittFrobeniusSubstitution p (auxVarDepth r m) K (X y)

def wittVariablePair : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) :=
  ![wittVariables p (auxVarDepth r m) K Constraint.denominatorVar, wittVariables p (auxVarDepth r m) K Constraint.numeratorVar]

end

section Approximation3
variable (K : Type) [Field K] (d r : ℕ)

def evalCopyForm (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Constraint r × Fin d) K :=
  aeval ![X (Constraint.denominatorVar, i), X (Constraint.numeratorVar, i)] (h i)

def scaledPolynomialCopy (baseDegree2 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Constraint r × Fin d) K :=
  X (Constraint.denominatorVar, i) ^ baseDegree2 * evalCopyForm K d r h i

def numeratorPowerProduct (baseDegree2 E : ℕ) (δ : Fin d → ℕ) (i : Fin d) : MvPolynomial (Constraint r × Fin d) K :=
  X (Constraint.denominatorVar, i) ^ (baseDegree2 + δ i) * (∏ i' ∈ Finset.univ.erase i, X (Constraint.denominatorVar, i')) ^ E

def stageProduct2 (baseDegree2 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    MvPolynomial (Constraint r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), scaledPolynomialCopy K d r baseDegree2 h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), numeratorPowerProduct K d r baseDegree2 (E ((i : ℕ) + 1)) δ i

def finalNumeratorExponent (baseDegree2 : ℕ) (E : ℕ → ℕ) (δ : Fin d → ℕ) (i : Fin d) : ℕ :=
  baseDegree2 + δ i + ∑ i' ∈ Finset.univ.erase i, E ((i' : ℕ) + 1)

def copiedBezoutRelation (c : K) (i : Fin d) : MvPolynomial (Constraint r × Fin d) K :=
  X (Constraint.bezoutFirst, i) * X (Constraint.denominatorVar, i) + X (Constraint.bezoutSecond, i) * X (Constraint.numeratorVar, i) - C c

end Approximation3

end ArithmeticCore.Gadget.MonicPolynomialData
