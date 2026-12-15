/- Reading edition
Defines prime-weighted join defects, atom counts and evaluation defects of lattice
expressions. States propositions on degree bounds, singleton height bounds, base change,
coordinate recovery and exceptional prime sets for conjugation estimates.
-/

import P.Auxiliary.P.PrimeReductionFiltrationLimits
import P.Auxiliary.W.WeightedPlaceRelationBounds
import P.Auxiliary.M.MidShiftSplitOfIntegerFiltrations
import P.CoordinateModels.L.LatticeExpressionsAndStageData
import P.Auxiliary.R.RationalVolumeIdentitiesAndBounds
import P.Auxiliary.I.IntegratedStepDimension
import P.Auxiliary.C.ClosedSublatticesOfFiltrationSteps
import P.Auxiliary.P.PrimeLocalShiftedRelationBounds
import P.Auxiliary.C.ConeAndPrimeWeightedCATZeroModels
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates
import P.Auxiliary.P.PlacesAndBusemannFunctions
import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
import P.Auxiliary.P.PolynomialMatricesAndFrobeniusData

section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticCore.E.Preliminaries
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice
open AuxiliaryTheory.EffectiveMixedShimuraModelForm.FinitePlace2 (supportFunction)

def weightedShiftedRelation (A : ArithmeticModel) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ supportFunction m, Real.log ℓ * LocalRelations.localShiftedRel ℓ (φ * m.factorization ℓ) U U'

def globalJoinDefect (A : ArithmeticModel) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U'

def atomCount3 {α : Type} : LatticeExpression α → ℕ
  | .atom _ => 1
  | .sup x y => atomCount3 x + atomCount3 y
  | .inf x y => atomCount3 x + atomCount3 y

def atomSum2 {α : Type} (g : α → ℝ) : LatticeExpression α → ℝ
  | .atom a => g a
  | .sup x y => atomSum2 g x + atomSum2 g y
  | .inf x y => atomSum2 g x + atomSum2 g y

def evalDefect (A : ArithmeticModel) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : LatticeExpression α → ℝ
  | .atom _ => 0
  | .sup x y => evalDefect A P f x + evalDefect A P f y + A.localJoinDefect P (x.eval f) (y.eval f)
  | .inf x y => evalDefect A P f x + evalDefect A P f y + A.localJoinDefect P (x.eval f) (y.eval f)

def WeightedShiftedRelationBounds : Prop := ∀ (A : ArithmeticModel) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ weightedShiftedRelation A m φ U U' ∧ weightedShiftedRelation A m φ U U' ≤ Real.log m * φ * rel U U'

def WeightedShiftedRelationTriangle : Prop := ∀ (A : ArithmeticModel) (m : ℕ) (φ : ℝ) (U U' targetSteps : A.M.Sub Unit), 0 ≤ φ →
  weightedShiftedRelation A m φ U targetSteps ≤ weightedShiftedRelation A m φ U U' + weightedShiftedRelation A m φ U' targetSteps

def degreeAndJoinDefectBounds : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (U U' : A.M.Sub Unit),
    A.Generated U → A.Generated U' →
  0 ≤ globalJoinDefect A U U' ∧ globalJoinDefect A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def GeneratedEvalDegreeBound : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (α : Type) (f : α →
    A.M.Sub Unit) (D : ℝ) (x : LatticeExpression α),
  x.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a)) → A.Generated (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤
      atomCount3 x * (D + 4)

def extendLie : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def PrimeSubsetSelection : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def ReductionSupInfDistBound : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (P : Nat.Primes) (U U' :
    A.M.Sub Unit), A.Generated U →
    A.Generated U' →
  dist2 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.localJoinDefect P U U' ∧
  dist2 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.localJoinDefect P U U'

def ReductionEvalDistBound : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : LatticeExpression α), x.everyAtom (fun a => A.Generated (f a)) →
  dist2 (A.red P (x.eval f)) (x.eval V) ≤ atomSum2 (fun a => dist2 (A.red P (f a)) (V a)) x + evalDefect A P f x

def ExpressionDefectExceptionalPrimesBound : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (α : Type) (f : α →
    A.M.Sub Unit) (D η : ℝ)
    (x : LatticeExpression α),
  x.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ atomCount3 x * (4 + atomCount3 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → evalDefect A P f x ≤ atomCount3 x * η

end ArithmeticCore.E.Preliminaries
