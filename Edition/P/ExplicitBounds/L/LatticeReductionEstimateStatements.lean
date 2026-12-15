/- Reading edition
Defines weighted prime relations and accumulated lattice expression defects, then states
degree, exceptional prime, reduction distance and Gaussian filtration estimates.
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

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.LatticeReductionBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice
open AuxiliaryTheory.EffectiveMixedShimuraModelForm.FinitePlace2 (supportFunction)

def shiftedRelation (A : ArithmeticModel) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ supportFunction m, Real.log ℓ * LocalRelations.localShiftedRel ℓ (φ * m.factorization ℓ) U U'

def totalJoinDefect (A : ArithmeticModel) (U U' : A.M.Sub Unit) : ℝ :=
  ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U'

def atomCount2 {α : Type} : LatticeExpression α → ℕ
  | .atom _ => 1
  | .sup x y => atomCount2 x + atomCount2 y
  | .inf x y => atomCount2 x + atomCount2 y

def atomSum {α : Type} (g : α → ℝ) : LatticeExpression α → ℝ
  | .atom a => g a
  | .sup x y => atomSum g x + atomSum g y
  | .inf x y => atomSum g x + atomSum g y

def expressionDefect (A : ArithmeticModel) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : LatticeExpression α → ℝ
  | .atom _ => 0
  | .sup x y => expressionDefect A P f x + expressionDefect A P f y + A.localJoinDefect P (x.eval f) (y.eval f)
  | .inf x y => expressionDefect A P f x + expressionDefect A P f y + A.localJoinDefect P (x.eval f) (y.eval f)

def ShiftedRelationRange : Prop := ∀ (A : ArithmeticModel) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ shiftedRelation A m φ U U' ∧ shiftedRelation A m φ U U' ≤ Real.log m * φ * rel U U'

def ShiftedRelationTriangle : Prop :=
  ∀ (A : ArithmeticModel) (m : ℕ) (φ : ℝ) (U U' targetSteps : A.M.Sub Unit), 0 ≤ φ →
    shiftedRelation A m φ U targetSteps ≤ shiftedRelation A m φ U U' + shiftedRelation A m φ U' targetSteps

def JoinDefectDegreeBounds : Prop :=
  ∀ (A : ArithmeticModel) (d : DegreeTheory A) (U U' : A.M.Sub Unit), A.Generated U → A.Generated U' →
    0 ≤ totalJoinDefect A U U' ∧ totalJoinDefect A U U' ≤ 4 - d.deg U - d.deg U' ∧
    d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def ExpressionDegreeBound : Prop :=
  ∀ (A : ArithmeticModel) (d : DegreeTheory A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : LatticeExpression α),
    x.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a)) →
      A.Generated (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ atomCount2 x * (D + 4)

def SummableExceptionalPrimeBound : Prop :=
  ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
    ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def FiniteExceptionalPrimeBound : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ),
  (∀ P ∈ s, 0 ≤ f P) → ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def ExpressionDefectPrimeBound : Prop :=
  ∀ (A : ArithmeticModel) (d : DegreeTheory A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : LatticeExpression α),
    x.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ atomCount2 x * (4 + atomCount2 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → expressionDefect A P f x ≤ atomCount2 x * η

def ReductionJoinMeetBounds : Prop :=
  ∀ (A : ArithmeticModel) (_ : DegreeTheory A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.Generated U → A.Generated U' →
    dist2 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.localJoinDefect P U U' ∧
    dist2 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.localJoinDefect P U U'

def ExpressionReductionBound : Prop :=
  ∀ (A : ArithmeticModel) (_ : DegreeTheory A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
    (V : α → (A.res P).M.Sub Unit) (x : LatticeExpression α), x.everyAtom (fun a => A.Generated (f a)) →
    dist2 (A.red P (x.eval f)) (x.eval V) ≤
      atomSum (fun a => dist2 (A.red P (f a)) (V a)) x + expressionDefect A P f x

def ExpressionReductionPrimeBound : Prop :=
  ∀ (A : ArithmeticModel) (d : DegreeTheory A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : LatticeExpression α),
    x.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ atomCount2 x * (4 + atomCount2 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
        dist2 (A.red P (x.eval f)) (x.eval V) ≤
          atomSum (fun a => dist2 (A.red P (f a)) (V a)) x + atomCount2 x * η

def GaussianTailLipschitz : Prop := ∀ (d b b' : ℝ), 0 < d →
  |scaledGaussianTail d b - scaledGaussianTail d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def GaussianStepValue : Prop := ∀ (L : Type) [CompleteValuedLattice L] (y : Filtration2 L) (v : ℝ≥0), 0 < v →
  y.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 v →
    ∀ c : ℝ, val (y.step c) = scaledGaussianTail (Real.sqrt v) c

def GaussianStepDistanceBound : Prop :=
  ∀ (L : Type) [CompleteValuedLattice L] (x w : Filtration2 L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
    w.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
    dist2 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def ReducedGaussianStepDistanceBound : Prop :=
  ∀ (A : ArithmeticModel) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ),
    0 < v → 0 < r → w.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 v →
    dist (A.restrictValue P y) w ≤ e →
    dist2 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def LatticeReductionEstimates : Prop :=
  ShiftedRelationRange ∧ ShiftedRelationTriangle ∧ JoinDefectDegreeBounds ∧ ExpressionDegreeBound ∧
    SummableExceptionalPrimeBound ∧ FiniteExceptionalPrimeBound ∧ ExpressionDefectPrimeBound ∧ ReductionJoinMeetBounds ∧
        ExpressionReductionBound ∧
    ExpressionReductionPrimeBound ∧ GaussianTailLipschitz ∧ GaussianStepValue ∧ GaussianStepDistanceBound ∧
    ReducedGaussianStepDistanceBound

end ArithBounds.LatticeReductionBounds
