/- Reading edition
Defines weighted shifted relations, global join defects and recursive lattice expression
errors, then formulates degree bounds and reduction estimates outside exceptional sets of
primes.
-/

module

public import P.Auxiliary.P.PrimeReductionFiltrationLimits
public import P.Auxiliary.W.WeightedPlaceRelationBounds
public import P.Auxiliary.M.MidShiftSplitOfIntegerFiltrations
public import P.CoordinateModels.L.LatticeExpressionsAndStageData
public import P.Auxiliary.R.RationalVolumeIdentitiesAndBounds
public import P.Auxiliary.I.IntegratedStepDimension
public import P.Auxiliary.C.ClosedSublatticesOfFiltrationSteps
public import P.Auxiliary.P.PrimeLocalShiftedRelationBounds
public import P.Auxiliary.C.ConeAndPrimeWeightedCATZeroModels
public import P.Auxiliary.C.ConeGenerationAndReduction
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates
public import P.Auxiliary.P.PlacesAndBusemannFunctions
public import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
public import P.Auxiliary.P.PolynomialMatricesAndFrobeniusData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticCore.E.Preliminaries
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice
open AuxiliaryTheory.EffectiveMixedShimuraModelForm.FinitePlace2 (supportFunction)

def weightedShiftedRelation (A : ArithmeticModel) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ supportFunction m, Real.log ℓ * LocalRelations.localShiftedRel ℓ (φ * m.factorization ℓ) U U'

theorem finitePlace_weightedShiftedRelation_eq {R : GrowthScale} (S : FinitePlace2 R) (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) :
    S.weightedShiftedRelation m φ U U' = weightedShiftedRelation S.A m φ U U' := rfl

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

def hKPow : Prop := ∀ (A : ArithmeticModel) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ weightedShiftedRelation A m φ U U' ∧ weightedShiftedRelation A m φ U U' ≤ Real.log m * φ * rel U U'

def WeightedShiftedRelationTriangle : Prop := ∀ (A : ArithmeticModel) (m : ℕ) (φ : ℝ) (U U' targetSteps : A.M.Sub Unit), 0 ≤ φ →
  weightedShiftedRelation A m φ U targetSteps ≤ weightedShiftedRelation A m φ U U' + weightedShiftedRelation A m φ U' targetSteps

def GeometricPointStabilizers : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (m : ℕ) (φ : ℝ) (U U' V : A.M.Sub Unit), 0 ≤ φ → A.Generated U → A.Generated U' →
  weightedShiftedRelation A m φ (U ⊔ U') V ≤ weightedShiftedRelation A m φ U V + weightedShiftedRelation A m φ U' V + globalJoinDefect A U U' ∧
  weightedShiftedRelation A m φ V (U ⊓ U') ≤ weightedShiftedRelation A m φ V U + weightedShiftedRelation A m φ V U' + globalJoinDefect A U U'

def weightedShiftedRelationDeficitBound : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ → A.Generated U → A.Generated U' →
  Real.log m * φ * rel U U' - weightedShiftedRelation A m φ U U' ≤ globalJoinDefect A U U'

def hEAux7 : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ) (U U' : A.M.Sub Unit),
  (∀ f, 0 ≤ φ f) → Pairwise (fun f f' => Nat.Coprime (m f) (m f')) → A.Generated U → A.Generated U' →
  ∑ f, (Real.log (m f) * φ f * rel U U' - weightedShiftedRelation A (m f) (φ f) U U') ≤ globalJoinDefect A U U'

def degreeAndJoinDefectBounds : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (U U' : A.M.Sub Unit), A.Generated U → A.Generated U' →
  0 ≤ globalJoinDefect A U U' ∧ globalJoinDefect A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def hWLe3 : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : LatticeExpression α),
  x.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a)) → A.Generated (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ atomCount3 x * (D + 4)

def extendLie : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) → Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def PrimeSubsetSelection : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def ReductionSupInfDistBound : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.Generated U → A.Generated U' →
  dist2 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.localJoinDefect P U U' ∧
  dist2 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.localJoinDefect P U U'

def hVolumeBound : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : LatticeExpression α), x.everyAtom (fun a => A.Generated (f a)) →
  dist2 (A.red P (x.eval f)) (x.eval V) ≤ atomSum2 (fun a => dist2 (A.red P (f a)) (V a)) x + evalDefect A P f x

def ExistsLocalChart : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : LatticeExpression α),
  x.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ atomCount3 x * (4 + atomCount3 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → evalDefect A P f x ≤ atomCount3 x * η

end ArithmeticCore.E.Preliminaries
