/- Reading edition
Formulates Gaussian step estimates, weighted distance inequalities and filtration
decomposition properties, together with implications connecting these estimates to lattice
reduction and degree bounds.
-/

module

public import P.Arithmetic.A.ArithmeticLatticeDefectsAndRelations

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticCore.E.Preliminaries
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice
open AuxiliaryTheory.EffectiveMixedShimuraModelForm.FinitePlace2 (supportFunction)

def UnipotentCriterion : Prop := ∀ (d b b' : ℝ), 0 < d →
  |scaledGaussianTail d b - scaledGaussianTail d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def totalVGram : Prop := ∀ (L : Type) [CompleteValuedLattice L] (y : Filtration2 L) (v : ℝ≥0), 0 < v →
  y.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = scaledGaussianTail (Real.sqrt v) c

def HasBoundedEqualityExpansion : Prop := ∀ (L : Type) [CompleteValuedLattice L] (x w : Filtration2 L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  dist2 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def reducedFiltrationStepEstimate : Prop := ∀ (A : ArithmeticModel) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 v → dist (A.restrictValue P y) w ≤ e →
  dist2 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def hCLeMul : Prop := ∀ (m : ℕ) (δ : Nat.Primes → ℝ), 2 ≤ m →
  ∑ ℓ ∈ supportFunction m, Real.log ℓ * δ ℓ ≤
    Real.log m * Real.sqrt ((∑ ℓ ∈ supportFunction m, Real.log ℓ / m.factorization ℓ * δ ℓ ^ 2) / Real.log m)

def centeredStepLocalDistanceBound : Prop := ∀ (A : ArithmeticModel) (m : ℕ) (w w' : A.M.F), (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → weightedShiftedRelation A m φ (w.center2.step a) (w'.center2.step (a - φ)) ≤ ∑ ℓ ∈ supportFunction m, Real.log ℓ *
    dist ((A.pl ℓ).nu2 ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).nu2 ((m.factorization ℓ : ℝ≥0) • w'))

def centeredStepQuadraticDistanceBound : Prop := ∀ (A : ArithmeticModel) (m : ℕ) (w w' : A.M.F), 2 ≤ m → (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → weightedShiftedRelation A m φ (w.center2.step a) (w'.center2.step (a - φ)) ≤ Real.log m * Real.sqrt
    ((∑ ℓ ∈ supportFunction m, Real.log ℓ / m.factorization ℓ *
      dist ((A.pl ℓ).nu2 ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).nu2 ((m.factorization ℓ : ℝ≥0) • w')) ^ 2) / Real.log m)

def WellFormed : Prop := ∀ (A : ArithmeticModel) (y : A.M.F) (a : ℤ) (k : ℕ), A.isFiniteBasic y →
  A.isFiniteBasic (UnitIntervalModel.centeredMid (a : ℝ) (k : ℝ≥0) y) ∧ A.isFiniteBasic (UnitIntervalModel.shiftedOuter (a : ℝ) (k : ℝ≥0) y)

def hKDLeW : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), LocalModels.IsIntegerStep y ρ →
  d.D (UnitIntervalModel.shiftedOuter (a : ℝ) (k : ℝ≥0) y) + d.D (UnitIntervalModel.centeredMid (a : ℝ) (k : ℝ≥0) y) = d.D y

def GrowthHypothesis : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), A.isFiniteBasic y → LocalModels.IsIntegerStep y ρ → 0 < k →
  ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ (k : ℝ) * -d.deg (y.step j) ≤ d.D (UnitIntervalModel.centeredMid (a : ℝ) (k : ℝ≥0) y)

end ArithmeticCore.E.Preliminaries

namespace ArithmeticCore.E.Preliminaries

def evalDegreeFromPairBounds : Prop := degreeAndJoinDefectBounds → hWLe3
def conjugationReduction : Prop := extendLie → degreeAndJoinDefectBounds → hWLe3 → ExistsLocalChart
def evalReductionFromSupInf : Prop := ReductionSupInfDistBound → hVolumeBound
def stepEstimateFromGaussianTailBounds : Prop := UnipotentCriterion → totalVGram → HasBoundedEqualityExpansion
def reducedStepFromStepEstimate : Prop := HasBoundedEqualityExpansion → reducedFiltrationStepEstimate
def quadraticBoundFromLocalDistance : Prop := hCLeMul → centeredStepLocalDistanceBound → centeredStepQuadraticDistanceBound

end ArithmeticCore.E.Preliminaries
