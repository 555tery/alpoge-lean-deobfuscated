/- Reading edition
States a Lipschitz bound for scaled Gaussian tails, the step values of Gaussian
filtrations, and a stability bound for steps of nearby filtrations. Also records the
implications linking these estimate statements.
-/

import P.Arithmetic.A.ArithmeticLatticeEstimateStatements

section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticCore.E.Preliminaries
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice
open AuxiliaryTheory.EffectiveMixedShimuraModelForm.FinitePlace2 (supportFunction)

def UnipotentCriterion : Prop := ∀ (d b b' : ℝ), 0 < d →
  |scaledGaussianTail d b - scaledGaussianTail d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def totalVGram : Prop := ∀ (L : Type) [CompleteValuedLattice L] (y : Filtration2 L) (v : ℝ≥0), 0 < v →
  y.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = scaledGaussianTail (Real.sqrt v) c

def HasBoundedEqualityExpansion : Prop := ∀ (L : Type) [CompleteValuedLattice L] (x w : Filtration2 L) (v :
    ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  dist2 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def reducedFiltrationStepEstimate : Prop := ∀ (A : ArithmeticModel) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0)
    (e r b : ℝ), 0 < v → 0 < r →
  w.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 v → dist (A.restrictValue P y) w ≤ e →
  dist2 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

end ArithmeticCore.E.Preliminaries

namespace ArithmeticCore.E.Preliminaries

def evalDegreeFromPairBounds : Prop := degreeAndJoinDefectBounds → GeneratedEvalDegreeBound
def conjugationReduction : Prop := extendLie → degreeAndJoinDefectBounds → GeneratedEvalDegreeBound →
    ExpressionDefectExceptionalPrimesBound
def evalReductionFromSupInf : Prop := ReductionSupInfDistBound → ReductionEvalDistBound
def stepEstimateFromGaussianTailBounds : Prop := UnipotentCriterion → totalVGram → HasBoundedEqualityExpansion
def reducedStepFromStepEstimate : Prop := HasBoundedEqualityExpansion → reducedFiltrationStepEstimate

end ArithmeticCore.E.Preliminaries
