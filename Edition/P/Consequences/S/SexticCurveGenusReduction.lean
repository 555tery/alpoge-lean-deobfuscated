/- Reading edition
Defines the curve model and differential hypotheses used to establish genus at least two
and deduce a uniform bound for rational square values of sextics.
-/

module
public import P.Consequences.S.SymmetricExcessReductionParameters

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open Polynomial ArithmeticResults.Curves2

def SquarefreeQuadraticCurveModel : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → 0 < f.natDegree → importedIsModel (X ^ 2 - C f) t y → IsCurveFunctionField k K

def SexticRegularDifferentials : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → y ^ 2 = aeval t f → y ≠ 0 →
      IsRegularDifferentialCoeff k t y⁻¹ ∧ IsRegularDifferentialCoeff k t (t * y⁻¹)

def SexticCurveGenusLowerBound : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → importedIsModel (X ^ 2 - C f) t y → IsCurveFunctionField k K ∧ 2 ≤ genus2 k K

def SexticGenusReduction : Prop :=
  TwoChartIntegralBasisExistence → DifferentialBasisProperties → SquarefreeQuadraticCurveModel →
      SexticRegularDifferentials → SexticCurveGenusLowerBound

def SexticSquareValueReduction : Prop :=
  ExistsModelOfIrreducible → SexticCurveGenusLowerBound → ∀ G : ℕ → ℕ, UniformAffineZeroCountBound G → SexticGenusTwoPointBound (G 7)

end ArithmeticResults.HyperellipticHeights
