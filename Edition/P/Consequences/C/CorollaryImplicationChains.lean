/- Reading edition
Defines propositions packaging chains of hypotheses into central value bounds, large
torsion image, L-derivative bounds, uniform height bounds, and small exponent prime
conclusions, each conditional on named component statements.
-/

module
public import P.Consequences.E.ExplicitEllipticCurveBoundStatements
public import P.Consequences.M.ModularLevelAndPeriodBoundReductions

@[expose] public section

namespace ArithmeticResults

def CentralValueBoundChain : Prop :=
  CentralValueNumeratorBound → MinimalLevelOfFrickeEigenform → MinimalLevelDividesWeightedRadicalMul →
      CuspFormMellinContinuation → WeierstrassLFunction →
    AbcImpliesCentralValueBounds

def LargeTorsionImageChain : Prop := SmallImageHeightAndLargeImageBounds → AbcImpliesLargeTorsionImage

def LDerivativeBoundChain : Prop :=
  FrickeCentralDerivativeBound → LFunctionStripGrowthBound → ZeroFreeCentralDerivativeBound → AbcToInvariantBound →
      RealPeriodLowerBound → LatticePeriodLowerBound →
    MinimalLevelOfFrickeEigenform → MinimalLevelDividesWeightedRadicalMul → CuspFormMellinContinuation →
        WeierstrassLFunction → WeierstrassCoefficientBound →
      AbcImpliesLDerivativeBounds

def UniformHeightBoundChain : Prop := CanonicalHeightConvergence → ShortCurveBoundsImplyUniformBounds

def SmallExponentPrimeChain : Prop :=
  AbcBoundImpliesGcdScaledBound → GcdScaledAbcImpliesRadicalPowerBound → MinimalModelCommonScaleBound →
      RadicalPowerImpliesInvariantPower → AbcImpliesSmallExponentPrime

end ArithmeticResults
