/- Reading edition
Records implications stating that various algebraic size lemmas yield uniform statements
for all monotone growth functions dominating specific iterated exponential towers.
-/

module
public import P.Arithmetic.I.IteratedExponentialTowers
public import P.Arithmetic.A.AlgebraicModelAndDescentReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.ExplicitInequalities2
open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms

def TripleExpBaseStatement : Prop := RationalPairAbove expTower3 BoundedPrimitiveElement
def FactorizationFromLemmas : Prop :=
  ComplexSpecializationExists → ComplexGrowthBoundProperties → MonicRootGrowthBound → MonicFactorizationLifting → TripleExpBaseStatement → RationalPairAbove expTower8 IntegralTupleConstruction
def PrimitiveElementFromLemmas : Prop :=
  ComplexGrowthBoundProperties → ComplexSpecializationExists → PolynomialBoundsOfComplexGrowth → MinpolyAndComplementaryFactorBounds → RationalPairAbove expTower3 BoundedCommonDenominatorRepresentation
def FieldOperationsFromLemmas : Prop :=
  SmallPolynomialProperties → ComplexGrowthBoundProperties → MinpolyAndComplementaryFactorBounds → DerivationChainRule → RationalPairAbove expTower3 BoundedFractionOperations
def NonzeroPartialsFromLemmas : Prop :=
  ComplexGrowthBoundProperties → ComplexSpecializationExists → PolynomialBoundsOfComplexGrowth → MinpolyAndComplementaryFactorBounds → DerivationChainRule → RationalPairAbove expTower3 BoundedRelationWithNonzeroPartials
def WittFrameFromPartials : Prop := DerivationChainRule → RationalPairAbove expTower3 BoundedRelationWithNonzeroPartials → RationalPairAbove expTower8 BoundedMinorRelations
def LiftStageFromLemmas : Prop :=
  SmallPolynomialProperties → ComplexGrowthBoundProperties → ComplexSpecializationExists → MonicRootGrowthBound → MonicFactorizationLifting → PolynomialRootLifting → PolynomialBoundsOfComplexGrowth → MinpolyAndComplementaryFactorBounds →
    RationalPairAbove expTower3 BoundedCommonDenominatorRepresentation → RationalPairAbove expTower8 BoundedPresentationExists
def QuadExpStageFromLemmas : Prop :=
  SmallPolynomialProperties → ComplexGrowthBoundProperties → ComplexSpecializationExists → MonicRootGrowthBound → MonicFactorizationLifting → PolynomialRootLifting → PolynomialBoundsOfComplexGrowth → MinpolyAndComplementaryFactorBounds →
    RationalPairAbove expTower4 BoundedRelationDescent
def SixtyTowerStageFromLemmas : Prop :=
  RationalPairAbove expTower8 IntegralTupleConstruction → CoordinateDerivationsExist → RationalPairAbove expTower3 BoundedFractionOperations → DerivationChainRule → RationalPairAbove expTower8 BoundedPresentationExists →
    RationalPairAbove expTower8 BoundedMinorRelations → RationalPairAbove expTower60 SmallRelationOrModel

end ArithmeticCore.UniformSelection.ExplicitInequalities2
