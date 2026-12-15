/- Reading edition
Defines explicit tower-type constants for field counting and generator reduction, and
states that the counting bounds hold with these constants and that composite constants are
dominated by them.
-/

import P.ExplicitBounds.T.TowerCountingReductionFramework
import P.ExplicitBounds.F.FieldGenerationCountingHypotheses

section

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity _root_.StatementData
    ArithmeticCore.Variants2.ExplicitConstants2.Torsion2 CountingFieldsBounds2.FieldCountReductions

def fiveLevelFieldCountConstant (d g : ℕ) : ℕ := expTower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

def FiveLevelFieldAndTorsionBounds : Prop := FieldsUnramifiedOutsideBound fiveLevelFieldCountConstant ∧
  DiscriminantMultiplicityBound fiveLevelFieldCountConstant ∧ NearlyLinearFieldCountBound fiveLevelFieldCountConstant ∧
      MalleFieldCountBound fiveLevelFieldCountConstant ∧
      ClassGroupTorsionBound fun d l g => fiveLevelFieldCountConstant ((d + 1) * l) g

def generatorCountThreshold (n c g : ℕ) : ℕ := expTower 4 (10 ^ 7 * (2 ^ (n + 4) ^ 4 * (c + g + 1)) ^ 6)

def ParameterizedMinimalCountReduction : Prop :=
  MinimalPolynomialCoefficientBound → LinearFormDerivativeControl → MinimalPolynomialRigidity → RigidIntegerPointCount →
      FieldCountReductions.BoundedGeneratorCount generatorCountThreshold

def FiveExponentialComparisons : Prop := (∀ d g, supportCountConstant (FieldCountReductions.recursiveCountingConstant
    FieldCountReductions.generatorHeightExponent
    generatorCountThreshold) d g ≤
  fiveLevelFieldCountConstant d g) ∧ ∀ d l g, powerClassCountConstant fiveLevelFieldCountConstant d l g ≤
      fiveLevelFieldCountConstant ((d + 1) * l) g

end ArithBounds.CountingFieldsBounds2.TowerConstants2
