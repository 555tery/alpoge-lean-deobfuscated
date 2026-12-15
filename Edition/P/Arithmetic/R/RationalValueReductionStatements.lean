/- Reading edition
Defines implications connecting point finiteness, logarithmic derivative bounds, function
field integrality and radical estimates to their respective input hypotheses.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions
public import P.Vojta.E.EffectiveAtlasAndHeightStatements
public import P.Consequences.C.CurveDifferentialsAndTaylorDeterminants
public import P.Roth.S.SubspaceAndRadicalBoundStatements

@[expose] public section

namespace ArithmeticCore.Deduction2.RationalValues2

def RegularFormsFromBombieriLang : Prop := ∀ G : ℕ → ℕ, ArithmeticCore.V.SchemeSetting2.ImportedBombieriLangWith G →
    RegularFormsPointFiniteness

def PadicBoundFromLogDerivativeControl : Prop := ArithmeticCore.V.TensorValuationExtension.AlgebraicLogDerivativeControl →
    LogDerivativeIntegralityUnderAlgebraicity

def IntegralDichotomyFromDualBasisBounds : Prop := LogDerivativeIntegralityUnderAlgebraicity →
    ArithmeticResults.Curves2.RegularDualBasisExistence → ArithmeticResults.Curves2.TraceDualCriterion →
  ArithmeticResults.Curves2.DifferentialBasisProperties → FunctionFieldIntegralDichotomy

def UniformZeroSumToPrimitiveRadicalBound : Prop := ∀ A : ℕ → ℕ → ℕ →
    ℕ, ArithmeticCore.Roth2.Subspace2.UniformZeroSumRadicalBound A → PrimitiveSumRadicalBound (A 2 1 0 + A 3 1 0)

end ArithmeticCore.Deduction2.RationalValues2
