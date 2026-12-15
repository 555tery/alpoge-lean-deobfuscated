/- Reading edition
Defines implications deriving the exceptional cubic discriminant bound from quartic root
estimates and descent, then deriving the coefficient bound from the discriminant bound.
-/

module
public import P.Arithmetic.Q.QuarticRootFieldsAndRamificationBounds
public import P.Arithmetic.Q.QuarticExceptionalPolynomialDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.Heights6

open StatementData ArithmeticCore.UniformDegreeBound2 IsDedekindDomain NumberField Real Module Height

def CubicDiscriminantBoundFromQuartics : Prop :=
  ExceptionalRootDifferenceHeightBound → QuarticExceptionalPolynomialDescent → QuarticRootFieldExistence → DiscriminantPrimeNormBound → RootConfigurationArithmeticBounds → RootDifferenceHeightLowerBound →
    ExceptionalCubicDiscriminantBound

def CubicCoefficientFromDiscriminant : Prop := ExceptionalCubicDiscriminantBound → ExceptionalCubicCoefficientBound2

end ArithmeticCore.Heights6
