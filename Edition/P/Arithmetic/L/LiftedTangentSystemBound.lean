/- Reading edition
Defines the implication from centered Gaussian assumptions, tangent place estimates and
system bounds to a bound for the lifted growth function.
-/

module
public import P.Arithmetic.E.ExplicitLeadCoordinateHeightBounds
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
public import P.Vojta.E.ExplicitHeightBoundImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
open HeightFunctions NumberField Height MvPolynomial Module ArithmeticCore.V.CenteredGaussianCombinations ArithmeticCore.V.Vojta

def LiftedBoundFromTangentSystems : Prop := IsCenteredGaussian → ∀ G G' : ℕ → ℕ, Lift G G' → ArithmeticCore.V.Main7.Compatibility.RationalTangentPlaceSumBound G →
  ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SystemReduction G → ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.ExceptionalOfGridBoundaryExceptional G → UniformLeadGrowthBound G'

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
