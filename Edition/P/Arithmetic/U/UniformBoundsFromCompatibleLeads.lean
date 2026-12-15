/- Reading edition
Formulates the reduction from coordinate bounds for every compatible choice of leading
indices to uniform coordinate bounds under positivity assumptions on the constants.
-/

module
public import P.Arithmetic.E.ExplicitLeadCoordinateHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
open HeightFunctions NumberField Height MvPolynomial Module ArithmeticCore.V.CenteredGaussianCombinations

def UniformBoundsOfCompatibleLeads2 : Prop := ∀ (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ), 0 < ε → 1 ≤ e → 0 ≤ C →
  (∀ lead, S.IsCompatibleLead lead → LeadCoordinateHeightBound S lead d ε e C) → ArithmeticCore.V.MatrixHeightBoundExists.UniformCoordinateBounds S d ε e C

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
