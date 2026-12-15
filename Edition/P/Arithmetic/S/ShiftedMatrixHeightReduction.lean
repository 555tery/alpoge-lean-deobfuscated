/- Reading edition
Defines a reduction yielding matrix height bounds with both growth functions shifted by
the dimension under the stated growth and auxiliary hypotheses.
-/

module
public import P.Arithmetic.U.UniformBoundsFromCompatibleLeads
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates
public import P.AdditionalResults.J.JacobianMinorHeightBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
open HeightFunctions NumberField Height MvPolynomial Module ArithmeticCore.V.CenteredGaussianCombinations ArithmeticCore.V.Vojta

def ShiftedMatrixHeightReduction : Prop := UniformBoundsOfCompatibleLeads2 → ∀ (G : ℕ → ℕ) (d : ℕ), Good G → UniformLeadGrowthBound G →
  MatrixHeightBound d (fun n => G (n + d)) (fun n => G (n + d))

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
