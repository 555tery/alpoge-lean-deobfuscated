/- Reading edition
Combines two component results under shared auxiliary hypotheses to obtain both
conclusions for the larger growth function and its associated parameter.
-/

module
public import P.Consequences.S.SinglePolynomialHeightBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2

theorem paired_growth_conclusions_of_aux : AssembleEffectiveHeightBounds :=
    fun _ _ hIndexJ hT hG6 hPIn hMainEstimate4 hIntegrable7 hIM hCos =>
  ⟨AssembleEffectiveHeightBounds.single_polynomial_height_bound hIndexJ hT hG6 hPIn hMainEstimate4 hIM hCos,
    AssembleEffectiveHeightBounds.polynomial_family_height_bound hIndexJ hT hG6 hPIn hMainEstimate4 hIntegrable7 hCos⟩

end ArithmeticResults.LogCotangent2
