/- Reading edition
Combines growth comparisons, approximation hypotheses and auxiliary numerical estimates to
obtain the logarithmic cotangent conclusion for the third growth function.
-/

module
public import P.Consequences.U.UniformArithmeticCosetBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2

open UniformArithmeticBoundsReduction in
theorem log_cotangent_of_growth_estimates : UniformArithmeticBoundsReduction := by
  intro G G' G'' hIndexJ hJ' hT hGEstimate hGAux3 hMLe4 hFE hSqrtBound2 hGEstimate2 hApproximation hTH hAEstimate
      g k _ _ θ r ι ι' _ ρ hρ ω G₀ homogeneous_eq_span_variable_pow hClosed4 hΛ hsize
    hDistEq K _ _ o ζ hgen σ hσ hSigmaAux5 F E _ _ _ _ _ _ _ _ P n z hSigmaAction3 hn hz
  have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact exists_coset_with_degree_and_height_bounds hIndexJ hJ' hT hGEstimate hGAux3 hMLe4 hFE hSqrtBound2
      hGEstimate2 hApproximation hTH hAEstimate ⟨k, r, ι, ρ, hρ, ω, G₀, homogeneous_eq_span_variable_pow, hClosed4, E⟩
    ⟨inferInstance, hsize, hDistEq⟩ hΛ K o ζ hgen hσ hSigmaAux5 F P n z hSigmaAction3 hn hz

end ArithmeticResults.LogCotangent2
