/- Reading edition
Defines a logarithmically weighted prime sum, a power decay condition on its integrated
error and the corresponding primitive in logarithmic coordinates.
-/

module

public import Mathlib

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter

noncomputable def logWeightedPrimeSum2 (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊X⌋₊ with p.Prime, log p * log (X / p)

def HasIntegratedPrimeErrorBound (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x,
    ∫ X in x..x', (logWeightedPrimeSum2 X - X) / X ^ 2 ≤ C * x ^ (-δ)

noncomputable def logPrimeErrorPrimitive (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (logWeightedPrimeSum2 (exp u) * exp (-u) - 1)

end ZeroEstimates
