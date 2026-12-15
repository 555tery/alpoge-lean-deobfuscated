/- Reading edition
Formulates a uniform lower bound on the canonical height of nonzero non-preperiodic points
for degree-δ projective endomorphisms of the projective plane over number fields, decaying
exponentially in a power of the field degree.
-/

import P.AdditionalResults.P.ProjectiveEndomorphismStatements
set_option autoImplicit false

namespace SupportingContext

def LowerHeightBound : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.FrameReduction x → 1 ≤ (δ : ℝ) ^ (c * Module.finrank ℚ K ^ κ) * f.canon2 x

end SupportingContext
