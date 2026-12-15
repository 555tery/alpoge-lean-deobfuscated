/- Reading edition
Formulates a uniform bound on the number of projective preperiodic points for fixed
dimension, map degree, and bounded number field degree.
-/

import P.AdditionalResults.P.ProjectiveEndomorphismStatements
set_option autoImplicit false

namespace DerivationHeights

def Uniform3 : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | f.FrameReduction x.rep}.encard ≤ B

end DerivationHeights
