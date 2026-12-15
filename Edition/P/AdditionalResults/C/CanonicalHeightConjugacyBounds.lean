/- Reading edition
Formulates effective bounds for the size of conjugate dynamical systems in terms of
canonical heights outside an exceptional hypersurface or along a dense orbit.
-/

import P.AdditionalResults.H.HomogeneousDynamicsHeightBound
import P.AdditionalResults.C.CanonicalHeightUniformityConjectures
set_option autoImplicit false

namespace AckermannBounds2
open MvPolynomial DerivationHeights.Y

def BoundedDescent : Prop := ∀ M δ β r, 1 ≤ M → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AsympMonotone K M δ β r), f.PrimeVanishingIdeal →
  ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : AsympMonotone K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.IsConjugate u g ∧
    (∃ e ≤ ack 7 (M + δ + β + Module.finrank ℚ K), H.IsHomogeneous e) ∧ ¬ f.VanishesToOrder (map (algebraMap K _) H) ∧ ∀ x : Fin (M + 1) → K, x ≠ 0 →
      f.On2 x → eval x H ≠ 0 → 1 + g.size ≤ (ack 7 (M + δ + β + Module.finrank ℚ K) : ℕ) * f.canon2 x
def Lang2 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupportingContext.ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.act2^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : SupportingContext.ProjectiveEndomorphism K N δ), (∀ y, g.act2 (u.1.mulVec y) = u.1.mulVec (f.act2 y)) ∧
      1 + DerivationHeights.size g ≤ (ack 8 (N + δ + Module.finrank ℚ K) : ℕ) * f.canon2 x

end AckermannBounds2
