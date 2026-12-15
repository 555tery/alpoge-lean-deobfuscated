/- Reading edition
Uses auxiliary reduction data to obtain simultaneous valuation inequalities involving
generators, indexed numerator and denominator elements, and powers with exponent m + 1.
-/

import P.Hypersurfaces.H.HypersurfaceReductionAssembly
import P.Hypersurfaces.G.GeneratingCoordinatesForValuationBounds

set_option autoImplicit false
namespace SmoothHypersurfaces2

theorem simultaneous_valuation_power_bounds : CommonModelForValuationBounds := fun k E J _ _ _ _ _ _ p A _ τ κ _ a b hA h => by
  obtain ⟨q, z, M, X, h1, h2, h3, h4, h5, h6⟩ := ValuationGeneratingCoordinates.exists_generators_with_valuation_bounds k E J (Fin (p + 1)) A (one2 τ) κ a b hA h
  have ne : ∀ i, (X i : E) ≠ 0 := fun i => by simpa using h1 i
  exact ⟨q, z, ⟨M, fun i => (X i : E) / X 0, div_self (ne 0), fun i => div_ne_zero (ne i) (ne 0), h2⟩, X, h3, h4, fun _ => rfl, fun W _ => h5 W, h6⟩

end SmoothHypersurfaces2
