/- Reading edition
Defines the iterated derivation operator that repeatedly applies an indexed family of
algebra derivations along a list of indices to an algebra element via right folding.
-/

import P.AdditionalResults.D.DiscreteValuationPlacesAndOrders
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext

def shiftDerivation {R K ι : Type} [CommRing R] [CommRing K] [Algebra R K] (D : ι → Derivation R K K) (l : List ι) (g : K) : K :=
  l.foldr (fun i x => D i x) g

end BoundContext
