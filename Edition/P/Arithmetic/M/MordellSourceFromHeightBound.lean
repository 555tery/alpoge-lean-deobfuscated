/- Reading edition
Applies the plane curve reduction to the uniform Witt vanishing theorem. This yields a
coordinate height bound over number fields of every degree for the irreducible models of
genus at least two.
-/

import P.Arithmetic.R.RationalPointHeightBoundAssembly
import P.Arithmetic.W.WittVanishingTowerEstimate

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds

theorem mordellProof : sourceMordell := all_degrees_mordell_of_witt uniform_witt_vanishing_holds

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
