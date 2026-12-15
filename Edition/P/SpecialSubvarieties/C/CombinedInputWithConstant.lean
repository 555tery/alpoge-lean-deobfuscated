/- Reading edition
Converts one combined hypothesis into another by retaining two components and supplying
the natural number 24 as the additional witness.
-/

import P.SpecialSubvarieties.U.UniformZetaAndFrobeniusHypotheses
import P.SpecialSubvarieties.Z.ZeroFreeRegionFrobeniusInputs

theorem AnalyticNumberTheoryHypotheses.OrthogonalToBoth.to_combined_input (h :
    AnalyticNumberTheoryHypotheses.OrthogonalToBoth) : AnalyticNumberTheoryInputs.OrthogonalToBoth :=
    ⟨h.finite_coord_valuations_below_one, 24, h.ch⟩
