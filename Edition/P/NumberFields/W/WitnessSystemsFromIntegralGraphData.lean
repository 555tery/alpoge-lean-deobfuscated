/- Reading edition
Combines the shear threshold, existence of integral graph data and bounds on those data to
establish existence of witness systems.
-/

import P.NumberFields.I.IntegralCoordinatesAndWittGraphData

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open ArithmeticCore.NumberFields

theorem graph_data_of_integral_components (hE : ShearThresholdBound) (hR : IntegralGraphDataExists) (hF :
    GraphBoundsOfIntegralData) : WitnessSystemExistence := by
  intro F _ _ q r K G H a b hr hG hH hc hb hRel hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb hRel ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end ArithmeticCore.NumberFields.CoordDual.Data2
