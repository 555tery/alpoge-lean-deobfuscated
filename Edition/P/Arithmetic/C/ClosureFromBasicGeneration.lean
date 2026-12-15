/- Reading edition
Proves the closure property, describing places and integral closures of a transcendental
function, from the basic generation bundle.
-/

import P.Arithmetic.G.GaussExtensionsAndApproximation
import P.Arithmetic.I.IntegralClosureOverValuationRing

namespace ArithmeticCore.Pipeline
open IntegralClosureOverValuation

theorem closure_of_basic_generated (h : HypBasicGenerated) : IntegralClosureProperties := by
  intro K L _ _ _ _ _ _ W hW f hf
  have hb := (h.basic K L W hW).2.2.1
  have g : gaussExtensionCondition W f := fun V hV => ⟨(hb V).2.1, ((hb V).2.2.2 f hV).2⟩
  have ne := extensions_nonempty h.structureValue W hf
  have := coordinateData.V.finite_dimensional_over_parameter hf
  obtain ⟨R, hR⟩ := exists_valuationSubring_extensions_eq_cover hf g ne
  have g' : IsCoverBase W f R := ⟨ne.imp fun V hV => ⟨hV, (hR _).2 ⟨V, hV, rfl⟩⟩, fun x => (isIntegral_iff_mem_all hR).2⟩
  refine ⟨extensions_finite hR, ne, cover_inv_eq h hW f, mem_integralClosure_iff_poles f, mem_integralClosure_iff_top_and_extensions h hW hf g', exists_trace_poly_coeff_mem h hW hf g', exists_unit_poly_mul_mem h hW hf g',
    fun V hV x hx => ?_, exists_lift_residues hR⟩
  obtain ⟨s, h1, h2, h3⟩ := exists_unit_multiplier hR hV hx
  exact exists_integral_unit_multiplier2 g (exists_unit_poly_mul_mem h hW hf g') hV h1 h2 h3

end ArithmeticCore.Pipeline
