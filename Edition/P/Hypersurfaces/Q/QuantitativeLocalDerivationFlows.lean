/- Reading edition
Constructs local complex flows for derivations of finitely generated algebras with a
quantitative radius bound and preservation of nonvanishing for elements satisfying D e = e
u.
-/

import P.Hypersurfaces.E.EnergyAndLogarithmicChartStatements
import P.Hypersurfaces.A.AnalyticFlowsFromAlgebraDerivations

namespace SmoothHypersurfaces2

theorem exists_bounded_local_derivation_flow : PolynomialRadiusDerivationFlow := by
  intro k A ι _ _ _ _ _ y D t
  obtain ⟨c, B, importedConstantZero, d⟩ := AnalyticDerivationFlows.all D t
  refine ⟨c, 2 * B * (c + 1), by positivity, fun φ R r l => AnalyticDerivationFlows.exists_flow_of_summable_derivatives (by positivity) φ fun a => ?_⟩
  obtain ⟨e, b, h⟩ := AnalyticDerivationFlows.ex t a
  exact h.summable_norm_iterated_derivation importedConstantZero d φ r l

end SmoothHypersurfaces2
