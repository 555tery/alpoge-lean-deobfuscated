/- Reading edition
Establishes the existence of a normalized complex exponential map for an abelian variety
using local parameters indexed by its dimension.
-/

import P.Periods.P.PeriodRealizationHeightBoundPredicates
import P.AdditionalResults.U.UniformizationAndLatticeConsequences

namespace PeriodLatticeRealization

open AbelianVarietyGalois

theorem exists_normalized_exponential {K : ComplexSubfield} (X : AbelianVariety3 K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ CoordinateFamily X σ), IsNormalizedExponential (U := U) t u := by
  obtain ⟨c⟩ := Hypotheses.exists_uniformization_coordinates K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end PeriodLatticeRealization
