/- Reading edition
Combines valuation frames for smooth forms with the weighted simplex condition to derive
the quantitative companion statement for homogeneous polynomial data.
-/

import P.Hypersurfaces.H.HypersurfaceReductionAssembly
import P.Hypersurfaces.F.FiniteValuationChartCriterion

set_option autoImplicit false
namespace SmoothHypersurfaces2
open MvPolynomial

theorem quantitative_companion_of_frames : UniformFrameExistence → weightedSimplex → AlgebraicOrIndependentLogForms := by
  intro fb hFlatRep n d N s e k K _ _ _ _ x g F hd hx _ hF hs hm
  have : CharZero k := (algebraMap k ℂ).charZero
  have key := ValuationRatioCharts.exists_chart_subset_iff e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb n d k K F _ hd hF hs (ValuationRatioCharts.finite_ratio_charts e x fun l => aeval x (g l))
    fun T hT O hO hTMem9 => hm O hO ((key O).1 ⟨T, hT, hTMem9⟩)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Or.inl ⟨h, fun α => ValuationRatioCharts.isAlgebraic_of_adjoin_empty_family _ _ (h3 α)⟩
  refine Or.inr ⟨p, m, τ, fun i => f * one2 τ i, hp, (hFlatRep k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, h6⟩ := h4 O hO
  obtain ⟨t, c, z, h7, hAuxBound, hGrowth⟩ := (hFlatRep k K p m τ (f * one2 τ i)).2 O _ ρ hO h5 (h6 i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(hAuxBound a e i).1, fun hb => (hAuxBound a e i).2 ((key O).2 hb)⟩, hGrowth⟩

end SmoothHypersurfaces2
