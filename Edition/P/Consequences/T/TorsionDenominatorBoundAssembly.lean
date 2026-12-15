/- Reading edition
Combines descent, valuation and embedded product estimates for stable lines and uses a
pole order alternative to derive the prime-to-p degree denominator bound.
-/

module

public import P.Consequences.T.TorsionDescentAndDenominatorInputs

@[expose] public section

namespace ArithmeticResults

theorem stable_line_bound_of_product_bounds (hr : StableCyclicTorsionProductDescends) (ho :
    GeometricTorsionValuationBounds) (he : EmbeddedTorsionProductLowerBound)
    (hc : LocalProductBoundsImplyRadicalBound) : StableLineDenominatorBound := by
  obtain ⟨B, hB⟩ := he
  obtain ⟨C, hC⟩ := hc B
  refine ⟨C, fun F _ _ W p T hΔ hp h3 hT hst => ?_⟩
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hC F p _ ρ hp h3 h0 hw (hB F W p T ρ hΔ hp h3 hT hρ)

theorem prime_to_p_bound_of_pole_alternative (ho : TorsionFieldPoleOrderAlternative) (hc :
    PoleAlternativeImpliesRadicalBound) : PrimeToPDegreeDenominatorBound := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
    hC F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)⟩

end ArithmeticResults
