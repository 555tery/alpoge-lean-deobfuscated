/- Reading edition
Shows that the weighted matrix height bound persists when both the polynomial size
allowance and the additive constant increase pointwise.
-/

module
public import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds

namespace MatrixHeightBoundMonotonicity

theorem small_mono18 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (h : HeightFunctions.Small2 β m G) : HeightFunctions.Small2 β n G :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

end MatrixHeightBoundMonotonicity

theorem matrix_height_bound_mono : MatrixHeightBoundMonotonicity := by
  intro d e C e' C' he hC h n σ ν B _ _ _ _ _ _ β ρ hcard hρ F _ _ hd x v hx hDetLe hv hvRho
  rcases h n σ ν B β ρ hcard hρ F hd x v hx hDetLe hv hvRho with ⟨H, hH, hs, hz⟩ | hle
  · exact Or.inl ⟨H, hH, MatrixHeightBoundMonotonicity.small_mono18 (he n) hs, hz⟩
  · refine Or.inr (hle.trans (add_le_add le_rfl (add_le_add le_rfl ?_)))
    exact_mod_cast hC n

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
