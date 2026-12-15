/- Reading edition
Shows that a bound on the invariants implies the corresponding discriminant bound by
transferring the constant and comparing absolute values with a monotone inequality.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

@[expose] public section

namespace ArithmeticResults

theorem invariant_bound_implies_discriminant_bound : InvariantBoundImpliesDiscriminantBound := by
  intro h δ hδ
  obtain ⟨C, hC⟩ := h δ hδ
  refine ⟨C, fun W hΔ hMin2 => le_trans ?_ (hC W hΔ hMin2)⟩
  have hle : |W.Δ| ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| := le_max_right _ _
  exact_mod_cast hle

end ArithmeticResults
