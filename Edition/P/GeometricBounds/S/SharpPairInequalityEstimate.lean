/- Reading edition
Derives the target estimate for a growth function from an assumed sharp pair inequality,
by choosing realizing maps for transcendence data and checking a frame condition.
-/

import P.GeometricBounds.C.CoordinateFieldPairsAndPlaceTransfer

namespace ArithmeticCore.MilnorWood2.Cone
open StatementData NumberField ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
    ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

theorem estimate_from_sharp_pair : EstimateFromSharpPairInequality := by
  intro G sum s n r X x h₀ hx top hτ hFrameCond E _ _ z hz
  choose T hT using hτ
  have hT' : x ∘ T = X.τ := funext hT
  obtain ⟨hP, hD⟩ := DifferentialField.to_pair_size_and_coordinate_conditions h₀ hx top hT' hFrameCond
  have h := sum s (X.toPair2 x h₀ hx top) T hP hD E ⟨z.A, z.φ⟩ fun f hf => hz f (by simpa only [hT', growthValue] using hf)
  simp only [DifferentialField.to_pair_log_jacobian_eq, hT', norm_eq3, endpoint_bound_eq_overlap_integrals,
      complete_non_unit_log_norm_eq, val_eq_measure, complete_factorial_eq, growthValue] at h
  exact h.imp id fun h ℓ hℓ hw => h ℓ hℓ fun w => (hw w).imp fun _ hu => ⟨hu.1.1, hu.1.2, hu.2⟩

end ArithmeticCore.MilnorWood2.Cone
