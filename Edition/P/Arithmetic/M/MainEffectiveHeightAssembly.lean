/- Reading edition
Combines transfer, section, growth, regularity, chart and counting hypotheses to obtain
conditional computable bounds for both ordinary and sharp discriminant heights.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem exists_pow_eval_lower_bound : HeightBoundReduction := by
  intro alg_of_size_finite_card_le2 transfer sections sectionData3 regular combine_lifted_inequalities periodBounds_simplify lang regularAux count pointCountBound2
  refine ⟨fun ⟨h₀, hc, jump_iterate_property⟩ => ?_, fun ⟨h₀, hc, jump_iterate_property⟩ => ?_⟩
  · have hTLeL := holds_above_iterate_one jump_iterate_property
    have ce := h₀.holds_above_succ_of_lift 0 fun _ h => alg_of_size_finite_card_le2 _ _ h
    have shiftedTeich := h₀.holds_above_succ_of_lift 0 fun _ h =>
      transfer _ _ h (hTLeL.at h₀ 0).height_bounds_of_growth_lift.1 (hTLeL.at h₀ 0).height_bounds_of_growth_lift.2.2.2.2.2.2.1
    have adjugateTracePairing := h₀.holds_above_succ_of_lift 1 fun _ h =>
      combine_lifted_inequalities _ _ h (hTLeL.at h₀ 1).height_bounds_of_growth_lift.1 (ce.at h₀ 1) (shiftedTeich.at h₀ 1)
    have hFirstLift := h₀.holds_above_succ_of_lift 2 fun _ h =>
      (periodBounds_simplify _ _ h (hTLeL.at h₀ 2).height_bounds_of_growth_lift.1 (hTLeL.at h₀ 2).height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 (adjugateTracePairing.at h₀ 2)).1
        (hTLeL.at h₀ 2).firstStep2
    have hs := h₀.holds_above_succ_of_lift 0 fun _ h => sections _ _ h (hTLeL.at h₀ 0).height_bounds_of_growth_lift.1
      (hTLeL.at h₀ 0).height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 (hTLeL.at h₀ 0).hSections5
    have la := h₀.holds_above_succ_of_lift 3 fun _ h => (lang _ _ h (hs.at h₀ 3)).1 (hFirstLift.at h₀ 3)
    have shiftedVertexProduct := h₀.holds_above_succ_of_lift 4 fun _ h => regularAux regular _ _ h (la.at h₀ 4)
    have pc := h₀.holds_above_succ_of_lift 0 fun _ h => count _ _ h
    have lc := h₀.holds_above_succ_of_lift 5 fun _ h =>
      pointCountBound2 _ _ h (pc.at h₀ 5) (la.at h₀ 5) (shiftedVertexProduct.at h₀ 5)
    have top : ∀ b, (jump2 weakAckermannBound)^[99 ^ 0] b ≤ weakAckermannJump b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨sectionData3 _ hc, (hFirstLift.next h₀) _ top, (la.next h₀) _ top, (shiftedVertexProduct.next h₀) _ top,
      (lc.next h₀) _ top⟩
  · have hTLeL := holds_above_iterate_one jump_iterate_property
    have adjugateTracePairing := h₀.holds_above_succ_of_lift 0 fun _ h =>
      combine_lifted_inequalities _ _ h (hTLeL.at h₀ 0).weak.height_bounds_of_growth_lift.1 (hTLeL.at h₀ 0).alg_of_size_finite_card_le2 (hTLeL.at h₀ 0).transfer
    have hFirstLift := h₀.holds_above_succ_of_lift 1 fun _ h => (periodBounds_simplify _ _ h (hTLeL.at h₀ 1).weak.height_bounds_of_growth_lift.1
      (hTLeL.at h₀ 1).weak.height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 (adjugateTracePairing.at h₀ 1)).2 (hTLeL.at h₀ 1).firstStep2
    have hs := h₀.holds_above_succ_of_lift 0 fun _ h => sections _ _ h (hTLeL.at h₀ 0).weak.height_bounds_of_growth_lift.1
      (hTLeL.at h₀ 0).weak.height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 (hTLeL.at h₀ 0).weak.hSections5
    have la := h₀.holds_above_succ_of_lift 2 fun _ h => (lang _ _ h (hs.at h₀ 2)).2 (hFirstLift.at h₀ 2)
    have top : ∀ b, (jump2 strongAckermannBound)^[99 ^ 0] b ≤ sharpHeightConstant b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨sectionData3 _ hc, (hFirstLift.next h₀) _ top, (la.next h₀) _ top⟩

end ArithmeticCore.EffectiveHeights
