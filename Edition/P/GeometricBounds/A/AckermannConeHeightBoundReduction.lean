/- Reading edition
Bounds the frame growth function by five iterates of ack 4 and combines parameter and
frame estimates to obtain the uniform cone height bound.
-/

import P.GeometricBounds.I.IteratedGrowthConeHeightReduction
import P.GeometricBounds.A.AckermannGrowthIterationEstimates
import P.Vojta.E.EffectiveTangentAndRadicalBoundTargets

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

theorem towerBound_le_ack (g : ℕ) : AtlasAssembly.arithmeticTowerBound g ≤ (ack 4)^[5] g := by
  refine (tower_le_ack_four 5 _).trans ?_
  have is_unit_of_componentwise_is_unit : ∀ f : ℕ → ℕ, Monotone f → (∀ x, 4 * 2 ^ x ≤ f x) → f (5 + 10 ^ 8 * (g + 1) ^ 3) ≤ f^[5] g := by
    intro f hf h
    have lt : ∀ x, 4 * (x + 1) ≤ f x := fun x => (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self).trans (h x)
    refine hf (show _ ≤ f (f (f (f g))) from le_trans ?_ (h _))
    have h₁ := lt g
    have h₂ := lt (f g)
    have h₃ := lt (f (f g))
    have a : (g + 1) ^ 3 ≤ (2 ^ g) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self 3
    have b : 2 ^ (g * 3 + 27) ≤ 2 ^ f (f (f g)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ g.succ_pos
    rw [pow_add, pow_mul] at b
    nlinarith
  exact is_unit_of_componentwise_is_unit _ (ack_mono_right 4) four_mul_two_pow_le_ack_four

theorem cone_height_bound_of_explicit_inputs (e : CombinedExplicitBoundsForm.AuxiliaryParameterEstimates) (p :
    Cone.AuxiliaryParameterEstimates) (frames : AtlasAssembly.ExplicitTangentAndRadicalBounds) :
    UniformConeHeightBound fun s => ack 18 (s + 5) :=
  ten_jump_cone_height_reduction e p ack_four_iterate_is_growth towerBound_le_ack frames.1 _ fun g =>
    ((ack_four_iterate_is_growth.jump_iterate_mono 10 1 g).trans (eleven_jumps_le_ack_sixteen g)).trans (ack_mono_left _ (by norm_num))

end ArithmeticCore.MilnorWood2.Cone
