/- Reading edition
Defines Kloosterman sums over modular units and proves symmetry in the coefficients and
transfer of a unit factor between them.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

namespace ZMod

noncomputable def kloostermanSum (n : ℕ) [NeZero n] (h k : ZMod n) : ℂ :=
  ∑ x : (ZMod n)ˣ, stdAddChar (h * (x : ZMod n) + k * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))

theorem kloostermanSum_comm (n : ℕ) [NeZero n] (h k : ZMod n) :
    kloostermanSum n h k = kloostermanSum n k h :=
  Fintype.sum_equiv (Equiv.inv _) _ _ fun x => by
    simp only [Equiv.inv_apply, inv_inv]
    rw [add_comm]

theorem kloostermanSum_mul_unit (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) (h k : ZMod n) :
    kloostermanSum n (u * h) k = kloostermanSum n h (u * k) :=
  Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x => by
    congr 1
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    linear_combination (-(k * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))) * u.mul_inv

end ZMod
