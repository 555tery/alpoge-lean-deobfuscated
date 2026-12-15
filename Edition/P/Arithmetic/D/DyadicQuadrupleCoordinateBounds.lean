/- Reading edition
Proves that for integer quadruples in [N, 2N] the three signed combinations are bounded by
a third of the sum, together with a polynomial identity linking sum and sum of cubes.
-/

module
public import P.Arithmetic.E.EighthMomentForCubicWeylSums

@[expose] public section

namespace ArithmeticCore.IntegralPointCounting2.SumCubeCounting

namespace Coordinates2

theorem three_mul_abs_sub_le_add {N a b : ℤ} (ha : 2 * N ≤ a ∧ a ≤ 4 * N) (hb : 2 * N ≤ b ∧ b ≤ 4 * N) :
    3 * |a - b| ≤ a + b := by
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end Coordinates2

open Coordinates2 in
theorem includePointVariables : Coordinates2 := by
  intro N x hx
  have h := fun i => Finset.mem_Icc.mp (hx i)
  obtain ⟨h0, hAtZero⟩ := h 0
  obtain ⟨h1, hFirst⟩ := h 1
  obtain ⟨h2, h2'⟩ := h 2
  obtain ⟨h3, hTLe⟩ := h 3
  simp only [Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := three_mul_abs_sub_le_add (N := (N : ℤ)) (a := x 0 + x 1) (b := x 2 + x 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 + x 1 - x 2 - x 3 = x 0 + x 1 - (x 2 + x 3) by ring]
    linarith
  · have := three_mul_abs_sub_le_add (N := (N : ℤ)) (a := x 0 + x 2) (b := x 1 + x 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 - x 1 + x 2 - x 3 = x 0 + x 2 - (x 1 + x 3) by ring]
    linarith
  · have := three_mul_abs_sub_le_add (N := (N : ℤ)) (a := x 0 + x 3) (b := x 1 + x 2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 - x 1 - x 2 + x 3 = x 0 + x 3 - (x 1 + x 2) by ring]
    linarith
  · ring

end ArithmeticCore.IntegralPointCounting2.SumCubeCounting
