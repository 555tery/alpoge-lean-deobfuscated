/- Reading edition
Proves log(u+1) ≤ √u for u ≥ 0 and deduces that u ≤ a + b·log(u+1) with b ≥ 0 implies u ≤
2a + b².
-/

module
public import P.Roth.E.ExponentialZeroHeightBoundParameters

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

private theorem log_add_one_le_sqrt {u : ℝ} (hu : 0 ≤ u) : Real.log (u + 1) ≤ Real.sqrt u := by
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hExpBound := Real.sum_le_exp_of_nonneg hs0 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hExpBound
  rw [Real.log_le_iff_le_exp (by linarith)]
  nlinarith [mul_nonneg hs0 (sq_nonneg (Real.sqrt u - 3 / 2))]

theorem le_of_le_add_mul_log : LogarithmicInequalityBound := by
  intro u a b hu hb h
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h2 : u ≤ a + b * Real.sqrt u := by
    linarith [mul_le_mul_of_nonneg_left (log_add_one_le_sqrt hu) hb]
  nlinarith [sq_nonneg (b - Real.sqrt u)]

end ArithmeticCore.Roth2.Subspace2
