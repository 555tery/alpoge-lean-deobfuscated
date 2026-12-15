/- Reading edition
Transfers an eventual bound with the same threshold by applying the quotient and remainder
identity for 3ᵏ divided by 2ᵏ.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

theorem eventual_bound_of_power_div_mod : ThreePowerRemainderOfThreeHalvesGap := by
  rintro ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk => ?_⟩
  by_contra! hle
  have hDivEq2 : 2 ^ k * (3 ^ k / 2 ^ k) + 3 ^ k % 2 ^ k = 3 ^ k := Nat.div_add_mod _ _
  have hCongr3 : 3 ^ k % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  set q := 3 ^ k / 2 ^ k
  set r := 3 ^ k % 2 ^ k
  have hDivReal : (2 : ℝ) ^ k * q + r = 3 ^ k := by exact_mod_cast hDivEq2
  have hRemLt : (r : ℝ) < 2 ^ k := by exact_mod_cast hCongr3
  have hleReal : (2 : ℝ) ^ k ≤ r + q := by exact_mod_cast hle
  have ht : (0 : ℝ) < 2 ^ k := by positivity
  have hx : ((3 : ℝ) / 2) ^ k * 2 ^ k = 3 ^ k := by rw [← mul_pow]; norm_num
  have hy : ((3 : ℝ) / 4) ^ k * 2 ^ k = (3 / 2) ^ k := by rw [← mul_pow]; norm_num
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hq : (q : ℝ) ≤ (3 / 2) ^ k := by nlinarith
  have hlt : ((3 : ℝ) / 2) ^ k < q + 1 := by nlinarith
  have hApprox2 : (q + 1 : ℝ) - (3 / 2) ^ k ≤ (3 / 4) ^ k := by nlinarith
  have := hk₀ k hk (q + 1)
  rw [abs_of_neg (by push_cast; linarith)] at this
  push_cast at this
  linarith

end ArithmeticResults
