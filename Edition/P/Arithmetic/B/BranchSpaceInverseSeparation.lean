/- Reading edition
Establishes a lower bound for the fractional part of the base-two Liouville number and a
quadratic bound for inverse differences of distinct branch values.
-/

module
public import P.Arithmetic.T.TranscendentalInterpolationNodes

@[expose] public section

noncomputable section



namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem quarter_le_fract_liouville_two : (1 / 4 : ℝ) ≤ Int.fract (liouvilleNumber 2) := by
  have hm : (1 : ℝ) < 2 := by norm_num
  have hL := LiouvilleNumber.partialSum_add_remainder hm 2
  have hpos := LiouvilleNumber.remainder_pos hm 2
  have hlt := LiouvilleNumber.remainder_lt 2 (m := (2 : ℝ)) le_rfl
  have hS : LiouvilleNumber.partialSum 2 2 = 5 / 4 := by
    simp [LiouvilleNumber.partialSum, Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hS] at hL
  norm_num [Nat.factorial] at hlt
  have hfl : ⌊liouvilleNumber 2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [Int.fract, hfl]
  push_cast
  linarith

theorem norm_inv_branch_space_sub_le {D j k : ℕ} (hj : j ≤ D) (hk : k ≤ D) (hjk : j ≠ k) :
    ‖(scaledLiouvilleFraction j - scaledLiouvilleFraction k)⁻¹‖ ≤ 4 * ((D : ℝ) + 1) ^ 2 := by
  set τ := Int.fract (liouvilleNumber 2) with hτ
  have hTauQuarter : (1 / 4 : ℝ) ≤ τ := quarter_le_fract_liouville_two
  have hTauNonneg : (0 : ℝ) < τ := by linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hkBound5 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub : scaledLiouvilleFraction j - scaledLiouvilleFraction k = ((τ * ((k : ℝ) - j) / (((j : ℝ) + 1) * ((k :
      ℝ) + 1)) : ℝ) : ℂ) := by
    simp only [scaledLiouvilleFraction, ← hτ, ← Complex.ofReal_sub]
    congr 1
    field_simp
    ring
  have hkj : (1 : ℝ) ≤ |(k : ℝ) - j| := by
    have : (k : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hjk))
    have h1 : (1 : ℤ) ≤ |(k : ℤ) - j| := Int.one_le_abs this
    exact_mod_cast h1
  have hJLeD : (j : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have hFactorD : (k : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  rw [hsub, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hTauNonneg,
    abs_of_pos (mul_pos hj1 hkBound5), inv_div]
  have hden : (0 : ℝ) < τ * |(k : ℝ) - j| := mul_pos hTauNonneg (by linarith)
  rw [div_le_iff₀ hden]
  calc ((j : ℝ) + 1) * ((k : ℝ) + 1) ≤ ((D : ℝ) + 1) * ((D : ℝ) + 1) :=
        mul_le_mul hJLeD hFactorD hkBound5.le (by positivity)
    _ = 4 * ((D : ℝ) + 1) ^ 2 * (1 / 4) * 1 := by ring
    _ ≤ 4 * ((D : ℝ) + 1) ^ 2 * (τ * |(k : ℝ) - j|) := by
        rw [mul_assoc (4 * ((D : ℝ) + 1) ^ 2)]
        gcongr

end ArithmeticCore.FrobeniusProjectiveFiltration
