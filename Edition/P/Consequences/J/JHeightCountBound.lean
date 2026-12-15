/- Reading edition
Derives the curve count bound in terms of j-invariant height from the conductor and
derived counts, using j-height at most 6912 times naive height and handling A = 0 or B =
0.
-/

module
public import P.Consequences.C.ConductorCountingArithmeticReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

private theorem one_fifth_le_rpow {Z : ℝ} (hDataZ : 0 < Z) (hZ' : Z ≤ 6912) :
    1 / 5 ≤ Z ^ (-(1 : ℝ) / 6) := by
  have h : Z ^ ((1 : ℝ) / 6) ≤ 5 :=
    calc Z ^ ((1 : ℝ) / 6) ≤ ((5 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow hDataZ.le (by norm_num; linarith) (by norm_num)
      _ = 5 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [neg_div, Real.rpow_neg hDataZ.le, one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos hDataZ _) h

private theorem jHeight_zero_A (B : ℤ) : jInvariantHeight 0 B = 1 := by
  simp [jInvariantHeight, jInvariant2]

private theorem jHeight_zero_B {A : ℤ} (hA : A ≠ 0) : jInvariantHeight A 0 = 1728 := by
  have h : jInvariant2 A 0 = 1728 := by
    rw [jInvariant2, discriminantForm]
    push_cast
    field_simp
    ring
  rw [jInvariantHeight, h]
  rfl

theorem jheight_count_from_bounds : JHeightCountFromCoefficientBounds := by
  intro C₁ C₂ hSizeAux5 hDensity hIndexJ n X Z hX hDataZ S hS
  have hZPos3 : 0 < Z := by linarith
  have hXZ : 0 ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by positivity
  simp only [jHeightCountConstant]
  push_cast
  rcases le_or_gt Z 6912 with hSizeBound19 | hZProperty
  · have hcard := hDensity n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    have hPowBound8 : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have hRpowLower3 := one_fifth_le_rpow hZPos3 hSizeBound19
    have hBase4 : 1 ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by linarith
    calc (S.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := hcard
      _ ≤ C₂ n * (X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6))) := by
          gcongr
          exact hPowBound8.trans (le_mul_of_one_le_right (by positivity) hBase4)
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₁ n)) hXZ]
  · have hNondeg : ∀ q ∈ S, IsLargeHeightConductorPair X (Z / 6912) q.1 q.2 := by
      intro q hq
      obtain ⟨hReductionBound, hD, hN, hj⟩ := hS q hq
      have hA : q.1 ≠ 0 := by
        intro h
        rw [h, jHeight_zero_A] at hj
        push_cast at hj
        linarith
      have hB : q.2 ≠ 0 := by
        intro h
        rw [h, jHeight_zero_B hA] at hj
        push_cast at hj
        linarith
      refine ⟨hReductionBound, hA, hB, hD, hN, ?_⟩
      rw [div_le_iff₀ (by norm_num)]
      calc Z ≤ jInvariantHeight q.1 q.2 := hj
        _ ≤ ((6912 * coefficientHeight q.1 q.2 : ℕ) : ℝ) := by exact_mod_cast hIndexJ q.1 q.2 hD
        _ = coefficientHeight q.1 q.2 * 6912 := by push_cast; ring
    have hcard :=
      hSizeAux5 n X (Z / 6912) hX (by rw [le_div_iff₀ (by norm_num)]; linarith) S hNondeg
    have hRpowLower3 := one_fifth_le_rpow (Z := 6912) (by norm_num) le_rfl
    have hZRight : 0 ≤ Z ^ (-(1 : ℝ) / 6) := by positivity
    have hc : (Z / 6912) ^ (-(1 : ℝ) / 6) ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by
      rw [Real.div_rpow hZPos3.le (by norm_num), div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hRpowLower3 hZRight]
    calc (S.card : ℝ)
        ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (Z / 6912) ^ (-(1 : ℝ) / 6) := hcard
      _ ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6)) := by gcongr
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₂ n)) hXZ]

end ArithmeticResults.DiscriminantCounting
