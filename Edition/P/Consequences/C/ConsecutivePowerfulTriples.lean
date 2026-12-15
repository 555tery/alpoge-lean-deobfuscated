/- Reading edition
Bounds the squared radical of the product of three consecutive powerful numbers by (n+1)³
and derives the stated consequence under radical hypotheses.
-/

module

public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem radical_powerful_triple_sq_le (hGrowthAux3 : NaturalRadicalProperties) (hDistBound : KFullRadicalPowerBound)
    {n : ℕ} (h0 : IsPowerful2 n) (h1 : IsPowerful2 (n + 1)) (h2 : IsPowerful2 (n + 2)) :
    abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2 ≤ (n + 1) ^ 3 := by
  obtain ⟨hmul, hPowBound8, -, -⟩ := hGrowthAux3
  have hMemRadical : abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) ≤ abcRadical n * abcRadical (n + 2) * abcRadical (n + 1) := by
    rw [one_mul]
    calc abcRadical (n * (n + 2) * (n + 1) ^ 2) ≤ abcRadical (n * (n + 2)) * abcRadical ((n + 1) ^ 2) := hmul _ _
      _ ≤ abcRadical n * abcRadical (n + 2) * abcRadical (n + 1) := by
        rw [hPowBound8 _ _ two_pos]
        exact Nat.mul_le_mul_right _ (hmul _ _)
  calc abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2
      ≤ (abcRadical n * abcRadical (n + 2) * abcRadical (n + 1)) ^ 2 := Nat.pow_le_pow_left hMemRadical 2
    _ = abcRadical n ^ 2 * abcRadical (n + 2) ^ 2 * abcRadical (n + 1) ^ 2 := by ring
    _ ≤ n * (n + 2) * (n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (hDistBound 2 n h0) (hDistBound 2 _ h2)) (hDistBound 2 _ h1)
    _ ≤ (n + 1) ^ 3 := by nlinarith

theorem powerful_triple_consequence : PowerfulTripleBoundOfNaturalAbc := by
  intro hGrowthAux3 hDistBound K habc n h0 h1 h2
  have hR := radical_powerful_triple_sq_le hGrowthAux3 hDistBound h0 h1 h2
  have hEstimate46 := habc 1 (n * (n + 2)) ((n + 1) ^ 2) one_pos (Nat.mul_pos h0.1 (by omega))
    (Nat.coprime_one_left _) (by ring)
  have hAux : ((n : ℝ) + 1) ^ 2 ≤
      K * (abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ (1 + 1 / 6 : ℝ) := by
    exact_mod_cast hEstimate46
  have hcast : (abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
    exact_mod_cast hR
  set R := abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2)
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hRatio : (R : ℝ) ^ (1 + 1 / 6 : ℝ) ≤ N ^ (7 / 4 : ℝ) := by
    calc (R : ℝ) ^ (1 + 1 / 6 : ℝ) = ((R : ℝ) ^ 2) ^ (7 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
      _ ≤ (N ^ 3) ^ (7 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hcast (by norm_num)
      _ = N ^ (7 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          norm_num
  have hK : 0 ≤ K := by
    by_contra hK
    have := Real.rpow_nonneg (Nat.cast_nonneg R) (1 + 1 / 6 : ℝ)
    nlinarith
  have hQuarterPowLe : N ^ (1 / 4 : ℝ) ≤ K := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hN (7 / 4 : ℝ))
    calc N ^ (1 / 4 : ℝ) * N ^ (7 / 4 : ℝ) = N ^ 2 := by
          rw [← Real.rpow_add hN]
          norm_num
      _ ≤ K * N ^ (7 / 4 : ℝ) := hAux.trans (mul_le_mul_of_nonneg_left hRatio hK)
  calc ((n + 1 : ℕ) : ℝ) = (N ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        norm_num [N]
    _ ≤ K ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hQuarterPowLe 4

end ArithmeticResults
