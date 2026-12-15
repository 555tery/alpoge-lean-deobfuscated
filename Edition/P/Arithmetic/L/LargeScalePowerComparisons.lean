/- Reading edition
Derives the bounds 8t² ≤ J and 400Q¹⁴ ≤ t³ from large power hypotheses and combines them
in a parameter estimate.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling

theorem eight_sq_le {b : ℕ} {J t : ℝ} (hb : 20 ≤ b) (ht : 8 ≤ t)
    (hIndexJ : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J := by
  have hOneLeT : (1 : ℝ) ≤ t := by linarith
  have h3 : t ^ 3 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ hOneLeT (by omega)
  have hEightTSqLe : 8 * t ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
  have e : t ^ 3 = t * t ^ 2 := by ring
  linarith

theorem pow_fourteen_le_cube {Q : ℕ} {t : ℝ} (hQ : 100 ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    400 * (Q : ℝ) ^ 14 ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQPos7 : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have hQPowFourteenLe : 400 * (Q : ℝ) ^ 14 ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hQPowEq : (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 = (Q : ℝ) ^ 16 := by ring
  have hQPowSixteenLe : (Q : ℝ) ^ 16 ≤ (Q : ℝ) ^ 600 := pow_le_pow_right₀ hQPos7 (by norm_num)
  have hPowCube : (Q : ℝ) ^ 600 = ((Q : ℝ) ^ 200) ^ 3 := by rw [← pow_mul]
  have hQPowLeTCube : ((Q : ℝ) ^ 200) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
  linarith

theorem parameterChoice_holds : ParameterChoiceReduction := by
  intro _ n b C Q c₀ J t hB hQ hn ht
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQPos7 : (1 : ℝ) ≤ Q := by linarith
  have hQLeT : (Q : ℝ) ≤ t := by
    calc (Q : ℝ) = (Q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hQPos7 (by norm_num)
      _ ≤ t := ht
  have hEightLeT : (8 : ℝ) ≤ t := by linarith
  have hIndexJ : 8 * t ^ 2 ≤ J := eight_sq_le hB.twenty_le_b hEightLeT hB.t_pow_le_j
  have hJNonneg : (0 : ℝ) ≤ J := by linarith [hB.powerBound3]
  have h12 : (100 : ℝ) ≤ (Q : ℝ) ^ 12 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ hQPos7 (show 1 ≤ 12 by norm_num))
  have h13 : (100 : ℝ) ≤ (Q : ℝ) ^ 13 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ hQPos7 (show 1 ≤ 13 by norm_num))
  have hDivPowTwelveLe : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left hJNonneg (by norm_num) h12
  have hDivPowThirteenLe : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left hJNonneg (by norm_num) h13
  have hDivPowTwelveNonneg : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
  have hDivPowThirteenNonneg : 0 ≤ J / (Q : ℝ) ^ 13 := by positivity
  have hmul : (Q : ℝ) ^ 13 * (J / (Q : ℝ) ^ 13) = J := mul_div_cancel₀ _ (by positivity)
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [sizeGrid, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast (show i ≤ Q ^ 13 + 1 by omega)
      have hINonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hIMulLe : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hi' hDivPowThirteenNonneg
      have hIMulNonneg : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := mul_nonneg hINonneg hDivPowThirteenNonneg
      have e : ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) = J + J / (Q : ℝ) ^ 13 := by
        rw [add_mul, hmul, one_mul]
      have hTSqNonneg : 0 ≤ t ^ 2 := sq_nonneg t
      unfold baseSize
      constructor <;> linarith
  · have hc : (sizeGrid J t Q).card ≤ Q ^ 13 + 3 := by
      unfold sizeGrid
      calc _ ≤ ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => baseSize J t Q + i * (J / (Q : ℝ) ^ 13)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.range (Q ^ 13 + 2)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = Q ^ 13 + 3 := by rw [Finset.card_range]
    have hc' : ((sizeGrid J t Q).card : ℝ) ≤ (Q : ℝ) ^ 13 + 3 := by exact_mod_cast hc
    have hn' : (n : ℝ) ≤ Q := by exact_mod_cast hn
    have hp1 : (1 : ℝ) ≤ (Q : ℝ) ^ 13 := le_trans (by norm_num) h13
    have h4 : (Q : ℝ) ^ 13 + 3 ≤ 4 * (Q : ℝ) ^ 13 := by linarith
    have hCardBound : 100 * (n : ℝ) * (sizeGrid J t Q).card ≤ 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num)) (hc'.trans h4) (Nat.cast_nonneg _)
        (by positivity)
    have e : 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) = 400 * (Q : ℝ) ^ 14 := by ring
    linarith [pow_fourteen_le_cube hQ ht]

end ArithmeticCore.E.InfiniteDepthScaling
