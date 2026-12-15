/- Reading edition
Compares the naive height with the maximum of 4|A|³, 27B² and |Δ| up to factor 31, bounds
|A||B| by height^(5/6), and assembles the resulting height relation.
-/

module
public import P.Consequences.C.ConductorCountingArithmeticReductions

public section

namespace ArithmeticResults.DiscriminantCounting

open StatementData

private theorem naiveHeight_le_max (A B : ℤ) :
    coefficientHeight A B ≤ max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (discriminantForm A B).natAbs :=
  le_max_of_le_left (max_le_max (Nat.le_mul_of_pos_left _ (by norm_num))
    (Nat.le_mul_of_pos_left _ (by norm_num)))

private theorem max_le_naiveHeight (A B : ℤ) :
    max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (discriminantForm A B).natAbs ≤
      31 * coefficientHeight A B := by
  have hA : A.natAbs ^ 3 ≤ coefficientHeight A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ coefficientHeight A B := le_max_right _ _
  have hD : (discriminantForm A B).natAbs ≤ 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by
    refine (Int.natAbs_add_le _ _).trans ?_
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

private theorem abs_mul_le_naiveHeight_rpow (A B : ℤ) :
    (A.natAbs * B.natAbs : ℝ) ≤ (coefficientHeight A B : ℝ) ^ ((5 : ℝ) / 6) := by
  have hA : (A.natAbs : ℝ) ^ 3 ≤ coefficientHeight A B := by exact_mod_cast le_max_left _ _
  have hB : (B.natAbs : ℝ) ^ 2 ≤ coefficientHeight A B := by exact_mod_cast le_max_right _ _
  have h6 : ((coefficientHeight A B : ℝ) ^ ((5 : ℝ) / 6)) ^ 6 = (coefficientHeight A B : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  calc (A.natAbs * B.natAbs : ℝ) ^ 6 = ((A.natAbs : ℝ) ^ 3) ^ 2 * ((B.natAbs : ℝ) ^ 2) ^ 3 := by
        ring
    _ ≤ (coefficientHeight A B : ℝ) ^ 2 * (coefficientHeight A B : ℝ) ^ 3 := by gcongr
    _ = _ := by rw [h6]; ring

theorem naive_height_conductor_relation : ScaledRadicalFromIntegralBound := by
  intro hT hR A B hReductionBound hA hB hD
  obtain ⟨-, -, -, hg, -⟩ := hT A B hA hB hD
  have hMemRadical := hR A B hReductionBound hA hB hD
  set c := (normalizedAbcPair A B).1 + (normalizedAbcPair A B).2
  have hH : coefficientHeight A B ≤ c * discriminantTermGcd A B := hg ▸ naiveHeight_le_max A B
  have hgPos : 0 < discriminantTermGcd A B :=
    Nat.gcd_pos_of_pos_left _ (by positivity)
  refine ⟨?_, (Nat.le_mul_of_pos_right c hgPos).trans (hg ▸ max_le_naiveHeight A B)⟩
  have hEstimate20 : abcRadical ((normalizedAbcPair A B).1 * (normalizedAbcPair A B).2 * c) *
      omittedCommonPrimeProduct A B * coefficientHeight A B ≤
      twoThreePowerFactor * conductorAwayFromTwoThree A B * A.natAbs * B.natAbs * c := by
    refine (Nat.mul_le_mul_left _ hH).trans ?_
    rw [show ∀ x y z w : ℕ, x * y * (z * w) = x * w * y * z by intros; ring]
    exact Nat.mul_le_mul_right _ hMemRadical
  have hpos : (0 : ℝ) < coefficientHeight A B := by
    have : 0 < A.natAbs ^ 3 := by positivity
    exact_mod_cast this.trans_le (le_max_left _ _)
  rw [show -(1 : ℝ) / 6 = 5 / 6 - 1 by norm_num, Real.rpow_sub hpos, Real.rpow_one,
    ← mul_div_assoc, le_div_iff₀ hpos]
  calc _ ≤ (twoThreePowerFactor * conductorAwayFromTwoThree A B * A.natAbs * B.natAbs * c : ℝ) := by
        exact_mod_cast hEstimate20
    _ = twoThreePowerFactor * conductorAwayFromTwoThree A B * c * (A.natAbs * B.natAbs : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_mul_le_naiveHeight_rpow A B) (by positivity)

end ArithmeticResults.DiscriminantCounting
