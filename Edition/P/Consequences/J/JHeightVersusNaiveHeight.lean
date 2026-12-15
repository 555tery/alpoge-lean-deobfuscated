/- Reading edition
Proves the height of the j-invariant 6912A³/(4A³+27B²) is at most 6912 times the naive
height max(|A|³, B²), bounding numerator and denominator after reduction.
-/

module
public import P.Consequences.C.ConductorCountingArithmeticReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

private lemma discriminant_nat_abs_le_height_mul (A B : ℤ) : (discriminantForm A B).natAbs ≤ 31 * coefficientHeight A B := by
  have hA : A.natAbs ^ 3 ≤ coefficientHeight A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ coefficientHeight A B := le_max_right _ _
  calc (discriminantForm A B).natAbs ≤ (4 * A ^ 3).natAbs + (27 * B ^ 2).natAbs := Int.natAbs_add_le _ _
    _ = 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ 31 * coefficientHeight A B := by omega

private lemma max_num_den_div_le (p q : ℤ) (hq : q ≠ 0) :
    max ((p : ℚ) / q).num.natAbs ((p : ℚ) / q).den ≤ max p.natAbs q.natAbs := by
  rw [← Rat.divInt_eq_div]
  refine max_le_max ?_ ?_
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd p hq) hp
  · have := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd p q)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (by simpa using this)

theorem jheight_le_naiveHeight : JHeightByCoefficientHeight := by
  intro A B hD
  have hA : A.natAbs ^ 3 ≤ coefficientHeight A B := le_max_left _ _
  have hnum : (6912 * A ^ 3).natAbs = 6912 * A.natAbs ^ 3 := by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine (max_num_den_div_le _ _ hD).trans (max_le ?_ ?_)
  · omega
  · have := discriminant_nat_abs_le_height_mul A B
    omega

end ArithmeticResults.DiscriminantCounting
