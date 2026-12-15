/- Reading edition
Combines fourth-power and instance size estimates with auxiliary threshold bounds and
tower monotonicity to bound the prime selection multiplier.
-/

import P.Arithmetic.P.PrimeSelectionTowerPrerequisites
import P.Arithmetic.R.RuleSystemThresholdTowerEstimates

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget ArithmeticCore.E.TowerArith ArithmeticCore.TowerConstants2

namespace PrimeSelectionMultiplierBelow

theorem imported_below_mono_input {h y y' c a : ℕ} (ha : ImportedBelow h y c a) (hy : y ≤ y') : ImportedBelow h y' c a :=
  ha.trans (tower_mono10 (h + 2) (Nat.add_le_add_right hy c))

theorem twenty_four_le_length (s q t : ℕ) (hq : 3 ≤ q) : 24 ≤ auxiliaryLength s q t :=
  calc 24 = 6 * 1 * 4 * 1 := rfl
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem six_mul_q_mul_succ_le_length (s q t : ℕ) : exponentR2 q t ≤ auxiliaryLength s q t :=
  calc 6 * q * (t + 1) = 6 * (t + 1) * q * 1 := by ring
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem certificate_depth_succ_le_two_pow (d q l : ℕ) : LocalCertificateExistence.certificateDepth q l + 1 ≤ 2 ^ (d + q + l + 5) := by
  have h4 : 0 < 4 ^ ((l + LocalCertificateExistence.firstPowerExponent q + 1) / 2) := by positivity
  have h : 4 ^ ((l + LocalCertificateExistence.firstPowerExponent q + 1) / 2) ≤ 2 ^ (d + q + l + 5) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by unfold LocalCertificateExistence.firstPowerExponent; omega)
  unfold LocalCertificateExistence.certificateDepth
  omega

theorem auxiliary_product_below {y q s l m : ℕ} (hy : 20 ≤ y) (hq : q ≤ y) (hl : l ≤ y) (hm : m + 1 ≤ 2 ^ (y + 5)) :
    ImportedBelow 0 y 20 (initialNumeratorDegree q s l m) := by
  have n := @tower_bound_of_le_two_pow_twenty 0 y hy
  have Y : ImportedBelow 0 y 0 y := tower_bound_of_le_two_pow Nat.lt_two_pow_self.le
  have M : ImportedBelow 0 y 5 (m + 1) := tower_bound_of_le_two_pow hm
  show ImportedBelow 0 y 20 (4 * q * (m + 1) * (8 * (m + 1) ^ 2 * (l - (2 * s + 1))))
  exact ((((n 4).mul (Y.of_le2 hq)).mul M).mul
    (((n 8).mul (M.pow 2)).mul (Y.of_le2 ((Nat.sub_le l (2 * s + 1)).trans hl)))).mono (by decide)

theorem height_threshold_below {y d q r : ℕ} (hy : 20 ≤ y) (hd : d ≤ y) (hq : q ≤ y) (hr : r ≤ y) :
    ImportedBelow 0 y 20 (factorizationConstant d q r) := by
  have n := @tower_bound_of_le_two_pow_twenty 0 y hy
  have Y : ImportedBelow 0 y 0 y := tower_bound_of_le_two_pow Nat.lt_two_pow_self.le
  have D := Y.of_le2 hd
  have Q := Y.of_le2 hq
  have R := Y.of_le2 hr
  show ImportedBelow 0 y 20
    (100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + 100 * (d + 1) ^ 3)
  exact (((((n 100).mul ((Q.add (n 1)).pow 3)).mul (((D.add Q).add (n 2)).pow 2)).add
    (((n 100).mul D).mul ((R.add (n 1)).pow 4))).add ((n 100).mul ((D.add (n 1)).pow 3))).mono (by decide)

end PrimeSelectionMultiplierBelow

open PrimeSelectionMultiplierBelow in
theorem prime_selection_multiplier_below : PrimeSelectionMultiplierBelow := by
  intro d q t hq _ ha K
  have hl : 24 ≤ auxiliaryLength2 q t := twenty_four_le_length _ q t hq
  have hr : exponentR2 q t ≤ auxiliaryLength2 q t := six_mul_q_mul_succ_le_length _ q t
  have hy : 20 ≤ towerInput2 d q t := by unfold towerInput2; omega
  have hd : d ≤ towerInput2 d q t := by unfold towerInput2; omega
  have hq' : q ≤ towerInput2 d q t := by unfold towerInput2; omega
  have hl' : auxiliaryLength2 q t ≤ towerInput2 d q t := by unfold towerInput2; omega
  have hy' : 20 ≤ 4 * towerInput2 d q t + 130 := by omega
  have hb : towerInput2 d q t ≤ 4 * towerInput2 d q t + 130 := by omega
  have ha' : dualDegreeBound d q t ^ 4 ≤ 2 ^ (4 * towerInput2 d q t + 130) :=
    ha.trans (Nat.pow_le_pow_right two_pos (by omega))
  have O := imported_below_mono_input (block_size_tower_bound (le_add_right hy) K.absorb_shift).absorb_shift (by omega :
    towerInput2 d q t + (100 + 30) ≤ 4 * towerInput2 d q t + 130)
  have J := importedBelow_enlargeGrowth hy' ha' O
  have n := @tower_bound_of_le_two_pow_twenty 1 _ hy'
  have Q := (J.add (n 1)).mul O
  have A := imported_below_mono_input (auxiliary_product_below (s := LocalCertificateExistence.rootAuxiliaryOffset q) hy hq' hl'
    (certificate_depth_succ_le_two_pow d q (auxiliaryLength2 q t))).up hb
  have C := imported_below_mono_input (height_threshold_below hy hd hq' (hr.trans hl')).up hb
  have D : ImportedBelow 1 (4 * towerInput2 d q t + 130) 0 d :=
    (tower_bound_of_le_two_pow Nat.lt_two_pow_self.le).of_le2 (hd.trans hb)
  have X := ((n 3).mul A).add ((n 8).mul D)
  exact ((((((X.add ((n 2).mul Q)).add (n 1)).mul C).add J).add Q).add (n 1)).mono (by decide)

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
