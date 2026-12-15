/- Reading edition
Combines tower estimates for comparison constants, scaled growth, enlarged growth and
block sizes to bound the height conductor parameter by an explicit double tower.
-/

import P.Arithmetic.E.ExplicitAbcReductionChain
import P.Arithmetic.S.ScaledLogSizeAndTowerGrowth

namespace ArithmeticCore.HasUniformCoordinateApproximation
open E HeightElimination E.TowerArith PolynomialElimination
open TowerConstants2 (imported_below_pow_of_le_two_pow)

theorem below_absorb_offset {y c y' a : ℕ} (h : ImportedBelow 0 y c a) (le : y + c ≤ y') : ImportedBelow 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem imported_below_of_le_two_pow_of_le {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : ImportedBelow 0 y 0 a :=
  tower_bound_of_le_two_pow (h.trans (Nat.pow_le_pow_right two_pos le))

theorem comparison_constant_below {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : ImportedBelow 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : ImportedBelow 0 y 0 K) : ImportedBelow 0 (y + 3 * i + 100) 0 (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a K) := by
  have n := @tower_bound_of_le_two_pow_twenty 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : ImportedBelow 0 y 0 (a ^ 2) := imported_below_of_le_two_pow_of_le ha hi
  have A : ImportedBelow 0 y 0 a := b.of_le2 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := imported_below_pow_of_le_two_pow
    (((imported_below_pow_of_le_two_pow (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (imported_below_pow_of_le_two_pow E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, ImportedBelow 0 y c z → c ≤ 30 → ImportedBelow 0 (y + 2 * i + 30) 0 z := fun h hc => below_absorb_offset h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (below_absorb_offset H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20) (by decide)
  have Z := imported_below_pow_of_le_two_pow Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact below_absorb_offset ((((below_absorb_offset X (show _ ≤ y + 3 * i + 60 by omega)).mul (below_absorb_offset Z (by omega))).add
    (below_absorb_offset (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

theorem scaled_exponent_le_two_pow {j a : ℕ} (ha : a ≤ 2 ^ j) : 200 * PreliminaryApproximation.combinedLiftExponent a ≤ 2 ^ (j * 3 + 32) := by
  have one : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_add, pow_mul]
  generalize 2 ^ j = P at ha one
  have h₁ : P ≤ P * P := Nat.le_mul_self P
  have h₂ : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ one
  have hl : PreliminaryApproximation.liftScaleExponent a ≤ 4096 * (P * P) := by
    have : (108 * a + 72) * (a + 1) ≤ 360 * (P * P) :=
      (Nat.mul_le_mul (show _ ≤ 180 * P by omega) (show _ ≤ 2 * P by omega)).trans_eq (by ring)
    unfold PreliminaryApproximation.liftScaleExponent hWMeasurable
    omega
  have hh : PreliminaryApproximation.liftScaleExponent a * PreliminaryApproximation.liftExponentMultiplier a ≤ 4194304 * (P * P * P) :=
    (Nat.mul_le_mul hl (show _ ≤ 1024 * P by unfold PreliminaryApproximation.liftExponentMultiplier; omega)).trans_eq (by ring)
  rw [PreliminaryApproximation.combinedLiftExponent, show P ^ 3 = P * P * P by ring]
  omega

theorem scaled_growth_below {y j u a k : ℕ} (hy : 20 ≤ y) (ha : a ≤ 2 ^ j) (hu : 2 * j + 1 ≤ 2 ^ u) (hj : u + 2 * j ≤ y)
    (hk : ImportedBelow 0 y 0 k) : ImportedBelow 0 (y + 10 * j + 200) 0 (scaledGrowth a k) := by
  have n := @tower_bound_of_le_two_pow_twenty 0 y hy
  have hASqLe : a ^ 2 ≤ 2 ^ (2 * j) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left ha 2
  have h2 : ImportedBelow 0 u 0 (2 * a ^ 2) :=
    le_trans (show 2 * a ^ 2 ≤ 2 ^ (2 * j + 1) by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos hu)
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := comparison_constant_below (y := y + 6) (by omega) hASqLe (by omega) (below_absorb_offset (imported_below_pow_of_le_two_pow h2 hASqLe) (by omega))
    K.absorb_shift
  have m := ((below_absorb_offset (((n 2).mul hk).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((below_absorb_offset (n 100) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  exact below_absorb_offset (imported_below_pow_of_le_two_pow Q (scaled_exponent_le_two_pow ha)) (by omega)

theorem enlarged_growth_below {x a k : ℕ} (hx : 20 ≤ x) (ha : a ≤ 2 ^ x) (hk : ImportedBelow 0 (2 * x + 100) 0 k) :
    ImportedBelow 0 (50 * x + 500) 0 (enlargeGrowth a k) := by
  have n := @tower_bound_of_le_two_pow_twenty 0 (2 * x + 100) (by omega)
  have sq : ∀ {b i : ℕ}, b ≤ 2 ^ i → 6 * b ^ 2 + 1 ≤ 2 ^ (2 * i + 3) := fun {b i} h => by
    have h₁ : b ^ 2 ≤ 2 ^ (2 * i) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h 2
    have h₂ : 1 ≤ 2 ^ (2 * i) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have a₁ := sq ha
  have a₂ : 5 * (6 * a ^ 2) ^ 2 ≤ 2 ^ (2 * (2 * x + 3) + 3) := le_trans (by omega) (sq (Nat.le_of_succ_le a₁))
  have e : 20 * (6 * a ^ 2 + 1) ^ 4 ≤ 2 ^ (5 + (2 * x + 3) * 4) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
  have hu : 2 * (2 * (2 * x + 3) + 3) + 1 ≤ 2 ^ (x + 4) := by
    have : x < 2 ^ x := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have T : ImportedBelow 0 (10 * x + 140) 0 (amplificationFactor (6 * a ^ 2) (1000 * k ^ 8)) :=
    below_absorb_offset (imported_below_pow_of_le_two_pow
      ((((n 2).mul ((n 1000).mul (hk.pow 8))).add (n 2)).mono (c' := 14) (by decide)) e) (by omega)
  have M := below_absorb_offset (scaled_growth_below (by omega) a₂ hu (by omega) T) (show _ ≤ 50 * x + 450 by omega)
  have one := @tower_bound_of_le_two_pow_twenty 0 (50 * x + 450) (by omega) 1
  have A := below_absorb_offset (((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)) (show _ ≤ 50 * x + 450 by omega)
  exact below_absorb_offset (((A.mul (((M.add one).mul (below_absorb_offset T (by omega))).add one)).pow 2).mono (c' := 20) (by decide))
    (by omega)

theorem required_degree_block_size_below {d r l x : ℕ} (hx : 20 ≤ x) (hl : l ≤ x) (hr : r ≤ l) (hd : d ≤ l) (hm : LocalCertificateExistence.basePowerFourBound l + 1 ≤ 2 ^ x) :
    ImportedBelow 0 (2 * x + 100) 0 (importedBlockSize (requiredDegree d r LocalCertificateExistence.mul_integer_log_height_zero_le2 l (LocalCertificateExistence.basePowerFourBound l) (certificateSizeBound l))) := by
  have small : ∀ {a : ℕ}, a ≤ x → ImportedBelow 0 x 0 a := fun h => tower_bound_of_le_two_pow (h.trans Nat.lt_two_pow_self.le)
  have n := @tower_bound_of_le_two_pow_twenty 0 x hx
  have M : ImportedBelow 0 x 0 (LocalCertificateExistence.basePowerFourBound l + 1) := tower_bound_of_le_two_pow hm
  have hTwoMulLe : 2 * LocalCertificateExistence.basePowerFourBound l ≤ 2 ^ (x + 1) := by rw [pow_add]; omega
  have T := (n 8).mul (M.pow 2)
  have N := ((n 2).mul (T.mul ((small hl).add (n (LocalCertificateExistence.growthBound5 + 2) (by decide))))).mono (c' := 10) (by decide)
  have up : ∀ {c z : ℕ}, ImportedBelow 0 x c z → c ≤ 20 → ImportedBelow 0 (x + (x + 1)) 0 z := fun h hc => below_absorb_offset h (by omega)
  have fac : ImportedBelow 0 (x + (x + 1)) 1 (2 * LocalCertificateExistence.basePowerFourBound l).factorial :=
    (imported_below_pow_of_le_two_pow (tower_bound_of_le_two_pow hTwoMulLe) hTwoMulLe).of_le2 (Nat.factorial_le_pow _)
  have κ : ImportedBelow 0 (x + (x + 1)) 20 (certificateSizeBound l + 1) :=
    ((((up ((((n 2).mul M).add (n 2)).mul N) (by decide)).mul fac).mul (imported_below_pow_of_le_two_pow (N.add (n 1)) hTwoMulLe)).add
      (up (n 1) (by decide))).mono (by decide)
  have P : ImportedBelow 0 (x + (x + 1)) 2 ((8 * d) ^ (d + 1)) :=
    imported_below_pow_of_le_two_pow ((n 8).mul (small (hd.trans hl)))
      ((show d + 1 ≤ x + 1 by omega).trans Nat.lt_two_pow_self.le)
  have K : ImportedBelow 0 (x + (x + 1)) 40 (requiredDegree d r LocalCertificateExistence.mul_integer_log_height_zero_le2 l (LocalCertificateExistence.basePowerFourBound l) (certificateSizeBound l)) :=
    ((up (((n 100).mul (small (hd.trans hl))).mul ((small (hr.trans hl)).pow 4)) (by decide)).mul
      ((up (T.mul (((small hl).add (n LocalCertificateExistence.mul_integer_log_height_zero_le2 (by decide))).add (n 1))) (by decide)).add (P.mul κ))).mono (by decide)
  exact below_absorb_offset (block_size_tower_bound (by omega) K.absorb_shift) (by omega)

theorem height_conductor_cutoff_bound : HasUniformCoordinateApproximation.CutoffBound := by
  intro d t
  have hs := (TowerConstants2.scaled_log_size_bounds d t).2.1
  have el : certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t = 8800 * (2 ^ d * (t + 2)) := by rw [certificateScaleIndex, LocalCertificateExistence.extendedOffset_eq_fifty_four]; ring
  have hConstEq : exponentR d t = 88 * (2 ^ d * (t + 2)) := by rw [exponentR]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  obtain ⟨x, ex⟩ : ∃ x, x = certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t + 8 := ⟨_, rfl⟩
  rw [← ex] at hs
  have Z : ImportedBelow 0 (2 * x + 100) 0 (size d t) :=
    required_degree_block_size_below (by omega) (by omega) (by omega) (by omega) ((le_max_right _ _).trans hs)
  have B := enlarged_growth_below (by omega) hs Z
  have small : ∀ {a : ℕ}, a ≤ x → ImportedBelow 0 (50 * x + 500) 0 a := fun h =>
    imported_below_of_le_two_pow_of_le (h.trans Nat.lt_two_pow_self.le) (by omega)
  have R := small (a := exponentR d t) (by omega)
  have D := small (a := d) (by omega)
  have n := @tower_bound_of_le_two_pow_twenty 0 (50 * x + 500) (by omega)
  have C : ImportedBelow 0 (50 * x + 500) 20 (exponentR d t * F.auxParamThreshold d (exponentR d t)) :=
    (R.mul ((n 100).mul (((n 100).mul ((D.add (n 1)).pow 3)).add ((D.add (n 1)).mul (R.pow 4))))).mono (by decide)
  have X : stageHeightThreshold enlargeGrowth d t + 1 ≤ StatementData.expTower 2 (50 * x + 500 + 30) :=
    ((((C.add B).add ((B.add (n 1)).mul (below_absorb_offset Z (by omega)))).add (n 1)).add (n 1)).mono (c' := 30) (by decide)
  have hConstRing : 5 * 10 ^ 5 * 2 ^ d * (t + 2) = 500000 * (2 ^ d * (t + 2)) := by ring
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (X.trans (tower_mono10 2 (by rw [hConstRing]; omega)))

end ArithmeticCore.HasUniformCoordinateApproximation
