/- Reading edition
Combines exponential estimates for auxiliary parameters, amplification factors and rule
system thresholds to derive a cutoff bound from local and row transformation estimates.
-/

import P.Arithmetic.T.TowerBoundReductionStatements
import P.Arithmetic.S.ScaledLogSizeAndTowerGrowth

namespace ArithmeticCore.TowerConstants2
open E HeightElimination E.TowerArith

theorem combined_parameter_bound_le_pow_two (n : ℕ) : combinedParameterBound 2000 n ≤ 2 ^ (12 * n + 48) := by
  have hP : n < 2 ^ n := Nat.lt_two_pow_self
  have hQ : 1755 ^ n ≤ 2 ^ (11 * n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have hPQ : 2 ^ n ≤ 2 ^ (11 * n) := Nat.pow_le_pow_right two_pos (by omega)
  have hP1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e : 2 ^ (12 * n + 48) = 2 ^ 48 * (2 ^ n * 2 ^ (11 * n)) := by ring
  have hm : max (max n 10) 2000 ≤ n + 2000 := by omega
  have hB : exponentialParameterOffset 2000 n ≤ 2023 * 2 ^ (11 * n) := by unfold exponentialParameterOffset hWMeasurable; omega
  have hC : parameterProductMaximum 2000 n ≤ exponentialParameterOffset 2000 n * hEq7 n + (100 * n + 610) := by unfold parameterProductMaximum; omega
  unfold combinedParameterBound
  rw [e]
  have hc : hEq7 n = 1729 * 2 ^ n := rfl
  rw [hc] at hC ⊢
  generalize exponentialParameterOffset 2000 n = B at *
  generalize 2 ^ n = P at *
  generalize 2 ^ (11 * n) = Q at *
  nlinarith

variable {y : ℕ} (hy : 20 ≤ y)
include hy

theorem scaled_parameter_square_below {a : ℕ} (ha : a ≤ 2 ^ y) : ImportedBelow 0 y 6 (200 * combinedParameterBound 2000 a ^ 2) := by
  have h1 : 200 * combinedParameterBound 2000 a ^ 2 ≤ 2 ^ (24 * a + 104) := by
    calc 200 * combinedParameterBound 2000 a ^ 2 ≤ 2 ^ 8 * (2 ^ (12 * a + 48)) ^ 2 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (combined_parameter_bound_le_pow_two a) 2)
      _ = 2 ^ (24 * a + 104) := by ring
  have hPowLe50 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
  have h2 : 24 * a + 104 ≤ 2 ^ (y + 6) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem three_pow_quadratic_below {a : ℕ} (ha : a ^ 2 ≤ 2 ^ y) : ImportedBelow 0 y 3 (3 ^ (a ^ 2 + a + 8)) := by
  have h1 : 3 ^ (a ^ 2 + a + 8) ≤ 2 ^ (2 * (a ^ 2 + a + 8)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have hPowLe50 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 3) = 8 * 2 ^ y := by ring
  have haLe : a ≤ a ^ 2 := by nlinarith
  have h2 : 2 * (a ^ 2 + a + 8) ≤ 2 ^ (y + 3) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem amplification_factor_below {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : ImportedBelow 1 y 0 k) :
    ImportedBelow 1 y 6 (amplificationFactor a k) := by
  have n := @tower_bound_of_le_two_pow_twenty 1 y hy
  unfold amplificationFactor
  exact ((((n 2).mul hk).add (n 2)).compare_rescaled_matrices (three_pow_quadratic_below hy ha)).mono (c' := 6) (by decide)

theorem importedBelow_comparisonConstant {a K : ℕ} (ha : a ≤ 2 ^ y) (hK : ImportedBelow 1 y 0 K) : ImportedBelow 1 y 80 (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a K) := by
  have n₀ := @tower_bound_of_le_two_pow_twenty 0 y hy
  have n := @tower_bound_of_le_two_pow_twenty 1 y hy
  have A : ImportedBelow 0 y 0 a := tower_bound_of_le_two_pow ha
  have b₀ := A.pow 2
  have b := b₀.up
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).compare_rescaled_matrices b₀)).mul hK).add (n 1)))).mono (c' := 20) (by decide)
  have Ab := (((n 4).mul A.up).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).compare_rescaled_matrices ((n₀ 25).add b₀)).mul (E.compare_rescaled_matrices (b₀.add (n₀ 2)))).compare_rescaled_matrices ((n₀ 8).mul (A.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul A.up).mul H).mul b).mul (E.pow 3)).mul (Ab.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul A.up).mul (E.pow 3)).mul Ab).mul (Y.compare_rescaled_matrices ((n₀ 2).mul b₀))).add (n 100)).mono
    (by decide)

theorem lifted_constraint_threshold_below {a m : ℕ} (ha : a ≤ 2 ^ y) (hm : ImportedBelow 1 y 0 m) : ImportedBelow 1 y 8 (InfiniteDepthScaling.liftedConstraintThreshold a m) := by
  have n := @tower_bound_of_le_two_pow_twenty 1 y hy
  unfold InfiniteDepthScaling.liftedConstraintThreshold
  exact (((n 100).mul (hm.pow 3)).compare_rescaled_matrices (scaled_parameter_square_below hy ha)).mono (c' := 8) (by decide)

theorem rule_system_threshold_below {a k : ℕ} (ha : a ≤ 2 ^ y) (hk : ImportedBelow 1 y 0 k) : ImportedBelow 1 y 96 (InfiniteDepthScaling.ruleSystemThreshold a k) := by
  have n := @tower_bound_of_le_two_pow_twenty 1 y hy
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := (importedBelow_comparisonConstant (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 6)))
    K.absorb_shift).restore_shift
  have m := (((n 2).mul hk).mul D).mono (c' := 88) (by decide)
  have P := (lifted_constraint_threshold_below (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 88)))
    m.absorb_shift).restore_shift
  unfold InfiniteDepthScaling.ruleSystemThreshold
  exact P.mono (by decide)

theorem amplified_rule_system_threshold_below {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : ImportedBelow 1 y 0 k) :
    ImportedBelow 1 y 106 (amplifiedGrowth InfiniteDepthScaling.ruleSystemThreshold a k) := by
  have n := @tower_bound_of_le_two_pow_twenty 1 y hy
  have T := amplification_factor_below hy ha hk
  have h5 : 5 * a ^ 2 ≤ 2 ^ (y + 6) := by
    have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
    omega
  have M := (rule_system_threshold_below (le_add_right hy) h5 T.absorb_shift).restore_shift
  unfold amplifiedGrowth
  exact ((M.add (n 1)).mul T).mono (by decide)

theorem importedBelow_enlargeGrowth {a k : ℕ} (ha : a ^ 4 ≤ 2 ^ y) (hk : ImportedBelow 1 y 0 k) : ImportedBelow 1 y 122 (enlargeGrowth a k) := by
  have n := @tower_bound_of_le_two_pow_twenty 1 y hy
  have K := ((n 1000).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have h6 : (6 * a ^ 2) ^ 2 ≤ 2 ^ (y + 10) := by
    have e : (6 * a ^ 2) ^ 2 = 36 * (a ^ 2 * a ^ 2) := by ring
    have hEstimate12 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    have hPowLe50 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
    have e' : 2 ^ (y + 10) = 1024 * 2 ^ y := by ring
    rw [e, e']
    rw [hEstimate12] at ha
    linarith
  have L := (amplified_rule_system_threshold_below (le_add_right hy) h6 K.absorb_shift).restore_shift
  have A := ((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have B := ((A.mul (L.add (n 1))).pow 2).mono (c' := 122) (by decide)
  exact B

omit hy in
theorem cutoffBound_of_scaledLogSizeBounds (h : ScaledLogSizeBounds) : CutoffBound := by
  intro d t
  obtain ⟨-, hs, -, hDataZ⟩ := h d t
  obtain ⟨y, hScale8⟩ : ∃ y, y = 4 * certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t + 32 := ⟨_, rfl⟩
  have el : certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t = 8800 * (2 ^ d * (t + 2)) := by rw [certificateScaleIndex, LocalCertificateExistence.extendedOffset_eq_fifty_four]; ring
  have hConstEq : exponentR d t = 88 * (2 ^ d * (t + 2)) := by rw [exponentR]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  have hy : 20 ≤ y := by omega
  have hlBound3 : 2 ^ (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t + 11) ≤ 2 ^ y := Nat.pow_le_pow_right two_pos (by omega)
  have hll : certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t < 2 ^ (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t + 11) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hsAux : rectangleParameter d t ^ 4 ≤ 2 ^ y := by
    calc rectangleParameter d t ^ 4 ≤ (2 ^ (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t + 8)) ^ 4 := Nat.pow_le_pow_left hs 4
      _ = 2 ^ (4 * certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t + 32) := by ring
      _ = 2 ^ y := by rw [hScale8]
  have hAuxBound : 8 * rectangleParameter d t ≤ 2 ^ y := by
    have e : 2 ^ (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t + 11) = 8 * 2 ^ (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t + 8) := by ring
    omega
  have Z : ImportedBelow 1 y 0 (size d t) :=
    hDataZ.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hAuxBound))
  have B := importedBelow_enlargeGrowth hy hsAux Z
  have R : ImportedBelow 0 y 0 (exponentR d t) := tower_bound_of_le_two_pow (by rw [Nat.add_zero]; omega)
  have D : ImportedBelow 0 y 0 d := tower_bound_of_le_two_pow (by rw [Nat.add_zero]; omega)
  have n₀ := @tower_bound_of_le_two_pow_twenty 0 y hy
  have one := @tower_bound_of_le_two_pow_twenty 1 y hy 1
  have C : ImportedBelow 0 y 20 (exponentR d t * F.auxParamThreshold d (exponentR d t)) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono
      (by decide)
  have X : abcVariantConstant d t + 1 ≤ StatementData.expTower 3 (y + 132) :=
    ((((C.up.add B).add ((B.add one).mul Z)).add one).add one).mono (c' := 132) (by decide)
  have hRelBound : 10 ^ 5 * 2 ^ d * (t + 2) = 100000 * (2 ^ d * (t + 2)) := by ring
  calc abcVariantConstant d t < abcVariantConstant d t + 1 := Nat.lt_succ_self _
    _ ≤ StatementData.expTower 3 (y + 132) := X
    _ ≤ StatementData.expTower 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1) := tower_mono10 3 (by rw [hRelBound]; omega)

end ArithmeticCore.TowerConstants2
