/- Reading edition
Combines square times cube representations, a quadratic equation count and a radical
inequality to bound consecutive powerful pairs by 16K⁴(10j + 11)x^(1/(j+1)).
-/

module
public import P.Arithmetic.P.PowerfulPairAndCubefullGapBounds
public import P.Arithmetic.A.AbcCountingConsecutivePowerfulNumbers

@[expose] public section

noncomputable section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances
    ArithmeticCore.ExplicitTowerInstances.AbcToConsecutivePowerfulCount

namespace PowerfulPairCountFromEstimates

theorem cube_bases_product_le_sq (hPrelim4 : AbcCubeBaseProductBound) (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : AbcInequalityAt δ K)
    (x a b c d : ℕ) (hn1 : 1 ≤ a ^ 2 * b ^ 3) (hnx : a ^ 2 * b ^ 3 ≤ x)
    (hcd : a ^ 2 * b ^ 3 + 1 = c ^ 2 * d ^ 3) (hb : b ≠ 0) (hd : d ≠ 0) :
    ((b * d : ℕ) : ℝ) ≤ (K * ((2 : ℝ) * x) ^ δ) ^ 2 := by
  have hab := hPrelim4 δ K hδ hK (a ^ 2 * b ^ 3) a b c d (by omega) rfl hcd
  have hn2 : ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ≤ 2 * x := by
    have : a ^ 2 * b ^ 3 + 1 ≤ 2 * x := by omega
    exact_mod_cast this
  have hOneLeCast : (1 : ℝ) ≤ ((b * d : ℕ) : ℝ) := by
    have : 1 ≤ b * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hb hd)
    exact_mod_cast this
  have hB : ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) ≤ K * ((2 : ℝ) * x) ^ δ :=
    hab.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hn2 hδ.le) hK0)
  exact le_sq_of_half_add_rpow_le δ _ _ hδ.le hOneLeCast hB

theorem adjacent_powerful_pair_count_le (hSBound2 : PowerfulSquareCubeDecomposition) (hP : CubicCoeffPellCountBound)
    (hPrelim4 : AbcCubeBaseProductBound)
    (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : AbcInequalityAt δ K) (x : ℕ) (hx : 1 ≤ x) :
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPowerful2 n ∧ IsPowerful2 (n + 1)}.ncard : ℝ) ≤
      K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
  set M : ℝ := (K * ((2 : ℝ) * x) ^ δ) ^ 2 with hM
  have hMBound : 0 ≤ M := sq_nonneg _
  set N : ℕ := ⌊M⌋₊
  have hNM : (N : ℝ) ≤ M := Nat.floor_le hMBound
  have hCount := count_pairs_le_cube_base_count_mul_log hP x N
    {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPowerful2 n ∧ IsPowerful2 (n + 1)} (by
      rintro n ⟨hn1, hnx, hpn, hTwoPowBound2⟩
      obtain ⟨a, b, rfl⟩ := hSBound2 _ hpn
      obtain ⟨c, d, hcd⟩ := hSBound2 _ hTwoPowBound2
      have ha : a ≠ 0 := by rintro rfl; simp at hn1
      have hb : b ≠ 0 := by rintro rfl; simp at hn1
      have hd : d ≠ 0 := by rintro rfl; simp at hcd
      have hProductEstimate7 := cube_bases_product_le_sq hPrelim4 δ K hδ hK0 hK x a b c d hn1 hnx hcd hb hd
      have hbAux : b ≤ N := by
        apply Nat.le_floor
        have : b ≤ b * d := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hd)
        exact (Nat.cast_le.mpr this).trans hProductEstimate7
      have hDLe3 : d ≤ N := by
        apply Nat.le_floor
        have : d ≤ b * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hb)
        exact (Nat.cast_le.mpr this).trans hProductEstimate7
      have hax : a ≤ x := by
        have h1 : a ≤ a ^ 2 := by nlinarith [Nat.pos_of_ne_zero ha]
        have h2 : a ^ 2 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      exact ⟨a, b, c, d, rfl, by rw [mul_comm (d ^ 3), ← hcd]; ring, Nat.pos_of_ne_zero ha, hax,
        Nat.pos_of_ne_zero hb, hbAux, Nat.pos_of_ne_zero hd, hDLe3⟩)
  have hCardBound3 : (({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPowerful2 n ∧ IsPowerful2 (n + 1)}.ncard : ℕ) : ℝ) ≤
      (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := by exact_mod_cast hCount
  have hlog := nat_log_two_add_one_le_rpow δ hδ x hx
  have hScaleEq11 : M = K ^ 2 * (2 ^ δ) ^ 2 * ((x : ℝ) ^ δ) ^ 2 := by
    rw [hM, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have hNBound : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hLBound : (0 : ℝ) ≤ (Nat.log 2 x : ℕ) + 1 := by positivity
  calc _ ≤ (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := hCardBound3
    _ ≤ M * M * ((1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ) := by
      apply mul_le_mul (mul_le_mul hNM hNM hNBound hMBound) hlog hLBound (mul_nonneg hMBound hMBound)
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
      rw [hScaleEq11]; ring

theorem powerful_pair_prefactor_le (j : ℕ) (K : ℝ) :
    K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1) ≤
      16 * K ^ 4 * (10 * j + 11) := by
  have hδ1 : 1 / (5 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have h2 : (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2 := Real.rpow_one 2
  have hPow20 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) := by positivity
  have hTwentyFour : ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 16 := by
    calc ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ hPow20 h2 4
      _ = 16 := by norm_num
  have hHalfLtLogTwo : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hinv : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 ≤ 10 * j + 11 := by
    have hLowerBound : 0 < Real.log 2 := by linarith
    have heq : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) = 5 * ((j : ℝ) + 1) / Real.log 2 := by
      field_simp
    have : 5 * ((j : ℝ) + 1) / Real.log 2 ≤ 10 * ((j : ℝ) + 1) := by
      rw [div_le_iff₀ hLowerBound]
      nlinarith
    rw [heq]
    linarith
  have hKLower : 0 ≤ K ^ 4 := by positivity
  have hI0 : 0 ≤ 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  calc K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1)
      ≤ K ^ 4 * 16 * (10 * j + 11) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTwentyFour hKLower) hinv hI0 (by positivity)
    _ = 16 * K ^ 4 * (10 * j + 11) := by ring

end PowerfulPairCountFromEstimates

open PowerfulPairCountFromEstimates in
theorem powerful_pair_count_of_estimates : PowerfulPairCountFromEstimates := by
  intro hSBound2 hP hPrelim4 j K x hK hx
  set δ : ℝ := 1 / (5 * ((j : ℝ) + 1)) with hDeltaDef
  have hδ : 0 < δ := by positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hc := adjacent_powerful_pair_count_le hSBound2 hP hPrelim4 δ K hδ hK0 hK x hx
  have hPowerEstimate6 : ((x : ℝ) ^ δ) ^ 5 = (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    rw [hDeltaDef]
    field_simp
    push_cast
    ring
  have hxe : (0 : ℝ) ≤ (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by positivity
  rw [hPowerEstimate6] at hc
  refine hc.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (powerful_pair_prefactor_le j K) hxe

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
