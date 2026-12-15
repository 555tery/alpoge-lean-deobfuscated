/- Reading edition
Proves at most 9·Z^(5/6) integer pairs have naive height max(|A|³, B²) at most Z, by
enclosing them in a box of side lengths about Z^(1/3) and Z^(1/2).
-/

module
public import P.Consequences.C.ConductorCountingArithmeticReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

private lemma natAbs_le_floor_rpow {A : ℤ} {Z : ℝ} {k : ℕ} (hk : k ≠ 0)
    (h : ((A.natAbs ^ k : ℕ) : ℝ) ≤ Z) : A.natAbs ≤ ⌊Z ^ (k⁻¹ : ℝ)⌋₊ := by
  apply Nat.le_floor
  push_cast at h
  calc (A.natAbs : ℝ) = ((A.natAbs : ℝ) ^ k) ^ (k⁻¹ : ℝ) :=
        (Real.pow_rpow_inv_natCast (by positivity) hk).symm
    _ ≤ Z ^ (k⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) h (by positivity)

private lemma card_Icc_symm (n : ℕ) : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
  rw [Int.card_Icc]
  omega

private lemma two_floor_add_one_le {x : ℝ} (hx : 1 ≤ x) : (2 * ⌊x⌋₊ + 1 : ℝ) ≤ 3 * x := by
  have := Nat.floor_le (zero_le_one.trans hx)
  linarith

theorem naive_height_count_le : SmallCoefficientHeightCount := by
  intro Z hDataZ S hS
  have hsub : S ⊆ Finset.Icc (-(⌊Z ^ (3⁻¹ : ℝ)⌋₊ : ℤ)) ⌊Z ^ (3⁻¹ : ℝ)⌋₊ ×ˢ
      Finset.Icc (-(⌊Z ^ (2⁻¹ : ℝ)⌋₊ : ℤ)) ⌊Z ^ (2⁻¹ : ℝ)⌋₊ := by
    intro q hq
    have h := hS q hq
    rw [coefficientHeight, Nat.cast_max, max_le_iff] at h
    have hA := natAbs_le_floor_rpow (by norm_num) h.1
    have hB := natAbs_le_floor_rpow (by norm_num) h.2
    push_cast at hA hB
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have hZPos : 0 < Z := zero_lt_one.trans_le hDataZ
  have hcard : (S.card : ℝ) ≤ (2 * ⌊Z ^ (3⁻¹ : ℝ)⌋₊ + 1) * (2 * ⌊Z ^ (2⁻¹ : ℝ)⌋₊ + 1) := by
    have := Finset.card_le_card hsub
    rw [Finset.card_product, card_Icc_symm, card_Icc_symm] at this
    exact_mod_cast this
  calc (S.card : ℝ) ≤ (3 * Z ^ (3⁻¹ : ℝ)) * (3 * Z ^ (2⁻¹ : ℝ)) :=
        hcard.trans (mul_le_mul (two_floor_add_one_le (Real.one_le_rpow hDataZ (by norm_num)))
          (two_floor_add_one_le (Real.one_le_rpow hDataZ (by norm_num))) (by positivity)
          (by positivity))
    _ = 9 * Z ^ ((5 : ℝ) / 6) := by
      rw [show (5 : ℝ) / 6 = 3⁻¹ + 2⁻¹ by norm_num, Real.rpow_add hZPos]
      ring

end ArithmeticResults.DiscriminantCounting
