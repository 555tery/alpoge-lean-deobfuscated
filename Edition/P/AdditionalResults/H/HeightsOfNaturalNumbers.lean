/- Reading edition
Proves that the absolute logarithmic height of a nonzero natural number equals its
logarithm, and derives how heights change under division by integers and subtraction of
one.
-/

module
public import P.AdditionalResults.P.PlaceSetsForJInvariantHeights

@[expose] public section

namespace NumberFieldHeights

open NumberField Real Height Module StatementData

variable {F : Type} [Field F] [NumberField F]

private lemma finitePlace_natCast_le_one (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (⇑w) := fun a b ↦ map_add_le_max w a b
  exact hna.apply_natCast_le_one (by simp) (map_one w)

private lemma finrank_pos_real : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos

theorem logHeight_natCast {n : ℕ} (hn : n ≠ 0) :
    logHeight₁ (n : F) = finrank ℚ F * log n := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [Nat.abs_cast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hinf : ∀ v : InfinitePlace F, log⁺ (v (n : F)) = log n := fun v ↦ by
    rw [InfinitePlace.map_natCast, posLog_eq_log h1]
  have hfin : ∀ v : FinitePlace F, log⁺ (v (n : F)) = 0 := fun v ↦ by
    rw [posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v _)]
    exact finitePlace_natCast_le_one v n
  rw [NumberField.logHeight₁_eq]
  simp only [hinf, hfin, finsum_zero, add_zero, ← Finset.sum_mul]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem height_natCast2 {n : ℕ} (hn : n ≠ 0) : ht (n : F) = log n := by
  rw [ht, logHeight_natCast hn, mul_div_cancel_left₀ _ finrank_pos_real.ne']

theorem ht_div_natCast_le (x : F) {n : ℕ} (hn : n ≠ 0) : ht (x / n) ≤ ht x + log n := by
  have hd := finrank_pos_real (F := F)
  rw [← height_natCast2 (F := F) hn, ht, ht, ht, ← add_div]
  gcongr
  rw [div_eq_mul_inv, ← logHeight₁_inv (n : F)]
  exact logHeight₁_mul_le x _

theorem ht_le_ht_div_natCast_add (x : F) {n : ℕ} (hn : n ≠ 0) : ht x ≤ ht (x / n) + log n := by
  have hd := finrank_pos_real (F := F)
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← height_natCast2 (F := F) hn, ht, ht, ht, ← add_div]
  gcongr
  calc logHeight₁ x = logHeight₁ (x / n * n) := by rw [div_mul_cancel₀ x hn']
    _ ≤ logHeight₁ (x / n) + logHeight₁ (n : F) := logHeight₁_mul_le _ _

theorem ht_sub_one_le (x : F) : ht (x - 1) ≤ ht x + log 2 := by
  have hd := finrank_pos_real (F := F)
  have h := logHeight₁_sub_le x (1 : F)
  rw [logHeight₁_one, add_zero, NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

end NumberFieldHeights
