/- Reading edition
Specializes a family of invariant estimates at exponent seven to bound the discriminant
and powers of c4 and c6 in terms of the weighted radical.
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies

@[expose] public section

namespace ArithmeticResults

private lemma abs_int_le_pow_of_ne_zero (z : ℤ) {n : ℕ} (hn : n ≠ 0) : |z| ≤ |z| ^ n := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hn]
  · exact le_self_pow₀ (Int.one_le_abs hz) hn

private lemma rpow_six_add_recip_zero_eq_seven (x : ℝ) :
    x ^ (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = x ^ (7 : ℕ) := by
  rw [← Real.rpow_natCast]
  norm_num

private lemma invariants_le_fourth_primary_const (K : ℕ → ℕ) (hBound79 : CurveSizeRadicalBound (sizeConstant2 K))
    {X : ℕ} {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hMinimal18 : ImportedIsGloballyMinimal W)
    (hX : curveWeightedRadical W ≤ X) :
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| ≤ (coefficientBound K X : ℤ) := by
  have h := hBound79 0 W hΔ hMinimal18
  rw [rpow_six_add_recip_zero_eq_seven] at h
  have hN : (curveWeightedRadical W : ℝ) ^ 7 ≤ (X : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hX) 7
  have h' : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      ((coefficientBound K X : ℕ) : ℝ) := by
    rw [coefficientBound, Nat.cast_mul, Nat.cast_pow]
    exact h.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))
  exact_mod_cast h'

theorem primary_bounds_of_third_primary : ThirdPrimaryImpliesAltAndFourth := by
  intro hBound79
  refine ⟨fun K hK m W hΔ hMinimal18 => ?_, fun K hK X W hΔ hMinimal18 hX => ?_⟩
  · refine le_trans ?_ (hBound79 K hK m W hΔ hMinimal18)
    rw [← Int.cast_abs]
    exact_mod_cast le_max_right _ _
  · have hB := invariants_le_fourth_primary_const K (hBound79 K hK) hΔ hMinimal18 hX
    refine ⟨?_, ?_, ?_⟩ <;> apply (Nat.cast_le (α := ℤ)).mp <;> rw [Int.natCast_natAbs]
    · exact (abs_int_le_pow_of_ne_zero W.c₄ three_ne_zero).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans hB))
    · refine (abs_int_le_pow_of_ne_zero W.c₆ two_ne_zero).trans ?_
      rw [sq_abs]
      exact (le_max_right _ _).trans ((le_max_left _ _).trans hB)
    · exact (le_max_right _ _).trans hB

end ArithmeticResults
