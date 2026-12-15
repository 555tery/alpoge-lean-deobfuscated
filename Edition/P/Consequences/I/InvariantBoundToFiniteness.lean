/- Reading edition
Derives the stated finiteness criterion from an invariant bound by enclosing integer
values in a finite interval using a rounded real estimate.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

public section

namespace ArithmeticResults

private lemma int_abs_le_abs_pow (z : ℤ) {n : ℕ} (hn : n ≠ 0) : |z| ≤ |z| ^ n := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hn]
  · exact le_self_pow₀ (Int.one_le_abs hz) hn

private lemma int_le_ceil_of_cast_le {z : ℤ} {B : ℝ} (h : (z : ℝ) ≤ B) : z ≤ ⌈B⌉ := by
  exact_mod_cast h.trans (Int.le_ceil B)

theorem invariant_bound_implies_finiteness : InvariantBoundImpliesFiniteness := by
  intro hG X
  obtain ⟨C, hC⟩ := hG 1 one_pos
  set M : ℤ := ⌈|C| * (X : ℝ) ^ ((6 : ℝ) + 1)⌉ with hM
  refine ((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M)).subset ?_
  rintro q ⟨W, hΔ, hWSpec, hX, rfl⟩
  have hN : (curveWeightedRadical W : ℝ) ^ ((6 : ℝ) + 1) ≤ (X : ℝ) ^ ((6 : ℝ) + 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hX) (by norm_num)
  have hB : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      |C| * (X : ℝ) ^ ((6 : ℝ) + 1) :=
    (hC W hΔ hWSpec).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hN (abs_nonneg C)))
  have hmax := int_le_ceil_of_cast_le hB
  rw [← hM] at hmax
  have h4 : |W.c₄| ≤ M := by
    refine (int_abs_le_abs_pow W.c₄ three_ne_zero).trans ?_
    exact (le_max_left _ _).trans ((le_max_left _ _).trans hmax)
  have hC6Le : |W.c₆| ≤ M := by
    refine (int_abs_le_abs_pow W.c₆ two_ne_zero).trans ?_
    rw [sq_abs]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans hmax)
  exact Set.mk_mem_prod (abs_le.mp h4) (abs_le.mp hC6Le)

end ArithmeticResults
