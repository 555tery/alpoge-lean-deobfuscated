/- Reading edition
Writes the descending Pochhammer polynomial as a product of linear factors and uses an
integer evaluation radical bound to show n^(j−3/2) is controlled by the radical of n's
falling factorial.
-/

module
public import P.Consequences.U.UniformPolynomialRadicalPredicates
public import P.Consequences.D.DescendingPochhammerCoefficientBound

@[expose] public section

namespace ArithmeticResults

open StatementData Polynomial

private theorem descPochhammer_eq_prod_sub (j : ℕ) :
    descPochhammer ℚ j = ∏ i ∈ Finset.range j, (X - C (i : ℚ)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [descPochhammer_succ_right, ih, Finset.prod_range_succ, ← map_natCast C]

theorem radical_descFactorial_lower_bound {K : ℕ → ℕ → ℕ → ℕ} (hK : IntegerEvaluationRadicalBound K) {j : ℕ}
    (hj : 1 ≤ j) (n : ℕ) (hjn : j ≤ n) :
    (n : ℝ) ^ ((j : ℝ) - 3 / 2) ≤ (K j j.factorial 1 : ℝ) * (abcRadical (n.descFactorial j) : ℝ) := by
  have hsep : ((descPochhammer ℤ j).map (Int.castRingHom ℚ)).Separable := by
    rw [descPochhammer_map, descPochhammer_eq_prod_sub]
    exact separable_prod_X_sub_C_iff'.mpr fun x _ y _ hxy => by exact_mod_cast hxy
  have heval : (descPochhammer ℤ j).eval (n : ℤ) = (n.descFactorial j : ℤ) :=
    descPochhammer_eval_eq_descFactorial ℤ n j
  have hpos : 0 < n.descFactorial j := Nat.pos_of_ne_zero fun h0 => by
    rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega
  have key := hK (descPochhammer ℤ j) hsep j.factorial 1 (abs_desc_pochhammer_coeff_le_factorial j) (n : ℤ)
    (by exact_mod_cast (show n ≠ 0 by omega)) (by rw [heval]; exact_mod_cast hpos.ne')
  rw [heval, Int.natAbs_natCast, descPochhammer_natDegree] at key
  have he : (j : ℝ) - 1 - 1 / (((1 : ℕ) : ℝ) + 1) = (j : ℝ) - 3 / 2 := by norm_num; ring
  rwa [he, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at key

end ArithmeticResults
