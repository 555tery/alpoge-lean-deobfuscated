/- Reading edition
Derives elementary inequalities for normalized logarithmic heights over number fields and
bounds the height of each rational number uniformly across fields.
-/

module
public import P.Vojta.P.PrimeSelectionArithmeticFoundations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Assumptions2
open NumberField Height Module StatementData

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma finrank_rat_cast_pos5 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma total_weight_cast_eq_finrank : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma ht_nonneg (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_rat_cast_pos5.le

private lemma ht_zero : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma ht_one : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma ht_add_le (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_rat_cast_pos5 (F := F)
  have h := logHeight₁_add_le x y
  rw [total_weight_cast_eq_finrank] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma log_two_le_one2 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma ht_mul_le (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma ht_inv (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma ht_neg (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma ht_nat_cast_le_mul_log_two3 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, ht_zero, le_refl]
  | succ n ih =>
    push_cast
    have h := ht_add_le (n : F) 1
    rw [ht_one] at h
    linarith

private lemma ht_int_cast_le_nat_abs_mul_log_two2 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact ht_nat_cast_le_mul_log_two3 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, ht_neg]
    exact ht_nat_cast_le_mul_log_two3 _

private lemma ht_rat_cast_le_num_add_den_mul_log_two (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := ht_mul_le (r.num : F) (r.den : F)⁻¹
  rw [ht_inv] at h1
  have h2 := ht_int_cast_le_nat_abs_mul_log_two2 (F := F) r.num
  have h3 := ht_nat_cast_le_mul_log_two3 (F := F) r.den
  linarith

end Height

theorem degree_estimates : DegreeEstimates := by
  refine ⟨fun F _ _ => ⟨ht_zero, ht_one, fun x y => ⟨ht_nonneg x, ?_, ht_mul_le x y, ht_neg x, ht_inv x⟩⟩,
    fun q => ⟨(q.num.natAbs + q.den) * Real.log 2, fun F _ _ => ht_rat_cast_le_num_add_den_mul_log_two q⟩⟩
  have h := ht_add_le x y
  have h2 := log_two_le_one2
  linarith

end ArithmeticCore.V.AbcCriteria.Assumptions2
