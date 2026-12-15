/- Reading edition
Bounds coordinate offsets and exponential scales, proves that sufficiently small integer
coefficients vanish, and bounds logarithmic growth when two index levels differ.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.W.WittCoordinateLawAssembly

open scoped NNReal
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

variable {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n}

theorem ValueContext.Admissible6.coordinate_offset_bounds (hN : K.Admissible6) (I : K.C) : 0 ≤ K.agreeOff I ∧ K.agreeOff I ≤ K.x := by
  unfold ValueContext.agreeOff
  split_ifs
  exacts [⟨le_rfl, hN.xs2.2.2.2.2.2⟩, ⟨hN.xs2.2.2.2.2.2, le_rfl⟩]

theorem ValueContext.Admissible6.log_scale_le_budget_sub_offset (hN : K.Admissible6) (t : ℝ) (I : K.C) :
    K.width_params_exist t I ≤ K.J / (K.Q : ℝ) ^ 12 - K.agreeOff I := by
  unfold ValueContext.width_params_exist
  split_ifs
  · exact le_rfl
  · linarith [(hN.coordinate_offset_bounds I).2, hN.flat.2, hN.j_pos, div_pos hN.j_pos (hN.prime_pow_real_pos 12)]

theorem ValueContext.Admissible6.int_eq_zero_of_small_exp_bound (hN : K.Admissible6) {t c : ℝ} {I : K.C} {z :
    ℤ} (ht : t < 3 * K.x) (hc : c ≤ 100)
    (hz : |(z : ℝ)| ≤ c * (Real.exp t * Real.exp (K.width_params_exist t I))) : z = 0 := by
  have hIndexJ : 100 ≤ K.J := by
    have h := hN.hundred_mul_div_pow_le hN.j_pos.le (show 0 < 60 by norm_num)
    rw [pow_zero, div_one] at h
    linarith [hN.xs2.1, hN.xs2.2.1, hN.xs2.2.2.1]
  have h₁ : Real.exp t * Real.exp (K.width_params_exist t I) ≤ Real.exp (-K.J) := by
    rw [← Real.exp_add, ValueContext.width_params_exist, if_neg ht.not_ge]
    exact Real.exp_le_exp.2 (by linarith [hN.flat.2])
  have h₂ : 100 * Real.exp (-K.J) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp K.J]
  have h₃ := (hz.trans (mul_le_mul hc h₁ (by positivity) (by norm_num))).trans_lt h₂
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h₃)

theorem level_mul_log_lt_three_mul_x {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0} (hN : K.Admissible6)
    (hR : LayeredChainIndexLaws K dep τ) {R : boundedProductExpansion K dep τ} {q : Nat.Primes} {m : ℕ} (hg : Good R q m) {l : ι}
    (h : top K τ l ≠ slotExponent K τ l) : (m * slotExponent K τ l : ℕ) * Real.log (q : ℕ) < 3 * K.x := by
  refine lt_of_le_of_lt ?_ (not_le.1 fun h' => h ((hR.top_mem l).2.2.2 h'))
  rw [Nat.cast_mul, mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left (hg.hi.trans (by linarith [hN.xs2.1])) (Nat.cast_nonneg _)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
