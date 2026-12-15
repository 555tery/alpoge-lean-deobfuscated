/- Reading edition
Verifies the shift chain condition with parameter 1/B over ℂ and the absolute value of B!
over nonarchimedean fields of characteristic zero.
-/

import P.Vojta.R.RootVariationAndRigidityEstimates

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace Interpolation
open ArithmeticCore.V.ArithmeticRigidity.Interpolation
namespace ShiftChainConditions

theorem val_sum_le_log_card {F ι : Type} [Field F] {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    (s : Finset ι) (a : ι → F)
    {x : ℝ} (hx : 0 ≤ x) (h : ∀ i ∈ s, w (a i) ≤ x) : w (∑ i ∈ s, a i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (hw _ _).trans (sup_le (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem nonarchimedean_nat_cast_le_one {F : Type} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) (n : ℕ) :
    w n ≤ 1 :=
  hw.apply_natCast_le_one (by simp) (map_one w)

theorem complex_shift_chain_condition (B : ℕ) (hB : 0 < B) : Interpolation.ShiftChainCondition
    (NormedField.toAbsoluteValue ℂ) B (1 / B) := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨by positivity, by rw [div_le_one hB0]; exact hB', ?_, ?_⟩
  · intro ι s a x hs hx h
    simp only [NormedField.toAbsoluteValue_apply] at h ⊢
    have h1 : ‖∑ i ∈ s, a i‖ ≤ s.card * x := by
      refine (norm_sum_le _ _).trans ?_
      have := Finset.sum_le_card_nsmul s (fun i => ‖a i‖) x h
      simpa [nsmul_eq_mul] using this
    have h2 : (s.card : ℝ) * x ≤ B * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hx
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB0, mul_comm x]
    exact h1.trans h2
  · intro n hn _
    simp only [NormedField.toAbsoluteValue_apply, Complex.norm_natCast]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (div_le_one_of_le₀ hB' hB0.le).trans this

theorem nonarchimedean_shift_chain_condition (B : ℕ) (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) : Interpolation.ShiftChainCondition w B (w B.factorial) := by
  have hle := nonarchimedean_nat_cast_le_one hw B.factorial
  refine ⟨w.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)), hle, ?_, ?_⟩
  · intro ι s a x _ hx h
    exact (mul_le_of_le_one_left (w.nonneg _) hle).trans (val_sum_le_log_card hw s a hx h)
  · intro n hn hnB
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hn hnB
    rw [hk, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (w.nonneg _) (nonarchimedean_nat_cast_le_one hw k)

end ArithBounds.CountingFieldsBounds2.Interpolation.ShiftChainConditions

namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace Interpolation
open ArithmeticCore.V.ArithmeticRigidity.Interpolation

theorem shift_chain_conditions : Interpolation.ShiftChainConditions := fun B hB =>
  ⟨ShiftChainConditions.complex_shift_chain_condition B hB, fun F _ _ w hw =>
      ShiftChainConditions.nonarchimedean_shift_chain_condition B F w hw⟩

end ArithBounds.CountingFieldsBounds2.Interpolation
