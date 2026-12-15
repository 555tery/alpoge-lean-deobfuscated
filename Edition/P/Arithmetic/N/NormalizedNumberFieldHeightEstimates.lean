/- Reading edition
Derives nonnegativity, symmetries, and arithmetic estimates for logarithmic height
normalized by the degree of a number field over ℚ.
-/

module
public import Mathlib
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData

variable {F : Type} [Field F] [NumberField F]

theorem finrank_rat_cast_pos6 : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem ht_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) finrank_rat_cast_pos6.le

@[simp] theorem ht_zero : ht (0 : F) = 0 := by simp [ht]

@[simp] theorem ht_one : ht (1 : F) = 0 := by simp [ht]

@[simp] theorem ht_neg (x : F) : ht (-x) = ht x := by simp [ht, Height.logHeight₁_neg]

@[simp] theorem ht_inv (x : F) : ht x⁻¹ = ht x := by simp [ht, Height.logHeight₁_inv]

theorem ht_mul_le (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) finrank_rat_cast_pos6.le

theorem ht_add_le (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  have p := finrank_rat_cast_pos6 (F := F)
  rw [ht, ht, ht, div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  simpa [div_eq_mul_inv] using ht_mul_le x y⁻¹

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem ht_prod_le2 {α : Type*} (s : Finset α) (x : α → F) : ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  simp only [ht, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le s x) finrank_rat_cast_pos6.le

theorem ht_sum_le7 {α : Type*} (s : Finset α) (x : α → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  have p := finrank_rat_cast_pos6 (F := F)
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem ht_nat_cast_le_log4 (N : ℕ) : ht (N : F) ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have := ht_sum_le7 (F := F) (Finset.range N) fun _ => 1
    simpa using this

end ArithmeticCore.FrobeniusProjectiveFiltration
