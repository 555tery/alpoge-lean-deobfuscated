/- Reading edition
Develops basic arithmetic of the order function at a place, including order of zero,
products, inverses, quotients, powers, negation, constants, and closure of the
order-at-least-n condition under sums.
-/

import P.Vojta.C.CurveFunctionFieldDefinabilityInterface
namespace ArithmeticCore.Vojta.ZeroDivisorSums
open ValuedFunctionFields
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K]

theorem ideal_order_zero (P : Place5 ℂ K) : P.idealOrder2 0 = 0 := by
  unfold Place5.idealOrder2
  rw [show {n : ℕ | ∃ h : (0 : K) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ from
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩,
    csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty] <;> rfl

theorem order_zero7 (P : Place5 ℂ K) : P.order3 0 = 0 := by
  unfold Place5.order3
  rw [if_pos P.R.zero_mem, ideal_order_zero, Nat.cast_zero]

theorem order_one9 (L : FunctionFieldInputs) (P : Place5 ℂ K) : P.order3 1 = 0 := by
  simpa using L.valZero ℂ K P 1 one_ne_zero

theorem order_mul18 (L : FunctionFieldInputs) (P : Place5 ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.order3 (f * g) = P.order3 f + P.order3 g := L.existence3 ℂ K P f g hf hg

theorem order_inv8 (L : FunctionFieldInputs) (P : Place5 ℂ K) {f : K} (hf : f ≠ 0) : P.order3 f⁻¹ = -P.order3 f := by
  have := L.existence3 ℂ K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, order_one9 L] at this
  omega

theorem order_div8 (L : FunctionFieldInputs) (P : Place5 ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.order3 (f / g) = P.order3 f - P.order3 g := by
  rw [div_eq_mul_inv, order_mul18 L P hf (inv_ne_zero hg), order_inv8 L P hg]
  omega

theorem order_pow14 (L : FunctionFieldInputs) (P : Place5 ℂ K) {f : K} (hf : f ≠ 0) (m : ℕ) :
    P.order3 (f ^ m) = m * P.order3 f := by
  induction m with
  | zero => simp [order_one9 L]
  | succ m ih =>
    rw [pow_succ, order_mul18 L P (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring

theorem order_zpow2 (L : FunctionFieldInputs) (P : Place5 ℂ K) {f : K} (hf : f ≠ 0) (m : ℤ) :
    P.order3 (f ^ m) = m * P.order3 f := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, order_pow14 L P hf]
  · rw [zpow_neg, zpow_natCast, order_inv8 L P (pow_ne_zero _ hf), order_pow14 L P hf]
    ring

theorem order_algebra_map2 (L : FunctionFieldInputs) (P : Place5 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    P.order3 (algebraMap ℂ K c) = 0 := L.valZero ℂ K P c hc

theorem order_neg7 (L : FunctionFieldInputs) (P : Place5 ℂ K) {f : K} (hf : f ≠ 0) : P.order3 (-f) = P.order3 f := by
  have h1 : algebraMap ℂ K (-1) ≠ 0 := by simp
  have := L.existence3 ℂ K P (algebraMap ℂ K (-1)) f h1 hf
  rw [L.valZero ℂ K P (-1) (by norm_num), zero_add] at this
  rw [← this]
  congr 1
  simp

theorem upper_tail_iff_le_order (P : Place5 ℂ K) {n : ℤ} {f : K} (hf : f ≠ 0) : P.OrderAtLeast3 n f ↔ n ≤ P.order3 f := by
  simp [Place5.OrderAtLeast3, hf]

theorem upper_tail_zero (P : Place5 ℂ K) (n : ℤ) : P.OrderAtLeast3 n 0 := Or.inl rfl

theorem bounded_neg7 (L : FunctionFieldInputs) (P : Place5 ℂ K) {n : ℤ} {f : K} (h : P.OrderAtLeast3 n f) : P.OrderAtLeast3 n (-f) := by
  by_cases hf : f = 0
  · left; simp [hf]
  · rw [upper_tail_iff_le_order P hf] at h
    rw [upper_tail_iff_le_order P (neg_ne_zero.2 hf), order_neg7 L P hf]
    exact h

theorem bounded_add8 (L : FunctionFieldInputs) (P : Place5 ℂ K) {n : ℤ} {f g : K} (hf : P.OrderAtLeast3 n f) (hg : P.OrderAtLeast3 n g) :
    P.OrderAtLeast3 n (f + g) := L.dualSpan ℂ K P n f g hf hg

theorem upper_tail_sub (L : FunctionFieldInputs) (P : Place5 ℂ K) {n : ℤ} {f g : K} (hf : P.OrderAtLeast3 n f) (hg : P.OrderAtLeast3 n g) :
    P.OrderAtLeast3 n (f - g) := by
  rw [sub_eq_add_neg]
  exact bounded_add8 L P hf (bounded_neg7 L P hg)

theorem upper_tail_of_le (P : Place5 ℂ K) {n m : ℤ} {f : K} (h : n ≤ m) (hf : P.OrderAtLeast3 m f) : P.OrderAtLeast3 n f := by
  rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (h.trans hf)

theorem not_ge_one_algebraMap (L : FunctionFieldInputs) (P : Place5 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    ¬P.OrderAtLeast3 1 (algebraMap ℂ K c) := by
  rw [upper_tail_iff_le_order P ((map_ne_zero (algebraMap ℂ K)).2 hc), order_algebra_map2 L P hc]
  omega

theorem ne_zero_of_order_eq_one2 (P : Place5 ℂ K) {t : K} (ht : P.order3 t = 1) : t ≠ 0 := by
  rintro rfl
  rw [order_zero7] at ht
  omega

theorem ne_algebraMap_of_order_eq_one (L : FunctionFieldInputs) (P : Place5 ℂ K) {t : K} (ht : P.order3 t = 1) :
    ∀ c : ℂ, t ≠ algebraMap ℂ K c := by
  intro c hc
  rw [hc] at ht
  by_cases c0 : c = 0
  · rw [c0, map_zero, order_zero7] at ht
    omega
  · rw [order_algebra_map2 L P c0] at ht
    omega

end ArithmeticCore.Vojta.ZeroDivisorSums
