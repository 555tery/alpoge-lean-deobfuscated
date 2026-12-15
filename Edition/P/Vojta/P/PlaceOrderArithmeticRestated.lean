/- Reading edition
Restates basic order arithmetic at a place, covering zero, unit, products, inverses,
quotients, powers, constants, negation, and closure of the order-at-least-n predicate
under sums and differences.
-/

import P.Vojta.C.CurveFunctionFieldDefinabilityInterface
namespace ArithmeticCore.Vojta.PlaceFamilyExtensions
open ValuedFunctionFields

variable {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K]

theorem nat_order_zero (P : Place5 ℂ K) : P.idealOrder2 0 = 0 := by
  unfold Place5.idealOrder2
  rw [show {n : ℕ | ∃ h : (0 : K) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ from
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩,
    csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty] <;> rfl

theorem ord_zero2 (P : Place5 ℂ K) : P.order3 0 = 0 := by
  unfold Place5.order3
  rw [if_pos P.R.zero_mem, nat_order_zero, Nat.cast_zero]

theorem ord_one (L : FunctionFieldInputs) (P : Place5 ℂ K) : P.order3 1 = 0 := by
  simpa using L.valZero ℂ K P 1 one_ne_zero

theorem ord_mul5 (L : FunctionFieldInputs) (P : Place5 ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.order3 (f * g) = P.order3 f + P.order3 g := L.existence3 ℂ K P f g hf hg

theorem ord_inv3 (L : FunctionFieldInputs) (P : Place5 ℂ K) {f : K} (hf : f ≠ 0) : P.order3 f⁻¹ = -P.order3 f := by
  have := L.existence3 ℂ K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, ord_one L] at this
  omega

theorem ord_div (L : FunctionFieldInputs) (P : Place5 ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.order3 (f / g) = P.order3 f - P.order3 g := by
  rw [div_eq_mul_inv, ord_mul5 L P hf (inv_ne_zero hg), ord_inv3 L P hg]
  omega

theorem ord_pow2 (L : FunctionFieldInputs) (P : Place5 ℂ K) {f : K} (hf : f ≠ 0) (m : ℕ) :
    P.order3 (f ^ m) = m * P.order3 f := by
  induction m with
  | zero => simp [ord_one L]
  | succ m ih =>
    rw [pow_succ, ord_mul5 L P (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring

theorem ord_zpow2 (L : FunctionFieldInputs) (P : Place5 ℂ K) {f : K} (hf : f ≠ 0) (m : ℤ) :
    P.order3 (f ^ m) = m * P.order3 f := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, ord_pow2 L P hf]
  · rw [zpow_neg, zpow_natCast, ord_inv3 L P (pow_ne_zero _ hf), ord_pow2 L P hf]
    ring

theorem ord_algebra_map (L : FunctionFieldInputs) (P : Place5 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    P.order3 (algebraMap ℂ K c) = 0 := L.valZero ℂ K P c hc

theorem ord_neg (L : FunctionFieldInputs) (P : Place5 ℂ K) {f : K} (hf : f ≠ 0) : P.order3 (-f) = P.order3 f := by
  have h1 : algebraMap ℂ K (-1) ≠ 0 := by simp
  have := L.existence3 ℂ K P (algebraMap ℂ K (-1)) f h1 hf
  rw [L.valZero ℂ K P (-1) (by norm_num), zero_add] at this
  rw [← this]
  congr 1
  simp

theorem upper_tail_iff_le_ord (P : Place5 ℂ K) {n : ℤ} {f : K} (hf : f ≠ 0) : P.OrderAtLeast3 n f ↔ n ≤ P.order3 f := by
  simp [Place5.OrderAtLeast3, hf]

theorem upper_tail_zero2 (P : Place5 ℂ K) (n : ℤ) : P.OrderAtLeast3 n 0 := Or.inl rfl

theorem upper_tail_neg (L : FunctionFieldInputs) (P : Place5 ℂ K) {n : ℤ} {f : K} (h : P.OrderAtLeast3 n f) : P.OrderAtLeast3 n (-f) := by
  by_cases hf : f = 0
  · left; simp [hf]
  · rw [upper_tail_iff_le_ord P hf] at h
    rw [upper_tail_iff_le_ord P (neg_ne_zero.2 hf), ord_neg L P hf]
    exact h

theorem upper_tail_add (L : FunctionFieldInputs) (P : Place5 ℂ K) {n : ℤ} {f g : K} (hf : P.OrderAtLeast3 n f) (hg : P.OrderAtLeast3 n g) :
    P.OrderAtLeast3 n (f + g) := L.dualSpan ℂ K P n f g hf hg

theorem upper_tail_sub2 (L : FunctionFieldInputs) (P : Place5 ℂ K) {n : ℤ} {f g : K} (hf : P.OrderAtLeast3 n f) (hg : P.OrderAtLeast3 n g) :
    P.OrderAtLeast3 n (f - g) := by
  rw [sub_eq_add_neg]
  exact upper_tail_add L P hf (upper_tail_neg L P hg)

theorem upper_tail_of_le2 (P : Place5 ℂ K) {n m : ℤ} {f : K} (h : n ≤ m) (hf : P.OrderAtLeast3 m f) : P.OrderAtLeast3 n f := by
  rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (h.trans hf)

theorem not_upper_tail_one_algebra_map (L : FunctionFieldInputs) (P : Place5 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    ¬P.OrderAtLeast3 1 (algebraMap ℂ K c) := by
  rw [upper_tail_iff_le_ord P ((map_ne_zero (algebraMap ℂ K)).2 hc), ord_algebra_map L P hc]
  omega

end ArithmeticCore.Vojta.PlaceFamilyExtensions
