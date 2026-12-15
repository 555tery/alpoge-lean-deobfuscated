/- Reading edition
Defines iteration bounds for functions of one through four arguments and proves rules for
subtraction, division, finite sums and pointwise domination.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure

namespace ArithmeticCore.Effective.TranscendenceBasisAlgSize

open ArithmeticCore.V.Vojta

abbrev UnaryIterateBound (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ) : Prop := ∀ ⦃n x⦄, x ≤ H^[n] b → F x ≤ H^[n + c] b

abbrev BinaryIterateBound (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y⦄, x ≤ H^[n] b → y ≤ H^[n] b → F x y ≤ H^[n + c] b

abbrev TernaryIterateBound (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → F x y z ≤ H^[n + c] b

abbrev QuaternaryIterateBound (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z u⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → u ≤ H^[n] b → F x y z u ≤ H^[n + c] b

variable {H F : ℕ → ℕ} {b n x y m : ℕ}

theorem scheme_sub_le_sum_pair (hx : x ≤ m) : x - y ≤ m := (Nat.sub_le _ _).trans hx

theorem eventually_div_le_add (hx : x ≤ m) : x / y ≤ m := (Nat.div_le_self _ _).trans hx

variable (h : Good H)
include h

theorem le_iterate_of_le_thousand (hx : x ≤ 1000) (hn : 2 ≤ n) : x ≤ H^[n] b := h.up (hx.trans (h.thousand_le_iterate b)) hn

theorem val_sum_le_log_card (c : ℕ) (hm : m ≤ H^[n] b) (hF : ∀ i, i ≤ H^[n] b → F i ≤ H^[n + c] b) :
    ∑ i ∈ Finset.range m, F i ≤ H^[n + c + 1] b := by
  have := Finset.sum_le_card_nsmul _ F _ fun i hi => hF i ((Finset.mem_range.1 hi).le.trans hm)
  rw [Finset.card_range, smul_eq_mul] at this
  exact this.trans (h.val_prod_le_add (h.up hm (Nat.le_add_right _ _)) le_rfl)

theorem unary_iterate_bound_of_le (hF : ∀ t, F t ≤ H t) : UnaryIterateBound H b 1 F := fun _ _ hx => (hF _).trans (h.growth_le_step hx)

end ArithmeticCore.Effective.TranscendenceBasisAlgSize
