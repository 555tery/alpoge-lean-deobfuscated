/- Reading edition
Combines bounds for additive and multiplicative errors of an approximate derivation to
control a quadratic lift constructed from bounded decompositions with an odd-order
parameter.
-/

import P.Arithmetic.D.DyadicQuadraticLiftAndComplexTransfer

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth
open Classical

namespace quadratic_lift_estimates

theorem valuation_order_mul32 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

section
variable {F : Type} [Field F] {w : Valuation F Γ}

theorem valuation_sq_add_mul_sq_of_odd_order {t : F} (ht : Odd (secondaryOrder (w t))) (a b : F) :
    w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2) := by
  have hPos12 : w t ≠ 0 := by
    intro h; rw [h] at ht; simp [secondaryOrder] at ht
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have ha' : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).mpr hb
  rw [Valuation.map_add_of_distinct_val, map_pow, map_mul, map_pow]
  rw [map_pow, map_mul, map_pow]
  intro h
  have h2 := congrArg secondaryOrder h
  rw [pow_two, pow_two, valuation_order_mul32 ha' ha', valuation_order_mul32 hPos12 (mul_ne_zero hb' hb'),
      valuation_order_mul32 hb' hb'] at h2
  obtain ⟨k, hk⟩ := ht
  omega

theorem valuation_mul_le_mul4 {x y x' y' : F} (h : w x ≤ w y) (h' : w x' ≤ w y') : w (x * x') ≤ w (y * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' h h'

theorem valuation_le_of_eq2 {x y x' y' : F} (h : w x ≤ w y) (hx : x' = x) (hy : y = y') : w x' ≤ w y' := by
  subst hx hy; exact h

theorem valuation_le_of_sq_le_sq {x y : F} (h : w (x ^ 2) ≤ w (y ^ 2)) : w x ≤ w y := by
  rw [map_pow, map_pow] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem val_sq_le_of_val_le {x y : F} (h : w x ≤ w y) : w (x ^ 2) ≤ w (y ^ 2) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h 2

theorem valuation_add_le {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) : w (x + y) ≤ w r :=
  Valuation.map_add_le w hx hy

def HasSquareBound (w : Valuation F Γ) (r T : F) : Prop := w (T ^ 2) ≤ w (2 * r ^ 2)

theorem HasSquareBound.add {r x y : F} (hx : HasSquareBound w r x) (hy : HasSquareBound w r y) : HasSquareBound w r (x + y) := by
  unfold HasSquareBound at *
  rw [map_pow] at *
  rcases le_total (w x) (w y) with h | h
  · exact (pow_le_pow_left' (Valuation.map_add_le w h le_rfl) 2).trans hy
  · exact (pow_le_pow_left' (Valuation.map_add_le w le_rfl h) 2).trans hx

theorem HasSquareBound.neg2 {r x : F} (hx : HasSquareBound w r x) : HasSquareBound w r (-x) := by
  unfold HasSquareBound at *; rwa [neg_sq]

theorem HasSquareBound.sub2 {r x y : F} (hx : HasSquareBound w r x) (hy : HasSquareBound w r y) : HasSquareBound w r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg2

theorem HasSquareBound.zero20 {r : F} : HasSquareBound w r 0 := by
  unfold HasSquareBound; simp

theorem HasSquareBound.congr {r x y : F} (hx : HasSquareBound w r x) (h : x = y) : HasSquareBound w r y := h ▸ hx

end
end quadratic_lift_estimates
namespace quadratic_lift_estimates
section
variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

structure ApproximateDerivationAtTwo : Prop where
  two : (2 : F) ≠ 0
  small : w 2 < 1
  add : ∀ x y, w (δ (x + y) - δ x - δ y) ≤ w 2 * max (w x) (w y)
  mul : ∀ x y, w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

variable (t : F)

def X (g A B C : F) : F := (δ g - 2 * A * δ A - 2 * t * B * δ B - B ^ 2 * δ t) / 2 - C - δ C

def Q (g A B C : F) : F := A ^ 2 * t * B ^ 2 + X δ t g A B C ^ 2

def BoundedSquareDecomposition (r g A B C : F) : Prop :=
  g = A ^ 2 + t * B ^ 2 + 2 * C ∧ w (A ^ 2) ≤ w r ∧ w (t * B ^ 2) ≤ w r ∧ w C ≤ w r

variable {w δ t}

theorem ApproximateDerivationAtTwo.valuation_two_le_valuation_one (H : ApproximateDerivationAtTwo w δ) :
    w 2 ≤ w 1 := by rw [map_one]; exact H.small.le

theorem ApproximateDerivationAtTwo.valuation_two_mul_le2 (H : ApproximateDerivationAtTwo w δ) {x y : F} (h :
    w x ≤ w y) : w (2 * x) ≤ w y := by
  rw [map_mul]; exact (mul_le_mul' H.valuation_two_le_valuation_one h).trans (by rw [map_one, one_mul])

theorem ApproximateDerivationAtTwo.valuation_div_two_le2 (H : ApproximateDerivationAtTwo w δ) {x y : F} (h :
    w x ≤ w (2 * y)) : w (x / 2) ≤ w y := by
  have h2 : 0 < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr H.two
  rw [Valuation.map_div, div_le_iff₀ h2]; rw [map_mul] at h; rwa [mul_comm]

theorem ApproximateDerivationAtTwo.hBezout3 (H : ApproximateDerivationAtTwo w δ) (x y : F) : w (δ (x * y) -
    x * δ y - y * δ x) ≤ w (2 * (x * y)) := by
  rw [map_mul, map_mul]; exact H.mul x y

theorem ApproximateDerivationAtTwo.sq_error_le_two_mul (H : ApproximateDerivationAtTwo w δ) (x : F) :
    w (δ (x ^ 2) - 2 * x * δ x) ≤ w (2 * x ^ 2) := by
  have := H.hBezout3 x x
  rw [← pow_two] at this
  convert this using 2; ring

theorem ApproximateDerivationAtTwo.valuation_add_defect_le_two_mul (H : ApproximateDerivationAtTwo w δ) {x y r :
    F} (hx : w x ≤ w r) (hy : w y ≤ w r) :
    w (δ (x + y) - δ x - δ y) ≤ w (2 * r) := by
  rw [map_mul]; exact (H.add x y).trans (mul_le_mul' le_rfl (max_le hx hy))

theorem ApproximateDerivationAtTwo.valuation_delta_two_sub_two_le (H : ApproximateDerivationAtTwo w δ) : w (δ 2 - 2) ≤ w (2 * 2) := by
  rw [map_mul]; exact H.prime

theorem ApproximateDerivationAtTwo.valuation_x_le_of_decomposition (H : ApproximateDerivationAtTwo w δ) {r g A B C :
    F} (hd : BoundedSquareDecomposition w t r g A B C) :
    w (X δ t g A B C) ≤ w r := by
  obtain ⟨rfl, hA, hB, hC⟩ := hd
  have h2C : w (2 * C) ≤ w r := H.valuation_two_mul_le2 hC
  have hAB : w (A ^ 2 + t * B ^ 2) ≤ w r := valuation_add_le hA hB
  have e : X δ t (A ^ 2 + t * B ^ 2 + 2 * C) A B C =
      (δ (A ^ 2 + t * B ^ 2 + 2 * C) - δ (A ^ 2 + t * B ^ 2) - δ (2 * C)) / 2 +
      (δ (A ^ 2 + t * B ^ 2) - δ (A ^ 2) - δ (t * B ^ 2)) / 2 +
      (δ (A ^ 2) - 2 * A * δ A) / 2 + (δ (t * B ^ 2) - t * δ (B ^ 2) - B ^ 2 * δ t) / 2 +
      t * (δ (B ^ 2) - 2 * B * δ B) / 2 + (δ (2 * C) - 2 * δ C - C * δ 2) / 2 +
      C * (δ 2 - 2) / 2 := by
    unfold X; field_simp [H.two]; ring
  rw [e]
  refine valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le
      (valuation_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact H.valuation_div_two_le2 (H.valuation_add_defect_le_two_mul hAB h2C)
  · exact H.valuation_div_two_le2 (H.valuation_add_defect_le_two_mul hA hB)
  · exact H.valuation_div_two_le2 ((H.sq_error_le_two_mul A).trans (valuation_mul_le_mul4 le_rfl hA))
  · exact H.valuation_div_two_le2 ((H.hBezout3 t (B ^ 2)).trans (valuation_mul_le_mul4 le_rfl hB))
  · exact H.valuation_div_two_le2 ((valuation_mul_le_mul4 (le_refl (w t)) (H.sq_error_le_two_mul B)).trans
      (valuation_le_of_eq2 (valuation_mul_le_mul4 le_rfl hB) (by ring) rfl))
  · exact H.valuation_div_two_le2 ((H.hBezout3 2 C).trans (valuation_mul_le_mul4 le_rfl h2C))
  · exact H.valuation_div_two_le2 ((valuation_mul_le_mul4 (le_refl (w C)) H.valuation_delta_two_sub_two_le).trans
      (valuation_le_of_eq2 (valuation_mul_le_mul4 le_rfl h2C) (by ring) rfl))

end
end quadratic_lift_estimates
namespace quadratic_lift_estimates
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem ApproximateDerivationAtTwo.two_mul_of_sq_le_sq (H : ApproximateDerivationAtTwo w δ) {x r : F} (h :
    w (x ^ 2) ≤ w (r ^ 2)) : HasSquareBound w r (2 * x) := by
  have := valuation_mul_le_mul4 (le_refl (w 2)) (H.valuation_two_mul_le2 h)
  unfold HasSquareBound; exact valuation_le_of_eq2 this (by ring) rfl

theorem block_of_sq_le {x r : F} (h : w (x ^ 2) ≤ w (2 * r ^ 2)) : HasSquareBound w r x := h

theorem ApproximateDerivationAtTwo.scaled_mul_error_block (H : ApproximateDerivationAtTwo w δ) {k x y r :
    F} (h : w ((k * x * y) ^ 2) ≤ w (r ^ 2)) :
    HasSquareBound w r (k * (δ (x * y) - x * δ y - y * δ x)) := by
  have h1 := val_sq_le_of_val_le (valuation_mul_le_mul4 (le_refl (w k)) (H.hBezout3 x y))
  have h2 := H.two_mul_of_sq_le_sq h
  unfold HasSquareBound at *; exact h1.trans (valuation_le_of_eq2 h2 (by ring) rfl)

theorem ApproximateDerivationAtTwo.scaled_half_mul_error_block (H : ApproximateDerivationAtTwo w δ) {k x y r :
    F} (h : w ((k * x * y) ^ 2) ≤ w (2 * r ^ 2)) :
    HasSquareBound w r (k * (δ (x * y) - x * δ y - y * δ x) / 2) := by
  have h1 := valuation_mul_le_mul4 (le_refl (w k)) (H.hBezout3 x y)
  have h2 := val_sq_le_of_val_le (H.valuation_div_two_le2 (valuation_le_of_eq2 h1 rfl (show k * (2 * (x * y)) = 2 * (k * x * y) by ring)))
  unfold HasSquareBound; exact h2.trans h

theorem ApproximateDerivationAtTwo.scaled_half_sq_error_block (H : ApproximateDerivationAtTwo w δ) {k x r :
    F} (h : w ((k * x ^ 2) ^ 2) ≤ w (2 * r ^ 2)) :
    HasSquareBound w r (k * (δ (x ^ 2) - 2 * x * δ x) / 2) := by
  have h1 := valuation_mul_le_mul4 (le_refl (w k)) (H.sq_error_le_two_mul x)
  have h2 := val_sq_le_of_val_le (H.valuation_div_two_le2 (valuation_le_of_eq2 h1 rfl (show k * (2 * x ^ 2) = 2 * (k * x ^ 2) by ring)))
  unfold HasSquareBound; exact h2.trans h

theorem ApproximateDerivationAtTwo.scaled_half_two_error_block (H : ApproximateDerivationAtTwo w δ) {k r :
    F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    HasSquareBound w r (k * (δ 2 - 2) / 2) := by
  have h1 := valuation_mul_le_mul4 (le_refl (w k)) H.valuation_delta_two_sub_two_le
  have h2 := val_sq_le_of_val_le (H.valuation_div_two_le2 (valuation_le_of_eq2 h1 rfl (show k * (2 * 2) = 2 * (2 * k) by ring)))
  have h3 := H.two_mul_of_sq_le_sq h
  unfold HasSquareBound at *; exact h2.trans h3

theorem exists_max_valuation_of_two (x y : F) : ∃ s, w x ≤ w s ∧ w y ≤ w s ∧ (s = x ∨ s = y) := by
  rcases le_total (w x) (w y) with h | h
  · exact ⟨y, h, le_rfl, Or.inr rfl⟩
  · exact ⟨x, le_rfl, h, Or.inl rfl⟩

theorem ApproximateDerivationAtTwo.scaled_add_error_block (H : ApproximateDerivationAtTwo w δ) {k x y r :
    F} (hx : w ((k * x) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : HasSquareBound w r (k * (δ (x + y) - δ x - δ y)) := by
  obtain ⟨s, hxs, hBoundE2, hs⟩ := exists_max_valuation_of_two (w := w) x y
  have h1 := val_sq_le_of_val_le (valuation_mul_le_mul4 (le_refl (w k)) (H.valuation_add_defect_le_two_mul hxs hBoundE2))
  have hEqOn : w ((k * s) ^ 2) ≤ w (r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  have h2 := H.two_mul_of_sq_le_sq hEqOn
  unfold HasSquareBound at *; exact h1.trans (valuation_le_of_eq2 h2 (by ring) rfl)

theorem ApproximateDerivationAtTwo.scaled_half_add_error_block (H : ApproximateDerivationAtTwo w δ) {k x y r :
    F} (hx : w ((k * x) ^ 2) ≤ w (2 * r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (2 * r ^ 2)) : HasSquareBound w r (k * (δ (x + y) - δ x - δ y) / 2) := by
  obtain ⟨s, hxs, hBoundE2, hs⟩ := exists_max_valuation_of_two (w := w) x y
  have h1 := valuation_mul_le_mul4 (le_refl (w k)) (H.valuation_add_defect_le_two_mul hxs hBoundE2)
  have h2 := val_sq_le_of_val_le (H.valuation_div_two_le2 (valuation_le_of_eq2 h1 rfl (show k * (2 * s) = 2 * (k * s) by ring)))
  have hEqOn : w ((k * s) ^ 2) ≤ w (2 * r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  unfold HasSquareBound; exact h2.trans hEqOn

theorem HasSquareBound.le (H : ApproximateDerivationAtTwo w δ) {r x : F} (h : HasSquareBound w r x) : w x ≤ w r :=
  valuation_le_of_sq_le_sq (h.trans (H.valuation_two_mul_le2 le_rfl))

end
end quadratic_lift_estimates
namespace quadratic_lift_estimates
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem ApproximateDerivationAtTwo.drop (H : ApproximateDerivationAtTwo w δ) {x y : F} (h : w x ≤ w (2 * y)) : w x ≤ w y :=
  h.trans (H.valuation_two_mul_le2 le_rfl)

theorem ApproximateDerivationAtTwo.square_terms_le_of_odd_order (H : ApproximateDerivationAtTwo w δ) (ht :
    Odd (secondaryOrder (w t))) {r A B α β D : F}
    (he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β))
    (hA : w (A ^ 2) ≤ w r) (hB : w (t * B ^ 2) ≤ w r) (hD : w D ≤ w r) :
    w (α ^ 2) ≤ w (2 * r) ∧ w (t * β ^ 2) ≤ w (2 * r) := by
  have ho := valuation_sq_add_mul_sq_of_odd_order ht α β
  have hα : w (α ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by rw [ho, map_pow]; exact le_max_left _ _
  have hβ : w (t * β ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by
    rw [ho, map_mul, map_pow]; exact le_max_right _ _
  suffices hS : w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) from ⟨hα.trans hS, hβ.trans hS⟩
  have key : ∀ u, w (u ^ 2) ≤ w (r * (α ^ 2 + t * β ^ 2)) →
      w (α ^ 2 + t * β ^ 2) ≤ w (2 * u) → w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) := by
    intro u hu h
    by_cases h0 : w (α ^ 2 + t * β ^ 2) = 0
    · rw [h0]; exact zero_le
    have h1 := (valuation_mul_le_mul4 h h).trans (valuation_le_of_eq2 (valuation_mul_le_mul4 (le_refl (w (2 * 2))) hu) (by ring)
      (show (2 : F) * 2 * (r * (α ^ 2 + t * β ^ 2)) = 2 * 2 * r * (α ^ 2 + t * β ^ 2) by ring))
    have hFirst : w (α ^ 2 + t * β ^ 2) * w (α ^ 2 + t * β ^ 2) ≤
        w (2 * 2 * r) * w (α ^ 2 + t * β ^ 2) := by
      rw [← map_mul, ← map_mul]; exact h1
    exact (le_of_mul_le_mul_right hFirst (zero_lt_iff.mpr h0)).trans
      (valuation_le_of_eq2 (H.valuation_two_mul_le2 (le_refl (w (2 * r)))) (by ring) rfl)
  have hle : w (α ^ 2 + t * β ^ 2) ≤
      max (max (w (2 * D)) (w (2 * (A * α)))) (w (2 * (t * B * β))) := by
    rw [he]; exact (Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl)
  rcases le_max_iff.mp hle with h | h
  · rcases le_max_iff.mp h with h' | h'
    · exact h'.trans (valuation_mul_le_mul4 le_rfl hD)
    · exact key (A * α) (valuation_le_of_eq2 (valuation_mul_le_mul4 hA hα) (by ring) rfl) h'
  · exact key (t * B * β) (valuation_le_of_eq2 (valuation_mul_le_mul4 hB hβ) (by ring) rfl) h

theorem ApproximateDerivationAtTwo.valuation_quadratic_lift_sub_le [CharZero F] (H : ApproximateDerivationAtTwo w δ)
    (ht : Odd (secondaryOrder (w t))) {r g A B C A' B' C' : F}
    (h1 : BoundedSquareDecomposition w t r g A B C) (h2 : BoundedSquareDecomposition w t r g A' B' C') :
    w (Q δ t g A' B' C' - Q δ t g A B C) ≤ w (2 * r ^ 2) := by
  obtain ⟨hg1, hA, hB, hC⟩ := h1
  have hBasicBound : BoundedSquareDecomposition w t r g A B C := ⟨hg1, hA, hB, hC⟩
  obtain ⟨hg2, hA', hB', hC'⟩ := h2
  obtain ⟨α, rfl⟩ : ∃ α, A' = A + α := ⟨A' - A, by ring⟩
  obtain ⟨β, rfl⟩ : ∃ β, B' = B + β := ⟨B' - B, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ D, C = C' + D := ⟨C - C', by ring⟩
  have hD : w D ≤ w r := by
    have e : D = (C' + D) - C' := by ring
    rw [e]; exact Valuation.map_sub_le w hC hC'
  have he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β) := by
    linear_combination hg1 - hg2
  obtain ⟨hα, hβ⟩ := H.square_terms_le_of_odd_order ht he hA hB hD
  have hNondegCoord3 : w ((A * α) ^ 2) ≤ w (r ^ 2) := H.drop (valuation_le_of_eq2 (valuation_mul_le_mul4 hA hα) (by ring) (by ring))
  have hSquareBound4 : w ((t * B * β) ^ 2) ≤ w (r ^ 2) := H.drop (valuation_le_of_eq2 (valuation_mul_le_mul4 hB hβ) (by ring) (by ring))
  have hα2 : w ((α ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (valuation_le_of_eq2 (val_sq_le_of_val_le hα) rfl (by ring))
  have hBetaLower : w ((t * β ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (valuation_le_of_eq2 (val_sq_le_of_val_le hβ) rfl (by ring))
  have hU : HasSquareBound w r (2 * (A * α) + α ^ 2) := (H.two_mul_of_sq_le_sq hNondegCoord3).add hα2
  have hW : HasSquareBound w r (t * (2 * (B * β) + β ^ 2)) :=
    ((H.two_mul_of_sq_le_sq hSquareBound4).add hBetaLower).congr (by ring)
  have hStepLe2 : w (2 * (A * α) + α ^ 2) ≤ w (2 * r) := valuation_add_le (valuation_mul_le_mul4 le_rfl
      (valuation_le_of_sq_le_sq hNondegCoord3)) hα
  have hAux6 : w (t * (2 * (B * β) + β ^ 2)) ≤ w (2 * r) :=
    valuation_le_of_eq2 (valuation_add_le (valuation_mul_le_mul4 le_rfl (valuation_le_of_sq_le_sq hSquareBound4)) hβ) (by ring) rfl
  have hδ : δ (2 * D) = δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) :=
    congrArg δ (by linear_combination -he)
  have hX : HasSquareBound w r (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    have e : X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D) =
        A * α + t * B * β +
        -(A + α) * (δ (A + α) - δ A - δ α) +
        -(t * (B + β)) * (δ (B + β) - δ B - δ β) +
        1 * (δ (C' + D) - δ C' - δ D) +
        -1 * (δ (2 * D) - 2 * δ D - D * δ 2) / 2 +
        -D * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) - δ (2 * (A * α) + α ^ 2) -
          δ (t * (2 * (B * β) + β ^ 2))) / 2 +
        1 * (δ (A * α) - A * δ α - α * δ A) +
        A * α * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α)) - 2 * δ (A * α) - A * α * δ 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2) - δ (2 * (A * α)) - δ (α ^ 2)) / 2 +
        1 * (δ (α ^ 2) - 2 * α * δ α) / 2 +
        1 * (δ (t * (2 * (B * β) + β ^ 2)) - t * δ (2 * (B * β) + β ^ 2) -
          (2 * (B * β) + β ^ 2) * δ t) / 2 +
        t * (δ (B * β) - B * δ β - β * δ B) +
        t * (B * β) * (δ 2 - 2) / 2 +
        t * (δ (2 * (B * β)) - 2 * δ (B * β) - B * β * δ 2) / 2 +
        t * (δ (2 * (B * β) + β ^ 2) - δ (2 * (B * β)) - δ (β ^ 2)) / 2 +
        t * (δ (β ^ 2) - 2 * β * δ β) / 2 := by
      unfold X; linear_combination (1 / 2 : F) * hδ
    rw [e]
    repeat' refine HasSquareBound.add ?_ ?_
    · exact block_of_sq_le (valuation_le_of_eq2 (valuation_mul_le_mul4 hA hα) (by ring) (by ring))
    · exact block_of_sq_le (valuation_le_of_eq2 (valuation_mul_le_mul4 hB hβ) (by ring) (by ring))
    · exact H.scaled_add_error_block (valuation_le_of_eq2 (valuation_mul_le_mul4 hA' hA) (by ring) (by ring))
        (H.drop (valuation_le_of_eq2 (valuation_mul_le_mul4 hA' hα) (by ring) (by ring)))
    · exact H.scaled_add_error_block (valuation_le_of_eq2 (valuation_mul_le_mul4 hB' hB) (by ring) (by ring))
        (H.drop (valuation_le_of_eq2 (valuation_mul_le_mul4 hB' hβ) (by ring) (by ring)))
    · exact H.scaled_add_error_block (valuation_le_of_eq2 (val_sq_le_of_val_le hC') (by ring) rfl)
        (valuation_le_of_eq2 (val_sq_le_of_val_le hD) (by ring) rfl)
    · exact H.scaled_half_mul_error_block (valuation_le_of_eq2 (H.two_mul_of_sq_le_sq (val_sq_le_of_val_le hD)) (by ring) rfl)
    · exact H.scaled_half_two_error_block (valuation_le_of_eq2 (val_sq_le_of_val_le hD) (by ring) rfl)
    · exact H.scaled_half_add_error_block (valuation_le_of_eq2 hU (by ring) rfl) (valuation_le_of_eq2 hW (by ring) rfl)
    · exact H.scaled_mul_error_block (valuation_le_of_eq2 hNondegCoord3 (by ring) rfl)
    · exact H.scaled_half_two_error_block hNondegCoord3
    · exact H.scaled_half_mul_error_block (valuation_le_of_eq2 (H.two_mul_of_sq_le_sq hNondegCoord3) (by ring) rfl)
    · exact H.scaled_half_add_error_block (valuation_le_of_eq2 (H.two_mul_of_sq_le_sq hNondegCoord3) (by ring) rfl)
        (valuation_le_of_eq2 hα2 (by ring) rfl)
    · exact H.scaled_half_sq_error_block (valuation_le_of_eq2 hα2 (by ring) rfl)
    · exact H.scaled_half_mul_error_block (valuation_le_of_eq2 hW (by ring) rfl)
    · exact H.scaled_mul_error_block (valuation_le_of_eq2 hSquareBound4 (by ring) rfl)
    · exact H.scaled_half_two_error_block (valuation_le_of_eq2 hSquareBound4 (by ring) rfl)
    · exact H.scaled_half_mul_error_block (valuation_le_of_eq2 (H.two_mul_of_sq_le_sq hSquareBound4) (by ring) rfl)
    · exact H.scaled_half_add_error_block (valuation_le_of_eq2 (H.two_mul_of_sq_le_sq hSquareBound4) (by ring) rfl)
        (valuation_le_of_eq2 hBetaLower (by ring) rfl)
    · exact H.scaled_half_sq_error_block (valuation_le_of_eq2 hBetaLower (by ring) rfl)
  have hX1 := H.valuation_x_le_of_decomposition hBasicBound
  have e : Q δ t g (A + α) (B + β) C' - Q δ t g A B (C' + D) =
      A ^ 2 * (t * (2 * (B * β) + β ^ 2)) + (2 * (A * α) + α ^ 2) * (t * B ^ 2) +
      (2 * (A * α) + α ^ 2) * (t * (2 * (B * β) + β ^ 2)) +
      (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) ^ 2 +
      2 * X δ t g A B (C' + D) * (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    unfold Q; ring
  rw [e]
  refine valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le ?_ ?_) ?_) hX) ?_
  · exact valuation_le_of_eq2 (valuation_mul_le_mul4 hA hAux6) rfl (by ring)
  · exact valuation_le_of_eq2 (valuation_mul_le_mul4 hStepLe2 hB) rfl (by ring)
  · exact H.drop (valuation_le_of_eq2 (valuation_mul_le_mul4 hStepLe2 hAux6) rfl (by ring))
  · exact valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (le_refl (w 2)) hX1) (HasSquareBound.le H hX)) rfl (by ring)

end
end quadratic_lift_estimates
namespace quadratic_lift_estimates
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem BoundedSquareDecomposition.mono {s r g A B C : F} (h : BoundedSquareDecomposition w t s g A B C) (hs :
    w s ≤ w r) : BoundedSquareDecomposition w t r g A B C :=
  ⟨h.1, h.2.1.trans hs, h.2.2.1.trans hs, h.2.2.2.trans hs⟩

theorem ApproximateDerivationAtTwo.scaled_sub_add_error_block (H : ApproximateDerivationAtTwo w δ) {k x y r :
    F} (hx : w ((k * (x - y)) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : HasSquareBound w r (k * (δ x - δ (x - y) - δ y)) := by
  have := H.scaled_add_error_block hx hy; rwa [sub_add_cancel] at this

theorem ApproximateDerivationAtTwo.bounded_decomposition_add (H : ApproximateDerivationAtTwo w δ) {r g h a b c a' b' c' :
    F} (hg : BoundedSquareDecomposition w t r g a b c)
    (hh : BoundedSquareDecomposition w t r h a' b' c') :
    BoundedSquareDecomposition w t r (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) := by
  obtain ⟨rfl, ha, hb, hc⟩ := hg
  obtain ⟨rfl, ha', hb', hc'⟩ := hh
  have haLe : w (a * a') ≤ w r := valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 ha ha') (by ring) (by ring))
  have hbSq : w (t * (b * b')) ≤ w r := valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 hb hb') (by ring) (by ring))
  refine ⟨by ring, ?_, ?_, ?_⟩
  · exact valuation_le_of_eq2 (valuation_add_le (valuation_add_le ha ha') (H.valuation_two_mul_le2 haLe)) (by ring) rfl
  · exact valuation_le_of_eq2 (valuation_add_le (valuation_add_le hb hb') (H.valuation_two_mul_le2 hbSq)) (by ring) rfl
  · exact Valuation.map_sub_le w (valuation_add_le hc hc') (valuation_add_le haLe hbSq)

theorem ApproximateDerivationAtTwo.quadratic_add_error_bound [CharZero F] (H : ApproximateDerivationAtTwo w δ)
    {r g h a b c a' b' c' : F} (hg : BoundedSquareDecomposition w t r g a b c)
    (hh : BoundedSquareDecomposition w t r h a' b' c') (hgr : w g ≤ w r) (hhBound2 : w h ≤ w r) :
    w (Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c -
      Q δ t h a' b' c' - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w (2 * r ^ 2) := by
  have hs := H.bounded_decomposition_add hg hh
  have hNondegenerate5 := H.valuation_x_le_of_decomposition hg
  have hCAgreement := H.valuation_x_le_of_decomposition hh
  have hE : w ((δ (g + h) - δ g - δ h) / 2) ≤ w r := H.valuation_div_two_le2 (H.valuation_add_defect_le_two_mul hgr hhBound2)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  have hCs := hs.2.2.2
  have hAs := hs.2.1
  have hBs := hs.2.2.1
  have haLe : w (a * a') ≤ w r := valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 ha ha') (by ring) (by ring))
  have hbSq : w (t * (b * b')) ≤ w r := valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 hb hb') (by ring) (by ring))
  have hP : w (a * a' + t * (b * b')) ≤ w r := valuation_add_le haLe hbSq
  set HasBoundedAlgCoords := X δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b')))
  set auxX := X δ t g a b c
  set weightedPointHeight := X δ t h a' b' c'
  have hDataZ : HasSquareBound w r (HasBoundedAlgCoords - (auxX + weightedPointHeight + ((δ (g + h) - δ g -
      δ h) / 2) + (a * a' + t * (b * b')))) := by
    have e : HasBoundedAlgCoords - (auxX + weightedPointHeight + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) =
        -(a + a') * (δ (a + a') - δ a - δ a') +
        -(t * (b + b')) * (δ (b + b') - δ b - δ b') +
        -1 * (δ (c + c') - δ c - δ c') +
        1 * (δ (c + c') - δ (c + c' - (a * a' + t * (b * b'))) - δ (a * a' + t * (b * b'))) +
        1 * (δ (a * a' + t * (b * b')) - δ (a * a') - δ (t * (b * b'))) +
        1 * (δ (a * a') - a * δ a' - a' * δ a) +
        t * (δ (b * b') - b * δ b' - b' * δ b) +
        1 * (δ (t * (b * b')) - t * δ (b * b') - b * b' * δ t) := by
      simp only [HasBoundedAlgCoords, auxX, weightedPointHeight, X]; ring
    rw [e]
    repeat' refine HasSquareBound.add ?_ ?_
    · exact H.scaled_add_error_block (valuation_le_of_eq2 (valuation_mul_le_mul4 hAs ha) (by ring) (by ring))
        (valuation_le_of_eq2 (valuation_mul_le_mul4 hAs ha') (by ring) (by ring))
    · exact H.scaled_add_error_block (valuation_le_of_eq2 (valuation_mul_le_mul4 hBs hb) (by ring) (by ring))
        (valuation_le_of_eq2 (valuation_mul_le_mul4 hBs hb') (by ring) (by ring))
    · exact H.scaled_add_error_block (valuation_le_of_eq2 (val_sq_le_of_val_le hc) (by ring) rfl)
        (valuation_le_of_eq2 (val_sq_le_of_val_le hc') (by ring) rfl)
    · exact H.scaled_sub_add_error_block (valuation_le_of_eq2 (val_sq_le_of_val_le hCs) (by ring) rfl)
        (valuation_le_of_eq2 (val_sq_le_of_val_le hP) (by ring) rfl)
    · exact H.scaled_add_error_block (valuation_le_of_eq2 (val_sq_le_of_val_le haLe) (by ring) rfl)
        (valuation_le_of_eq2 (val_sq_le_of_val_le hbSq) (by ring) rfl)
    · exact H.scaled_mul_error_block (valuation_le_of_eq2 (val_sq_le_of_val_le haLe) (by ring) rfl)
    · exact H.scaled_mul_error_block (valuation_le_of_eq2 (val_sq_le_of_val_le hbSq) (by ring) rfl)
    · exact H.scaled_mul_error_block (valuation_le_of_eq2 (val_sq_le_of_val_le hbSq) (by ring) rfl)
  have hY : w (auxX + weightedPointHeight + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) ≤ w r := valuation_add_le
      (valuation_add_le (valuation_add_le hNondegenerate5 hCAgreement) hE) hP
  have hOneLeZ := HasSquareBound.le H hDataZ
  have e0 : Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c - Q δ
      t h a' b' c' -
      g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = ((a + a') ^ 2 * t * (b + b') ^ 2 + HasBoundedAlgCoords ^ 2) - (a ^
          2 * t * b ^ 2 + auxX ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + weightedPointHeight ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 := rfl
  have e : ((a + a') ^ 2 * t * (b + b') ^ 2 + HasBoundedAlgCoords ^ 2) - (a ^ 2 * t * b ^ 2 + auxX ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + weightedPointHeight ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 =
          (HasBoundedAlgCoords - (auxX + weightedPointHeight +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) ^ 2 +
      2 * ((auxX + weightedPointHeight + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) *
          (HasBoundedAlgCoords - (auxX + weightedPointHeight +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))))) +
      2 * (auxX * weightedPointHeight + auxX * ((δ (g + h) - δ g - δ h) / 2) + auxX * (a * a' + t * (b * b')) +
          weightedPointHeight * ((δ (g
          + h) - δ g - δ h) / 2) + weightedPointHeight * (a * a' + t * (b * b')) + ((δ (g + h) - δ g - δ h) / 2) * (a
          * a' + t * (b * b'))) +
      2 * (t * a ^ 2 * (b * b') + t * (a * a') * b ^ 2 + 3 * ((a * a') * (t * (b * b'))) +
        t * (a * a') * b' ^ 2 + t * a' ^ 2 * (b * b') - c * (a' ^ 2 + t * b' ^ 2) -
        c' * (a ^ 2 + t * b ^ 2) - 2 * (c * c')) := by
    linear_combination (-h) * hg' + (-(a ^ 2 + t * b ^ 2 + 2 * c)) * hh'
  rw [e0, e]
  have hrSq : ∀ {x y : F}, w x ≤ w r → w y ≤ w r → w (x * y) ≤ w (r ^ 2) :=
    fun hx hy => valuation_le_of_eq2 (valuation_mul_le_mul4 hx hy) rfl (by ring)
  have hQuadLe2 : w (a ^ 2 + t * b ^ 2) ≤ w r := valuation_add_le ha hb
  have hQuadPrimeLe : w (a' ^ 2 + t * b' ^ 2) ≤ w r := valuation_add_le ha' hb'
  refine valuation_add_le (valuation_add_le (valuation_add_le hDataZ ?_) ?_) ?_
  · exact valuation_mul_le_mul4 le_rfl (hrSq hY hOneLeZ)
  · refine valuation_mul_le_mul4 le_rfl ?_
    refine valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le ?_ ?_) ?_)
        ?_) ?_) ?_ <;> exact hrSq ‹_› ‹_›
  · refine valuation_mul_le_mul4 le_rfl ?_
    have hMixedASqLe : w (t * a ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha ha)
          (valuation_mul_le_mul4 hb hb')) (by ring) (by ring))
    have hMixedPrime : w (t * a' ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha' ha')
          (valuation_mul_le_mul4 hb hb')) (by ring) (by ring))
    have hMulBound23 : w (t * (a * a') * b ^ 2) ≤ w (r ^ 2) := valuation_le_of_eq2 (hrSq haLe hb) (by ring) rfl
    have hMixedProduct : w (t * (a * a') * b' ^ 2) ≤ w (r ^ 2) := valuation_le_of_eq2 (hrSq haLe hb') (by ring) rfl
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
      (valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le hMixedASqLe hMulBound23) ?_)
          hMixedProduct) hMixedPrime) (hrSq hc hQuadPrimeLe)) (hrSq hc' hQuadLe2)) ?_
    · have h3 : w (3 : F) ≤ w 1 := by
        rw [show (3 : F) = 2 + 1 by norm_num]; exact valuation_add_le H.valuation_two_le_valuation_one le_rfl
      exact valuation_le_of_eq2 (valuation_mul_le_mul4 h3 (hrSq haLe hbSq)) rfl (one_mul _)
    · exact H.valuation_two_mul_le2 (hrSq hc hc')

end
end quadratic_lift_estimates
namespace quadratic_lift_estimates
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem valuation_neg_le {x y : F} (h : w x ≤ w y) : w (-x) ≤ w y := by rwa [Valuation.map_neg]

theorem ApproximateDerivationAtTwo.scaled_sq_error_block (H : ApproximateDerivationAtTwo w δ) {k x r : F} (h :
    w ((k * x ^ 2) ^ 2) ≤ w (r ^ 2)) :
    HasSquareBound w r (k * (δ (x ^ 2) - 2 * x * δ x)) := by
  have h1 := val_sq_le_of_val_le (valuation_mul_le_mul4 (le_refl (w k)) (H.sq_error_le_two_mul x))
  have h2 := H.two_mul_of_sq_le_sq h
  unfold HasSquareBound at *; exact h1.trans (valuation_le_of_eq2 h2 (by ring) rfl)

theorem ApproximateDerivationAtTwo.scaled_two_error_block (H : ApproximateDerivationAtTwo w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    HasSquareBound w r (k * (δ 2 - 2)) := by
  have h1 := val_sq_le_of_val_le (valuation_mul_le_mul4 (le_refl (w k)) H.valuation_delta_two_sub_two_le)
  have h2 := H.two_mul_of_sq_le_sq h
  unfold HasSquareBound at *; exact h1.trans (valuation_le_of_eq2 (H.valuation_two_mul_le2 (H.valuation_two_mul_le2 h2)) (by ring) rfl)


theorem valuation_product_error_poly_le_sq {g h a b c a' b' c' : F} (ha : w (a ^ 2) ≤ w g) (hb : w (t * b ^ 2) ≤ w g)
    (hc : w c ≤ w g) (ha' : w (a' ^ 2) ≤ w h) (hb' : w (t * b' ^ 2) ≤ w h) (hc' : w c' ≤ w h) :
    w (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^ 2 *
        c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a ^ 2 *
        b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 *
        c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3 * b' + t
        ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^ 2 * c * a'
        ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2)
        := by
  have m0 : w (t * a ^ 3 * b * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha ha) ha)
        hb) ha') ha') ha') hb') (by ring) (by ring))
  have m1 : w (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha ha) ha)
        hb) ha') hb') hb') hb') (by ring) (by ring))
  have rho_inv_mul_rho : w (t * a ^ 2 * b ^ 2 * a' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha ha) hb)
        hb) ha') ha') hc') hc') (by ring) (by ring))
  have hBound2_2 : w (t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha ha) hb)
        hb) hb') hb') hc') hc') (by ring) (by ring))
  have hMul2 : w (t * a ^ 2 * b ^ 2 * c' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha ha) hb)
        hb) hc') hc') hc') hc') (by ring) (by ring))
  have hStep : w (t * a ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha ha) hc)
        hc) ha') ha') hb') hb') (by ring) (by ring))
  have hKeyAux : w (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha hb) hb)
        hb) ha') ha') ha') hb') (by ring) (by ring))
  have hMemPow : w (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha hb) hb)
        hb) ha') hb') hb') hb') (by ring) (by ring))
  have hSecondBound3 : w (t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hb hb) hc)
        hc) ha') ha') hb') hb') (by ring) (by ring))
  have hProductEstimate4 : w (t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc hc) hc)
        hc) ha') ha') hb') hb') (by ring) (by ring))
  exact valuation_le_of_eq2 (show w ((t * a ^ 3 * b * a' ^ 3 * b') + (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) + (-(t * a ^
      2 * b ^ 2 * a' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * a' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 *
      b' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) +
      (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) + (-(t * a ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * a ^ 2 * c * a'
      ^ 2 * b' ^ 2)) + (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') + (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) + (-(t
      ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2
      * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2 * a' ^ 2 * b' ^ 2))) ≤ w ((g * h) ^ 2) from
    (valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le
        (valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le
        (valuation_add_le (valuation_add_le (valuation_add_le m0 m1) (valuation_neg_le rho_inv_mul_rho))
            (valuation_neg_le rho_inv_mul_rho)) (valuation_neg_le hBound2_2)) (valuation_neg_le hBound2_2))
            (valuation_neg_le
        hMul2)) (valuation_neg_le hMul2)) (valuation_neg_le hStep)) (valuation_neg_le hStep)) hKeyAux) hMemPow)
            (valuation_neg_le hSecondBound3)) (valuation_neg_le hSecondBound3)) (valuation_neg_le hProductEstimate4))
        (valuation_neg_le hProductEstimate4))) (by ring) rfl

theorem ApproximateDerivationAtTwo.quadratic_mul_error_bound [CharZero F] (H : ApproximateDerivationAtTwo w δ)
    {g h a b c a' b' c' : F} (hg : BoundedSquareDecomposition w t g g a b c)
    (hh : BoundedSquareDecomposition w t h h a' b' c') :
    w (Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^ 2)))
        * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b *
        b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w (2 * (g * h) ^ 2) := by
  have hNondegenerate5 := H.valuation_x_le_of_decomposition hg
  have hCAgreement := H.valuation_x_le_of_decomposition hh
  have hE : w ((δ (g * h) - g * δ h - h * δ g) / 2) ≤ w (g * h) := H.valuation_div_two_le2 (H.hBezout3 g h)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  set HasBoundedAlgCoords := X δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b'))))
  set auxX := X δ t g a b c
  set weightedPointHeight := X δ t h a' b' c'
  set IsRelated := (δ (g * h) - g * δ h - h * δ g) / 2 with hEStep
  have hDataZ : HasSquareBound w (g * h) (HasBoundedAlgCoords - (g * weightedPointHeight + h * auxX + IsRelated)) := by
    have e : HasBoundedAlgCoords - (g * weightedPointHeight + h * auxX + IsRelated) =
        2 * (t * a * b * a' * b' + t * a * b * a' * b') +
        (-a * a' + t * b * b') * (δ (a * a') - a * δ a' - a' * δ a) +
        (t * a * a' - t ^ 2 * b * b') * (δ (b * b') - b * δ b' - b' * δ b) +
        (-a * a' - t * b * b') * (δ (t * (b * b')) - t * δ (b * b') - (b * b') * δ t) +
        (-a * a' - t * b * b') * (δ ((a * a') + (t * (b * b'))) - δ (a * a') - δ (t * (b * b'))) +
        (-t * a * b' - t * b * a') * (δ (a * b') - a * δ b' - b' * δ a) +
        (-t * a * b' - t * b * a') * (δ (b * a') - b * δ a' - a' * δ b) +
        (-t * a * b' - t * b * a') * (δ ((a * b') + (b * a')) - δ (a * b') - δ (b * a')) +
        (-c') * (δ (a ^ 2) - 2 * a * δ a) +
        (-t * c') * (δ (b ^ 2) - 2 * b * δ b) +
        (-c') * (δ (t * (b ^ 2)) - t * δ (b ^ 2) - (b ^ 2) * δ t) +
        (-c') * (δ ((a ^ 2) + (t * (b ^ 2))) - δ (a ^ 2) - δ (t * (b ^ 2))) +
        (-1) * (δ (((a ^ 2) + (t * (b ^ 2))) * c') - ((a ^ 2) + (t * (b ^ 2))) * δ c' - c' * δ ((a ^
            2) + (t * (b ^ 2)))) +
        (-c) * (δ (a' ^ 2) - 2 * a' * δ a') +
        (-t * c) * (δ (b' ^ 2) - 2 * b' * δ b') +
        (-c) * (δ (t * (b' ^ 2)) - t * δ (b' ^ 2) - (b' ^ 2) * δ t) +
        (-c) * (δ ((a' ^ 2) + (t * (b' ^ 2))) - δ (a' ^ 2) - δ (t * (b' ^ 2))) +
        (-1) * (δ (c * ((a' ^ 2) + (t * (b' ^ 2)))) - c * δ ((a' ^ 2) + (t * (b' ^ 2))) - ((a' ^ 2)
            + (t * (b' ^ 2))) * δ c) +
        (-1) * (δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ (((a ^
            2) + (t * (b ^ 2))) * c') - δ (c * ((a' ^ 2) + (t * (b' ^ 2))))) +
        (-1 - 1) * (δ (c * c') - c * δ c' - c' * δ c) +
        (t * a * b * a' * b' - c * c') * (δ 2 - 2) +
        (-1) * (δ (2 * (c * c')) - 2 * δ (c * c') - (c * c') * δ 2) +
        (-1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c
            * c'))) - δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ
            (2 * (c * c'))) +
        (b * b' + b * b') * (δ (t * (a * a')) - t * δ (a * a') - (a * a') * δ t) +
        (1 + 1) * (δ ((t * (a * a')) * (b * b')) - (t * (a * a')) * δ (b * b') - (b * b') * δ (t *
            (a * a'))) +
        (1) * (δ (2 * ((t * (a * a')) * (b * b'))) - 2 * δ ((t * (a * a')) * (b * b')) - ((t * (a *
            a')) * (b * b')) * δ 2) +
        (1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
            c'))) - δ ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2
            * (c * c'))) - (2 * ((t * (a * a')) * (b * b')))) - δ (2 * ((t * (a * a')) * (b * b'))))
            := by
      simp only [HasBoundedAlgCoords, auxX, weightedPointHeight, X, hEStep]; rw [hg', hh']; ring
    rw [e]
    repeat' refine HasSquareBound.add ?_ ?_
    · exact H.two_mul_of_sq_le_sq (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((t * a * b * a' * b') +
        (t * a * b * a' * b')) ≤ w (g * h)
        from (valuation_add_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha hb) ha')
        hb') (by ring) (by ring))) (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(a ^ 2 * a' ^ 2)) +
        (t * a * b * a' * b')) ≤ w (g * h)
        from (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq (x := a ^ 2 * a' ^ 2) (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha ha) ha')
        ha') (by ring) (by ring)))) (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((t * a * b * a' * b') +
        (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g
        * h) from (valuation_add_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha hb)
        ha') hb') (by ring) (by ring))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h)
        (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hb hb) hb') hb')
            (by ring) (by ring)))))) (by ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(t * a * b * a' *
        b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w
        (g * h) from (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        ha hb) ha') hb') (by ring) (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g
        * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hb hb) hb') hb')
            (by ring) (by ring)))))) (by ring) rfl))
    · exact H.scaled_add_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(a ^ 2 * a' ^ 2)) +
        (-(t * a * b * a' * b'))) ≤ w (g * h)
        from (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq (x := a ^ 2 * a' ^ 2) (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha ha) ha')
        ha') (by ring) (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl))
            (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(t
        * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g * h) from (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq
        (x := t * a * b * a' * b') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 ha hb) ha') hb') (by ring) (by
        ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t ^ 2 * b ^ 2 * b' ^ 2) (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hb hb)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(t * a ^ 2 * b' ^ 2)) +
        (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * a ^ 2 * b' ^ 2) (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha
        ha) hb') hb') (by ring) (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y := g * h)
        (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha hb) ha') hb')
            (by ring) (by ring)))))) (by ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(t * a * b * a' *
        b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g
        * h) from (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha
        hb) ha') hb') (by ring) (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * b ^ 2 * a' ^ 2) (y := g * h)
        (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hb hb) ha') ha')
            (by ring) (by ring)))))) (by ring) rfl))
    · exact H.scaled_add_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(t * a ^ 2 * b' ^ 2)) +
        (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * a ^ 2 * b' ^ 2) (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha
        ha) hb') hb') (by ring) (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y := g * h)
        (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha hb) ha') hb')
            (by ring) (by ring)))))) (by ring) rfl)) (val_sq_le_of_val_le (valuation_le_of_eq2 (show
        w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g * h) from (valuation_add_le (valuation_neg_le
        (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha hb) ha') hb') (by ring)
        (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * b ^ 2 * a' ^ 2) (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hb hb)
        ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.scaled_sq_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(a ^ 2 * c'))) ≤
        w (g * h) from (valuation_neg_le (valuation_le_of_sq_le_sq (x := a ^
        2 * c') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.scaled_sq_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(t * b ^ 2 * c'))) ≤
        w (g * h) from (valuation_neg_le (valuation_le_of_sq_le_sq (x :=
        t * b ^ 2 * c') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(t * b ^ 2 * c'))) ≤
        w (g * h) from (valuation_neg_le (valuation_le_of_sq_le_sq (x :=
        t * b ^ 2 * c') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.scaled_add_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(a ^ 2 * c'))) ≤
        w (g * h) from (valuation_neg_le (valuation_le_of_sq_le_sq (x := a ^
        2 * c') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl)) (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(t * b ^ 2 * c'))) ≤ w (g *
            h) from (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * b
        ^ 2 * c') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 hb hb) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(a ^ 2 * c')) +
        (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq (x := a ^ 2 * c') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            ha ha) hc') hc') (by
        ring) (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * b ^ 2 * c') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.scaled_sq_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(c * a' ^ 2))) ≤
        w (g * h) from (valuation_neg_le (valuation_le_of_sq_le_sq (x := c *
        a' ^ 2) (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.scaled_sq_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(t * c * b' ^ 2))) ≤
        w (g * h) from (valuation_neg_le (valuation_le_of_sq_le_sq (x :=
        t * c * b' ^ 2) (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(t * c * b' ^ 2))) ≤
        w (g * h) from (valuation_neg_le (valuation_le_of_sq_le_sq (x :=
        t * c * b' ^ 2) (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.scaled_add_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(c * a' ^ 2))) ≤
        w (g * h) from (valuation_neg_le (valuation_le_of_sq_le_sq (x := c *
        a' ^ 2) (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl)) (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(t * c * b' ^ 2))) ≤ w (g *
            h) from (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * c
        * b' ^ 2) (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 hc hc) hb') hb') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from
        (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq (x := c * a' ^ 2) (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            hc hc) ha') ha') (by
        ring) (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * c * b' ^ 2) (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc hc)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.scaled_add_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(a ^ 2 * c')) +
        (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq (x := a ^ 2 * c') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            ha ha) hc') hc') (by
        ring) (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * b ^ 2 * c') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl)) (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq (x := c * a' ^ 2) (y := g * h)
        (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc hc) ha') ha')
            (by ring) (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * c * b' ^
        2) (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 hc hc) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(c * c')) + (-(c *
        c'))) ≤ w (g * h) from (valuation_add_le (valuation_neg_le
        (valuation_le_of_sq_le_sq (x := c * c') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc hc) hc') hc') (by ring) (by ring))))
        (valuation_neg_le (valuation_le_of_sq_le_sq (x := c * c') (y := g * h) (valuation_le_of_eq2
            (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.scaled_two_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((t * a * b * a' * b') +
        (-(c * c'))) ≤ w (g * h) from
        (valuation_add_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            ha hb) ha') hb') (by
        ring) (by ring))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := c * c') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc hc) hc')
        hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(c * c')) + (-(c *
        c'))) ≤ w (g * h) from (valuation_add_le (valuation_neg_le
        (valuation_le_of_sq_le_sq (x := c * c') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc hc) hc') hc') (by ring) (by ring))))
        (valuation_neg_le (valuation_le_of_sq_le_sq (x := c * c') (y := g * h) (valuation_le_of_eq2
            (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.scaled_add_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(a ^ 2 * c')) +
        (-(t * b ^ 2 * c')) + (-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (valuation_add_le (valuation_add_le (valuation_add_le (valuation_neg_le
            (valuation_le_of_sq_le_sq (x := a ^ 2 *
        c') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 ha ha) hc') hc') (by ring) (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x
        := t * b ^ 2 * c') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 hb hb) hc') hc') (by ring) (by ring)))))
        (valuation_neg_le (valuation_le_of_sq_le_sq (x := c * a' ^ 2) (y := g * h) (valuation_le_of_eq2
            (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc hc) ha') ha') (by ring)
        (by ring))))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * c * b' ^ 2) (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc hc) hb')
        hb') (by ring) (by ring)))))) (by ring) rfl)) (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((-(c * c')) + (-(c *
        c'))) ≤ w (g * h) from (valuation_add_le (valuation_neg_le (valuation_le_of_sq_le_sq (x := c * c') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc
        hc) hc') hc') (by ring) (by ring)))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := c * c') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        (valuation_mul_le_mul4 hc hc) hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((t * a * b * a' * b') +
        (t * a * b * a' * b')) ≤ w (g * h)
        from (valuation_add_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha hb) ha')
        hb') (by ring) (by ring))) (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((t * a * b * a' * b') +
        (t * a * b * a' * b')) ≤ w (g * h)
        from (valuation_add_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha hb) ha')
        hb') (by ring) (by ring))) (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.scaled_mul_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((t * a * b * a' * b') +
        (t * a * b * a' * b')) ≤ w (g * h)
        from (valuation_add_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha hb) ha')
        hb') (by ring) (by ring))) (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.scaled_sub_add_error_block (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((a ^ 2 * c') +
        (-(t * a * b * a' * b')) + (-(t * a * b * a'
        * b')) + (t * b ^ 2 * c') + (c * a' ^ 2) + (t * c * b' ^ 2) + (c * c') + (c * c')) ≤ w (g *
        h) from (valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le (valuation_add_le
            (valuation_add_le (valuation_add_le (valuation_le_of_sq_le_sq (x := a ^ 2 * c') (y
        := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            ha ha) hc') hc') (by ring) (by ring))) (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * a
        * b * a' * b') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 ha hb) ha') hb') (by ring) (by ring)))))
        (valuation_neg_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            ha hb) ha') hb') (by
        ring) (by ring))))) (valuation_le_of_sq_le_sq (x := t * b ^ 2 * c') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hb hb) hc')
        hc') (by ring) (by ring)))) (valuation_le_of_sq_le_sq (x := c * a' ^ 2) (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4 hc hc)
        ha') ha') (by ring) (by ring)))) (valuation_le_of_sq_le_sq (x := t * c * b' ^ 2) (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        hc hc) hb') hb') (by ring) (by ring)))) (valuation_le_of_sq_le_sq (x := c * c') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        hc hc) hc') hc') (by ring) (by ring)))) (valuation_le_of_sq_le_sq (x := c * c') (y :=
            g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (valuation_mul_le_mul4
        hc hc) hc') hc') (by ring) (by ring))))) (by ring) rfl)) (val_sq_le_of_val_le (valuation_le_of_eq2 (show w ((t * a * b *
        a' * b') + (t * a * b * a' * b')) ≤ w (g * h) from (valuation_add_le (valuation_le_of_sq_le_sq (x := t * a * b * a' * b')
        (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 ha hb) ha') hb') (by ring) (by ring))) (valuation_le_of_sq_le_sq (x := t * a * b
        * a' * b') (y := g * h) (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4
            (valuation_mul_le_mul4 ha hb) ha') hb') (by ring) (by ring))))) (by ring)
        rfl))
  have hY : w (g * weightedPointHeight + h * auxX + IsRelated) ≤ w (g * h) :=
    valuation_add_le (valuation_add_le (valuation_mul_le_mul4 le_rfl hCAgreement) (valuation_le_of_eq2
        (valuation_mul_le_mul4 (le_refl (w h)) hNondegenerate5) rfl (by ring))) hE
  have hOneLeZ := HasSquareBound.le H hDataZ
  have e0 : Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      IsRelated ^ 2 = (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + HasBoundedAlgCoords ^ 2) - g ^ 2 *
          (a' ^ 2 * t * b' ^ 2 + weightedPointHeight ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + auxX ^ 2) - IsRelated ^ 2 := rfl
  have e : (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + HasBoundedAlgCoords ^ 2) - g ^ 2 * (a'
      ^ 2 * t * b' ^ 2 + weightedPointHeight ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + auxX ^ 2) - IsRelated ^ 2 = (HasBoundedAlgCoords - (g * weightedPointHeight +
          h * auxX + IsRelated)) ^ 2 +
      2 * ((g * weightedPointHeight + h * auxX + IsRelated) * (HasBoundedAlgCoords - (g * weightedPointHeight +
          h * auxX + IsRelated))) + 2 * (g * weightedPointHeight * (h * auxX) + g * weightedPointHeight
          * IsRelated + h * auxX * IsRelated) +
      2 * (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^
          2 * c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a
          ^ 2 * b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t *
          a ^ 2 * c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3
          * b' + t ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^
          2 * c * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) := by
    linear_combination (-(g + (a ^ 2 + t * b ^ 2 + 2 * c)) * (a' ^ 2 * t * b' ^ 2)) * hg' +
      (-(h + (a' ^ 2 + t * b' ^ 2 + 2 * c')) * (a ^ 2 * t * b ^ 2)) * hh'
  rw [e0, e]
  refine valuation_add_le (valuation_add_le (valuation_add_le hDataZ ?_) ?_) ?_
  · exact valuation_mul_le_mul4 le_rfl (valuation_le_of_eq2 (valuation_mul_le_mul4 hY hOneLeZ) rfl (by ring))
  · refine valuation_mul_le_mul4 le_rfl (valuation_add_le (valuation_add_le ?_ ?_) ?_)
    · exact valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (le_refl (w g)) hCAgreement)
        (valuation_mul_le_mul4 (le_refl (w h)) hNondegenerate5)) rfl (by ring)
    · exact valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (le_refl (w g)) hCAgreement) hE) rfl (by ring)
    · exact valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 (le_refl (w h)) hNondegenerate5) hE) rfl (by ring)
  · exact valuation_mul_le_mul4 le_rfl (valuation_product_error_poly_le_sq ha hb hc ha' hb' hc')

end
end quadratic_lift_estimates
namespace quadratic_lift_estimates
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem ApproximateDerivationAtTwo.bounded_decomposition_mul (H : ApproximateDerivationAtTwo w δ) {g h a b c a' b' c' :
    F} (hg : BoundedSquareDecomposition w t g g a b c)
    (hh : BoundedSquareDecomposition w t h h a' b' c') : BoundedSquareDecomposition w t (g * h) (g * h) ((a *
        a') + (t * (b * b'))) ((a * b') + (b
        * a')) ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
        c'))) - (2 * ((t * (a * a')) * (b * b')))) := by
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  refine ⟨by rw [hg', hh']; ring, ?_, ?_, ?_⟩
  · obtain ⟨s, h1, h2, hs⟩ := exists_max_valuation_of_two (w := w) (a * a') (t * (b * b'))
    refine (val_sq_le_of_val_le (valuation_add_le h1 h2)).trans ?_
    rcases hs with rfl | rfl
    · exact valuation_le_of_eq2 (valuation_mul_le_mul4 ha ha') (by ring) rfl
    · exact valuation_le_of_eq2 (valuation_mul_le_mul4 hb hb') (by ring) rfl
  · obtain ⟨s, h1, h2, hs⟩ := exists_max_valuation_of_two (w := w) (a * b') (b * a')
    refine (valuation_mul_le_mul4 (le_refl (w t)) (val_sq_le_of_val_le (valuation_add_le h1 h2))).trans ?_
    rcases hs with rfl | rfl
    · exact valuation_le_of_eq2 (valuation_mul_le_mul4 ha hb') (by ring) rfl
    · exact valuation_le_of_eq2 (valuation_mul_le_mul4 hb ha') (by ring) (by ring)
  · have hK : w ((t * (a * a')) * (b * b')) ≤ w (g * h) :=
      valuation_le_of_sq_le_sq (valuation_le_of_eq2 (valuation_mul_le_mul4 (valuation_mul_le_mul4 ha ha')
          (valuation_mul_le_mul4 hb hb')) (by ring) (by ring))
    exact Valuation.map_sub_le w (valuation_add_le (valuation_add_le (valuation_mul_le_mul4 (valuation_add_le ha hb) hc')
      (valuation_le_of_eq2 (valuation_mul_le_mul4 hc (valuation_add_le ha' hb')) rfl rfl)) (H.valuation_two_mul_le2
          (valuation_mul_le_mul4 hc hc'))) (H.valuation_two_mul_le2 hK)

end
end quadratic_lift_estimates

theorem quadratic_lift_estimates : QuadraticCorrectionBoundsOfLift := by
  intro K F _ _ _ _ _ w δ t A B C hw hap hodd hDecomp hParts
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have H : quadratic_lift_estimates.ApproximateDerivationAtTwo w δ :=
    { two := two_ne_zero
      small := hw
      add := fun x y => by have := hap.add x y; rwa [h2] at this
      mul := fun x y => by have := hap.mul x y; rwa [h2] at this
      prime := by have := hap.prime; rwa [h2] at this }
  have hd : ∀ g, quadratic_lift_estimates.BoundedSquareDecomposition w t g g (A g) (B g) (C g) :=
    fun g => ⟨hDecomp g, (hParts g).1, (hParts g).2.1, (hParts g).2.2⟩
  refine ⟨fun g => ?_, fun g h => ?_, fun g h => ?_⟩
  · rw [← map_pow]
    exact quadratic_lift_estimates.valuation_add_le (quadratic_lift_estimates.valuation_le_of_eq2
        (quadratic_lift_estimates.valuation_mul_le_mul4 (hd g).2.1 (hd g).2.2.1)
      (by ring) (by ring)) (quadratic_lift_estimates.val_sq_le_of_val_le (H.valuation_x_le_of_decomposition (hd g)))
  · obtain ⟨r, hgr, hhBound2, hr⟩ := quadratic_lift_estimates.exists_max_valuation_of_two (w := w) g h
    have hs := H.bounded_decomposition_add ((hd g).mono hgr) ((hd h).mono hhBound2)
    have e1 := H.valuation_quadratic_lift_sub_le hodd hs ((hd (g + h)).mono (quadratic_lift_estimates.valuation_add_le hgr hhBound2))
    have e2 := H.quadratic_add_error_bound ((hd g).mono hgr) ((hd h).mono hhBound2) hgr hhBound2
    have hle : w (2 * r ^ 2) ≤ w 2 * max (w g) (w h) ^ 2 := by
      rw [map_mul, map_pow]
      rcases hr with rfl | rfl
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2))
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2))
    refine le_trans ?_ hle
    refine quadratic_lift_estimates.valuation_le_of_eq2 (quadratic_lift_estimates.valuation_add_le e1 e2) ?_ rfl
    simp only [lift, quadratic_lift_estimates.Q, quadratic_lift_estimates.X]; ring
  · have e1 := H.valuation_quadratic_lift_sub_le hodd (H.bounded_decomposition_mul (hd g) (hd h)) (hd (g * h))
    have e2 := H.quadratic_mul_error_bound (hd g) (hd h)
    have hle : w (2 * (g * h) ^ 2) = w 2 * (w g * w h) ^ 2 := by
      rw [map_mul, map_pow, map_mul]
    rw [← hle]
    refine quadratic_lift_estimates.valuation_le_of_eq2 (quadratic_lift_estimates.valuation_add_le e1 e2) ?_ rfl
    simp only [lift, quadratic_lift_estimates.Q, quadratic_lift_estimates.X]; ring

end ArithmeticCore.DiophantineExamples
