/- Reading edition
Uses approximate addition and product rules to bound errors in the triple form under
multiplication, evaluation at minus one, diagonal evaluation and translation by one.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace quadratic_symbol_bounds

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F)

theorem valuation_le_of_eq {x y : F} {A : Γ} (e : x = y) (h : w y ≤ A) : w x ≤ A := e ▸ h

theorem valuation_mul_le_mul2 {x y : F} {A B : Γ} (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem val_mul_div_two_le_two {x y : F} (h2 : (2 : F) ≠ 0) (hx : w x ≤ w 2) (hy : w y ≤ w 2) :
    w (x * y / 2) ≤ w 2 := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h2), map_mul]
  exact mul_le_mul' hx hy

theorem valuation_q_div_sq_le_one (hF : QuadraticCorrectionBounds w δ q) {h : F} (hh : h ≠ 0) : w (q h / h ^ 2) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 hh)), map_pow]
  exact hF.bound h

theorem val_delta_one_le_two (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b)) :
    w (δ 1) ≤ w 2 := by
  have := hmul 1 1
  simp only [mul_one, one_mul, map_one] at this
  exact valuation_le_of_eq w (by ring) ((Valuation.map_neg w _).trans_le this)

theorem quadratic_mul_error_at_one (hF : QuadraticCorrectionBounds w δ q) : w (q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) ≤ w 2 := by
  have := hF.mul 1 1
  simp only [mul_one, one_mul, one_pow, map_one] at this
  exact this

theorem tripleForm_mul_left_sub_le (h2 : (2 : F) ≠ 0)
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : QuadraticCorrectionBounds w δ q) {g h g' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hg' : g' ≠ 0) :
    w (quadraticSymbol D δ q (g * g') h - quadraticSymbol D δ q g h - quadraticSymbol D δ q g' h) ≤
      w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 := by
  set S := max (size D w δ g h) (size D w δ g' h) with hS
  have hs1 : max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h))) ≤ S := le_max_left _ _
  have hSqrtLe4 : max (w (halfSymbol D δ g' h)) (max (w (logDeriv2 D g')) (w (logDeriv2 D h))) ≤ S := le_max_right _ _
  have hIndexJ : w (halfSymbol D δ g h) ≤ S := (le_max_left _ _).trans hs1
  have hJ' : w (halfSymbol D δ g' h) ≤ S := (le_max_left _ _).trans hSqrtLe4
  have ha : w (logDeriv2 D g) ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hs1
  have ha' : w (logDeriv2 D g') ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hSqrtLe4
  have hb : w (logDeriv2 D h) ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hs1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (δ (g * g') - g * δ g' - g' * δ g) / (g * g') := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (q (g * g') - g ^ 2 * q g' - g' ^ 2 * q g -
      ((δ (g * g') - g * δ g' - g' * δ g) / 2) ^ 2) / (g * g') ^ 2 := ⟨_, rfl⟩
  have key : quadraticSymbol D δ q (g * g') h - quadraticSymbol D δ q g h - quadraticSymbol D δ q g' h =
      2 * (halfSymbol D δ g h * halfSymbol D δ g' h) + ε * ε / 2 * (logDeriv2 D h * logDeriv2 D h) +
      ε * ((halfSymbol D δ g h + halfSymbol D δ g' h) * logDeriv2 D h) + R * (logDeriv2 D h * logDeriv2 D h) +
      2 * (q h / h ^ 2 * (logDeriv2 D g * logDeriv2 D g')) := by
    subst hε hR
    simp only [quadraticSymbol, halfSymbol, symbol, logDeriv2, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  have hLeOne : w ε ≤ w 2 := by
    rw [hε, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hg hg')), map_mul]
    exact hmul g g'
  have hR1 : w R ≤ w 2 := by
    rw [hR, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 (mul_ne_zero hg hg'))),
      map_pow, map_mul]
    exact hF.mul g g'
  rw [key, sq S]
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
  · exact valuation_mul_le_mul2 w le_rfl (valuation_mul_le_mul2 w hIndexJ hJ')
  · exact valuation_mul_le_mul2 w (val_mul_div_two_le_two w h2 hLeOne hLeOne) (valuation_mul_le_mul2 w hb hb)
  · exact valuation_mul_le_mul2 w hLeOne (valuation_mul_le_mul2 w (w.map_add_le hIndexJ hJ') hb)
  · exact valuation_mul_le_mul2 w hR1 (valuation_mul_le_mul2 w hb hb)
  · simpa only [one_mul] using valuation_mul_le_mul2 w le_rfl (valuation_mul_le_mul2 w
      (valuation_q_div_sq_le_one w δ q hF hh) (valuation_mul_le_mul2 w ha ha'))

theorem triple_form_neg_one_error (h2 : (2 : F) ≠ 0)
    (hAdd2 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : QuadraticCorrectionBounds w δ q) {h : F} (hh : h ≠ 0) :
    w (quadraticSymbol D δ q (-1) h - logDeriv2 D h ^ 2) ≤ w 2 * w (logDeriv2 D h) ^ 2 := by
  have hdNonneg : δ 0 = 0 := by
    have := hAdd2 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at this
    have h0 := (Valuation.zero_iff w).1 (le_antisymm this zero_le)
    linear_combination -h0
  have hqPos2 : q 0 = 0 := by
    have := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have hBasicBound := val_delta_one_le_two w δ hmul
  have hdm : w (δ (-1)) ≤ w 2 := by
    have := hAdd2 1 (-1)
    simp only [add_neg_cancel, hdNonneg, Valuation.map_neg, map_one, max_self, mul_one] at this
    exact valuation_le_of_eq w (by ring : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1)
      (w.map_sub_le ((Valuation.map_neg w _).trans_le this) hBasicBound)
  have hA1 := hF.add 1 (-1)
  simp only [add_neg_cancel, hdNonneg, hqPos2, Valuation.map_neg, map_one, max_self, one_pow, mul_one,
    one_mul] at hA1
  have hE : w ((δ (-1) / 2) ^ 2 + q (-1) - 1) ≤ w 2 :=
    valuation_le_of_eq w (by field_simp; ring : (δ (-1) / 2) ^ 2 + q (-1) - 1 =
      -(0 - q 1    - q (-1) - -1 - ((0 - δ 1 - δ (-1)) / 2) ^ 2) +
        (q 1 -     q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) - δ 1 * δ (-1) / 2)
      (w.map_sub_le (w.map_add_le ((Valuation.map_neg w _).trans_le hA1) (quadratic_mul_error_at_one w δ q hF))
        (val_mul_div_two_le_two w h2 hBasicBound hdm))
  have key : quadraticSymbol D δ q (-1) h - logDeriv2 D h ^ 2 =
      ((δ (-1) / 2) ^ 2 + q (-1) - 1) * logDeriv2 D h ^ 2 := by
    simp only [quadraticSymbol, halfSymbol, symbol, logDeriv2, map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    ring
  rw [key, map_mul, map_pow]
  exact mul_le_mul' hE le_rfl

theorem triple_form_diagonal_error (hF : QuadraticCorrectionBounds w δ q) {h : F} (hh : h ≠ 0) :
    w (quadraticSymbol D δ q h h - logDeriv2 D h ^ 2) ≤ w 2 * w (logDeriv2 D h) ^ 2 := by
  have key : quadraticSymbol D δ q h h - logDeriv2 D h ^ 2 = 2 * (q h / h ^ 2) * logDeriv2 D h ^ 2 := by
    simp only [quadraticSymbol, halfSymbol, symbol, logDeriv2]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_pow]
  exact mul_le_mul' (mul_le_of_le_one_right' (valuation_q_div_sq_le_one w δ q hF hh)) le_rfl

theorem triple_form_one_add_error (h2 : (2 : F) ≠ 0)
    (hAdd2 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : QuadraticCorrectionBounds w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (hLower : w h ≤ 1)
    (hH : w (1 + h) = 1) :
    w ((1 + h) ^ 2 * quadraticSymbol D δ q g (1 + h) - h ^ 2 * quadraticSymbol D δ q g h -
      h * logDeriv2 D g * (logDeriv2 D h - logDeriv2 D g)) ≤
      w 2 * max (w (halfSymbol D δ g (1 + h))) (w (logDeriv2 D g)) * w (logDeriv2 D g) := by
  have hHNonneg : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at hH; exact zero_ne_one hH
  have hBasicBound := val_delta_one_le_two w δ hmul
  have hmax : max (w 1) (w h) = 1 := by rw [map_one]; exact max_eq_left hLower
  have he : w (δ (1 + h) - δ 1 - δ h) ≤ w 2 := by
    have := hAdd2 1 h; rwa [hmax, mul_one] at this
  have hA := hF.add 1 h
  rw [hmax, one_pow, mul_one, one_mul] at hA
  obtain ⟨e, heDef2⟩ : ∃ e, e = δ (1 + h) - δ 1 - δ h := ⟨_, rfl⟩
  obtain ⟨A, hADef2⟩ : ∃ A, A = q (1 + h) - q 1 - q h - h - ((δ (1 + h) - δ 1 - δ h) / 2) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨B, hBDef4⟩ : ∃ B, B = q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 := ⟨_, rfl⟩
  have key : (1 + h) ^ 2 * quadraticSymbol D δ q g (1 + h) - h ^ 2 * quadraticSymbol D δ q g h -
      h * logDeriv2 D g * (logDeriv2 D h - logDeriv2 D g) =
      -((1 + h) * halfSymbol D δ g (1 + h) * (δ 1 + e) * logDeriv2 D g) +
        (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * logDeriv2 D g ^ 2 := by
    subst heDef2 hADef2 hBDef4
    simp only [quadraticSymbol, halfSymbol, symbol, logDeriv2, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hde : w (δ 1 + e) ≤ w 2 := w.map_add_le hBasicBound (heDef2 ▸ he)
  have h2h : w (2 * h) ≤ w 2 := by rw [map_mul]; exact mul_le_of_le_one_right' hLower
  have hc : w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) ≤ w 2 :=
    w.map_sub_le (w.map_add_le (w.map_sub_le (hADef2 ▸ hA) (hBDef4 ▸ quadratic_mul_error_at_one w δ q hF)) h2h)
      (val_mul_div_two_le_two w h2 hBasicBound hde)
  rw [key]
  refine w.map_add_le ((Valuation.map_neg w _).trans_le ?_) ?_
  · calc _ ≤ 1 * max (w (halfSymbol D δ g (1 + h))) (w (logDeriv2 D g)) * w 2 * w (logDeriv2 D g) :=
          valuation_mul_le_mul2 w (valuation_mul_le_mul2 w (valuation_mul_le_mul2 w hH.le (le_max_left _ _)) hde) le_rfl
      _ = _ := by rw [one_mul, mul_comm (max _ _) (w 2)]
  · calc _ = w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * (w (logDeriv2 D g) * w (logDeriv2 D g)) := by
          rw [map_mul, map_pow, sq]
      _ ≤ w 2 * (max (w (halfSymbol D δ g (1 + h))) (w (logDeriv2 D g)) * w (logDeriv2 D g)) :=
          mul_le_mul' hc (mul_le_mul' (le_max_right _ _) le_rfl)
      _ = _ := (mul_assoc _ _ _).symm

end quadratic_symbol_bounds

theorem quadratic_symbol_bounds : QuadraticSymbolBounds := by
  intro K F _ _ _ _ _ D u _ w δ q _ hA hF g h g' hg hh hg'
  have hLeftNeZero : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero (α := K))
    rwa [map_ofNat] at this
  have hAdd2 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b) := fun a b => by
    have := hA.add a b; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := fun a b => by
    have := hA.mul a b; rwa [Nat.cast_ofNat] at this
  exact ⟨quadratic_symbol_bounds.tripleForm_mul_left_sub_le D w δ q hLeftNeZero hmul hF hg hh hg',
    quadratic_symbol_bounds.triple_form_neg_one_error D w δ q hLeftNeZero hAdd2 hmul hF hh,
        quadratic_symbol_bounds.triple_form_diagonal_error D w δ q hF hh,
    fun hLower hH => quadratic_symbol_bounds.triple_form_one_add_error D w δ q hLeftNeZero hAdd2 hmul hF hg hh hLower hH⟩

end ArithmeticCore.DiophantineExamples
