/- Reading edition
Uses the discriminant relation and local order arithmetic away from 6 to bound the order
of y²⁴/Δ²ᵏ below by the prescribed weight.
-/

module
public import P.Arithmetic.L.LocalWeightsAndRadicalReduction

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults IsDedekindDomain NumberField

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma order_mul5 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder w (x * y) = projectiveVanishingOrder w x + projectiveVanishingOrder w y := by
  unfold projectiveVanishingOrder
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma order_div {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder w (x / y) = projectiveVanishingOrder w x - projectiveVanishingOrder w y := by
  unfold projectiveVanishingOrder
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma projective_vanishing_order_pow5 (x : L) (n : ℕ) : projectiveVanishingOrder w (x ^ n) =
    n * projectiveVanishingOrder w x := by
  unfold projectiveVanishingOrder
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma order_zero3 : projectiveVanishingOrder w (0 : L) = 0 := by
  unfold projectiveVanishingOrder
  rw [map_zero, WithZero.log_zero, neg_zero]

private lemma order_eq_zero_of_valuation_eq_one {x : L} (hx : w.valuation L x = 1) : projectiveVanishingOrder w x = 0 := by
  unfold projectiveVanishingOrder
  rw [hx, WithZero.log_one, neg_zero]

private lemma projective_vanishing_order_pos_iff {x : L} (hx : x ≠ 0) : 0 < projectiveVanishingOrder w x ↔ w.valuation L x < 1 := by
  unfold projectiveVanishingOrder
  rw [neg_pos, ← WithZero.log_one, WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx) one_ne_zero]

private lemma valuation_1728_of_six_unit3 (h6 : w.valuation L 6 = 1) : w.valuation L 1728 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have h3 : w.valuation L 3 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, h6]
  have h2' : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    calc 1 = w.valuation L 2 * w.valuation L 3 := h23.symm
      _ ≤ w.valuation L 2 * 1 := by gcongr
      _ = w.valuation L 2 := mul_one _
  have hTLe : w.valuation L 3 = 1 := by rwa [h2', one_mul] at h23
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2', hTLe, one_pow, one_pow,
    one_mul]

private lemma invariant_orders_of_j_order_pos {c₄ c₆ Δ : L} (hdisc : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2) (hΔ : Δ ≠ 0)
    (hunit : w.valuation L 1728 = 1) (hpos : 0 < projectiveVanishingOrder w (c₄ ^ 3 / Δ)) :
    3 * projectiveVanishingOrder w c₄ - projectiveVanishingOrder w Δ = projectiveVanishingOrder w (c₄ ^ 3 / Δ) ∧
        2 * projectiveVanishingOrder w c₆ - projectiveVanishingOrder w Δ = 0 := by
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  have hc₄ : c₄ ≠ 0 := by
    rintro rfl
    rw [zero_pow three_ne_zero, zero_div, order_zero3] at hpos
    exact lt_irrefl _ hpos
  have hj : c₄ ^ 3 / Δ ≠ 0 := div_ne_zero (pow_ne_zero _ hc₄) hΔ
  have hlt : w.valuation L (c₄ ^ 3 / Δ) < w.valuation L 1728 := hunit ▸ (projective_vanishing_order_pos_iff w hj).1 hpos
  have hVal2 : w.valuation L (c₄ ^ 3 / Δ - 1728) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, hunit]
  have hC6 : c₆ ≠ 0 := by
    rintro rfl
    rw [hsub, zero_pow two_ne_zero, zero_div, map_zero] at hVal2
    exact zero_ne_one hVal2
  have hb := order_eq_zero_of_valuation_eq_one w hVal2
  rw [hsub, order_div w (pow_ne_zero _ hC6) hΔ, projective_vanishing_order_pow5] at hb
  rw [order_div w (pow_ne_zero _ hc₄) hΔ, projective_vanishing_order_pow5]
  push_cast at hb ⊢
  constructor <;> linarith

theorem vanishing_order_volume_bound : OrderWeightBoundAwayFromSix := by
  intro L _ _ w c₄ c₆ Δ y k hdisc hΔ hy h6 hj hk hN
  have hunit := valuation_1728_of_six_unit3 w h6
  have hN' : projectiveVanishingOrder w (y ^ 24 / Δ ^ (2 * k)) = 24 * projectiveVanishingOrder w y - (2 * k :
      ℕ) * projectiveVanishingOrder w Δ := by
    rw [order_div w (pow_ne_zero _ hy) (pow_ne_zero _ hΔ), projective_vanishing_order_pow5, projective_vanishing_order_pow5]
    push_cast
    ring
  rw [hN'] at hN ⊢
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  unfold orderWeight
  split_ifs with hB hA₁ hA₂
  · have hC6 : c₆ ≠ 0 := by
      rintro rfl
      rw [hsub, zero_pow two_ne_zero, zero_div, order_zero3] at hB
      exact zero_ne_one hB
    have hc₄ : c₄ ≠ 0 := by
      rintro rfl
      rw [zero_pow three_ne_zero, zero_div, zero_sub] at hB
      unfold projectiveVanishingOrder at hB
      rw [Valuation.map_neg, hunit, WithZero.log_one, neg_zero] at hB
      exact zero_ne_one hB
    have hzAux3 : projectiveVanishingOrder w (c₄ ^ 3 / Δ) = 0 := by
      by_contra hNonzero
      have h₁ := (projective_vanishing_order_pos_iff w (div_ne_zero (pow_ne_zero _ hc₄) hΔ)).1
        (lt_of_le_of_ne hj (Ne.symm hNonzero))
      have hs : c₄ ^ 3 / Δ - 1728 ≠ 0 := by
        rw [hsub]
        exact div_ne_zero (pow_ne_zero _ hC6) hΔ
      have h₂ := (projective_vanishing_order_pos_iff w hs).1 (by rw [hB]; exact one_pos)
      have hle := Valuation.map_sub (w.valuation L) (c₄ ^ 3 / Δ) (c₄ ^ 3 / Δ - 1728)
      rw [sub_sub_cancel, hunit] at hle
      exact absurd hle (not_le.2 (max_lt h₁ h₂))
    rw [hsub, order_div w (pow_ne_zero _ hC6) hΔ, projective_vanishing_order_pow5] at hB
    rw [order_div w (pow_ne_zero _ hc₄) hΔ, projective_vanishing_order_pow5] at hzAux3
    push_cast at hB hzAux3
    rcases hk with rfl | ⟨rfl, -⟩ <;> · push_cast at hN ⊢; omega
  · obtain ⟨rfl, hA⟩ := hA₁
    obtain ⟨ha, hb⟩ := invariant_orders_of_j_order_pos w hdisc hΔ hunit (by rw [hA]; exact one_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · obtain ⟨rfl, hA⟩ := hA₂
    obtain ⟨ha, hb⟩ := invariant_orders_of_j_order_pos w hdisc hΔ hunit (by rw [hA]; exact two_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · exact_mod_cast hN

end ArithmeticCore.ExtendedVars.RationalPlaces
