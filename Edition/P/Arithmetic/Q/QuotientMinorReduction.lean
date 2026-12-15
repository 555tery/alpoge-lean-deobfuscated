/- Reading edition
Reduces height bounds for minors of quotient coordinates to the tangent minor bound by
adjoining quotient variables, using a weighted average inequality and height recursion
monotonicity.
-/

import P.Arithmetic.H.HeightOfRationalPolynomialValues

noncomputable section
namespace ArithmeticCore.PointBounds2
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.NumberFields
  ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.PointBounds2.QuotientMinorHeightBound
open Fintype (card)

private theorem weighted_average_le {S U d : ℝ} {g : ℕ} (hS : 0 ≤ S) (hd : 0 ≤ d)
    (hU : U ≤ g * (g * S + g * d)) :
    1 / (((g + 1) ^ 3 : ℕ) + 1 : ℝ) * (S + U) ≤ 1 / (g + 1) * S + d := by
  push_cast
  set c : ℝ := (g : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg g
  have hc1 : (0 : ℝ) < c + 1 := by linarith
  set T := S / (c + 1)
  have hT : 0 ≤ T := div_nonneg hS hc1.le
  have hST : S = T * (c + 1) := by simp only [T]; field_simp
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), one_div_mul_eq_div]
  change S + U ≤ (T + d) * ((c + 1) ^ 3 + 1)
  rw [hST] at hU ⊢
  nlinarith [mul_nonneg hT hc, mul_nonneg (mul_nonneg hT hc) hc, mul_nonneg hc hc,
    mul_nonneg (mul_nonneg hc hc) hc, mul_nonneg hd hc, mul_nonneg (mul_nonneg hd hc) hc,
    mul_nonneg (mul_nonneg (mul_nonneg hd hc) hc) hc]

private theorem heightRecursion_add_one_le (hL : heightScaleProperties) (B : ℕ) (F : Type) [Field F] [NumberField F]
:
    parameterBound4 B F + 1 ≤ parameterBound4 (B + 1) F := by
  obtain ⟨-, h⟩ := hL F
  obtain ⟨h1, hB, hmono⟩ := h B
  obtain ⟨-, hB', -⟩ := h (B + 1)
  have hm := hmono (B + 1) (Nat.le_succ B)
  rw [hB, hB']
  push_cast
  nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]

theorem quotient_reduction_holds : QuotientReductionStatement := by
  intro hL E hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu hv'
  classical
  set n := (g + 1) ^ 3 with hnDef
  clear_value n
  have hgn : g + 1 ≤ n := by
    rw [hnDef]
    exact Nat.le_self_pow (by norm_num) _
  have hn : n ≤ 2 ^ 2 ^ n :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)
  have hSumCardLe : card (σ ⊕ (ν ⊕ κ)) ≤ n := by
    simp only [Fintype.card_sum] at hcard ⊢
    omega
  have hComponentBound : ∀ i, Bounded2 (2 ^ 2 ^ n) (adjoinQuotientEquations ρ p q i) := by
    rintro (i | k)
    · exact bounded_mono148 (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))
        (bounded_rename_of_injective27 include_vars_injective (hρ i))
    · exact bounded_mono148 (hgn.trans hn) (bounded_mul_X_sub
        (bounded_rename_of_injective27 include_vars_injective (hpq k).1) (bounded_rename_of_injective27 include_vars_injective (hpq k).2) _)
  rcases hF n σ (ν ⊕ κ) (adjoinQuotientEquations ρ p q) hSumCardLe hComponentBound F (extend2 x u) _
    (tangent_adjoin_quotient_equations hT hu hv') with ⟨H, hH, hb, hz⟩ | hI
  · subst hnDef
    exact .inl ⟨H, hH, bounded_mono148 (Nat.le_succ _) hb, hz⟩
  refine .inr fun a b ha hb => (hI (fun w s => .inr (.inr (a w s)))
    (fun w s => .inr (.inr (b w s))) ha hb).trans ?_
  have hsum : ∑ l, logHeight₁ (extend2 x u l) =
      ∑ l, logHeight₁ (x l) + ∑ k, logHeight₁ (u k) := by
    simp only [Fintype.sum_sum_type, extend2, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  set S := ∑ l, logHeight₁ (x l)
  set d : ℝ := (finrank ℚ F : ℝ) with hdDef
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ (x l)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hk : ∀ k, logHeight₁ (u k) ≤ g * S + g * d := by
    intro k
    have h := logHeight_ratio_eval_le x (hpq k).1 (hpq k).2 (hu k).1 (hu k).2
    have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have h2 : d * (g * Real.log 2) ≤ g * d := by nlinarith [mul_le_mul_of_nonneg_left hLogTwoLeOne hg]
    linarith
  have hU : ∑ k, logHeight₁ (u k) ≤ g * (g * S + g * d) := by
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have : (card κ : ℝ) ≤ g := by
      simp only [Fintype.card_sum] at hcard
      exact_mod_cast (by omega : card κ ≤ g)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [hsum]
  have key := weighted_average_le hS hd hU
  have hScaledBound := mul_le_mul_of_nonneg_left (heightRecursion_add_one_le hL (E n) F) hd
  subst hnDef
  push_cast at key hScaledBound ⊢
  linarith

end ArithmeticCore.PointBounds2
