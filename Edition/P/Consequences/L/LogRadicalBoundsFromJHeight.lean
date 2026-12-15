/- Reading edition
Bounds the logarithmic radical of j/1728 over a number field by fractions of the
j-invariant height, denominator radical, and non-divisible discriminant valuation sums,
with sharpened estimates when cyclotomic auxiliary values exist.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates
import P.Consequences.V.VanishingOrdersAndCyclotomicHeightBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module ArithmeticResults.CyclotomicHeightBounds

section CurveCells

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem jInv_sub_1728_eq_c6_sq_div_disc (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    jInv2 W - 1728 = W.c₆ ^ 2 / W.Δ := by
  rw [jInv2, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
  linear_combination -W.c_relation

private theorem log_small_consts_le_log_prime {p : ℕ} (h5 : 5 ≤ p) :
    log 6 ≤ 2 * log p ∧ log 1728 ≤ 5 * log p ∧ log 2 ≤ log p ∧ 0 ≤ log p := by
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨?_, ?_, ?_, Real.log_nonneg (by linarith)⟩
  · have h := Real.log_le_log (by norm_num) (show (6 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · have hFiveBound : (5 : ℝ) ^ 5 ≤ (p : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hp 5
    have h := Real.log_le_log (by norm_num) (show (1728 : ℝ) ≤ (p : ℝ) ^ 5 by linarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · exact Real.log_le_log (by norm_num) (by linarith)

private theorem logRadical_jInv_le_five_sixths_ht (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (hcFour : W.c₄ ≠ 0)
    (hSixAux : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p) :
    logarithmicRadical2 (jInv2 W / 1728) ≤ 5 / 6 * ht (jInv2 W) + logDenominatorRadical (jInv2 W) + discriminantOrderLogRadical W p 2 +
      discriminantOrderLogRadical W p 3 + 20 * log p := by
  classical
  have hj : jInv2 W ≠ 0 := div_ne_zero (pow_ne_zero 3 hcFour) hΔ
  have hj1 : jInv2 W - 1728 ≠ 0 := by
    rw [jInv_sub_1728_eq_c6_sq_div_disc W hΔ]; exact div_ne_zero (pow_ne_zero 2 hSixAux) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hSixP : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : jInv2 W / 1728 ≠ 0 := div_ne_zero hj h1728
  have hJSub3 : jInv2 W / 1728 - 1 = (jInv2 W - 1728) / 1728 := by field_simp
  have hx1 : jInv2 W / 1728 - 1 ≠ 0 := by rw [hJSub3]; exact div_ne_zero hj1 h1728
  set T := valuationSupport (jInv2 W) ∪ valuationSupport (jInv2 W - 1728) ∪ valuationSupport (6 * p : F) ∪
    valuationSupport W.Δ ∪ valuationSupport (1728 : F) with hT
  have hMemT3 : ∀ v, (projectiveVanishingOrder v (jInv2 W) ≠ 0 ∨ projectiveVanishingOrder v (jInv2 W - 1728) ≠ 0 ∨
      projectiveVanishingOrder v (6 * p : F) ≠ 0 ∨ projectiveVanishingOrder v W.Δ ≠ 0 ∨ projectiveVanishingOrder v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, mem_valuationSupport_iff hj, mem_valuationSupport_iff hj1,
      mem_valuationSupport_iff hSixP, mem_valuationSupport_iff hΔ, mem_valuationSupport_iff h1728, ne_eq,
      valuation_eq_one_iff_vanishingOrder_eq_zero v hj, valuation_eq_one_iff_vanishingOrder_eq_zero v hj1, valuation_eq_one_iff_vanishingOrder_eq_zero v hSixP,
      valuation_eq_one_iff_vanishingOrder_eq_zero v hΔ, valuation_eq_one_iff_vanishingOrder_eq_zero v h1728]
    tauto
  have diagEntry : ∀ v, projectiveVanishingOrder v (jInv2 W) = 3 * projectiveVanishingOrder v W.c₄ - projectiveVanishingOrder v W.Δ := fun v => by
    rw [jInv2, projectiveVanishingOrder_div v (pow_ne_zero 3 hcFour) hΔ, vanishingOrder_pow v hcFour]; push_cast; ring
  have hOrdJSub : ∀ v, projectiveVanishingOrder v (jInv2 W - 1728) = 2 * projectiveVanishingOrder v W.c₆ - projectiveVanishingOrder v W.Δ := fun v => by
    rw [jInv_sub_1728_eq_c6_sq_div_disc W hΔ, projectiveVanishingOrder_div v (pow_ne_zero 2 hSixAux) hΔ, vanishingOrder_pow v hSixAux]; push_cast; ring
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have hLowerBound : ∀ v, 0 ≤ l v := fun v => (log_absNorm_pos2 v).le
  have key : ∀ v ∈ T,
      (if v.valuation F (jInv2 W / 1728) ≠ 1 ∨ v.valuation F (jInv2 W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (jInv2 W) then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ projectiveVanishingOrder v (jInv2 W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ projectiveVanishingOrder v W.Δ
        then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ projectiveVanishingOrder v (jInv2 W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ projectiveVanishingOrder v W.Δ
        then l v else 0) +
      (1 / 3 * (max 0 (projectiveVanishingOrder v (jInv2 W) : ℝ) * l v) +
        1 / 2 * (max 0 (projectiveVanishingOrder v (jInv2 W - 1728) : ℝ) * l v)) := by
    intro v _
    have hl := hLowerBound v
    have second_cubic_bound_le_block_size : 0 ≤ 1 / 3 * (max 0 (projectiveVanishingOrder v (jInv2 W) : ℝ) * l v) +
        1 / 2 * (max 0 (projectiveVanishingOrder v (jInv2 W - 1728) : ℝ) * l v) := by positivity
    have fin : v.valuation F (jInv2 W / 1728) ≠ 1 ∨ v.valuation F (jInv2 W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (jInv2 W) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ projectiveVanishingOrder v (jInv2 W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ projectiveVanishingOrder v W.Δ) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ projectiveVanishingOrder v (jInv2 W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ projectiveVanishingOrder v W.Δ) →
        l v ≤ 1 / 3 * (max 0 (projectiveVanishingOrder v (jInv2 W) : ℝ) * l v) +
          1 / 2 * (max 0 (projectiveVanishingOrder v (jInv2 W - 1728) : ℝ) * l v) := by
      intro hN hA hB hCTwoLe hCLe
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have hOrderLowerBound : 0 ≤ projectiveVanishingOrder v (jInv2 W) := by
        rw [← valuation_le_one_iff_nonneg_vanishingOrder v hj]; exact not_lt.mp hB
      have hChain10 : ((2 : ℕ) : ℤ) ∣ projectiveVanishingOrder v W.Δ := by by_contra h; exact hCTwoLe ⟨hA', hOrderLowerBound, h⟩
      have hThreeDvd : ((3 : ℕ) : ℤ) ∣ projectiveVanishingOrder v W.Δ := by by_contra h; exact hCLe ⟨hA', hOrderLowerBound, h⟩
      have no_dvd_two_pow_l_succ := (valuation_eq_one_iff_vanishingOrder_eq_zero v hSixP).mp hA'
      obtain ⟨hOrd1728, -⟩ := orders_zero_of_six_mul_order_zero v hp.ne_zero no_dvd_two_pow_l_succ
      have hs := min_order_le_order_sub2 v hj h1728 hj1
      rw [hOrd1728] at hs
      have hN' : projectiveVanishingOrder v (jInv2 W) ≠ 0 ∨ projectiveVanishingOrder v (jInv2 W - 1728) ≠ 0 := by
        rw [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero v hx, projectiveVanishingOrder_div v hj h1728, hOrd1728, ne_eq,
          valuation_eq_one_iff_vanishingOrder_eq_zero v hx1, hJSub3, projectiveVanishingOrder_div v hj1 h1728, hOrd1728] at hN
        omega
      have h6 : (6 : ℤ) ≤ 2 * projectiveVanishingOrder v (jInv2 W) + 3 * projectiveVanishingOrder v (jInv2 W - 1728) := by
        have := diagEntry v; have := hOrdJSub v
        push_cast at hChain10 hThreeDvd
        omega
      have hSixLe4 : (6 : ℝ) ≤ 2 * max 0 (projectiveVanishingOrder v (jInv2 W) : ℝ) +
          3 * max 0 (projectiveVanishingOrder v (jInv2 W - 1728) : ℝ) := by
        have m1 : (projectiveVanishingOrder v (jInv2 W) : ℝ) ≤ max 0 (projectiveVanishingOrder v (jInv2 W) : ℝ) := le_max_right _ _
        have rho_inv_mul_rho : (projectiveVanishingOrder v (jInv2 W - 1728) : ℝ) ≤ max 0 (projectiveVanishingOrder v (jInv2 W - 1728) : ℝ) :=
          le_max_right _ _
        have : (6 : ℝ) ≤ 2 * (projectiveVanishingOrder v (jInv2 W) : ℝ) + 3 * (projectiveVanishingOrder v (jInv2 W - 1728) : ℝ) := by
          exact_mod_cast h6
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hSixLe4 hl]
    split_ifs <;> first
      | linarith
      | linarith [fin (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption)]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have boxAverage : logarithmicRadical2 (jInv2 W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (jInv2 W / 1728) ≠ 1 ∨ v.valuation F (jInv2 W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [logarithmicRadical2, div_mul_cancel₀ _ hd.ne']
    refine finsum_log_norm_eq_sum_ite _ T fun v h => hMemT3 v ?_
    rw [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero v hx, projectiveVanishingOrder_div v hj h1728, ne_eq,
      valuation_eq_one_iff_vanishingOrder_eq_zero v hx1, hJSub3, projectiveVanishingOrder_div v hj1 h1728] at h
    omega
  have coordElem2 : logDenominatorRadical (jInv2 W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (jInv2 W) then l v else 0) := by
    rw [logDenominatorRadical, div_mul_cancel₀ _ hd.ne']
    refine finsum_log_norm_eq_sum_ite _ T fun v h => hMemT3 v (Or.inl ?_)
    rw [one_lt_valuation_iff_vanishingOrder_neg v hj] at h; omega
  have hComm4 : ∀ e : ℕ, 0 < e → discriminantOrderLogRadical W p e * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ projectiveVanishingOrder v (jInv2 W) ∧ ¬ (e : ℤ) ∣ projectiveVanishingOrder v W.Δ
        then l v else 0) := by
    intro e _
    rw [discriminantOrderLogRadical, div_mul_cancel₀ _ hd.ne']
    refine finsum_log_norm_eq_sum_ite _ T fun v h => hMemT3 v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
  have hcLe3 : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := sum_pos_order_log_norm_le_height hSixP T fun v h => hMemT3 v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero v hSixP] at h))))
    have hHtSixP : ht (6 * p : F) = log (6 * p) := by
      have := logHeight_natCast2 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [hHtSixP] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero v hSixP] at h
      have := vanishingOrder_natCast_nonneg v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (projectiveVanishingOrder v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ projectiveVanishingOrder v (6 * p : F)))
      have := hLowerBound v; nlinarith
    · have := hLowerBound v; positivity
  have hWeightIdentity := sum_pos_order_log_norm_le_height hj T fun v h => hMemT3 v (Or.inl
    (by rwa [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero v hj] at h))
  have hSumAux19 := sum_pos_order_log_norm_le_height hj1 T fun v h => hMemT3 v (Or.inr (Or.inl
    (by rwa [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero v hj1] at h)))
  have hsub := ht_sub_le (jInv2 W) (1728 : F)
  have hHt1728 : ht (1728 : F) = log 1728 := by
    have := logHeight_natCast2 (K := F) 1728 (by norm_num); push_cast at this; exact this
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← boxAverage, ← coordElem2, ← hComm4 2 (by norm_num), ← hComm4 3 (by norm_num)] at hsum
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩ := log_small_consts_le_log_prime h5
  have hLogMul3 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := ht_nonneg (jInv2 W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, hcLe3, hWeightIdentity, hSumAux19, hsub, hHt1728]


end CurveCells

section Theta

variable {F : Type} [Field F] [NumberField F]

private theorem logRadical_jInv_le_with_aux_value (W : WeierstrassCurve F) (p k : ℕ) (hk : k = 2 ∨ k = 10)
    (hΔ : W.Δ ≠ 0) (hcFour : W.c₄ ≠ 0) (hSixAux : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hθ : HasCyclotomicAuxiliaryValue W p k) :
    logarithmicRadical2 (jInv2 W / 1728) ≤ 23 / 24 * ht (jInv2 W) + logDenominatorRadical (jInv2 W) +
      (if k = 10 then discriminantOrderLogRadical W p 3 else 0) + 40 * log p := by
  classical
  obtain ⟨L, iL, hThetaL, iA, y, hcyc, hy, hfin, hSup4⟩ := hθ
  have : Fact p.Prime := ⟨hp⟩
  have hj : jInv2 W ≠ 0 := div_ne_zero (pow_ne_zero 3 hcFour) hΔ
  have hj1 : jInv2 W - 1728 ≠ 0 := by
    rw [jInv_sub_1728_eq_c6_sq_div_disc W hΔ]; exact div_ne_zero (pow_ne_zero 2 hSixAux) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hSixP : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : jInv2 W / 1728 ≠ 0 := div_ne_zero hj h1728
  have hJSub3 : jInv2 W / 1728 - 1 = (jInv2 W - 1728) / 1728 := by field_simp
  have hx1 : jInv2 W / 1728 - 1 ≠ 0 := by rw [hJSub3]; exact div_ne_zero hj1 h1728
  set T := valuationSupport (jInv2 W) ∪ valuationSupport (jInv2 W - 1728) ∪ valuationSupport (6 * p : F) ∪
    valuationSupport W.Δ ∪ valuationSupport (1728 : F) with hT
  have hMemT3 : ∀ v, (projectiveVanishingOrder v (jInv2 W) ≠ 0 ∨ projectiveVanishingOrder v (jInv2 W - 1728) ≠ 0 ∨
      projectiveVanishingOrder v (6 * p : F) ≠ 0 ∨ projectiveVanishingOrder v W.Δ ≠ 0 ∨ projectiveVanishingOrder v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, mem_valuationSupport_iff hj, mem_valuationSupport_iff hj1,
      mem_valuationSupport_iff hSixP, mem_valuationSupport_iff hΔ, mem_valuationSupport_iff h1728, ne_eq,
      valuation_eq_one_iff_vanishingOrder_eq_zero v hj, valuation_eq_one_iff_vanishingOrder_eq_zero v hj1, valuation_eq_one_iff_vanishingOrder_eq_zero v hSixP,
      valuation_eq_one_iff_vanishingOrder_eq_zero v hΔ, valuation_eq_one_iff_vanishingOrder_eq_zero v h1728]
    tauto
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have hLowerBound : ∀ v, 0 ≤ l v := fun v => (log_absNorm_pos2 v).le
  set E : HeightOneSpectrum (𝓞 F) → Prop := fun v => v.valuation F (6 * p : F) = 1 ∧
    0 ≤ projectiveVanishingOrder v (jInv2 W) ∧ (projectiveVanishingOrder v (jInv2 W) ≠ 0 ∨ projectiveVanishingOrder v (jInv2 W - 1728) ≠ 0) ∧
    (k = 10 → (3 : ℤ) ∣ projectiveVanishingOrder v W.Δ) with hE
  have key : ∀ v ∈ T,
      (if v.valuation F (jInv2 W / 1728) ≠ 1 ∨ v.valuation F (jInv2 W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (jInv2 W) then l v else 0) +
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ projectiveVanishingOrder v (jInv2 W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ projectiveVanishingOrder v W.Δ) then l v else 0) +
      (if E v then l v else 0) := by
    intro v _
    have hl' := hLowerBound v
    have fin : v.valuation F (jInv2 W / 1728) ≠ 1 ∨ v.valuation F (jInv2 W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (jInv2 W) →
        ¬ (k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ projectiveVanishingOrder v (jInv2 W) ∧
          ¬ ((3 : ℕ) : ℤ) ∣ projectiveVanishingOrder v W.Δ)) → E v := by
      intro hN hA hB hCLe
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have hOrderLowerBound : 0 ≤ projectiveVanishingOrder v (jInv2 W) := by
        rw [← valuation_le_one_iff_nonneg_vanishingOrder v hj]; exact not_lt.mp hB
      have no_dvd_two_pow_l_succ := (valuation_eq_one_iff_vanishingOrder_eq_zero v hSixP).mp hA'
      obtain ⟨hOrd1728, -⟩ := orders_zero_of_six_mul_order_zero v hp.ne_zero no_dvd_two_pow_l_succ
      refine ⟨hA', hOrderLowerBound, ?_, fun hAux2 => ?_⟩
      · rw [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero v hx, projectiveVanishingOrder_div v hj h1728, hOrd1728, ne_eq,
          valuation_eq_one_iff_vanishingOrder_eq_zero v hx1, hJSub3, projectiveVanishingOrder_div v hj1 h1728, hOrd1728] at hN
        omega
      · by_contra h3
        exact hCLe ⟨hAux2, hA', hOrderLowerBound, by exact_mod_cast h3⟩
    split_ifs <;> first
      | linarith
      | (exfalso; (expose_names; exact (by assumption : ¬ E v) (fin (by assumption)
          (by assumption) (by assumption) (by assumption))))
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have boxAverage : logarithmicRadical2 (jInv2 W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (jInv2 W / 1728) ≠ 1 ∨ v.valuation F (jInv2 W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [logarithmicRadical2, div_mul_cancel₀ _ hd.ne']
    refine finsum_log_norm_eq_sum_ite _ T fun v h => hMemT3 v ?_
    rw [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero v hx, projectiveVanishingOrder_div v hj h1728, ne_eq,
      valuation_eq_one_iff_vanishingOrder_eq_zero v hx1, hJSub3, projectiveVanishingOrder_div v hj1 h1728] at h
    omega
  have coordElem2 : logDenominatorRadical (jInv2 W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (jInv2 W) then l v else 0) := by
    rw [logDenominatorRadical, div_mul_cancel₀ _ hd.ne']
    refine finsum_log_norm_eq_sum_ite _ T fun v h => hMemT3 v (Or.inl ?_)
    rw [one_lt_valuation_iff_vanishingOrder_neg v hj] at h; omega
  have hSumEq28 : (if k = 10 then discriminantOrderLogRadical W p 3 else 0) * finrank ℚ F = ∑ v ∈ T,
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ projectiveVanishingOrder v (jInv2 W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ projectiveVanishingOrder v W.Δ) then l v else 0) := by
    by_cases hAux2 : k = 10
    · simp only [hAux2, true_and, ↓reduceIte]
      rw [discriminantOrderLogRadical, div_mul_cancel₀ _ hd.ne']
      refine finsum_log_norm_eq_sum_ite _ T fun v h => hMemT3 v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
    · simp [hAux2]
  have hcLe3 : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := sum_pos_order_log_norm_le_height hSixP T fun v h => hMemT3 v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero v hSixP] at h))))
    have hHtSixP : ht (6 * p : F) = log (6 * p) := by
      have := logHeight_natCast2 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [hHtSixP] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, valuation_eq_one_iff_vanishingOrder_eq_zero v hSixP] at h
      have := vanishingOrder_natCast_nonneg v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (projectiveVanishingOrder v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ projectiveVanishingOrder v (6 * p : F)))
      have := hLowerBound v; nlinarith
    · have := hLowerBound v; positivity
  set S := T.filter E with hS
  have hSp : ∀ v ∈ S, v.valuation F (p : F) = 1 := by
    intro v hWitness
    have h6 := (valuation_eq_one_iff_vanishingOrder_eq_zero v hSixP).mp (Finset.mem_filter.mp hWitness).2.1
    exact (valuation_eq_one_iff_vanishingOrder_eq_zero v hp0).mpr (orders_zero_of_six_mul_order_zero v hp.ne_zero h6).2
  have hFiberSum : ∑ w ∈ primesAbove L S, log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * ∑ v ∈ S, l v := by
    rw [sum_primesAbove_eq_sum_fibers, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hWitness => cyclotomic_sum_log_norm_primesAbove (p := p) v (hSp v hWitness)
  have hIndexJ : algebraMap F L (jInv2 W) = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    rw [jInv2, map_div₀, map_pow]
  have hJ1 : algebraMap F L (jInv2 W) - 1728 = algebraMap F L W.c₆ ^ 2 / algebraMap F L W.Δ := by
    rw [← map_ofNat (algebraMap F L) 1728, ← map_sub, jInv_sub_1728_eq_c6_sq_div_disc W hΔ, map_div₀, map_pow]
  have hAux5 := log_conductor_le_height_jInv (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y
    (algebraMap F L (jInv2 W)) k p hp hk ((map_ne_zero _).mpr hΔ) ((map_ne_zero _).mpr hcFour)
    ((map_ne_zero _).mpr hSixAux) hy hIndexJ hJ1 (fun w => hfin w) (fun σ => hSup4 σ)
    (primesAbove L S) (by
      intro w hw
      obtain ⟨v, hWitness, hwv⟩ := mem_primesAbove_iff.mp hw
      obtain ⟨-, hEAux⟩ := Finset.mem_filter.mp hWitness
      obtain ⟨hValSixP, hjNe, hpNotEven, hERest⟩ := hEAux
      have he := ramificationIdx_ne_zero_of_comap v w hwv
      have heBound2 : (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) ≠ 0 := by exact_mod_cast he
      have hSix2 : (6 * p : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
      have e1 : algebraMap F L (jInv2 W) - 1728 = algebraMap F L (jInv2 W - 1728) := by
        rw [map_sub, map_ofNat]
      rw [hSix2, vanishingOrder_algebraMap_eq_ramIdx_mul v w hwv hSixP, (valuation_eq_one_iff_vanishingOrder_eq_zero v hSixP).mp hValSixP, mul_zero,
        vanishingOrder_algebraMap_eq_ramIdx_mul v w hwv hj, e1, vanishingOrder_algebraMap_eq_ramIdx_mul v w hwv hj1,
        vanishingOrder_algebraMap_eq_ramIdx_mul v w hwv hΔ]
      refine ⟨rfl, mul_nonneg (by positivity) hjNe, ?_, fun hAux2 => dvd_mul_of_dvd_right (hERest hAux2) _⟩
      rcases hpNotEven with h | h
      · exact Or.inl (mul_ne_zero heBound2 h)
      · exact Or.inr (mul_ne_zero heBound2 h))
  rw [hFiberSum, height_algebraMap_eq, ← Module.finrank_mul_finrank ℚ F L] at hAux5
  have hn : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have hSumAux5 : ∑ v ∈ S, l v = ∑ v ∈ T, (if E v then l v else 0) := by
    rw [hS, Finset.sum_filter]
  have hSumLe29 : 24 * ∑ v ∈ T, (if E v then l v else 0) ≤
      finrank ℚ F * (23 * ht (jInv2 W) + 12 * (log 1728 + log 2) + 444 * log p) := by
    rw [← hSumAux5]
    push_cast at hAux5
    have := hAux5
    nlinarith [hn]
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  rw [← boxAverage, ← coordElem2, ← hSumEq28] at hsum
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩ := log_small_consts_le_log_prime h5
  have hLogMul3 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := ht_nonneg (jInv2 W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, hcLe3, hSumLe29]

end Theta

theorem number_field_jInv_radical_bounds : NumberFieldHeights := by
  intro F _ _ W p hΔ hcFour hSixAux hp h5
  refine ⟨logRadical_jInv_le_five_sixths_ht W p hΔ hcFour hSixAux hp h5, fun hθ => ?_, fun hθ => ?_⟩
  · have := logRadical_jInv_le_with_aux_value W p 2 (Or.inl rfl) hΔ hcFour hSixAux hp h5 hθ
    simpa using this
  · have := logRadical_jInv_le_with_aux_value W p 10 (Or.inr rfl) hΔ hcFour hSixAux hp h5 hθ
    simpa using this

end ArithmeticResults
