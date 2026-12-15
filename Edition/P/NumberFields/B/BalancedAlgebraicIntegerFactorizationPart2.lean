/- Reading edition
Applies the balanced multiple hypothesis twice and compares logarithmic norms with houses
to obtain a factorization Mu = UV with explicit height bounds.
-/

import P.NumberFields.B.BalancedFactorizationStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory NumberField HeightElimination

namespace MainProof3

variable {F : Type} [Field F] [NumberField F]

theorem two_le_balance_constant : 2 ≤ balanceConstant F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ logRootDiscriminant F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hr
  unfold balanceConstant
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem log_norm_nonneg (x : 𝓞 F) : 0 ≤ logNorm2 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem int_norm_ne_zero {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem integer_log_height_norm_eq_log_abs {x : 𝓞 F} (hx : x ≠ 0) :
    integerLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold integerLogHeight
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (int_norm_ne_zero hx)

theorem log_norm_mul_of_ne_zero {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logNorm2 (a * b) = logNorm2 a + logNorm2 b := by
  unfold logNorm2
  rw [integer_log_height_norm_eq_log_abs (mul_ne_zero ha hb), integer_log_height_norm_eq_log_abs ha, integer_log_height_norm_eq_log_abs hb, ← add_div, map_mul, Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast int_norm_ne_zero ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast int_norm_ne_zero hb)

theorem abs_int_norm_le_house_pow_finrank (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem log_norm_le_log_house (x : 𝓞 F) : logNorm2 x ≤ logHouse x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm2 integerLogHeight logHouse
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((abs_int_norm_le_house_pow_finrank x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem place_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem house_le_of_forall_place_le4 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem log_house_le_log_of_house_le {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : logHouse x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem log_mul_exp_eq_add {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end MainProof3

open MainProof3 in
theorem bounded_factorization_of_balancing (h₁ : BalancedMultipleExistence) (h₂ : BalancedElementBounds) : BoundedFactorization2 := by
  intro F _ _ u hu
  obtain ⟨v, hV2, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v hV2
  have hμ : 2 ≤ balanceConstant F := two_le_balance_constant
  have hcu : 1 ≤ Real.exp (logNorm2 u) := Real.one_le_exp (log_norm_nonneg u)
  have hOneLeExpLogNorm : 1 ≤ Real.exp (logNorm2 v) := Real.one_le_exp (log_norm_nonneg v)
  obtain ⟨hUNondeg, hMuLeHi, hLogNormBound, hMuNotMem⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, hMuLeHiNext, -, hMuNotMemNext⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < balanceConstant F := by linarith
  have hLogNormVLe : logNorm2 v ≤ Real.log (3 * balanceConstant F) := by
    have := hMuNotMem
    rw [log_norm_mul_of_ne_zero hu hV2, log_mul_exp_eq_add (by positivity)] at this
    linarith
  have hExpLogNormVLe : Real.exp (logNorm2 v) ≤ 3 * balanceConstant F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * balanceConstant F)]
    exact Real.exp_le_exp.mpr hLogNormVLe
  have hScaledExpLe : 3 * balanceConstant F * Real.exp (logNorm2 v) ≤ 9 * balanceConstant F ^ 2 := by nlinarith
  have hLogThreeLeLogNine : Real.log (3 * balanceConstant F) ≤ Real.log (9 * balanceConstant F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero hV2 hV, hUNondeg, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [log_mul_exp_eq_add hμ0] at hLogNormBound
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ balanceConstant F)
    linarith
  ·
    have h := log_house_le_log_of_house_le (by nlinarith) hMuLeHi
    rw [log_mul_exp_eq_add (by positivity)] at h
    linarith [log_norm_le_log_house u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hPlaceVBound : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * balanceConstant F * m := by
      intro w
      have hUPlaceLower := (hU w).1
      have hMPlaceUpper := (hM w).2
      have hwu : w (u : F) ≤ m := (place_le_house w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at hUPlaceLower hMPlaceUpper
      rw [map_mul] at hUPlaceLower hMPlaceUpper
      have h1 : balanceConstant F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : balanceConstant F * w (V : F) ≤ balanceConstant F * (9 * balanceConstant F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := log_house_le_log_of_house_le (by nlinarith) (house_le_of_forall_place_le4 hPlaceVBound)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact log_house_le_log_of_house_le (by nlinarith) (hMuLeHiNext.trans hScaledExpLe)
  · exact hMuNotMemNext.trans (Real.log_le_log (by positivity) hScaledExpLe)

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
