/- Reading edition
Combines finite support, weighted valuation sums and local invariant estimates to control
the radical and height of j/1728 in terms of the tame conductor and auxiliary bounds.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements
import P.Vojta.N.NaturalCastAndInverseHeights
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma valuation_eq_exp_neg_order {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-projectiveVanishingOrder v x) := by
  rw [projectiveVanishingOrder, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma divAt_iff_le_vanishingOrder {x : F} (hx : x ≠ 0) (n : ℕ) : DivAt2 v x n ↔ (n : ℤ) ≤ projectiveVanishingOrder v x := by
  rw [DivAt2, valuation_eq_exp_neg_order v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma projective_vanishing_order_mul2 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder v (x * y) = projectiveVanishingOrder v x + projectiveVanishingOrder v y := by
  simp only [projectiveVanishingOrder, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma projective_vanishing_order_pow (x : F) (k : ℕ) : projectiveVanishingOrder v (x ^ k) = k * projectiveVanishingOrder v x := by
  simp only [projectiveVanishingOrder, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma projectiveVanishingOrder_inv (x : F) : projectiveVanishingOrder v x⁻¹ = -projectiveVanishingOrder v x := by
  simp only [projectiveVanishingOrder, map_inv₀, WithZero.log_inv]

private lemma valuation_eq_one_iff_order_eq_zero {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ projectiveVanishingOrder v x = 0 := by
  rw [valuation_eq_exp_neg_order v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma divAt_of_le_order_of_ne_zero {x : F} (n : ℕ) (h : x ≠ 0 → (n : ℤ) ≤ projectiveVanishingOrder v x) : DivAt2 v x n := by
  by_cases hx : x = 0
  · simp [DivAt2, hx]
  · exact (divAt_iff_le_vanishingOrder v hx n).2 (h hx)

private lemma vanishingOrder_nonneg_of_divAt_zero {x : F} (hx : x ≠ 0) (h : DivAt2 v x 0) : 0 ≤ projectiveVanishingOrder v x := by
  simpa using (divAt_iff_le_vanishingOrder v hx 0).1 h

private lemma vanishingOrder_natCast_nonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ projectiveVanishingOrder v (k : F) := by
  refine vanishingOrder_nonneg_of_divAt_zero v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAt2] using h

private lemma divAt_zero_iff_mem_integer (x : F) : DivAt2 v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAt2, Valuation.mem_integer_iff]

private lemma integralAt_invariants {W : WeierstrassCurve F} (h : IntegralAt2 v W) :
    DivAt2 v W.c₄ 0 ∧ DivAt2 v W.c₆ 0 ∧ DivAt2 v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [divAt_zero_iff_mem_integer] at h₁ h₂ h₃ h₄ h₆
  rw [divAt_zero_iff_mem_integer, divAt_zero_iff_mem_integer, divAt_zero_iff_mem_integer]
  let W₀ : WeierstrassCurve (v.valuation F).integer := ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.c₆.2, W₀.Δ.2⟩

private lemma order_1728_nonneg_and_le : 0 ≤ projectiveVanishingOrder v (1728 : F) ∧ projectiveVanishingOrder v (1728 : F) ≤ 6 * projectiveVanishingOrder v (6 : F) := by
  have hOrd27Nonneg := vanishingOrder_natCast_nonneg v 27 (by norm_num)
  have h1728 := vanishingOrder_natCast_nonneg v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (projectiveVanishingOrder v) h
  rw [projective_vanishing_order_mul2 v (by norm_num) (by norm_num), projective_vanishing_order_pow] at h'
  push_cast at hOrd27Nonneg h1728 h'
  constructor <;> omega

private lemma exists_model_not_div_at_succ (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have hUnifNe : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hOrdUnif : projectiveVanishingOrder v ϖ = 1 := by simp [projectiveVanishingOrder, hϖ]
  set N : ℕ := (projectiveVanishingOrder v W.a₁).natAbs + (projectiveVanishingOrder v W.a₂).natAbs + (projectiveVanishingOrder v W.a₃).natAbs +
    (projectiveVanishingOrder v W.a₄).natAbs + (projectiveVanishingOrder v W.a₆).natAbs
  have hc : ϖ ^ N ≠ 0 := pow_ne_zero _ hUnifNe
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ projectiveVanishingOrder v y → DivAt2 v ((ϖ ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAt2, hy0]
    rw [divAt_iff_le_vanishingOrder v (mul_ne_zero (pow_ne_zero _ hc) hy0), projective_vanishing_order_mul2 v (pow_ne_zero _ hc) hy0,
      projective_vanishing_order_pow, projective_vanishing_order_pow, hOrdUnif]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have hUInv : ((C.u⁻¹ : Fˣ) : F) = ϖ ^ N := by simp [C]
  refine ⟨(projectiveVanishingOrder v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [WeierstrassCurve.variableChange_a₁, hUInv, C] using key 1 W.a₁ le_rfl (by omega)
    · simpa [WeierstrassCurve.variableChange_a₂, hUInv, C] using key 2 W.a₂ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₃, hUInv, C] using key 3 W.a₃ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₄, hUInv, C] using key 4 W.a₄ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₆, hUInv, C] using key 6 W.a₆ (by norm_num) (by omega)
  · have hDeltaNe12 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [divAt_iff_le_vanishingOrder v hDeltaNe12]
    omega

private lemma model_invariant_orders_nonneg {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hCSixNe2 : W.c₆ ≠ 0) (hW' : IsModelAt2 v W W') (hBelowFind : ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1)) :
    0 ≤ adjustedC4Order v W ∧ 0 ≤ adjustedC6Order v W := by
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hDeltaNe12 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have hC4Ne : (C • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ hu) hc₄
  have hC6Ne : (C • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero _ hu) hCSixNe2
  obtain ⟨i₄, i₆, hInts⟩ := integralAt_invariants v hint
  have hCFourOrderNonneg := vanishingOrder_nonneg_of_divAt_zero v hC4Ne i₄
  have hCSixVal := vanishingOrder_nonneg_of_divAt_zero v hC6Ne i₆
  have hDeltaOrderNonneg := vanishingOrder_nonneg_of_divAt_zero v hDeltaNe12 hInts
  have hle : projectiveVanishingOrder v (C • W).Δ ≤ minDiscOrd2 v W := by
    rw [divAt_iff_le_vanishingOrder v hDeltaNe12] at hBelowFind
    push_cast at hBelowFind
    omega
  have hMinLe : (minDiscOrd2 v W : ℤ) ≤ projectiveVanishingOrder v (C • W).Δ := by
    have hmem : (projectiveVanishingOrder v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [divAt_iff_le_vanishingOrder v hDeltaNe12]
      omega
    have := Nat.sInf_le hmem
    rw [← minDiscOrd2] at this
    omega
  have hDeltaChange := congrArg (projectiveVanishingOrder v) (WeierstrassCurve.variableChange_Δ W C)
  have e₄ := congrArg (projectiveVanishingOrder v) (WeierstrassCurve.variableChange_c₄ W C)
  have e₆ := congrArg (projectiveVanishingOrder v) (WeierstrassCurve.variableChange_c₆ W C)
  rw [projective_vanishing_order_mul2 v (pow_ne_zero _ hu) hΔ, projective_vanishing_order_pow] at hDeltaChange
  rw [projective_vanishing_order_mul2 v (pow_ne_zero _ hu) hc₄, projective_vanishing_order_pow] at e₄
  rw [projective_vanishing_order_mul2 v (pow_ne_zero _ hu) hCSixNe2, projective_vanishing_order_pow] at e₆
  push_cast at hDeltaChange e₄ e₆
  have hs : localScaleOrder v W = -projectiveVanishingOrder v ((C.u : F))⁻¹ := by
    unfold localScaleOrder
    omega
  simp only [adjustedC4Order, adjustedC6Order, hs]
  exact ⟨by omega, by omega⟩

private lemma common_order_nonneg {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hCSixNe2 : W.c₆ ≠ 0) : 0 ≤ localCommonOrder v W := by
  obtain ⟨W₀, hWEquiv, hBelowFind⟩ : ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1) :=
    Nat.sInf_mem (exists_model_not_div_at_succ v W hΔ)
  obtain ⟨ha0, hNonneg6⟩ := model_invariant_orders_nonneg v hΔ hc₄ hCSixNe2 hWEquiv hBelowFind
  obtain ⟨hOrderZero8, -⟩ := order_1728_nonneg_and_le v
  unfold localCommonOrder
  omega

private lemma normalized_j_and_sub_one_formulas {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    jInv2 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ ∧
      jInv2 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨by rw [jInv2]; ring, ?_⟩
  rw [jInv2]
  field_simp
  linear_combination -W.c_relation

private lemma j_inv_div_1728_ne_zero_and_sub_one_ne_zero {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hCSixNe2 : W.c₆ ≠ 0) : jInv2 W / 1728 ≠ 0 ∧ jInv2 W / 1728 - 1 ≠ 0 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := normalized_j_and_sub_one_formulas hΔ
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  · rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hCSixNe2) (inv_ne_zero hΔ)) (inv_ne_zero h1728)

private lemma normalized_j_and_sub_one_orders {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hCSixNe2 : W.c₆ ≠ 0) :
    projectiveVanishingOrder v (jInv2 W / 1728) = 3 * projectiveVanishingOrder v W.c₄ - projectiveVanishingOrder v W.Δ - projectiveVanishingOrder v (1728 : F) ∧
      projectiveVanishingOrder v (jInv2 W / 1728 - 1) = 2 * projectiveVanishingOrder v W.c₆ - projectiveVanishingOrder v W.Δ - projectiveVanishingOrder v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := normalized_j_and_sub_one_formulas hΔ
  refine ⟨?_, ?_⟩
  · rw [hx, projective_vanishing_order_mul2 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      projective_vanishing_order_mul2 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), projective_vanishing_order_pow, projectiveVanishingOrder_inv, projectiveVanishingOrder_inv]
    push_cast
    ring
  · rw [hx1, projective_vanishing_order_mul2 v (mul_ne_zero (pow_ne_zero _ hCSixNe2) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      projective_vanishing_order_mul2 v (pow_ne_zero _ hCSixNe2) (inv_ne_zero hΔ), projective_vanishing_order_pow, projectiveVanishingOrder_inv, projectiveVanishingOrder_inv]
    push_cast
    ring

private lemma local_data_of_unit_coefficients {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hCSixNe2 : W.c₆ ≠ 0)
    (hWitness : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], x ≠ 0 → projectiveVanishingOrder v x = 0) :
    minDiscOrd2 v W = 0 ∧ condExp2 v W = 0 ∧ adjustedC4Order v W = 0 ∧ adjustedC6Order v W = 0 ∧
      localCommonOrder v W = 0 ∧ projectiveVanishingOrder v (6 : F) = 0 ∧ v.valuation F (jInv2 W / 1728) = 1 ∧
      v.valuation F (jInv2 W / 1728 - 1) = 1 := by
  have hint : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], DivAt2 v x 0 :=
    fun x hx => divAt_of_le_order_of_ne_zero v 0 fun h0 => by rw [hWitness x hx h0]; simp
  have hW : IsModelAt2 v W W :=
    ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp), hint _ (by simp), hint _ (by simp),
      hint _ (by simp), hint _ (by simp)⟩
  have hDeltaOrderNonneg := hWitness _ (by simp) hΔ
  have hCFourOrderNonneg := hWitness _ (by simp) hc₄
  have hCSixVal := hWitness _ (by simp) hCSixNe2
  have no_dvd_two_pow_l_succ := hWitness _ (by simp) (by norm_num : (6 : F) ≠ 0)
  have hBelowFind : minDiscOrd2 v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨W, hW, ?_⟩)
    rw [divAt_iff_le_vanishingOrder v hΔ, hDeltaOrderNonneg]
    norm_num
  obtain ⟨hOrderZero8, H_succ_le_two_pow_b⟩ := order_1728_nonneg_and_le v
  have hs : localScaleOrder v W = 0 := by simp [localScaleOrder, hDeltaOrderNonneg, hBelowFind]
  obtain ⟨hx0, hJSubOneNe⟩ := j_inv_div_1728_ne_zero_and_sub_one_ne_zero hΔ hc₄ hCSixNe2
  obtain ⟨hMembership, hOrderJSubOne⟩ := normalized_j_and_sub_one_orders v hΔ hc₄ hCSixNe2
  refine ⟨hBelowFind, by simp [condExp2, hBelowFind], by simp [adjustedC4Order, hCFourOrderNonneg, hs],
    by simp [adjustedC6Order, hCSixVal, hs], ?_, no_dvd_two_pow_l_succ, ?_, ?_⟩
  · simp only [localCommonOrder, adjustedC4Order, adjustedC6Order, hCFourOrderNonneg, hCSixVal, hs, hBelowFind]
    omega
  · rw [valuation_eq_one_iff_order_eq_zero v hx0, hMembership]
    omega
  · rw [valuation_eq_one_iff_order_eq_zero v hJSubOneNe, hOrderJSubOne]
    omega

end Local

section Sums

variable {F : Type} [Field F] [NumberField F]

private lemma unzero_toAdd_eq_log {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma log_norm_finite_place_embedding (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((projectiveVanishingOrder v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
  have hWitness : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hWitness, NNReal.coe_zpow,
    Real.log_zpow, unzero_toAdd_eq_log hWitness, projectiveVanishingOrder]
  push_cast
  ring

private lemma finite_mul_support_and_finprod_finite_norm {x : F} (hx : x ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v x‖ =
        |(Algebra.norm ℚ x : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖) =
      (fun w : FinitePlace F => w x) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v x).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w x)
    rw [FinitePlace.prod_eq_inv_abs_norm hx] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma finsum_order_log_norm2 {x : F} (hx : x ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (projectiveVanishingOrder v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (projectiveVanishingOrder v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        log |(Algebra.norm ℚ x : ℝ)| := by
  obtain ⟨hfin, hProdBound⟩ := finite_mul_support_and_finprod_finite_norm hx
  have hFun : (fun v : HeightOneSpectrum (𝓞 F) =>
      (projectiveVanishingOrder v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) =
      fun v => -log ‖FinitePlace.embedding v x‖ := by
    funext v
    rw [log_norm_finite_place_embedding v hx, neg_neg]
  rw [hFun]
  refine ⟨hfin.subset fun v hWitness => ?_, ?_⟩
  · intro h1
    apply hWitness
    simp [show ‖FinitePlace.embedding v x‖ = 1 from h1]
  · rw [finsum_neg_distrib,
      ← Real.log_finprod fun v => norm_pos_iff.mpr ((map_ne_zero _).mpr hx), hProdBound, Real.log_inv,
      neg_neg]

private lemma finsum_natCast_order_log_norm (n : ℕ) (hn : n ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (projectiveVanishingOrder v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (projectiveVanishingOrder v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        finrank ℚ F * log n := by
  have hx : (n : F) ≠ 0 := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := finsum_order_log_norm2 hx
  refine ⟨h1, ?_⟩
  rw [h2]
  have hN : Algebra.norm ℚ (n : F) = (n : ℚ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
  rw [hN]
  push_cast
  rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg _), Real.log_pow]

private lemma finite_nonzero_order_places (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | x ≠ 0 ∧ projectiveVanishingOrder v x ≠ 0}.Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine (finsum_order_log_norm2 hx).1.subset fun v hWitness => ?_
    simp only [Function.mem_support]
    exact mul_ne_zero (by exact_mod_cast hWitness.2)
      (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).ne'

private lemma finite_list_nonzero_order_places (l : List F) :
    {v : HeightOneSpectrum (𝓞 F) | ∃ x ∈ l, x ≠ 0 ∧ projectiveVanishingOrder v x ≠ 0}.Finite := by
  refine ((List.finite_toSet l).biUnion fun x _ => finite_nonzero_order_places x).subset ?_
  rintro v ⟨x, hx, h⟩
  exact Set.mem_biUnion hx h

omit [NumberField F] in
private lemma finsum_eq_sum_of_zero_outside {f : HeightOneSpectrum (𝓞 F) → ℝ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (h : ∀ v ∉ S, f v = 0) :
    ∑ᶠ v, f v = ∑ v ∈ S, f v :=
  finsum_eq_sum_of_support_subset f fun v hWitness => by
    by_contra hS
    exact hWitness (h v hS)

open scoped Classical in
private lemma logarithmicRadical_mul_finrank (x : F) :
    logarithmicRadical2 x * finrank ℚ F = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [logarithmicRadical2, div_mul_cancel₀ _ hd]
  congr 1
  funext v
  exact finsum_eq_if

private lemma logarithmicRadical_neg_one_le : logarithmicRadical2 (-1 : F) ≤ log 2 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hfin, hsum⟩ := finsum_natCast_order_log_norm (F := F) 2 (by norm_num)
  simp only [Nat.cast_ofNat] at hfin hsum
  have h2 : (2 : F) ≠ 0 := by norm_num
  have hValuationCases : ∀ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
        (projectiveVanishingOrder v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ∧
      ((if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≠ 0 →
        (projectiveVanishingOrder v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0) := by
    intro v
    have hL : 0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
      Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
    have three_le_two_pow_I_one := vanishingOrder_natCast_nonneg v 2 (by norm_num)
    simp only [Nat.cast_ofNat] at three_le_two_pow_I_one
    have hm : (-1 - 1 : F) = -2 := by norm_num
    have hiff : (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1) ↔
        projectiveVanishingOrder v (2 : F) ≠ 0 := by
      rw [hm, Valuation.map_neg, Valuation.map_neg, map_one]
      simp only [ne_eq, not_true_eq_false, false_or, valuation_eq_one_iff_order_eq_zero v h2]
    simp only [hiff]
    split_ifs with hc
    · have : (1 : ℝ) ≤ projectiveVanishingOrder v (2 : F) := by exact_mod_cast (by omega : (1 : ℤ) ≤ _)
      exact ⟨by nlinarith, fun _ => mul_ne_zero (by positivity) hL.ne'⟩
    · exact ⟨mul_nonneg (by exact_mod_cast three_le_two_pow_I_one) hL.le, fun h => absurd rfl h⟩
  have hle := finsum_le_finsum (hfin.subset fun v hWitness => (hValuationCases v).2 hWitness) hfin fun v => (hValuationCases v).1
  rw [hsum, ← logarithmicRadical_mul_finrank] at hle
  rw [mul_comm (finrank ℚ F : ℝ)] at hle
  exact le_of_mul_le_mul_right hle hd

private lemma radical_add_common_order_le (hJInvValuation : LocalRadicalOrderBound) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0) (hCSixNe2 : W.c₆ ≠ 0) :
    logarithmicRadical2 (jInv2 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjustedC4Order v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjustedC6Order v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        logTameCond2 W + 4 * log 6 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set S := (finite_list_nonzero_order_places
    [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)]).toFinset with hS
  have hout : ∀ v ∉ S, ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)],
      x ≠ 0 → projectiveVanishingOrder v x = 0 := by
    intro v hWitness x hx h0
    rw [hS, Set.Finite.mem_toFinset] at hWitness
    by_contra h
    exact hWitness ⟨x, hx, h0, h⟩
  have z := fun v hWitness => local_data_of_unit_coefficients v hΔ hc₄ hCSixNe2 (hout v hWitness)
  have hSix2 : ((6 : ℕ) : F) = 6 := by norm_num
  have hFrame8 := (finsum_natCast_order_log_norm (F := F) 6 (by norm_num)).2
  rw [hSix2] at hFrame8
  rw [finsum_eq_sum_of_zero_outside S fun v hWitness => by simp [(z v hWitness).2.2.2.2.2.1]] at hFrame8
  have hStab2 := logarithmicRadical_mul_finrank (jInv2 W / 1728)
  rw [finsum_eq_sum_of_zero_outside S fun v hWitness => by simp [(z v hWitness).2.2.2.2.2.2]] at hStab2
  rw [finsum_eq_sum_of_zero_outside S fun v hWitness => by simp [(z v hWitness).2.2.2.2.1],
    finsum_eq_sum_of_zero_outside S fun v hWitness => by simp [(z v hWitness).2.2.1],
    finsum_eq_sum_of_zero_outside S fun v hWitness => by simp [(z v hWitness).2.2.2.1], logTameCond2,
    finsum_eq_sum_of_zero_outside S fun v hWitness => by simp [(z v hWitness).2.1]]
  have hValuationCases : ∀ v ∈ S,
      (if v.valuation F (jInv2 W / 1728) ≠ 1 ∨ v.valuation F (jInv2 W / 1728 - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (adjustedC4Order v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (adjustedC6Order v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (condExp2 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        4 * ((projectiveVanishingOrder v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
    intro v _
    have hL : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    have h := hJInvValuation F v W hΔ hc₄ hCSixNe2
    split_ifs at h ⊢ with hc
    · have h' : (localCommonOrder v W : ℝ) + 1 ≤
          adjustedC4Order v W + adjustedC6Order v W + (condExp2 v W : ℝ) + 4 * projectiveVanishingOrder v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (localCommonOrder v W : ℝ) + 0 ≤
          adjustedC4Order v W + adjustedC6Order v W + (condExp2 v W : ℝ) + 4 * projectiveVanishingOrder v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum hValuationCases
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← hStab2, hFrame8] at hsum
  refine le_of_mul_le_mul_right ?_ hd
  simp only [add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma normalized_common_order_nonneg (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hCSixNe2 : W.c₆ ≠ 0) :
    0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F :=
  div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast common_order_nonneg v hΔ hc₄ hCSixNe2)
    (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

end Sums

section EffectiveMixedShimuraModelForm

variable {F : Type} [Field F] [NumberField F]

private lemma height_1728_le : ht (1728 : F) ≤ log 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := ArithmeticCore.V.AuxiliaryTower.log_height_nat_cast_le_finrank_mul_log2 F 1728 (by norm_num)
  push_cast at h
  rw [ht, div_le_iff₀ hd]
  linarith

private lemma j_height_sub_log_le_normalized (W : WeierstrassCurve F) :
    ht (jInv2 W) - log 1728 ≤ ht (jInv2 W / 1728) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hj : jInv2 W = jInv2 W / 1728 * 1728 := (div_mul_cancel₀ _ (by norm_num)).symm
  have h := Height.logHeight₁_mul_le (jInv2 W / 1728) (1728 : F)
  rw [← hj] at h
  have h1728 := height_1728_le (F := F)
  simp only [ht] at h1728 ⊢
  rw [div_le_iff₀ hd] at h1728
  rw [sub_le_iff_le_add, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end EffectiveMixedShimuraModelForm

private lemma log_two_add_eight_log_six_le : log 2 + 8 * log 6 ≤ 16 := by
  have h : log 2 + 8 * log 6 = log (2 * 6 ^ 8) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h, Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hp : (2.7 : ℝ) ^ 16 ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp ⊢
  linarith

theorem normalized_j_height_bound_of_aux : SharpAbcImpliesJointEstimate := by
  intro d ε C hε hEpsSmall hApprox hJInvValuation hZNonneg2 hJAux5 F _ _ hd W hΔ
  have hT : 0 ≤ logTameCond2 W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have hLogLePow2 := log_two_add_eight_log_six_le
  have hLogTwo3 : 0 < log 2 := Real.log_pos one_lt_two
  have hLogProdQPrime : log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hLogSixNonneg : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have hOneAddEpsPos : (0 : ℝ) ≤ 1 + ε := by linarith
  have hEpsRatioNonneg : (0 : ℝ) ≤ (1 - 5 * ε) / 6 := by linarith
  have hC : 0 ≤ (1 + ε) * (log 2 + log |(discr F : ℝ)| / d) + C := by
    have h := hApprox F hd (-1) (by norm_num) (by norm_num)
    rw [show ht (-1 : F) = 0 by simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]] at h
    have hn := logarithmicRadical_neg_one_le (F := F)
    nlinarith [mul_le_mul_of_nonneg_left hn hOneAddEpsPos]
  by_cases hCZero3 : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := hJAux5 F W hΔ hCZero3
    have hj : ht (jInv2 W) - log 1728 ≤ 0 := by
      rcases hCZero3 with h4 | h6
      · have : jInv2 W = 0 := by simp [jInv2, h4]
        rw [this, ht, Height.logHeight₁_zero, zero_div]
        linarith [Real.log_nonneg   (by norm_num : (1 : ℝ) ≤ 1728)]
      · have : jInv2 W = 1728 := by
          rw [jInv2, div_eq_iff hΔ]
          linear_combination -W.c_relation + (W.c₆ + 0) * h6 + 0 * h6
        rw [this]
        linarith [height_1728_le (F := F)]
    have hmax : max (logMinDisc2 W) (ht (jInv2 W) - log 1728) ≤ 5 * logTameCond2 W + 12 * log 6 :=
      max_le hS (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hmax hEpsRatioNonneg
    nlinarith [mul_nonneg hε.le hT, mul_nonneg hε.le hLogSixNonneg, mul_nonneg hε.le hLogTwo3.le]
  · obtain ⟨hc₄, hCSixNe2⟩ := not_or.mp hCZero3
    obtain ⟨hx0, hJSubOneNe⟩ := j_inv_div_1728_ne_zero_and_sub_one_ne_zero hΔ hc₄ hCSixNe2
    have hA := hApprox F hd (jInv2 W / 1728) hx0 (sub_ne_zero.mp hJSubOneNe)
    obtain ⟨hOneLeZ, hZ2, hCubeBound⟩ := hZNonneg2 F W hΔ hc₄ hCSixNe2
    have hS := radical_add_common_order_le hJInvValuation W hΔ hc₄ hCSixNe2
    have hG := normalized_common_order_nonneg W hΔ hc₄ hCSixNe2
    have hj := j_height_sub_log_le_normalized W
    set G := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set A := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (adjustedC4Order v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set B := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (adjustedC6Order v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set H := ht (jInv2 W / 1728) + G
    have h1 : H ≤ (1 + ε) * (A + B + logTameCond2 W + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_nonneg hε.le hG, mul_le_mul_of_nonneg_left hS hOneAddEpsPos]
    have hAB : A + B ≤ 5 * H / 6 + log 2 / 2 := by linarith
    have h2 : (1 - 5 * ε) / 6 * H ≤
        (1 + ε) * (logTameCond2 W + log 2 / 2 + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_le_mul_of_nonneg_left hAB hOneAddEpsPos]
    have hmax : max (logMinDisc2 W) (ht (jInv2 W) - log 1728) ≤ H := max_le hOneLeZ (by linarith)
    have hk : log 2 / 2 + 4 * log 6 ≤ 8 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmax hEpsRatioNonneg, mul_le_mul_of_nonneg_left hk hOneAddEpsPos]

end ArithmeticResults
