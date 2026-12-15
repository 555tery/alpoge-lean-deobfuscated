/- Reading edition
Reduces a local inequality to a hypothesis applied to a minimal integral Weierstrass model
and identifies its invariant orders with the adjusted orders.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace ArithmeticResults

open IsDedekindDomain NumberField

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

private lemma order_1728_nonneg_and_le :
    0 ≤ projectiveVanishingOrder v (1728 : F) ∧ projectiveVanishingOrder v (1728 : F) ≤ 6 * projectiveVanishingOrder v (6 : F) := by
  have hOrd27Nonneg := vanishingOrder_natCast_nonneg v 27 (by norm_num)
  have h1728 := vanishingOrder_natCast_nonneg v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (projectiveVanishingOrder v) h
  rw [projective_vanishing_order_mul2 v (by norm_num) (by norm_num), projective_vanishing_order_pow] at h'
  push_cast at hOrd27Nonneg h1728 h'
  constructor <;> omega

private lemma exists_model_not_div_at_succ (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (n + 1) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hPiNe : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hPiValue : projectiveVanishingOrder v π = 1 := by simp [projectiveVanishingOrder, hπ]
  set N : ℕ := (projectiveVanishingOrder v W.a₁).natAbs + (projectiveVanishingOrder v W.a₂).natAbs + (projectiveVanishingOrder v W.a₃).natAbs +
    (projectiveVanishingOrder v W.a₄).natAbs + (projectiveVanishingOrder v W.a₆).natAbs with hN
  have hc : π ^ N ≠ 0 := pow_ne_zero _ hPiNe
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ projectiveVanishingOrder v y → DivAt2 v ((π ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAt2, hy0]
    rw [divAt_iff_le_vanishingOrder v (mul_ne_zero (pow_ne_zero _ hc) hy0), projective_vanishing_order_mul2 v (pow_ne_zero _ hc) hy0,
      projective_vanishing_order_pow, projective_vanishing_order_pow, hPiValue]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have hCData : ((C.u⁻¹ : Fˣ) : F) = π ^ N := by simp [C]
  refine ⟨(projectiveVanishingOrder v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := key 1 W.a₁ le_rfl (by omega)
      simpa [WeierstrassCurve.variableChange_a₁, hCData, C] using this
    · have := key 2 W.a₂ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₂, hCData, C] using this
    · have := key 3 W.a₃ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₃, hCData, C] using this
    · have := key 4 W.a₄ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₄, hCData, C] using this
    · have := key 6 W.a₆ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₆, hCData, C] using this
  · have hDeltaNe12 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [divAt_iff_le_vanishingOrder v hDeltaNe12]
    omega

private lemma minimal_model_invariant_orders {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hC6NeZero2 : W.c₆ ≠ 0) (hW' : IsModelAt2 v W W') (hIntegralMin : ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1)) :
    projectiveVanishingOrder v W.Δ = minDiscOrd2 v W + 12 * localScaleOrder v W ∧
      projectiveVanishingOrder v W'.c₄ = adjustedC4Order v W ∧ projectiveVanishingOrder v W'.c₆ = adjustedC6Order v W ∧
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
    exact mul_ne_zero (pow_ne_zero _ hu) hC6NeZero2
  obtain ⟨i₄, i₆, hInts⟩ := integralAt_invariants v hint
  have hOrdC4Nonneg := vanishingOrder_nonneg_of_divAt_zero v hC4Ne i₄
  have hOrdC6Nonneg := vanishingOrder_nonneg_of_divAt_zero v hC6Ne i₆
  have hLocalBound := vanishingOrder_nonneg_of_divAt_zero v hDeltaNe12 hInts
  have hle : projectiveVanishingOrder v (C • W).Δ ≤ minDiscOrd2 v W := by
    rw [divAt_iff_le_vanishingOrder v hDeltaNe12] at hIntegralMin
    push_cast at hIntegralMin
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
  rw [projective_vanishing_order_mul2 v (pow_ne_zero _ hu) hC6NeZero2, projective_vanishing_order_pow] at e₆
  push_cast at hDeltaChange e₄ e₆
  have hs : localScaleOrder v W = -projectiveVanishingOrder v ((C.u : F))⁻¹ := by
    unfold localScaleOrder
    omega
  simp only [adjustedC4Order, adjustedC6Order, hs]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end Local

theorem local_bound_of_minimal_model_bound : LocalScaleImpliesRadicalOrderBound := by
  intro hScale9 F _ _ v W hΔ hc₄ hC6NeZero2
  obtain ⟨W₀, hWEquiv, hIntegralMin⟩ : ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1) :=
    Nat.sInf_mem (exists_model_not_div_at_succ v W hΔ)
  obtain ⟨hshift, ha, hb, ha0, hNonneg6⟩ := minimal_model_invariant_orders v hΔ hc₄ hC6NeZero2 hWEquiv hIntegralMin
  have h6 : (6 : F) ≠ 0 := by norm_num
  have no_dvd_two_pow_l_succ : 0 ≤ projectiveVanishingOrder v (6 : F) := by
    exact_mod_cast vanishingOrder_natCast_nonneg v 6 (by exact_mod_cast h6)
  obtain ⟨relativeMass, H_succ_le_two_pow_b⟩ := order_1728_nonneg_and_le v
  have hFourK : ∀ t : ℕ, 4 * (t : ℤ) ≤ adjustedC4Order v W → 6 * (t : ℤ) ≤ adjustedC6Order v W →
      (t : ℤ) ≤ projectiveVanishingOrder v (6 : F) := by
    intro t h₄ h₆
    have := hScale9 F v W W₀ hΔ hWEquiv hIntegralMin t (divAt_of_le_order_of_ne_zero v _ fun _ => by push_cast; omega)
      (divAt_of_le_order_of_ne_zero v _ fun _ => by push_cast; omega)
    exact (divAt_iff_le_vanishingOrder v h6 t).1 this
  have hf : (minDiscOrd2 v W = 0 ∧ condExp2 v W = 0) ∨ (condExp2 v W = 1 ∧ adjustedC4Order v W = 0) ∨
      condExp2 v W = 2 := by
    unfold condExp2
    split_ifs with h0 h1
    · exact Or.inl ⟨h0, rfl⟩
    · obtain ⟨W₁, hW₁, hm₁, hc⟩ := h1
      obtain ⟨-, ha₁, -, haFirst2, -⟩ := minimal_model_invariant_orders v hΔ hc₄ hC6NeZero2 hW₁ hm₁
      have hC4NeZero : W₁.c₄ ≠ 0 := fun h => by simp [h, DivAt2] at hc
      rw [divAt_iff_le_vanishingOrder v hC4NeZero] at hc
      push_cast at hc
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr rfl)
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : jInv2 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv2]
    ring
  have hx1 : jInv2 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv2]
    field_simp
    linear_combination -W.c_relation
  have hNonzero5 : jInv2 W / 1728 ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have hJSubOneNe : jInv2 W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hC6NeZero2) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have hMembership : projectiveVanishingOrder v (jInv2 W / 1728) = 3 * projectiveVanishingOrder v W.c₄ - projectiveVanishingOrder v W.Δ - projectiveVanishingOrder v (1728 : F) := by
    rw [hx, projective_vanishing_order_mul2 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      projective_vanishing_order_mul2 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), projective_vanishing_order_pow, projectiveVanishingOrder_inv, projectiveVanishingOrder_inv]
    push_cast
    ring
  have hOrderJSubOne : projectiveVanishingOrder v (jInv2 W / 1728 - 1) =
      2 * projectiveVanishingOrder v W.c₆ - projectiveVanishingOrder v W.Δ - projectiveVanishingOrder v (1728 : F) := by
    rw [hx1, projective_vanishing_order_mul2 v (mul_ne_zero (pow_ne_zero _ hC6NeZero2) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      projective_vanishing_order_mul2 v (pow_ne_zero _ hC6NeZero2) (inv_ne_zero hΔ), projective_vanishing_order_pow, projectiveVanishingOrder_inv, projectiveVanishingOrder_inv]
    push_cast
    ring
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ min (adjustedC4Order v W / 4) (adjustedC6Order v W / 6) by omega)
  have hLe2 := hFourK t (by omega) (by omega)
  unfold localCommonOrder
  simp only [adjustedC4Order, adjustedC6Order] at ha0 hNonneg6 ht hf ⊢
  split_ifs with hCompare
  · rw [ne_eq, ne_eq, valuation_eq_one_iff_order_eq_zero v hNonzero5, valuation_eq_one_iff_order_eq_zero v hJSubOneNe, hMembership,
      hOrderJSubOne] at hCompare
    omega
  · rw [not_or, not_not, not_not, valuation_eq_one_iff_order_eq_zero v hNonzero5, valuation_eq_one_iff_order_eq_zero v hJSubOneNe, hMembership,
      hOrderJSubOne] at hCompare
    omega

end ArithmeticResults
