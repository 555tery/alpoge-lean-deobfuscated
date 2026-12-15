/- Reading edition
Combines local minimal discriminant bounds for curves with vanishing c4 or c6 with the
weighted sum of orders of 6 to obtain a global conductor estimate.
-/

module

public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.NumberTheory.NumberField.ProductFormula

public section

namespace ArithmeticResults

open IsDedekindDomain NumberField Real Module WeierstrassCurve

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma valuation_eq_exp_neg_order2 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-projectiveVanishingOrder v x) := by
  rw [projectiveVanishingOrder, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma divAt_iff_le_order {x : F} (hx : x ≠ 0) (n : ℕ) :
    DivAt2 v x n ↔ (n : ℤ) ≤ projectiveVanishingOrder v x := by
  rw [DivAt2, valuation_eq_exp_neg_order2 v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma order_mul4 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder v (x * y) = projectiveVanishingOrder v x + projectiveVanishingOrder v y := by
  simp only [projectiveVanishingOrder, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma order_pow2 (x : F) (k : ℕ) : projectiveVanishingOrder v (x ^ k) = k * projectiveVanishingOrder v x := by
  simp only [projectiveVanishingOrder, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma order_zpow (x : F) (k : ℤ) : projectiveVanishingOrder v (x ^ k) = k * projectiveVanishingOrder v x := by
  simp only [projectiveVanishingOrder, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private lemma order_inv (x : F) : projectiveVanishingOrder v x⁻¹ = -projectiveVanishingOrder v x := by
  simp only [projectiveVanishingOrder, map_inv₀, WithZero.log_inv]

private lemma order_neg2 (x : F) : projectiveVanishingOrder v (-x) = projectiveVanishingOrder v x := by
  simp only [projectiveVanishingOrder, Valuation.map_neg]

private lemma vanishingOrder_natCast_nonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ projectiveVanishingOrder v (k : F) := by
  have h : v.valuation F (k : F) ≤ 1 := by
    simpa using v.valuation_le_one (K := F) (k : 𝓞 F)
  rw [valuation_eq_exp_neg_order2 v hk, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma order_six_nonneg : 0 ≤ projectiveVanishingOrder v (6 : F) := by
  simpa using vanishingOrder_natCast_nonneg v 6 (by norm_num)

private lemma order_le_of_mul_eq_six_pow_twelve (k m : ℕ) (h : (k : F) * m = 6 ^ 12) :
    projectiveVanishingOrder v (k : F) ≤ 12 * projectiveVanishingOrder v (6 : F) := by
  have h6 : (6 : F) ^ 12 ≠ 0 := by norm_num
  rw [← h] at h6
  have hk : (k : F) ≠ 0 := left_ne_zero_of_mul h6
  have hm : (m : F) ≠ 0 := right_ne_zero_of_mul h6
  have e := congrArg (projectiveVanishingOrder v) h
  rw [order_mul4 v hk hm, order_pow2] at e
  have := vanishingOrder_natCast_nonneg v m hm
  push_cast at e
  linarith

private lemma divAt_zero_iff_mem_integer2 (x : F) : DivAt2 v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAt2, Valuation.mem_integer_iff]

private lemma integral_c4_and_discriminant {W : WeierstrassCurve F} (h : IntegralAt2 v W) :
    DivAt2 v W.c₄ 0 ∧ DivAt2 v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [divAt_zero_iff_mem_integer2] at h₁ h₂ h₃ h₄ h₆
  rw [divAt_zero_iff_mem_integer2, divAt_zero_iff_mem_integer2]
  let W₀ : WeierstrassCurve (v.valuation F).integer :=
    ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.Δ.2⟩

private lemma minDiscOrd_le_model_order {W W' : WeierstrassCurve F} (hW' : IsModelAt2 v W W')
    (hDeltaAux : W'.Δ ≠ 0) (h0 : 0 ≤ projectiveVanishingOrder v W'.Δ) : (minDiscOrd2 v W : ℤ) ≤ projectiveVanishingOrder v W'.Δ := by
  have hmem : (projectiveVanishingOrder v W'.Δ).toNat ∈
      {n : ℕ | ∃ W'', IsModelAt2 v W W'' ∧ ¬ DivAt2 v W''.Δ (n + 1)} := by
    refine ⟨W', hW', ?_⟩
    rw [divAt_iff_le_order v hDeltaAux]
    omega
  have := Nat.sInf_le hmem
  rw [← minDiscOrd2] at this
  omega

end Local


private lemma short_weierstrass_scaling {K : Type*} [Field K] (W : WeierstrassCurve K) (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {c : K} (hc : c ≠ 0) :
    let C : VariableChange K := ⟨(Units.mk0 c hc)⁻¹, 0, 0, 0⟩
    (C • W).a₁ = 0 ∧ (C • W).a₂ = 0 ∧ (C • W).a₃ = 0 ∧ (C • W).a₄ = c ^ 4 * W.a₄ ∧
      (C • W).a₆ = c ^ 6 * W.a₆ ∧ (C • W).Δ = c ^ 12 * W.Δ := by
  intro C
  simp [C, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_Δ, h₁, h₂, h₃]

section Model

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma exists_exceptional_model_order_le (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    ∃ W', IsModelAt2 v W W' ∧ W'.Δ ≠ 0 ∧ 0 ≤ projectiveVanishingOrder v W'.Δ ∧
      projectiveVanishingOrder v W'.Δ ≤ 10 + 12 * projectiveVanishingOrder v (6 : F) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  obtain ⟨C₀, hC₀⟩ := W.exists_variableChange_isShortNF
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have hVarpiPos : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hOneLeVarpi : projectiveVanishingOrder v ϖ = 1 := by simp [projectiveVanishingOrder, hϖ]
  have hAux4 : ((C₀.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hIsUnit2 : (C₀ • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hAux4) hΔ
  have e₄ : (C₀ • W).c₄ = -48 * (C₀ • W).a₄ := c₄_of_isShortNF (W := C₀ • W)
  have e₆ : (C₀ • W).c₆ = -864 * (C₀ • W).a₆ := c₆_of_isShortNF (W := C₀ • W)
  have hDisc2 : (C₀ • W).Δ = -16 * (4 * (C₀ • W).a₄ ^ 3 + 27 * (C₀ • W).a₆ ^ 2) :=
    Δ_of_isShortNF (W := C₀ • W)
  have f₄ : (C₀ • W).c₄ = ((C₀.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄ := variableChange_c₄ W C₀
  have f₆ : (C₀ • W).c₆ = ((C₀.u⁻¹ : Fˣ) : F) ^ 6 * W.c₆ := variableChange_c₆ W C₀
  obtain ⟨h₁, h₂, h₃⟩ := hC₀
  have hc : ∀ m : ℤ, (ϖ ^ m)⁻¹ ≠ 0 := fun m => inv_ne_zero (zpow_ne_zero m hVarpiPos)
  have hSpecialization9 : ∀ m : ℤ, projectiveVanishingOrder v (ϖ ^ m)⁻¹ = -m := by
    intro m
    rw [order_inv, order_zpow, hOneLeVarpi, mul_one]
  have hImported : ∀ m : ℤ, IsModelAt2 v W
      ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) ↔
      IntegralAt2 v ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) := by
    intro m
    exact ⟨fun h => h.2, fun h => ⟨⟨_, (mul_smul _ _ _).symm⟩, h⟩⟩
  rcases hj with h4 | h6
  · have haFour : (C₀ • W).a₄ = 0 := by
      have : (-48 : F) * (C₀ • W).a₄ = 0 := by rw [← e₄, f₄, h4, mul_zero]
      simpa using this
    have haSix : (C₀ • W).a₆ ≠ 0 := by
      intro h
      apply hIsUnit2
      rw [hDisc2, haFour, h]
      ring
    set m : ℤ := projectiveVanishingOrder v (C₀ • W).a₆ / 6
    obtain ⟨s₁, s₂, s₃, s₄, s₆, hScaleSpec10⟩ := short_weierstrass_scaling (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have hProduct2 : W'.a₆ ≠ 0 := by
      rw [s₆]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) haSix
    have no_dvd_two_pow_l_succ : projectiveVanishingOrder v W'.a₆ = -6 * m + projectiveVanishingOrder v (C₀ • W).a₆ := by
      rw [s₆, order_mul4 v (pow_ne_zero _ (hc m)) haSix, order_pow2, hSpecialization9]
      push_cast
      ring
    have hDiscEq : W'.Δ = -(((432 : ℕ) : F) * W'.a₆ ^ 2) := by
      rw [hScaleSpec10, s₆, hDisc2, haFour]
      push_cast
      ring
    have hDeltaAux : W'.Δ ≠ 0 := by
      rw [hDiscEq]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hProduct2))
    have hDiscOrd : projectiveVanishingOrder v W'.Δ = projectiveVanishingOrder v ((432 : ℕ) : F) + 2 * projectiveVanishingOrder v W'.a₆ := by
      rw [hDiscEq, order_neg2, order_mul4 v (by norm_num) (pow_ne_zero _ hProduct2),
        order_pow2]
      push_cast
      ring
    have hOrd432 := order_le_of_mul_eq_six_pow_twelve v 432 5038848 (by norm_num)
    have hOrd432Nonneg := vanishingOrder_natCast_nonneg v 432 (by norm_num)
    refine ⟨W', (hImported m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, hDeltaAux, by omega, by omega⟩
    · rw [s₁]; simp [DivAt2]
    · rw [s₂]; simp [DivAt2]
    · rw [s₃]; simp [DivAt2]
    · rw [s₄, haFour, mul_zero]; simp [DivAt2]
    · rw [divAt_iff_le_order v hProduct2]
      omega
  · have haSix : (C₀ • W).a₆ = 0 := by
      have : (-864 : F) * (C₀ • W).a₆ = 0 := by rw [← e₆, f₆, h6, mul_zero]
      simpa using this
    have haFour : (C₀ • W).a₄ ≠ 0 := by
      intro h
      apply hIsUnit2
      rw [hDisc2, haSix, h]
      ring
    set m : ℤ := projectiveVanishingOrder v (C₀ • W).a₄ / 4
    obtain ⟨s₁, s₂, s₃, s₄, s₆, hScaleSpec10⟩ := short_weierstrass_scaling (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have hFour2 : W'.a₄ ≠ 0 := by
      rw [s₄]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) haFour
    have K_mul_Co_le_first_aux_constant : projectiveVanishingOrder v W'.a₄ = -4 * m + projectiveVanishingOrder v (C₀ • W).a₄ := by
      rw [s₄, order_mul4 v (pow_ne_zero _ (hc m)) haFour, order_pow2, hSpecialization9]
      push_cast
      ring
    have hDiscEq : W'.Δ = -(((64 : ℕ) : F) * W'.a₄ ^ 3) := by
      rw [hScaleSpec10, s₄, hDisc2, haSix]
      push_cast
      ring
    have hDeltaAux : W'.Δ ≠ 0 := by
      rw [hDiscEq]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hFour2))
    have hDiscOrd : projectiveVanishingOrder v W'.Δ = projectiveVanishingOrder v ((64 : ℕ) : F) + 3 * projectiveVanishingOrder v W'.a₄ := by
      rw [hDiscEq, order_neg2, order_mul4 v (by norm_num) (pow_ne_zero _ hFour2),
        order_pow2]
      push_cast
      ring
    have hOrd64 := order_le_of_mul_eq_six_pow_twelve v 64 34012224 (by norm_num)
    have hOrd64Nonneg := vanishingOrder_natCast_nonneg v 64 (by norm_num)
    refine ⟨W', (hImported m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, hDeltaAux, by omega, by omega⟩
    · rw [s₁]; simp [DivAt2]
    · rw [s₂]; simp [DivAt2]
    · rw [s₃]; simp [DivAt2]
    · rw [divAt_iff_le_order v hFour2]
      omega
    · rw [s₆, haSix, mul_zero]; simp [DivAt2]

end Model

section Conductor

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma exceptional_condExp_eq_two (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) (h0 : minDiscOrd2 v W ≠ 0) : condExp2 v W = 2 := by
  unfold condExp2
  split_ifs with h1 h2
  · exact absurd h1 h0
  swap
  · rfl
  exfalso
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hnc⟩ := h2
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rcases hj with h4 | h6
  · apply hnc
    rw [variableChange_c₄, h4, mul_zero]
    simp [DivAt2]
  · have hProduct2 : (C • W).c₆ = 0 := by rw [variableChange_c₆, h6, mul_zero]
    have hDeltaAux : (C • W).Δ ≠ 0 := by
      rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero     _ hu) hΔ
    have hNormC4 : (C • W).c₄ ≠ 0 := by
      intro h
      apply hnc
      rw [h]
      simp [DivAt2]
    obtain ⟨i₄, hIntC4⟩ := integral_c4_and_discriminant      v hint
    rw [divAt_iff_le_order v hNormC4] at            i₄ hnc
    rw [divAt_iff_le_order v hDeltaAux] at            hIntC4
    have rel : (1728 : F) * (C • W).Δ    = (C • W).c₄ ^ 3 := by
      rw [c_relation, hProduct2]
      ring
    have e := congrArg (projectiveVanishingOrder v) rel
    rw [order_mul4 v (by norm_num)          hDeltaAux, order_pow2] at e
    have hOrd1728 : 0 ≤ projectiveVanishingOrder v (1728 : F) := by
      simpa using vanishingOrder_natCast_nonneg                v 1728 (by norm_num)
    have hle := minDiscOrd_le_model_order v                ⟨⟨C, rfl⟩, hint⟩ hDeltaAux (by simpa using hIntC4)
    push_cast at i₄ hnc hIntC4 e
    omega

private lemma exceptional_minDiscOrd_le (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    (minDiscOrd2 v W : ℤ) ≤ 5 * condExp2 v W + 12 * projectiveVanishingOrder v (6 : F) := by
  have h6 := order_six_nonneg v
  by_cases h0 : minDiscOrd2 v W = 0
  · rw [h0]
    push_cast
    omega
  · rw [exceptional_condExp_eq_two v W hΔ hj h0]
    obtain ⟨W', hW', hDeltaAux, hpos, hle⟩ := exists_exceptional_model_order_le v W hΔ hj
    have := minDiscOrd_le_model_order v hW' hDeltaAux hpos
    push_cast
    omega

end Conductor

section ProductFormula

variable {F : Type} [Field F] [NumberField F]

private lemma unzero_toAdd_eq_log2 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma log_norm_eq_neg_order_mul_log_norm (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.log ‖FinitePlace.embedding v x‖ =
      -((projectiveVanishingOrder v x : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) := by
  have hWitness : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hWitness, NNReal.coe_zpow,
    Real.log_zpow, unzero_toAdd_eq_log2 hWitness, projectiveVanishingOrder]
  push_cast
  ring

private lemma weighted_order_sum_six :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (projectiveVanishingOrder v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * Real.log 6 := by
  have h6 : (6 : F) ≠ 0 := by norm_num
  have hFun : (fun v : HeightOneSpectrum (𝓞 F) =>
      (projectiveVanishingOrder v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) =
      fun v => -Real.log ‖FinitePlace.embedding v (6 : F)‖ := by
    funext v
    rw [log_norm_eq_neg_order_mul_log_norm v h6, neg_neg]
  have hProdBound : ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      |(Algebra.norm ℚ (6 : F) : ℝ)|⁻¹ := by
    have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w (6 : F))
    rw [FinitePlace.prod_eq_inv_abs_norm h6] at h
    push_cast at h
    rw [← h]
    exact finprod_congr fun v => FinitePlace.equivHeightOneSpectrum_symm_apply v (6 : F)
  have hnorm : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [hFun, finsum_neg_distrib, ← Real.log_finprod fun v =>
    norm_pos_iff.mpr ((map_ne_zero _).mpr h6), hProdBound, hnorm, Real.log_inv, neg_neg]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_pow]

end ProductFormula

theorem exceptional_j_discriminant_bound : ExceptionalJDiscriminantBound := by
  intro F _ _ W hΔ hj
  classical
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set n : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (minDiscOrd2 v W : ℝ) * L v with hn
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (condExp2 v W : ℝ) * L v with hf
  set o : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (projectiveVanishingOrder v (6 : F) : ℝ) * L v with ho
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hLBound : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  have hfNeZero2 : ∀ v, 0 ≤ f v := fun v => mul_nonneg (Nat.cast_nonneg _) (hLBound v)
  have hONonneg : ∀ v, 0 ≤ o v := fun v =>
    mul_nonneg (Int.cast_nonneg (order_six_nonneg v)) (hLBound v)
  have hPoint4 : ∀ v, n v ≤ 5 * f v + 12 * o v := by
    intro v
    have h := exceptional_minDiscOrd_le v W hΔ hj
    have h' : (minDiscOrd2 v W : ℝ) ≤ 5 * (condExp2 v W : ℝ) + 12 * (projectiveVanishingOrder v (6 : F) : ℝ) := by
      exact_mod_cast h
    simp only [hn, hf, ho]
    nlinarith [hLBound v]
  have hO : ∑ᶠ v, o v = finrank ℚ F * Real.log 6 := weighted_order_sum_six
  have hLogSixLe : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have key : ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := by
    by_cases hfin : (Function.support n).Finite
    · have hSuppFinite2 : (Function.support o).Finite := by
        by_contra h
        rw [finsum_of_infinite_support h] at hO
        exact (mul_pos hd hLogSixLe).ne' hO.symm
      have hsub : Function.support f ⊆ Function.support n := by
        intro v hWitness
        simp only [Function.mem_support, hf, hn, ne_eq, mul_eq_zero, not_or] at hWitness ⊢
        refine ⟨fun h => hWitness.1 ?_, hWitness.2⟩
        have h0 : minDiscOrd2 v W = 0 := by exact_mod_cast h
        simp [condExp2, h0]
      set s := hfin.toFinset ∪ hSuppFinite2.toFinset
      have en : ∑ᶠ v, n v = ∑ v ∈ s, n v :=
        finsum_eq_sum_of_support_subset n (by simp [s])
      have hEq6 : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
        finsum_eq_sum_of_support_subset f (fun v hWitness => by simpa [s] using Or.inl (hsub hWitness))
      have hPt : ∑ᶠ v, o v = ∑ v ∈ s, o v :=
        finsum_eq_sum_of_support_subset o (by simp [s])
      rw [en, hEq6, ← hO, hPt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => hPoint4 v
    · rw [finsum_of_infinite_support hfin]
      have := finsum_nonneg hfNeZero2
      positivity
  unfold logMinDisc2 logTameCond2
  rw [div_le_iff₀ hd]
  calc ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := key
    _ = (5 * ((∑ᶠ v, f v) / finrank ℚ F) + 12 * Real.log 6) * finrank ℚ F := by
      field_simp

end ArithmeticResults
