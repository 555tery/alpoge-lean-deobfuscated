/- Reading edition
Combines a height approximation hypothesis, local invariant estimates and the product
formula to bound the maximum of discriminant and j-related quantities in terms of the
conductor.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.NumberField.ProductFormula

@[expose] public section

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

private lemma valuation_eq_one_iff_order_eq_zero {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ projectiveVanishingOrder v x = 0 := by
  rw [valuation_eq_exp_neg_order v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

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
  have hPow27 := vanishingOrder_natCast_nonneg v 27 (by norm_num)
  have h1728 := vanishingOrder_natCast_nonneg v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (projectiveVanishingOrder v) h
  rw [projective_vanishing_order_mul2 v (by norm_num) (by norm_num), projective_vanishing_order_pow] at h'
  push_cast at hPow27 h1728 h'
  constructor <;> omega

private lemma exists_model_not_div_at_succ (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have hVarpiPos : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hOneLeVarpi : projectiveVanishingOrder v ϖ = 1 := by simp [projectiveVanishingOrder, hϖ]
  set N : ℕ := (projectiveVanishingOrder v W.a₁).natAbs + (projectiveVanishingOrder v W.a₂).natAbs + (projectiveVanishingOrder v W.a₃).natAbs +
    (projectiveVanishingOrder v W.a₄).natAbs + (projectiveVanishingOrder v W.a₆).natAbs with hN
  have hc : ϖ ^ N ≠ 0 := pow_ne_zero _ hVarpiPos
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ projectiveVanishingOrder v y → DivAt2 v ((ϖ ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAt2, hy0]
    rw [divAt_iff_le_vanishingOrder v (mul_ne_zero (pow_ne_zero _ hc) hy0), projective_vanishing_order_mul2 v (pow_ne_zero _ hc) hy0,
      projective_vanishing_order_pow, projective_vanishing_order_pow, hOneLeVarpi]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have hCData : ((C.u⁻¹ : Fˣ) : F) = ϖ ^ N := by simp [C]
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
  · have hDeltaAux : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [divAt_iff_le_vanishingOrder v hDeltaAux]
    omega

private lemma minimal_model_invariant_orders {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hC6 : W.c₆ ≠ 0) (hW' : IsModelAt2 v W W') (hMin2 : ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1)) :
    projectiveVanishingOrder v W.Δ = minDiscOrd2 v W + 12 * localScaleOrder v W ∧
      projectiveVanishingOrder v W'.c₄ = adjustedC4Order v W ∧ projectiveVanishingOrder v W'.c₆ = adjustedC6Order v W ∧
      0 ≤ adjustedC4Order v W ∧ 0 ≤ adjustedC6Order v W := by
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hDeltaAux : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have hNormC4 : (C • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ hu) hc₄
  have hNormC6 : (C • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero _ hu) hC6
  obtain ⟨i₄, i₆, hIntC4⟩ := integralAt_invariants v hint
  have hCFourVal := vanishingOrder_nonneg_of_divAt_zero v hNormC4 i₄
  have hCSixVal := vanishingOrder_nonneg_of_divAt_zero v hNormC6 i₆
  have hDiscOrd := vanishingOrder_nonneg_of_divAt_zero v hDeltaAux hIntC4
  have hle : projectiveVanishingOrder v (C • W).Δ ≤ minDiscOrd2 v W := by
    rw [divAt_iff_le_vanishingOrder v hDeltaAux] at hMin2
    push_cast at hMin2
    omega
  have hControl4 : (minDiscOrd2 v W : ℤ) ≤ projectiveVanishingOrder v (C • W).Δ := by
    have hmem : (projectiveVanishingOrder v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [divAt_iff_le_vanishingOrder v hDeltaAux]
      omega
    have := Nat.sInf_le hmem
    rw [← minDiscOrd2] at this
    omega
  have hDisc2 := congrArg (projectiveVanishingOrder v) (WeierstrassCurve.variableChange_Δ W C)
  have e₄ := congrArg (projectiveVanishingOrder v) (WeierstrassCurve.variableChange_c₄ W C)
  have e₆ := congrArg (projectiveVanishingOrder v) (WeierstrassCurve.variableChange_c₆ W C)
  rw [projective_vanishing_order_mul2 v (pow_ne_zero _ hu) hΔ, projective_vanishing_order_pow] at hDisc2
  rw [projective_vanishing_order_mul2 v (pow_ne_zero _ hu) hc₄, projective_vanishing_order_pow] at e₄
  rw [projective_vanishing_order_mul2 v (pow_ne_zero _ hu) hC6, projective_vanishing_order_pow] at e₆
  push_cast at hDisc2 e₄ e₆
  have hs : localScaleOrder v W = -projectiveVanishingOrder v ((C.u : F))⁻¹ := by
    unfold localScaleOrder
    omega
  simp only [adjustedC4Order, adjustedC6Order, hs]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩


end Local

variable {F : Type} [Field F] [NumberField F]

private lemma finite_valuation_ne_one4 (y : F) (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) y).union
    (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹)).subset fun v hWitness => ?_
  rcases lt_or_gt_of_ne hWitness with h | h
  · right
    change 1 < v.valuation F y⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
  · exact Or.inl h

private lemma exists_finite_exceptional_places (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0)
    (h6 : W.c₆ ≠ 0) : ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S,
      minDiscOrd2 v W = 0 ∧ condExp2 v W = 0 ∧ adjustedC4Order v W = 0 ∧ adjustedC6Order v W = 0 ∧
      localCommonOrder v W = 0 ∧ projectiveVanishingOrder v (6 : F) = 0 ∧
      v.valuation F (jInv2 W / 1728) = 1 ∧ v.valuation F (jInv2 W / 1728 - 1) = 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : jInv2 W / 1728 ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero _ h4) hΔ) h1728
  have hx1 : jInv2 W / 1728 - 1 ≠ 0 := by
    have e : jInv2 W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
      rw [jInv2, div_div, div_sub_one (mul_ne_zero hΔ h1728), mul_comm W.Δ]
      congr 1
      linear_combination -W.c_relation
    rw [e]
    exact div_ne_zero (pow_ne_zero _ h6) (mul_ne_zero h1728 hΔ)
  set L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 1728, 6, jInv2 W / 1728,
    jInv2 W / 1728 - 1] with hL
  have hfin : (⋃ y ∈ {y | y ∈ L}, {v : HeightOneSpectrum (𝓞 F) |
      y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite := by
    refine (L.finite_toSet).biUnion fun y _ => ?_
    by_cases hy : y = 0
    · simp [hy]
    · exact (finite_valuation_ne_one4 y hy).subset fun v hWitness => hWitness.2
  refine ⟨hfin.toFinset, fun v hWitness => ?_⟩
  have hu : ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro y hy hy0
    by_contra hNonzero
    exact hWitness (hfin.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, hNonzero⟩))
  have hint : ∀ y ∈ L, DivAt2 v y 0 := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [DivAt2, hy0]
    · simp [DivAt2, hu y hy hy0]
  have o : ∀ y ∈ L, y ≠ 0 → projectiveVanishingOrder v y = 0 := fun y hy hy0 =>
    (valuation_eq_one_iff_order_eq_zero v hy0).1 (hu y hy hy0)
  have hDiscOrd := o W.Δ (by simp [hL]) hΔ
  have K_mul_Co_le_first_aux_constant := o W.c₄ (by simp [hL]) h4
  have no_dvd_two_pow_l_succ := o W.c₆ (by simp [hL]) h6
  have hOrd1728 := o 1728 (by simp [hL]) h1728
  have hSix4 := o 6 (by simp [hL]) (by norm_num)
  have hMin2 : minDiscOrd2 v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    refine ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp [hL]), hint _ (by simp [hL]),
      hint _ (by simp [hL]), hint _ (by simp [hL]), hint _ (by simp [hL])⟩, ?_⟩
    rw [divAt_iff_le_vanishingOrder v hΔ, hDiscOrd]
    norm_num
  have hs : localScaleOrder v W = 0 := by simp [localScaleOrder, hDiscOrd, hMin2]
  refine ⟨hMin2, by simp [condExp2, hMin2], by simp [adjustedC4Order, K_mul_Co_le_first_aux_constant, hs],
    by simp [adjustedC6Order, no_dvd_two_pow_l_succ, hs], by simp [localCommonOrder, adjustedC4Order, adjustedC6Order, K_mul_Co_le_first_aux_constant, no_dvd_two_pow_l_succ, hs, hMin2, hOrd1728],
    hSix4, hu _ (by simp [hL]) hx, hu _ (by simp [hL]) hx1⟩

private lemma unzero_toAdd_eq_log {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma log_finitePlace_norm_eq_neg_order_mul (v : HeightOneSpectrum (𝓞 F)) {c : F} (hc : c ≠ 0) :
    log ‖FinitePlace.embedding v c‖ =
      -((projectiveVanishingOrder v c : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have hWitness : v.valuation F c ≠ 0 := (v.valuation F).ne_zero_iff.mpr hc
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hWitness, NNReal.coe_zpow,
    Real.log_zpow, unzero_toAdd_eq_log hWitness, projectiveVanishingOrder]
  push_cast
  ring

private lemma finprod_finitePlace_norms {c : F} (hc : c ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v c‖ =
        |(Algebra.norm ℚ c : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖) =
      (fun w : FinitePlace F => w c) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v c).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hc).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w c)
    rw [FinitePlace.prod_eq_inv_abs_norm hc] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma finsum_order_log_norm {c : F} (hc : c ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (projectiveVanishingOrder v c : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (projectiveVanishingOrder v c : ℝ) * log (Ideal.absNorm v.asIdeal) =
        log |(Algebra.norm ℚ c : ℝ)| := by
  obtain ⟨hfin, hProdBound⟩ := finprod_finitePlace_norms hc
  have hFun : (fun v : HeightOneSpectrum (𝓞 F) =>
      (projectiveVanishingOrder v c : ℝ) * log (Ideal.absNorm v.asIdeal)) =
      fun v => -log ‖FinitePlace.embedding v c‖ := by
    funext v
    rw [log_finitePlace_norm_eq_neg_order_mul v hc, neg_neg]
  rw [hFun]
  refine ⟨hfin.subset fun v hWitness => ?_, ?_⟩
  · intro h1
    apply hWitness
    simp [show ‖FinitePlace.embedding v c‖ = 1 from h1]
  · rw [finsum_neg_distrib, ← Real.log_finprod fun v =>
      norm_pos_iff.mpr ((map_ne_zero _).mpr hc), hProdBound, Real.log_inv, neg_neg]

private lemma one_le_order_nat_cast_of_valuation_ne_one (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (hm : 0 < m)
    (h : v.valuation F (m : F) ≠ 1) : 1 ≤ projectiveVanishingOrder v (m : F) := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h0 := vanishingOrder_natCast_nonneg v m hm0
  have h1 : projectiveVanishingOrder v (m : F) ≠ 0 := fun h' => h ((valuation_eq_one_iff_order_eq_zero v hm0).2 h')
  omega

private lemma sum_natCast_order_log_norm_le (m : ℕ) (hm : 0 < m) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, (projectiveVanishingOrder v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * log m := by
  classical
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨hfin, hsum⟩ := finsum_order_log_norm hm0
  have hnorm : (Algebra.norm ℚ (m : F) : ℝ) = (m : ℝ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
    push_cast
    rfl
  rw [hnorm, abs_of_nonneg (by positivity), Real.log_pow] at hsum
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F),
      0 ≤ (projectiveVanishingOrder v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    refine mul_nonneg (by exact_mod_cast vanishingOrder_natCast_nonneg v m hm0) (Real.log_nonneg ?_)
    have : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  rw [← hsum, finsum_eq_sum_of_support_subset _ (s := S ∪ hfin.toFinset)
    (fun v hWitness => Finset.mem_union_right _ (hfin.mem_toFinset.2 hWitness))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun v _ _ => hnn v)

private lemma logHeight_one_1728_le : Height.logHeight₁ (1728 : F) ≤ finrank ℚ F * log 1728 := by
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range 1728) (fun _ => (1 : F))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero] at h
  rw [totalWeight_eq_finrank] at h
  push_cast at h
  exact h

private lemma height_sub_log_le_height_div_1728 (y : F) : ht y - log 1728 ≤ ht (y / 1728) := by
  have h := Height.logHeight₁_mul_le (1728 : F) (y / 1728)
  rw [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0)] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h1 := logHeight_one_1728_le (F := F)
  unfold ht
  rw [sub_le_iff_le_add, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

private lemma logarithmicRadical_neg_one_le : logarithmicRadical2 (-1 : F) ≤ log 2 := by
  have h2 : ((2 : ℕ) : F) ≠ 0 := by norm_num
  set T := (finite_valuation_ne_one4 ((2 : ℕ) : F) h2).toFinset
  have hLevelSet : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1} = {v | v.valuation F ((2 : ℕ) : F) ≠ 1} := by
    ext v
    have : (-1 - 1 : F) = -((2 : ℕ) : F) := by norm_num
    simp [this, Valuation.map_neg]
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1), log (Ideal.absNorm v.asIdeal)) =
      ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) := by
    change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1}, log (Ideal.absNorm v.asIdeal)) = _
    rw [hLevelSet]
    exact finsum_mem_eq_finite_toFinset_sum _ _
  have hle : ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ T, (projectiveVanishingOrder v ((2 : ℕ) : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    refine Finset.sum_le_sum fun v hWitness => ?_
    have hv' : v.valuation F ((2 : ℕ) : F) ≠ 1 := by simpa [T] using hWitness
    have h1 : (1 : ℝ) ≤ projectiveVanishingOrder v ((2 : ℕ) : F) := by
      exact_mod_cast one_le_order_nat_cast_of_valuation_ne_one v 2 (by norm_num) hv'
    nlinarith [Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal)]
  have hS := sum_natCast_order_log_norm_le (F := F) 2 (by norm_num) T
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logarithmicRadical2
  rw [hsum, div_le_iff₀ hd]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hS
  linarith

private lemma max_disc_j_bound_of_estimates (ε E h G I hFamily7 ValuationLinearCoordinates squareSite O D J : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 5)
    (hG : 0 ≤ G) (hO : O ≤ log 6) (hloc : I + G ≤ hFamily7 + ValuationLinearCoordinates + squareSite + 4 * O) (hD : D ≤ h + G)
    (hA : 3 * hFamily7 ≤ h + G) (hB : 2 * ValuationLinearCoordinates ≤ h + G + log 2) (hApprox : h ≤ (1 + ε) * I + E)
    (hIndexJ : J ≤ h) (hlog : log 2 / 2 + 4 * log 6 ≤ 8) :
    (1 - 5 * ε) / 6 * max D J ≤ (1 + ε) * (squareSite + 8) + E := by
  have hmax : max D J ≤ h + G := max_le hD (by linarith)
  have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : 0 ≤ 1 + ε := by linarith
  have key : (1 - 5 * ε) / 6 * (h + G) ≤ (1 + ε) * (squareSite + 8) + E := by
    nlinarith [mul_le_mul_of_nonneg_left hloc h1, mul_le_mul_of_nonneg_left hA h1,
      mul_le_mul_of_nonneg_left hB h1, mul_le_mul_of_nonneg_left hO h1,
      mul_le_mul_of_nonneg_left hlog h1, mul_nonneg hε0.le hG]
  exact (mul_le_mul_of_nonneg_left hmax hc).trans key

private lemma half_log_two_add_four_log_six_le : log 2 / 2 + 4 * log 6 ≤ 8 := by
  have h2 := Real.log_two_lt_d9
  have hPow98 : log (9 / 8) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hGrowth : log 9 = 3 * log 2 + log (9 / 8) := by
    rw [show (9 : ℝ) = 2 ^ 3 * (9 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have h3 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h6 : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  nlinarith

theorem disc_j_height_bound_of_aux : UniformAbcImpliesJointEstimate := by
  intro d ε A hε0 hε hApprox hL4 hZNonneg2 hJAux5 F _ _ hd W hΔ
  have hlog := half_log_two_add_four_log_six_le
  have hLogTwo3 : 0 < log 2 := Real.log_pos (by norm_num)
  have hLogLePow2 : log 2 ≤ log 6 := Real.log_le_log (by norm_num) (by norm_num)
  have hdPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hwt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have hCf : 0 ≤ logTameCond2 W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _) (hwt v)) hdPos.le
  by_cases homogeneous_eq_span_variable_pow : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := hJAux5 F W hΔ homogeneous_eq_span_variable_pow
    have hE : -((1 + ε) * log 2) ≤ A * (1 + log |(discr F : ℝ)|) := by
      have h1 := hApprox F hd (-1) (by norm_num) (by norm_num)
      have h0 : ht (-1 : F) = 0 := by simp [ht, Height.logHeight₁_neg]
      have h2 := logarithmicRadical_neg_one_le (F := F)
      nlinarith
    have hIndexJ : ht (jInv2 W) - log 1728 ≤ 0 := by
      rcases homogeneous_eq_span_variable_pow with h4 | h6
      · have : jInv2 W = 0 := by simp [jInv2, h4]
        rw [this]
        simp [ht, Real.log_nonneg]
      · have : jInv2 W = 1728 := by
          unfold jInv2
          rw [div_eq_iff hΔ]
          linear_combination -(W.c_relation) + W.c₆ * h6
        have h := height_sub_log_le_height_div_1728 (1728 : F)
        rw [this]
        rw [div_self (by norm_num)] at h
        simpa [ht] using h
    have hM : max (logMinDisc2 W) (ht (jInv2 W) - log 1728) ≤ 5 * logTameCond2 W + 12 * log 6 :=
      max_le hS (by linarith)
    have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
    refine (mul_le_mul_of_nonneg_left hM hc).trans ?_
    nlinarith [mul_nonneg hε0.le hCf, mul_nonneg hε0.le (hLogTwo3.le.trans hLogLePow2),
      mul_nonneg hε0.le hLogTwo3.le]
  simp only [not_or] at homogeneous_eq_span_variable_pow
  obtain ⟨h4, h6⟩ := homogeneous_eq_span_variable_pow
  have hx0 : jInv2 W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) (by norm_num)
  have hxLower : jInv2 W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    unfold jInv2
    field_simp
    linear_combination -W.c_relation
  have hx1 : jInv2 W / 1728 ≠ 1 := by
    intro h
    rw [h, sub_self] at hxLower
    exact div_ne_zero (pow_ne_zero 2 h6) (mul_ne_zero (by norm_num) hΔ) hxLower.symm
  have hApproxAt := hApprox F hd _ hx0 hx1
  obtain ⟨hD, hA, hB⟩ := hZNonneg2 F W hΔ h4 h6
  obtain ⟨S, hS⟩ := exists_finite_exceptional_places W hΔ h4 h6
  have conv : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ S, f v = 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v hWitness => by
      by_contra h
      exact hWitness (hf v h)
  have hCongr3 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ adjustedC4Order v W ∧ 0 ≤ adjustedC6Order v W := by
    intro v
    obtain ⟨W₀, hWZero, hMin2⟩ : ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1) :=
      Nat.sInf_mem (exists_model_not_div_at_succ v W hΔ)
    obtain ⟨-, -, -, ha0, hNonneg6⟩ := minimal_model_invariant_orders v hΔ h4 h6 hWZero hMin2
    exact ⟨ha0, hNonneg6⟩
  have hg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ localCommonOrder v W := by
    intro v
    have h1728 := (order_1728_nonneg_and_le v).1
    have := hCongr3 v
    unfold localCommonOrder
    omega
  have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast hg v) (hwt v)) hdPos.le
  have hO : (∑ v ∈ S, (projectiveVanishingOrder v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      log 6 := by
    have h := sum_natCast_order_log_norm_le (F := F) 6 (by norm_num) S
    push_cast at h
    rw [div_le_iff₀ hdPos]
    linarith
  have key : ∀ v ∈ S, ((if v.valuation F (jInv2 W / 1728) ≠ 1 ∨
        v.valuation F (jInv2 W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal)) ≤
      (adjustedC4Order v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (adjustedC6Order v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (condExp2 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((projectiveVanishingOrder v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have hl := hL4 F v W hΔ h4 h6
    have hw := hwt v
    split_ifs at hl ⊢
    · have h' : ((localCommonOrder v W : ℤ) : ℝ) + 1 ≤ (adjustedC4Order v W : ℝ) + adjustedC6Order v W +
          (condExp2 v W : ℝ) + 4 * (projectiveVanishingOrder v (6 : F) : ℝ) := by exact_mod_cast hl
      nlinarith
    · have h' : ((localCommonOrder v W : ℤ) : ℝ) ≤ (adjustedC4Order v W : ℝ) + adjustedC6Order v W +
          (condExp2 v W : ℝ) + 4 * (projectiveVanishingOrder v (6 : F) : ℝ) := by exact_mod_cast (by simpa using hl)
      nlinarith
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have rowEquiv : logarithmicRadical2 (jInv2 W / 1728) = (∑ v ∈ S, if v.valuation F (jInv2 W / 1728) ≠ 1 ∨
      v.valuation F (jInv2 W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) /
      finrank ℚ F := by
    unfold logarithmicRadical2
    congr 1
    rw [conv]
    · exact Finset.sum_congr rfl fun v _ => finsum_eq_if
    · intro v hWitness
      obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hS v hWitness
      rw [finsum_eq_if]
      simp [h1, h2]
  have hGEq := conv (fun v => (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v hWitness => by simp [(hS v hWitness).2.2.2.2.1]
  have eA := conv (fun v => (adjustedC4Order v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v hWitness => by simp [(hS v hWitness).2.2.1]
  have eB := conv (fun v => (adjustedC6Order v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v hWitness => by simp [(hS v hWitness).2.2.2.1]
  have hEvalAux7 := conv (fun v => (condExp2 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v hWitness => by simp [(hS v hWitness).2.1]
  have hloc : logarithmicRadical2 (jInv2 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjustedC4Order v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjustedC6Order v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F + logTameCond2 W +
        4 * ((∑ v ∈ S, (projectiveVanishingOrder v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) := by
    rw [rowEquiv, hGEq, eA, eB, logTameCond2, hEvalAux7, mul_div_assoc', ← add_div, ← add_div,
      ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hsum hdPos.le
  exact max_disc_j_bound_of_estimates ε _ _ _ _ _ _ _ _ _ _ hε0 hε hG hO hloc hD hA hB hApproxAt
    (height_sub_log_le_height_div_1728 _) hlog

end ArithmeticResults
