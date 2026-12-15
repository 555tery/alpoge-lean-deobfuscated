/- Reading edition
Sums local inequalities to bound the normalized common order plus the radical of j/1728
using invariant orders, the tame conductor and a correction at 6.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds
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

private lemma exists_model_not_div_at_succ (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have hUnifNe : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hOrdUnif : projectiveVanishingOrder v ϖ = 1 := by simp [projectiveVanishingOrder, hϖ]
  set N : ℕ := (projectiveVanishingOrder v W.a₁).natAbs + (projectiveVanishingOrder v W.a₂).natAbs + (projectiveVanishingOrder v W.a₃).natAbs +
    (projectiveVanishingOrder v W.a₄).natAbs + (projectiveVanishingOrder v W.a₆).natAbs with hN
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
    · have := key 1 W.a₁ le_rfl (by omega)
      simpa [WeierstrassCurve.variableChange_a₁, hUInv, C] using this
    · have := key 2 W.a₂ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₂, hUInv, C] using this
    · have := key 3 W.a₃ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₃, hUInv, C] using this
    · have := key 4 W.a₄ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₄, hUInv, C] using this
    · have := key 6 W.a₆ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₆, hUInv, C] using this
  · have hDeltaNe12 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [divAt_iff_le_vanishingOrder v hDeltaNe12]
    omega

private lemma model_invariant_orders_nonneg {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hC6Ne3 : W.c₆ ≠ 0) (hW' : IsModelAt2 v W W') (hNotDiv : ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1)) :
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
    exact mul_ne_zero (pow_ne_zero _ hu) hC6Ne3
  obtain ⟨i₄, i₆, hInts⟩ := integralAt_invariants v hint
  have hOrdC4Nonneg := vanishingOrder_nonneg_of_divAt_zero v hC4Ne i₄
  have hOrdC6Nonneg := vanishingOrder_nonneg_of_divAt_zero v hC6Ne i₆
  have hLocalBound := vanishingOrder_nonneg_of_divAt_zero v hDeltaNe12 hInts
  have hle : projectiveVanishingOrder v (C • W).Δ ≤ minDiscOrd2 v W := by
    rw [divAt_iff_le_vanishingOrder v hDeltaNe12] at hNotDiv
    push_cast at hNotDiv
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
  rw [projective_vanishing_order_mul2 v (pow_ne_zero _ hu) hC6Ne3, projective_vanishing_order_pow] at e₆
  push_cast at hDeltaChange e₄ e₆
  have hs : localScaleOrder v W = -projectiveVanishingOrder v ((C.u : F))⁻¹ := by
    unfold localScaleOrder
    omega
  simp only [adjustedC4Order, adjustedC6Order, hs]
  exact ⟨by omega, by omega⟩

private lemma common_order_nonneg {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hC6Ne3 : W.c₆ ≠ 0) : 0 ≤ localCommonOrder v W := by
  obtain ⟨W₀, hWEquiv, hNotDiv⟩ : ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1) :=
    Nat.sInf_mem (exists_model_not_div_at_succ v W hΔ)
  obtain ⟨ha0, hbNe7⟩ := model_invariant_orders_nonneg v hΔ hc₄ hC6Ne3 hWEquiv hNotDiv
  have h1728 := vanishingOrder_natCast_nonneg v 1728 (by norm_num)
  push_cast at h1728
  unfold localCommonOrder
  omega

private lemma local_orders_zero_of_unit_invariants {W : WeierstrassCurve F} (hint : IntegralAt2 v W)
    (hΔ : v.valuation F W.Δ = 1) (h₄ : v.valuation F W.c₄ = 1) (h₆ : v.valuation F W.c₆ = 1)
    (h1728 : v.valuation F (1728 : F) = 1) :
    condExp2 v W = 0 ∧ adjustedC4Order v W = 0 ∧ adjustedC6Order v W = 0 ∧ localCommonOrder v W = 0 := by
  have ho : ∀ y : F, v.valuation F y = 1 → projectiveVanishingOrder v y = 0 := fun y h => by simp [projectiveVanishingOrder, h]
  have hn : minDiscOrd2 v W = 0 := by
    unfold minDiscOrd2
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ W).symm⟩, hint⟩, ?_⟩)
    rw [DivAt2, hΔ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  have hs : localScaleOrder v W = 0 := by simp [localScaleOrder, ho _ hΔ, hn]
  refine ⟨by simp [condExp2, hn], ?_, ?_, ?_⟩
  · simp [adjustedC4Order, hs, ho _ h₄]
  · simp [adjustedC6Order, hs, ho _ h₆]
  · simp [localCommonOrder, adjustedC4Order, adjustedC6Order, hs, ho _ h₄, ho _ h₆, ho _ h1728, hn]

end Local

variable {F : Type} [Field F] [NumberField F]

private lemma finite_valuation_ne_one5 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have hbNe7 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  have hfin : ∀ c : 𝓞 F, c ≠ 0 → {v : HeightOneSpectrum (𝓞 F) | c ∈ v.asIdeal}.Finite :=
    fun c hc => (Ideal.finite_factors (I := Ideal.span {c}) (by simpa using hc)).subset
      fun v hWitness => Ideal.dvd_span_singleton.2 hWitness
  have hUnitVal : ∀ (v : HeightOneSpectrum (𝓞 F)) (c : 𝓞 F), c ∉ v.asIdeal →
      v.valuation F (algebraMap (𝓞 F) F c) = 1 := fun v c hc =>
    le_antisymm (v.valuation_le_one c) (not_lt.1 fun h => hc ((v.valuation_lt_one_iff_mem c).1 h))
  refine ((hfin a ha0).union (hfin b hbNe7)).subset fun v hWitness => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
  exact hWitness (by rw [map_div₀, hUnitVal v a h.1, hUnitVal v b h.2, div_one])

private lemma sum_six_order_log_norm (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∉ T, v.valuation F (6 : F) = 1) :
    ∑ v ∈ T, (projectiveVanishingOrder v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) = finrank ℚ F * log 6 := by
  have hSixNe : (6 : F) ≠ 0 := by norm_num
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  have hnorm : ∀ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-projectiveVanishingOrder v (6 : F)) := by
    intro v
    rw [FinitePlace.norm_embedding', valuation_eq_exp_neg_order v hSixNe,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    have key : ∀ (k : ℤ) (h : WithZero.exp k ≠ 0), Multiplicative.toAdd (WithZero.unzero h) = k :=
      fun k h => rfl
    simp [key]
  have hp := FinitePlace.prod_eq_inv_abs_norm hSixNe
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at hp
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun v hWitness => by
      by_contra h
      exact (Function.mem_mulSupport.1 hWitness) (by rw [hnorm]; simp [projectiveVanishingOrder, hT v h])] at hp
  have hn : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [hn] at hp
  have hLogEq := congrArg Real.log hp
  rw [Real.log_prod fun v _ => by rw [hnorm]; exact (zpow_pos (hpos v) _).ne'] at hLogEq
  simp only [hnorm, Real.log_zpow] at hLogEq
  push_cast at hLogEq
  rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow] at hLogEq
  have e : ∑ v ∈ T, (projectiveVanishingOrder v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      -∑ v ∈ T, (-(projectiveVanishingOrder v (6 : F) : ℝ)) * log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, hLogEq]
  ring

private lemma common_order_add_radical_le (hloc : LocalRadicalOrderBound) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (hC6Ne3 : W.c₆ ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + logarithmicRadical2 (jInv2 W / 1728) ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjustedC4Order v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F +
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjustedC6Order v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + logTameCond2 W + 4 * log 6 := by
  classical
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : jInv2 W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have hx1 : jInv2 W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    rw [jInv2]
    field_simp
    linear_combination (-1 : F) * W.c_relation
  have hJSubOneNe : jInv2 W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact div_ne_zero (pow_ne_zero _ hC6Ne3) (mul_ne_zero h1728 hΔ)
  set x := jInv2 W / 1728 with hx
  let L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 6, 1728, x, x - 1]
  have hS : (⋃ y ∈ {y | y ∈ L},
      {v : HeightOneSpectrum (𝓞 F) | y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite :=
    Set.Finite.biUnion (List.finite_toSet L) fun y _ => by
      by_cases hy : y = 0
      · simp [hy]
      · exact (finite_valuation_ne_one5 hy).subset fun v hWitness => hWitness.2
  set T := hS.toFinset
  have good : ∀ v ∉ T, ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro v hWitness y hy hy0
    by_contra h
    exact hWitness (hS.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, h⟩))
  have hint : ∀ v ∉ T, IntegralAt2 v W := by
    intro v hWitness
    have hd : ∀ y ∈ L, DivAt2 v y 0 := by
      intro y hy
      by_cases hy0 : y = 0
      · simp [DivAt2, hy0]
      · simp [DivAt2, good v hWitness y hy hy0]
    exact ⟨hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]),
      hd _ (by simp [L])⟩
  have hOutsideZero : ∀ v ∉ T, condExp2 v W = 0 ∧ adjustedC4Order v W = 0 ∧ adjustedC6Order v W = 0 ∧
      localCommonOrder v W = 0 := fun v hWitness =>
    local_orders_zero_of_unit_invariants v (hint v hWitness) (good v hWitness _ (by simp [L]) hΔ) (good v hWitness _ (by simp [L]) hc₄)
      (good v hWitness _ (by simp [L]) hC6Ne3) (good v hWitness _ (by simp [L]) h1728)
  have hSixValOne : ∀ v ∉ T, v.valuation F (6 : F) = 1 := fun v hWitness =>
    good v hWitness _ (by simp [L]) (by norm_num)
  have hGoodRed : ∀ v ∉ T, ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := fun v hWitness => by
    rw [not_or, not_not, not_not]
    exact ⟨good v hWitness _ (by simp [L]) hx0, good v hWitness _ (by simp [L]) hJSubOneNe⟩
  have hsupp : ∀ φ : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ T, φ v = 0) →
      ∑ᶠ v, φ v * log (Ideal.absNorm v.asIdeal) = ∑ v ∈ T, φ v * log (Ideal.absNorm v.asIdeal) := by
    intro φ hφ
    refine finsum_eq_sum_of_support_subset _ fun v hWitness => ?_
    by_contra h
    exact (Function.mem_support.1 hWitness) (by simp [hφ v h])
  have hOrderSum := hsupp (fun v => (localCommonOrder v W : ℝ)) fun v hWitness => by simp [(hOutsideZero v hWitness).2.2.2]
  have eA := hsupp (fun v => (adjustedC4Order v W : ℝ)) fun v hWitness => by simp [(hOutsideZero v hWitness).2.1]
  have eB := hsupp (fun v => (adjustedC6Order v W : ℝ)) fun v hWitness => by simp [(hOutsideZero v hWitness).2.2.1]
  have hCondSum := hsupp (fun v => (condExp2 v W : ℝ)) fun v hWitness => by simp [(hOutsideZero v hWitness).1]
  have hHeightEq : logarithmicRadical2 x = (∑ v ∈ T, if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
      log (Ideal.absNorm v.asIdeal : ℝ) else 0) / finrank ℚ F := by
    rw [logarithmicRadical2]
    congr 1
    rw [finsum_congr fun v => finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v hWitness => ?_
    by_contra h
    exact (Function.mem_support.1 hWitness) (ite_eq_right (hGoodRed v h))
  rw [hOrderSum, eA, eB, hHeightEq, logTameCond2, hCondSum]
  have hLocalTerm : ∀ v ∈ T, (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      (adjustedC4Order v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (adjustedC6Order v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (condExp2 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((projectiveVanishingOrder v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have h := hloc F v W hΔ hc₄ hC6Ne3
    rw [← hx] at h
    have hw : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    split_ifs at h ⊢
    · have h' : (localCommonOrder v W : ℝ) + 1 ≤
          (adjustedC4Order v W : ℝ) + adjustedC6Order v W + condExp2 v W + 4 * projectiveVanishingOrder v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (localCommonOrder v W : ℝ) + 0 ≤
          (adjustedC4Order v W : ℝ) + adjustedC6Order v W + condExp2 v W + 4 * projectiveVanishingOrder v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum hLocalTerm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [sum_six_order_log_norm T hSixValOne] at hsum
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h4 : 4 * log 6 = 4 * ((finrank ℚ F : ℝ) * log 6) / finrank ℚ F := by
    field_simp
  rw [h4, ← add_div, ← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem global_estimate_of_local_and_abc : CurveHeightBoundOfLocalEstimates := by
  intro hloc hPairSumEq hTransfer hgcd F _ _ W ε B hΔ hε hEpsSmall hB habc
  have hLogTwoLt : log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have he := Real.exp_one_gt_d9
  have hLogSixLt : log 6 < 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h2]
    nlinarith
  have hLog1728Lt : log 1728 < 9 := by
    have hExpNinePow : Real.exp 9 = Real.exp 1 ^ 9 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), hExpNinePow]
    have hPowLtExp : (2.7 : ℝ) ^ 9 < Real.exp 1 ^ 9 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    norm_num at hPowLtExp ⊢
    linarith
  have hLogSixNonneg : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have hLog1728Nonneg : 0 ≤ log 1728 := Real.log_nonneg (by norm_num)
  have hf : 0 ≤ logTameCond2 W := div_nonneg (finsum_nonneg fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have hCoefNonneg : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  by_cases hc : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0
  · obtain ⟨hc₄, hC6Ne3⟩ := hc
    have hAbc := habc hc₄ hC6Ne3
    obtain ⟨-, h3, h2⟩ := hPairSumEq F W hΔ hc₄ hC6Ne3
    have hn := hgcd F W hΔ hc₄ hC6Ne3
    have hl := common_order_add_radical_le hloc hΔ hc₄ hC6Ne3
    have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F), (localCommonOrder v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
      div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast common_order_nonneg v hΔ hc₄ hC6Ne3)
        (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (localCommonOrder v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = G at hl hG h3 h2 hn
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjustedC4Order v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = A at hl h3
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjustedC6Order v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = wittMat at hl h2
    generalize logarithmicRadical2 (jInv2 W / 1728) = N at hl hAbc
    generalize ht (jInv2 W / 1728) = h at hAbc h3 h2 hn
    generalize logTameCond2 W = f at hl hf ⊢
    generalize naiveCurveHeight2 W = n at hn ⊢
    have e1 : N ≤ (h + G) / 3 + (h + G + log 2) / 2 + f + 4 * log 6 - G := by linarith
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 1 + ε)
    have hEpsGNonneg : 0 ≤ ε * G := mul_nonneg hε.le hG
    have hMulLe65 := mul_le_mul_of_nonneg_left hn hCoefNonneg
    nlinarith
  · have hc' : W.c₄ = 0 ∨ W.c₆ = 0 := by tauto
    have hs := hTransfer F W hΔ hc'
    have hArchLe : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv2 W)‖) ≤ log 1728 := by
      intro σ
      rcases hc' with h | h
      · simp [jInv2, h, hLog1728Nonneg]
      · have hj : jInv2 W = 1728 := by
          rw [jInv2, div_eq_iff hΔ]
          linear_combination (-1 : F) * W.c_relation + W.c₆ * h
        rw [hj, map_ofNat]
        norm_num
    have hArchAvgLe : (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv2 W)‖)) / finrank ℚ F ≤ log 1728 := by
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      rw [div_le_iff₀ hd]
      calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv2 W)‖) ≤ ∑ _σ : F →+* ℂ, log 1728 :=
            Finset.sum_le_sum fun σ _ => hArchLe σ
        _ = log 1728 * finrank ℚ F := by
            rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
            ring
    have hHeightLe : naiveCurveHeight2 W ≤ 5 * logTameCond2 W + 12 * log 6 + log 1728 := by
      rw [naiveCurveHeight2]
      linarith
    generalize logTameCond2 W = f at hf hHeightLe ⊢
    generalize naiveCurveHeight2 W = n at hHeightLe ⊢
    have hMulLe65 := mul_le_mul_of_nonneg_left hHeightLe hCoefNonneg
    have hEpsMulNonneg : 0 ≤ ε * (5 * f + 12 * log 6 + log 1728) := mul_nonneg hε.le (by linarith)
    have hEpsShiftNonneg : 0 ≤ ε * (f + 9 - log 2) := mul_nonneg hε.le (by linarith)
    nlinarith

end ArithmeticResults
