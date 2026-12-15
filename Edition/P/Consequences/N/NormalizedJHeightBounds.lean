/- Reading edition
Combines local orders of j/1728 and j/1728 − 1 with finite-place height estimates to bound
the minimal discriminant and adjusted invariant orders.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module Height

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

private lemma projectiveVanishingOrder_neg (x : F) : projectiveVanishingOrder v (-x) = projectiveVanishingOrder v x := by
  simp only [projectiveVanishingOrder, Valuation.map_neg]

private lemma valuation_eq_one_iff_order_eq_zero {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ projectiveVanishingOrder v x = 0 := by
  rw [valuation_eq_exp_neg_order v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma vanishingOrder_nonneg_of_divAt_zero {x : F} (hx : x ≠ 0) (h : DivAt2 v x 0) : 0 ≤ projectiveVanishingOrder v x := by
  simpa using (divAt_iff_le_vanishingOrder v hx 0).1 h

private lemma vanishingOrder_natCast_nonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ projectiveVanishingOrder v (k : F) := by
  refine vanishingOrder_nonneg_of_divAt_zero v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAt2] using h

private lemma min_order_le_order_sub {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (projectiveVanishingOrder v x) (projectiveVanishingOrder v y) ≤ projectiveVanishingOrder v (x - y) := by
  have h := Valuation.map_sub (v.valuation F) x y
  rw [valuation_eq_exp_neg_order v hx, valuation_eq_exp_neg_order v hy, valuation_eq_exp_neg_order v hxy] at h
  rcases le_max_iff.1 h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega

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

private lemma disc_order_eq_min_add_twelve_mul {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    projectiveVanishingOrder v W.Δ = minDiscOrd2 v W + 12 * localScaleOrder v W := by
  obtain ⟨W', hW', hMin2⟩ : ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1) :=
    Nat.sInf_mem (exists_model_not_div_at_succ v W hΔ)
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hDeltaNe12 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have hDiscOrd : 0 ≤ projectiveVanishingOrder v (C • W).Δ := by
    refine vanishingOrder_nonneg_of_divAt_zero v hDeltaNe12 ?_
    obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hint
    have hmem : ∀ y : F, DivAt2 v y 0 → y ∈ (v.valuation F).integer := fun y h => by
      simpa [DivAt2, Valuation.mem_integer_iff] using h
    let W₀ : WeierstrassCurve (v.valuation F).integer :=
      ⟨⟨_, hmem _ h₁⟩, ⟨_, hmem _ h₂⟩, ⟨_, hmem _ h₃⟩, ⟨_, hmem _ h₄⟩, ⟨_, hmem _ h₆⟩⟩
    have hW : W₀.map (v.valuation F).integer.subtype = C • W := by
      ext <;> rfl
    have := W₀.Δ.2
    rw [Valuation.mem_integer_iff] at this
    simpa [DivAt2, ← hW, WeierstrassCurve.map_Δ] using this
  have hle : projectiveVanishingOrder v (C • W).Δ ≤ minDiscOrd2 v W := by
    rw [divAt_iff_le_vanishingOrder v hDeltaNe12] at hMin2
    push_cast at hMin2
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
  rw [projective_vanishing_order_mul2 v (pow_ne_zero _ hu) hΔ, projective_vanishing_order_pow] at hDeltaChange
  push_cast at hDeltaChange
  unfold localScaleOrder
  omega

private lemma vanishingOrder_1728_nonneg : 0 ≤ projectiveVanishingOrder v (1728 : F) := by
  exact_mod_cast vanishingOrder_natCast_nonneg v 1728 (by norm_num)

private lemma normalized_j_order_identities {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hC6Ne4 : W.c₆ ≠ 0) :
    projectiveVanishingOrder v (jInv2 W / 1728) = 3 * projectiveVanishingOrder v W.c₄ - projectiveVanishingOrder v W.Δ - projectiveVanishingOrder v (1728 : F) ∧
      projectiveVanishingOrder v (jInv2 W / 1728 - 1) = 2 * projectiveVanishingOrder v W.c₆ - projectiveVanishingOrder v W.Δ - projectiveVanishingOrder v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : jInv2 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv2]
    ring
  have hx1 : jInv2 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv2]
    field_simp
    linear_combination -W.c_relation
  constructor
  · rw [hx, projective_vanishing_order_mul2 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      projective_vanishing_order_mul2 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), projective_vanishing_order_pow, projectiveVanishingOrder_inv, projectiveVanishingOrder_inv]
    push_cast
    ring
  · rw [hx1, projective_vanishing_order_mul2 v (mul_ne_zero (pow_ne_zero _ hC6Ne4) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      projective_vanishing_order_mul2 v (pow_ne_zero _ hC6Ne4) (inv_ne_zero hΔ), projective_vanishing_order_pow, projectiveVanishingOrder_inv, projectiveVanishingOrder_inv]
    push_cast
    ring

private lemma local_invariant_order_bounds {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (hC6Ne4 : W.c₆ ≠ 0) :
    (minDiscOrd2 v W : ℤ) ≤ max 0 (-projectiveVanishingOrder v (jInv2 W / 1728)) + localCommonOrder v W ∧
      3 * adjustedC4Order v W ≤ max 0 (projectiveVanishingOrder v (jInv2 W / 1728)) + localCommonOrder v W ∧
      2 * adjustedC6Order v W ≤ max 0 (projectiveVanishingOrder v (jInv2 W / 1728 - 1)) + localCommonOrder v W := by
  have hshift := disc_order_eq_min_add_twelve_mul v hΔ
  have o := vanishingOrder_1728_nonneg v
  obtain ⟨hJOrder2, hJSubOrder⟩ := normalized_j_order_identities v hΔ hc₄ hC6Ne4
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hk : (1728 : F) * W.Δ ≠ 0 := mul_ne_zero h1728 hΔ
  have e₁ := W.c_relation
  have u₁ := min_order_le_order_sub v (pow_ne_zero 3 hc₄) (pow_ne_zero 2 hC6Ne4) (e₁ ▸ hk)
  rw [← e₁, projective_vanishing_order_mul2 v h1728 hΔ, projective_vanishing_order_pow, projective_vanishing_order_pow] at u₁
  have e₂ : W.c₄ ^ 3 - 1728 * W.Δ = W.c₆ ^ 2 := by linear_combination -e₁
  have secondVolume := min_order_le_order_sub v (pow_ne_zero 3 hc₄) hk (e₂ ▸ pow_ne_zero 2 hC6Ne4)
  rw [e₂, projective_vanishing_order_mul2 v h1728 hΔ, projective_vanishing_order_pow, projective_vanishing_order_pow] at secondVolume
  have e₃ : W.c₆ ^ 2 - -(1728 * W.Δ) = W.c₄ ^ 3 := by linear_combination e₁
  have u₃ := min_order_le_order_sub v (pow_ne_zero 2 hC6Ne4) (neg_ne_zero.2 hk)
    (e₃ ▸ pow_ne_zero 3 hc₄)
  rw [e₃, projectiveVanishingOrder_neg, projective_vanishing_order_mul2 v h1728 hΔ, projective_vanishing_order_pow, projective_vanishing_order_pow] at u₃
  unfold localCommonOrder adjustedC4Order adjustedC6Order
  rw [hJOrder2, hJSubOrder]
  push_cast at u₁ secondVolume u₃ ⊢
  omega

private lemma log_abs_norm_nonneg3 : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

private lemma posLog_finitePlace_eq_pole_order_mul {y : F} (hy : y ≠ 0) :
    log⁺ (FinitePlace.equivHeightOneSpectrum.symm v y) =
      ((max 0 (-projectiveVanishingOrder v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding',
    valuation_eq_exp_neg_order v hy, WithZero.exp_eq_coe_ofAdd,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [show ∀ r : ℝ, log⁺ r = max 0 (log r) from fun r => rfl, Real.log_zpow, Int.cast_max,
    Int.cast_zero, max_mul_of_nonneg _ _ (log_abs_norm_nonneg3 v), zero_mul]

end Local

section Lemmas6

variable {F : Type} [Field F] [NumberField F]

private lemma weighted_pole_sum_le_logHeight {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (-projectiveVanishingOrder v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w y) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hfin : ∑ᶠ w : FinitePlace F, log⁺ (w y) = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-projectiveVanishingOrder v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_congr fun v => posLog_finitePlace_eq_pole_order_mul v hy
  linarith

private lemma weighted_zero_sum_le_logHeight {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (projectiveVanishingOrder v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  have h := weighted_pole_sum_le_logHeight (inv_ne_zero hy)
  simp only [projectiveVanishingOrder_inv, neg_neg] at h
  rwa [Height.logHeight₁_inv] at h

private lemma finite_valuation_ne_one5 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  have h : (Function.mulSupport fun w : FinitePlace F => w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  refine (h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset ?_
  intro v hWitness
  simp only [Set.mem_preimage, Function.mem_mulSupport, Set.mem_ofPred_eq] at hWitness ⊢
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', ne_eq,
    NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
      (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v))]
  exact hWitness

private lemma finite_nonintegral_places (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt2 v y 0}.Finite := by
  by_cases hy : y = 0
  · simp [DivAt2, hy]
  refine (finite_valuation_ne_one5 hy).subset fun v hWitness => ?_
  simp only [Set.mem_ofPred_eq] at hWitness ⊢
  intro h
  exact hWitness (by simp [DivAt2, h])

private lemma weighted_finsum_le_add {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
    {f g h : HeightOneSpectrum (𝓞 F) → ℤ} (hf : ∀ v ∉ S, f v = 0) (hg : ∀ v ∉ S, g v = 0)
    (hh : ∀ v ∉ S, h v = 0) (hle : ∀ v, f v ≤ g v + h v) :
    ∑ᶠ v, (f v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v, (g v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        ∑ᶠ v, (h v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have fin : ∀ k : HeightOneSpectrum (𝓞 F) → ℤ, (∀ v ∉ S, k v = 0) →
      (Function.support fun v => (k v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite :=
    fun k hk => hS.subset fun v hWitness => by
      by_contra hMem
      exact hWitness (by simp [hk v hMem])
  rw [← finsum_add_distrib (fin g hg) (fin h hh)]
  refine finsum_le_finsum (fin f hf) ?_ fun v => ?_
  · refine (fin (g + h) fun v hWitness => by simp [hg v hWitness, hh v hWitness]).subset fun v hWitness => ?_
    simp only [Function.mem_support, Pi.add_apply, Int.cast_add] at hWitness ⊢
    rwa [← add_mul] at hWitness
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by rw [← Int.cast_add]; exact Int.cast_le.2 (hle v))
      (log_abs_norm_nonneg3 v)

end Lemmas6

theorem invariant_bounds_of_normalized_j : GlobalInvariantHeightComparisons := by
  intro F _ _ W hΔ hc₄ hC6Ne4
  set x := jInv2 W / 1728 with hxDef
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := by
    rw [hxDef, jInv2]
    exact div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have hXTen : x - 1 ≠ 0 := by
    rw [hxDef, jInv2, sub_ne_zero]
    intro h
    rw [div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
    apply hC6Ne4
    have := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | ¬ DivAt2 v W.a₁ 0} ∪ {v | ¬ DivAt2 v W.a₂ 0} ∪ {v | ¬ DivAt2 v W.a₃ 0} ∪
      {v | ¬ DivAt2 v W.a₄ 0} ∪ {v | ¬ DivAt2 v W.a₆ 0} ∪ {v | v.valuation F W.Δ ≠ 1} ∪
      {v | v.valuation F W.c₄ ≠ 1} ∪ {v | v.valuation F W.c₆ ≠ 1} ∪
      {v | v.valuation F (1728 : F) ≠ 1} with hS4
  have hS : S.Finite := by
    simp only [hS4]
    exact ((((((((finite_nonintegral_places _).union (finite_nonintegral_places _)).union
      (finite_nonintegral_places _)).union (finite_nonintegral_places _)).union (finite_nonintegral_places _)).union
      (finite_valuation_ne_one5 hΔ)).union (finite_valuation_ne_one5 hc₄)).union
      (finite_valuation_ne_one5 hC6Ne4)).union (finite_valuation_ne_one5 h1728)
  have out : ∀ v ∉ S, minDiscOrd2 v W = 0 ∧ adjustedC4Order v W = 0 ∧ adjustedC6Order v W = 0 ∧
      localCommonOrder v W = 0 ∧ projectiveVanishingOrder v x = 0 ∧ projectiveVanishingOrder v (x - 1) = 0 := by
    intro v hWitness
    simp only [hS4, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hWitness
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, hValDelta⟩, hValAux5⟩, hValSpec2⟩, hVal1728⟩ := hWitness
    rw [valuation_eq_one_iff_order_eq_zero v hΔ] at hValDelta
    rw [valuation_eq_one_iff_order_eq_zero v hc₄] at hValAux5
    rw [valuation_eq_one_iff_order_eq_zero v hC6Ne4] at hValSpec2
    rw [valuation_eq_one_iff_order_eq_zero v h1728] at hVal1728
    have hn : minDiscOrd2 v W = 0 := by
      refine Nat.le_zero.1 (Nat.sInf_le ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, h₁, h₂, h₃, h₄, h₆⟩, ?_⟩)
      rw [divAt_iff_le_vanishingOrder v hΔ]
      omega
    have hs : localScaleOrder v W = 0 := by
      simp [localScaleOrder, hn, hValDelta]
    obtain ⟨hJOrder2, hJSubOrder⟩ := normalized_j_order_identities v hΔ hc₄ hC6Ne4
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
    · simp [adjustedC4Order, hs, hValAux5]
    · simp [adjustedC6Order, hs, hValSpec2]
    · simp [localCommonOrder, adjustedC4Order, adjustedC6Order, hs, hValAux5, hValSpec2, hn, hVal1728]
    · rw [hJOrder2]
      omega
    · rw [hJSubOrder]
      omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hH : ht x = logHeight₁ x / finrank ℚ F := rfl
  rw [hH]
  set G := ∑ᶠ v : HeightOneSpectrum (𝓞 F), (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal)
  refine ⟨?_, ?_, ?_⟩
  · have key := weighted_finsum_le_add hS (f := fun v => (minDiscOrd2 v W : ℤ))
      (g := fun v => max 0 (-projectiveVanishingOrder v x)) (h := fun v => localCommonOrder v W)
      (fun v hWitness => by simp [(out v hWitness).1]) (fun v hWitness => by simp [(out v hWitness).2.2.2.2.1])
      (fun v hWitness => (out v hWitness).2.2.2.1) (fun v => (local_invariant_order_bounds v hΔ hc₄ hC6Ne4).1)
    have hp := weighted_pole_sum_le_logHeight (F := F) hx0
    simp only [Int.cast_natCast] at key
    rw [logMinDisc2, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · have key := weighted_finsum_le_add hS (f := fun v => 3 * adjustedC4Order v W)
      (g := fun v => max 0 (projectiveVanishingOrder v x)) (h := fun v => localCommonOrder v W)
      (fun v hWitness => by simp [(out v hWitness).2.1]) (fun v hWitness => by simp [(out v hWitness).2.2.2.2.1])
      (fun v hWitness => (out v hWitness).2.2.2.1) (fun v => (local_invariant_order_bounds v hΔ hc₄ hC6Ne4).2.1)
    have hz := weighted_zero_sum_le_logHeight (F := F) hx0
    rw [mul_div_assoc', mul_finsum, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    linarith
  · have key := weighted_finsum_le_add hS (f := fun v => 2 * adjustedC6Order v W)
      (g := fun v => max 0 (projectiveVanishingOrder v (x - 1))) (h := fun v => localCommonOrder v W)
      (fun v hWitness => by simp [(out v hWitness).2.2.1]) (fun v hWitness => by simp [(out v hWitness).2.2.2.2.2])
      (fun v hWitness => (out v hWitness).2.2.2.1) (fun v => (local_invariant_order_bounds v hΔ hc₄ hC6Ne4).2.2)
    have hz := weighted_zero_sum_le_logHeight (F := F) hXTen
    have hsub := Height.logHeight₁_sub_le x (1 : F)
    rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at hsub
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    rw [mul_div_assoc', mul_finsum, ← add_div,
      show log 2 = (finrank ℚ F : ℝ) * log 2 / finrank ℚ F by field_simp, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    linarith

end ArithmeticResults
