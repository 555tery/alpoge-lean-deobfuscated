/- Reading edition
Uses the point reduction hypothesis to obtain a witness satisfying the prescribed index
and height conditions for the subsequent reduction.
-/

import P.NumberFields.W.WeightedTaylorShiftStatements
import P.NumberFields.W.WeightedHouseOfPolynomials

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial WeightedHousePolynomials

theorem derive_from_point_reduction : boundedRepresentativesReduction := by
  intro hMain F _ _ r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  obtain ⟨x, hx, hx12, hxh⟩ := hMain F r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hLowZero : low F r 0 = ⊤ := by simp [low]
    refine ⟨0, ⟨by simp [hLowZero], by simp [hLowZero], fun i _ => by simp [hLowZero]⟩, ?_, ?_, fun i _ => ?_⟩ <;>
      simp only [Pi.zero_apply, weighted_house_zero] <;> positivity
  have hr : 1 ≤ r := by have := i₁.isLt; omega
  obtain ⟨a, hai⟩ : ∃ a : Fin r → F, ∀ j, a j = ((N.a j : 𝓞 F) : F) := ⟨_, fun j => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Fin r → MvPolynomial (Fin r) F,
      ∀ i, H i = map (algebraMap (𝓞 F) F) (N.h i) := ⟨_, fun i => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial (Fin r) F), I = Ideal.span (N.jets '' {i₁}ᶜ) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Ideal (MvPolynomial (Fin r) F), L = low F r m := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → MvPolynomial (Fin r) F,
      ∀ j, δ j = X j - C (a j) * X i₁ - x j := ⟨_, fun j => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin r → Fin r → MvPolynomial (Fin r) F,
      ∀ i j, e i j = aeval x (pderiv j (H i)) := ⟨_, fun i j => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin r → MvPolynomial (Fin r) F,
      ∀ j, k j = X j - x j - C (a j) * x i₁ := ⟨_, fun j => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : MvPolynomial (Fin r) F, w = X i₁ - x i₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin r → MvPolynomial (Fin r) F,
      ∀ i, T i = δ i + ∑ j, e i j * δ j := ⟨_, fun i => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin r → MvPolynomial (Fin r) F,
      ∀ i, S i = C (a i) + ∑ j, e i j * C (a j) := ⟨_, fun i => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : MvPolynomial (Fin r) F, ε = ∑ j, e i₂ j * C (a j * (a i₂)⁻¹) :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : MvPolynomial (Fin r) F,
      u = C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin r → MvPolynomial (Fin r) F, ∀ i, q i = S i * u := ⟨_, fun i => rfl⟩
  have hJetsEq : ∀ i, N.jets i = (X i - C (a i) * X i₁) +
      aeval (fun j => X j - C (a j) * X i₁) (H i) := by
    intro i; rw [coordinate_eq_shift_add_aeval N i, hH i]; simp only [hai]
  have hDeltaMem : ∀ j, δ j ∈ I ⊔ L := by
    intro j; rw [hδ j, hI, hL, hai]; exact (hx j).2.2
  have hKTwoZero : k i₂ = 0 := by
    rw [hk i₂, hai]; linear_combination (-1 : MvPolynomial (Fin r) F) * hx12
  have hDeltaEq : ∀ j, δ j = k j - C (a j) * w := by
    intro j; rw [hδ j, hk j, hw]; ring
  have hHOneZero : H i₁ = 0 := by rw [hH i₁, N.first.2, map_zero]
  have hXAddDelta : (fun j => X j - C (a j) * X i₁) = x + δ := by
    funext j; rw [Pi.add_apply, hδ j]; ring
  have hJetsSubMem : ∀ i, i ≠ i₁ → N.jets i - T i ∈ I ^ 2 ⊔ L := by
    intro i hi
    have h1 : x i + aeval x (H i) ∈ L := by rw [hL, hH i]; exact hxh i hi
    have h2 : aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j ∈
        Ideal.span (Set.range δ) ^ 2 := by
      simp only [he]; exact aeval_add_sub_linear_mem_sq (H i) x δ
    have h3 : Ideal.span (Set.range δ) ^ 2 ≤ I ^ 2 ⊔ L :=
      (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hDeltaMem)) 2).trans
        (sup_sq_le_sq_sup I L)
    have h4 : N.jets i - T i = (x i + aeval x (H i)) +
        (aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j) := by
      rw [hJetsEq i, hXAddDelta, hT i, hδ i]; ring
    rw [h4]
    exact Ideal.add_mem _ (Ideal.mem_sup_right h1) (h3 h2)
  have hXMemSpan : ∀ j, x j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => mem_span_X_of_constantCoeff_zero _ (hx j).2.1
  have hCoeffLowZero : ∀ i (μ : Fin r →₀ ℕ), μ.degree < 2 → (H i).coeff μ = 0 := by
    intro i μ hμ; rw [hH i, coeff_map, (N.hVanishDeg i).1 μ hμ]; simp
  have hCoeffHighZero : ∀ i (μ : Fin r →₀ ℕ), m ≤ μ.degree → (H i).coeff μ = 0 := by
    intro i μ hμ
    rw [hH i, coeff_map]
    by_contra hNonzero
    have hmem : μ ∈ (N.h i).support := mem_support_iff.mpr (fun h0 => hNonzero (by rw [h0, map_zero]))
    have h5 := le_totalDegree hmem
    have h6 := (N.hVanishDeg i).2
    have h7 : μ.degree = μ.sum fun _ e => e := rfl
    omega
  have hCoeffHouse : ∀ i μ, house ((H i).coeff μ) ≤ Real.exp β := by
    intro i μ; rw [hH i, coeff_map]; exact N.h_le i μ
  have heX : ∀ i j, e i j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    intro i j; rw [he i j]; exact aeval_mem_span_X x hXMemSpan _ (pderiv_mem_span_X _ (hCoeffLowZero i) j)
  have hEpsMemSpan : ε ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    rw [hε]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (heX i₂ j)
  have hNegEpsPowMem : (-ε) ^ m ∈ L := by
    rw [hL]; exact Ideal.pow_mem_pow (neg_mem hEpsMemSpan) m
  have hATwoNeZero : a i₂ ≠ 0 := by
    rw [hai]; exact ne_zero_of_places_ge _ (Real.exp A) (Real.exp_pos A) fun w => (N.placeBounds w).1
  have hS2 : S i₂ = C (a i₂) * (1 + ε) := by
    rw [hS i₂, hε, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← C_mul]
    congr 2
    rw [mul_left_comm, mul_inv_cancel₀ hATwoNeZero, mul_one]
  have hSUEq : S i₂ * u = 1 - (-ε) ^ m := by
    rw [hS2, hu]
    have hC : C (a i₂) * C (a i₂)⁻¹ = (1 : MvPolynomial (Fin r) F) := by
      rw [← C_mul, mul_inv_cancel₀ hATwoNeZero, C_1]
    have hg := geom_sum_mul (-ε) m
    linear_combination ((1 + ε) * ∑ n ∈ Finset.range m, (-ε) ^ n) * hC - hg
  have hTEq : ∀ i, T i = k i + ∑ j, e i j * k j - S i * w := by
    intro i
    have hsum : ∑ j, e i j * δ j = ∑ j, e i j * k j - (∑ j, e i j * C (a j)) * w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hDeltaEq j]; ring
    rw [hT i, hsum, hS i, hDeltaEq i]; ring
  have hSumSub : ∀ i, ∑ j, (e i j - q i * e i₂ j) * k j =
      ∑ j, e i j * k j - q i * ∑ j, e i₂ j * k j := by
    intro i; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨Γ, hGammaOne, hGammaTwo, hΓ⟩ : ∃ Γ : Fin r → MvPolynomial (Fin r) F, Γ i₁ = x i₁ ∧ Γ i₂ = T i₂ ∧
      ∀ i, i ≠ i₁ → i ≠ i₂ → Γ i = k i + ∑ j, (e i j - q i * e i₂ j) * k j :=
    ⟨fun i => if i = i₁ then x i₁ else if i = i₂ then T i₂ else
      k i + ∑ j, (e i j - q i * e i₂ j) * k j, by simp, by simp [h12.symm],
      fun i h1 h2 => by simp [h1, h2]⟩
  have hIdealLe : I ^ 2 ⊔ L ≤ I ^ 2 ⊔ Ideal.span {N.jets i₂} ⊔ L :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) ^ (r + 1) * Real.exp β * t := ⟨_, rfl⟩
  obtain ⟨hExpParam, hTMem, hValBetaLt, hRRho, hBetaLeA, hAFour, hCoeffAux⟩ := exp_parameter_bounds m r ℓ β A hm hr hℓ hβ hA
  rw [← ht] at hExpParam hTMem hValBetaLt hRRho
  rw [← hρ] at hRRho
  have hTNonneg : 0 ≤ t := by rw [ht]; positivity
  have hRhoNonneg : 0 ≤ ρ := by rw [hρ]; positivity
  have hExpLNonneg : 0 ≤ Real.exp ℓ := (Real.exp_pos ℓ).le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hExpMulNeg : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hExpMulT : Real.exp A * t = 2 * Real.exp ℓ := by
    rw [ht, mul_left_comm, ← Real.exp_add, add_sub_cancel]
  have hxn : ∀ j, weightedHouseSum ℓ (x j) ≤ t := fun j => by rw [ht]; exact (hx j).1
  have hAHouseLe : ∀ j, house (a j) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · rw [hj, hai]; exact house_le_of_infinite_place_le2 _ _ fun w => (N.placeBounds w).2
    · rw [hai]; exact (N.houseBound4 j hj).trans (by linarith [Real.exp_pos A])
  have hAHouseLeBeta : ∀ j, j ≠ i₂ → house (a j) ≤ Real.exp β := fun j hj => by
    rw [hai]; exact N.houseBound4 j hj
  have hinv : house (a i₂)⁻¹ ≤ Real.exp (-A) := by
    rw [hai, Real.exp_neg]
    exact house_inv_le_of_places_ge _ _ (Real.exp_pos A) fun w => (N.placeBounds w).1
  have hENormLe : ∀ i j, weightedHouseSum ℓ (e i j) ≤ ρ := by
    intro i j; rw [he i j, hρ]
    exact weightedHouse_aeval_pderiv_le ℓ β t m x (H i) j hTNonneg hExpParam hxn (hCoeffLowZero i) (hCoeffHighZero i) (hCoeffHouse i)
  have hDeltaNormLe : ∀ j, weightedHouseSum ℓ (δ j) ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by
    intro j; rw [hδ j]
    have h1 := weightedHouse_sub_le ℓ (X j - C (a j) * X i₁) (x j)
    have h2 := weightedHouse_sub_le ℓ (X j) (C (a j) * X i₁)
    have h3 := weighted_house_mul_le ℓ (C (a j)) (X i₁)
    rw [weighted_house_X] at h2; rw [weighted_house_C, weighted_house_X] at h3
    have h4 := mul_le_mul_of_nonneg_right (hAHouseLe j) hExpLNonneg
    linarith [hxn j]
  have hKNormLe : ∀ j, weightedHouseSum ℓ (k j) ≤ Real.exp ℓ + t + house (a j) * t := by
    intro j; rw [hk j]
    have h1 := weightedHouse_sub_le ℓ (X j - x j) (C (a j) * x i₁)
    have h2 := weightedHouse_sub_le ℓ (X j) (x j)
    have h3 := weighted_house_mul_le ℓ (C (a j)) (x i₁)
    rw [weighted_house_X] at h2; rw [weighted_house_C] at h3
    have h4 := mul_le_mul_of_nonneg_left (hxn i₁) (house_nonneg (a j))
    linarith [hxn j]
  have hKNormLeEight : ∀ j, weightedHouseSum ℓ (k j) ≤ 8 * Real.exp ℓ := by
    intro j
    have h1 := mul_le_mul_of_nonneg_right (hAHouseLe j) hTNonneg
    have h2 : 3 * Real.exp A * t = 6 * Real.exp ℓ := by rw [mul_assoc, hExpMulT]; ring
    linarith [hKNormLe j]
  have hEpsNormLe : weightedHouseSum ℓ ε ≤ 3 * r * ρ := by
    rw [hε]
    have h : ∀ j, weightedHouseSum ℓ (e i₂ j * C (a j * (a i₂)⁻¹)) ≤ ρ * 3 := by
      intro j
      refine (weighted_house_mul_le ℓ _ _).trans ?_
      rw [weighted_house_C]
      have h1 : house (a j * (a i₂)⁻¹) ≤ 3 := by
        refine (house_mul_le _ _).trans ?_
        calc house (a j) * house (a i₂)⁻¹ ≤ (3 * Real.exp A) * Real.exp (-A) :=
              mul_le_mul (hAHouseLe j) hinv (house_nonneg _) (by positivity)
          _ = 3 := by rw [mul_assoc, hExpMulNeg, mul_one]
      exact mul_le_mul (hENormLe i₂ j) h1 (house_nonneg _) hRhoNonneg
    calc _ ≤ ∑ j : Fin r, ρ * 3 := (weighted_house_sum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => h j)
      _ = 3 * r * ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hUNormLe : weightedHouseSum ℓ u ≤ 2 * Real.exp (-A) := by
    rw [hu]
    have hEpsNormNonneg : 0 ≤ weightedHouseSum ℓ ε := weighted_house_nonneg ℓ ε
    have hEpsNormLeHalf : weightedHouseSum ℓ ε ≤ 1 / 2 := by linarith
    have hg : ∑ n ∈ Finset.range m, weightedHouseSum ℓ ε ^ n ≤ 2 := by
      have h := geom_sum_mul (weightedHouseSum ℓ ε) m
      have hs : 0 ≤ ∑ n ∈ Finset.range m, weightedHouseSum ℓ ε ^ n :=
        Finset.sum_nonneg fun n _ => pow_nonneg hEpsNormNonneg n
      have hp : 0 ≤ weightedHouseSum ℓ ε ^ m := pow_nonneg hEpsNormNonneg m
      nlinarith
    calc weightedHouseSum ℓ (C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n)
        ≤ weightedHouseSum ℓ (C (a i₂)⁻¹) * weightedHouseSum ℓ (∑ n ∈ Finset.range m, (-ε) ^ n) :=
          weighted_house_mul_le ℓ _ _
      _ ≤ Real.exp (-A) * 2 := by
          rw [weighted_house_C]
          refine mul_le_mul hinv ?_ (weighted_house_nonneg ℓ _) (by positivity)
          refine (weighted_house_sum_le ℓ _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hg)
          rw [← weighted_house_neg ℓ ε]
          exact weighted_house_pow_le ℓ _ n
      _ = 2 * Real.exp (-A) := by ring
  have hSn : ∀ i, i ≠ i₂ → weightedHouseSum ℓ (S i) ≤ Real.exp β + r * ρ * (3 * Real.exp A) := by
    intro i hi; rw [hS i]
    have h1 := weighted_house_add_le ℓ (C (a i)) (∑ j, e i j * C (a j))
    rw [weighted_house_C] at h1
    have h2 : weightedHouseSum ℓ (∑ j, e i j * C (a j)) ≤ ∑ j : Fin r, ρ * (3 * Real.exp A) :=
      (weighted_house_sum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => (weighted_house_mul_le ℓ _ _).trans
        (by rw [weighted_house_C]; exact mul_le_mul (hENormLe i j) (hAHouseLe j) (house_nonneg _) hRhoNonneg))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have := hAHouseLeBeta i hi
    linarith
  have hQNormLe : ∀ i, i ≠ i₂ → weightedHouseSum ℓ (q i) ≤ 1 := by
    intro i hi; rw [hq i]
    have h1 := weighted_house_mul_le ℓ (S i) u
    have h2 := mul_le_mul (hSn i hi) hUNormLe (weighted_house_nonneg ℓ _) (by positivity)
    have h3 : (Real.exp β + r * ρ * (3 * Real.exp A)) * (2 * Real.exp (-A)) =
        2 * (Real.exp β * Real.exp (-A)) + 6 * (r * ρ) * (Real.exp A * Real.exp (-A)) := by ring
    rw [h3, hExpMulNeg] at h2
    linarith
  have hTTwoNormLe : weightedHouseSum ℓ (T i₂) ≤ 8 * Real.exp (ℓ + A) := by
    rw [hT i₂]
    have h1 := weighted_house_add_le ℓ (δ i₂) (∑ j, e i₂ j * δ j)
    have h2 : weightedHouseSum ℓ (∑ j, e i₂ j * δ j) ≤
        ∑ j : Fin r, ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) :=
      (weighted_house_sum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => (weighted_house_mul_le ℓ _ _).trans
        (mul_le_mul (hENormLe i₂ j) (hDeltaNormLe j) (weighted_house_nonneg ℓ _) hRhoNonneg))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hD : Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t ≤ 4 * (Real.exp A * Real.exp ℓ) := by
      nlinarith [mul_le_mul_of_nonneg_right hAFour hExpLNonneg]
    have hD0 : 0 ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by positivity
    have h3 : (r : ℝ) * (ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t)) ≤
        (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) := by
      have := mul_le_mul_of_nonneg_right hRRho hD0
      nlinarith
    rw [Real.exp_add]
    linarith [hDeltaNormLe i₂]
  have hGammaNormLe : ∀ i, i ≠ i₁ → i ≠ i₂ → weightedHouseSum ℓ (Γ i) ≤ 8 * Real.exp ℓ := by
    intro i hi1 hINeTwo
    rw [hΓ i hi1 hINeTwo]
    have h1 := weighted_house_add_le ℓ (k i) (∑ j, (e i j - q i * e i₂ j) * k j)
    have hc : ∀ j, weightedHouseSum ℓ (e i j - q i * e i₂ j) ≤ 2 * ρ := by
      intro j
      have h4 := weightedHouse_sub_le ℓ (e i j) (q i * e i₂ j)
      have h5 := weighted_house_mul_le ℓ (q i) (e i₂ j)
      have h6 := mul_le_mul (hQNormLe i hINeTwo) (hENormLe i₂ j) (weighted_house_nonneg ℓ _) zero_le_one
      linarith [hENormLe i j]
    have h2 : weightedHouseSum ℓ (∑ j, (e i j - q i * e i₂ j) * k j) ≤
        ∑ j : Fin r, 2 * ρ * (8 * Real.exp ℓ) :=
      (weighted_house_sum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => (weighted_house_mul_le ℓ _ _).trans
        (mul_le_mul (hc j) (hKNormLeEight j) (weighted_house_nonneg ℓ _) (by positivity)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := hKNormLe i
    have h4 := mul_le_mul_of_nonneg_right (hAHouseLeBeta i hINeTwo) hTNonneg
    have h5 : (r : ℝ) * (2 * ρ * (8 * Real.exp ℓ)) ≤ Real.exp ℓ := by
      have := mul_le_mul_of_nonneg_right hRRho hExpLNonneg
      nlinarith
    linarith
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · change _ ∧ _ ∧ _
    rw [← hI, ← hL]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h : Γ i₁ - N.jets i₁ = -δ i₁ := by
        rw [hGammaOne, hJetsEq i₁, hHOneZero, map_zero, add_zero, hδ i₁]; ring
      rw [h]; exact neg_mem (hDeltaMem i₁)
    · rw [hGammaTwo, ← neg_sub]; exact neg_mem (hJetsSubMem i₂ h12.symm)
    · by_cases hINeTwo : i = i₂
      · rw [hINeTwo, hGammaTwo, ← neg_sub]; exact hIdealLe (neg_mem (hJetsSubMem i₂ h12.symm))
      · have hq' : S i - q i * S i₂ = S i * (-ε) ^ m := by
          rw [hq i, mul_assoc, mul_comm u, hSUEq]; ring
        have hGammaSubJets : Γ i - N.jets i = -(N.jets i - T i) + q i * (N.jets i₂ - T i₂) - q i * N.jets i₂ +
            (S i * (-ε) ^ m) * w := by
          rw [hΓ i hi hINeTwo, hSumSub i]
          linear_combination (-1 : MvPolynomial (Fin r) F) * hTEq i + q i * hTEq i₂ + q i * hKTwoZero +
            w * hq'
        rw [hGammaSubJets]
        refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (hIdealLe (neg_mem (hJetsSubMem i hi)))
          (hIdealLe (Ideal.mul_mem_left _ _ (hJetsSubMem i₂ h12.symm)))) (Ideal.mem_sup_left
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))))
          (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hNegEpsPowMem)))
  · rw [hGammaOne]; linarith [hxn i₁]
  · rw [hGammaTwo]; exact hTTwoNormLe
  · intro i hi
    by_cases hi1 : i = i₁
    · rw [hi1, hGammaOne]; linarith [hxn i₁]
    · exact hGammaNormLe i hi1 hi


end ArithmeticCore.NumberFields
