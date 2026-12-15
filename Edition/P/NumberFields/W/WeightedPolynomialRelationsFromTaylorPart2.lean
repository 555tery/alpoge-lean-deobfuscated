/- Reading edition
Combines Taylor relations, polynomial weight estimates and exponential bounds from a
number field presentation to obtain weighted polynomial relations.
-/

import P.NumberFields.T.TraceDualAndPolynomialWeightCriteriaPart2
import P.NumberFields.I.IntegralBasisHouseBounds

namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

private theorem polynomial_weight_bound_sum (hA : weightedPolynomialBoundRules) {r k : ℕ} {ℓ B : ℝ} {ι : Type}
    (u : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) (hf : ∀ j ∈ u, hasWeightedPolynomialBound ℓ k (f j) B) :
    hasWeightedPolynomialBound ℓ k (∑ j ∈ u, f j) (u.card * B) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (hA r k k ℓ 0 0).1
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul,
      add_comm ((u.card : ℝ) * B) B]
    exact (hA r k k ℓ B (u.card * B)).2.2.1 _ _ (hf a (Finset.mem_insert_self a u))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem presentation_exp_bounds {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hP : BoundedIntegralPresentationWithFrame s ℓ Λ) (hr : 0 < r) :
    8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ ∧ integralBasisConstant F ≤ Real.exp Λ ∧
      integralBasisConstant F * Real.exp (logRootDiscriminant F) ≤ Real.exp Λ ∧ Real.exp ℓ ≤ Real.exp Λ ∧
      Real.exp r ≤ Real.exp Λ := by
  obtain ⟨hDegreeBound, hHeightBound, hsize⟩ := hP.size
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hDegOne : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _)
  have hExpDiscGe : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hL
  have hS : 1 ≤ integralBasisConstant F := Real.one_le_exp (by positivity)
  have hExpRGe : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have hRankSqGe : 1 ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hDegOne
  have hc : 0 < 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) := by positivity
  have hMainBound : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) *
      Real.exp (logRootDiscriminant F) * integralBasisConstant F * Real.exp r ≤ Real.exp Λ := by
    have h := Real.exp_le_exp.2 hsize
    rwa [Real.exp_add, Real.exp_add, logApproximationScale, Real.exp_add, idealApproximationConstant, Real.exp_log hc,
      Real.exp_log (by linarith)] at h
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) :=
    one_le_mul_of_one_le_of_one_le hRankSqGe hExpDiscGe
  have hProdGe : 1 ≤ Real.exp (logRootDiscriminant F) * integralBasisConstant F := one_le_mul_of_one_le_of_one_le hExpDiscGe hS
  have hBound78 : integralBasisConstant F * Real.exp (logRootDiscriminant F) ≤ Real.exp Λ := by
    calc integralBasisConstant F * Real.exp (logRootDiscriminant F)
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) * Real.exp r) *
          (integralBasisConstant F * Real.exp (logRootDiscriminant F)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hMainBound
  refine ⟨?_, ?_, hBound78, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (logRootDiscriminant F) * (Real.exp (logRootDiscriminant F) * integralBasisConstant F)) *
          Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (logRootDiscriminant F) * (Real.exp (logRootDiscriminant F) * integralBasisConstant F) :=
            one_le_mul_of_one_le_of_one_le hExpDiscGe hProdGe
          nlinarith
      _ = _ := by ring
      _ ≤ _ := hMainBound
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) *
          (Real.exp (logRootDiscriminant F) * integralBasisConstant F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hMainBound

theorem weighted_relations_of_taylor_bounds : differentLinearLiftReductionInputs := by
  intro hT hAssump hA hN hV F _ _ r s ℓ Λ δ hP hδ hDeltaAux i
  obtain ⟨ω, hω⟩ := number_field_house_bound F
  obtain ⟨ω', -, hsum, hmul, hHouseBound, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨hOcticDiffLt, hES, hBound78, hPositiveAux, hMulVec⟩ := presentation_exp_bounds hP i.pos
  have hDegOne : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have lift : ∀ x : 𝓞 F, ∃ P : MvPolynomial (Fin r) ℤ,
      hasWeightedPolynomialBound ℓ 1 P (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
        aeval s P = x := by
    intro x
    obtain ⟨c, hc, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨P, hP1, hP2⟩ := (hN F r 1 1 1 s ℓ _ 0 hP.house_le_of_places).2.2 c hw
    exact ⟨P, hP1, hP2.trans hc⟩
  choose Ω hPos22 hAEq2 using fun j => lift (ω j)
  choose coeffs14 hLinearAux2 simp_rule using fun j => lift (z j)
  have h1 : ∀ j, s i * aeval s (Ω j) =
      ∑ k, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (Ω k) := by
    intro j
    simp only [hAEq2]
    conv_lhs => rw [← ω.sum_repr (s i * ω j)]
    simp only [zsmul_eq_mul]
  have h2 : ∀ k, s i * aeval s (coeffs14 k) =
      ∑ j, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (coeffs14 j) := by
    intro k
    simp only [simp_rule]
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast] at hz hmul ⊢
    rw [hz k, mul_left_comm, hmul (s i) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j]
    ring
  have h3 : ∑ j, aeval s (Ω j) * aeval s (coeffs14 j) = δ := by
    simp only [hAEq2, simp_rule]
    apply RingOfIntegers.ext
    push_cast
    simp_rw [hz]
    calc ∑ j, ((ω j : 𝓞 F) : F) * ((δ : F) * ω' j)
        = (δ : F) * ∑ j, ((ω j : 𝓞 F) : F) * ω' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = δ := by rw [hsum, mul_one]
  refine ⟨_, hAssump F r _ s i (fun j k => ω.repr (s i * ω j) k) Ω coeffs14 δ h1 h2 h3, ?_⟩
  set E := Real.exp Λ with hE
  have hEGeEight : 8 ≤ E := by nlinarith
  have hEGeOne : 1 ≤ E := by linarith
  have hRankLeE : (finrank ℚ F : ℝ) ≤ E := by nlinarith
  have hExpTwoLambda : Real.exp (2 * Λ) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  have hExpLePow : ∀ k : ℕ, Real.exp (k * r) ≤ E ^ k := fun k => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hMulVec k
  have hMulPowLe : ∀ (c : ℝ) (n : ℕ), c ≤ E → c * E ^ n ≤ E ^ (n + 1) := fun c n h => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have mono : ∀ (k k' : ℕ) (B B' : ℝ) (P : MvPolynomial (Fin r) ℤ), k ≤ k' → B ≤ B' →
      hasWeightedPolynomialBound ℓ k P B → hasWeightedPolynomialBound ℓ k' P B' :=
    fun k k' B B' P hk hB h => (hA r k k' ℓ B B').2.2.2.2 P hk hB h
  have hHouseOmegaLe : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.house_le_of_places j).trans hBound78
  have hHouseZLe : ∀ j, house ((z j : 𝓞 F) : F) ≤ 2 * E ^ 2 := by
    intro j
    rw [hz j]
    calc house ((δ : F) * ω' j) ≤ house (δ : F) * house (ω' j) := house_mul_le _ _
      _ ≤ E * (2 * E) :=
          mul_le_mul hDeltaAux (by linarith [hHouseBound j]) (house_nonneg _) (Real.exp_pos _).le
      _ = 2 * E ^ 2 := by ring
  have ht : ∀ j k, |((ω.repr (s i * ω j) k : ℤ) : ℝ)| ≤ E ^ 3 := by
    intro j k
    have hh : house (((s i * ω j : 𝓞 F)) : F) ≤ E * E := by
      calc house (((s i * ω j : 𝓞 F)) : F)
          = house (((s i : 𝓞 F) : F) * ((ω j : 𝓞 F) : F)) := by norm_cast
        _ ≤ house ((s i : 𝓞 F) : F) * house ((ω j : 𝓞 F) : F) := house_mul_le _ _
        _ ≤ E * E := mul_le_mul ((hP.house_le_of_places i).trans hPositiveAux) (hHouseOmegaLe j) (house_nonneg _)
            (Real.exp_pos _).le
    calc _ ≤ integralBasisConstant F * house (((s i * ω j : 𝓞 F)) : F) := hω.repr_le_house _ k
      _ ≤ E * (E * E) := mul_le_mul hES hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have hOmegaBound : ∀ j, hasWeightedPolynomialBound ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hExpTwoLambda]
      have := mul_le_mul hOcticDiffLt (hHouseOmegaLe j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := hMulPowLe 2 2 (by linarith)
      linarith) (hPos22 j)
  have hTermBound : ∀ j, hasWeightedPolynomialBound ℓ 1 (coeffs14 j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hExpTwoLambda]
      have := mul_le_mul hOcticDiffLt (hHouseZLe j) (house_nonneg _) (by positivity)
      have : 3 * E ^ 3 ≤ E ^ 4 := hMulPowLe 3 3 (by linarith)
      have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hEGeOne (by norm_num)
      linarith) (hLinearAux2 j)
  have hX : hasWeightedPolynomialBound ℓ 1 (X i : MvPolynomial (Fin r) ℤ) E :=
    mono 1 1 _ _ _ le_rfl hPositiveAux ((hA r 1 1 ℓ 0 0).2.1 i)
  have hXOmegaBound : ∀ j, hasWeightedPolynomialBound ℓ 2 (X i * Ω j) (E ^ 5) := fun j =>
    mono _ 2 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (hExpLePow 1) (by positivity : (0 : ℝ) ≤ E * E ^ 3)
      linarith) ((hN F r 1 1 1 s ℓ E (E ^ 3) hP.house_le_of_places).2.1 _ _ hX (hOmegaBound j))
  have hSumBound : ∀ j, hasWeightedPolynomialBound ℓ 2 (∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 7) := fun j =>
    mono 2 2 _ _ _ le_rfl (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hMulPowLe _ 6 hRankLeE) (polynomial_weight_bound_sum hA Finset.univ _ fun k _ =>
        mono 1 2 _ _ _ (by norm_num) (by
          have := mul_le_mul_of_nonneg_right (ht j k) (by positivity : (0 : ℝ) ≤ E ^ 3)
          linarith) ((hA r 1 1 ℓ (E ^ 3) 0).2.2.2.1 (Ω k) _ (hOmegaBound k)))
  have hκ : ∀ j, hasWeightedPolynomialBound ℓ 2 (X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 8) := by
    intro j
    have hneg := (hA r 2 2 ℓ (E ^ 7) 0).2.2.2.1 _ (-1) (hSumBound j)
    have hSubBound := (hA r 2 2 ℓ (E ^ 5) _).2.2.1 _ _ (hXOmegaBound j) hneg
    rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at hSubBound
    refine mono 2 2 _ _ _ le_rfl ?_ hSubBound
    have : 2 * E ^ 7 ≤ E ^ 8 := hMulPowLe 2 7 (by linarith)
    have : E ^ 5 ≤ E ^ 7 := pow_le_pow_right₀ hEGeOne (by norm_num)
    norm_num
    linarith
  have hProdBound : ∀ j, hasWeightedPolynomialBound ℓ 3 ((X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) * coeffs14 j)
      (E ^ 14) := fun j =>
    mono _ 3 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (hExpLePow 2) (by positivity : (0 : ℝ) ≤ E ^ 8 * E ^ 4)
      linarith) ((hN F r 2 1 1 s ℓ (E ^ 8) (E ^ 4) hP.house_le_of_places).2.1 _ _ (hκ j) (hTermBound j))
  refine mono 3 4 _ _ _ (by norm_num) ?_ (polynomial_weight_bound_sum hA Finset.univ _ fun j _ => hProdBound j)
  rw [Finset.card_univ, Fintype.card_fin,
    show (40 : ℝ) * Λ = ((40 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul]
  exact (hMulPowLe _ 14 hRankLeE).trans (pow_le_pow_right₀ hEGeOne (by norm_num))

end ArithmeticCore.NumberFields
