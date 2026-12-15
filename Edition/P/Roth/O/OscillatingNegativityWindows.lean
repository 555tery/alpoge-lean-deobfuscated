/- Reading edition
Combines exponential-polynomial uniqueness, canonical class forms, algebraic data bounds
and a sign threshold to show oscillating classes take negative values in every window of
computable length.
-/

import P.Roth.C.ClassificationProofPlanStatements
import P.Roth.U.UniformWindowThresholdComputability
import P.Roth.F.FormHeightOfBoundedAlgebraicIntegers

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

private theorem exp_nat_le_three_pow (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

theorem expPoly_terms_match_of_eq (hRecurrence5 : ExpPolyVanishingUnique) {s t : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} {β' : Fin t → ℂ} {Q' : Fin t → ℂ[X]} (hβ : Function.Injective β)
    (hBeta : ∀ i, β i ≠ 0) (hQ : ∀ i, Q i ≠ 0) (hβ' : Function.Injective β')
    (hBetaPrimeSign : ∀ j, β' j ≠ 0) (hsum : ∀ m, exponentialPolynomialValue β Q m = exponentialPolynomialValue β' Q' m) (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  set S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β' with hS
  have hBetaMem : ∀ i', β i' ∈ S := fun i' =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hBetaMem11 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ[X], P = fun b =>
      (∑ i' ∈ Finset.univ.filter (fun i' => β i' = b), Q i') -
        ∑ j ∈ Finset.univ.filter (fun j => β' j = b), Q' j := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin S.card → ℂ, γ = fun a => ((S.equivFin.symm a : S) : ℂ) := ⟨_, rfl⟩
  have hGammaInj2 : Function.Injective γ := fun a b h =>
    S.equivFin.symm.injective (Subtype.ext (by rw [hγ] at h; exact h))
  have hGamma : ∀ a, γ a ≠ 0 := by
    intro a
    have hmem : γ a ∈ S := by rw [hγ]; exact (S.equivFin.symm a).2
    rw [hS, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨i', _, hi'⟩ | ⟨j, _, hj⟩
    · rw [← hi']; exact hBeta i'
    · rw [← hj]; exact hBetaPrimeSign j
  have hFiberSum : ∀ {u : ℕ} (b' : Fin u → ℂ) (R' : Fin u → ℂ[X]), (∀ j, b' j ∈ S) → ∀ m : ℕ,
      ∑ b ∈ S, (∑ j ∈ Finset.univ.filter (fun j => b' j = b), R' j).eval (m : ℂ) * b ^ m =
        exponentialPolynomialValue b' R' m := by
    intro u b' R' hb' m
    rw [exponentialPolynomialValue, ← Finset.sum_fiberwise_of_maps_to (g := b') (t := S) (fun j _ => hb' j)
      (fun j => (R' j).eval (m : ℂ) * b' j ^ m)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  have hP0 : ∀ m : ℕ, exponentialPolynomialValue γ (fun a => P (γ a)) m = 0 := by
    intro m
    have h1 : exponentialPolynomialValue γ (fun a => P (γ a)) m = ∑ b ∈ S, (P b).eval (m : ℂ) * b ^ m := by
      rw [exponentialPolynomialValue, hγ]
      exact (Equiv.sum_comp S.equivFin.symm
        (fun x : S => (P x).eval (m : ℂ) * (x : ℂ) ^ m)).trans
        (Finset.sum_coe_sort S (fun b => (P b).eval (m : ℂ) * b ^ m))
    rw [h1, hP]
    simp only [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hFiberSum β Q hBetaMem m, hFiberSum β' Q' hBetaMem11 m, hsum m, sub_self]
  have hz := hRecurrence5 S.card γ (fun a => P (γ a)) hGammaInj2 hGamma hP0
  have hPi : P (β i) = 0 := by
    have h1 := hz (S.equivFin ⟨β i, hBetaMem i⟩)
    rw [hγ] at h1
    simpa only [Equiv.symm_apply_apply] using h1
  have hQi : ∑ i' ∈ Finset.univ.filter (fun i' => β i' = β i), Q i' = Q i := by
    rw [Finset.sum_eq_single i]
    · intro i' hi' hNonzero
      exact absurd (hβ (Finset.mem_filter.1 hi').2) hNonzero
    · intro hi
      exact absurd (by simp : i ∈ Finset.univ.filter fun i' => β i' = β i) hi
  have heq : ∑ j ∈ Finset.univ.filter (fun j => β' j = β i), Q' j = Q i := by
    have h1 := hPi
    rw [hP] at h1
    simp only at h1
    rw [hQi, sub_eq_zero] at h1
    exact h1.symm
  by_cases hex : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, hj, ?_⟩
    rw [← heq, Finset.sum_eq_single j]
    · intro j' hj' hNonzero
      exact absurd (hβ' ((Finset.mem_filter.1 hj').2.trans hj.symm)) hNonzero
    · intro hj'
      exact absurd (by simp [hj] : j ∈ Finset.univ.filter fun j' => β' j' = β i) hj'
  · exfalso
    push Not at hex
    rw [Finset.filter_false_of_mem (fun j _ => hex j), Finset.sum_empty] at heq
    exact hQ i heq.symm

theorem oscillating_window_with_bounds (hRecurrence5 : ExpPolyVanishingUnique) (hClassFormBounds : ClassFormCanonical)
    {B N : ℕ → ℕ → ℕ} (hF : AlgebraicDataBoundWith B) (hS : StrictDominantSignAgreement N) :
    NegativeLeadingWindow (uniformThresholdBound B N) (uniformWindowBound B) := by
  intro k H a u hu r hr s β Q hEvalEq6 hNoNegativeLead M hM
  classical
  obtain ⟨K, _, _, σ, τ, hdeg, hτ, hClosed4⟩ := hF k H a u hu
  obtain ⟨t, betaImage, structureProperties, subgroupXPolynomial, hD0, hDBound6, hBetaBound, hQb, hFormEq2⟩ := hClosed4 r hr
  obtain ⟨hCount, -, -⟩ := hClassFormBounds k H a u hu r hr s β Q hEvalEq6
  have hMatch : ∀ i, ∃ j, σ (betaImage j) = β i ∧ C (σ subgroupXPolynomial)⁻¹ * (structureProperties j).map σ = Q i := fun i =>
    expPoly_terms_match_of_eq hRecurrence5 hEvalEq6.1 hEvalEq6.2.1 hEvalEq6.2.2.1 hFormEq2.1 hFormEq2.2.1
      (fun m => (hEvalEq6.2.2.2 m).symm.trans (hFormEq2.2.2.2 m)) i
  choose f hBetaEq2 hQAux5 using hMatch
  have hQCoeff : ∀ i j, (Q i).coeff j = σ ((structureProperties (f i)).coeff j * subgroupXPolynomial⁻¹) := by
    intro i j
    rw [← hQAux5 i, coeff_C_mul, coeff_map, map_mul, map_inv₀]
    ring
  have hHeight : ∀ x : K, IsIntegralWithHouseBound (B k H) x → scalarHeight x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : IsIntegralWithHouseBound ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := form_height_le_log_of_house_bound K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : scalarHeight x = formHeight2 ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, scalarHeight (x * y) ≤ scalarHeight x + scalarHeight y :=
    fun x y => (scalar_height_bounds_of_identities normalized_log_height_identities K x y).1
  have hinv : ∀ x : K, scalarHeight x⁻¹ = scalarHeight x := fun x => by
    simpa using height_zpow_of_logHeight_bridge normalized_log_height_identities K x (-1)
  have hCoeffBound5 : ∀ i j, scalarHeight ((structureProperties (f i)).coeff j * subgroupXPolynomial⁻¹) ≤ 2 * (B k H : ℝ) := by
    intro i j
    have h1 := hmul ((structureProperties (f i)).coeff j) subgroupXPolynomial⁻¹
    rw [hinv] at h1
    have h2 := hHeight _ (hQb (f i) j)
    have h3 := hHeight _ hDBound6
    linarith
  obtain ⟨alphaValues, hAlphaProp⟩ : ∃ alphaValues : Fin s → K, alphaValues = fun i => betaImage (f i) := ⟨_, rfl⟩
  obtain ⟨eK, heBound⟩ : ∃ eK : Fin s → K,
      eK = fun i => (structureProperties (f i)).coeff (maximalDominantDegree β Q) * subgroupXPolynomial⁻¹ := ⟨_, rfl⟩
  have hSigmaAlpha : ∀ i, σ (alphaValues i) = β i := fun i => by rw [hAlphaProp]; exact hBetaEq2 i
  have hSigmaEq8 : ∀ i, σ (eK i) = (Q i).coeff (maximalDominantDegree β Q) := fun i => by
    rw [heBound, hQCoeff]
  have hlead : ∀ m, dominantLead2 β Q m =
      (modulusLayerSum (fun i => σ (eK i)) (fun i => σ (alphaValues i)) (dominantModulus2 β) m).re := by
    intro m
    simp only [dominantLead2, modulusLayerSum, maximalModulusIndices, hSigmaAlpha, hSigmaEq8]
  have hα0 : ∀ i, alphaValues i ≠ 0 := fun i h0 => hEvalEq6.2.1 i (by rw [← hSigmaAlpha i, h0, map_zero])
  have hAlpha6 : ∀ i, scalarHeight (alphaValues i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := hHeight _ (hBetaBound (f i))
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    rw [hAlphaProp]; push_cast; linarith
  have hEstimate45 : ∀ i, scalarHeight (eK i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    rw [heBound]; push_cast; exact hCoeffBound5 i _
  have hneg : ∃ m₁, (modulusLayerSum (fun i => σ (eK i)) (fun i => σ (alphaValues i))
      (dominantModulus2 β) m₁).re < 0 := by
    obtain ⟨m₁, hm₁⟩ := hNoNegativeLead
    exact ⟨m₁, by rw [← hlead]; exact hm₁⟩
  obtain ⟨m, hm1, hHalfBound, hmV⟩ := exists_negative_in_window σ τ hτ s (2 * B k H) alphaValues eK
    (dominantModulus2 β) hα0 hAlpha6 hEstimate45 hneg M
  rw [← hlead] at hmV
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have heAux4 : maximalDominantDegree β Q ≤ k := by
    refine Finset.sup_le fun i _ => ?_
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hcard : (maximalModulusIndices β).card ≤ k :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]; exact hs)
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      obtain ⟨m₁, hm₁⟩ := hNoNegativeLead
      rw [dominantLead2, maximalModulusIndices, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.sum_empty, Complex.zero_re] at hm₁
      exact absurd hm₁ (lt_irrefl 0)
    · exact h0
  refine ⟨m, hm1, ?_, ?_⟩
  · refine lt_of_lt_of_le hHalfBound (Nat.add_le_add_left ?_ M)
    unfold uniformWindowBound
    exact le_trans (Finset.le_sup (f := fun d => negativeWindowLength s d (2 * B k H))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hdeg)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        negativeWindowLength n d (2 * B k H)) (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  have hMLe3 : uniformThresholdBound B N k H ≤ m := hM.trans hm1
  have hWeightBound : N k H ≤ m := (le_max_left _ _).trans hMLe3
  have hTm : negativeDepthDenominator s (Module.finrank ℚ K) (2 * B k H) * k * k *
      3 ^ (Module.finrank ℚ K * (2 * B k H)) + 1 ≤ m := by
    refine le_trans (Nat.add_le_add_right ?_ 1) ((le_max_right _ _).trans hMLe3)
    exact le_trans (Finset.le_sup (f := fun d => negativeDepthDenominator s d (2 * B k H) * k * k *
        3 ^ (d * (2 * B k H))) (Finset.mem_range.2 (Nat.lt_succ_of_le hdeg)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        negativeDepthDenominator n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H)))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  set e := maximalDominantDegree β Q with he
  set ρ := dominantModulus2 β with hρ
  set SizeCost := negativeDepthDenominator s (Module.finrank ℚ K) (2 * B k H) with hMg
  set Cb : ℝ := (3 : ℝ) ^ (Module.finrank ℚ K * (2 * B k H)) with hC2
  have hMahlerNonneg : (0 : ℝ) < SizeCost := by
    rw [hMg]
    exact Nat.cast_pos.2 (by unfold negativeDepthDenominator nonvanishingDepth; positivity)
  have hPowLe : (SizeCost : ℝ) * k * k * Cb + 1 ≤ m := by
    rw [hC2]; exact_mod_cast hTm
  have hCbNonneg : 0 ≤ Cb := by rw [hC2]; positivity
  have hm0 : (0 : ℝ) < m := by
    have : (0 : ℝ) ≤ (SizeCost : ℝ) * k * k * Cb := by positivity
    linarith
  have hOneLeM : (1 : ℝ) ≤ m := by
    have : (0 : ℝ) ≤ (SizeCost : ℝ) * k * k * Cb := by positivity
    linarith
  have hDominant2 : ∀ i ∈ maximalModulusIndices β, ‖β i‖ = ρ := fun i hi => (Finset.mem_filter.1 hi).2
  have hRhoPos : 0 < ρ := by
    have h1 : ‖β ⟨0, hs0⟩‖₊ ≤ Finset.univ.sup fun i => ‖β i‖₊ :=
      Finset.le_sup (f := fun i => ‖β i‖₊) (Finset.mem_univ _)
    have h2 : ‖β ⟨0, hs0⟩‖ ≤ ρ := by
      rw [hρ, dominantModulus2]; exact_mod_cast h1
    exact lt_of_lt_of_le (norm_pos_iff.2 (hEvalEq6.2.1 _)) h2
  have hCoeffNormBound : ∀ i j, ‖(Q i).coeff j‖ ≤ Cb := by
    intro i j
    rw [hQCoeff, hC2]
    refine ((scalar_height_basic_facts K).2.2.2.2.2 σ _).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans
      (exp_nat_le_three_pow (Module.finrank ℚ K * (2 * B k H)))
    push_cast
    exact mul_le_mul_of_nonneg_left (hCoeffBound5 i j) (Nat.cast_nonneg _)
  obtain ⟨combined_hypotheses, hCombined⟩ : ∃ combined_hypotheses : ℂ, combined_hypotheses = ∑ i ∈ maximalModulusIndices β,
      ∑ j ∈ Finset.range e, (Q i).coeff j * (m : ℂ) ^ j * β i ^ m := ⟨_, rfl⟩
  have hDeg5 : realDominantPart β Q m m = (m : ℝ) ^ e * dominantLead2 β Q m + combined_hypotheses.re := by
    have hsplit : ∑ i ∈ maximalModulusIndices β, (Q i).eval ((m : ℝ) : ℂ) * β i ^ m =
        ((m : ℝ) ^ e : ℝ) * ∑ i ∈ maximalModulusIndices β, (Q i).coeff e * β i ^ m + combined_hypotheses := by
      rw [hCombined, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree < e + 1 := by
        rw [he]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (Q i).natDegree) hi)
      rw [Complex.ofReal_natCast, eval_eq_sum_range' hdi, Finset.sum_range_succ, add_mul,
        Finset.sum_mul]
      push_cast
      ring
    rw [realDominantPart, hsplit, Complex.add_re, Complex.re_ofReal_mul]
    rfl
  have hPointwise : ∀ i ∈ maximalModulusIndices β, ∀ j ∈ Finset.range e,
      (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    intro i hi j hj
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, hDominant2 i hi]
    have hMJ : (m : ℝ) * (m : ℝ) ^ j ≤ (m : ℝ) ^ e := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hOneLeM (Finset.mem_range.1 hj)
    have h1 : ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) ≤ Cb * (m : ℝ) ^ e :=
      mul_le_mul (hCoeffNormBound i j) hMJ (by positivity) hCbNonneg
    calc (m : ℝ) * (‖(Q i).coeff j‖ * (m : ℝ) ^ j * ρ ^ m)
        = ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) * ρ ^ m := by ring
      _ ≤ Cb * (m : ℝ) ^ e * ρ ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg hRhoPos.le _)
      _ = Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have hRest : (m : ℝ) * ‖combined_hypotheses‖ ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    have hX : 0 ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by positivity
    have hce : ((maximalModulusIndices β).card : ℝ) * e ≤ k * k := by
      exact_mod_cast Nat.mul_le_mul hcard heAux4
    calc (m : ℝ) * ‖combined_hypotheses‖
        ≤ (m : ℝ) * ∑ i ∈ maximalModulusIndices β, ∑ j ∈ Finset.range e,
            ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hm0.le
          rw [hCombined]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ = ∑ i ∈ maximalModulusIndices β, ∑ j ∈ Finset.range e,
            (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ maximalModulusIndices β, ∑ _j ∈ Finset.range e, Cb * ((m : ℝ) ^ e * ρ ^ m) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hPointwise i hi j hj
      _ = ((maximalModulusIndices β).card : ℝ) * e * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ k * k * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := mul_le_mul_of_nonneg_right hce hX
      _ = k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have hP0 : 0 < (m : ℝ) ^ e * ρ ^ m := by positivity
  have hProductBound3 : (k : ℝ) * k * Cb < m / SizeCost := by
    rw [lt_div_iff₀ hMahlerNonneg]
    linarith
  have h1 : (m : ℝ) * dominantLead2 β Q m ≤ -(ρ ^ m) * (m / SizeCost) := by
    have h2 : (m : ℝ) * (-(ρ ^ m) / SizeCost) = -(ρ ^ m) * (m / SizeCost) := by ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left hmV hm0.le
  have h3 : (m : ℝ) * combined_hypotheses.re ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) :=
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hm0.le).trans hRest
  have h4 : (m : ℝ) ^ e * ((m : ℝ) * dominantLead2 β Q m) ≤
      (m : ℝ) ^ e * (-(ρ ^ m) * (m / SizeCost)) :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg hm0.le _)
  have h5 : (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / SizeCost) < 0 :=
    mul_neg_of_pos_of_neg hP0 (by linarith)
  have e1 : (m : ℝ) * realDominantPart β Q m m =
      (m : ℝ) ^ e * ((m : ℝ) * dominantLead2 β Q m) + (m : ℝ) * combined_hypotheses.re := by
    rw [hDeg5]; ring
  have e2 : (m : ℝ) ^ e * (-(ρ ^ m) * (m / SizeCost)) + k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) =
      (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / SizeCost) := by ring
  have hV : realDominantPart β Q m m < 0 := by
    have h6 : (m : ℝ) * realDominantPart β Q m m < 0 := by linarith
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg hm0.le hcon]
  have hSign := hS k H a u hu r hr s β Q hEvalEq6 hs0 m hWeightBound
  by_contra hcon
  push Not at hcon
  have hu0 : (0 : ℝ) ≤ u (skolemResiduePeriod k * m + r) := by exact_mod_cast hcon
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hu0 hV.le]

theorem oscillating_window_effective (hRecurrence5 : ExpPolyVanishingUnique) (hClassFormBounds : ClassFormCanonical)
    (hF : AlgebraicDataBoundEffective) (hS : ComputableSignAgreementThreshold) : OscillatingWindowEffective := by
  obtain ⟨B, hBc, hB⟩ := hF
  obtain ⟨N, hContN, hN⟩ := hS
  exact ⟨uniformThresholdBound B N, uniformWindowBound B, computable_uniform_threshold_bound hBc hContN,
    computable_uniform_window_bound hBc, oscillating_window_with_bounds hRecurrence5 hClassFormBounds hB hN⟩

end ArithmeticCore.Roth2.Positivity2
