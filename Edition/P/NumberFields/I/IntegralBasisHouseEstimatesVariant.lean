/- Reading edition
Variant of logarithmic house estimates with explicit bounds from house bounds and an
embedding of option types into subsets. Derives an integral basis consequence under
additional reducedness hypotheses.
-/

import P.NumberFields.N.NumberFieldApproximationAndGrowthBounds

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
    ArithmeticCore.NumberFields.SlopeEstimates.Bounded2.monomialBasisExists

variable {F : Type} [Field F] [NumberField F]

private theorem log_root_discriminant_nonneg3 : 0 ≤ logRootDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem log_house_one9 : logHouse (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [logHouse, h]

private theorem log_house_zero3 : logHouse (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [logHouse, h]

private theorem house_le_exp_log_house (x : 𝓞 F) : house (x : F) ≤ Real.exp (logHouse x) := by
  rw [logHouse, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem logHouse_le_log {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (a : F) ≤ B) :
    logHouse a ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

private theorem exists_embedding_option_finset {ι : Type} [Fintype ι] {r : ℕ} (h : Fintype.card ι + 1 ≤ 2 ^ r) :
    ∃ e : Option ι ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option ι ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem two_pow_clog_le (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (2 * d + 1) ≤ 8 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (2 * d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (2 * d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < 2 * d + 1 at h
  omega

theorem integral_basis_consequence : monomialBasisReduction := by
  intro hR hRefinement hProb reduced F _ _ n hn
  classical
  have hd : 1 ≤ finrank ℚ F := finrank_pos
  obtain ⟨δ, hKey9, hDeltaNonneg, hDeltaHeight2⟩ := exists_nonzero_mem_different_house_le (F := F)
  set Δ : 𝓞 F := δ ^ n ^ 3 with hDeltaDef2
  have hDiscNeZero : Δ ≠ 0 := pow_ne_zero _ hDeltaNonneg
  have hDeltaMul4 : ∀ t : 𝓞 F, HasConstantTaylorJet n (Δ * t) := fun t => hRefinement F n δ t hKey9
  obtain ⟨k, β, projHeight_factorial, hBetaSpec7, hBetaScaleLeH, hBetaLe2⟩ :=
      exists_bounded_constant_jet_generators hR reduced n hDiscNeZero hDeltaMul4
  set d := finrank ℚ F with hDegreeLe
  set l := logRootDiscriminant F with hl
  have hLowerBound : 0 ≤ l := log_root_discriminant_nonneg3
  set K : ℝ := (d : ℝ) ^ (Nat.clog 2 d + 3) with hKEq
  set H : ℝ := max 1 (house (Δ : F)) with hH
  set G : ℝ := 32 * K * Real.exp l * H with hG
  have hBasicBound : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 1 ≤ K := one_le_pow₀ hBasicBound
  have hOneLeH : 1 ≤ H := le_max_left _ _
  have hE : 1 ≤ Real.exp l := Real.one_le_exp hLowerBound
  have hOneLeProd7 : 1 ≤ K * Real.exp l * H :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hE) hOneLeH
  have hGOne : 1 ≤ G := by
    have : G = 32 * (K * Real.exp l * H) := by rw [hG]; ring
    linarith
  have hframe : 16 * d * idealApproximationConstant F * house (Δ : F) ≤ G := by
    have h3 : (d : ℝ) ^ 3 ≤ K := pow_le_pow_right₀ hBasicBound (by omega)
    calc 16 * (d : ℝ) * idealApproximationConstant F * house (Δ : F) = 32 * (d : ℝ) ^ 3 * Real.exp l * house (Δ : F) := by
          rw [idealApproximationConstant]
          ring
      _ ≤ 32 * K * Real.exp l * H :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (le_max_right _ _)
            (house_nonneg _) (by positivity)
  obtain ⟨adjugateTracePairing, hbf, hFrameBound4⟩ := hProb F Δ G hDiscNeZero hframe
  have hFrameMem2 : ∀ i, HasConstantTaylorJet n (adjugateTracePairing i) := fun i => by
    obtain ⟨t, ht⟩ := hFrameBound4 i
    rw [ht]
    exact hDeltaMul4 t
  set x := Real.log (2 * G) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  set r := Nat.clog 2 (2 * d + 1) with hr
  obtain ⟨e, he⟩ := exists_embedding_option_finset (ι := Fin d ⊕ Fin k) (r := r) (by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * d + 1)
    have h2 : k ≤ d := projHeight_factorial
    simp only [Fintype.card_sum, Fintype.card_fin]
    show d + k + 1 ≤ 2 ^ Nat.clog 2 (2 * d + 1)
    omega)
  set m : Option (Fin d ⊕ Fin k) → 𝓞 F := fun o => o.elim 1 (Sum.elim adjugateTracePairing β) with hm
  have hOneMem9 : HasConstantTaylorJet n (1 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 1
  have hZero15 : HasConstantTaylorJet n (0 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 0
  have hMMem : ∀ o, HasConstantTaylorJet n (m o) := by
    rintro (_ | i | j)
    · exact hOneMem9
    · exact hFrameMem2 i
    · exact hBetaSpec7 j
  have hLogHouseM : ∀ o, logHouse (m o) ≤ x := by
    rintro (_ | i | j)
    · exact log_house_one9.trans_le hx0
    · exact logHouse_le_log (by linarith) (hbf.1 i)
    · refine logHouse_le_log (by linarith) ((hBetaScaleLeH j).trans ?_)
      have hkBound2 : (k : ℝ) ^ (Nat.clog 2 k + 2) ≤ K :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast projHeight_factorial) _).trans
          (pow_le_pow_right₀ hBasicBound (by have := Nat.clog_mono_right 2 projHeight_factorial; omega))
      have h1 : (k : ℝ) ^ (Nat.clog 2 k + 2) * (house (Δ : F) * Real.exp l) ≤ K * (H * Real.exp l) :=
        mul_le_mul hkBound2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by linarith)
      have h2 : 0 ≤ K * (H * Real.exp l) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.exp_pos _).le)
      have h3 : 2 * G = 64 * (K * (H * Real.exp l)) := by rw [hG]; ring
      linarith
  have hHeightLe27 : Real.log H ≤ (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
    set B : ℝ := 8 * (d : ℝ) ^ 2 * Real.exp (2 * l) with hB
    have hB1 : 1 ≤ B := by
      have : 1 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hBasicBound) (Real.one_le_exp (by linarith))
      linarith
    have hDeltaAux14 : house (δ : F) ≤ B := hDeltaHeight2.trans (by
      have : 0 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) := by positivity
      linarith)
    have hDeltaBound17 : house (Δ : F) ≤ B ^ (n ^ 3) := by
      have hc : ((Δ : 𝓞 F) : F) = (δ : F) ^ (n ^ 3) := by rw [hDeltaDef2]; push_cast; rfl
      rw [hc]
      exact (NumberField.house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) hDeltaAux14 _)
    have hEntropyB : H ≤ B ^ (n ^ 3) := max_le (one_le_pow₀ hB1) hDeltaBound17
    calc Real.log H ≤ Real.log (B ^ (n ^ 3)) := Real.log_le_log (by linarith) hEntropyB
      _ = (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
        rw [Real.log_pow, hB, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp,
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
  refine ⟨⟨r, two_pow_clog_le d hd, Function.extend e m 0, x, ?_, fun I => ?_, ⟨fun I => ?_, ?_⟩, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hMMem o
    · rw [Function.extend_apply' _ _ _ h]
      exact hZero15
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hLogHouseM o
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, log_house_zero3]
      exact hx0
  · have := log_scaled_height_le (d := d) hd hn hLowerBound hOneLeH hHeightLe27
    simpa [taylorJetHeightBound] using this
  · intro y z hy hyz hxz
    have hpos : 0 ≤ Real.exp (z + degreeLogConstant F - x) := (Real.exp_pos _).le
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨0, by simp, fun _ => rfl, fun I => by simpa using hpos⟩
    obtain ⟨a, ha, hDiff3⟩ := exists_int_combination_house_approx hGOne hbf (y : F)
    set rem : 𝓞 F := y - ∑ i, (a i : 𝓞 F) * adjugateTracePairing i with hCoeffEq24
    have hRemEq : ((rem : 𝓞 F) : F) = (y : F) - ∑ i, (a i : F) * (adjugateTracePairing i : F) := by
      rw [hCoeffEq24]
      push_cast
      rfl
    have hRemMem : HasConstantTaylorJet n rem := by
      have hyL : y ∈ constantJetSubmodule hR n := hy
      have hs : ∑ i, (a i : 𝓞 F) * adjugateTracePairing i ∈ constantJetSubmodule hR n :=
        Submodule.sum_mem _ fun i _ => by
          rw [← zsmul_eq_mul]
          exact Submodule.smul_mem _ _ (show adjugateTracePairing i ∈ constantJetSubmodule hR n from hFrameMem2 i)
      exact (constantJetSubmodule hR n).sub_mem hyL hs
    have hRemHouse : house ((rem : 𝓞 F) : F) ≤ 2 * d * G := hRemEq ▸ hDiff3
    obtain ⟨c', hc', hCoeffNorm⟩ := hBetaLe2 rem hRemMem
    set cc : Option (Fin d ⊕ Fin k) → ℤ := fun o => o.elim 0 (Sum.elim a c') with hcc
    refine ⟨Function.extend e cc 0, ?_, fun h => absurd h hy0, fun I => ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option, Fintype.sum_sum_type]
      · simp only [e.injective.extend_apply]
        change y = ((0 : ℤ) : 𝓞 F) * 1 + (∑ i, (a i : 𝓞 F) * adjugateTracePairing i + ∑ j, (c' j : 𝓞 F) * β j)
        rw [← hc', hCoeffEq24]
        ring
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        rcases o with _ | i | j
        · simpa [hcc] using hpos
        · show |(a i : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (ha i).trans (approx_coeff_bound_le_exp hd hGOne hxz
            ((house_le_exp_log_house y).trans (Real.exp_le_exp.2 hyz)))
        · show |(c' j : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (hCoeffNorm j).trans (reduced_coeff_factor_le_exp hd projHeight_factorial hGOne hxz (house_nonneg _) hRemHouse)
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
