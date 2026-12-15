/- Reading edition
Uses discrete valuation gaps for powers of exponent at least seven and removes unit
coefficients from ratios to derive a conditional number field bound.
-/

import P.Arithmetic.M.MixedPowerAndExceptionalFiniteness

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open NumberField IsDedekindDomain GaussNorm
open Classical Height Module

namespace number_field_power_bound_reduction

theorem discrete_power_gap_and_exp_neg_eight (u : WithZero (Multiplicative ℤ)) (hu0 : u ≠ 0) (hu1 : u ≤ 1) (n : ℕ) (hn : 7 ≤ n) :
    (u ^ n = 1 ∨ u ^ n ≤ WithZero.exp (-7 : ℤ)) ∧ (u ^ n = WithZero.exp (-8 : ℤ) → n = 8) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, u = WithZero.exp a := ⟨WithZero.log u, (WithZero.exp_log hu0).symm⟩
  have ha : a ≤ 0 := by
    rw [← WithZero.exp_zero] at hu1
    exact WithZero.exp_le_exp.mp hu1
  have hn' : (7 : ℤ) ≤ n := by exact_mod_cast hn
  rw [← WithZero.exp_nsmul]
  refine ⟨?_, fun h => ?_⟩
  · rcases eq_or_lt_of_le ha with h0 | h0
    · left
      simp [h0]
    · right
      rw [WithZero.exp_le_exp, nsmul_eq_mul]
      nlinarith
  · rw [WithZero.exp_inj, nsmul_eq_mul] at h
    have h1 : -1 ≤ a := by nlinarith
    have h2 : a ≠ 0 := by
      rintro rfl
      simp at h
    have h3 : a = -1 := by omega
    subst h3
    omega

theorem prime_sum_le_sum_log_abs_norm {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop)
    (T : Set (HeightOneSpectrum (𝓞 F))) (hT : T.Finite) (h : ∀ v, P v → v ∈ T) :
    primeLogNormSum P ≤ ∑ v ∈ hT.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
  have hsub : {v | P v} ⊆ T := h
  calc primeLogNormSum P = ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) := rfl
    _ = ∑ v ∈ (hT.subset hsub).toFinset, Real.log (Ideal.absNorm v.asIdeal) :=
        finsum_mem_eq_finite_toFinset_sum _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Set.Finite.toFinset_subset_toFinset.mpr hsub) fun _ _ _ => Real.log_natCast_nonneg _

theorem valuation_eq_one_of_not_lt_of_inv_not_lt {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (c : F)
    (hc : c ≠ 0) (h1 : ¬ 1 < v.valuation F c) (h2 : ¬ 1 < v.valuation F c⁻¹) :
    v.valuation F c = 1 := by
  have hc' : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  rw [map_inv₀, not_lt, inv_le_one₀ (zero_lt_iff.mpr hc')] at h2
  exact le_antisymm (not_lt.mp h1) h2

theorem valuation_power_ratio_of_unit_coeffs {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (c x : Fin 4 → F) (n : Fin 4 → ℕ) (hc : ∀ i, v.valuation F (c i) = 1) (i : Fin 4) :
    v.valuation F (c i * x i ^ n i / (c 0 * x 0 ^ n 0)) =
      v.valuation F (x i) ^ n i * (v.valuation F (x 0) ^ n 0)⁻¹ := by
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hc, hc, one_mul, one_mul, div_eq_mul_inv]

end number_field_power_bound_reduction

theorem number_field_power_bound_reduction : MixedPowerFinitenessReduction := by
  intro e C G G' A hW hO F _ _ S c hS
  classical
  set T : Set (HeightOneSpectrum (𝓞 F)) := S ∪ ⋃ i, (HeightOneSpectrum.Support (𝓞 F) (c i) ∪
    HeightOneSpectrum.Support (𝓞 F) (c i)⁻¹) with hT
  have hAuxEstimate5 : T.Finite := hS.union (Set.finite_iUnion fun i =>
    (HeightOneSpectrum.Support.finite _ _).union (HeightOneSpectrum.Support.finite _ _))
  set mem_of_integral3 : ℝ := ∑ v ∈ hAuxEstimate5.toFinset, Real.log (Ideal.absNorm v.asIdeal) with hGramLower
  set B : ℝ := ((2 * ArithmeticCore.DiophantineExamples.ExplicitInequalities2.quadraticDegreeBound ((e 3 + 3) ^ 3) : ℕ) : ℝ) * mem_of_integral3 +
    (bound (C 3 (finrank ℚ F)) ((e 3 + 3) ^ 3) (finrank ℚ F) G G' A : ℝ) *
      (1 + Real.log |(discr F : ℝ)|) with hB
  refine Set.Finite.subset ((Set.finite_iUnion fun i => hO F T i hAuxEstimate5).union
    (Set.Finite.pi (t := fun _ : Fin 4 => {y : F | logHeight₁ y ≤ B})
      fun _ => NumberField.finite_setOfPred_logHeight₁_le F B)) ?_
  rintro s ⟨hProp, x, n, ⟨second_scaled_block_le_D_one, hnUpper⟩, hsx, hprim⟩
  have hd : c 0 * x 0 ^ n 0 ≠ 0 := by
    intro h
    apply hProp.2.1 0
    rw [(hsx 0).2, h, div_zero]
  have hs0 : s 0 = 1 := by rw [(hsx 0).2, div_self hd]
  have hcx : ∀ i, c i ≠ 0 ∧ x i ≠ 0 := by
    intro i
    have hni : n i ≠ 0 := by have := (hsx i).1; omega
    constructor
    · intro h
      apply hProp.2.1 i
      rw [(hsx i).2, h, zero_mul, zero_div]
    · intro h
      apply hProp.2.1 i
      rw [(hsx i).2, h, zero_pow hni, mul_zero, zero_div]
  have hloc : ∀ v ∉ T, (∀ i, v.valuation F (s i) =
      v.valuation F (x i) ^ n i * (v.valuation F (x 0) ^ n 0)⁻¹) ∧
      (∀ i, v.valuation F (x i) ≠ 0 ∧ v.valuation F (x i) ≤ 1) ∧
      (∃ k, v.valuation F (x k) ^ n k = 1) ∧ v.valuation F (x 0) ^ n 0 ≠ 0 := by
    intro v hWitness
    have hMem : v ∉ S := fun h => hWitness (Or.inl h)
    have hc1 : ∀ i, v.valuation F (c i) = 1 := by
      intro i
      refine number_field_power_bound_reduction.valuation_eq_one_of_not_lt_of_inv_not_lt v (c i) (hcx i).1 (fun h => hWitness ?_) (fun h => hWitness ?_)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inl h⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inr h⟩)
    have hsup := hprim v hMem
    have hx1 : ∀ i, v.valuation F (x i) ≤ 1 := by
      intro i
      rw [← hsup]
      exact Finset.le_sup (f := fun i => v.valuation F (x i)) (Finset.mem_univ i)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v.valuation F (x i))
    refine ⟨fun i => by rw [(hsx i).2]; exact number_field_power_bound_reduction.valuation_power_ratio_of_unit_coeffs v c x n hc1 i,
      fun i => ⟨(Valuation.ne_zero_iff _).mpr (hcx i).2, hx1 i⟩, ⟨k, ?_⟩,
      pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hcx 0).2)⟩
    have hkBound5 : v.valuation F (x k) = 1 := hk.symm.trans hsup
    rw [hkBound5, one_pow]
  have hAuxEstimate14 : smallOrderCount s ≤ mem_of_integral3 := by
    unfold smallOrderCount
    apply number_field_power_bound_reduction.prime_sum_le_sum_log_abs_norm _ T hAuxEstimate5
    intro v hWitness
    by_contra hVZero
    obtain ⟨hVal2, hu, ⟨k, hk⟩, hD⟩ := hloc v hVZero
    obtain ⟨i, j, hmax, hlt, hgt⟩ := hWitness
    have hNondeg4 : (v.valuation F (x 0) ^ n 0)⁻¹ ≠ 0 := inv_ne_zero hD
    have huNonzero2 : v.valuation F (x j) ^ n j = 1 := by
      refine le_antisymm (pow_le_one₀ zero_le (hu j).2) ?_
      have := mul_le_mul_left (hmax k) (v.valuation F (x 0) ^ n 0)
      rw [hVal2 k, hVal2 j, inv_mul_cancel_right₀ hD, inv_mul_cancel_right₀ hD, hk] at this
      exact this
    have hq : v.valuation F (s i / s j) = v.valuation F (x i) ^ n i := by
      rw [map_div₀, hVal2 i, hVal2 j, huNonzero2, one_mul, mul_div_assoc, div_self hNondeg4, mul_one]
    rw [hq] at hlt hgt
    rcases (number_field_power_bound_reduction.discrete_power_gap_and_exp_neg_eight _ (hu i).1 (hu i).2 (n i) (hsx i).1).1 with h | h
    · exact absurd h (ne_of_lt hlt)
    · exact absurd h (not_le.mpr hgt)
  have hPEq11 : ∀ v ∉ T, v.valuation F (s second_scaled_block_le_D_one) ≠
      WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j) := by
    intro v hWitness
    obtain ⟨hVal2, hx, ⟨k, hk⟩, hD⟩ := hloc v hWitness
    have hsup : (Finset.univ.sup fun j => v.valuation F (s j)) =
        (v.valuation F (x 0) ^ n 0)⁻¹ := by
      refine le_antisymm (Finset.sup_le fun j _ => ?_) ?_
      · rw [hVal2 j]
        calc _ ≤ 1 * (v.valuation F (x 0) ^ n 0)⁻¹ :=
              mul_le_mul_left (pow_le_one₀ zero_le (hx j).2) _
          _ = _ := one_mul _
      · calc (v.valuation F (x 0) ^ n 0)⁻¹ = v.valuation F (s k) := by rw [hVal2 k, hk, one_mul]
          _ ≤ _ := Finset.le_sup (f := fun j => v.valuation F (s j)) (Finset.mem_univ k)
    rw [hsup, hVal2 second_scaled_block_le_D_one]
    intro h
    exact hnUpper ((number_field_power_bound_reduction.discrete_power_gap_and_exp_neg_eight _ (hx second_scaled_block_le_D_one).1 (hx second_scaled_block_le_D_one).2 _ (hsx second_scaled_block_le_D_one).1).2
      (mul_right_cancel₀ (inv_ne_zero hD) h))
  rcases hW F s hProp with hY | hY
  · exact Or.inl (Set.mem_iUnion.mpr ⟨second_scaled_block_le_D_one, hs0, hProp, hY, hPEq11⟩)
  · have hlh : logHeight s ≤ B := hY.trans (by rw [hB]; gcongr)
    refine Or.inr (Set.mem_univ_pi.mpr fun j => ?_)
    show logHeight₁ (s j) ≤ B
    refine le_trans ?_ hlh
    have thetaLevel : ![s j, 1] = s ∘ ![j, 0] := by
      funext k
      fin_cases k <;> simp [hs0]
    rw [logHeight₁_eq_logHeight, thetaLevel]
    exact logHeight_comp_le _ _

end ArithmeticCore.DiophantineExamples.Field
