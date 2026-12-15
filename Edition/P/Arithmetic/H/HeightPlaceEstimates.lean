/- Reading edition
Proves the normalized pole contribution is bounded by height, the height of x − 1728
exceeds that of x by at most log 3456, and primes dividing m contribute at most log m.
-/

module
public import P.Arithmetic.L.LocalWeightsAndRadicalReduction
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma posLog_inv_place_eq (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x⁻¹) =
      ((max 0 (projectiveVanishingOrder v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have hVal2 : v.valuation F x⁻¹ = WithZero.exp (projectiveVanishingOrder v x) := by
    rw [map_inv₀, projectiveVanishingOrder, WithZero.exp_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', hVal2,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ projectiveVanishingOrder v x : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ projectiveVanishingOrder v x)) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma pole_sum_le_height (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (projectiveVanishingOrder v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
      finrank ℚ F ≤ ht x := by
  rw [ht, ← Height.logHeight₁_inv x, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [posLog_inv_place_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

private lemma height_sub_1728_le2 (x : F) : ht (x - 1728) ≤ ht x + log 3456 := by
  have h1728 : ht (1728 : F) = log 1728 := by
    have h := ht_intCast2 (F := F) 1728
    norm_num at h
    exact h
  have hConst3456 : log (3456 : ℝ) = log 1728 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h := ht_sub_le x 1728
  linarith

private lemma one_le_order_nat_cast_of_valuation_ne_one2 (v : HeightOneSpectrum (𝓞 F)) {m : ℕ} (hm : (m : F) ≠ 0)
    (hWitness : v.valuation F (m : F) ≠ 1) : 1 ≤ projectiveVanishingOrder v (m : F) := by
  have h0 : v.valuation F (m : F) ≠ 0 := by simpa using hm
  have hle : v.valuation F (m : F) ≤ 1 := by
    simpa using v.valuation_le_one (m : 𝓞 F)
  have hlt := lt_of_le_of_ne hle hWitness
  rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at hlt
  rw [projectiveVanishingOrder]
  omega

private lemma support_norm_sum_le_log (m : ℕ) (hm : 1 ≤ m) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ log m := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hHeight : ht (m : F) = log m := by
    have h := ht_intCast2 (F := F) (m : ℤ)
    push_cast at h
    rwa [abs_of_nonneg (Nat.cast_nonneg _), max_eq_left (by exact_mod_cast hm)] at h
  refine le_trans ?_ ((pole_sum_le_height (m : F)).trans hHeight.le)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hout (v : HeightOneSpectrum (𝓞 F)) (hWitness : v ∉ valuationSupport (m : F)) :
      v.valuation F (m : F) = 1 := by
    rw [mem_valuationSupport_iff hm0] at hWitness
    exact not_not.1 hWitness
  have h1 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ∑ᶠ (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) ⊆ valuationSupport (m : F) := by
    intro v hWitness
    by_contra h
    exact hWitness (by simp [hout v h])
  have h2 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ((max 0 (projectiveVanishingOrder v (m : F)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) ⊆
        valuationSupport (m : F) := by
    intro v hWitness
    by_contra h
    exact hWitness (by simp [projectiveVanishingOrder, hout v h])
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hN : (0 : ℝ) ≤ log (Ideal.absNorm v.asIdeal) := log_natCast_nonneg _
  rw [finsum_eq_if]
  split_ifs with hWitness
  · have h := one_le_order_nat_cast_of_valuation_ne_one2 v hm0 hWitness
    have h' : (1 : ℝ) ≤ ((max 0 (projectiveVanishingOrder v (m : F)) : ℤ) : ℝ) := by exact_mod_cast le_max_of_le_right h
    nlinarith
  · positivity

theorem height_place_estimates : ElementaryHeightAndPrimeBounds :=
  fun _ _ _ x m hm ↦ ⟨pole_sum_le_height x, height_sub_1728_le2 x, support_norm_sum_le_log m hm⟩

end ArithmeticCore.ExtendedVars.RationalPlaces
