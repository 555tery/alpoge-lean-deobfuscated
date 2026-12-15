/- Reading edition
Combines polynomial evaluation surjectivity, bounds for truncated constant polynomials and
explicit size estimates to establish the weighted presentation reduction.
-/

import P.NumberFields.P.PresentationAndTaylorLiftingImplications

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

section NumberFieldLemmas
variable (F : Type) [Field F] [NumberField F]

private lemma one_le_abs_discr : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma log_root_discriminant_nonneg : 0 ≤ logRootDiscriminant F :=
  div_nonneg (Real.log_nonneg (one_le_abs_discr F)) (Nat.cast_nonneg _)

private lemma exp_log_approximation_scale_eq :
    Real.exp (logApproximationScale F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscriminant F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold logApproximationScale idealApproximationConstant
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * logRootDiscriminant F = logRootDiscriminant F + logRootDiscriminant F by ring, Real.exp_add]
  ring

private lemma one_le_log_approximation_scale : 1 ≤ logApproximationScale F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * logRootDiscriminant F) :=
    Real.one_le_exp (by linarith [log_root_discriminant_nonneg F])
  have h6 : (6 : ℝ) ≤ Real.exp (logApproximationScale F) := by
    rw [exp_log_approximation_scale_eq]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma two_le_field_parameter : 2 ≤ dual_core_variant F := by
  unfold dual_core_variant; omega

private lemma house_coe_zero3 : house ((0 : 𝓞 F) : F) = 0 := by
  simp [house]

end NumberFieldLemmas

section Bounds

private lemma cubic_size_le_power_bound {m n r g : ℕ} (hm : m + 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    30 * (m + 1) ^ 3 * (r + g) ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (m + 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm 3
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have hpos : 1 ≤ 100 * n * g := by nlinarith
  calc 30 * (m + 1) ^ 3 * (r + g) ≤ 30 * n ^ 3 * (10 * g) := by gcongr; omega
    _ = 300 * (n ^ 3 * g) := by ring
    _ ≤ 1000000 * (n ^ 3 * g ^ 3) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h5)
    _ = (100 * n * g) ^ 3 := by ring
    _ ≤ (100 * n * g) ^ (n + 3) := Nat.pow_le_pow_right hpos (by omega)

private lemma cubic_height_le_uniform_bound {m n : ℕ} {g X : ℝ} (hm : m + 1 ≤ n) (hX : 0 ≤ X) :
    200 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * 10 ^ 6 * g ^ 2 * X) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 3).trans
      (pow_le_pow_right₀ hn' (by norm_num))
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hY
  have h3 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

private lemma scaled_weight_le_uniform_bound {ℓ r : ℝ} {n : ℕ} {g X : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (h : ℓ * r ≤ 2 * 10 ^ 6 * g ^ 2 * X) :
    ℓ * (r * (4 * n)) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * n)
  have h3 := mul_le_mul_of_nonneg_right h1 hY
  have h4 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

end Bounds

section Lifts
variable {F : Type} [Field F] [NumberField F]

private lemma polynomial_weight_bound_mono2 {r k k' : ℕ} {ℓ B B' : ℝ} {P : MvPolynomial (Fin r) ℤ} (hk : k ≤ k')
    (hB : B ≤ B') (h : hasWeightedPolynomialBound ℓ k P B) : hasWeightedPolynomialBound ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

private lemma truncated_bound_of_eq_constant {r m : ℕ} (ℓ : ℝ) (x : 𝓞 F) {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : congrBelowDegree m η (MvPolynomial.C x)) : hasWeightedJetBound ℓ m η (house (x : F)) := by
  intro μ hμ
  rw [h μ hμ, MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0
    simp
  · rw [house_coe_zero3, zero_mul]
    exact house_nonneg _

private lemma surjective_aeval_of_presentation (hN : weightedPolynomialEstimates) {r : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ}
    (hP : BoundedIntegralPresentationWithFrame s ℓ Λ) :
    Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => MvPolynomial.aeval s P) := by
  intro x
  obtain ⟨c, hc, -⟩ := hP.jacobianMatrix.lift x
  obtain ⟨P, -, hPc⟩ := (hN F r 0 0 0 s ℓ (∑ J, |(c J : ℝ)| * Real.exp (ℓ * J.card)) 0
    hP.house_le_of_places).2.2 c fun J =>
      Finset.single_le_sum (f := fun J => |(c J : ℝ)| * Real.exp (ℓ * J.card))
        (fun J _ => by positivity) (Finset.mem_univ J)
  exact ⟨P, hPc.trans hc⟩

end Lifts

theorem weighted_presentation_reduction : weightedPresentationReduction := by
  unfold weightedPresentationReduction weightedPresentationStatement
  intro hGridEval hGSize hGroupEstimate2 hValuationAux12 F _ _ n K hn
  have h0 : house (((0 : 𝓞 F) : 𝓞 F) : F) ≤ Real.exp (3 * logApproximationScale F) := by
    rw [house_coe_zero3]
    exact (Real.exp_pos _).le
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, -, -, hoff, hP⟩ := hGridEval F K 0 h0
  have hg := two_le_field_parameter F
  have hX : 0 ≤ logApproximationScale F + Real.log ((K : ℝ) + 1) := by
    have := one_le_log_approximation_scale F
    have : 0 ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    linarith
  have hsurj := surjective_aeval_of_presentation hGSize hP
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.house_le_of_places _, ?_,
    fun j u hu => hoff _ u hu, fun m hm => Classical.choice ?_⟩⟩
  · calc r * (4 * n) ≤ 9 * dual_core_variant F * (4 * n) := Nat.mul_le_mul_right _ hr
      _ ≤ 40 * n * dual_core_variant F := by nlinarith
  · refine ⟨hP.size.1, ?_⟩
    unfold presentationHeightBound
    push_cast
    exact scaled_weight_le_uniform_bound hn hX hP.size.2.1
  · have hm' : m + 1 ≤ n := hm
    refine hValuationAux12 F r (m + 1) (4 * n) s ℓ _ _ (Nat.succ_pos m) (by omega) fun x hx => ?_
    obtain ⟨P, hPx⟩ := hx r s hsurj
    have hIndexJ : congrBelowDegree (m + 1) (taylorExpansion s P) (MvPolynomial.C x) := hPx
    obtain ⟨P', hPEq4, hCoeffValLeOne⟩ :=
      hGroupEstimate2 F r (m + 1) s ℓ _ (house (x : F)) hP (house_nonneg _) P (truncated_bound_of_eq_constant ℓ x hIndexJ)
    refine ⟨P', fun μ hμ => (hPEq4 μ hμ).trans (hIndexJ μ hμ), polynomial_weight_bound_mono2 (by omega) ?_ hCoeffValLeOne⟩
    have hT : 30 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((r : ℝ) + dual_core_variant F) ≤ presentationLiftBound F n := by
      unfold presentationLiftBound
      exact_mod_cast cubic_size_le_power_bound hm' hr hg
    have hH : 200 * ((m + 1 : ℕ) : ℝ) ^ 3 *
        (2 * 10 ^ 6 * (dual_core_variant F : ℝ) ^ 2 * (logApproximationScale F + Real.log ((K : ℝ) + 1))) ≤
          presentationHeightBound F n K := by
      unfold presentationHeightBound
      exact cubic_height_le_uniform_bound hm' hX
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT) (house_nonneg _))
      (Real.exp_le_exp.mpr hH)

end ArithmeticCore.NumberFields
