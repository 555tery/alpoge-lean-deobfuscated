/- Reading edition
Bounds complex determinants by n! times row norms, studies the rescaled norm N^(m/2) with
homogeneity, continuity and unit bounds, gives minorants for homogeneous functions, and
proves density of field embeddings containing i.
-/

import Mathlib

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.minProd_properties
open scoped ENNReal NNReal

variable {n : ℕ}

lemma norm_det_le_factorial_mul_prod_norm (γ : Fin n → Fin n → ℂ) : ‖(Matrix.of γ).det‖ ≤ n.factorial * ∏ k, ‖γ k‖ := by
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]
  calc ‖∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, γ (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, γ (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ k, ‖γ k‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h1 : ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, γ (σ i) i‖ = ∏ i, ‖γ (σ i) i‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]
        rw [h1]
        calc ∏ i, ‖γ (σ i) i‖ ≤ ∏ i, ‖γ (σ i)‖ := by
              exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (γ (σ i)) i)
          _ = ∏ k, ‖γ k‖ := Equiv.prod_comp σ (fun k => ‖γ k‖)
    _ = n.factorial * ∏ k, ‖γ k‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma enorm_det_le_factorial_mul_prod (γ : Fin n → Fin n → ℂ) : ‖(Matrix.of γ).det‖ₑ ≤ n.factorial * ∏ k, ‖γ k‖ₑ := by
  have h := ENNReal.ofReal_le_ofReal (norm_det_le_factorial_mul_prod_norm γ)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)] at h
  simpa [ofReal_norm] using h

def scale2 (m : ℕ) (N : (Fin n → ℂ) → ℝ≥0∞) (c : Fin n → ℂ) : ℝ≥0∞ := N c ^ (m / 2 : ℝ)

lemma two_div_mul_div_two_eq_one (m : ℕ) (hm : 0 < m) : (2 / m : ℝ) * (m / 2 : ℝ) = 1 := by
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

lemma tensor_pow_smul2 (m : ℕ) (hm : 0 < m) (N : (Fin n → ℂ) → ℝ≥0∞)
    (hHomog23 : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c) (a : ℂ) (c : Fin n → ℂ) :
    scale2 m N (a • c) = ‖a‖ₑ * scale2 m N c := by
  unfold scale2
  rw [hHomog23, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, two_div_mul_div_two_eq_one m hm, ENNReal.rpow_one]

lemma scaled_norm_rpow_two_div_eq (m : ℕ) (hm : 0 < m) (N : (Fin n → ℂ) → ℝ≥0∞) (c : Fin n → ℂ) :
    scale2 m N c ^ (2 / m : ℝ) = N c := by
  unfold scale2
  rw [← ENNReal.rpow_mul, mul_comm, two_div_mul_div_two_eq_one m hm, ENNReal.rpow_one]

lemma scaled_norm_le_one {m : ℕ} {N : (Fin n → ℂ) → ℝ≥0∞} {c : Fin n → ℂ} (h : N c ≤ 1) : scale2 m N c ≤ 1 :=
  ENNReal.rpow_le_one h (by positivity)

lemma continuous_scaled_norm (m : ℕ) {N : (Fin n → ℂ) → ℝ≥0∞} (h : Continuous N) : Continuous (scale2 m N) :=
  (ENNReal.continuous_rpow_const (y := (m / 2 : ℝ))).comp h

lemma exists_pos_mul_enorm_le_of_homogeneous (f : (Fin n → ℂ) → ℝ≥0∞) (hc : Continuous f) (hpos : ∀ c ≠ 0, 0 < f c)
    (hHomog23 : ∀ (a : ℂ) c, f (a • c) = ‖a‖ₑ * f c) : ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ c, κ * ‖c‖ₑ ≤ f c := by
  rcases (Metric.sphere (0 : Fin n → ℂ) 1).eq_empty_or_nonempty with he | hNonzero
  · refine ⟨1, one_pos, fun c => ?_⟩
    have hc0 : c = 0 := by
      by_contra h
      have : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
        simp [norm_smul, h]
      rw [he] at this; exact this
    simp [hc0]
  · obtain ⟨u, hu, hMin2⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMinOn hNonzero hc.continuousOn
    have hu0 : u ≠ 0 := by
      intro h; simp [h] at hu
    refine ⟨f u, hpos u hu0, fun c => ?_⟩
    by_cases hc0 : c = 0
    · simp [hc0]
    have hComparison5 : (‖c‖ : ℂ) ≠ 0 := by simpa using hc0
    have hmem : ((‖c‖ : ℂ)⁻¹) • c ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
      simp [norm_smul, hc0]
    have h1 : f u ≤ f (((‖c‖ : ℂ)⁻¹) • c) := hMin2 hmem
    have hnorm : ‖(‖c‖ : ℂ)‖ₑ = ‖c‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      congr 1
      simp
    have e : c = (‖c‖ : ℂ) • (((‖c‖ : ℂ)⁻¹) • c) := by rw [smul_smul, mul_inv_cancel₀ hComparison5, one_smul]
    have h2 : f c = ‖c‖ₑ * f (((‖c‖ : ℂ)⁻¹) • c) := by
      rw [← hnorm, ← hHomog23]; exact congrArg f e
    rw [h2, mul_comm]
    gcongr

lemma dense_range_of_exists_sqrt_neg_one {L : Type} [Field L] (τ : L →+* ℂ) (hi : ∃ i : L, i ^ 2 = -1) :
    Dense (Set.range τ) := by
  obtain ⟨i, hi⟩ := hi
  have hτ : τ i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  obtain ⟨J, hIndexJ⟩ : ∃ J : L, τ J = Complex.I := by
    have h0 : (τ i - Complex.I) * (τ i + Complex.I) = 0 := by
      linear_combination hτ - Complex.I_sq
    rcases mul_eq_zero.1 h0 with h | h
    · exact ⟨i, sub_eq_zero.1 h⟩
    · exact ⟨-i, by rw [map_neg]; linear_combination -h⟩
  have hd : DenseRange (fun p : ℚ × ℚ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
    have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have h2 : DenseRange (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) :=
      Complex.equivRealProdCLM.symm.surjective.denseRange
    have h3 := h2.comp h1 Complex.equivRealProdCLM.symm.continuous
    convert h3 using 1
    funext p
    apply Complex.ext <;> simp
  refine Dense.mono ?_ hd
  rintro _ ⟨p, rfl⟩
  exact ⟨(p.1 : L) + (p.2 : L) * J, by simp [hIndexJ]⟩

lemma dense_matrices_with_entries_in_range {L : Type} [Field L] (τ : L →+* ℂ) (hi : ∃ i : L, i ^ 2 = -1) :
    Dense {x : Fin n → Fin n → ℂ | ∀ k j, x k j ∈ Set.range τ} := by
  have h := dense_range_of_exists_sqrt_neg_one τ hi
  have e : {x : Fin n → Fin n → ℂ | ∀ k j, x k j ∈ Set.range τ} =
      Set.univ.pi fun _ => Set.univ.pi fun _ => Set.range τ := by
    ext x; simp [Set.mem_pi]
  rw [e]
  exact dense_pi _ fun _ _ => dense_pi _ fun _ _ => h

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.minProd_properties
