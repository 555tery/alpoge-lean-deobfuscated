/- Reading edition
Computes coefficients of linear forms ∑ cⱼXⱼ and bounds their norms, then shows each log
form polynomial has coefficient norm at most 2q·|z_b|² with a nonarchimedean refinement.
-/

module
public import P.Arithmetic.T.TangentFormMinorSupportingStatements
public import P.Arithmetic.L.LinearLogFormsSpanVariables

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial AmpleCotangent2.TangentHeightLowerBound

namespace LogFormsCoeffBound

variable {K : Type} [Field K] {q : ℕ}

theorem coeff_linear_form_eq_sum (c : Fin q → K) (μ : Fin q →₀ ℕ) :
    (∑ j, C (c j) * X j : MvPolynomial (Fin q) K).coeff μ =
      ∑ j, if Finsupp.single j 1 = μ then c j else 0 := by
  simp only [coeff_sum, coeff_C_mul, coeff_X]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem coeff_linear_form_zero_or_eq (c : Fin q → K) (μ : Fin q →₀ ℕ) :
    (∑ j, C (c j) * X j : MvPolynomial (Fin q) K).coeff μ = 0 ∨
      ∃ j, (∑ j, C (c j) * X j : MvPolynomial (Fin q) K).coeff μ = c j := by
  rw [coeff_linear_form_eq_sum]
  by_cases h : ∃ j, Finsupp.single j 1 = μ
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, ?_⟩
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hi
      have : Finsupp.single i 1 ≠ μ := by
        rw [← hj]
        intro h'
        exact hi ((Finsupp.single_left_inj one_ne_zero).mp h')
      simp [this]
    · simp
  · push Not at h
    exact Or.inl (Finset.sum_eq_zero fun j _ => by simp [h j])

theorem coeff_norm_linear_form_le (v : AbsoluteValue K ℝ) (c : Fin q → K) :
    coeffSumNorm v (∑ j, C (c j) * X j : MvPolynomial (Fin q) K) ≤ ∑ j, v (c j) := by
  set f : MvPolynomial (Fin q) K := ∑ j, C (c j) * X j
  have hsub : f.support ⊆ Finset.univ.image fun j : Fin q => Finsupp.single j 1 := by
    intro μ hμ
    rw [mem_support_iff, coeff_linear_form_eq_sum] at hμ
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    have : Finsupp.single j 1 = μ := by
      by_contra h
      simp [h] at hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, this⟩
  have hinj : Set.InjOn (fun j : Fin q => Finsupp.single j 1) (Finset.univ : Finset (Fin q)) :=
    fun i _ j _ h => (Finsupp.single_left_inj one_ne_zero).mp h
  calc coeffSumNorm v f = ∑ μ ∈ f.support, v (f.coeff μ) := rfl
    _ ≤ ∑ μ ∈ Finset.univ.image (fun j : Fin q => Finsupp.single j 1), v (f.coeff μ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => v.nonneg _
    _ = ∑ j, v (f.coeff (Finsupp.single j 1)) := Finset.sum_image hinj
    _ = ∑ j, v (c j) := Finset.sum_congr rfl fun j _ => by
        simp only [f, coeff_linear_form_eq_sum]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [(Finsupp.single_left_inj one_ne_zero).not.mpr hi]
        · simp

theorem coeff_sup_norm_linear_form_le (v : AbsoluteValue K ℝ) (c : Fin q → K) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ j, v (c j) ≤ B) : coeffSupNorm3 v (∑ j, C (c j) * X j : MvPolynomial (Fin q) K) ≤ B := by
  refine Real.iSup_le (fun μ => ?_) hB
  rcases coeff_linear_form_zero_or_eq c μ.1 with h | ⟨j, h⟩
  · rw [h, map_zero]; exact hB
  · rw [h]; exact hc j

end LogFormsCoeffBound

open LogFormsCoeffBound in
theorem tangent_form_coeff_bound : LogFormsCoeffBound := by
  intro K _ v κ q z y b hz hy p
  rw [logForms_eq_sum]
  have hb : 0 ≤ v (z b) := v.nonneg _
  have hProdBound : ∀ i l j, v (z i * y j l) ≤ v (z b) ^ 2 := fun i l j => by
    rw [map_mul, sq]
    exact mul_le_mul (hz i) (hy j l) (v.nonneg _) hb
  constructor
  · refine (coeff_norm_linear_form_le v _).trans ?_
    calc ∑ j, v (z p.1 * y j p.2 - z p.2 * y j p.1) ≤ ∑ _j : Fin q, 2 * v (z b) ^ 2 :=
          Finset.sum_le_sum fun j _ => by
            refine (v.sub_le_add _ _).trans ?_
            linarith [hProdBound p.1 p.2 j, hProdBound p.2 p.1 j]
      _ = 2 * q * v (z b) ^ 2 := by simp; ring
  · intro hWitness
    refine coeff_sup_norm_linear_form_le v _ (sq_nonneg _) fun j => ?_
    rw [sub_eq_add_neg]
    refine (hWitness _ _).trans (max_le (hProdBound p.1 p.2 j) ?_)
    rw [v.map_neg]
    exact hProdBound p.2 p.1 j

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
