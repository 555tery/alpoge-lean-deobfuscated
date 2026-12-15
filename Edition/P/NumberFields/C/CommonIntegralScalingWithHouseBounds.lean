/- Reading edition
Obtains a common nonzero integral multiplier for polynomial coefficients and two field
elements, bounding all resulting logarithmic houses by the input height plus twice the
field constant.
-/

import P.NumberFields.H.HeightBoundsForNaturalTranslations

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Polynomial ArithmeticCore.D

variable {F : Type} [Field F] [NumberField F]

theorem exists_bounded_common_multiplier2 (hb : IntegralScalingEstimates) (G : (BinaryPolynomial F)[X]) (α β :
    F) (lam : BinaryPolynomial F) :
    ∃ m : 𝓞 F, m ≠ 0 ∧ ArithmeticCore.HeightElimination.logHouse m ≤ inputHeight G α β lam + 2 * fieldConstant2 F ∧
      (∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧
        ArithmeticCore.HeightElimination.logHouse y ≤ inputHeight G α β lam + 2 * fieldConstant2 F) ∧
      (∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ ArithmeticCore.HeightElimination.logHouse y ≤ inputHeight G α β lam +
          2 * fieldConstant2 F) ∧
      (∃ y : 𝓞 F, (y : F) = m * α ∧ ArithmeticCore.HeightElimination.logHouse y ≤ inputHeight G α β lam + 2 * fieldConstant2 F) ∧
      (∃ y : 𝓞 F, (y : F) = m * β ∧ ArithmeticCore.HeightElimination.logHouse y ≤ inputHeight G α β lam + 2 * fieldConstant2 F) := by
  classical
  set B := inputHeight G α β lam + 2 * fieldConstant2 F with hBDef
  have hB0 : 0 ≤ B := by
    have := curve_data_height_nonneg G α β lam
    have := one_le_field_constant2 (F := F)
    linarith
  let x : ((Σ _ : ℕ, Fin 2 →₀ ℕ) ⊕ ((Fin 2 →₀ ℕ) ⊕ Fin 2)) → F :=
    Sum.elim (fun p => (G.coeff p.1).coeff p.2) (Sum.elim lam.coeff ![α, β])
  let s := (G.support.sigma fun i => (G.coeff i).support).disjSum (lam.support.disjSum (Finset.univ : Finset (Fin 2)))
  have hsum : ∑ k ∈ s, StatementData.ht (x k) = inputHeight G α β lam := by
    simp only [s, x, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_sigma, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold inputHeight nestedCoeffHeightSum multivariateCoeffHeightSum
    ring
  obtain ⟨m, y, hm0, hml, hy⟩ := hb F _ s x
  rw [hsum] at hml hy
  have h0 : ArithmeticCore.HeightElimination.logHouse (0 : 𝓞 F) = 0 := by
    simp [ArithmeticCore.HeightElimination.logHouse, ArithmeticCore.D.TranscendenceBasisAlgSize.house_zero2]
  have hZeroTerm : ∀ z : F, z = 0 → ∃ y : 𝓞 F, (y : F) = m * z ∧ ArithmeticCore.HeightElimination.logHouse y ≤ B := fun z hz =>
    ⟨0, by rw [hz, mul_zero]; rfl, by rw [h0]; exact hB0⟩
  refine ⟨m, hm0, hml, fun i e => ?_, fun e => ?_, ?_, ?_⟩
  · by_cases hmem : (⟨i, e⟩ : Σ _ : ℕ, Fin 2 →₀ ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · exact ⟨y (Sum.inl ⟨i, e⟩), hy _ (Finset.inl_mem_disjSum.2 hmem)⟩
    · refine hZeroTerm _ ?_
      simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
        not_not] at hmem
      rcases hmem with h | h
      · rw [h]; rfl
      · exact h
  · by_cases hmem : e ∈ lam.support
    · exact ⟨y (Sum.inr (Sum.inl e)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 hmem))⟩
    · exact hZeroTerm _ (by rwa [MvPolynomial.mem_support_iff, not_not] at hmem)
  · exact ⟨y (Sum.inr (Sum.inr 0)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩
  · exact ⟨y (Sum.inr (Sum.inr 1)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩

end ArithmeticCore.NumberFields
