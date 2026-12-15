/- Reading edition
Extracts at least two nonzero terms summing to zero from a nonzero tuple with zero sum,
with no nonempty proper subsum vanishing.
-/

module
public import P.Roth.B.BivariateExponentGapStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

theorem exists_minimal_vanishing_subsum2 : MinimalVanishingSubsum := by
  intro K _ k y hsum hy
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  let P : Finset (Fin k) → Prop := fun I => I.Nonempty ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0
  have h₀ : P (Finset.univ.filter fun i => y i ≠ 0) := by
    refine ⟨⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩,
      fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
    rw [Finset.sum_filter_ne_zero]
    exact hsum
  obtain ⟨I, hI, hMin2⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨hNeTop3, hICond, hISum⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I, ?_, hICond, hISum, ?_⟩
  · by_contra h
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by have := hNeTop3.card_pos; omega)
    rw [Finset.sum_singleton] at hISum
    exact hICond i (Finset.mem_singleton_self i) hISum
  · intro J hIndexJ hJNe hSumAux16
    have hJP : P J := ⟨hJNe, fun i hi => hICond i (hIndexJ.subset hi), hSumAux16⟩
    have h₁ := hMin2 J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJP⟩)
    have h₂ := Finset.card_lt_card hIndexJ
    omega

end ArithmeticCore.Roth2.Subspace2
