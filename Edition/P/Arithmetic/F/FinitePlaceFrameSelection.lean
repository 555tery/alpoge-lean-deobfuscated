/- Reading edition
Uses nonarchimedean absolute values and separation to select a frame and relate nonunit
frame ratios to smaller boundary coordinates within a block.
-/

import P.Arithmetic.P.ParametrizationFrameBoundReductions

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.parametrizationPoles
open HeightFunctions NumberField Height MvPolynomial Module V V.CenteredGaussianCombinations Finset

private theorem finite_place_add_one_of_lt_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {a : F}
    (ha : w a < 1) : w (a + 1) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w _ _).trans (max_le ha.le (by simp))
  · by_contra h2
    push_neg at h2
    have h3 : w (1 : F) ≤ max (w (a + 1)) (w (-a)) := by
      have := FinitePlace.add_le w (a + 1) (-a)
      simpa using this
    rw [map_one, map_neg_eq_map] at h3
    have := max_lt h2 ha
    linarith

open Classical in
theorem finite_frame_bound_of_separation : FiniteFrameBoundFromSeparation := by
  intro hLP S Λ lead hl F _ _ x v h hN hΛ w
  obtain ⟨shiftedVertexProduct, I, hI, hbl, hle, hxb, hsup, hfr⟩ := hLP S Λ lead hl F x v h hN hΛ w.1 1 le_rfl
    (fun f m hm hf => by rw [one_mul]; exact LocalFrameBounds.finite_place_sum_le_of_forall_le w univ f m hm hf)
  set c : S.σ → Fin 3 := fun t =>
    if I t ∈ Λ then 0 else if w (x (I t) / x (shiftedVertexProduct (S.β (.inl t)))) = 1 then 0 else 1 with hc
  have hcSpec : ∀ t, (((c t : ℕ)) : F) =
      if I t ∈ Λ then 0 else if w (x (I t) / x (shiftedVertexProduct (S.β (.inl t)))) = 1 then 0 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hr : ∀ t, w (x (I t) / x (shiftedVertexProduct (S.β (.inl t)))) ≤ 1 := fun t => by
    rw [map_div₀]
    exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
  have hout : ∀ t : S.GridBoundary lead, I t.1 ∉ Λ → w (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t) = 1 := by
    intro t ht
    simp only [System.frameRatio2, hcSpec, if_neg ht]
    split_ifs with h1
    · simpa using h1
    · exact finite_place_add_one_of_lt_one w (lt_of_le_of_ne (hr t.1) h1)
  have hBounds2 : ∀ t : S.GridBoundary lead, I t.1 ∈ Λ →
      S.frameRatio2 lead x (shiftedVertexProduct, I, c) t = x (I t.1) / x (shiftedVertexProduct (S.β (.inl t.1))) := by
    intro t ht
    simp only [System.frameRatio2, hcSpec, if_pos ht]
    simp
  have hu : ∀ t, S.frameRatio2 lead x (shiftedVertexProduct, I, c) t ≠ 0 := by
    intro t
    by_cases ht : I t.1 ∈ Λ
    · rw [hBounds2 t ht]
      exact div_ne_zero (hΛ _ ht) (hxb t.1)
    · intro h0
      have := hout t ht
      rw [h0, map_zero] at this
      exact zero_ne_one this
  have hc0 : ∀ t : S.GridBoundary lead, I t.1 ∈ Λ → c t.1 = 0 := fun t ht => by simp [hc, ht]
  obtain ⟨hJNonneg, hbound⟩ := hfr c hc0 hu
  refine ⟨(shiftedVertexProduct, I, c), ⟨hJNonneg, hu⟩, ?_, fun I' J' hI' hJ' => ?_⟩
  · rintro ⟨t, ht⟩
    by_cases hMem41 : I t.1 ∈ Λ
    · refine ⟨I t.1, hMem41, shiftedVertexProduct (S.β (.inl t.1)), (hbl t.1).trans (hI t.1).symm, ?_⟩
      rw [hBounds2 t hMem41] at ht
      have hlt := lt_of_le_of_ne (hr t.1) ht
      rw [map_div₀] at hlt
      exact (div_lt_one (w.1.pos (hxb t.1))).mp hlt
    · exact absurd (hout t hMem41) ht
  · have hU : (∏ t : S.GridBoundary lead, if I t.1 ∈ Λ then 1 else w.1 (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t)) = 1 :=
      Finset.prod_eq_one fun t _ => by
        split_ifs with ht
        · rfl
        · exact hout t ht
    calc w (weightedMinor Λ x v I' J') = w.1 (weightedMinor Λ x v I' J') := rfl
      _ ≤ _ := hbound I' J' hI' hJ'
      _ = _ := by
        rw [hU]
        simp only [FinitePlace.coe_apply, hsup, one_pow, one_mul, mul_one]

end ArithmeticCore.WeightedCopyFamily.parametrizationPoles
