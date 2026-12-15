/- Reading edition
Constructs an invertible anticommuting matrix and a finite family of trace witnesses for
eligible matrices satisfying a power condition when 6d < p.
-/

module
public import P.Consequences.A.AnticommutingMatricesForTracelessForms
public import P.Consequences.A.AnisotropicMatrixTracePartner
public import P.Consequences.S.ScalarPowersOfAnisotropicTranslates

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open Matrix
open scoped Classical

theorem exists_cartan_trace_witnesses : anticommutingMatrixFamily := by
  intro p _ J d hIndexJ hp hd
  have hp2 : p ≠ 2 := by omega
  obtain ⟨K, hDetNe7, hIdealLe, hKDet, hKTrace, hKRelation2, hAnticommute2⟩ :=
      IsAnisotropicTraceless.exists_anticommuting_witness hIndexJ hp
  refine ⟨⟨K, hDetNe7, hIdealLe⟩, ?_⟩
  set T : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧
    ∃ m ∈ Finset.Icc 1 d, IsScalarMatrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) with hT
  refine ⟨{1 + J, 1 + K} ∪ T.image (fun t => (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J), ?_, ?_, ?_⟩
  · have hTcard : T.card ≤ d * (6 * d) := by
      have hsub : T ⊆ (Finset.Icc 1 d).biUnion (fun m => Finset.univ.filter fun t : ZMod p =>
          IsScalarMatrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) := by
        intro t ht
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨_, m, hm, hs⟩ := ht
        exact Finset.mem_biUnion.2 ⟨m, hm, by simpa using hs⟩
      have hSlice : ∀ m ∈ Finset.Icc 1 d, (Finset.univ.filter fun t : ZMod p =>
          IsScalarMatrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))).card ≤ 6 * d := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        exact (IsAnisotropicTraceless.card_scalar_pow_translates_le hIndexJ hp2 (by omega) (by omega)).trans (by omega)
      calc T.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Finset.Icc 1 d, 6 * d := Finset.sum_le_sum hSlice
        _ = d * (6 * d) := by simp
    calc _ ≤ ({1 + J, 1 + K} : Finset _).card + (T.image _).card := Finset.card_union_le _ _
      _ ≤ 2 + T.card := add_le_add Finset.card_le_two Finset.card_image_le
      _ ≤ 6 * d ^ 2 + 2 := by nlinarith
  · intro φ hφ
    rcases Finset.mem_union.1 hφ with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact IsAnisotropicTraceless.one_add_nondegenerate hIndexJ hp2
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨hKDet, hKTrace, hKRelation2⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact IsAnisotropicTraceless.trace_partner_det_trace_nonscalar hIndexJ hp2 (Finset.mem_filter.1 ht).2.1
  · intro α m _ hcomm hns hm1 hMulLe hFourK
    rcases hcomm with hc | ha
    · obtain ⟨x, y, rfl⟩ := IsAnisotropicTraceless.exists_linear_combination_of_commute hIndexJ hc
      have hy : y ≠ 0 := by
        rintro rfl
        exact hns ⟨x, by simp⟩
      by_cases hx : x = 0
      · subst hx
        refine ⟨1 + K, by simp, ?_⟩
        simpa using hAnticommute2 y
      · refine ⟨(-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + (x / y) • J,
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨x / y, ?_, rfl⟩),
          IsAnisotropicTraceless.trace_adjugate_mul_partner_eq_zero hIndexJ hy⟩
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨div_ne_zero hx hy, m, Finset.mem_Icc.2 ⟨hm1, hMulLe⟩, (IsAnisotropicTraceless.is_scalar_pow_iff_normalized hy _).1 hFourK⟩
    · exact ⟨1 + J, by simp, IsAnisotropicTraceless.trace_adjugate_one_add_zero hIndexJ ha⟩

end ArithmeticResults.DegreeTheory
