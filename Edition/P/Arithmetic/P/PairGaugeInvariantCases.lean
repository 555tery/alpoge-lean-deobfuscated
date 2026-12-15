/- Reading edition
Proves the pair gauge spans the product space with covolume drop r times the twist scale
and two sided norm comparison, separately for valuations invariant and not invariant under
the automorphism.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.A.AgreementSetCoordinates

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : FiniteIntermediateField L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : NormalizedPlace L t → V → ℝ≥0} {ν' : NormalizedPlace L t → V' → ℝ≥0} {e : Fin r → V}

theorem pair_gauge_props_of_invariant (hAL : NormMeanDegreeAxioms) (hG : SpanGaugeMappingBounds) (hbase : FunctionFieldBase L t) (hSlotAdd : SemilinearGraphData N σ j ν ν' e)
    (hSlotProperty : LinearIndependent Ω (j ∘ e)) (b : NormalizedPlace L t) (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (graphBallUnion N σ j ν ν' e b) = both Ω j e ∧ HasOrthogonalBasis b.1 (pairTensorNorm N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pairTensorNorm N σ j ν ν' e b) (both Ω j e) = r * symmetricScale N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ pairTensorNorm N σ j ν ν' e b p ∧
        Real.exp (-symmetricScale N σ b) * pairTensorNorm N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have hM := hAL.mean L Ω t hbase
  obtain ⟨H, hH, hDiffBound9⟩ := exists_integral_orthonormal_matrix N (hAL.degree L Ω t hbase V V V) b hSlotAdd.ind hSlotAdd.independence
    (hSlotAdd.degreeSub.1 b) (hSlotAdd.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hFrameEstimate := span_range_eq_of_orthonormal hDiffBound9 hSlotAdd.ind hfe
  have hEta11 := isOrthonormal_map_of_shift hM hSlotAdd hcol hH hDiffBound9
  have hAlgBound := span_range_eq_of_orthonormal hEta11 hSlotProperty fun i => map_mem_span_comp2 hSlotAdd (hfe i)
  have hScale6 : symmetricScale N σ b = b.positiveOrderInf N := by
    unfold symmetricScale
    split_ifs with h
    · rfl
    · exact absurd hcol h
  obtain ⟨-, ⟨w, -, hw⟩, -⟩ := hM.exists_local_uniformizer_pow_factorization N b
  obtain ⟨hwPos, hw1, hExpLe2⟩ := scale_witness_props hM hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hwPos
  have hExp : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-symmetricScale N σ b) := by rw [hScale6, hExpLe2]
  refine pair_norm_props_of_bases hFrameEstimate hAlgBound hExp (by rw [hScale6, hw])
    (span_and_norm_bounds_of_pairChart hG (hAL.norm Ω (V × V') (V × V') b.1) hDiffBound9 hEta11 hw0 hw1.le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [graphAndScaledLeft, Fin.append_left]
      exact mem_agreementSet_iff.mpr (Or.inl ⟨⟨H i, hH i, rfl⟩, rfl, (hDiffBound9.apply i).le, (hEta11.apply i).le⟩)
    | right i =>
      simp only [graphAndScaledLeft, Fin.append_right]
      refine mem_agreementSet_iff.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [IsOrthonormal2.smul hDiffBound9 w (Submodule.subset_span ⟨i, rfl⟩), hDiffBound9.apply i, hEta11.apply_zero2, mul_one,
        max_eq_left zero_le, hExp]
  · rw [hFrameEstimate, hAlgBound]
    exact agreementSet_subset_both hSlotAdd b
  · intro p hp
    rcases mem_agreementSet_iff.mp hp with ⟨hWitness, h2, h3, -⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨a, haN, ha⟩ := exists_integral_coords_of_mem N hH hDiffBound9.linear_independent2 hWitness
      refine ⟨a, fun i => σ (a i), Prod.ext ha ?_, fun i => ?_⟩
      · rw [h2, ha, map_sum]
        exact Finset.sum_congr rfl fun i _ => hSlotAdd.hFixed66 _ _
      · have hai : b.1 (a i) ≤ 1 := by
          have := IsOrthonormal2.valuation_coeff_le_norm_sum hDiffBound9 a i
          rw [← ha] at this
          exact this.trans h3
        refine ⟨(hcol _ (haN i)).trans_le hai, ?_⟩
        rw [Valuation.map_sub_swap]
        exact sub_conj_le_scale_witness hM hcol hw (haN i) hai
    · have hs : ν b p.1 ⊔ ν' b p.2 ≤ b.1 w := by
        rw [← hExp] at h3
        exact_mod_cast h3
      exact exists_coords_close_of_norm_le hDiffBound9 hEta11 (hFrameEstimate ▸ h1) (hAlgBound ▸ h2) hs hw1.le

theorem pair_gauge_props_of_not_invariant (hAL : NormMeanDegreeAxioms) (hG : SpanGaugeMappingBounds) (hbase : FunctionFieldBase L t) (hSlotAdd : SemilinearGraphData N σ j ν ν' e)
    (hSlotProperty : LinearIndependent Ω (j ∘ e)) (hNuW2 : HasGaloisOrthonormalBasis ν' (Submodule.span Ω (Set.range (j ∘ e))))
    (b : NormalizedPlace L t) (hcol : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (graphBallUnion N σ j ν ν' e b) = both Ω j e ∧ HasOrthogonalBasis b.1 (pairTensorNorm N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pairTensorNorm N σ j ν ν' e b) (both Ω j e) = r * symmetricScale N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ pairTensorNorm N σ j ν ν' e b p ∧
        Real.exp (-symmetricScale N σ b) * pairTensorNorm N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  obtain ⟨H, -, hDiffBound9⟩ := exists_integral_orthonormal_matrix N (hAL.degree L Ω t hbase V V V) b hSlotAdd.ind hSlotAdd.independence
    (hSlotAdd.degreeSub.1 b) (hSlotAdd.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hFrameEstimate := span_range_eq_of_orthonormal hDiffBound9 hSlotAdd.ind hfe
  obtain ⟨s, f', hs, hEta11⟩ := hNuW2.1 b
  have hr : s = r := by
    have h1 := HasOrthogonalBasis.finrank_eq_of_span_eq hEta11 hs
    rw [finrank_span_eq_card hSlotProperty, Fintype.card_fin] at h1
    exact h1.symm
  subst hr
  have hScale6 : symmetricScale N σ b = 0 := by
    unfold symmetricScale
    split_ifs with h
    · exact absurd h hcol
    · rfl
  have hExp : ((b.1 1 : ℝ≥0) : ℝ) = Real.exp (-symmetricScale N σ b) := by simp [hScale6]
  refine pair_norm_props_of_bases hFrameEstimate hs hExp (by rw [hScale6, map_one, neg_log_one])
    (span_and_norm_bounds_of_pairChart hG (hAL.norm Ω (V × V') (V × V') b.1) hDiffBound9 hEta11 one_ne_zero (map_one b.1).le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [graphAndScaledLeft, Fin.append_left]
      refine mem_agreementSet_iff.mpr (Or.inr ⟨hfe i, hs ▸ Submodule.subset_span ⟨i, rfl⟩, ?_⟩)
      rw [hDiffBound9.apply i, hEta11.apply i, hScale6]
      simp
    | right i =>
      simp only [graphAndScaledLeft, Fin.append_right]
      refine mem_agreementSet_iff.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [one_smul, hDiffBound9.apply i, hEta11.apply_zero2, hScale6]
      simp
  · rw [hFrameEstimate, hs]
    exact agreementSet_subset_both hSlotAdd b
  · intro p hp
    have hmem := Submodule.mem_prod.mp (agreementSet_subset_both hSlotAdd b hp)
    have hle : ν b p.1 ⊔ ν' b p.2 ≤ b.1 1 := by
      rw [map_one]
      rcases mem_agreementSet_iff.mp hp with ⟨-, -, h3, h4⟩ | ⟨-, -, h3⟩
      · exact max_le h3 h4
      · rw [hScale6, neg_zero, Real.exp_zero] at h3
        exact_mod_cast h3
    exact exists_coords_close_of_norm_le hDiffBound9 hEta11 (hFrameEstimate ▸ hmem.1) (hs ▸ hmem.2) hle (map_one b.1).le

end ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction

namespace ArithmeticCore.ValuedFunctionFields.Pair

open PairNormConstruction

theorem pair_gauge_statement : PairNormReduction := by
  intro hAL hG hGaloisCompat L Ω _ _ _ t hbase N σ V V' _ _ _ _ r j ν ν' e hSlotAdd b
  obtain ⟨hSlotProperty, hNuW2, -⟩ := hGaloisCompat L Ω t hbase N σ V V' r j ν ν' e hSlotAdd
  by_cases hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · exact pair_gauge_props_of_invariant hAL hG hbase hSlotAdd hSlotProperty b hcol
  · exact pair_gauge_props_of_not_invariant hAL hG hbase hSlotAdd hSlotProperty hNuW2 b hcol

end ArithmeticCore.ValuedFunctionFields.Pair
