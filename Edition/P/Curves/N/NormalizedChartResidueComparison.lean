/- Reading edition
Shows the shift chain condition passes to subsets of valuation rings, that finite-place
valuation rings of number fields are discrete valuation rings, and assembles the
normalized chart residue comparison.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace residue_comparison_normalized_charts

theorem shift_chain_condition_of_subset {R K : Type} [CommRing R] [Field K] [Algebra R K] {𝒜 : Set (Subalgebra R K × K)}
    {S T : Set (ValuationSubring K)} (h : ShiftChainCondition 𝒜 T) (hST : S ⊆ T) : ShiftChainCondition 𝒜 S := by
  intro c hc
  obtain ⟨J, hIndexJ, hu⟩ := h c hc
  exact ⟨J, fun f hf P hP hGenCond => hIndexJ f hf P (hST hP) hGenCond, hu⟩

theorem is_discrete_valuation_ring_of_finite_place {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (O : ValuationSubring F)
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  have hValSubring : O = (w.maximalIdeal.valuation F).valuationSubring := by
    ext a
    rw [hO, Valuation.mem_valuationSubring_iff, ← w.norm_embedding_eq,
      NumberField.FinitePlace.norm_embedding',
      ← NNReal.coe_one, NNReal.coe_le_coe,
      WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  subst hValSubring
  show IsDiscreteValuationRing (w.maximalIdeal.valuation F).integer
  infer_instance

end residue_comparison_normalized_charts

theorem residue_comparison_normalized_charts : ResidueComparisonOfNormalizedCharts := by
  intro b hAdmissible28 transfer_coefficient_sum_vanishing realSquareMatrix ta F _ _ P w O j hO hj hGood
  have := residue_comparison_normalized_charts.is_discrete_valuation_ring_of_finite_place w O hO
  obtain ⟨𝒳, Z, t, i, z, hOff2, hProp, hpb, hci, het, hpre⟩ := hGood
  obtain ⟨hint, e, he, hloc⟩ := realSquareMatrix F P.C O 𝒳 t i hOff2 hpb
  have := b.hChartReduction F P.C O 𝒳 t i hOff2 hpb
  obtain ⟨𝒜, hRelations3, hModelBound⟩ := ta O P.C.field 𝒳 Z t z e (fun a => by rw [he a]; rfl)
  obtain ⟨-, -, hgen, hParam3, hErrLe5⟩ := b.words' F P.C
  obtain ⟨eL, hExpAux3⟩ := (b.hKernelInput F P.C).2
  have hMulEq : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = localRing2 y →
      W = (eL y).1 :=
    fun y W hW => ValuationSubring.toSubring_injective (hW.trans (hExpAux3 y).1.symm)
  have hinj : ∀ y y' : P.C.X, localRing2 y = localRing2 y' → y = y' := by
    intro y y' h
    apply eL.injective
    exact Subtype.ext (ValuationSubring.toSubring_injective
      ((hExpAux3 y).1.trans (h.trans (hExpAux3 y').1.symm)))
  refine hAdmissible28 F P.C.field P.C.genus2 w O j hO hgen hj.1 𝒜 (hParam3 P.x).1 (valuationRingsAt (P.Δ : Set P.C.X)) hRelations3
    (fun f => (hj.2 f).trans (by rw [← hErrLe5 P.x]; exact Iff.rfl)) ?_ ?_ ?_ ?_
  · refine Set.Finite.subset (P.Δ.finite_toSet.biUnion
      (t := fun y => {W : ValuationSubring P.C.field | W.toSubring = localRing2 y})
      fun y _ => Set.Subsingleton.finite fun W₁ h₁ W₂ h₂ =>
        ValuationSubring.toSubring_injective (h₁.trans h₂.symm)) ?_
    rintro W ⟨y, hy, hW⟩
    exact Set.mem_biUnion hy hW
  · rintro ⟨y, hy, hW⟩
    have := hinj _ _ ((hErrLe5 P.x).symm.trans hW)
    exact P.off (this ▸ hy)
  · rintro W ⟨y, hy, hW⟩
    refine ⟨?_, ((transfer_coefficient_sum_vanishing F P.C y W hW).2.1).1 (P.closed y hy)⟩
    rw [hMulEq y W hW]
    exact (eL y).2
  · refine residue_comparison_normalized_charts.shift_chain_condition_of_subset hModelBound ?_
    have key : ∀ y ∈ (insert P.x.centre2 (P.Δ : Set P.C.X)), ∀ W : ValuationSubring P.C.field,
        W.toSubring = localRing2 y →
          ∃ y' ∈ Set.range z, (W : Set P.C.field) = e '' localRing2 y' := by
      intro y hy W hW
      have hy' : y ∈ i ⁻¹' Set.range z := by rw [hpre]; simpa using hy
      refine ⟨i y, hy', ?_⟩
      rw [hloc y, ← hW]
      rfl
    rintro W hW
    rcases hW with rfl | ⟨y, hy, hW⟩
    · exact key P.x.centre2 (Set.mem_insert _ _) _ (hErrLe5 P.x)
    · exact key y (Set.mem_insert_of_mem _ hy) W hW

end ArithmeticCore.SmoothCurveData
