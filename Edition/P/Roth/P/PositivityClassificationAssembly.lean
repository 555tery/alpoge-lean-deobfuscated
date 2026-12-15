/- Reading edition
Assembles all intermediate propositions into the main classification results, including
dichotomies for stable or oscillating classes, simple dominance, tame classes and
recurrences of order at most five.
-/

import P.Roth.C.ClassificationProofPlanStatements

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem dichotomy_of_imp {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (hPP' : ∀ s β Q, P' s β Q → P s β Q) (h : ClassDichotomyEffective2 P) : ClassDichotomyEffective2 P' := by
  obtain ⟨N, N', hN, hN', hD⟩ := h
  exact ⟨N, N', hN, hN', fun k H a u hu r hr s β Q hf hs hP =>
    hD k H a u hu r hr s β Q hf hs (hPP' s β Q hP)⟩

theorem stable_or_oscillating_of_degree_zero {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (he : maximalDominantDegree β Q = 0) : IsStableClass2 β Q ∨ IsOscillatingClass2 β Q := by
  by_cases hL : ∃ m, dominantLead2 β Q m < 0
  · exact Or.inr hL
  · left
    push_neg at hL
    have hdeg : ∀ i ∈ maximalModulusIndices β, (Q i).natDegree = 0 := fun i hi => by
      have h1 : (Q i).natDegree ≤ maximalDominantDegree β Q :=
        Finset.le_sup (f := fun i => (Q i).natDegree) hi
      omega
    refine ⟨0, fun x _ m => ?_⟩
    have hSlice : realDominantPart β Q x m = dominantLead2 β Q m := by
      unfold realDominantPart dominantLead2
      rw [he]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.eval_eq_sum_range, hdeg i hi]
      simp
    rw [hSlice]
    exact hL m

theorem main_classification_assembly (hIndependence : ExpPolyVanishingUnique) (hBAux : ClassFormDecompositionExists)
    (aux_of_independence : CanonicityFromUniqueness) (hRoot : RealDominantRootExists) (hPairing2 : ComplexDominantRootExists)
    (count_of_root_and_pairing : CriticalCountFromCanonical) (hThreshold6 : ComputableSignAgreementThreshold)
    (hThreshold4 : StableThresholdEffective) (hSignAux2 : OscillatingWindowEffective) (hCubeStep2 : CriticalNegativeEffective)
    (hAdmissible2 : TameDichotomyAssembly) (hInput15 : DichotomyImpliesDecision)
    (listHeight2 : ListRecurrenceIsRecurrence) :
    ClassFormExists2 ∧ ClassMultiplicityBound ∧ ComputableSignAgreementThreshold ∧ PositivityStableOrOscillating2 ∧
      DominantDegreeZeroDecisions ∧ PositivityTame2 ∧ NonnegativityUpToOrderFive := by
  have hIndepAux11 : ClassFormCanonical := aux_of_independence hIndependence hBAux
  have hCount4 : LowMultiplicityDichotomy := count_of_root_and_pairing hIndepAux11 hRoot hPairing2
  have hT : ClassDichotomyEffective2 fun _ β Q => IsTameClass2 β Q := hAdmissible2 hCount4 hThreshold4 hSignAux2 hCubeStep2
  have hSL : ClassDichotomyEffective2 fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q :=
    dichotomy_of_imp (fun _ _ _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) hT
  have hSumHeight : ClassDichotomyEffective2 fun _ β Q => maximalDominantDegree β Q = 0 :=
    dichotomy_of_imp (fun _ _ _ h => stable_or_oscillating_of_degree_zero h) hSL
  refine ⟨?_, ?_, hThreshold6, ⟨hSL, hInput15 _ hSL⟩, hInput15 _ hSumHeight, ⟨hT, hInput15 _ hT⟩, ?_⟩
  · intro k H a u hu r hr
    obtain ⟨s, β, Q, hf, -⟩ := hBAux k H a u hu r hr
    exact ⟨s, β, Q, hf⟩
  · intro k H a u hu r hr s β Q hf
    exact (hIndepAux11 k H a u hu r hr s β Q hf).1
  · obtain ⟨f, hf, hfc⟩ := (hInput15 _ hT).1
    obtain ⟨g, hg, hSign5⟩ := (hInput15 _ hT).2
    refine ⟨f, g, hf, hg, fun a init hl h5 => ?_⟩
    have hClosed4 : AllNonemptyClassesSatisfy (fun _ β Q => IsTameClass2 β Q) a.length (forwardListRecurrenceTerm a init) := by
      intro r hr s β Q hEvalEq6 _
      right; right; left
      have hc := (hIndepAux11 _ _ _ _ (listHeight2 a init hl) r hr s β Q hEvalEq6).1
      have hsub : dominantMultiplicitySum β Q ≤ ∑ i, ((Q i).natDegree + 1) := by
        unfold dominantMultiplicitySum maximalModulusIndices
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    exact ⟨hfc a init hl hClosed4, hSign5 a init hl hClosed4⟩

end ArithmeticCore.Roth2.Positivity2
