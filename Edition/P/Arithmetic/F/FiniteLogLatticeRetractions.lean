/- Reading edition
Proves finite support for augmented logarithmic lattice membership and combines algebraic
descent with simple transcendental retractions to construct retractions for arbitrary
finite sets.
-/

import P.Arithmetic.H.HeightBoundReductionChain

noncomputable section

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

namespace LogLatticeRetractions

variable {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L} {l : L → ℚ}

theorem augmented_log_lattice_mono {A B : Set L} (h : A ⊆ B) : augmentedLogLattice k O l A ≤ augmentedLogLattice k O l B :=
  Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono (Set.sdiff_subset_sdiff_left h)))

theorem exists_finset_of_mem_augmented_lattice {A : Set L} {x : Ω[L⁄k] × L} (hx : x ∈ augmentedLogLattice k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ x ∈ augmentedLogLattice k O l S := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, hZNonneg3⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨{z}, by simpa using hz, Submodule.subset_span (Or.inl ⟨z, ⟨by simp, hZNonneg3⟩, rfl⟩)⟩
    · exact ⟨∅, by simp, Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨S', hS', hyS⟩ := hy
    refine ⟨S ∪ S', by simpa using ⟨hS, hS'⟩, add_mem ?_ ?_⟩
    · exact augmented_log_lattice_mono (by simp) hxS
    · exact augmented_log_lattice_mono (by simp) hyS
  | smul a x _ hx =>
    obtain ⟨S, hS, hxS⟩ := hx
    exact ⟨S, hS, Submodule.smul_mem _ a hxS⟩

theorem exists_common_finset_of_mem_lattice {A : Set L} (T : Finset L) (f : L → Ω[L⁄k] × L)
    (h : ∀ z ∈ T, z ≠ 0 → f z ∈ augmentedLogLattice k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ ∀ z ∈ T, z ≠ 0 → f z ∈ augmentedLogLattice k O l S := by
  classical
  have key : ∀ z ∈ T, ∃ S : Finset L, (S : Set L) ⊆ A ∧ (z ≠ 0 → f z ∈ augmentedLogLattice k O l S) := by
    intro z hz
    by_cases hZNonneg3 : z = 0
    · exact ⟨∅, by simp, fun h => (h hZNonneg3).elim⟩
    · obtain ⟨S, hS, hm⟩ := exists_finset_of_mem_augmented_lattice (h z hz hZNonneg3)
      exact ⟨S, hS, fun _ => hm⟩
  choose! S hS hm using key
  refine ⟨T.biUnion S, ?_, fun z hz hZNonneg3 => augmented_log_lattice_mono ?_ (hm z hz hZNonneg3)⟩
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.1 hx
    exact hS z hz hxz
  · exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem S hz)

theorem retraction_mem_log_pair_span {E T : Set L} (h0 : (0 : L) ∈ E) {r : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L}
    (hr : IsLogLatticeRetraction k O l E T r) {x : Ω[L⁄k] × L} (hx : x ∈ augmentedLogLattice k O l T) :
    r x ∈ augmentedLogLattice k O l E := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, hZNonneg3⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact hr.2 z hz hZNonneg3
    · have := hr.1 0 h0 c
      rw [map_zero] at this
      rw [this]
      exact Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hx

variable [CharZero k] [IsAlgClosed L]

theorem exists_retraction_of_algebraic_over_adjoin (hUniformizerDiv : AlgebraicLogPairMemSpan) (hRetraction : SimpleTranscendentalRetraction) (E : IntermediateField k L)
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : IsValuationCharacter O l) (s : Finset L) :
    ∀ T : Finset L, (∀ z ∈ T, IsAlgebraic (IntermediateField.adjoin k ((E : Set L) ∪ s)) z) →
      ∃ r, IsLogLatticeRetraction k O l E T r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro T hT
    refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz hZNonneg3 => augmented_log_lattice_mono ?_ (hUniformizerDiv k L O l _ z hk hl hZNonneg3 (hT z hz))⟩
    have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(∅ : Finset L)) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (by simp)
    exact fun x hx => hle hx
  | insert t s ht ih =>
    intro T hT
    set F' := IntermediateField.adjoin k ((E : Set L) ∪ s)
    let hKPow : IntermediateField k L := (algebraicClosure F' L).restrictScalars k
    have : IsAlgClosed hKPow := (algebraicClosure.isAlgClosure (F := F') (E := L)).isAlgClosed
    have hFInClosure : ∀ x ∈ F', x ∈ hKPow := fun x hx =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : F'))
    have hEInClosure : ∀ y ∈ E, y ∈ hKPow := fun y hy => hFInClosure y (IntermediateField.subset_adjoin k _ (Or.inl hy))
    have hSInClosure : ∀ y ∈ s, y ∈ hKPow := fun y hy => hFInClosure y (IntermediateField.subset_adjoin k _ (Or.inr hy))
    obtain ⟨r1, hFirstRelation, hr1⟩ : ∃ r1 : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L,
        (∀ y ∈ hKPow, ∀ c, r1 (KaehlerDifferential.D k L y, c) = (KaehlerDifferential.D k L y, c)) ∧
          ∀ z ∈ T, z ≠ 0 → r1 (logDifferential2 k z, (l z : L)) ∈ augmentedLogLattice k O l hKPow := by
      by_cases htF : IsAlgebraic F' t
      · have hTInClosure : t ∈ hKPow := mem_algebraicClosure_iff.2 htF
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ hKPow := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact hEInClosure x hx
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact hTInClosure
            · exact hSInClosure x hx
        refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz hZNonneg3 => ?_⟩
        exact hUniformizerDiv k L O l hKPow z hk hl hZNonneg3
          (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := hKPow.toSubalgebra) hle (hT z hz))
      · have hStepError : Transcendental hKPow t := Transcendental.algebraicClosure htF
        let G : IntermediateField k L := (IntermediateField.adjoin hKPow {t}).restrictScalars k
        have hClosureInG : ∀ y ∈ hKPow, y ∈ G := fun y hy =>
          IntermediateField.algebraMap_mem (IntermediateField.adjoin hKPow {t}) (⟨y, hy⟩ : hKPow)
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ G := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact hClosureInG x (hEInClosure x hx)
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact IntermediateField.subset_adjoin hKPow {x} (Set.mem_singleton x)
            · exact hClosureInG x (hSInClosure x hx)
        have hG : ∀ z ∈ T, z ≠ 0 → (logDifferential2 k z, (l z : L)) ∈ augmentedLogLattice k O l G := fun z hz hZNonneg3 =>
          hUniformizerDiv k L O l G z hk hl hZNonneg3
            (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := G.toSubalgebra) hle (hT z hz))
        obtain ⟨S, hSLeG, hS⟩ := exists_common_finset_of_mem_lattice T (fun z => (logDifferential2 k z, (l z : L))) hG
        obtain ⟨r1, hFirstRelation, hr1⟩ := hRetraction k L O l hKPow t S hk hl hStepError fun z hz => hSLeG hz
        exact ⟨r1, hFirstRelation, fun z hz hZNonneg3 => retraction_mem_log_pair_span (zero_mem hKPow) ⟨hFirstRelation, hr1⟩ (hS z hz hZNonneg3)⟩
    obtain ⟨S, hSInAlgebraicClosure, hS⟩ := exists_common_finset_of_mem_lattice T (fun z => r1 (logDifferential2 k z, (l z : L))) hr1
    obtain ⟨r2, hSecondRelation, hR5⟩ := ih S fun z hz => mem_algebraicClosure_iff.1 (hSInAlgebraicClosure hz)
    refine ⟨r2 ∘ₗ r1, fun y hy c => ?_, fun z hz hZNonneg3 => retraction_mem_log_pair_span (zero_mem E) ⟨hSecondRelation, hR5⟩ (hS z hz hZNonneg3)⟩
    rw [LinearMap.comp_apply, hFirstRelation y (hEInClosure y hy), hSecondRelation y hy]

end LogLatticeRetractions

open LogLatticeRetractions in
theorem log_retraction_of_algebraic_and_simple : LogPairRetractionOfAlgebraicAndStep := by
  intro hUniformizerDiv hRetraction k L _ _ _ _ _ O l E T hk hl
  exact exists_retraction_of_algebraic_over_adjoin hUniformizerDiv hRetraction E hk hl T T fun z hz =>
    isAlgebraic_algebraMap (⟨z, IntermediateField.subset_adjoin k _ (Or.inr hz)⟩ :
      IntermediateField.adjoin k ((E : Set L) ∪ T))

end ArithmeticCore.ImportedLogarithmicSpecialAck
