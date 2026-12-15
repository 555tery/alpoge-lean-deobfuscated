/- Reading edition
Constructs a ring homomorphism from inclusion of scalar images and transfers algebraicity
forward and transcendence backward between the two bases.
-/

import P.Vojta.H.HeightGapIntegralityCertificates

noncomputable section
namespace ArithmeticCore.Vojta.BaseImageInclusion
open ValuedFunctionFields

section
variable {E R₁ R₂ : Type} [Field E] [Field R₁] [Field R₂] [Algebra R₁ E] [Algebra R₂ E]

def ringHomOfImageInclusion (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) : R₁ →+* R₂ where
  toFun a := (h a).choose
  map_one' := (algebraMap R₂ E).injective (by rw [(h 1).choose_spec, map_one, map_one])
  map_mul' a b := (algebraMap R₂ E).injective (((h (a * b)).choose_spec).trans ((map_mul _ a b).trans (by
    rw [map_mul, (h a).choose_spec, (h b).choose_spec])))
  map_zero' := (algebraMap R₂ E).injective (by rw [(h 0).choose_spec, map_zero, map_zero])
  map_add' a b := (algebraMap R₂ E).injective (((h (a + b)).choose_spec).trans ((map_add _ a b).trans (by
    rw [map_add, (h a).choose_spec, (h b).choose_spec])))

theorem algebra_map_induced_hom (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) (a : R₁) :
    algebraMap R₂ E (ringHomOfImageInclusion h a) = algebraMap R₁ E a := (h a).choose_spec

theorem is_algebraic_of_base_image_inclusion (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨p.map (ringHomOfImageInclusion h), (Polynomial.map_ne_zero_iff (ringHomOfImageInclusion h).injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at he
  have hc : (algebraMap R₂ E).comp (ringHomOfImageInclusion h) = algebraMap R₁ E := RingHom.ext fun a => algebra_map_induced_hom h a
  rw [hc]
  exact he

theorem transcendental_of_image_le (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : Transcendental R₂ x) : Transcendental R₁ x := fun ha => hx (is_algebraic_of_base_image_inclusion h ha)

end

end BaseImageInclusion

open BaseImageInclusion in
theorem algebraic_independence_over_adjoin : LevelDownwardClosedSubfieldStatement := by
  intro γ τ hτ
  set F := IntermediateField.adjoin ℚ (Set.range γ) with hF
  have hind : AlgebraicIndepOn F id ({τ} : Set ℂ) := algebraicIndependent_unique_type_iff.2 hτ
  obtain ⟨B, hSubset, hB⟩ := exists_isTranscendenceBasis_superset hind
  have hTauMemB : τ ∈ B := hSubset rfl
  set S0 : Set ℂ := ((↑) : B → ℂ) '' {(⟨τ, hTauMemB⟩ : B)}ᶜ with hS0
  have hSqrtNonneg2 : Transcendental (Algebra.adjoin F S0) τ :=
    ((AlgebraicIndependent.iff_transcendental_adjoin_image (⟨τ, hTauMemB⟩ : B)).1 hB.1).2
  have hTrdegAux : Transcendental (IntermediateField.adjoin F S0) τ :=
    IntermediateField.transcendental_adjoin_iff.2 hSqrtNonneg2
  set K' : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range γ ∪ S0) with hK'
  have hFMem : ∀ x ∈ F, x ∈ K' := fun x hx =>
    IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left hx
  have hSZeroSubset : ∀ x ∈ S0, x ∈ K' := fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
  have hKPrimeSubsetAdjoin : ∀ x ∈ K', x ∈ IntermediateField.adjoin F S0 := by
    intro x hx
    have : K' ≤ (IntermediateField.adjoin F S0).restrictScalars ℚ := by
      rw [hK', IntermediateField.adjoin_le_iff]
      rintro y (⟨i, rfl⟩ | hy)
      · exact (IntermediateField.adjoin F S0).algebraMap_mem
          (⟨γ i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F)
      · exact IntermediateField.subset_adjoin F S0 hy
    exact this hx
  have hTraceAux : Transcendental K' τ := transcendental_of_image_le (R₂ := IntermediateField.adjoin F S0)
    (fun (a : K') => ⟨⟨(a : ℂ), hKPrimeSubsetAdjoin a a.2⟩, rfl⟩) hTrdegAux
  set hNonneg2 := algebraicClosure K' ℂ with hLBound
  have hAux33 : Transcendental hNonneg2 τ := fun ha => hTraceAux (ha.restrictScalars K')
  have hKPrimeMem : ∀ x ∈ K', x ∈ hNonneg2 := fun x hx => hNonneg2.algebraMap_mem (⟨x, hx⟩ : K')
  let L : Subfield ℂ := hNonneg2.toSubfield
  have hL : ∀ x, x ∈ L ↔ x ∈ hNonneg2 := fun x => Iff.rfl
  have hSwapZero : IsAlgClosed hNonneg2 := (algebraicClosure.isAlgClosure K' ℂ).isAlgClosed
  refine ⟨L, ⟨?_, ?_, inferInstance, ?_, ?_⟩, fun i => (hL _).2 (hKPrimeMem _ (hFMem _
    (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)))⟩
  · exact (RingHom.charZero_iff (algebraMap L ℂ).injective).2 inferInstance
  · exact hSwapZero
  · exact transcendental_of_image_le (R₂ := hNonneg2) (fun (a : L) => ⟨⟨(a : ℂ), (hL _).1 a.2⟩, rfl⟩) hAux33
  ·
    have halg := hB.isAlgebraic_field
    refine ⟨fun x => is_algebraic_of_base_image_inclusion (R₁ := IntermediateField.adjoin F (Set.range ((↑) : B → ℂ)))
      (fun (a : IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))) => ⟨⟨(a : ℂ), ?_⟩, rfl⟩)
      (halg.isAlgebraic x)⟩
    have hmem : ∀ y ∈ L, y ∈ IntermediateField.adjoin L {τ} := fun y hy =>
      (IntermediateField.adjoin L {τ}).algebraMap_mem (⟨y, hy⟩ : L)
    have hsub : (IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))).toSubfield ≤
        (IntermediateField.adjoin L {τ}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | ⟨b, rfl⟩)
      · exact hmem _ ((hL _).2 (hKPrimeMem _ (hFMem _ c.2)))
      · by_cases hb : (b : ℂ) = τ
        · rw [hb]
          exact IntermediateField.mem_adjoin_simple_self L τ
        · refine hmem _ ((hL _).2 (hKPrimeMem _ (hSZeroSubset _ ⟨b, ?_, rfl⟩)))
          intro hb'
          exact hb (congrArg Subtype.val (Set.mem_singleton_iff.1 hb'))
    exact hsub a.2

end ArithmeticCore.Vojta
