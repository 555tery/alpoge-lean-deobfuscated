/- Reading edition
Describes the agreement set of pairs as integral diagonal points or small points of the
product span, shows it lies in the product space, and transfers coordinate bounds from
orthonormal bases.
-/

import P.Arithmetic.P.PairChartVolumeComparison
import P.Arithmetic.S.ShiftInvariantScaleWitness

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction

open Module IntermediateField
open scoped NNReal

section Frames

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}

theorem IsOrthonormal2.valuation_coeff_le_norm_sum (hf : IsOrthonormal2 b ν f) (a : Fin r → Ω) (i : Fin r) : b (a i) ≤ ν (∑ l, a l • f l) := by
  rw [hf]
  exact Finset.le_sup (f := fun l => b (a l)) (Finset.mem_univ i)

theorem exists_coords_close_of_norm_le (hf : IsOrthonormal2 b ν f) (hf' : IsOrthonormal2 b ν' f') {p : V × V'}
    (h1 : p.1 ∈ Submodule.span Ω (Set.range f)) (h2 : p.2 ∈ Submodule.span Ω (Set.range f')) {s : ℝ≥0}
    (hs : ν p.1 ⊔ ν' p.2 ≤ s) (hs1 : s ≤ 1) :
    ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧ ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ s := by
  obtain ⟨a, ha⟩ := IsOrthonormal2.mem_span_of p.1 h1
  obtain ⟨x, hx⟩ := IsOrthonormal2.mem_span_of p.2 h2
  refine ⟨a, x, Prod.ext ha hx, fun i => ?_⟩
  have hai : b (a i) ≤ s := by
    have := IsOrthonormal2.valuation_coeff_le_norm_sum hf a i
    rw [← ha] at this
    exact this.trans (le_sup_left.trans hs)
  have hxi : b (x i) ≤ s := by
    have := IsOrthonormal2.valuation_coeff_le_norm_sum hf' x i
    rw [← hx] at this
    exact this.trans (le_sup_right.trans hs)
  exact ⟨hxi.trans hs1, (b.map_sub _ _).trans (max_le hai hxi)⟩

end Frames

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : FiniteIntermediateField L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : NormalizedPlace L t → V → ℝ≥0} {ν' : NormalizedPlace L t → V' → ℝ≥0} {e : Fin r → V}

theorem mem_agreementSet_iff {b : NormalizedPlace L t} {p : V × V'} :
    p ∈ graphBallUnion N σ j ν ν' e b ↔ (p.1 ∈ intermediateFieldSpan N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1) ∨
      (p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
        ((ν b p.1 ⊔ ν' b p.2 : ℝ≥0) : ℝ) ≤ Real.exp (-symmetricScale N σ b)) :=
  Iff.rfl

theorem integralLattice_subset_span : intermediateFieldSpan N e ⊆ Submodule.span Ω (Set.range e) := by
  rintro _ ⟨g, -, rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem map_mem_span_comp2 (hSlotAdd : SemilinearGraphData N σ j ν ν' e) {v : V} (hWitness : v ∈ Submodule.span Ω (Set.range e)) :
    j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hWitness
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [hSlotAdd.hFixed66]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem agreementSet_subset_both (hSlotAdd : SemilinearGraphData N σ j ν ν' e) (b : NormalizedPlace L t) :
    graphBallUnion N σ j ν ν' e b ⊆ both Ω j e := by
  intro p hp
  rcases mem_agreementSet_iff.mp hp with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · have hWitness := integralLattice_subset_span h1
    exact Submodule.mem_prod.mpr ⟨hWitness, h2 ▸ map_mem_span_comp2 hSlotAdd hWitness⟩
  · exact Submodule.mem_prod.mpr ⟨h1, h2⟩

theorem pair_norm_props_of_bases {b : NormalizedPlace L t} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}
    (hFrameEstimate : Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e))
    (hAlgBound : Submodule.span Ω (Set.range f') = Submodule.span Ω (Set.range (j ∘ e)))
    (hExp : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-symmetricScale N σ b)) (hlg : size2 (b.1 w) = symmetricScale N σ b)
    (key : Submodule.span Ω (graphBallUnion N σ j ν ν' e b) =
        (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      HasOrthogonalBasis b.1 (spanGauge b.1 (graphBallUnion N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (spanGauge b.1 (graphBallUnion N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * size2 (b.1 w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν b p.1 ⊔ ν' b p.2 ≤ spanGauge b.1 (graphBallUnion N σ j ν ν' e b) p ∧
          b.1 w * spanGauge b.1 (graphBallUnion N σ j ν ν' e b) p ≤ ν b p.1 ⊔ ν' b p.2) :
    Submodule.span Ω (graphBallUnion N σ j ν ν' e b) = both Ω j e ∧ HasOrthogonalBasis b.1 (pairTensorNorm N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pairTensorNorm N σ j ν ν' e b) (both Ω j e) = r * symmetricScale N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ pairTensorNorm N σ j ν ν' e b p ∧
        Real.exp (-symmetricScale N σ b) * pairTensorNorm N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have hBoth3 : both Ω j e = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) := by
    rw [hFrameEstimate, hAlgBound]
    rfl
  obtain ⟨k1_2, k2, hLower8, hFirstTerm⟩ := key
  rw [hBoth3]
  unfold pairTensorNorm
  refine ⟨k1_2, k2, ?_, fun p hp => ⟨(hFirstTerm p hp).1, ?_⟩⟩
  · rw [← hlg]
    exact hLower8
  · rw [← hExp]
    exact_mod_cast (hFirstTerm p hp).2

end ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction
