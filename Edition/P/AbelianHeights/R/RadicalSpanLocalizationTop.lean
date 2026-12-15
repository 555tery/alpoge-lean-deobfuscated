/- Reading edition
Proves that elements Wf generate the unit ideal after inverting ch. This holds when ch
lies in the span of χ, χ lies in the span of θ, and χ·θᵉ is radical over the W-span.
-/

module
public import P.AbelianHeights.I.IntegralOverIdealLocalizationStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

theorem localization_span_top_of_radical : localizationSpanTopOfRadicalStatement := by
  intro A _ ι φ σ θ W χ e ch hch hχ hW
  set J := Ideal.span (Set.range W)
  set f := algebraMap A (Localization.Away ch)
  have hSpanEq : Ideal.span (Set.range fun x => f (W x)) = J.map f := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hSpanEq, ← Ideal.radical_eq_top]
  have hmul : ∀ a, ∀ x ∈ Ideal.span (Set.range χ), x * θ a ^ e ∈ J.radical := by
    intro a x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact hW s a
    | zero => simp
    | add x y _ _ hx hy => simpa [add_mul] using add_mem hx hy
    | smul r x _ hx => simpa [mul_assoc] using J.radical.mul_mem_left r hx
  have hu : IsUnit (f ch) := IsLocalization.Away.algebraMap_isUnit ch
  have hθ : ∀ a, f (θ a) ∈ (J.map f).radical := by
    intro a
    refine Ideal.mem_radical_of_pow_mem (m := e) ?_
    have h := Ideal.map_radical_le f (Ideal.mem_map_of_mem f (hmul a ch hch))
    rwa [map_mul, map_pow, Ideal.unit_mul_mem_iff_mem _ hu] at h
  have hle : Ideal.span (Set.range θ) ≤ (J.map f).radical.comap f :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun a => Ideal.mem_comap.2 (hθ a))
  have hSpanChiLe : Ideal.span (Set.range χ) ≤ Ideal.span (Set.range θ) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 hχ)
  exact Ideal.eq_top_of_isUnit_mem _ (hle (hSpanChiLe hch)) hu

end ArithmeticCore.AbelianHeights2.Growth4
