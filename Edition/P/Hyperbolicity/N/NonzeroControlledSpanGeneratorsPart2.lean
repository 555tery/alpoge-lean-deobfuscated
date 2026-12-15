/- Reading edition
Extracts controlled span data from finitely many generators with a common denominator
exponent and at least one nonzero numerator, preserving every chart ideal.
-/

import P.Hyperbolicity.C.ControlledSpanChartTransportPart2

noncomputable section

open ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.ControlledModelTransport

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_nonzero_chart_generators {Y : ImportedModel k K} (ideals2 : ∀ b, Ideal (Y.chart2 b)) {R e : ℕ} (g : Fin R → K)
    (a : ∀ b, Fin R → Y.chart2 b) (ha : ∀ b l, (a b l : K) = g l / Y.x b ^ e)
    (hIndexJ : ∀ b, ideals2 b = Ideal.span (Set.range (a b))) (hNonzero : ∃ l, g l ≠ 0) :
    ∃ G : ChartGenerators Y, ∀ b, ideals2 b = Ideal.span (Set.range (G.a b)) := by
  classical
  set S : Finset (Fin R) := Finset.univ.filter (fun l => g l ≠ 0) with hS
  have hSNonempty : S.Nonempty := by
    obtain ⟨l, hl⟩ := hNonzero
    exact ⟨l, by simp [hS, hl]⟩
  obtain ⟨R', hR'⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hSNonempty)
  set f := S.orderEmbOfFin hR' with hf
  have hFMem : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem hR' i
  have hfg : ∀ i, g (f i) ≠ 0 := fun i => by
    have := hFMem i
    simpa [hS] using this
  refine ⟨⟨R', e, fun i => g (f i), hfg, fun b i => a b (f i), fun b i => ha b (f i)⟩,
    fun b => ?_⟩
  rw [hIndexJ b]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : g l = 0
    · have h0 : a b l = 0 := by
        apply Subtype.ext
        rw [ha b l, hl, zero_div]
        rfl
      rw [h0]
      exact Ideal.zero_mem _
    · have hLMemRange : l ∈ Set.range f := by
        rw [hf, Finset.range_orderEmbOfFin]
        simp [hS, hl]
      obtain ⟨i, rfl⟩ := hLMemRange
      exact Ideal.subset_span ⟨i, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨f i, rfl⟩

end ArithmeticCore.Hyperbolic2.ControlledModelTransport
