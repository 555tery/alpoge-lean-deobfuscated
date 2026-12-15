/- Reading edition
Shows a vector is recovered from proportional multiples when coefficients form a partition
of unity, and uses this to derive expansions of regular top forms in charts.
-/

module

public import P.AbelianHeights.R.RegularFormChartExpansionAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

private theorem eq_sum_smul_of_proportional {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {n : ℕ} (a J : Fin n → K) (w : Fin n → W) (ω : W)
    (hw : ∀ k, w k = J k • ω) (hsum : ∑ k, a k * J k = 1) : ω = ∑ k, a k • w k := by
  simp_rw [hw, smul_smul, ← Finset.sum_smul, hsum, one_smul]

theorem regular_form_chart_expansion : regularForm_of_wedgesUnit := by
  intro hUnitAux3 g
  obtain ⟨M₀, hM5, h⟩ := hUnitAux3 g
  refine ⟨M₀, hM5, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm b => ?_⟩
  obtain ⟨n, a, J, I, hk, hsum⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm b
  exact ⟨n, a, I, fun k => (hk k).1,
    eq_sum_smul_of_proportional a J _ _ (fun k => (hk k).2.2) hsum⟩

end ArithmeticCore.AbelianHeights2
