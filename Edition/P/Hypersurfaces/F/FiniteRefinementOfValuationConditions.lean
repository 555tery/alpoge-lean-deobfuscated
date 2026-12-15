/- Reading edition
Applies compactness for valuation subring conditions to an enlarged index family
incorporating the nonzero elements of a prescribed set.
-/

import P.Hypersurfaces.H.HypersurfaceReductionAssembly

set_option autoImplicit false

namespace SmoothHypersurfaces2

open ArithmeticCore

theorem finite_valuation_refinement_of_cover : ImportedLogarithmicSpecialAck.ValuationCoverCompactness → ValuationCompactness := by
  intro hc L ι _ S T hT h
  classical
  obtain ⟨s, hs⟩ := hc L (ι ⊕ {x : L // x ∈ S ∧ x ≠ 0})
    (Sum.elim (fun i => (hT i).toFinset) fun _ => ∅) (Sum.elim (fun _ => ∅) fun x => {x.1⁻¹}) (by
      intro O
      by_cases hS : S ⊆ O
      · obtain ⟨i, hi⟩ := h O hS
        refine ⟨Sum.inl i, fun a ha => hi ((hT i).mem_toFinset.1 ha), fun b hb => ?_⟩
        exact absurd hb (Finset.notMem_empty b)
      · obtain ⟨x, hx, hXIntegral⟩ := Set.not_subset.1 hS
        have hxNotMem2 : x ∉ O := hXIntegral
        have hx0 : x ≠ 0 := fun e => hxNotMem2 (e ▸ O.zero_mem)
        refine ⟨Sum.inr ⟨x, hx, hx0⟩, fun a ha => absurd ha (Finset.notMem_empty a), fun b hb => ?_⟩
        have hb' : b = x⁻¹ := Finset.mem_singleton.1 hb
        have h1 : 1 < O.valuation x := not_le.1 fun h' => hxNotMem2 ((O.valuation_le_one_iff x).1 h')
        rw [hb', map_inv₀]
        exact inv_lt_one_of_one_lt₀ h1)
  refine ⟨s.toLeft, fun O hS => ?_⟩
  obtain ⟨j, hj, hA, hB⟩ := hs O
  cases j with
  | inl i => exact ⟨i, Finset.mem_toLeft.2 hj, fun a ha => hA a ((hT i).mem_toFinset.2 ha)⟩
  | inr x =>
    exfalso
    have h1 : O.valuation x.1⁻¹ < 1 := hB _ (Finset.mem_singleton_self _)
    have h2 : O.valuation x.1 ≤ 1 := (O.valuation_le_one_iff x.1).2 (hS x.2.1)
    have h3 : O.valuation x.1 * O.valuation x.1⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ x.2.2, map_one]
    have h4 : O.valuation x.1 * O.valuation x.1⁻¹ ≤ 1 * O.valuation x.1⁻¹ := mul_le_mul_left h2 _
    rw [h3, one_mul] at h4
    exact absurd h1 (not_lt.2 h4)

end SmoothHypersurfaces2
