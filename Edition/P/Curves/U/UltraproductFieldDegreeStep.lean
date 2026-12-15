/- Reading edition
Proves the ultraproduct field degree step, using that adjoining a generating set over a
larger intermediate field still gives the whole field, then extracting adjoined elements
over an ultraproduct.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace UltraproductFieldDegree

theorem adjoin_eq_top_of_generators {F L : Type} [Field F] [Field L] [Algebra F L] (M : IntermediateField F L)
    (S : Set L) (h : IntermediateField.adjoin F S = ⊤) : IntermediateField.adjoin M S = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin F S := h ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin F S ≤ (IntermediateField.adjoin M S).restrictScalars F :=
    IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin M S hs
  exact hle hy

end UltraproductFieldDegree

theorem ultraproduct_field_degree_step : UltraproductFieldDegreeStep := by
  intro _ hScoreBound hResult2 hHeightEstimates 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hcomm x n r b hk hb f hf
  obtain ⟨M', hM', hadj⟩ := hScoreBound 𝒰 E L K Ω e ℓ he hℓ hcomm
    (fun k => IntermediateField.adjoin (E k) {x k}) n r b
    fun k => ⟨(hk k).2.1, (hk k).2.2.1, UltraproductFieldDegree.adjoin_eq_top_of_generators _ _ (hk k).2.2.2⟩
  have hR := hResult2 𝒰 E L K Ω e ℓ he hℓ hcomm x fun k => (hk k).1
  refine hHeightEstimates K Ω (IntermediateField.adjoin K {ℓ x}) M' r (fun i => ℓ (b i)) ?_ ?_ hb hadj f hf
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact (hM' _).2 ⟨x, rfl, fun k => IntermediateField.mem_adjoin_simple_self _ _⟩
  · intro g hg halg
    obtain ⟨w, rfl, hw⟩ := (hM' g).1 hg
    exact hR.2 w hw halg

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
