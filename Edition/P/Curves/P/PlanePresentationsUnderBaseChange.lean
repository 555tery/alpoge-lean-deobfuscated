/- Reading edition
Transfers a generating pair across base change and uses extension degree scaling of
logarithmic heights to control the resulting plane presentation.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace plane_presentation_base_change

open IntermediateField in
theorem adjoin_range_comp_eq_top {F E K L : Type} [Field F] [Field E] [Field K] [Field L] [Algebra F E]
    [Algebra F K] [Algebra E L] (i : K →+* L)
    (hi : ∀ a, i (algebraMap F K a) = algebraMap E L (algebraMap F E a))
    (htop : adjoin E (Set.range i) = ⊤) (z : Fin 2 → K) (hz : adjoin F (Set.range z) = ⊤) :
    adjoin E (Set.range (i ∘ z)) = ⊤ := by
  set T := adjoin E (Set.range (i ∘ z))
  let S : IntermediateField F K := (T.toSubfield.comap i).toIntermediateField fun a => by
    change i (algebraMap F K a) ∈ T
    rw [hi]
    exact T.algebraMap_mem _
  have hS : adjoin F (Set.range z) ≤ S := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact subset_adjoin E _ ⟨j, rfl⟩
  rw [hz] at hS
  refine eq_top_iff.2 ?_
  rw [← htop, adjoin_le_iff]
  rintro _ ⟨f, rfl⟩
  exact hS (Set.mem_univ f)

theorem logHeight_algebraMap_eq_finrank_mul {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (hE : MilnorWood2.ArithmeticModel.HeightBaseChange2) (c : F) :
    Height.logHeight₁ (algebraMap F E c) = Module.finrank F E * Height.logHeight₁ c := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight,
    ← hE F E (Fin 2) ![c, 1]]
  congr 1
  ext j
  fin_cases j <;> simp

end plane_presentation_base_change

theorem plane_presentation_base_change : PlanePresentationStep := by
  intro g F E _ _ _ _ _ C C' p n z G hp hG
  obtain ⟨i, hi, htop, -⟩ := g.baseChange7 F E C C' p hp
  have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  obtain ⟨hz, hGNonneg, hRealization, hdeg⟩ := hG
  refine ⟨i ∘ z, MvPolynomial.map (algebraMap F E) G, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact plane_presentation_base_change.adjoin_range_comp_eq_top i hi htop z hz
  · exact fun h => hGNonneg (MvPolynomial.map_injective _ hinj (by simpa using h))
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    have : (algebraMap E C'.field).comp (algebraMap F E) = i.comp (algebraMap F C.field) := by
      ext a; exact (hi a).symm
    rw [this, ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.aeval_def, hRealization, map_zero]
  · rw [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ hinj]
    exact hdeg
  · simp only [coefficientHeightSum3, MvPolynomial.support_map_of_injective _ hinj, MvPolynomial.coeff_map,
      plane_presentation_base_change.logHeight_algebraMap_eq_finrank_mul g.coneInput2, Finset.mul_sum]

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
