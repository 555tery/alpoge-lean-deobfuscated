/- Reading edition
Derives smoothness from regularity of a reindexed family of differential coefficients and
uses basis data to assemble a genus specialization reduction.
-/

module

public import P.Arithmetic.R.RegularDifferentialSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticCore.forAllCurveFunctionFields
open Polynomial ArithmeticResults.Curves2

namespace GenusReductionFromBasisInputs

theorem smooth_of_reindexed_regular {F K' : Type} [Field F] [Field K'] [Algebra F K'] {ι : Type} (baseData17 : IntegralBasisData F K')
    (e : ι ≃ baseData17.Index2) (f : ι → K') (hf : ∀ a, f a = baseData17.s (e a)) (hreg : ∀ a,
        IsRegularDifferentialCoeff F baseData17.t (f a)) :
    baseData17.Smooth2 := by
  intro a'
  have h := hreg (e.symm a')
  rwa [hf, Equiv.apply_symm_apply] at h

end GenusReductionFromBasisInputs

open GenusReductionFromBasisInputs in
theorem genus_reduction_of_basis_inputs : GenusReductionFromBasisInputs := by
  intro hReduced exists_second_bound exists_function_field_basis hSpan4 hPeriod4 hEnergy k K _ _ _ _ G t y hK hG
  obtain ⟨𝓑, hBasis10, hClosed19⟩ := exists_function_field_basis k K hK t hG.transcendental
  obtain ⟨Γ₁, Γ', hFirstStage3⟩ := hReduced k K G t y 𝓑 hG hBasis10
  obtain ⟨Γ₂, hSecondStage2⟩ := exists_second_bound hPeriod4 hEnergy k K G t y 𝓑 hK hG hBasis10 hClosed19 Γ'
  classical
  refine ⟨Γ₁ ∪ Γ₂, fun F _ _ z hz K' _ _ t' y' hG' => ?_⟩
  have hz₁ : HasFiniteFieldModel z Γ₁ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have hz₂ : HasFiniteFieldModel z Γ₂ := ⟨fun g hg => hz.1 g (Finset.mem_union_right _ hg), hz.2⟩
  obtain ⟨w, hw, hOver, hwt, hwy, hreg⟩ := hSecondStage2 F z hz₂ K' t' y' hG'
  obtain ⟨baseData17, e, hExtensionSpec11, hs⟩ := hFirstStage3 F z hz₁ K' t' y' hG' w hw hOver hwt hwy
  have hOff2 : baseData17.Smooth2 :=
    smooth_of_reindexed_regular baseData17 e (fun a => w.val (𝓑.s a)) hs (fun a => hExtensionSpec11 ▸ hreg a)
  rw [((hSpan4 F K' baseData17).2.2.2.1 hOff2), ((hSpan4 k K 𝓑).2.2.2.1 hClosed19), Fintype.card_congr e]

end ArithmeticCore.forAllCurveFunctionFields
