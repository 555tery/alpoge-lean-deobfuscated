/- Reading edition
Identifies the logarithmic boundary count with the chart boundary norm sum and transfers
the coset-or-height estimate to semiabelian varieties.
-/

import P.AdditionalResults.S.SemiabelianPresentationTransferCriteria
import P.AdditionalResults.A.AbelianHeightBoundsOffInfiniteCosets

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial ArithmeticResults.LogCotangent2

namespace AbelianHeightBoundTransfer

variable {K : Ground2} {G : AbelianGroupModel K} {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K}

theorem boundary_count_eq_boundary_norm_sum {ω : importedLogForms ρ} {c : G.importedCharts (r + 1)} (h : ∀ o, ω.Λ o = ∅ ↔ c.degreeBound30 o)
    {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ω.boundaryCount2 z = c.boundaryLogNormSum z := by
  simp only [importedLogForms.boundaryCount2, importedCharts.boundaryLogNormSum, h]

end AbelianHeightBoundTransfer

open AbelianHeightBoundTransfer AbelianSetting2.AbelianHeightBoundTransfer in
theorem abelian_height_bound_of_log_bound : AbelianHeightBoundTransfer := by
  intro semiabelian_log_form_presentation offCosetsWithIff K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, hEstimate⟩ := semiabelian_log_form_presentation K G
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, hSigmaHalf, hσ⟩ := hEstimate X hX
  obtain ⟨A₀, B₀, h⟩ := offCosetsWithIff K r (Fin n) (Fin n') ρ hρ ω H span closed σ hSigmaHalf
  refine ⟨A₀, B₀, fun F _ hLeAux3 P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion hLeAux3).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic2 z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP) with ⟨H', hH, hb⟩ | hz'
  · refine .inl ⟨comapAdditiveEquiv e H', ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H') (fun h => ⟨(e.symm h.1).toMul, by simp [mem_pulled_back_subgroup_iff, h.2]⟩)
        fun h h' e' => Subtype.ext (e.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e'))
    · rw [hσ, ofMul_mul, map_add]
      exact hb _ ((mem_pulled_back_subgroup_iff e H' b).1 hb')
  · exact .inr (by rwa [boundary_count_eq_boundary_norm_sum hΛ] at hz')

end AbelianSetting2.AbelianGroupModel
