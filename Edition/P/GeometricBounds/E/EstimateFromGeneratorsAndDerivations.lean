/- Reading edition
Combines dual derivation bases, derivation extensionality, addition laws, and algebraic
size counts to deduce a height estimate for a lifted growth function.
-/

import P.GeometricBounds.C.CoordinateFieldPairsAndPlaceTransfer
import P.GeometricBounds.B.BoundedLogJacobianWitnessConstruction

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds
open ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveValuationJacobianWitness (algOfSize_inv algOfSize_div2)

theorem estimate_from_generators_derivations : EstimateFromGeneratorsAndDerivations := by
  intro present dual ext pole G G' hL additionLawsExistIff alg_of_size_finite_card_le2 alg model s n m N r X
      e t hs he ht hm f hfe hlog O hO
  have hG := hL.1
  obtain ⟨k, x, T, h₀, hx, top, hT, hFrameCond⟩ := present.exists_generating_tuple X hs
  have h₁ : s ≤ G (G s) := hG.le_growth_iterate 2 s
  have h₂ : 2 * s + 2 ≤ G (G s) := two_mul_add_two_le_iterate_two hG s
  obtain ⟨hP, hD⟩ := DifferentialField.to_pair_size_and_coordinate_conditions h₀ hx top hT (s :=
      G (G s)) ⟨hFrameCond.1.trans h₂, fun b => alg_of_size_mono2 h₂ (hFrameCond.2 b)⟩
  have hn : n ≤ G' s := hL.le (i := 0) hs.2.1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨x ∘ T, ⟨hn, fun i => alg_of_size_mono2 (hL.le (i := 2) h₂ (by norm_num)) (hFrameCond.2 _)⟩, by simp [DifferentialField.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have hExpLe8 : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : IndependentParameterField := ⟨X.K, Fin n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := exists_bounded_log_jacobian_witness dual ext pole hG additionLawsExistIff
      alg_of_size_finite_card_le2 alg model hP hD (hm.trans h₁) (b := (e i)⁻¹)
    (hT ▸ alg_of_size_mono2 (hG.lowerTail _).le (algOfSize_inv additionLawsExistIff E (he.2 i))) (inv_ne_zero hExpLe8) O hO.1
    (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨hT ▸ algOfSize_div2 hG additionLawsExistIff E (he.2 j) (he.2 i), ?_⟩)
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi j) zero_le) hf
    fun O₁ h h' => by
      simpa only [DifferentialField.to_pair_log_jacobian_eq, DifferentialField.Le] using
        hlog O₁ h ⟨h.1, fun j => h' _ (hO.2 j) (hT ▸ alg_of_size_mono2 h₁ (ht.2 j))⟩
  exact ⟨u, ⟨hn, fun l => alg_of_size_mono2 (hL.le (i := 8) le_rfl (by norm_num)) (hT ▸ hu l)⟩,
    by simpa only [DifferentialField.to_pair_log_jacobian_eq, DifferentialField.Le] using hle⟩

end ArithmeticCore.MilnorWood2.Cone
