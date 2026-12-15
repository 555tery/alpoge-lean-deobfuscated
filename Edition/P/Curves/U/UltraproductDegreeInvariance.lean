/- Reading edition
Shows minimal polynomial degrees and adjoined field degrees are unchanged when passing to
an extension containing no new integral elements, yielding the ultraproduct degree step.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



section ScaleData3

open Polynomial IntermediateField Module

variable {F E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]

theorem minpoly_natDegree_eq_of_integrally_closed
    (hE : ∀ x : E, IsIntegral F x → x ∈ (algebraMap F E).range)
    {θ : Ω} (hθ : IsIntegral F θ) :
    (minpoly E θ).natDegree = (minpoly F θ).natDegree := by
  have hd := minpoly.dvd_map_of_isScalarTower F E θ
  have hg : (minpoly E θ).Monic := minpoly.monic hθ.tower_top
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map E (minpoly.monic hθ) hg hd
  obtain ⟨p, hp⟩ : ∃ p : F[X], p.map (algebraMap F E) = minpoly E θ := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    rw [lifts_iff_coeff_lifts] at hl
    intro n
    obtain ⟨c, hc⟩ := hl n
    have hci : IsIntegral F ((minpoly E θ).coeff n) := by
      rw [← hc]; exact c.2
    obtain ⟨y, hy⟩ := RingHom.mem_range.mp (hE _ hci)
    exact ⟨y, hy⟩
  apply le_antisymm
  · exact (natDegree_le_of_dvd hd ((minpoly.monic hθ).map _).ne_zero).trans natDegree_map_le
  · have hp0 : p ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at hp
      exact hg.ne_zero hp.symm
    have hdvd : minpoly F θ ∣ p := minpoly.dvd F θ (by
      rw [← aeval_map_algebraMap E, hp, minpoly.aeval])
    calc (minpoly F θ).natDegree ≤ p.natDegree := natDegree_le_of_dvd hdvd hp0
      _ = (minpoly E θ).natDegree := by rw [← hp, natDegree_map]

theorem finrank_adjoin_eq_of_integrally_closed [CharZero F]
    (hE : ∀ x : E, IsIntegral F x → x ∈ (algebraMap F E).range)
    {S : Set Ω} (hS : S.Finite) (hi : ∀ x ∈ S, IsIntegral F x) :
    finrank E (adjoin E S) = finrank F (adjoin F S) := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional F (adjoin F S) := finiteDimensional_adjoin hi
  obtain ⟨θ, hRingMem, hθ⟩ : ∃ θ ∈ adjoin F S, F⟮θ⟯ = adjoin F S := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element F (adjoin F S)
    exact ⟨α, α.2, by simpa only [lift_adjoin_simple, lift_top] using congr_arg lift hα⟩
  have hIntegral16 : IsIntegral F θ :=
    (Algebra.IsIntegral.isIntegral (R := F) (⟨θ, hRingMem⟩ : adjoin F S)).map (adjoin F S).val
  have hES : adjoin E S = E⟮θ⟯ := by
    apply le_antisymm
    · refine adjoin_le_iff.2 fun s hs => ?_
      have hs' : s ∈ F⟮θ⟯ := by rw [hθ]; exact subset_adjoin F S hs
      have hle : F⟮θ⟯ ≤ IntermediateField.restrictScalars F E⟮θ⟯ :=
        adjoin_simple_le_iff.2 (mem_adjoin_simple_self E θ)
      exact hle hs'
    · refine adjoin_simple_le_iff.2 ?_
      have hle : adjoin F S ≤ IntermediateField.restrictScalars F (adjoin E S) :=
        adjoin_le_iff.2 fun x hx => subset_adjoin E S hx
      exact hle hRingMem
  rw [hES, adjoin.finrank hIntegral16.tower_top, minpoly_natDegree_eq_of_integrally_closed hE hIntegral16,
    ← adjoin.finrank hIntegral16, hθ]

end ScaleData3

theorem ultraproduct_degree_step : UltraproductDegreeStep := by
  intro _ K Ω _ _ _ _ M M' r b hle hClosed4 hb htop f hf
  letI : Algebra M M' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower M M' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero M := (algebraMap M Ω).charZero
  have hE : ∀ x : M', IsIntegral M x → x ∈ (algebraMap M M').range := by
    intro x hx
    have hx' : IsIntegral M (x : Ω) := hx.map (IsScalarTower.toAlgHom M M' Ω)
    exact RingHom.mem_range.mpr ⟨⟨x, hClosed4 x x.2 hx'.isAlgebraic⟩, rfl⟩
  have hS1 : (Set.range b).Finite := Set.finite_range b
  have hS2 : (insert f (Set.range b)).Finite := hS1.insert f
  have hi1 : ∀ x ∈ Set.range b, IsIntegral M x := by
    rintro _ ⟨i, rfl⟩; exact (hb i).isIntegral
  have hDivUpper : ∀ x ∈ insert f (Set.range b), IsIntegral M x := by
    rintro x (rfl | hx)
    · exact hf.isIntegral
    · exact hi1 x hx
  have hTopEq5 : IntermediateField.adjoin M' (insert f (Set.range b)) = ⊤ :=
    eq_top_iff.2 (htop ▸ IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _))
  have hrank : Module.finrank M (IntermediateField.adjoin M (Set.range b)) =
      Module.finrank M (IntermediateField.adjoin M (insert f (Set.range b))) := by
    rw [← finrank_adjoin_eq_of_integrally_closed hE hS1 hi1,
      ← finrank_adjoin_eq_of_integrally_closed hE hS2 hDivUpper, htop, hTopEq5]
  have : Finite (insert f (Set.range b) : Set Ω) := hS2.to_subtype
  have : FiniteDimensional M (IntermediateField.adjoin M (insert f (Set.range b))) :=
    IntermediateField.finiteDimensional_adjoin hDivUpper
  have heq := IntermediateField.eq_of_le_of_finrank_eq
    (IntermediateField.adjoin.mono M _ _ (Set.subset_insert f (Set.range b))) hrank
  have hfAux2 : f ∈ IntermediateField.adjoin M (Set.range b) :=
    heq ▸ IntermediateField.subset_adjoin M _ (Set.mem_insert f _)
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup]
  exact hfAux2

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
