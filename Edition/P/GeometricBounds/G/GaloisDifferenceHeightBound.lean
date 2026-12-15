/- Reading edition
Bounds the height of root differences in a Galois splitting field per degree by bad places
and the base discriminant, via collision places, unramified good reduction, and
discriminant growth.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open NumberField Height Module Polynomial

namespace difference_height_bound

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem aeval_eq_zero_iff_exists_eq_root {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (x : K) : aeval x f = 0 ↔ ∃ j, x = β j := by
  rw [aeval_def, eval₂_eq_eval_map, h, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem exists_aut_root_eq_root {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (σ : K ≃ₐ[F] K) (i : Fin d) :
    ∃ j, σ (β i) = β j := by
  rw [← aeval_eq_zero_iff_exists_eq_root h, aeval_algHom_apply, (aeval_eq_zero_iff_exists_eq_root h _).2 ⟨i, rfl⟩, map_zero]

theorem finrank_le_of_exceptional_generator [FiniteDimensional F K] [IsGalois F K] {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) : finrank F K ≤ d ^ d := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  let φ : (K ≃ₐ[F] K) → (Fin d → Fin d) := fun σ i => (exists_aut_root_eq_root h σ i).choose
  have hφ : ∀ σ i, σ (β i) = β (φ σ i) := fun σ i => (exists_aut_root_eq_root h σ i).choose_spec
  have hadj : Algebra.adjoin F (Set.range β) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, htop, IntermediateField.top_toSubalgebra]
  have hinj : Function.Injective φ := by
    intro σ τ hστ
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hadj
    rintro _ ⟨i, rfl⟩
    change σ (β i) = τ (β i)
    rw [hφ, hφ, hστ]
  calc Nat.card (K ≃ₐ[F] K) ≤ Nat.card (Fin d → Fin d) := Nat.card_le_card_of_injective φ hinj
    _ = d ^ d := by simp


section
variable [NumberField F] [NumberField K]

theorem collisionPlaces_subset_bad (hFacts : FinitePlaceFacts) (good : GoodReductionRootFacts) {d : ℕ} {f : F[X]} {β : Fin d → K}
    (hNonzero : f ≠ 0) (hIs : IsRootFactorization f β) (hinj : Function.Injective β) :
    collisionPlaces β ⊆ four_point_height_bound K {w : FinitePlace F | ¬ HasGoodReductionAt4 f w} := by
  intro v hWitness
  obtain ⟨i, j, a, b, hij, hlt⟩ := hWitness
  by_contra hMem
  have hvu : v ∈ four_point_height_bound K (Set.univ : Set (FinitePlace F)) := by
    rw [(hFacts.2.2.1 F K).1]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hGauge : HasGoodReductionAt4 f w := by
    by_contra hg
    exact hMem ⟨w, hg, hw⟩
  obtain ⟨c, e, hc, hce⟩ := (good F K d f β hNonzero hIs hinj).2 w hGauge
  have hv' : v ∈ four_point_height_bound K {w} := ⟨w, rfl, hw⟩
  have hc' : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have key : ∀ k l, k ≠ l → v (β k - β l) = v (algebraMap F K c) := by
    intro k l hCeil
    have h1 := (hce v hv' k).2 l hCeil
    rw [← div_mul_cancel₀ (β k - β l) hc', map_mul, h1, one_mul]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, map_zero] at hlt
    exact absurd hlt (not_lt.2 (apply_nonneg v _))
  · rw [key i j hij, key a b hab] at hlt
    exact lt_irrefl _ hlt

theorem exists_bad_primes (good : GoodReductionRootFacts) (hRootBound2 : UnramifiedOfIntegralRoots) [IsGalois F K] {d : ℕ}
    {f : F[X]} {β : Fin d → K} (hNonzero : f ≠ 0) (hIs : IsRootFactorization f β) (hinj : Function.Injective β)
    (hMapEq12 : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) (w : FinitePlace F)
    (hw : w ∉ {w : FinitePlace F | ¬ HasGoodReductionAt4 f w}) :
    Algebra.IsUnramifiedIn (𝓞 K) w.maximalIdeal.asIdeal := by
  have hGauge : HasGoodReductionAt4 f w := not_not.mp hw
  obtain ⟨a, b, ha, hab⟩ := (good F K d f β hNonzero hIs hinj).2 w hGauge
  have ha' : algebraMap F K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  let γ : Fin d → K := fun i => (β i - algebraMap F K b) / algebraMap F K a
  have hβ : ∀ i, β i = algebraMap F K a * γ i + algebraMap F K b := by
    intro i
    simp only [γ]
    rw [mul_div_cancel₀ _ ha', sub_add_cancel]
  apply hRootBound2 F K d γ w
  · rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [hβ i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)) (IntermediateField.algebraMap_mem _ _)
  · intro σ i
    obtain ⟨j, hj⟩ := exists_aut_root_eq_root hMapEq12 σ i
    exact ⟨j, by simp only [γ, map_div₀, map_sub, AlgEquiv.commutes, hj]⟩
  · intro v hWitness i
    refine ⟨(hab v hWitness i).1, fun j hij => ?_⟩
    have := (hab v hWitness i).2 j hij
    rwa [show γ i - γ j = (β i - β j) / algebraMap F K a by simp only [γ]; ring]

end

theorem diffHeight_div_finrank_le (hFacts : FinitePlaceFacts) (sharp_inequalities_and_all_degrees : DiscriminantRamificationBound) (good : GoodReductionRootFacts)
    (hRootBound2 : UnramifiedOfIntegralRoots) {d r : ℕ} {ε B' : ℝ} (hε : 0 < ε)
    (hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ r * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        diffHeight2 y ≤ (1 + ε) * (primeSum2 (collisionPlaces y) + Real.log |(NumberField.discr L : ℝ)|) + B')
    [NumberField F] [NumberField K] [IsGalois F K] (hF : finrank ℚ F ≤ r) (f : F[X])
    (β : Fin d → K) (hinj : Function.Injective β)
    (hMapEq12 : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) :
    diffHeight2 β / finrank F K ≤ (1 + ε) * (primeSum2 {w : FinitePlace F | ¬ HasGoodReductionAt4 f w} +
      Real.log |(NumberField.discr F : ℝ)|) + ((1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|) := by
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have hMon : f.Monic := by
    rw [← monic_map_iff (f := algebraMap F K), hMapEq12]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hNonzero : f ≠ 0 := hMon.ne_zero
  have hIs : IsRootFactorization f β := by
    unfold IsRootFactorization
    rw [hMon.leadingCoeff, map_one, C_1, one_mul, hMapEq12]
  obtain ⟨hfin, -⟩ := good F K d f β hNonzero hIs hinj
  have hdeg := finrank_le_of_exceptional_generator hMapEq12 htop
  have hFinrank2 : finrank ℚ K = finrank ℚ F * finrank F K := (Module.finrank_mul_finrank ℚ F K).symm
  have h1 := hB' K (by rw [hFinrank2]; exact Nat.mul_le_mul hF hdeg) β hinj
  have h2 : primeSum2 (collisionPlaces β) ≤ primeSum2 (four_point_height_bound K {w : FinitePlace F | ¬ HasGoodReductionAt4 f w}) :=
    (hFacts.1 K _ _).2 ((hFacts.2.2.1 F K).2.1 _ hfin) (collisionPlaces_subset_bad hFacts good hNonzero hIs hinj)
  have h3 := sharp_inequalities_and_all_degrees F K _ hfin (fun w hw => exists_bad_primes good hRootBound2 hNonzero hIs hinj hMapEq12 htop w hw)
  have hn1 : 1 ≤ finrank F K := Module.finrank_pos
  have hn' : (1 : ℝ) ≤ finrank F K := by exact_mod_cast hn1
  have hLogN2 : 0 ≤ Real.log (finrank F K) := Real.log_nonneg hn'
  have hxBound2 : Real.log (finrank F K) ≤ Real.log ((d : ℝ) ^ d) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hdeg)
  have hFApplied : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hF
  have hq : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by rw [hFinrank2]; push_cast; ring
  rw [hq] at h3
  rw [div_le_iff₀ (by linarith)]
  have e1 : (finrank ℚ F : ℝ) * Real.log (finrank F K) ≤ r * Real.log ((d : ℝ) ^ d) :=
    mul_le_mul hFApplied hxBound2 hLogN2 (by positivity)
  have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (1 + ε) * finrank F K)
  have e3 : |B'| ≤ |B'| * finrank F K := le_mul_of_one_le_right (abs_nonneg _) hn'
  have hEstimate12 := le_abs_self B'
  have hRelBound := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + ε)
  have hSix2 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + ε)
  linarith

end difference_height_bound

theorem difference_height_bound : DifferenceHeightReduction := by
  intro hLimit4 hPairSumEq2 hAdditionEstimate hGood hUnramified4 hRootBound6 d r ε hε
  obtain ⟨B', hB'⟩ := hRootBound6 d (r * d ^ d) ε hε
  refine ⟨(1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|, ?_⟩
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have hProdBound : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact hProdBound.ne_zero hf.symm
  have hRoot5 : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (hRoot5 ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have hBetaInj : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have hPoly6 : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [hPoly6]; exact separable_prod_X_sub_C_iff.2 hBetaInj))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← hRoot5]
  have hMainBound := difference_height_bound.diffHeight_div_finrank_le hPairSumEq2 hAdditionEstimate hGood hUnramified4 hε hB' hF f β hBetaInj hPoly6 htop
  have hh : diffHeight2 α = finrank K E * diffHeight2 β := by
    unfold diffHeight2
    rw [← hLimit4 K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  exact hMainBound

end ArithmeticCore.MilnorWood2.ArithmeticModel
