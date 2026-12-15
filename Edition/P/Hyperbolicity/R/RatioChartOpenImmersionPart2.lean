/- Reading edition
Combines local isomorphisms on affine opens with neighborhoods where a chosen generator
divides all others to prove that the ratio chart is an open immersion.
-/

import P.Hyperbolicity.R.RatioChartAffineFactorizationPart2

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ArithmeticCore.Hyperbolic2.ControlledModelTransport

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem isIso_ratio_chart_restrict {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : SchemeGeometry.isBlowup π J) {A A' : Subalgebra k K} (hAPrime : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (hIndexJ : affineChartIdeal J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAPrime).toRingHom) ≫ ι)
    {W : X'.Opens} (affineOpen2 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : IsRegularDividingGenerator π ι am l W hW) : IsIso (ι' ∣_ W) := by
  obtain ⟨ρ₀, hBoundAux⟩ := exists_factorization_through_affine_chart hπ hAPrime hIndexJ u hu l hua hgen ha hι' affineOpen2 hW hC
  have hρ : (affineOpen2.isoSpec.hom ≫ ρ₀) ≫ ι' = W.ι := by
    rw [Category.assoc, hBoundAux, IsAffineOpen.isoSpec_hom_fromSpec]
  have hrange : Set.range (affineOpen2.isoSpec.hom ≫ ρ₀) ⊆ Set.range (ι' ⁻¹ᵁ W).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change ι' ((affineOpen2.isoSpec.hom ≫ ρ₀) w) ∈ W
    rw [← Scheme.Hom.comp_apply, hρ]
    exact w.2
  have hs := IsOpenImmersion.lift_fac (ι' ⁻¹ᵁ W).ι _ hrange
  have h1 : IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange ≫ (ι' ∣_ W) = 𝟙 _ := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hs, Category.id_comp,
      ← Category.assoc, hρ]
  have hA : ((ι' ∣_ W) ≫ affineOpen2.isoSpec.hom ≫ ρ₀) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAPrime).toRingHom) =
      (ι' ⁻¹ᵁ W).ι ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAPrime).toRingHom) := by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, ← hι', Category.assoc,
      reassoc_of% hρ, morphismRestrict_ι_assoc, Category.assoc, hι']
  have hR := congrArg (fun g => (toSpecRingHom g).hom) hA
  simp only [toSpecRingHom_comp_spec_map, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hR
  have hNonzero : Subalgebra.inclusion hAPrime (am l) ≠ 0 := fun h => ha (Subtype.ext
    (by simpa using congrArg Subtype.val h))
  have heq := ringHom_ext_of_regular_denominator hAPrime u hu (am l) (fun m => (hua m).symm ▸ (am m).2) hgen
    hR.symm (restrict_mem_nonZeroDivisors (ι' ⁻¹ᵁ W) hNonzero)
  have h2 : (ι' ∣_ W) ≫ IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange = 𝟙 _ := by
    rw [← cancel_mono (ι' ⁻¹ᵁ W).ι, Category.assoc, hs, Category.id_comp]
    exact toSpec_ext (CommRingCat.hom_ext heq.symm)
  exact ⟨⟨_, h2, h1⟩⟩

theorem exists_ratio_chart_neighborhood {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : SchemeGeometry.isBlowup π J) {A A' : Subalgebra k K} (hAPrime : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (hIndexJ : affineChartIdeal J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (ha : am l ≠ 0) {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAPrime).toRingHom) ≫ ι)
    (q : Spec (CommRingCat.of A')) :
    ∃ (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      IsRegularDividingGenerator π ι am l W hW ∧ ι' q ∈ W := by
  have hx : ι' q ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤) := by
    change π (ι' q) ∈ ι ''ᵁ ⊤
    rw [← Scheme.Hom.comp_apply, hι', Scheme.Hom.comp_apply]
    exact ⟨_, trivial, rfl⟩
  obtain ⟨W₀, f, hW0Affine, hWZero, hf, auxiliaryBlockCompatibility⟩ := exists_principal_affine_inside hπ.1 hx
  have hSpan : Ideal.span {f} =
      Ideal.span (Set.range fun m => (chartPullbackToSections π ι W₀.1 hWZero).hom (am m)) := by
    rw [← auxiliaryBlockCompatibility, comap_ideal_eq_map_chart_hom J π ι W₀ hWZero, hIndexJ, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨v, hWitness⟩ : ∃ v, (chartPullbackToSections π ι W₀.1 hWZero).hom (am l) = v * f := by
    have hmem : (chartPullbackToSections π ι W₀.1 hWZero).hom (am l) ∈ Ideal.span {f} :=
      hSpan ▸ Ideal.subset_span ⟨l, rfl⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨c, hc.symm⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → Γ(X', W₀.1),
      ∑ m, r m * (chartPullbackToSections π ι W₀.1 hWZero).hom (am m) = f := by
    have hmem : f ∈ Ideal.span (Set.range fun m => (chartPullbackToSections π ι W₀.1 hWZero).hom (am m)) :=
      hSpan ▸ Ideal.mem_span_singleton_self f
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
    exact ⟨c, hc⟩
  have hq : q ∈ ι' ⁻¹ᵁ W₀.1 := hW0Affine
  have happ := chart_hom_comp_app π ι (Subalgebra.inclusion hAPrime).toRingHom ι' hι' W₀.1 hWZero
  have hβ : ∀ a : A, ι'.app W₀.1 ((chartPullbackToSections π ι W₀.1 hWZero).hom a) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv (Subalgebra.inclusion hAPrime a)) := fun a => by
    have h := congrArg (fun g => g.hom a) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    exact h
  have : Nonempty (ι' ⁻¹ᵁ W₀.1) := ⟨⟨q, hq⟩⟩
  have hinj : Function.Injective fun y : A' =>
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv y) := by
    have h1 := map_injective_of_isIntegral (X := Spec (CommRingCat.of A'))
      (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤))
    have h2 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom :=
      ((Scheme.ΓSpecIso (CommRingCat.of A')).commRingCatIsoToRingEquiv.symm).injective
    exact h1.comp h2
  have hsplit : ∀ m, ι'.app W₀.1 ((chartPullbackToSections π ι W₀.1 hWZero).hom (am m)) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩) *
      ι'.app W₀.1 ((chartPullbackToSections π ι W₀.1 hWZero).hom (am l)) := by
    intro m
    rw [hβ, hβ, ← map_mul, ← map_mul]
    congr 2
    exact Subtype.ext (by simp [hua])
  have hNonzero : ι'.app W₀.1 ((chartPullbackToSections π ι W₀.1 hWZero).hom (am l)) ≠ 0 := by
    rw [hβ]
    intro h0
    refine ha (Subtype.ext ?_)
    have h3 : Subalgebra.inclusion hAPrime (am l) = 0 := by
      apply hinj
      dsimp only
      rw [h0, map_zero, map_zero]
    simpa using congrArg Subtype.val h3
  have key : ι'.app W₀.1 ((chartPullbackToSections π ι W₀.1 hWZero).hom (am l)) =
      (ι'.app W₀.1 v * ∑ m, ι'.app W₀.1 (r m) *
        (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩)) *
      ι'.app W₀.1 ((chartPullbackToSections π ι W₀.1 hWZero).hom (am l)) := by
    conv_lhs => rw [hWitness, map_mul, ← hr, map_sum]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hsplit, mul_assoc]
  have hunit : IsUnit (ι'.app W₀.1 v) :=
    IsUnit.of_mul_eq_one _ (mul_right_cancel₀ hNonzero (key.symm.trans (one_mul _).symm))
  refine ⟨X'.basicOpen v, W₀.2.basicOpen v, (X'.basicOpen_le v).trans hWZero,
    regular_dividing_generator_basicOpen hIndexJ W₀ hWZero f hf auxiliaryBlockCompatibility l v hWitness, ?_⟩
  have hmem : q ∈ ι' ⁻¹ᵁ X'.basicOpen v := by
    rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hunit]
    exact hq
  exact hmem

theorem isOpenImmersion_ratio_chart {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry.isBlowup π J)
    {A A' : Subalgebra k K} (hAPrime : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (hIndexJ : affineChartIdeal J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAPrime).toRingHom) ≫ ι) :
    IsOpenImmersion ι' := by
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion)
    (fun W : {W : X'.Opens // IsAffineOpen W ∧
      ∃ hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤), IsRegularDividingGenerator π ι am l W hW} => W.1) ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨W, affineOpen2, hW, hC, hq⟩ :=
      exists_ratio_chart_neighborhood hπ hAPrime hIndexJ u hu l hua ha hι' q
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, affineOpen2, hW, hC⟩, hq⟩
  · rintro ⟨W, affineOpen2, hW, hC⟩
    have := isIso_ratio_chart_restrict hπ hAPrime hIndexJ u hu l hua hgen ha hι' affineOpen2 hW hC
    infer_instance

end ArithmeticCore.Hyperbolic2.ControlledModelTransport
