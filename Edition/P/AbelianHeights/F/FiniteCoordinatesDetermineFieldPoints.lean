/- Reading edition
Uses an affine neighborhood and finitely many algebra generators to determine how field
endomorphisms act on a point of a locally finite type scheme.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron2

namespace Coordinates2

theorem hom_ext_of_affine_open_sections {R : CommRingCat} {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    (q₁ q₂ : Spec R ⟶ Y) (i₁ : ⊤ ≤ q₁ ⁻¹ᵁ U) (i₂ : ⊤ ≤ q₂ ⁻¹ᵁ U)
    (h : q₁.appLE U ⊤ i₁ = q₂.appLE U ⊤ i₂) : q₁ = q₂ := by
  have e₁ := IsAffineOpen.SpecMap_appLE_fromSpec q₁ hU (isAffineOpen_top _) i₁
  have e₂ := IsAffineOpen.SpecMap_appLE_fromSpec q₂ hU (isAffineOpen_top _) i₂
  rw [h, e₂, IsAffineOpen.fromSpec_top] at e₁
  exact ((cancel_epi _).mp e₁).symm

theorem spec_map_app_top_comp_iso {R S : CommRingCat} (f : R ⟶ S) (e : ⊤ ≤ Spec.map f ⁻¹ᵁ ⊤) :
    (Spec.map f).appLE ⊤ ⊤ e ≫ (Scheme.ΓSpecIso S).hom = (Scheme.ΓSpecIso R).hom ≫ f := by
  rw [← Scheme.ΓSpecIso_naturality]
  congr 1

theorem top_le_preimage_of_range_subset {K : Type} [Field K] {Y : Scheme} (q : Spec (.of K) ⟶ Y) (U : Y.Opens)
    (h : ∀ y, q y ∈ U) : ⊤ ≤ q ⁻¹ᵁ U := fun y _ => h y

theorem exists_finite_set_ext_of_finiteType {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (hf : f.FiniteType) : ∃ t : Set B, t.Finite ∧ ∀ u v : B →+* C,
      (∀ c, u (f c) = v (f c)) → (∀ y ∈ t, u y = v y) → u = v := by
  let _ := f.toAlgebra
  obtain ⟨s, hs⟩ := (hf : Algebra.FiniteType A B).out
  refine ⟨s, s.finite_toSet, fun u v hc ht => ?_⟩
  ext y
  have hy : y ∈ Algebra.adjoin A (s : Set B) := by rw [hs]; trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ht x hx
  | algebraMap r => exact hc r
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem app_le_congr_of_hom_eq {Y Z : Scheme} {r₁ r₂ : Y ⟶ Z} (h : r₁ = r₂) (U : Z.Opens) (V : Y.Opens)
    (e₁ : V ≤ r₁ ⁻¹ᵁ U) (e₂ : V ≤ r₂ ⁻¹ᵁ U) : r₁.appLE U V e₁ = r₂.appLE U V e₂ := by
  subst h; rfl

end Coordinates2

theorem finite_coordinates_determine_point : Coordinates2 := by
  intro k Ω _ _ _ X P hX
  obtain ⟨y₀⟩ : Nonempty (Spec (CommRingCat.of Ω)) := inferInstance
  have hsub : ∀ y : Spec (CommRingCat.of Ω), y = y₀ := fun y =>
    Subsingleton.elim (α := PrimeSpectrum Ω) y y₀
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (P.left y₀))
  have hp : ∀ y, P.left y ∈ U := fun y => hsub y ▸ hxU
  let q : (Ω →+* Ω) → (Spec (CommRingCat.of Ω) ⟶ X.left) := fun a =>
    Spec.map (CommRingCat.ofHom a) ≫ P.left
  have hq : ∀ a y, q a y ∈ U := fun a y => by
    simpa [q, Scheme.Hom.comp_apply] using hp _
  let φ : Γ(X.left, U) ⟶ CommRingCat.of Ω :=
    P.left.appLE U ⊤ (Coordinates2.top_le_preimage_of_range_subset _ _ hp) ≫ (Scheme.ΓSpecIso _).hom
  have hΦ : ∀ a : Ω →+* Ω,
      (q a).appLE U ⊤ (Coordinates2.top_le_preimage_of_range_subset _ _ (hq a)) ≫ (Scheme.ΓSpecIso _).hom =
      φ ≫ CommRingCat.ofHom a := fun a => by
    have e : ⊤ ≤ Spec.map (CommRingCat.ofHom a) ⁻¹ᵁ ⊤ := by simp
    have h1 := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom a)) P.left U ⊤ ⊤
      (Coordinates2.top_le_preimage_of_range_subset _ _ hp) e
    have h2 := Coordinates2.spec_map_app_top_comp_iso (CommRingCat.ofHom a) e
    rw [← h1, Category.assoc, h2]
    rfl
  have j : U ≤ X.hom ⁻¹ᵁ ⊤ := by simp
  have hk : X.hom.appLE ⊤ U j ≫ φ =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (algebraMap k Ω) := by
    have e : ⊤ ≤ Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ⁻¹ᵁ ⊤ := by simp
    have h1 := Scheme.Hom.appLE_comp_appLE P.left X.hom ⊤ U ⊤ j (Coordinates2.top_le_preimage_of_range_subset _ _ hp)
    have e' : ⊤ ≤ (P.left ≫ X.hom) ⁻¹ᵁ ⊤ := by simp
    have h3 := Coordinates2.app_le_congr_of_hom_eq (Over.w P) ⊤ ⊤ e' e
    simp only [φ]
    rw [← Category.assoc, h1, h3]
    exact Coordinates2.spec_map_app_top_comp_iso _ e
  obtain ⟨t, ht, huv⟩ :=
    Coordinates2.exists_finite_set_ext_of_finiteType (C := Ω) _ (hX.finiteType_appLE (isAffineOpen_top _) hU j)
  refine ⟨φ.hom '' t, ht.image _, fun σ τ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hl : q σ = q τ := congrArg CommaMorphism.left h
    have h4 := Coordinates2.app_le_congr_of_hom_eq hl U ⊤ (Coordinates2.top_le_preimage_of_range_subset _ _ (hq σ))
      (Coordinates2.top_le_preimage_of_range_subset _ _ (hq τ))
    rw [← cancel_mono (Scheme.ΓSpecIso _).hom, hΦ, hΦ] at h4
    rintro _ ⟨y, -, rfl⟩
    exact congrArg (fun w => w.hom y) h4
  · apply Over.OverMorphism.ext
    refine Coordinates2.hom_ext_of_affine_open_sections hU (q σ) (q τ) (Coordinates2.top_le_preimage_of_range_subset _ _ (hq σ))
      (Coordinates2.top_le_preimage_of_range_subset _ _ (hq τ)) ?_
    rw [← cancel_mono (Scheme.ΓSpecIso _).hom, hΦ, hΦ]
    ext1
    refine huv _ _ (fun c => ?_) (fun y hy => h _ ⟨y, hy, rfl⟩)
    have h5 := congrArg (fun w => w.hom c) hk
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h5 ⊢
    rw [h5]
    simp

end ArithmeticCore.AbelianHeights2.ArtinSchreier
