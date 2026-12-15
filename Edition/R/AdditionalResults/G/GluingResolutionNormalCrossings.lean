/- Reading edition
Identifies the inverse image of the nonsmooth locus and its vanishing ideal on each local
sequence, then glues the local parameter product descriptions.
-/

import Mathlib
import R.AdditionalResults.L.LocalCoversOfBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

namespace LocalSequenceCover

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSequence2 X}

private theorem support_vanishing_ideal {Y : Scheme.{u}} (Z : Closeds ↥Y) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := rfl

private theorem vanishing_ideal_comap_open_immersion {Y T : Scheme.{u}} (g : T ⟶ Y)
    [IsOpenImmersion g] (Z : Closeds ↥Y) (W : Closeds ↥T)
    (hW : (W : Set ↥T) = g.base ⁻¹' (Z : Set ↥Y)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap g
      = Scheme.IdealSheafData.vanishingIdeal W := by
  have hMemRadical : ((Scheme.IdealSheafData.vanishingIdeal Z).comap g).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap g := by
    refine Scheme.IdealSheafData.ext (funext fun U => ?_)
    rw [Scheme.IdealSheafData.radical_ideal,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact ((PrimeSpectrum.isRadical_vanishingIdeal _).comap _).radical
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap g).support = W := by
    rw [Scheme.IdealSheafData.support_comap, support_vanishing_ideal]
    exact TopologicalSpace.Closeds.ext hW.symm
  rw [← hsupp, Scheme.IdealSheafData.vanishingIdeal_support, hMemRadical]

private theorem parameters_map_ring_equiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : isRegularSystemOfParameters R n x) :
    isRegularSystemOfParameters S n (fun i => e (x i)) := by
  unfold isRegularSystemOfParameters at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · have hmax : Ideal.comap (e : R →+* S) (IsLocalRing.maximalIdeal S)
        = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective (e : R →+* S) e.surjective)
    have hm : Ideal.map (e : R →+* S) (IsLocalRing.maximalIdeal R)
        = IsLocalRing.maximalIdeal S := by
      rw [← hmax]
      exact Ideal.map_comap_of_surjective (e : R →+* S) e.surjective _
    have hCompat : Ideal.span (Set.range fun i => e (x i))
        = Ideal.map (e : R →+* S) (Ideal.span (Set.range x)) := by
      rw [Ideal.map_span]
      congr 1
      ext b
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨x i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    rw [hCompat, h1, hm]
  · rw [h2]
    exact ringKrullDim_eq_of_ringEquiv e

private theorem parameters_of_ring_equiv_apply_eq {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R) (y : Fin n → S)
    (hxy : ∀ i, e (x i) = y i) (h : isRegularSystemOfParameters R n x) :
    isRegularSystemOfParameters S n y := by
  have hy : y = fun i => e (x i) := (funext fun i => hxy i).symm
  subst hy
  exact parameters_map_ring_equiv e n x h

private theorem surjective_ring_iso_inv {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective (CommRingCat.Hom.hom e.inv) := by
  intro a
  refine ⟨(CommRingCat.Hom.hom e.hom) a, ?_⟩
  simp

private theorem presheaf_map_eq_to_hom_comp_germ {T : Scheme.{u}} {U V : T.Opens}
    (h : Opposite.op U = Opposite.op V) (z : ↥T) (hz : z ∈ U) (hz' : z ∈ V) :
    T.presheaf.map (eqToHom h) ≫ T.presheaf.germ V z hz' = T.presheaf.germ U z hz := by
  have h' : U = V := congrArg Opposite.unop h
  subst h'
  simp

private theorem app_iso_inv_comp_germ_stalk_map {Y T : Scheme.{u}} (g : T ⟶ Y) [IsOpenImmersion g]
    (U : T.Opens) (z : ↥T) (hz : z ∈ U) (hImageMem24 : g.base z ∈ (g ''ᵁ U : Y.Opens)) :
    (Scheme.Hom.appIso g U).inv ≫ Y.presheaf.germ (g ''ᵁ U) (g.base z) hImageMem24 ≫
        Scheme.Hom.stalkMap g z = T.presheaf.germ U z hz := by
  have h1 : Y.presheaf.germ (g ''ᵁ U) (g.base z) hImageMem24 ≫ Scheme.Hom.stalkMap g z
      = Scheme.Hom.app g (g ''ᵁ U) ≫ T.presheaf.germ (g ⁻¹ᵁ (g ''ᵁ U)) z hImageMem24 :=
    Scheme.Hom.germ_stalkMap g (g ''ᵁ U) z hImageMem24
  rw [h1, ← Category.assoc]
  simp
  exact presheaf_map_eq_to_hom_comp_germ _ z hz hImageMem24

private theorem stalk_map_germ_app_iso_inv_apply {Y T : Scheme.{u}} (g : T ⟶ Y) [IsOpenImmersion g]
    (U : T.Opens) (z : ↥T) (hz : z ∈ U) (hImageMem24 : g.base z ∈ (g ''ᵁ U : Y.Opens))
    (a : Γ(T, U)) :
    (ConcreteCategory.hom (Scheme.Hom.stalkMap g z))
        ((ConcreteCategory.hom (Y.presheaf.germ (g ''ᵁ U) (g.base z) hImageMem24))
          ((ConcreteCategory.hom (Scheme.Hom.appIso g U).inv) a))
      = (ConcreteCategory.hom (T.presheaf.germ U z hz)) a := by
  have h := congrArg (fun m : Γ(T, U) ⟶ T.presheaf.stalk z => (ConcreteCategory.hom m) a)
    (app_iso_inv_comp_germ_stalk_map g U z hz hImageMem24)
  simpa only [CommRingCat.comp_apply] using h

theorem top_map_preimage_nonsmooth_preimage (d : LocalSequenceCover k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.topMap i).base ⁻¹'
        (s.finalMap.base ⁻¹' ((nonSmoothLocus f : Closeds ↥X) : Set ↥X))
      = (d.seq i).finalMap.base ⁻¹'
        ((nonSmoothLocus (d.cover.f i ≫ f) : Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have hcomp := d.topMap_comm i
  have hsAux7 := d.preimage_nonSmoothLocus i
  ext x
  simp only [Set.mem_preimage]
  have hx : s.finalMap.base ((d.topMap i).base x)
      = (d.cover.f i).base ((d.seq i).finalMap.base x) := by
    have h := congrArg (fun g : (d.seq i).top ⟶ X => g.base x) hcomp
    simpa using h
  rw [hx, ← Set.mem_preimage, hsAux7]

theorem top_map_comap_nonsmooth_ideal (d : LocalSequenceCover k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (preimageVanishingIdeal s.finalMap (nonSmoothLocus f)).comap (d.topMap i)
      = preimageVanishingIdeal (d.seq i).finalMap (nonSmoothLocus (d.cover.f i ≫ f)) := by
  have h1 := d.top_map_preimage_nonsmooth_preimage i
  unfold preimageVanishingIdeal
  exact vanishing_ideal_comap_open_immersion (d.topMap i) _ _ h1.symm

private theorem parameter_product_of_open_neighbors {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (H : ∀ y : ↥Y, ∃ (T : Scheme.{u}) (g : T ⟶ Y) (_ : IsOpenImmersion g) (z : ↥T),
      g.base z = y ∧ hasSimpleNormalCrossings (I.comap g)) : hasSimpleNormalCrossings I := by
  intro y
  obtain ⟨T, g, hg, z, hzy, hData11⟩ := H y
  subst hzy
  have := hg
  obtain ⟨hreg, U, hzMem, n, F, J, growthLabelVertex, auxiliaryBlockCompatibility⟩ := hData11 z
  have : IsRegularLocalRing ↑(T.presheaf.stalk z) := hreg
  obtain ⟨E, hE⟩ : ∃ E : (↑(Y.presheaf.stalk (g.base z)) : Type u) ≃+* ↑(T.presheaf.stalk z),
      ∀ x, E x = (ConcreteCategory.hom (Scheme.Hom.stalkMap g z)) x :=
    ⟨(asIso (Scheme.Hom.stalkMap g z)).commRingCatIsoToRingEquiv, fun _ => rfl⟩
  have hImageMem24 : g.base z ∈ (g ''ᵁ (U : T.Opens) : Y.Opens) := ⟨z, hzMem, rfl⟩
  have hAffineOpen : IsAffineOpen (g ''ᵁ (U : T.Opens)) :=
    (U.2 : IsAffineOpen (U : T.Opens)).image_of_isOpenImmersion g
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) :=
    surjective_ring_iso_inv (Scheme.Hom.appIso g (U : T.Opens))
  refine ⟨IsRegularLocalRing.of_ringEquiv E.symm,
    ⟨g ''ᵁ (U : T.Opens), hAffineOpen⟩, hImageMem24, n,
    fun i => (ConcreteCategory.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) (F i), J, ?_, ?_⟩
  · refine parameters_of_ring_equiv_apply_eq E.symm n _ _ ?_ growthLabelVertex
    intro i
    have hGerm3 := stalk_map_germ_app_iso_inv_apply g (U : T.Opens) z hzMem hImageMem24 (F i)
    rw [← hE] at hGerm3
    rw [← hGerm3, E.symm_apply_apply]
  · have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I g U
    rw [auxiliaryBlockCompatibility] at h1
    have h2 : Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
        (Ideal.span {∏ i ∈ J, F i})
        = Ideal.span {∏ i ∈ J,
            (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) (F i)} := by
      rw [Ideal.map_span, Set.image_singleton, map_prod]
    have h3 : Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
        (Ideal.comap (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
          (I.ideal ⟨g ''ᵁ (U : T.Opens), hAffineOpen⟩))
        = I.ideal ⟨g ''ᵁ (U : T.Opens), hAffineOpen⟩ :=
      Ideal.map_comap_of_surjective _ hsurj _
    exact (h3.symm.trans
      (congrArg (Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv))
        h1.symm)).trans h2

theorem normal_crossings_nonsmooth_preimage (d : LocalSequenceCover k f s) [LocallyOfFinitePresentation f] :
    hasSimpleNormalCrossings (preimageVanishingIdeal s.finalMap (nonSmoothLocus f)) := by
  refine parameter_product_of_open_neighbors _ ?_
  intro y
  obtain ⟨i, z, hz⟩ := d.exists_topMap_preimage y
  refine ⟨(d.seq i).top, d.topMap i, inferInstance, z, hz, ?_⟩
  rw [d.top_map_comap_nonsmooth_ideal i]
  exact (d.hCoverSpec2 i).2.2.2.2.2

end LocalSequenceCover

end SchemeGeometry
