/- Reading edition
Pulling an étale map back along the coproduct of a finite affine open cover yields
reduced, quasi-compact schemes admitting an affine étale surjective refinement, with
étaleness and surjectivity of the composite projections.
-/

import Mathlib
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry

universe u

private theorem isReduced_of_open_cover {X : Scheme.{u}} {J : Type u} {V : J → Scheme.{u}}
    (m : (j : J) → V j ⟶ X) (hm : ∀ j, IsOpenImmersion (m j))
    (hV : ∀ j, AlgebraicGeometry.IsReduced (V j))
    (hcov : ∀ x : ↥X, ∃ (j : J) (y : ↥(V j)), (m j).base y = x) :
    AlgebraicGeometry.IsReduced X := by
  have : ∀ x : ↥X, _root_.IsReduced ↥(X.presheaf.stalk x) := by
    intro x
    obtain ⟨j, y, hy⟩ := hcov x
    have := hm j
    have := hV j
    subst hy
    exact isReduced_of_injective (CommRingCat.Hom.hom ((m j).stalkMap y))
      (asIso ((m j).stalkMap y)).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk X

private theorem exists_sigma_preimage {J : Type u} (f : J → Scheme.{u}) (x : ↥(∐ f)) :
    ∃ (j : J) (y : ↥(f j)), (Sigma.ι f j).base y = x := by
  refine ⟨((sigmaMk f).symm x).1, ((sigmaMk f).symm x).2, ?_⟩
  rw [← sigmaMk_mk]
  simp

private theorem quasiCompact_of_compactSpace2 {k : Type u} [Field k] {V : Scheme.{u}}
    [CompactSpace ↥V] (f : V ⟶ Spec (CommRingCat.of k)) : QuasiCompact f := by
  have : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  refine ⟨fun W hW hW' => ?_⟩
  rcases Set.eq_empty_or_nonempty W with rfl | ⟨z, hz⟩
  · simp
  · have hMulLe2 : W = Set.univ := Set.eq_univ_of_forall fun w => by
      rw [Subsingleton.elim w z]; exact hz
    rw [hMulLe2]
    simpa using isCompact_univ

private theorem quasiCompact_of_affine_finite_type {k : Type u} [Field k] {W' : Scheme.{u}}
    [IsAffine W'] (q : W' ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    {Z : Scheme.{u}} (g : W' ⟶ Z) : QuasiCompact g := by
  have hft : RingHom.FiniteType (q.appTop).hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)
      (Q := @RingHom.FiniteType) (f := q)).mp inferInstance
  let : Algebra ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := (q.appTop).hom.toAlgebra
  have : Algebra.FiniteType ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := hft
  have hk : IsNoetherianRing ↥(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) := by
    have e : ↥(CommRingCat.of k) ≃+* ↥Γ(Spec (CommRingCat.of k), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
    exact isNoetherianRing_of_surjective ↥(CommRingCat.of k) ↥Γ(Spec (CommRingCat.of k), ⊤)
      e.toRingHom e.surjective
  have : IsNoetherianRing ↥Γ(W', ⊤) :=
    Algebra.FiniteType.isNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤)
  have : TopologicalSpace.NoetherianSpace ↥(Spec Γ(W', ⊤)) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum ↥Γ(W', ⊤)))
  have e : ↥W' ≃ₜ ↥(Spec Γ(W', ⊤)) :=
    TopCat.homeoOfIso (Scheme.forgetToTop.mapIso W'.isoSpec)
  refine ⟨fun hasSectionGrowth hVo hVc => ?_⟩
  have he : IsCompact (e '' (⇑g ⁻¹' hasSectionGrowth)) := TopologicalSpace.NoetherianSpace.isCompact _
  rwa [Homeomorph.isCompact_image] at he

theorem isReduced_pullback_coproduct (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) [IsReduced W'] (g' : W' ⟶ Y) :
    IsReduced (pullback g' (openCoproductMap Y U)) := by
  refine isReduced_of_open_cover
    (fun i => pullback.fst (pullback.snd g' (openCoproductMap Y U))
      (Sigma.ι (fun j => (U j).toScheme) i)) (fun i => inferInstance) ?_ ?_
  · intro i
    have hOpenImmersion : IsOpenImmersion
        (Sigma.ι (fun j => (U j).toScheme) i ≫ openCoproductMap Y U) := by
      rw [sigma_iota_coproduct]
      infer_instance
    have : IsReduced
        (pullback g' (Sigma.ι (fun j => (U j).toScheme) i ≫ openCoproductMap Y U)) :=
      isReduced_of_isOpenImmersion
        (pullback.fst g' (Sigma.ι (fun j => (U j).toScheme) i ≫ openCoproductMap Y U))
    exact isReduced_of_isOpenImmersion
      (pullbackLeftPullbackSndIso g' (openCoproductMap Y U)
        (Sigma.ι (fun j => (U j).toScheme) i)).hom
  · intro x
    obtain ⟨i, y, hy⟩ :=
      exists_sigma_preimage (fun j => (U j).toScheme)
        ((pullback.snd g' (openCoproductMap Y U)).base x)
    obtain ⟨z, hLt, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback
        (f := pullback.snd g' (openCoproductMap Y U))
        (g := Sigma.ι (fun j => (U j).toScheme) i) x y hy.symm
    exact ⟨i, z, hLt⟩

theorem compactSpace_pullback_coproduct (Y : Scheme.{u}) {ι : Type u} [Finite ι]
    (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [QuasiCompact g'] :
    CompactSpace ↥(pullback g' (openCoproductMap Y U)) := by
  have : IsAffine (openCoproduct Y U) := is_affine_open_coproduct Y U hU
  have : CompactSpace ↥(openCoproduct Y U) := inferInstance
  have : QuasiCompact (pullback.snd g' (openCoproductMap Y U)) := inferInstance
  constructor
  have hcp := QuasiCompact.isCompact_preimage (f := pullback.snd g' (openCoproductMap Y U))
    Set.univ isOpen_univ isCompact_univ
  simpa using hcp

theorem exists_affine_etale_refinement {k : Type u} [Field k]
    (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p]
    {ι : Type u} [Finite ι] (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) [IsAffine W'] [IsReduced W'] (q : W' ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] [QuasiCompact q] (g' : W' ⟶ Y) [Etale g'] (_hg : g' ≫ p = q) :
    ∃ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of k))
      (r : V ⟶ pullback g' (openCoproductMap Y U)),
      IsAffine V ∧ IsReduced V ∧ LocallyOfFiniteType s ∧ QuasiCompact s ∧
        Etale r ∧ Surjective r ∧
        r ≫ pullback.fst g' (openCoproductMap Y U) ≫ q = s := by
  have : QuasiCompact g' := quasiCompact_of_affine_finite_type q g'
  have : IsReduced (pullback g' (openCoproductMap Y U)) :=
    isReduced_pullback_coproduct Y U W' g'
  have : CompactSpace ↥(pullback g' (openCoproductMap Y U)) :=
    compactSpace_pullback_coproduct Y U hU W' g'
  have : LocallyOfFiniteType (pullback.fst g' (openCoproductMap Y U)) := inferInstance
  have : LocallyOfFiniteType (pullback.fst g' (openCoproductMap Y U) ≫ q) := inferInstance
  have : QuasiCompact (pullback.fst g' (openCoproductMap Y U) ≫ q) :=
    quasiCompact_of_compactSpace2 _
  obtain ⟨V, s, r, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_reduced_affine_etale_cover (pullback g' (openCoproductMap Y U))
      (pullback.fst g' (openCoproductMap Y U) ≫ q)
  exact ⟨V, s, r, h1, h2, h3, h4, h5, h6, h7⟩

theorem etale_comp_pullback_fst (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (openCoproductMap Y U)) [Etale r] :
    Etale (r ≫ pullback.fst g' (openCoproductMap Y U)) := by
  have : Etale (pullback.fst g' (openCoproductMap Y U)) := inferInstance
  infer_instance

theorem etale_comp_pullback_snd (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Etale g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (openCoproductMap Y U)) [Etale r] :
    Etale (r ≫ pullback.snd g' (openCoproductMap Y U)) := by
  have : Etale (pullback.snd g' (openCoproductMap Y U)) := inferInstance
  infer_instance

theorem surjective_comp_pullback_fst (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (hU : iSup U = ⊤)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (openCoproductMap Y U)) [Surjective r] :
    Surjective (r ≫ pullback.fst g' (openCoproductMap Y U)) := by
  have := surjective_open_coproduct_map Y U hU
  have : Surjective (pullback.fst g' (openCoproductMap Y U)) := inferInstance
  infer_instance

theorem surjective_comp_pullback_snd (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Surjective g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (openCoproductMap Y U)) [Surjective r] :
    Surjective (r ≫ pullback.snd g' (openCoproductMap Y U)) := by
  have : Surjective (pullback.snd g' (openCoproductMap Y U)) := inferInstance
  infer_instance

theorem pullback_coproduct_condition (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (openCoproductMap Y U)) :
    r ≫ pullback.fst g' (openCoproductMap Y U) ≫ g' =
      r ≫ pullback.snd g' (openCoproductMap Y U) ≫ openCoproductMap Y U := by
  rw [pullback.condition]

end SchemeGeometry
