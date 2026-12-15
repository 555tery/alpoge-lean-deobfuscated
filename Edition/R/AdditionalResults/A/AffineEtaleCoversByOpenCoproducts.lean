/- Reading edition
Constructs a reduced affine étale cover of a reduced finite type scheme over a field using
a finite coproduct of affine opens.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry

universe u

noncomputable abbrev openCoproduct (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) : Scheme.{u} :=
  ∐ fun i => (U i).toScheme

noncomputable abbrev openCoproductMap (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    openCoproduct Y U ⟶ Y :=
  Sigma.desc fun i => (U i).ι

theorem sigma_iota_coproduct (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) (i : ι) :
    Sigma.ι (fun i => (U i).toScheme) i ≫ openCoproductMap Y U = (U i).ι := by
  simp

theorem sigma_iota_coproduct_assoc2 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) (i : ι)
    {Z : Scheme.{u}} (h : Y ⟶ Z) :
    Sigma.ι (fun i => (U i).toScheme) i ≫ openCoproductMap Y U ≫ h = (U i).ι ≫ h := by
  simp

theorem is_affine_open_coproduct (Y : Scheme.{u}) {ι : Type u} [Finite ι] (U : ι → Y.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) : IsAffine (openCoproduct Y U) := by
  have : ∀ i, IsAffine (U i).toScheme := fun i => hU i
  exact inferInstanceAs (IsAffine (∐ fun i => (U i).toScheme))

private theorem is_reduced_of_ring_equiv
    {A B : Type u} [CommRing A] [CommRing B] [_root_.IsReduced B] (e : A ≃+* B) :
    _root_.IsReduced A :=
  ⟨fun _ hx => e.injective (((hx.map e).eq_zero).trans (map_zero e).symm)⟩

private theorem is_reduced_of_stalks (X : Scheme.{u})
    (h : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x)) : IsReduced X := by
  have := h
  exact isReduced_of_isReduced_stalk X

theorem is_reduced_open_coproduct (Y : Scheme.{u}) [IsReduced Y] {ι : Type u} (U : ι → Y.Opens) :
    IsReduced (openCoproduct Y U) := by
  refine is_reduced_of_stalks _ ?_
  intro x
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun i => (U i).toScheme).surjective x
  have hx' : (Sigma.ι (fun i => (U i).toScheme) i).base y = x := by simpa using hx
  subst hx'
  exact is_reduced_of_ring_equiv
    (((asIso ((Sigma.ι (fun i => (U i).toScheme) i).stalkMap y)).commRingCatIsoToRingEquiv).trans
      ((asIso (((U i).ι).stalkMap y)).commRingCatIsoToRingEquiv.symm))

instance instIsReducedOpenCoproduct (Y : Scheme.{u}) [IsReduced Y] {ι : Type u} (U : ι → Y.Opens) :
    IsReduced (openCoproduct Y U) :=
  is_reduced_open_coproduct Y U

theorem etale_zariski_local_at_source : IsZariskiLocalAtSource (@Etale.{u}) := by
  have hProp15 : HasRingHomProperty (@Etale.{u}) RingHom.Etale := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Etale.{u}) _ hProp15

theorem etale_sigma_desc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Etale (f i)) : Etale (Sigma.desc f) := by
  have hloc : IsZariskiLocalAtSource (@Etale.{u}) := etale_zariski_local_at_source
  exact IsZariskiLocalAtSource.sigmaDesc hf

theorem etale_open_coproduct_map (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    Etale (openCoproductMap Y U) := by
  have hloc : IsZariskiLocalAtSource (@Etale.{u}) := etale_zariski_local_at_source
  exact IsZariskiLocalAtSource.sigmaDesc fun i => inferInstance

instance instEtaleOpenCoproductMap (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    Etale (openCoproductMap Y U) :=
  etale_open_coproduct_map Y U

theorem locally_finite_type_open_coproduct_map (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    LocallyOfFiniteType (openCoproductMap Y U) := by
  have : Etale (openCoproductMap Y U) := etale_open_coproduct_map Y U
  infer_instance

instance instLocallyFiniteTypeOpenCoproductMap (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    LocallyOfFiniteType (openCoproductMap Y U) :=
  locally_finite_type_open_coproduct_map Y U

theorem surjective_open_coproduct_map (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (hU : iSup U = ⊤) : Surjective (openCoproductMap Y U) := by
  constructor
  intro y
  have hy : y ∈ iSup U := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  refine ⟨(Sigma.ι (fun i => (U i).toScheme) i).base (⟨y, hi⟩ : ↥((U i).toScheme)), ?_⟩
  exact congrArg (fun f : (U i).toScheme ⟶ Y => f.base (⟨y, hi⟩ : ↥((U i).toScheme)))
    (sigma_iota_coproduct Y U i)

private theorem exists_affine_open_mem2 (Y : Scheme.{u}) (x : Y) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ x ∈ U := by
  refine ⟨(Y.affineOpenCover.3 (Y.affineOpenCover.4 x)).opensRange,
    isAffineOpen_opensRange _, ?_⟩
  exact Y.affineOpenCover.5 x

theorem exists_finite_affine_open_cover (Y : Scheme.{u}) [CompactSpace Y] :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → Y.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ iSup U = ⊤ := by
  classical
  choose V hV hxV using exists_affine_open_mem2 Y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Y => (V x : Set Y))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  refine ⟨{ x : Y // x ∈ t }, inferInstance, fun i => V i.1, fun i => hV i.1, ?_⟩
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

private theorem subsingleton_spec_field (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem exists_reduced_affine_etale_cover {k : Type u} [Field k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsReduced Y] :
    ∃ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k)) (g : W ⟶ Y),
      IsAffine W ∧ IsReduced W ∧ LocallyOfFiniteType q ∧ QuasiCompact q ∧
        Etale g ∧ Surjective g ∧ g ≫ p = q := by
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := subsingleton_spec_field k
  have hcs : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have hConstMulLe : CompactSpace ↥Y := by
    constructor
    have h := (‹QuasiCompact p›).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    rwa [Set.preimage_univ] at h
  obtain ⟨ι, hι, U, hAffine2, hCover16⟩ := exists_finite_affine_open_cover Y
  have : Finite ι := hι
  have hW : IsAffine (openCoproduct Y U) := is_affine_open_coproduct Y U hAffine2
  have : CompactSpace ↥(openCoproduct Y U) := inferInstance
  refine ⟨openCoproduct Y U, openCoproductMap Y U ≫ p, openCoproductMap Y U, hW,
    is_reduced_open_coproduct Y U, ?_, ?_, etale_open_coproduct_map Y U,
    surjective_open_coproduct_map Y U hCover16, rfl⟩
  · infer_instance
  · exact quasi_compact_of_compact_subsingleton _

theorem smooth_zariski_local_at_source2 : IsZariskiLocalAtSource (@Smooth.{u}) := by
  have hProp15 : HasRingHomProperty (@Smooth.{u}) RingHom.Smooth := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Smooth.{u}) _ hProp15

instance instSmoothZariskiLocalAtSource : IsZariskiLocalAtSource (@Smooth.{u}) :=
  smooth_zariski_local_at_source2

theorem smooth_sigma_desc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Smooth (f i)) : Smooth (Sigma.desc f) :=
  IsZariskiLocalAtSource.sigmaDesc hf

end SchemeGeometry
