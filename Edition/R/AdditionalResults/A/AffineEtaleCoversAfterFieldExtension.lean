/- Reading edition
Constructs a reduced affine surjective étale cover of a reduced finite type scheme whose
base change remains reduced, affine and surjective étale when the extended scheme is
reduced.
-/

import Mathlib
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry

noncomputable section

variable {k : Type u} [Field k] {X W : Scheme.{u}}

private theorem base_change_map_compatibility (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    (baseChangeProjection (c ≫ f) K ≫ c) ≫ f = baseChangeStructureMap (c ≫ f) K ≫ fieldExtensionMap k K := by
  rw [Category.assoc]
  exact pullback.condition

def baseChangeMap2 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    baseChange2 (c ≫ f) K ⟶ baseChange2 f K :=
  pullback.lift (baseChangeProjection (c ≫ f) K ≫ c) (baseChangeStructureMap (c ≫ f) K)
    (base_change_map_compatibility f c K)

@[simp]
theorem base_change_map_fst (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    baseChangeMap2 f c K ≫ baseChangeProjection f K = baseChangeProjection (c ≫ f) K ≫ c :=
  pullback.lift_fst _ _ _

@[simp]
theorem base_change_map_snd (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    baseChangeMap2 f c K ≫ baseChangeStructureMap f K = baseChangeStructureMap (c ≫ f) K :=
  pullback.lift_snd _ _ _

private theorem property_of_pullback_square {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {A B C' D : Scheme.{u}} {h : A ⟶ B} {v : A ⟶ C'} {v' : B ⟶ D}
    {b : C' ⟶ D} (sq : IsPullback h v v' b) (hb : P b) : P h :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip hb

private theorem base_change_map_is_pullback (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    IsPullback (baseChangeMap2 f c K) (baseChangeProjection (c ≫ f) K) (baseChangeProjection f K) c := by
  have h1 : IsPullback (baseChangeStructureMap (c ≫ f) K) (baseChangeProjection (c ≫ f) K)
      (fieldExtensionMap k K) (c ≫ f) := (IsPullback.of_hasPullback (c ≫ f) (fieldExtensionMap k K)).flip
  have h2 : IsPullback (baseChangeStructureMap f K) (baseChangeProjection f K) (fieldExtensionMap k K) f :=
    (IsPullback.of_hasPullback f (fieldExtensionMap k K)).flip
  refine IsPullback.of_right ?_ (base_change_map_fst f c K) h2
  rw [base_change_map_snd]
  exact h1

theorem etale_base_change_map (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (baseChangeMap2 f c K) :=
  property_of_pullback_square (P := @Etale) (base_change_map_is_pullback f c K) ‹Etale c›

instance instEtaleBaseChangeMap (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (baseChangeMap2 f c K) :=
  etale_base_change_map f c K

theorem surjective_base_change_map (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (baseChangeMap2 f c K) :=
  property_of_pullback_square (P := @Surjective) (base_change_map_is_pullback f c K) ‹Surjective c›

instance instSurjectiveBaseChangeMap (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (baseChangeMap2 f c K) :=
  surjective_base_change_map f c K

theorem is_affine_base_change (p : W ⟶ Spec (CommRingCat.of k)) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (baseChange2 p K) := by
  have : IsAffineHom (baseChangeProjection p K) :=
    property_of_pullback_square (P := @IsAffineHom) (IsPullback.of_hasPullback p (fieldExtensionMap k K))
      inferInstance
  exact isAffine_of_isAffineHom (f := baseChangeProjection p K)

theorem is_affine_base_change_comp (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (baseChange2 (c ≫ f) K) :=
  is_affine_base_change (c ≫ f) K

private theorem is_reduced_of_reduced_stalks (Y : Scheme.{u})
    (h : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y)) : IsReduced Y := by
  have : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y) := h
  exact isReduced_of_isReduced_stalk Y

private theorem reduced_stalk_of_open_immersion {A B : Scheme.{u}} (w : A ⟶ B)
    [IsOpenImmersion w] [IsReduced B] (a : ↥A) : _root_.IsReduced (A.presheaf.stalk a) :=
  isReduced_of_injective (CategoryTheory.inv (w.stalkMap a)).hom
    (ConcreteCategory.bijective_of_isIso (CategoryTheory.inv (w.stalkMap a))).1

private theorem is_reduced_of_open_cover_stalks {Y : Scheme.{u}} {ι : Type u} {Z : ι → Scheme.{u}}
    (j : ∀ i, Z i ⟶ Y) (hj : ∀ i, IsOpenImmersion (j i))
    (hDataZ : ∀ (i : ι) (z : ↥(Z i)), _root_.IsReduced ((Z i).presheaf.stalk z))
    (hcov : ∀ y : ↥Y, ∃ (i : ι) (z : ↥(Z i)), (j i).base z = y) : IsReduced Y := by
  refine is_reduced_of_reduced_stalks Y ?_
  intro y
  obtain ⟨i, z, rfl⟩ := hcov y
  have := hj i
  have := hDataZ i z
  exact isReduced_of_injective ((j i).stalkMap z).hom
    (ConcreteCategory.bijective_of_isIso ((j i).stalkMap z)).1

private theorem exists_sigma_inclusion_preimage2 {ι : Type u} (Z : ι → Scheme.{u}) (x : ↥(∐ Z)) :
    ∃ (i : ι) (y : ↥(Z i)), (Sigma.ι Z i).base y = x := by
  obtain ⟨y, hy⟩ := (sigmaOpenCover Z).covers x
  exact ⟨_, y, hy⟩

private theorem exists_pullback_point_over_snd {A B C' : Scheme.{u}} (g1 : A ⟶ C') (g2 : B ⟶ C')
    (a : ↥A) (b : ↥B) (h : g1.base a = g2.base b) :
    ∃ z : ↥(pullback g1 g2), (pullback.snd g1 g2).base z = b := by
  obtain ⟨z, _, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := g1) (g := g2) a b h
  exact ⟨z, hz2⟩

theorem reduced_base_change_open_coproduct (f : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] [IsReduced (baseChange2 f K)]
    {ι : Type u} (U : ι → X.Opens) :
    IsReduced (baseChange2 (openCoproductMap X U ≫ f) K) := by
  have hsq : ∀ i : ι, IsPullback
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
          (baseChangeProjection (openCoproductMap X U ≫ f) K) ≫
        baseChangeMap2 f (openCoproductMap X U) K)
      (pullback.fst (Sigma.ι (fun i => (U i).toScheme) i)
        (baseChangeProjection (openCoproductMap X U ≫ f) K))
      (baseChangeProjection f K) ((U i).ι) := by
    intro i
    have h := IsPullback.paste_horiz
      (IsPullback.of_hasPullback (Sigma.ι (fun i => (U i).toScheme) i)
        (baseChangeProjection (openCoproductMap X U ≫ f) K)).flip
      (base_change_map_is_pullback f (openCoproductMap X U) K)
    rwa [sigma_iota_coproduct X U i] at h
  refine is_reduced_of_open_cover_stalks
    (Z := fun i => pullback (Sigma.ι (fun i => (U i).toScheme) i)
      (baseChangeProjection (openCoproductMap X U ≫ f) K))
    (fun i => pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
      (baseChangeProjection (openCoproductMap X U ≫ f) K))
    (fun i => inferInstance) (fun i z => ?_) ?_
  · have : IsOpenImmersion (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (baseChangeProjection (openCoproductMap X U ≫ f) K) ≫
        baseChangeMap2 f (openCoproductMap X U) K) :=
      property_of_pullback_square (P := @IsOpenImmersion) (hsq i) inferInstance
    exact reduced_stalk_of_open_immersion
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (baseChangeProjection (openCoproductMap X U ≫ f) K) ≫
        baseChangeMap2 f (openCoproductMap X U) K) z
  · intro p
    obtain ⟨i, y, hy⟩ := exists_sigma_inclusion_preimage2 (fun i => (U i).toScheme)
      ((baseChangeProjection (openCoproductMap X U ≫ f) K).base p)
    obtain ⟨z, hz⟩ := exists_pullback_point_over_snd (Sigma.ι (fun i => (U i).toScheme) i)
      (baseChangeProjection (openCoproductMap X U ≫ f) K) y p hy
    exact ⟨i, z, hz⟩

theorem exists_affine_etale_cover_base_change (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X]
    (K : Type u) [Field K] [Algebra k K] [IsReduced (baseChange2 f K)] :
    ∃ (W : Scheme.{u}) (c : W ⟶ X) (g : baseChange2 (c ≫ f) K ⟶ baseChange2 f K),
      IsAffine W ∧ IsReduced W ∧ LocallyOfFiniteType (c ≫ f) ∧ QuasiCompact (c ≫ f) ∧
        Etale c ∧ Surjective c ∧
        IsAffine (baseChange2 (c ≫ f) K) ∧ IsReduced (baseChange2 (c ≫ f) K) ∧
        LocallyOfFiniteType (baseChangeStructureMap (c ≫ f) K) ∧
        QuasiCompact (baseChangeStructureMap (c ≫ f) K) ∧
        Etale g ∧ Surjective g ∧
        g ≫ baseChangeStructureMap f K = baseChangeStructureMap (c ≫ f) K ∧
        g ≫ baseChangeProjection f K = baseChangeProjection (c ≫ f) K ≫ c := by
  have : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace (f := f)
  obtain ⟨ι, hι, U, hAffine2, hCoverTop⟩ := exists_finite_affine_open_cover X
  have := hι
  have hAffine : IsAffine (openCoproduct X U) := is_affine_open_coproduct X U hAffine2
  have hsurj : Surjective (openCoproductMap X U) := surjective_open_coproduct_map X U hCoverTop
  have hqc : QuasiCompact (openCoproductMap X U ≫ f) := inferInstance
  have hBaseChangeAffine : IsAffine (baseChange2 (openCoproductMap X U ≫ f) K) :=
    is_affine_base_change_comp f (openCoproductMap X U) K
  refine ⟨openCoproduct X U, openCoproductMap X U, baseChangeMap2 f (openCoproductMap X U) K,
    hAffine, inferInstance, inferInstance, hqc, inferInstance, hsurj, hBaseChangeAffine,
    reduced_base_change_open_coproduct f K U, ?_, ?_, inferInstance, inferInstance,
    base_change_map_snd f (openCoproductMap X U) K,
    base_change_map_fst f (openCoproductMap X U) K⟩
  · exact property_of_pullback_square (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback (openCoproductMap X U ≫ f) (fieldExtensionMap k K)).flip inferInstance
  · exact property_of_pullback_square (P := @QuasiCompact)
      (IsPullback.of_hasPullback (openCoproductMap X U ≫ f) (fieldExtensionMap k K)).flip inferInstance

end

end SchemeGeometry
