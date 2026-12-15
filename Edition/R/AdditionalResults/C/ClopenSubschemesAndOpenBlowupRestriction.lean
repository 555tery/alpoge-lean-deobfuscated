/- Reading edition
Constructs ideals for clopen parts of closed subschemes, proves selected unions of
irreducible components are clopen under smoothness and local Noetherianity, and
establishes open base change for blowups.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothSchemeStalksAndComponents
import R.AdditionalResults.C.ClopenSchemeCoproductDecomposition
import R.AdditionalResults.O.OpenImmersionSectionBijection
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def subschemeOpenIdeal {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens) :
    X.IdealSheafData :=
  (Scheme.Opens.ι W ≫ Z.subschemeι).ker

theorem subscheme_open_ideal_eq_ker {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens) :
    subschemeOpenIdeal Z W = (Scheme.Opens.ι W ≫ Z.subschemeι).ker := rfl

theorem subscheme_open_support_eq_image {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens)
    (hW : IsClosed (W : Set Z.subscheme)) :
    ((subschemeOpenIdeal Z W).support : Set X) = ⇑Z.subschemeι.base '' (W : Set Z.subscheme) := by
  have hInclusionInducing : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have hInclusionRange : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have hInclusionQuasiCompact : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun U _ hUc => ?_⟩
    refine hInclusionInducing.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, hInclusionRange]
    exact hUc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have hclosed : IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
    Z.subschemeι.isClosedEmbedding.isClosedMap _ hW
  have hcomp : ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base
      = ⇑Z.subschemeι.base ∘ ⇑(Scheme.Opens.ι W).base := rfl
  have hrange : Set.range ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base
      = ⇑Z.subschemeι.base '' (W : Set Z.subscheme) := by
    rw [hcomp, Set.range_comp, hInclusionRange]
  rw [subscheme_open_ideal_eq_ker, Scheme.Hom.support_ker]
  show closure (Set.range ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base)
      = ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  rw [hrange]
  exact hclosed.closure_eq

private theorem exists_clopen_subscheme_iso {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) :
    ∃ e : W.toScheme ⟶ (subschemeOpenIdeal Z W).subscheme, IsIso e ∧
      e ≫ (subschemeOpenIdeal Z W).subschemeι = Scheme.Opens.ι W ≫ Z.subschemeι := by
  have : IsClosedImmersion (Scheme.Opens.ι W) := W.isClosedImmersion_of_closed hW
  have : IsClosedImmersion (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have hKer : (Scheme.Opens.ι W ≫ Z.subschemeι).ker = (subschemeOpenIdeal Z W).subschemeι.ker :=
    (Scheme.IdealSheafData.ker_subschemeι (subschemeOpenIdeal Z W)).symm
  refine ⟨IsClosedImmersion.lift (subschemeOpenIdeal Z W).subschemeι
      (Scheme.Opens.ι W ≫ Z.subschemeι) (le_of_eq hKer.symm), ?_,
    IsClosedImmersion.lift_fac _ _ _⟩
  exact IsClosedImmersion.isIso_of_ker_eq (Scheme.Opens.ι W ≫ Z.subschemeι)
    (subschemeOpenIdeal Z W).subschemeι _ (IsClosedImmersion.lift_fac _ _ _) hKer

theorem smooth_clopen_subscheme {X S : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (g : X ⟶ S)
    [Smooth (Z.subschemeι ≫ g)] :
    Smooth ((subschemeOpenIdeal Z W).subschemeι ≫ g) := by
  obtain ⟨e, he, hfac⟩ := exists_clopen_subscheme_iso Z W hW
  have := he
  have hOff2 : Smooth (Scheme.Opens.ι W ≫ Z.subschemeι ≫ g) := inferInstance
  have hProdFact : inv e ≫ Scheme.Opens.ι W ≫ Z.subschemeι ≫ g
      = (subschemeOpenIdeal Z W).subschemeι ≫ g := by
    rw [← Category.assoc (Scheme.Opens.ι W) Z.subschemeι g, ← hfac, Category.assoc,
      IsIso.inv_hom_id_assoc]
  have key : Smooth (inv e ≫ Scheme.Opens.ι W ≫ Z.subschemeι ≫ g) := inferInstance
  rwa [hProdFact] at key

private theorem comap_eq_pullback_fst_ker {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    I.comap f = (Limits.pullback.fst f I.subschemeι).ker := rfl

private theorem comap_opens_iota_ker {T : Scheme.{u}} (K : T.IdealSheafData)
    (V : T.Opens) : K.comap (Scheme.Opens.ι V) = (K.subschemeι ∣_ V).ker := by
  have h := isPullback_morphismRestrict K.subschemeι V
  have hfac : h.isoPullback.hom ≫ Limits.pullback.fst (Scheme.Opens.ι V) K.subschemeι
      = K.subschemeι ∣_ V := h.isoPullback_hom_fst
  rw [comap_eq_pullback_fst_ker, ← hfac, Scheme.Hom.ker_comp_of_isIso]

private theorem open_image_preimage_of_le {Y : Scheme.{u}} (V O : Y.Opens) (h : O ≤ V) :
    Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ O) = O := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  refine inf_eq_right.mpr ?_
  intro x hx
  show x ∈ Set.range ⇑(Scheme.Opens.ι V).base
  rw [Scheme.Opens.range_ι]
  exact h hx

private theorem open_inclusion_app_injective_of_le {Y : Scheme.{u}} (V O : Y.Opens) (h : O ≤ V) :
    Function.Injective (CommRingCat.Hom.hom ((Scheme.Opens.ι V).app O)) := by
  have hb := AlgebraicGeometry.IsOpenImmersion.appLE_bijective_of_image_eq (Scheme.Opens.ι V) O
    (Scheme.Opens.ι V ⁻¹ᵁ O) le_rfl (open_image_preimage_of_le V O h)
  rw [Scheme.Hom.app_eq_appLE]
  exact hb.1

private theorem restrict_app_ker_eq_map {Y T : Scheme.{u}} (m : Y ⟶ T) (V : T.Opens)
    (P : V.toScheme.affineOpens)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) :
    RingHom.ker (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
      = Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V)
            (Scheme.Opens.ι V ''ᵁ P.1) P.1 e))
          (RingHom.ker (CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1)))) := by
  have hpre : Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι V).preimage_image_eq P.1
  have hStepTwoRes : ((m ∣_ V) ⁻¹ᵁ P.1)
      = Scheme.Opens.ι (m ⁻¹ᵁ V) ⁻¹ᵁ (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) := by
    rw [← Scheme.Hom.comp_preimage, ← morphismRestrict_ι, Scheme.Hom.comp_preimage, hpre]
  have hImageLe2 : (Scheme.Opens.ι V ''ᵁ P.1) ≤ V := Scheme.Opens.ι_image_le ..
  have hle : m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) ≤ m ⁻¹ᵁ V := fun x hx => hImageLe2 hx
  have hImageEq25 : Scheme.Opens.ι (m ⁻¹ᵁ V) ''ᵁ ((m ∣_ V) ⁻¹ᵁ P.1)
      = m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) := by
    rw [hStepTwoRes]
    exact open_image_preimage_of_le (m ⁻¹ᵁ V) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) hle
  have hbij := AlgebraicGeometry.IsOpenImmersion.appLE_bijective_of_image_eq (Scheme.Opens.ι V)
    (Scheme.Opens.ι V ''ᵁ P.1) P.1 e rfl
  have hinj := (AlgebraicGeometry.IsOpenImmersion.appLE_bijective_of_image_eq
    (Scheme.Opens.ι (m ⁻¹ᵁ V)) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1))
    ((m ∣_ V) ⁻¹ᵁ P.1) hStepTwoRes.le hImageEq25).1
  have hsq : Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e ≫
        (m ∣_ V).app P.1
      = m.app (Scheme.Opens.ι V ''ᵁ P.1) ≫
        Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) hStepTwoRes.le := by
    rw [Scheme.Hom.app_eq_appLE (m ∣_ V), Scheme.Hom.app_eq_appLE m,
      Scheme.Hom.appLE_comp_appLE (m ∣_ V) (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1
        ((m ∣_ V) ⁻¹ᵁ P.1) e le_rfl,
      Scheme.Hom.appLE_comp_appLE (Scheme.Opens.ι (m ⁻¹ᵁ V)) m (Scheme.Opens.ι V ''ᵁ P.1)
        (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) le_rfl hStepTwoRes.le]
    exact AlgebraicGeometry.Scheme.Hom.app_le_congr (morphismRestrict_ι m V) _ _ _ _
  have hRangeMem : ∀ x, (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e)) x)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) hStepTwoRes.le))
        ((CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1))) x) := by
    intro x
    have h' := congrArg (fun mm => (CommRingCat.Hom.hom mm) x) hsq
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h'
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [RingHom.mem_ker] at hy
    obtain ⟨x, rfl⟩ := hbij.2 y
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker]
    apply hinj
    rw [← hRangeMem x, hy, map_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, hRangeMem x]
    rw [RingHom.mem_ker] at hx
    rw [hx, map_zero]

theorem restrict_clopen_ideal_of_preimage_le {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (U : X.Opens)
    (hU : (Z.subschemeι ⁻¹ᵁ U) ≤ W) :
    restrictIdeal2 (subschemeOpenIdeal Z W) U = restrictIdeal2 Z U := by
  have hInclusionInducing : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have hInclusionRange : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have hInclusionQuasiCompact : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun V _ hVc => ?_⟩
    refine hInclusionInducing.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, hInclusionRange]
    exact hVc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have hEmbQC : QuasiCompact ((subschemeOpenIdeal Z W).subschemeι ∣_ U) := inferInstance
  have hRestrictQC : QuasiCompact (Z.subschemeι ∣_ U) := inferInstance
  rw [restrict_ideal_eq_comap (subschemeOpenIdeal Z W) U, restrict_ideal_eq_comap Z U,
    comap_opens_iota_ker (subschemeOpenIdeal Z W) U,
    comap_opens_iota_ker Z U]
  refine Scheme.IdealSheafData.ext ?_
  funext P
  have hImageAffine : IsAffineOpen (Scheme.Opens.ι U ''ᵁ P.1) :=
    P.2.image_of_isOpenImmersion (Scheme.Opens.ι U)
  have hpre : Scheme.Opens.ι U ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι U).preimage_image_eq P.1
  have e : P.1 ≤ Scheme.Opens.ι U ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1) := hpre.ge
  have hLogQUpper : (Scheme.Opens.ι U ''ᵁ P.1) ≤ U := Scheme.Opens.ι_image_le ..
  have hmono : (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) ≤ (Z.subschemeι ⁻¹ᵁ U) :=
    fun x hx => hLogQUpper hx
  have hOver4 : (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) ≤ W := le_trans hmono hU
  have hOpenRestrict := open_inclusion_app_injective_of_le W (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) hOver4
  have hKerInv : RingHom.ker (CommRingCat.Hom.hom
        ((subschemeOpenIdeal Z W).subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1)))
      = RingHom.ker (CommRingCat.Hom.hom
        ((Scheme.Opens.ι W ≫ Z.subschemeι).app (Scheme.Opens.ι U ''ᵁ P.1))) := by
    have h1 := AlgebraicGeometry.Scheme.Hom.ker_apply (subschemeOpenIdeal Z W).subschemeι
      ⟨Scheme.Opens.ι U ''ᵁ P.1, hImageAffine⟩
    have h2 := AlgebraicGeometry.Scheme.Hom.ker_apply (Scheme.Opens.ι W ≫ Z.subschemeι)
      ⟨Scheme.Opens.ι U ''ᵁ P.1, hImageAffine⟩
    rw [Scheme.IdealSheafData.ker_subschemeι] at h1
    rw [← h1, ← h2, subscheme_open_ideal_eq_ker]
  have hMainBound : RingHom.ker (CommRingCat.Hom.hom
        ((subschemeOpenIdeal Z W).subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1)))
      = RingHom.ker (CommRingCat.Hom.hom
        (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1))) := by
    rw [hKerInv]
    ext x
    have hfac : (CommRingCat.Hom.hom
          ((Scheme.Opens.ι W ≫ Z.subschemeι).app (Scheme.Opens.ι U ''ᵁ P.1))) x
        = (CommRingCat.Hom.hom ((Scheme.Opens.ι W).app
            (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1))))
          ((CommRingCat.Hom.hom (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1))) x) := by
      show (CommRingCat.Hom.hom (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1) ≫
        (Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)))) x = _
      rw [CommRingCat.hom_comp, RingHom.comp_apply]
    simp only [RingHom.mem_ker, hfac]
    constructor
    · intro hx
      exact hOpenRestrict (hx.trans (map_zero _).symm)
    · intro hx
      exact (congrArg _ hx).trans (map_zero _)
  rw [AlgebraicGeometry.Scheme.Hom.ker_apply ((subschemeOpenIdeal Z W).subschemeι ∣_ U) P,
    AlgebraicGeometry.Scheme.Hom.ker_apply (Z.subschemeι ∣_ U) P,
    restrict_app_ker_eq_map (subschemeOpenIdeal Z W).subschemeι U P e,
    restrict_app_ker_eq_map Z.subschemeι U P e, hMainBound]

private theorem sections_subsingleton_of_eq_bot {Y : Scheme.{u}} (V : Y.Opens)
    (hV : V = ⊥) : Subsingleton ↥(Y.presheaf.obj (Opposite.op V)) := by
  have h : CategoryTheory.Limits.IsTerminal (Y.presheaf.obj (Opposite.op V)) :=
    Y.sheaf.isTerminalOfEqEmpty hV
  exact CommRingCat.subsingleton_of_isTerminal h

theorem restrict_clopen_ideal_of_disjoint {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (U : X.Opens)
    (hU : ∀ w : Z.subscheme, w ∈ W → Z.subschemeι.base w ∉ U) :
    restrictIdeal2 (subschemeOpenIdeal Z W) U = ⊤ := by
  have hnot : ∀ y : (subschemeOpenIdeal Z W).subscheme,
      (subschemeOpenIdeal Z W).subschemeι.base y ∉ U := by
    intro y hy
    have hmem : (subschemeOpenIdeal Z W).subschemeι.base y ∈ ((subschemeOpenIdeal Z W).support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self y
    rw [subscheme_open_support_eq_image Z W hW] at hmem
    obtain ⟨w, hwW, hw⟩ := hmem
    refine hU w hwW ?_
    rw [hw]
    exact hy
  have hempty : ∀ _y : ((subschemeOpenIdeal Z W).subschemeι ⁻¹ᵁ U).toScheme, False := by
    intro y
    have h1 : (Scheme.Opens.ι ((subschemeOpenIdeal Z W).subschemeι ⁻¹ᵁ U)).base y ∈
        ((subschemeOpenIdeal Z W).subschemeι ⁻¹ᵁ U : Set (subschemeOpenIdeal Z W).subscheme) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self y
    exact hnot _ h1
  have hAllOpensBot : ∀ O : (((subschemeOpenIdeal Z W).subschemeι ⁻¹ᵁ U).toScheme).Opens, O = ⊥ := by
    intro O
    refine le_antisymm ?_ bot_le
    intro y _
    exact (hempty y).elim
  have hRestrictionQuasiCompact : QuasiCompact ((subschemeOpenIdeal Z W).subschemeι ∣_ U) := by
    refine ⟨fun O _ _ => ?_⟩
    have hE : (⇑((subschemeOpenIdeal Z W).subschemeι ∣_ U).base ⁻¹' O) = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro _
      exact hempty y
    rw [hE]
    exact isCompact_empty
  rw [restrict_ideal_eq_comap, comap_opens_iota_ker (subschemeOpenIdeal Z W) U]
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have hKer : RingHom.ker (CommRingCat.Hom.hom
      (((subschemeOpenIdeal Z W).subschemeι ∣_ U).app V.1)) = ⊤ := by
    have := sections_subsingleton_of_eq_bot
      (((subschemeOpenIdeal Z W).subschemeι ∣_ U) ⁻¹ᵁ V.1) (hAllOpensBot _)
    rw [Ideal.eq_top_iff_one, RingHom.mem_ker]
    exact Subsingleton.elim _ _
  rw [AlgebraicGeometry.Scheme.Hom.ker_apply ((subschemeOpenIdeal Z W).subschemeι ∣_ U) V, hKer]
  simp

theorem exists_open_preimage_le_of_mem_image {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (x : X)
    (hx : x ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :
    ∃ U : X.Opens, x ∈ U ∧ (Z.subschemeι ⁻¹ᵁ U) ≤ W := by
  have hind : Topology.IsInducing ⇑Z.subschemeι.base :=
    Z.subschemeι.isEmbedding.toIsInducing
  obtain ⟨t, ht, htLift⟩ := hind.isOpen_iff.mp W.isOpen
  obtain ⟨w, hw, rfl⟩ := hx
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · have hwt : w ∈ ⇑Z.subschemeι.base ⁻¹' t := by
      rw [htLift]
      exact hw
    exact hwt
  · intro y hy
    have hy' : y ∈ ⇑Z.subschemeι.base ⁻¹' t := hy
    rw [htLift] at hy'
    exact hy'

theorem exists_open_avoiding_clopen_image {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (x : X)
    (hx : x ∉ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ w : Z.subscheme, w ∈ W → Z.subschemeι.base w ∉ U := by
  have hclosed : IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
    Z.subschemeι.isClosedEmbedding.isClosedMap _ hW
  refine ⟨⟨(⇑Z.subschemeι.base '' (W : Set Z.subscheme))ᶜ, hclosed.isOpen_compl⟩, hx, ?_⟩
  intro w hw hmem
  exact hmem ⟨w, hw, rfl⟩

private theorem app_ker_eq_of_preimage_le {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens)
    (V : X.Opens) (hVW : (Z.subschemeι ⁻¹ᵁ V) ≤ W) :
    RingHom.ker (CommRingCat.Hom.hom ((Scheme.Opens.ι W ≫ Z.subschemeι).app V))
      = RingHom.ker (CommRingCat.Hom.hom (Z.subschemeι.app V)) := by
  have hOpenRestrict := open_inclusion_app_injective_of_le W (Z.subschemeι ⁻¹ᵁ V) hVW
  ext a
  have hfac : (CommRingCat.Hom.hom ((Scheme.Opens.ι W ≫ Z.subschemeι).app V)) a
      = (CommRingCat.Hom.hom ((Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ V)))
        ((CommRingCat.Hom.hom (Z.subschemeι.app V)) a) := by
    show (CommRingCat.Hom.hom (Z.subschemeι.app V ≫
      (Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ V))) a = _
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
  simp only [RingHom.mem_ker, hfac]
  constructor
  · intro ha
    exact hOpenRestrict (ha.trans (map_zero _).symm)
  · intro ha
    exact (congrArg _ ha).trans (map_zero _)

private theorem regular_generator_on_basic_open {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) (s f : Γ(X, U.1)) (hf : f ∈ nonZeroDivisors Γ(X, U.1))
    (hIndexJ : J.ideal U = Ideal.span {f}) :
    ∃ f' : Γ(X, X.basicOpen s), f' ∈ nonZeroDivisors Γ(X, X.basicOpen s) ∧
      J.ideal ⟨X.basicOpen s, U.2.basicOpen s⟩ = Ideal.span {f'} := by
  have hMapEq12 := J.map_ideal_basicOpen U s
  rw [hIndexJ, Ideal.map_span, Set.image_singleton] at hMapEq12
  have := U.2.isLocalization_basicOpen s
  refine ⟨_, ?_, hMapEq12.symm⟩
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) Γ(X, X.basicOpen s) hf

private theorem sections_one_eq_zero_of_eq_bot {Y : Scheme.{u}} (V : Y.Opens) (hV : V = ⊥) :
    (1 : Γ(Y, V)) = 0 := by
  have := sections_subsingleton_of_eq_bot V hV
  exact Subsingleton.elim _ _

theorem clopen_ideal_locally_regular_principal {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme))
    (hDataZ : isEffectiveCartierIdeal Z) : isEffectiveCartierIdeal (subschemeOpenIdeal Z W) := by
  have hInclusionInducing : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have hInclusionRange : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have hInclusionQuasiCompact : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun U _ hUc => ?_⟩
    refine hInclusionInducing.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, hInclusionRange]
    exact hUc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have hHas2 : ∀ V : X.affineOpens, (Z.subschemeι ⁻¹ᵁ V.1) ≤ W →
      (subschemeOpenIdeal Z W).ideal V = Z.ideal V := by
    intro V hVW
    have h2 : RingHom.ker (CommRingCat.Hom.hom (Z.subschemeι.app V.1)) = Z.ideal V := by
      rw [← AlgebraicGeometry.Scheme.Hom.ker_apply Z.subschemeι V,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [subscheme_open_ideal_eq_ker, AlgebraicGeometry.Scheme.Hom.ker_apply, app_ker_eq_of_preimage_le Z W V.1 hVW, h2]
  have hIdealTopOfEmptyPreimage : ∀ V : X.affineOpens,
      ((Scheme.Opens.ι W ≫ Z.subschemeι) ⁻¹ᵁ V.1) = ⊥ → (subschemeOpenIdeal Z W).ideal V = ⊤ := by
    intro V hbot
    rw [subscheme_open_ideal_eq_ker, AlgebraicGeometry.Scheme.Hom.ker_apply, Ideal.eq_top_iff_one,
      RingHom.mem_ker, map_one]
    exact sections_one_eq_zero_of_eq_bot _ hbot
  intro x
  by_cases hx : x ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  · obtain ⟨N, hxN, hNLeMul⟩ := exists_open_preimage_le_of_mem_image Z W x hx
    obtain ⟨U₁, f₁, hUOneSpec2, hf₁, hLocalSpec7⟩ := hDataZ x
    have hU₁ : IsAffineOpen U₁.1 := U₁.2
    obtain ⟨s, hsN, hxs⟩ := hU₁.exists_basicOpen_le (⟨x, hxN⟩ : ↥N) hUOneSpec2
    obtain ⟨f, hf, hZU⟩ := regular_generator_on_basic_open Z U₁ s f₁ hf₁ hLocalSpec7
    have hVW : (Z.subschemeι ⁻¹ᵁ (X.basicOpen s)) ≤ W := fun v hWitness => hNLeMul (hsN hWitness)
    refine ⟨⟨X.basicOpen s, hU₁.basicOpen s⟩, f, hxs, hf, ?_⟩
    exact (hHas2 ⟨X.basicOpen s, hU₁.basicOpen s⟩ hVW).trans hZU
  · obtain ⟨N, hxN, hNeighborhoodSpec⟩ := exists_open_avoiding_clopen_image Z W hW x hx
    obtain ⟨U₀, hxMemUZero⟩ : ∃ U₀ : X.affineOpens, x ∈ U₀.1 := by
      have hx' : x ∈ (⊤ : X.Opens) := Set.mem_univ x
      rw [← iSup_affineOpens_eq_top X] at hx'
      obtain ⟨U₀, hU₀⟩ := Opens.mem_iSup.mp hx'
      exact ⟨U₀, hU₀⟩
    have hU₀ : IsAffineOpen U₀.1 := U₀.2
    obtain ⟨s, hsN, hxs⟩ := hU₀.exists_basicOpen_le (⟨x, hxN⟩ : ↥N) hxMemUZero
    refine ⟨⟨X.basicOpen s, hU₀.basicOpen s⟩, 1, hxs, one_mem _, ?_⟩
    have hbot : (Scheme.Opens.ι W ≫ Z.subschemeι) ⁻¹ᵁ (X.basicOpen s) = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro w hw
      have hWeightAux4 : Z.subschemeι.base ((Scheme.Opens.ι W).base w) ∈ X.basicOpen s := hw
      have hmem : (Scheme.Opens.ι W).base w ∈ (W : Set Z.subscheme) := by
        rw [← Scheme.Opens.range_ι W]
        exact ⟨w, rfl⟩
      exact absurd (hsN hWeightAux4) (hNeighborhoodSpec _ hmem)
    rw [Ideal.span_singleton_one]
    exact hIdealTopOfEmptyPreimage ⟨X.basicOpen s, hU₀.basicOpen s⟩ hbot

theorem isClosed_subscheme_clopen_image {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) :
    IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
  Z.subschemeι.isClosedEmbedding.isClosedMap _ hW

def unionComponentsWithin {Y : Scheme.{u}} (S : Set ↥Y) : Set ↥Y :=
  ⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ T ⊆ S}

theorem mem_union_components_within {Y : Scheme.{u}} (S : Set ↥Y) (y : ↥Y) :
    y ∈ unionComponentsWithin S ↔ ∃ T ∈ irreducibleComponents ↥Y, y ∈ T ∧ T ⊆ S := by
  constructor
  · rintro ⟨T, ⟨hT, hTS⟩, hy⟩
    exact ⟨T, hT, hy, hTS⟩
  · rintro ⟨T, hT, hy, hTS⟩
    exact ⟨T, ⟨hT, hTS⟩, hy⟩

def unionComponentsMappingInto {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) : Set ↥Y :=
  unionComponentsWithin (⇑f.base ⁻¹' S)

theorem union_components_mapping_into_eq {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) :
    unionComponentsMappingInto f S = ⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ ⇑f.base '' T ⊆ S} := by
  unfold unionComponentsMappingInto unionComponentsWithin
  apply congrArg Set.sUnion
  ext T
  simp only [Set.mem_ofPred_eq, Set.image_subset_iff]

theorem mem_union_components_mapping_into {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) (y : ↥Y) :
    y ∈ unionComponentsMappingInto f S ↔
      ∃ T ∈ irreducibleComponents ↥Y, y ∈ T ∧ ⇑f.base '' T ⊆ S := by
  rw [union_components_mapping_into_eq]
  constructor
  · rintro ⟨T, ⟨hT, hTS⟩, hy⟩
    exact ⟨T, hT, hy, hTS⟩
  · rintro ⟨T, hT, hy, hTS⟩
    exact ⟨T, ⟨hT, hTS⟩, hy⟩

private theorem component_subset_of_inter_of_open
    {Y : Scheme.{u}} (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T)
    {T' : Set ↥Y} (hT' : T' ∈ irreducibleComponents ↥Y) {y z : ↥Y}
    (hz : z ∈ irreducibleComponent y) (hSqrtZLe : z ∈ T') :
    irreducibleComponent y ⊆ T' := by
  have hCopen : IsOpen (irreducibleComponent y) :=
    hY _ (irreducibleComponent_mem_irreducibleComponents y)
  have hCClosed : IsClosed (irreducibleComponent y) := isClosed_irreducibleComponent
  have hsub : T' ⊆ irreducibleComponent y := by
    by_contra hcon
    obtain ⟨w, hwMem8, hwAux8⟩ := Set.not_subset.mp hcon
    obtain ⟨v, -, hv1, hVSpec3⟩ := hT'.1.2 (irreducibleComponent y) (irreducibleComponent y)ᶜ
      hCopen hCClosed.isOpen_compl ⟨z, hSqrtZLe, hz⟩ ⟨w, hwMem8, hwAux8⟩
    exact hVSpec3 hv1
  exact hT'.2 isIrreducible_irreducibleComponent hsub

theorem isClopen_union_components_within {Y : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (S : Set ↥Y) :
    IsClopen (unionComponentsWithin S) := by
  have hopen : IsOpen (unionComponentsWithin S) := by
    show IsOpen (⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ T ⊆ S})
    exact isOpen_sUnion fun T hT => hY T hT.1
  have hclosed : IsClosed (unionComponentsWithin S) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨irreducibleComponent y, ?_, hY _ (irreducibleComponent_mem_irreducibleComponents y),
      mem_irreducibleComponent⟩
    intro z hz hzLeS
    obtain ⟨T', hT', hSqrtZLe, hTS⟩ := (mem_union_components_within S z).mp hzLeS
    exact hy ((mem_union_components_within S y).mpr
      ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y,
        mem_irreducibleComponent,
        fun a ha => hTS (component_subset_of_inter_of_open hY hT' hz hSqrtZLe ha)⟩)
  constructor <;> assumption

theorem isOpen_union_components_within {Y : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (S : Set ↥Y) :
    IsOpen (unionComponentsWithin S) :=
  (isClopen_union_components_within hY S).isOpen

theorem isClopen_union_components_mapping_into {Y X : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (f : Y ⟶ X) (S : Set ↥X) :
    IsClopen (unionComponentsMappingInto f S) :=
  isClopen_union_components_within hY _

theorem isOpen_union_components_mapping_into {Y X : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (f : Y ⟶ X) (S : Set ↥X) :
    IsOpen (unionComponentsMappingInto f S) :=
  (isClopen_union_components_mapping_into hY f S).isOpen

private theorem exists_largest_irreducible_of_domain {Y : Scheme.{u}} (x : ↥Y)
    (hdom : IsDomain (Y.presheaf.stalk x)) :
    ∃ G : Set ↥Y, IsIrreducible G ∧ x ∈ G ∧
      ∀ S : Set ↥Y, IsIrreducible S → x ∈ S → S ⊆ G := by
  have := hdom
  have : IrreducibleSpace ↥(Spec (Y.presheaf.stalk x)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Y.presheaf.stalk x)))
  have hcont : Continuous ⇑(Y.fromSpecStalk x).base := (Y.fromSpecStalk x).continuous
  have hrange : Set.range ⇑(Y.fromSpecStalk x).base = {y : ↥Y | y ⤳ x} :=
    Scheme.range_fromSpecStalk (X := Y) (x := x)
  have hirr : IsIrreducible (Set.range ⇑(Y.fromSpecStalk x).base) := by
    have h1 : IsIrreducible (⇑(Y.fromSpecStalk x).base ''
        (Set.univ : Set ↥(Spec (Y.presheaf.stalk x)))) :=
      (IrreducibleSpace.isIrreducible_univ ↥(Spec (Y.presheaf.stalk x))).image _
        hcont.continuousOn
    rwa [Set.image_univ] at h1
  refine ⟨closure (Set.range ⇑(Y.fromSpecStalk x).base), hirr.closure, ?_, ?_⟩
  · refine subset_closure ?_
    rw [hrange]
    exact specializes_rfl
  · intro S hS hxS
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hS.closure isClosed_closure
    have hXi : closure ({ξ} : Set ↥Y) = closure S := hξ
    have hxClosure : x ∈ closure ({ξ} : Set ↥Y) := by
      rw [hXi]
      exact subset_closure hxS
    have hCoe2 : ξ ∈ Set.range ⇑(Y.fromSpecStalk x).base := by
      rw [hrange]
      exact specializes_iff_mem_closure.mpr hxClosure
    have h2 : closure ({ξ} : Set ↥Y) ⊆ closure (Set.range ⇑(Y.fromSpecStalk x).base) :=
      closure_mono (Set.singleton_subset_iff.mpr hCoe2)
    intro z hz
    apply h2
    rw [hXi]
    exact subset_closure hz

private theorem exists_open_sharing_irreducible_set {α : Type u} [TopologicalSpace α] [NoetherianSpace α]
    (a : α) :
    ∃ W : Set α, IsOpen W ∧ a ∈ W ∧
      ∀ b ∈ W, ∃ C : Set α, IsIrreducible C ∧ a ∈ C ∧ b ∈ C := by
  have hfin : {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}.Finite :=
    Set.Finite.subset NoetherianSpace.finite_irreducibleComponents (fun C hC => hC.1)
  have hClosed4 : IsClosed (⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C) :=
    hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)
  refine ⟨(⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C)ᶜ,
    hClosed4.isOpen_compl, ?_, ?_⟩
  · intro hmem
    obtain ⟨C, hC, hStageLe⟩ := Set.mem_iUnion₂.mp hmem
    exact hC.2 hStageLe
  · intro b hb
    refine ⟨irreducibleComponent b, isIrreducible_irreducibleComponent, ?_,
      mem_irreducibleComponent⟩
    by_contra hnot
    exact hb (Set.mem_iUnion₂.mpr ⟨irreducibleComponent b,
      ⟨irreducibleComponent_mem_irreducibleComponents b, hnot⟩, mem_irreducibleComponent⟩)

theorem isOpen_component_of_smooth {Y : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (T : Set ↥Y) (hT : T ∈ irreducibleComponents ↥Y) : IsOpen T := by
  rw [isOpen_iff_forall_mem_open]
  intro x hxScale
  obtain ⟨G, hGMem5, hPairMem9, hGMinimal⟩ :=
    exists_largest_irreducible_of_domain x (domain_stalk_of_smooth_over_field p x)
  have hG4 : G ⊆ T := hT.2 hGMem5 (hGMinimal T hT.1 hxScale)
  obtain ⟨U, hxU⟩ : ∃ U : Y.affineOpens, x ∈ U.1 := by
    have hx' : x ∈ (⊤ : Y.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top Y] at hx'
    obtain ⟨U₀, hU₀⟩ := Opens.mem_iSup.mp hx'
    exact ⟨U₀, hU₀⟩
  have : IsNoetherianRing (Y.presheaf.obj (Opposite.op (U.1 : Y.Opens))) :=
    IsLocallyNoetherian.component_noetherian U
  have hns : NoetherianSpace (U.1 : Set ↥Y) :=
    AlgebraicGeometry.noetherianSpace_of_isAffineOpen U.1 U.2
  have hxMemOpen : x ∈ (U.1 : Set ↥Y) := hxU
  obtain ⟨W, hWOpen, hxW, hWSpec6⟩ := exists_open_sharing_irreducible_set (⟨x, hxMemOpen⟩ : ↥(U.1 : Set ↥Y))
  have hUopen : IsOpen (U.1 : Set ↥Y) := U.1.2
  refine ⟨(Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' W, ?_,
    hUopen.isOpenMap_subtype_val W hWOpen, ⟨⟨x, hxMemOpen⟩, hxW, rfl⟩⟩
  rintro y ⟨y', hy', rfl⟩
  obtain ⟨C, hCIrreducible, hxC, hYMem⟩ := hWSpec6 y' hy'
  have hImageEq25 : IsIrreducible ((Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C) :=
    hCIrreducible.image _ continuous_subtype_val.continuousOn
  have hxim : x ∈ (Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C := ⟨⟨x, hxMemOpen⟩, hxC, rfl⟩
  exact hG4 (hGMinimal _ hImageEq25 hxim ⟨y', hYMem, rfl⟩)

theorem isClopen_components_into_of_smooth {Y X : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (S : Set ↥X) : IsClopen (unionComponentsMappingInto f S) :=
  isClopen_union_components_mapping_into (fun T hT => isOpen_component_of_smooth p T hT) f S

theorem isOpen_components_into_of_smooth {Y X : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (S : Set ↥X) : IsOpen (unionComponentsMappingInto f S) :=
  (isClopen_components_into_of_smooth p f S).isOpen

private theorem map_nonZeroDivisor_of_bijective {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) {f : R} (hf : f ∈ nonZeroDivisors R) :
    φ f ∈ nonZeroDivisors S := by
  have hfR : ∀ z : R, z * f = 0 → z = 0 := (mem_nonZeroDivisors_iff.mp hf).2
  have main : ∀ y : S, y * φ f = 0 → y = 0 := by
    intro y hy
    obtain ⟨z, rfl⟩ := hφ.2 y
    have h0 : φ (z * f) = φ 0 := by
      rw [map_mul, hy, map_zero]
    have h1 : z * f = 0 := hφ.1 h0
    rw [hfR z h1, map_zero]
  have main' : ∀ y : S, φ f * y = 0 → y = 0 := by
    intro y hy
    refine main y ?_
    rw [mul_comm]
    exact hy
  exact mem_nonZeroDivisors_iff.mpr ⟨main', main⟩

private theorem homOfLE_image_top {X : Scheme.{u}} (V A : X.Opens) (hLe49 : A ≤ V) :
    X.homOfLE hLe49 ''ᵁ (⊤ : A.toScheme.Opens) = Scheme.Opens.ι V ⁻¹ᵁ A := by
  have hCompatEq : X.homOfLE hLe49 ≫ Scheme.Opens.ι V = Scheme.Opens.ι A := by simp
  have hPoint4 : ∀ w : A.toScheme, (Scheme.Opens.ι V).base ((X.homOfLE hLe49).base w)
      = (Scheme.Opens.ι A).base w := by
    intro w
    have h := congrArg (fun m : A.toScheme ⟶ X => ⇑m.base w) hCompatEq
    exact h
  have hcomp : ⇑(Scheme.Opens.ι V).base ∘ ⇑(X.homOfLE hLe49).base
      = ⇑(Scheme.Opens.ι A).base := funext hPoint4
  have hinj : Function.Injective ⇑(Scheme.Opens.ι V).base :=
    (Scheme.Opens.ι V).isEmbedding.injective
  refine le_antisymm ?_ ?_
  · rintro z ⟨w, -, rfl⟩
    have hmem : (Scheme.Opens.ι A).base w ∈ (A : Set X) := by
      rw [← Scheme.Opens.range_ι A]
      exact Set.mem_range_self w
    rw [← hPoint4 w] at hmem
    exact hmem
  · intro z hz
    have hrange : ⇑(Scheme.Opens.ι V).base '' Set.range ⇑(X.homOfLE hLe49).base = (A : Set X) := by
      rw [← Set.range_comp, hcomp, Scheme.Opens.range_ι]
    have hAnalyticAux : (Scheme.Opens.ι V).base z ∈ (A : Set X) := hz
    rw [← hrange] at hAnalyticAux
    obtain ⟨z', ⟨w, hw⟩, hzAux⟩ := hAnalyticAux
    refine ⟨w, trivial, ?_⟩
    refine hinj ?_
    exact (congrArg (⇑(Scheme.Opens.ι V).base) hw).trans hzAux

private theorem isAffineOpen_preimage {X : Scheme.{u}} (V A : X.Opens)
    (hA : IsAffineOpen A) (hLe49 : A ≤ V) :
    IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ A) := by
  have : IsAffine A.toScheme := hA
  have htop : IsAffineOpen (⊤ : A.toScheme.Opens) := by apply isAffineOpen_top
  have h1 : IsAffineOpen (X.homOfLE hLe49 ''ᵁ (⊤ : A.toScheme.Opens)) :=
    htop.image_of_isOpenImmersion (X.homOfLE hLe49)
  rwa [homOfLE_image_top V A hLe49] at h1

private theorem comap_open_ideal_eq_map {X : Scheme.{u}} (K : X.IdealSheafData) (V : X.Opens)
    (P : V.toScheme.affineOpens) (O : X.Opens) (hO : IsAffineOpen O)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ O) (hImage20 : Scheme.Opens.ι V ''ᵁ P.1 = O) :
    (K.comap (Scheme.Opens.ι V)).ideal P =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) O P.1 e))
        (K.ideal ⟨O, hO⟩) := by
  subst hImage20
  have : QuasiCompact (K.subschemeι ∣_ V) := inferInstance
  have h1 : K.ideal ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩
      = RingHom.ker (CommRingCat.Hom.hom (K.subschemeι.app (Scheme.Opens.ι V ''ᵁ P.1))) := by
    rw [← AlgebraicGeometry.Scheme.Hom.ker_apply K.subschemeι
        ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩, Scheme.IdealSheafData.ker_subschemeι]
  rw [comap_opens_iota_ker K V,
    AlgebraicGeometry.Scheme.Hom.ker_apply (K.subschemeι ∣_ V) P,
    restrict_app_ker_eq_map K.subschemeι V P e, h1]

private theorem regular_principal_restrict {X : Scheme.{u}} (K : X.IdealSheafData)
    (hK : isEffectiveCartierIdeal K) (V : X.Opens) :
    isEffectiveCartierIdeal (K.comap (Scheme.Opens.ι V)) := by
  intro x
  obtain ⟨Q, hxQ⟩ : ∃ Q : V.toScheme.affineOpens, x ∈ Q.1 := by
    have hx' : x ∈ (⊤ : V.toScheme.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top V.toScheme] at hx'
    obtain ⟨Q, hQ⟩ := Opens.mem_iSup.mp hx'
    exact ⟨Q, hQ⟩
  obtain ⟨U₁, f₁, hxMemUOne, hf₁, hLocalIdealSpec⟩ := hK ((Scheme.Opens.ι V).base x)
  have hxMemImage2 : (Scheme.Opens.ι V).base x ∈ Scheme.Opens.ι V ''ᵁ Q.1 := ⟨x, hxQ, rfl⟩
  obtain ⟨s, hBasicOpenLe2, hBoundE2⟩ := U₁.2.exists_basicOpen_le
    (⟨(Scheme.Opens.ι V).base x, hxMemImage2⟩ : ↥(Scheme.Opens.ι V ''ᵁ Q.1)) hxMemUOne
  obtain ⟨f, hf, hfRestrict⟩ := regular_generator_on_basic_open K U₁ s f₁ hf₁ hLocalIdealSpec
  have hLe49 : X.basicOpen s ≤ V := le_trans hBasicOpenLe2 (Scheme.Opens.ι_image_le ..)
  have hP : IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) :=
    isAffineOpen_preimage V (X.basicOpen s) (U₁.2.basicOpen s) hLe49
  have hImagePreimageEq : Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) = X.basicOpen s :=
    open_image_preimage_of_le V (X.basicOpen s) hLe49
  have hbij := AlgebraicGeometry.IsOpenImmersion.appLE_bijective_of_image_eq (Scheme.Opens.ι V)
    (X.basicOpen s) (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl hImagePreimageEq
  refine ⟨⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩,
    (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) (X.basicOpen s)
      (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl)) f, hBoundE2, ?_, ?_⟩
  · exact map_nonZeroDivisor_of_bijective _ hbij hf
  · rw [comap_open_ideal_eq_map K V ⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩ (X.basicOpen s)
      (U₁.2.basicOpen s) le_rfl hImagePreimageEq, hfRestrict, Ideal.map_span, Set.image_singleton]

theorem blowup_restrict_open {X X' : Scheme.{u}} {π : X' ⟶ X}
    {Z : X.IdealSheafData} (h : isBlowup π Z) (U : X.Opens) :
    isBlowup (π ∣_ U) (restrictIdeal2 Z U) := by
  have hcomap : (restrictIdeal2 Z U).comap (π ∣_ U)
      = (Z.comap π).comap (Scheme.Opens.ι (π ⁻¹ᵁ U)) := by
    rw [restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  refine And.intro ?_ ?_
  · rw [hcomap]
    exact regular_principal_restrict (Z.comap π) h.1 (π ⁻¹ᵁ U)
  · intro W g hg
    have hg' : isEffectiveCartierIdeal (Z.comap (g ≫ Scheme.Opens.ι U)) := by
      rw [Scheme.IdealSheafData.comap_comp, ← restrict_ideal_eq_comap]
      exact hg
    obtain ⟨t, ht, htu⟩ := h.2 W (g ≫ Scheme.Opens.ι U) hg'
    have ht' : t ≫ π = g ≫ Scheme.Opens.ι U := ht
    have hrange : Set.range ⇑t.base ⊆ Set.range ⇑(Scheme.Opens.ι (π ⁻¹ᵁ U)).base := by
      rw [Scheme.Opens.range_ι]
      rintro z ⟨w, rfl⟩
      have hr : (g ≫ Scheme.Opens.ι U).base w ∈ Set.range ⇑(Scheme.Opens.ι U).base :=
        Set.mem_range_self _
      rw [Scheme.Opens.range_ι, ← ht'] at hr
      simpa using hr
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange, ?_, ?_⟩
    · show IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange ≫ (π ∣_ U) = g
      rw [← cancel_mono (Scheme.Opens.ι U), Category.assoc, morphismRestrict_ι,
        ← Category.assoc, IsOpenImmersion.lift_fac]
      exact ht'
    · intro y hy
      have hy' : y ≫ (π ∣_ U) = g := hy
      have hDenom2 : y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U) = t := by
        refine htu _ ?_
        show (y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U)) ≫ π = g ≫ Scheme.Opens.ι U
        rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hy']
      show y = IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange
      rw [← cancel_mono (Scheme.Opens.ι (π ⁻¹ᵁ U)), hDenom2, IsOpenImmersion.lift_fac]

private theorem comap_regular_span_of_bijective {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (hψ : Function.Bijective ψ) (t : S) (ht : t ∈ nonZeroDivisors S) :
    ∃ u : R, u ∈ nonZeroDivisors R ∧ Ideal.comap ψ (Ideal.span {t}) = Ideal.span {u} := by
  obtain ⟨u, hu⟩ := hψ.2 t
  obtain ⟨htLower, hSq⟩ := mem_nonZeroDivisors_iff.mp ht
  refine ⟨u, ?_, ?_⟩
  · refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
    · intro a ha
      have h' : t * ψ a = 0 := by rw [← hu, ← map_mul, ha, map_zero]
      have h'' : ψ a = 0 := htLower (ψ a) h'
      apply hψ.1
      rw [h'', map_zero]
    · intro a ha
      have h' : ψ a * t = 0 := by rw [← hu, ← map_mul, ha, map_zero]
      have h'' : ψ a = 0 := hSq (ψ a) h'
      apply hψ.1
      rw [h'', map_zero]
  · refine le_antisymm ?_ ?_
    · intro a ha
      rw [Ideal.mem_comap, Ideal.mem_span_singleton] at ha
      obtain ⟨c, hc⟩ := ha
      obtain ⟨c', rfl⟩ := hψ.2 c
      rw [Ideal.mem_span_singleton]
      refine ⟨c', hψ.1 ?_⟩
      rw [map_mul, hu]
      exact hc
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hu]
      exact Ideal.mem_span_singleton_self t

private theorem iso_hom_inv_base_apply {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (x : A) :
    (inv φ).base (φ.base x) = x := by
  have h2 : (φ ≫ inv φ).base x = (𝟙 A : A ⟶ A).base x := by rw [IsIso.hom_inv_id]
  exact h2

private theorem iso_inv_hom_base_apply {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (y : B) :
    φ.base ((inv φ).base y) = y := by
  have h2 : (inv φ ≫ φ).base y = (𝟙 B : B ⟶ B).base y := by rw [IsIso.inv_hom_id]
  exact h2

private theorem isAffineOpen_preimage_of_le_range {A Y : Scheme.{u}} (f : A ⟶ Y)
    [IsOpenImmersion f] (O : Y.Opens) (hO : IsAffineOpen O)
    (hle : O ≤ Scheme.Hom.opensRange f) : IsAffineOpen (f ⁻¹ᵁ O) := by
  have : IsOpenImmersion (Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f) := inferInstance
  have hr : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f).base
      = Set.range ⇑(Scheme.Opens.ι O).base := by
    have h1 : Set.range ⇑(Scheme.Opens.ι O).base = (O : Set Y) := Scheme.Opens.range_ι O
    have h2 : ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f).base
        = ⇑f.base ∘ ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base := rfl
    rw [h1, h2, Set.range_comp, Scheme.Opens.range_ι]
    exact Set.image_preimage_eq_of_subset (fun y hy => hle hy)
  have e := IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f) (Scheme.Opens.ι O) hr
  have : IsAffine O.toScheme := hO
  have : IsOpenImmersion (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O)) := inferInstance
  have hImageEq25 : (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O)) ''ᵁ (⊤ : O.toScheme.Opens) = f ⁻¹ᵁ O := by
    refine le_antisymm ?_ ?_
    · rintro z ⟨y, -, rfl⟩
      have h3 : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base = ((f ⁻¹ᵁ O) : Set A) :=
        Scheme.Opens.range_ι (f ⁻¹ᵁ O)
      have h4 : (Scheme.Opens.ι (f ⁻¹ᵁ O)).base ((inv e.hom).base y)
          ∈ Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base := ⟨(inv e.hom).base y, rfl⟩
      rw [h3] at h4
      exact h4
    · intro z hz
      refine ⟨e.hom.base (⟨z, hz⟩ : ↥(f ⁻¹ᵁ O)), trivial, ?_⟩
      exact congrArg (fun w : ↥(f ⁻¹ᵁ O) => (w : ↥A))
        (iso_hom_inv_base_apply e.hom (⟨z, hz⟩ : ↥(f ⁻¹ᵁ O)))
  have htop : IsAffineOpen (⊤ : O.toScheme.Opens) := isAffineOpen_top _
  have hres := htop.image_of_isOpenImmersion (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O))
  rwa [hImageEq25] at hres

private theorem comap_iso_eq_ker_comp_inv {A B : Scheme.{u}} (K : B.IdealSheafData) (φ : A ⟶ B)
    [IsIso φ] : K.comap φ = (K.subschemeι ≫ inv φ).ker := by
  have hCompare : (K.subschemeι ≫ inv φ) ≫ φ = 𝟙 K.subscheme ≫ K.subschemeι := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  have hfst := Limits.pullback.lift_fst (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) hCompare
  have hsnd := Limits.pullback.lift_snd (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) hCompare
  have : IsIso (Limits.pullback.lift (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) hCompare) := by
    refine ⟨⟨Limits.pullback.snd φ K.subschemeι, hsnd, ?_⟩⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hfst, ← Category.assoc, ← Limits.pullback.condition,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hsnd, Category.comp_id, Category.id_comp]
  rw [comap_eq_pullback_fst_ker φ K, ← hfst, Scheme.Hom.ker_comp_of_isIso]

private theorem comap_iso_ideal_eq_comap {A B : Scheme.{u}} (K : B.IdealSheafData) (φ : A ⟶ B)
    [IsIso φ] (P : A.affineOpens) (Q : B.Opens) (hImageAffine : IsAffineOpen Q)
    (hQLe23 : Q ≤ inv φ ⁻¹ᵁ P.1) (hQ : inv φ ⁻¹ᵁ P.1 = Q) :
    (K.comap φ).ideal P
      = Ideal.comap (CommRingCat.Hom.hom (Scheme.Hom.appLE (inv φ) P.1 Q hQLe23))
          (K.ideal ⟨Q, hImageAffine⟩) := by
  subst hQ
  have : QuasiCompact (K.subschemeι ≫ inv φ) := inferInstance
  have happ : Scheme.Hom.appLE (inv φ) P.1 (inv φ ⁻¹ᵁ P.1) hQLe23 = (inv φ).app P.1 :=
    (Scheme.Hom.app_eq_appLE (inv φ)).symm
  have hfac : ∀ a, (CommRingCat.Hom.hom ((K.subschemeι ≫ inv φ).app P.1)) a
      = (CommRingCat.Hom.hom (K.subschemeι.app (inv φ ⁻¹ᵁ P.1)))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (inv φ) P.1 (inv φ ⁻¹ᵁ P.1) hQLe23)) a) := by
    intro a
    rw [happ]
    show (CommRingCat.Hom.hom ((inv φ).app P.1 ≫ K.subschemeι.app (inv φ ⁻¹ᵁ P.1))) a = _
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
  have hIdealEqKer : K.ideal ⟨inv φ ⁻¹ᵁ P.1, hImageAffine⟩
      = RingHom.ker (CommRingCat.Hom.hom (K.subschemeι.app (inv φ ⁻¹ᵁ P.1))) := by
    rw [← AlgebraicGeometry.Scheme.Hom.ker_apply K.subschemeι ⟨inv φ ⁻¹ᵁ P.1, hImageAffine⟩,
      Scheme.IdealSheafData.ker_subschemeι]
  rw [comap_iso_eq_ker_comp_inv K φ,
    AlgebraicGeometry.Scheme.Hom.ker_apply (K.subschemeι ≫ inv φ) P, hIdealEqKer]
  refine Ideal.ext fun a => ?_
  constructor
  · intro ha
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    rw [← hfac a]
    exact RingHom.mem_ker.mp ha
  · intro ha
    refine RingHom.mem_ker.mpr ?_
    rw [hfac a]
    exact RingHom.mem_ker.mp (Ideal.mem_comap.mp ha)

private theorem regular_principal_comap_iso {A B : Scheme.{u}} (K : B.IdealSheafData)
    (hK : isEffectiveCartierIdeal K) (φ : A ⟶ B) [IsIso φ] :
    isEffectiveCartierIdeal (K.comap φ) := by
  intro x
  obtain ⟨O, t, hXIntegral, ht, hKSub⟩ := hK (φ.base x)
  have hsurj : O.1 ≤ Scheme.Hom.opensRange φ := by
    intro y _
    exact ⟨(inv φ).base y, iso_inv_hom_base_apply φ y⟩
  have hAffinePre : IsAffineOpen (φ ⁻¹ᵁ O.1) :=
    isAffineOpen_preimage_of_le_range φ O.1 O.2 hsurj
  have hpre : inv φ ⁻¹ᵁ (φ ⁻¹ᵁ O.1) = O.1 := by
    refine le_antisymm ?_ ?_
    · intro y hy
      have hy' : φ.base ((inv φ).base y) ∈ O.1 := hy
      rwa [iso_inv_hom_base_apply φ y] at hy'
    · intro y hy
      show φ.base ((inv φ).base y) ∈ O.1
      rw [iso_inv_hom_base_apply φ y]
      exact hy
  have hImageEq25 : inv φ ''ᵁ O.1 = φ ⁻¹ᵁ O.1 := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨z, hz, rfl⟩
      show φ.base ((inv φ).base z) ∈ O.1
      rw [iso_inv_hom_base_apply φ z]
      exact hz
    · intro y hy
      exact ⟨φ.base y, hy, iso_hom_inv_base_apply φ y⟩
  have : IsOpenImmersion (inv φ) := inferInstance
  have hbij := AlgebraicGeometry.IsOpenImmersion.appLE_bijective_of_image_eq (inv φ)
    (φ ⁻¹ᵁ O.1) O.1 hpre.ge hImageEq25
  obtain ⟨u, hu, hSpan⟩ := comap_regular_span_of_bijective
    (CommRingCat.Hom.hom (Scheme.Hom.appLE (inv φ) (φ ⁻¹ᵁ O.1) O.1 hpre.ge)) hbij t ht
  refine ⟨⟨φ ⁻¹ᵁ O.1, hAffinePre⟩, u, hXIntegral, hu, ?_⟩
  rw [comap_iso_ideal_eq_comap K φ ⟨φ ⁻¹ᵁ O.1, hAffinePre⟩ O.1 O.2 hpre.ge hpre, hKSub, hSpan]

private theorem regular_principal_comap_openImmersion {A Y : Scheme.{u}}
    (K : Y.IdealSheafData) (hK : isEffectiveCartierIdeal K) (f : A ⟶ Y) [IsOpenImmersion f] :
    isEffectiveCartierIdeal (K.comap f) := by
  have h1 : (K.comap (Scheme.Opens.ι f.opensRange)).comap f.isoOpensRange.hom = K.comap f := by
    rw [← Scheme.IdealSheafData.comap_comp, f.isoOpensRange_hom_ι]
  rw [← h1]
  exact regular_principal_comap_iso (K.comap (Scheme.Opens.ι f.opensRange))
    (regular_principal_restrict K hK f.opensRange) f.isoOpensRange.hom

theorem blowup_pullback_openImmersion {X X' V : Scheme.{u}} {π : X' ⟶ X}
    {Z : X.IdealSheafData} (h : isBlowup π Z) (j : V ⟶ X) [IsOpenImmersion j] :
    isBlowup (Limits.pullback.snd π j) (Z.comap j) := by
  obtain ⟨hCenterAux, huniv⟩ := h
  refine ⟨?_, ?_⟩
  · have hcomp : (Z.comap j).comap (Limits.pullback.snd π j)
        = (Z.comap π).comap (Limits.pullback.fst π j) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Limits.pullback.condition]
    rw [hcomp]
    exact regular_principal_comap_openImmersion (Z.comap π) hCenterAux
      (Limits.pullback.fst π j)
  · intro W g hg
    have hg' : isEffectiveCartierIdeal (Z.comap (g ≫ j)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨m, hm, hmUnique⟩ := huniv W (g ≫ j) hg'
    refine ⟨Limits.pullback.lift m g hm, Limits.pullback.lift_snd m g hm, ?_⟩
    intro k hk
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Limits.pullback.lift_fst]
      refine hmUnique _ ?_
      show (k ≫ Limits.pullback.fst π j) ≫ π = g ≫ j
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hk]
    · rw [Limits.pullback.lift_snd]
      exact hk

end SchemeGeometry

end
