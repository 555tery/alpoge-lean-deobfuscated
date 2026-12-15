/- Reading edition
Describes the strict transform as the kernel of the inclusion of a subscheme minus a
support, proving quasi-compactness, compatibility with restriction, and local saturation
formulas f ∈ J ⇔ tⁿf ∈ T.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def offSupportOpen {Y : Scheme.{u}} (F T : Y.IdealSheafData) : (T.subscheme).Opens :=
  T.subschemeι ⁻¹ᵁ F.support.compl

theorem off_support_open_coe {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    ((offSupportOpen F T : (T.subscheme).Opens) : Set (T.subscheme)) =
      ⇑T.subschemeι.base ⁻¹' ((F.support.compl : Y.Opens) : Set Y) := rfl

def offSupportInclusion {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    (offSupportOpen F T).toScheme ⟶ Y :=
  Scheme.Opens.ι (offSupportOpen F T) ≫ T.subschemeι

theorem off_support_inclusion_def {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    offSupportInclusion F T = Scheme.Opens.ι (offSupportOpen F T) ≫ T.subschemeι := rfl

def saturatedIdeal {Y : Scheme.{u}} (F T : Y.IdealSheafData) : Y.IdealSheafData :=
  (offSupportInclusion F T).ker

theorem saturated_ideal_def {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    saturatedIdeal F T = (offSupportInclusion F T).ker := rfl

theorem off_center_inclusion_eq {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    offCenterInclusion π Z D = offSupportInclusion (Z.comap π) (D.comap π) := rfl

theorem strict_transform_eq_saturated {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    strictTransformIdeal π Z D = saturatedIdeal (Z.comap π) (D.comap π) := rfl

private theorem range_off_support_inclusion {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    Set.range ⇑(offSupportInclusion F T) = (T.support : Set ↥Y) \ (F.support : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    have hp : Scheme.Opens.ι (offSupportOpen F T) p ∈
        ((offSupportOpen F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self p
    rw [off_support_open_coe] at hp
    show T.subschemeι (Scheme.Opens.ι (offSupportOpen F T) p) ∈
        (T.support : Set ↥Y) \ (F.support : Set ↥Y)
    refine ⟨?_, hp⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self _
  · rintro ⟨hy1, hy2⟩
    rw [← Scheme.IdealSheafData.range_subschemeι] at hy1
    obtain ⟨q, rfl⟩ := hy1
    have hq : q ∈ ((offSupportOpen F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [off_support_open_coe]
      exact hy2
    rw [← Scheme.Opens.range_ι] at hq
    obtain ⟨p, hp⟩ := hq
    refine ⟨p, ?_⟩
    show T.subschemeι (Scheme.Opens.ι (offSupportOpen F T) p) = T.subschemeι q
    rw [hp]

theorem quasiCompact_restrict_off_support {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (offSupportInclusion F T)] (V : Y.Opens) :
    QuasiCompact (offSupportInclusion (restrictIdeal2 F V) (restrictIdeal2 T V)) := by
  constructor
  intro U hU hUc
  have hV := Scheme.Hom.isEmbedding (f := Scheme.Opens.ι V)
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (offSupportOpen F T) ≫ T.subschemeι)
  have hg' := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (offSupportOpen (restrictIdeal2 F V) (restrictIdeal2 T V)) ≫
      (restrictIdeal2 T V).subschemeι)
  have hRangeBound2 : Set.range ⇑(offSupportInclusion (restrictIdeal2 F V) (restrictIdeal2 T V))
      = ⇑(Scheme.Opens.ι V) ⁻¹' ((T.support : Set ↥Y) \ (F.support : Set ↥Y)) := by
    rw [range_off_support_inclusion, restrict_ideal_eq_comap, restrict_ideal_eq_comap, Set.preimage_sdiff]
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, SetLike.mem_coe,
      Scheme.IdealSheafData.mem_support_comap_iff]
  have hUo : IsOpen (⇑(Scheme.Opens.ι V) '' U) := by
    obtain ⟨W, hW, hWU⟩ := hV.toIsInducing.isOpen_iff.mp hU
    rw [← hWU, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    exact hW.inter V.isOpen
  have hNondegX2 : IsCompact (⇑(Scheme.Opens.ι V) '' U) := hUc.image hV.continuous
  have hMainBound : IsCompact (⇑(offSupportInclusion F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U)) :=
    QuasiCompact.isCompact_preimage _ hUo hNondegX2
  have hCompat : IsCompact (⇑(offSupportInclusion F T) ''
      (⇑(offSupportInclusion F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U))) := hMainBound.image hg.continuous
  rw [Set.image_preimage_eq_inter_range, range_off_support_inclusion] at hCompat
  have h2 : IsCompact (⇑(Scheme.Opens.ι V) '' (U ∩ ⇑(Scheme.Opens.ι V) ⁻¹'
      ((T.support : Set ↥Y) \ (F.support : Set ↥Y)))) := by
    rw [Set.image_inter_preimage]
    exact hCompat
  have h3 := hV.toIsInducing.isCompact_iff.mpr h2
  have hIneq : IsCompact (⇑(offSupportInclusion (restrictIdeal2 F V) (restrictIdeal2 T V)) ''
      (⇑(offSupportInclusion (restrictIdeal2 F V) (restrictIdeal2 T V)) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, hRangeBound2]
    exact h3
  exact hg'.toIsInducing.isCompact_iff.mpr hIneq

private theorem isCompact_subset_affine {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {U : Y.Opens} (hU : IsAffineOpen U) {S : Set ↥Y} (hS : S ⊆ (U : Set ↥Y)) :
    IsCompact S := by
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace ↥U := noetherianSpace_of_isAffineOpen U hU
  have h1 : IsCompact ((Subtype.val : ↥U → ↥Y) ⁻¹' S) := NoetherianSpace.isCompact _
  have h2 := h1.image continuous_subtype_val
  have hsub : S ⊆ Set.range (Subtype.val : ↥U → ↥Y) := fun x hx => ⟨⟨x, hS hx⟩, rfl⟩
  rwa [Set.image_preimage_eq_of_subset hsub] at h2

private theorem exists_open_nbhd_compact_subsets {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (y : ↥Y) :
    ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S ⊆ V, IsCompact S := by
  have h : (⨆ i : Y.affineOpens, (i : Y.Opens)) = ⊤ := iSup_affineOpens_eq_top Y
  have hy : y ∈ (⨆ i : Y.affineOpens, (i : Y.Opens)) := by
    rw [h]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨((i : Y.Opens) : Set ↥Y), (i : Y.Opens).isOpen, hi,
    fun S hS => isCompact_subset_affine i.2 hS⟩

private theorem isCompact_of_subset_compact {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {K S : Set ↥Y} (hK : IsCompact K) (hS : S ⊆ K) : IsCompact S := by
  have key : ∀ y : ↥Y, ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S' ⊆ V, IsCompact S' :=
    fun y => exists_open_nbhd_compact_subsets y
  choose V hVopen hNotMem68 hVcomp using key
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVopen
    (fun y _ => Set.mem_iUnion.2 ⟨y, hNotMem68 y⟩)
  have hExpandEq : S = ⋃ y ∈ (t : Set ↥Y), (S ∩ V y) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (hS hx))
      exact Set.mem_iUnion₂.2 ⟨y, Finset.mem_coe.2 hy, hx, hxy⟩
    · obtain ⟨y, -, hx1, -⟩ := Set.mem_iUnion₂.1 hx
      exact hx1
  rw [hExpandEq]
  exact t.finite_toSet.isCompact_biUnion fun y _ => hVcomp y _ Set.inter_subset_right

theorem quasiCompact_off_support_locally_noetherian {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (F T : Y.IdealSheafData) :
    QuasiCompact (offSupportInclusion F T) := by
  constructor
  intro U _ hUc
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (offSupportOpen F T) ≫ T.subschemeι)
  have hIneq : IsCompact (⇑(offSupportInclusion F T) '' (⇑(offSupportInclusion F T) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, range_off_support_inclusion]
    exact isCompact_of_subset_compact hUc Set.inter_subset_left
  exact hg.toIsInducing.isCompact_iff.mpr hIneq

theorem quasiCompact_off_support_noetherian {Y : Scheme.{u}}
    [NoetherianSpace Y] (F T : Y.IdealSheafData) :
    QuasiCompact (offSupportInclusion F T) := by
  have hEmbedding := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (offSupportOpen F T) ≫ T.subschemeι)
  have : NoetherianSpace ((offSupportOpen F T).toScheme) :=
    hEmbedding.toIsInducing.noetherianSpace
  exact ⟨fun U _ _ => NoetherianSpace.isCompact _⟩

private theorem comap_id_ideal {R : CommRingCat.{u}} (I : Ideal R) :
    Ideal.comap (CommRingCat.Hom.hom (𝟙 R)) I = I := by
  ext x
  simp only [Ideal.mem_comap, CommRingCat.hom_id, RingHom.id_apply]

private theorem ker_comp_eqToHom {A : Scheme.{u}} {R : CommRingCat.{u}}
    {P Q : A.Opens} (e : P = Q) (φ : R ⟶ A.presheaf.obj (Opposite.op Q)) :
    RingHom.ker (CommRingCat.Hom.hom (φ ≫ A.presheaf.map (eqToHom e).op))
      = RingHom.ker φ.hom := by
  subst e
  simp

private theorem ker_comap_restrict {A B : Scheme.{u}} (m : A ⟶ B) [QuasiCompact m]
    (V : B.Opens) : m.ker.comap V.ι = (m ∣_ V).ker := by
  have : QuasiCompact (m ∣_ V) := inferInstance
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Hom.ker_apply,
    Scheme.Hom.ker_apply, morphismRestrict_app]
  refine Eq.trans ?_ (ker_comp_eqToHom _ _).symm
  simp
  exact comap_id_ideal _

private theorem quasiCompact_of_eq {A C : Scheme.{u}} {f g : A ⟶ C} (h : f = g)
    (hf : QuasiCompact g) : QuasiCompact f := by
  subst h
  exact hf

private theorem ker_le_ker_comp {A B C : Scheme.{u}} (a : A ⟶ B) (m : B ⟶ C)
    [QuasiCompact m] [QuasiCompact (a ≫ m)] : m.ker ≤ (a ≫ m).ker := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  intro x hx
  rw [RingHom.mem_ker] at hx
  have key : ((a ≫ m).app U.1).hom x = (a.app (m ⁻¹ᵁ U.1)).hom ((m.app U.1).hom x) :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ) x) (Scheme.Hom.comp_app a m U.1)
  refine RingHom.mem_ker.mpr ?_
  rw [key, hx]
  exact map_zero _

private theorem ker_eq_of_factor_both {A B C : Scheme.{u}} (u : A ⟶ C) (v : B ⟶ C)
    (hu : QuasiCompact u) (hWitness : QuasiCompact v) (a : A ⟶ B) (b : B ⟶ A)
    (ha : a ≫ v = u) (hb : b ≫ u = v) : u.ker = v.ker := by
  have := hu
  have := hWitness
  have h1 : QuasiCompact (a ≫ v) := quasiCompact_of_eq ha hu
  have h2 : QuasiCompact (b ≫ u) := quasiCompact_of_eq hb hWitness
  refine le_antisymm ?_ ?_
  · rw [← hb]
    exact ker_le_ker_comp b u
  · rw [← ha]
    exact ker_le_ker_comp a v

private theorem hom_apply_congr {A B : Scheme.{u}} {φ ψ : A ⟶ B} (h : φ = ψ) (x : ↥A) :
    φ x = ψ x := by rw [h]

private theorem mem_off_support_open_iff {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (z : ↥(T.subscheme)) :
    z ∈ ((offSupportOpen F T : (T.subscheme).Opens) : Set ↥(T.subscheme))
      ↔ T.subschemeι z ∉ ((F.support : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  rw [off_support_open_coe]
  exact Iff.rfl

private theorem subscheme_restrict_factor {Y : Scheme.{u}} (T : Y.IdealSheafData)
    (V : Y.Opens) :
    (∃ p : ((T.comap V.ι).subscheme) ⟶ (T.subschemeι ⁻¹ᵁ V).toScheme,
        p ≫ (T.subschemeι ∣_ V) = (T.comap V.ι).subschemeι) ∧
      (∃ q : (T.subschemeι ⁻¹ᵁ V).toScheme ⟶ ((T.comap V.ι).subscheme),
        q ≫ (T.comap V.ι).subschemeι = T.subschemeι ∣_ V) := by
  have : IsClosedImmersion (T.subschemeι ∣_ V) := inferInstance
  have hKer : (T.subschemeι ∣_ V).ker = ((T.comap V.ι).subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← ker_comap_restrict,
      Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨⟨IsClosedImmersion.lift (T.subschemeι ∣_ V) ((T.comap V.ι).subschemeι) hKer.le,
      by simp⟩,
    ⟨IsClosedImmersion.lift ((T.comap V.ι).subschemeι) (T.subschemeι ∣_ V) hKer.ge, by simp⟩⟩

private theorem exists_factor_to_restrict {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ a : (offSupportOpen (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
        (offSupportInclusion F T ⁻¹ᵁ V).toScheme,
      a ≫ (offSupportInclusion F T ∣_ V) = offSupportInclusion (F.comap V.ι) (T.comap V.ι) := by
  obtain ⟨⟨p, hp⟩, -⟩ := subscheme_restrict_factor T V
  have hCardLe : (Scheme.Opens.ι (offSupportOpen (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) ≫ T.subschemeι
      = offSupportInclusion (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι T.subschemeι V,
      ← Category.assoc p, hp, off_support_inclusion_def (F.comap V.ι) (T.comap V.ι), Category.assoc]
  have hRangeComp : Set.range ⇑(Scheme.Opens.ι (offSupportOpen (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      ⊆ Set.range ⇑(Scheme.Opens.ι (offSupportOpen F T)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, mem_off_support_open_iff]
    have hx : Scheme.Opens.ι (offSupportOpen (F.comap V.ι) (T.comap V.ι)) x
        ∈ ((offSupportOpen (F.comap V.ι) (T.comap V.ι) :
            ((T.comap V.ι).subscheme).Opens) : Set ↥((T.comap V.ι).subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : T.subschemeι
          ((Scheme.Opens.ι (offSupportOpen (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) x)
        = V.ι (offSupportInclusion (F.comap V.ι) (T.comap V.ι) x) := hom_apply_congr hCardLe x
    rw [key]
    intro hcon
    refine (mem_off_support_open_iff (F.comap V.ι) (T.comap V.ι) _).mp hx ?_
    rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_comap_iff]
    exact SetLike.mem_coe.mp hcon
  obtain ⟨c, hc⟩ : ∃ c : (offSupportOpen (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (offSupportOpen F T).toScheme,
      c ≫ Scheme.Opens.ι (offSupportOpen F T)
        = Scheme.Opens.ι (offSupportOpen (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (offSupportOpen F T))
      (Scheme.Opens.ι (offSupportOpen (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) hRangeComp, by simp⟩
  have hc' : c ≫ offSupportInclusion F T
      = offSupportInclusion (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    have h0 : (c ≫ Scheme.Opens.ι (offSupportOpen F T)) ≫ T.subschemeι
        = offSupportInclusion (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
      rw [hc]
      exact hCardLe
    rw [off_support_inclusion_def F T, ← Category.assoc]
    exact h0
  have hRangeSubset3 : Set.range ⇑c
      ⊆ Set.range ⇑(Scheme.Opens.ι (offSupportInclusion F T ⁻¹ᵁ V)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show offSupportInclusion F T (c x) ∈ ((V : Y.Opens) : Set ↥Y)
    have key : offSupportInclusion F T (c x)
        = V.ι (offSupportInclusion (F.comap V.ι) (T.comap V.ι) x) := hom_apply_congr hc' x
    rw [key, ← Scheme.Opens.range_ι]
    exact Set.mem_range_self _
  obtain ⟨a, ha⟩ : ∃ a : (offSupportOpen (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (offSupportInclusion F T ⁻¹ᵁ V).toScheme,
      a ≫ Scheme.Opens.ι (offSupportInclusion F T ⁻¹ᵁ V) = c :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (offSupportInclusion F T ⁻¹ᵁ V)) c hRangeSubset3, by simp⟩
  refine ⟨a, ?_⟩
  rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ha]
  exact hc'

private theorem exists_factor_from_restrict {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ b : (offSupportInclusion F T ⁻¹ᵁ V).toScheme ⟶
        (offSupportOpen (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ offSupportInclusion (F.comap V.ι) (T.comap V.ι) = offSupportInclusion F T ∣_ V := by
  obtain ⟨-, ⟨q, hq⟩⟩ := subscheme_restrict_factor T V
  have hInclusionRange : Set.range ⇑(Scheme.Opens.ι (offSupportInclusion F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (offSupportOpen F T))
      ⊆ Set.range ⇑(Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : Scheme.Opens.ι (offSupportInclusion F T ⁻¹ᵁ V) y
        ∈ ((offSupportInclusion F T ⁻¹ᵁ V : ((offSupportOpen F T).toScheme).Opens) :
            Set ↥((offSupportOpen F T).toScheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    exact hy
  obtain ⟨w, hw⟩ : ∃ w : (offSupportInclusion F T ⁻¹ᵁ V).toScheme ⟶
      (T.subschemeι ⁻¹ᵁ V).toScheme,
      w ≫ Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)
        = Scheme.Opens.ι (offSupportInclusion F T ⁻¹ᵁ V) ≫
            Scheme.Opens.ι (offSupportOpen F T) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      (Scheme.Opens.ι (offSupportInclusion F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (offSupportOpen F T)) hInclusionRange, by simp⟩
  have hRangeSub : Set.range ⇑(w ≫ q)
      ⊆ Set.range ⇑(Scheme.Opens.ι (offSupportOpen (F.comap V.ι) (T.comap V.ι))) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, mem_off_support_open_iff, SetLike.mem_coe,
      Scheme.IdealSheafData.mem_support_comap_iff]
    have hy : Scheme.Opens.ι (offSupportOpen F T)
          (Scheme.Opens.ι (offSupportInclusion F T ⁻¹ᵁ V) y)
        ∈ ((offSupportOpen F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : V.ι ((T.comap V.ι).subschemeι ((w ≫ q) y))
        = T.subschemeι (Scheme.Opens.ι (offSupportOpen F T)
            (Scheme.Opens.ι (offSupportInclusion F T ⁻¹ᵁ V) y)) := by
      have e1 : (T.comap V.ι).subschemeι ((w ≫ q) y) = (T.subschemeι ∣_ V) (w y) :=
        hom_apply_congr hq (w y)
      have e2 : V.ι ((T.subschemeι ∣_ V) (w y))
          = T.subschemeι (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)) :=
        hom_apply_congr (morphismRestrict_ι T.subschemeι V) (w y)
      have e3 : Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)
          = Scheme.Opens.ι (offSupportOpen F T)
              (Scheme.Opens.ι (offSupportInclusion F T ⁻¹ᵁ V) y) :=
        hom_apply_congr hw y
      rw [e1, e2, e3]
    rw [key]
    exact (mem_off_support_open_iff F T _).mp hy
  obtain ⟨b, hNonneg6⟩ : ∃ b : (offSupportInclusion F T ⁻¹ᵁ V).toScheme ⟶
      (offSupportOpen (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ Scheme.Opens.ι (offSupportOpen (F.comap V.ι) (T.comap V.ι)) = w ≫ q :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (offSupportOpen (F.comap V.ι) (T.comap V.ι)))
      (w ≫ q) hRangeSub, by simp⟩
  have hb' : (w ≫ q) ≫ ((T.comap V.ι).subschemeι ≫ V.ι)
      = Scheme.Opens.ι (offSupportInclusion F T ⁻¹ᵁ V) ≫
          (Scheme.Opens.ι (offSupportOpen F T) ≫ T.subschemeι) := by
    rw [Category.assoc, ← Category.assoc q, hq, morphismRestrict_ι, ← Category.assoc w, hw,
      Category.assoc]
  refine ⟨b, ?_⟩
  rw [← cancel_mono V.ι, off_support_inclusion_def (F.comap V.ι) (T.comap V.ι),
    ← Category.assoc b, hNonneg6, Category.assoc, morphismRestrict_ι]
  exact hb'

theorem restrict_saturated_ideal {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (offSupportInclusion F T)] (V : Y.Opens) :
    restrictIdeal2 (saturatedIdeal F T) V = saturatedIdeal (restrictIdeal2 F V) (restrictIdeal2 T V) := by
  have hRestrict9 := quasiCompact_restrict_off_support F T V
  rw [restrict_ideal_eq_comap, saturated_ideal_def, ker_comap_restrict, saturated_ideal_def]
  obtain ⟨a, ha⟩ := exists_factor_to_restrict F T V
  obtain ⟨b, hb⟩ := exists_factor_from_restrict F T V
  exact ker_eq_of_factor_both _ _ inferInstance hRestrict9 b a hb ha

private theorem mem_basic_open_iff_not_mem_prime {Y : Scheme.{u}} (V : Y.affineOpens)
    (t : Γ(Y, V.1)) {x : ↥Y} (hx : x ∈ V.1) :
    x ∈ Y.basicOpen t ↔ t ∉ (V.2.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) = x := V.2.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (V.2.primeIdealOf ⟨x, hx⟩) ∈ V.2.fromSpec ⁻¹ᵁ Y.basicOpen t ↔ x ∈ Y.basicOpen t := by
    constructor
    · intro h
      rw [← h1]
      exact h
    · intro h
      show V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) ∈ Y.basicOpen t
      rw [h1]
      exact h
  rw [← h2, V.2.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen t _

private theorem support_compl_inf_eq_basicOpen {Y : Scheme.{u}} (F : Y.IdealSheafData)
    (V : Y.affineOpens) (t : Γ(Y, V.1)) (ht : F.ideal V = Ideal.span {t}) :
    F.support.compl ⊓ V.1 = Y.basicOpen t := by
  have key : ∀ (x : ↥Y), x ∈ V.1 → (x ∈ F.support ↔ x ∉ Y.basicOpen t) := by
    intro x hx
    rw [F.mem_support_iff_of_mem hx, ht, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (Y.basicOpen_le t))
  · have hx1 : x ∈ F.support.compl := hx.1
    have hx2 : x ∈ V.1 := hx.2
    by_contra hb
    exact hx1 ((key x hx2).mpr hb)
  · exact fun hs => ((key x (Y.basicOpen_le t hx)).mp hs) hx

private theorem image_preimage_le {S : Scheme.{u}} (W V' : S.Opens) :
    Scheme.Opens.ι W ''ᵁ (Scheme.Opens.ι W ⁻¹ᵁ V') ≤ V' := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_le_right

private theorem restrict_eq_zero_iff_of_eq {S : Scheme.{u}} {A B P : S.Opens} (e : A = B) (hA : A ≤ P)
    (hB : B ≤ P) (z : Γ(S, P)) :
    ((S.presheaf.map (homOfLE hA).op).hom z = 0) ↔
      ((S.presheaf.map (homOfLE hB).op).hom z = 0) := by
  subst e
  rfl

private theorem restrict_basicOpen_eq_zero_iff {S : Scheme.{u}} {P : S.Opens} (hP : IsAffineOpen P)
    (s y : Γ(S, P)) :
    (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom y = 0 ↔ ∃ n : ℕ, s ^ n * y = 0 := by
  have := hP.isLocalization_basicOpen s
  have halg : ∀ z : Γ(S, P), algebraMap Γ(S, P) Γ(S, S.basicOpen s) z
      = (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom z := fun _ => rfl
  rw [← halg y]
  constructor
  · intro hy
    have h0 : algebraMap Γ(S, P) Γ(S, S.basicOpen s) y
        = algebraMap Γ(S, P) Γ(S, S.basicOpen s) 0 := by
      rw [map_zero]
      exact hy
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s)
      Γ(S, S.basicOpen s)).mp h0
    obtain ⟨n, hn⟩ := c.2
    refine ⟨n, ?_⟩
    rw [mul_zero] at hc
    rw [← hn] at hc
    exact hc
  · rintro ⟨n, hn⟩
    have hu : IsUnit (algebraMap Γ(S, P) Γ(S, S.basicOpen s) s) :=
      IsLocalization.map_units (M := Submonoid.powers s) Γ(S, S.basicOpen s)
        ⟨s, Submonoid.mem_powers s⟩
    have h2 := congrArg (algebraMap Γ(S, P) Γ(S, S.basicOpen s)) hn
    rw [map_mul, map_pow, map_zero] at h2
    obtain ⟨v, hWitness⟩ := hu.pow n
    have h4 : (v : Γ(S, S.basicOpen s)) * algebraMap Γ(S, P) Γ(S, S.basicOpen s) y = 0 := by
      rw [hWitness]
      exact h2
    have h5 := congrArg
      (fun z => ((v⁻¹ : (Γ(S, S.basicOpen s))ˣ) : Γ(S, S.basicOpen s)) * z) h4
    simpa using h5

private theorem ker_subscheme_app_eq_ideal2 {Y : Scheme.{u}} (T : Y.IdealSheafData) (U : Y.affineOpens) :
    RingHom.ker ((T.subschemeι.app U.1)).hom = T.ideal U := by
  have : QuasiCompact T.subschemeι := inferInstance
  rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]

theorem mem_saturated_ideal_iff {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (offSupportInclusion F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (f : Γ(Y, V.1)) :
    f ∈ (saturatedIdeal F T).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
  have hAffinePre : IsAffineOpen (T.subschemeι ⁻¹ᵁ V.1) := V.2.preimage T.subschemeι
  have hRestriction3 : Scheme.Opens.ι (offSupportOpen F T) ''ᵁ
        (Scheme.Opens.ι (offSupportOpen F T) ⁻¹ᵁ (T.subschemeι ⁻¹ᵁ V.1)) =
      T.subscheme.basicOpen ((T.subschemeι.app V.1).hom t) := by
    have h1 : (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1)
        = T.subschemeι ⁻¹ᵁ (F.support.compl ⊓ V.1) := rfl
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    show (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1) = _
    rw [h1, support_compl_inf_eq_basicOpen F V t ht, Scheme.preimage_basicOpen]
  have hEq2 : ∀ z : Γ(T.subscheme, T.subschemeι ⁻¹ᵁ V.1),
      ((Scheme.Opens.ι (offSupportOpen F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z = 0 ↔
      (T.subscheme.presheaf.map (homOfLE
        (T.subscheme.basicOpen_le ((T.subschemeι.app V.1).hom t))).op).hom z = 0 := by
    intro z
    have e1 : ((Scheme.Opens.ι (offSupportOpen F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z
        = (T.subscheme.presheaf.map (homOfLE
            (image_preimage_le (offSupportOpen F T) (T.subschemeι ⁻¹ᵁ V.1))).op).hom z := rfl
    rw [e1]
    exact restrict_eq_zero_iff_of_eq hRestriction3 _ _ z
  have hS : f ∈ (saturatedIdeal F T).ideal V ↔ ((offSupportInclusion F T).app V.1).hom f = 0 := by
    rw [saturated_ideal_def, Scheme.Hom.ker_apply]
    exact RingHom.mem_ker
  have hT : ∀ a : Γ(Y, V.1), a ∈ T.ideal V ↔ (T.subschemeι.app V.1).hom a = 0 := by
    intro a
    rw [← ker_subscheme_app_eq_ideal2 T V]
    exact RingHom.mem_ker
  have hmul : ∀ (n : ℕ) (a : Γ(Y, V.1)),
      (T.subschemeι.app V.1).hom (t ^ n * a)
        = ((T.subschemeι.app V.1).hom t) ^ n * ((T.subschemeι.app V.1).hom a) := by
    intro n a
    rw [map_mul, map_pow]
  have main : ((Scheme.Opens.ι (offSupportOpen F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom
      ((T.subschemeι.app V.1).hom f) = 0 ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
    rw [hEq2 ((T.subschemeι.app V.1).hom f),
      restrict_basicOpen_eq_zero_iff hAffinePre ((T.subschemeι.app V.1).hom t)
        ((T.subschemeι.app V.1).hom f)]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, (hT _).mpr ?_⟩
      rw [hmul]
      exact hn
    · rintro ⟨n, hn⟩
      have h := (hT _).mp hn
      rw [hmul] at h
      exact ⟨n, h⟩
  exact hS.trans main

theorem saturated_ideal_eq_of_factor {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (offSupportInclusion F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (J : Ideal Γ(Y, V.1))
    (hTAux4 : T.ideal V = Ideal.span {t} * J)
    (hIndexJ : ∀ g : Γ(Y, V.1), t * g ∈ J → g ∈ J) :
    (saturatedIdeal F T).ideal V = J := by
  have hsub : Ideal.span {t} * J ≤ J :=
    Ideal.mul_le.2 (fun r _ s hs => J.mul_mem_left r hs)
  have hCompare2 : ∀ (n : ℕ) (g : Γ(Y, V.1)), t ^ n * g ∈ J → g ∈ J := by
    intro n
    induction n with
    | zero =>
        intro g hg
        simpa using hg
    | succ m ih =>
        intro g hg
        refine hIndexJ g (ih (t * g) ?_)
        have hrw : t ^ m * (t * g) = t ^ (m + 1) * g := by ring
        rw [hrw]
        exact hg
  ext f
  rw [mem_saturated_ideal_iff F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    rw [hTAux4] at hn
    exact hCompare2 n f (hsub hn)
  · intro hf
    refine ⟨1, ?_⟩
    rw [hTAux4, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hf

theorem saturated_ideal_eq_top_of_pow_le {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (offSupportInclusion F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ T.ideal V) :
    (saturatedIdeal F T).ideal V = ⊤ := by
  have htm : t ^ m ∈ T.ideal V := hm (Ideal.mem_span_singleton_self _)
  rw [Ideal.eq_top_iff_one, mem_saturated_ideal_iff F T V t ht 1]
  exact ⟨m, by simpa using htm⟩

theorem saturated_ideal_eq_of_isUnit {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (offSupportInclusion F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (saturatedIdeal F T).ideal V = T.ideal V := by
  ext f
  rw [mem_saturated_ideal_iff F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    exact ((T.ideal V).unit_mul_mem_iff_mem (hu.pow n)).mp hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

theorem strict_transform_congr {X X' X₁ : Scheme.{u}} (π : X₁ ⟶ X) (π' : X₁ ⟶ X')
    (Z D : X.IdealSheafData) (Z' D' : X'.IdealSheafData)
    (hDataZ : Z.comap π = Z'.comap π') (hD : D.comap π = D'.comap π') :
    strictTransformIdeal π Z D = strictTransformIdeal π' Z' D' := by
  rw [strict_transform_eq_saturated π Z D, strict_transform_eq_saturated π' Z' D', hDataZ, hD]

theorem strict_transform_comp_open {X V' : Scheme.{u}} (U : X.Opens) (g : V' ⟶ U.toScheme)
    (Z D : X.IdealSheafData) :
    strictTransformIdeal (g ≫ U.ι) Z D = strictTransformIdeal g (restrictIdeal2 Z U) (restrictIdeal2 D U) := by
  refine strict_transform_congr (g ≫ U.ι) g Z D (restrictIdeal2 Z U)
    (restrictIdeal2 D U) ?_ ?_
  · simp [restrict_ideal_eq_comap, Scheme.IdealSheafData.comap_comp]
  · simp [restrict_ideal_eq_comap, Scheme.IdealSheafData.comap_comp]

theorem restrict_strict_transform {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z D)] (V : X₁.Opens) :
    restrictIdeal2 (strictTransformIdeal π Z D) V = strictTransformIdeal (V.ι ≫ π) Z D := by
  have hqc : QuasiCompact (offSupportInclusion (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (offCenterInclusion π Z D))
  rw [strict_transform_eq_saturated π Z D, strict_transform_eq_saturated (V.ι ≫ π) Z D,
    restrict_saturated_ideal (Z.comap π) (D.comap π) V, restrict_ideal_eq_comap, restrict_ideal_eq_comap,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem quasiCompact_off_support_congr {Y : Scheme.{u}}
    {F F' T T' : Y.IdealSheafData} (hF : F = F') (hT : T = T')
    (h : QuasiCompact (offSupportInclusion F T)) :
    QuasiCompact (offSupportInclusion F' T') := by
  subst hF
  subst hT
  exact h

theorem quasiCompact_off_center_restrict {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z D)] (V : X₁.Opens) :
    QuasiCompact (offCenterInclusion (V.ι ≫ π) Z D) := by
  have hqc : QuasiCompact (offSupportInclusion (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (offCenterInclusion π Z D))
  have h2 : QuasiCompact (offSupportInclusion (restrictIdeal2 (Z.comap π) V)
      (restrictIdeal2 (D.comap π) V)) :=
    quasiCompact_restrict_off_support (Z.comap π) (D.comap π) V
  have hDataZ : restrictIdeal2 (Z.comap π) V = Z.comap (V.ι ≫ π) := by
    rw [restrict_ideal_eq_comap, Scheme.IdealSheafData.comap_comp]
  have hD : restrictIdeal2 (D.comap π) V = D.comap (V.ι ≫ π) := by
    rw [restrict_ideal_eq_comap, Scheme.IdealSheafData.comap_comp]
  show QuasiCompact (offSupportInclusion (Z.comap (V.ι ≫ π)) (D.comap (V.ι ≫ π)))
  exact quasiCompact_off_support_congr hDataZ hD h2

theorem mem_strict_transform_iff {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z D)] (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1)) :
    f ∈ (strictTransformIdeal π Z D).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ (D.comap π).ideal V := by
  have hqc : QuasiCompact (offSupportInclusion (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (offCenterInclusion π Z D))
  rw [strict_transform_eq_saturated π Z D]
  exact mem_saturated_ideal_iff (Z.comap π) (D.comap π) V t ht f

theorem strict_transform_eq_of_isUnit {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (strictTransformIdeal π Z D).ideal V = (D.comap π).ideal V := by
  have hqc : QuasiCompact (offSupportInclusion (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (offCenterInclusion π Z D))
  rw [strict_transform_eq_saturated π Z D]
  exact saturated_ideal_eq_of_isUnit (Z.comap π) (D.comap π) V t ht hu

theorem strict_transform_eq_of_factor {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (J : Ideal Γ(X₁, V.1))
    (hFactor42 : (D.comap π).ideal V = Ideal.span {t} * J)
    (hIndexJ : ∀ g : Γ(X₁, V.1), t * g ∈ J → g ∈ J) :
    (strictTransformIdeal π Z D).ideal V = J := by
  have hqc : QuasiCompact (offSupportInclusion (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (offCenterInclusion π Z D))
  rw [strict_transform_eq_saturated π Z D]
  exact saturated_ideal_eq_of_factor (Z.comap π) (D.comap π) V t ht J hFactor42 hIndexJ

theorem strict_transform_eq_top_of_pow_le {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ (D.comap π).ideal V) :
    (strictTransformIdeal π Z D).ideal V = ⊤ := by
  have hqc : QuasiCompact (offSupportInclusion (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (offCenterInclusion π Z D))
  rw [strict_transform_eq_saturated π Z D]
  exact saturated_ideal_eq_top_of_pow_le (Z.comap π) (D.comap π) V t ht m hm

theorem quasi_compact_off_center_inclusion2 {X X₁ : Scheme.{u}}
    [NoetherianSpace X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    QuasiCompact (offCenterInclusion π Z D) := by
  show QuasiCompact (offSupportInclusion (Z.comap π) (D.comap π))
  exact quasiCompact_off_support_noetherian (Z.comap π) (D.comap π)

end SchemeGeometry
