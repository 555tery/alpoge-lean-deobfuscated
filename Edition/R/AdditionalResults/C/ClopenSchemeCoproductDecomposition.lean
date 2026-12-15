/- Reading edition
Identifies clopen pieces of reduced schemes with their vanishing subschemes and glues
complementary open immersions to exhibit a scheme as their coproduct.
-/

import Mathlib

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Opens

theorem isClosedImmersion_of_closed {X : Scheme.{u}} (U : X.Opens)
    (hU : IsClosed (U : Set X)) : IsClosedImmersion U.ι :=
  IsClosedImmersion.of_isPreimmersion U.ι (by rw [U.range_ι]; exact hU)

end AlgebraicGeometry.Scheme.Opens

namespace SchemeGeometry

private theorem exists_vanishing_iso_of_coe_eq {X : Scheme} [IsReduced X]
    (C : X.Opens) (Z : Closeds X) (hDataZ : (Z : Set X) = (C : Set X)) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ≅ C.toScheme,
      e.hom ≫ C.ι = (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
  have hClosed : IsClosed (C : Set X) := by rw [← hDataZ]; exact Z.2
  have : IsClosedImmersion C.ι :=
    IsClosedImmersion.of_isPreimmersion C.ι (by rw [C.range_ι]; exact hClosed)
  have hSupportSet : ((Scheme.Hom.ker C.ι).support : Set X) = (Z : Set X) := by
    rw [Scheme.Hom.support_ker, C.range_ι, hClosed.closure_eq]
    exact hDataZ.symm
  have hKerSupport : (Scheme.Hom.ker C.ι).support = Z := TopologicalSpace.Closeds.ext hSupportSet
  have hVanishRadical : Scheme.IdealSheafData.vanishingIdeal Z = (Scheme.Hom.ker C.ι).radical := by
    rw [← hKerSupport]
    exact Scheme.IdealSheafData.vanishingIdeal_support
  have hsupp : (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := by
    rw [hVanishRadical, Scheme.IdealSheafData.support_radical]
    exact hKerSupport
  have hrange :
      Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = (C : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
    exact hDataZ
  have hle : Scheme.Hom.ker C.ι ≤
      Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hVanishRadical]
    exact Scheme.IdealSheafData.le_radical _
  let φ : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ⟶ C.toScheme :=
    IsClosedImmersion.lift C.ι (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι hle
  have hφ : φ ≫ C.ι = (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι :=
    IsClosedImmersion.lift_fac _ _ hle
  have hSubschemeComm : ∀ x, ⇑C.ι (⇑φ x) =
      ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι x := by
    intro x
    rw [← hφ]
    simp
  have hinj : Function.Injective ⇑C.ι := C.ι.isOpenEmbedding.injective
  have hsurj : Function.Surjective ⇑φ := by
    intro y
    have hy : ⇑C.ι y ∈ Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
      rw [hrange, ← C.range_ι]
      exact Set.mem_range_self y
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, hinj ?_⟩
    rw [hSubschemeComm x]
    exact hx
  have : IsPreimmersion (φ ≫ C.ι) := by rw [hφ]; infer_instance
  have : IsPreimmersion φ := IsPreimmersion.of_comp φ C.ι
  have : IsClosedImmersion φ :=
    IsClosedImmersion.of_isPreimmersion φ (by rw [hsurj.range_eq]; exact isClosed_univ)
  have hKerBot : Scheme.Hom.ker φ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, hsurj.range_eq, closure_univ]
    simp
  have : IsIso φ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hKerBot
  exact ⟨asIso φ, hφ⟩

theorem exists_vanishing_iso_of_isClosed
    {X : Scheme} [IsReduced X] (C : X.Opens) (hC : IsClosed (C : Set X)) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal
        (⟨(C : Set X), hC⟩ : TopologicalSpace.Closeds X)).subscheme ≅ C.toScheme,
      e.hom ≫ C.ι =
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨(C : Set X), hC⟩ : TopologicalSpace.Closeds X)).subschemeι :=
  exists_vanishing_iso_of_coe_eq C _ rfl

def clopenComplement {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) : X.Opens :=
  ⟨(C : Set X)ᶜ, hC.isOpen_compl⟩

@[simp]
theorem coe_clopenComplement {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    ((clopenComplement C hC : X.Opens) : Set X) = (C : Set X)ᶜ := rfl

theorem sup_clopenComplement_eq_top {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    C ⊔ clopenComplement C hC = ⊤ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_sup, coe_clopenComplement, TopologicalSpace.Opens.coe_top]
  exact Set.union_compl_self _

theorem inf_clopenComplement_eq_bot {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    C ⊓ clopenComplement C hC = ⊥ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_inf, coe_clopenComplement, TopologicalSpace.Opens.coe_bot]
  exact Set.inter_compl_self _

private theorem hom_ext_of_isEmpty {W Y : Scheme} (hW : IsEmpty ↥W) (f g : W ⟶ Y) : f = g := by
  have := hW
  exact Limits.IsInitial.hom_ext isInitialOfIsEmpty f g

private theorem isEmpty_pullback_of_disjoint {X : Scheme} (C U : X.Opens)
    (h : Disjoint (C : Set X) (U : Set X)) :
    IsEmpty ↥(Limits.pullback C.ι U.ι) := by
  refine ⟨fun w => ?_⟩
  have hPointEq : ⇑(Limits.pullback.fst C.ι U.ι ≫ C.ι) w
      = ⇑(Limits.pullback.snd C.ι U.ι ≫ U.ι) w :=
    congrArg (fun m : (Limits.pullback C.ι U.ι ⟶ X) => ⇑m w) Limits.pullback.condition
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hPointEq
  have h1 : ⇑C.ι (⇑(Limits.pullback.fst C.ι U.ι) w) ∈ (C : Set X) := by
    rw [← C.range_ι]
    exact Set.mem_range_self _
  have h2 : ⇑U.ι (⇑(Limits.pullback.snd C.ι U.ι) w) ∈ (U : Set X) := by
    rw [← U.range_ι]
    exact Set.mem_range_self _
  rw [← hPointEq] at h2
  exact Set.disjoint_left.mp h h1 h2

private def binaryOpens {X : Scheme} (C U : X.Opens) : Bool → X.Opens
  | true => C
  | false => U

private theorem binaryOpens_cover {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤) :
    ∀ x : ↥X, ∃ (b : Bool) (y : ↥(binaryOpens C U b).toScheme), ⇑(binaryOpens C U b).ι y = x := by
  intro x
  have h : ((C : Set X) ∪ (U : Set X)) = (Set.univ : Set X) := by
    have h0 : ((C ⊔ U : X.Opens) : Set X) = ((⊤ : X.Opens) : Set X) := by rw [hsup]
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top] at h0
    exact h0
  have hx : x ∈ (C : Set X) ∪ (U : Set X) := by rw [h]; trivial
  rcases hx with hx | hx
  · have hx' : x ∈ Set.range ⇑C.ι := by rw [C.range_ι]; exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨true, y, hy⟩
  · have hx' : x ∈ Set.range ⇑U.ι := by rw [U.range_ι]; exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨false, y, hy⟩

private noncomputable def binaryOpenCover {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤) :
    X.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => (binaryOpens C U b).toScheme)
    (fun b => (binaryOpens C U b).ι) (binaryOpens_cover C U hsup)

private noncomputable def binaryCoprodInclusion {X : Scheme} (C U : X.Opens) :
    ∀ b : Bool, (binaryOpens C U b).toScheme ⟶ (C.toScheme ⨿ U.toScheme)
  | true => Limits.coprod.inl
  | false => Limits.coprod.inr

private theorem binaryCoprodInclusion_compatible {X : Scheme} (C U : X.Opens) (hinf : C ⊓ U = ⊥) :
    ∀ b b' : Bool,
      Limits.pullback.fst (binaryOpens C U b).ι (binaryOpens C U b').ι ≫ binaryCoprodInclusion C U b
        = Limits.pullback.snd (binaryOpens C U b).ι (binaryOpens C U b').ι ≫ binaryCoprodInclusion C U b' := by
  have h0 : ((C ⊓ U : X.Opens) : Set X) = ((⊥ : X.Opens) : Set X) := by rw [hinf]
  rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot] at h0
  have hdisj : Disjoint (C : Set X) (U : Set X) := Set.disjoint_iff_inter_eq_empty.mpr h0
  intro b b'
  cases b <;> cases b'
  · show Limits.pullback.fst U.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
      = Limits.pullback.snd U.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
    have h : Limits.pullback.fst U.ι U.ι = Limits.pullback.snd U.ι U.ι :=
      (cancel_mono U.ι).mp Limits.pullback.condition
    rw [h]
  · show Limits.pullback.fst U.ι C.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
      = Limits.pullback.snd U.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
    exact hom_ext_of_isEmpty (isEmpty_pullback_of_disjoint U C hdisj.symm) _ _
  · show Limits.pullback.fst C.ι U.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
      = Limits.pullback.snd C.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
    exact hom_ext_of_isEmpty (isEmpty_pullback_of_disjoint C U hdisj) _ _
  · show Limits.pullback.fst C.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
      = Limits.pullback.snd C.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
    have h : Limits.pullback.fst C.ι C.ι = Limits.pullback.snd C.ι C.ι :=
      (cancel_mono C.ι).mp Limits.pullback.condition
    rw [h]

private noncomputable def glueCoprodInclusions {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤)
    (hinf : C ⊓ U = ⊥) : X ⟶ (C.toScheme ⨿ U.toScheme) :=
  (binaryOpenCover C U hsup).glueMorphisms (binaryCoprodInclusion C U) (binaryCoprodInclusion_compatible C U hinf)

theorem isIso_coprod_desc_of_disjoint_cover {X : Scheme} (C U : X.Opens)
    (hsup : C ⊔ U = ⊤) (hinf : C ⊓ U = ⊥) :
    IsIso (Limits.coprod.desc C.ι U.ι) := by
  have hC : C.ι ≫ glueCoprodInclusions C U hsup hinf = Limits.coprod.inl :=
    (binaryOpenCover C U hsup).ι_glueMorphisms (binaryCoprodInclusion C U) (binaryCoprodInclusion_compatible C U hinf) true
  have hU : U.ι ≫ glueCoprodInclusions C U hsup hinf = Limits.coprod.inr :=
    (binaryOpenCover C U hsup).ι_glueMorphisms (binaryCoprodInclusion C U) (binaryCoprodInclusion_compatible C U hinf) false
  refine ⟨⟨glueCoprodInclusions C U hsup hinf, ?_, ?_⟩⟩
  · apply Limits.coprod.hom_ext
    · rw [← Category.assoc, Limits.coprod.inl_desc, hC, Category.comp_id]
    · rw [← Category.assoc, Limits.coprod.inr_desc, hU, Category.comp_id]
  · apply (binaryOpenCover C U hsup).hom_ext
    have hDescComp : ∀ b : Bool,
        (binaryOpens C U b).ι ≫ (glueCoprodInclusions C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι)
          = (binaryOpens C U b).ι ≫ 𝟙 X := by
      intro b
      cases b
      · show U.ι ≫ (glueCoprodInclusions C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι) = U.ι ≫ 𝟙 X
        rw [← Category.assoc, hU, Limits.coprod.inr_desc, Category.comp_id]
      · show C.ι ≫ (glueCoprodInclusions C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι) = C.ι ≫ 𝟙 X
        rw [← Category.assoc, hC, Limits.coprod.inl_desc, Category.comp_id]
    exact hDescComp

theorem isIso_coprod_desc_clopenComplement {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    IsIso (Limits.coprod.desc C.ι (clopenComplement C hC).ι) :=
  isIso_coprod_desc_of_disjoint_cover C (clopenComplement C hC) (sup_clopenComplement_eq_top C hC) (inf_clopenComplement_eq_bot C hC)

theorem exists_coprod_iso_of_disjoint_cover {X : Scheme} (C U : X.Opens)
    (hsup : C ⊔ U = ⊤) (hinf : C ⊓ U = ⊥) :
    ∃ e : (C.toScheme ⨿ U.toScheme) ≅ X, e.hom = Limits.coprod.desc C.ι U.ι :=
  ⟨@asIso _ _ _ _ _ (isIso_coprod_desc_of_disjoint_cover C U hsup hinf), rfl⟩

theorem isIso_coprod_desc_of_isCompl {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    IsIso (Limits.coprod.desc U.ι V.ι) :=
  isIso_coprod_desc_of_disjoint_cover U V h.sup_eq_top h.inf_eq_bot

theorem exists_coprod_iso_of_isCompl {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    ∃ e : (U.toScheme ⨿ V.toScheme) ≅ X, e.hom = Limits.coprod.desc U.ι V.ι :=
  exists_coprod_iso_of_disjoint_cover U V h.sup_eq_top h.inf_eq_bot

theorem exists_iso_coprod_of_isCompl {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    ∃ e : X ≅ (U.toScheme ⨿ V.toScheme),
      e.inv = Limits.coprod.desc U.ι V.ι ∧ U.ι ≫ e.hom = Limits.coprod.inl ∧
        V.ι ≫ e.hom = Limits.coprod.inr := by
  obtain ⟨e, he⟩ := exists_coprod_iso_of_isCompl U V h
  refine ⟨e.symm, he, ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.comp_inv_eq, he, Limits.coprod.inl_desc]
  · rw [Iso.symm_hom, Iso.comp_inv_eq, he, Limits.coprod.inr_desc]

end SchemeGeometry
