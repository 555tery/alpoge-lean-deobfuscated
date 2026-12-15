/- Reading edition
Reduces agreement of blowup lifts on a residual subscheme to affine calculations and glues
the resulting equalities over an open cover.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.R.ReesBlowupUniversalProperty
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.R.ReesBlowupIdealOnAffineCharts
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.B.BlowupLiftAgreementModuloIdeals
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem mul_le_right3 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [Scheme.IdealSheafData.le_def]
  intro V
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_inf.trans inf_le_right

private theorem cancel_open_inclusion {X : Scheme.{u}} (U : X.Opens) {W : Scheme.{u}}
    {a b : W ⟶ U.toScheme} (h : a ≫ U.ι = b ≫ U.ι) : a = b := by
  have : Mono U.ι := inferInstance
  exact (cancel_mono U.ι).mp h

private theorem hom_ext_of_open_cover {X Y : Scheme.{u}} {ι : Type u} (W : ι → X.Opens)
    (hW : ∀ x : ↥X, ∃ i, x ∈ W i) (a b : X ⟶ Y)
    (h : ∀ i, (W i).ι ≫ a = (W i).ι ≫ b) : a = b := by
  refine (Scheme.Cover.mkOfCovers ι (fun i => (W i).toScheme) (fun i => (W i).ι) ?_ ?_).hom_ext
    a b ?_
  · intro x
    obtain ⟨i, hi⟩ := hW x
    have hx : x ∈ Set.range ⇑(W i).ι := by
      rw [Scheme.Opens.range_ι]
      exact hi
    obtain ⟨y, hy⟩ := hx
    exact ⟨i, y, hy⟩
  · intro i
    infer_instance
  · intro i
    exact h i

private theorem exists_spec_iso_of_affine_open {P : Scheme.{u}} {U : P.Opens}
    (hU : IsAffineOpen U) :
    ∃ (R : Type u) (_ : CommRing R), Nonempty (U.toScheme ≅ Spec (CommRingCat.of R)) :=
  ⟨↥Γ(P, U), inferInstance, ⟨hU.isoSpec⟩⟩

theorem comap_mul_of_open_immersion {X U : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    (I J : X.IdealSheafData) :
    (I * J).comap f = I.comap f * J.comap f := by
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  have hV : IsAffineOpen (f ''ᵁ (V : U.Opens)) := V.2.image_of_isOpenImmersion f
  have he : (V : U.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : U.Opens)) := by
    simp [Scheme.Hom.preimage_image_eq]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [Scheme.IdealSheafData.comap_ideal_eq_map I f ⟨_, hV⟩ V he,
    Scheme.IdealSheafData.comap_ideal_eq_map J f ⟨_, hV⟩ V he,
    Scheme.IdealSheafData.comap_ideal_eq_map (I * J) f ⟨_, hV⟩ V he]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [Ideal.map_mul]

theorem exists_spec_ideal_sheaf (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ J : Ideal R, specIdealSheaf J = I := by
  refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩), ?_⟩
  have h := (Scheme.IdealSheafData.equivOfIsAffine
      (X := Spec (CommRingCat.of R))).symm_apply_apply I
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at h
  rw [spec_ideal_sheaf_def, Ideal.map_map, ← CommRingCat.hom_comp,
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  exact h

theorem subscheme_agreement_comap {X Y P : Scheme.{u}} (f : X ⟶ Y) (u v : Y ⟶ P)
    (𝔟 : Y.IdealSheafData) (hAgree : 𝔟.subschemeι ≫ u = 𝔟.subschemeι ≫ v) :
    (𝔟.comap f).subschemeι ≫ f ≫ u = (𝔟.comap f).subschemeι ≫ f ≫ v := by
  obtain ⟨t, ht⟩ : ∃ t : (𝔟.comap f).subscheme ⟶ 𝔟.subscheme,
      (𝔟.comap f).subschemeι ≫ f = t ≫ 𝔟.subschemeι :=
    ⟨(𝔟.comapIso f).hom ≫ Limits.pullback.snd f 𝔟.subschemeι, by
      rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
        Scheme.IdealSheafData.comapIso_hom_fst]⟩
  calc (𝔟.comap f).subschemeι ≫ f ≫ u
      = t ≫ 𝔟.subschemeι ≫ u := by rw [← Category.assoc, ht, Category.assoc]
    _ = t ≫ 𝔟.subschemeι ≫ v := by rw [hAgree]
    _ = (𝔟.comap f).subschemeι ≫ f ≫ v := by rw [← Category.assoc, ← ht, Category.assoc]

theorem subscheme_agreement_of_product {V V₁ P : Scheme.{u}} (f : V₁ ⟶ V) (u v : V ⟶ P)
    (𝔟 : V.IdealSheafData) (hAgree : 𝔟.subschemeι ≫ u = 𝔟.subschemeι ≫ v)
    (e residualIdeal : V₁.IdealSheafData) (hmul : e * residualIdeal = 𝔟.comap f) :
    residualIdeal.subschemeι ≫ f ≫ u = residualIdeal.subschemeι ≫ f ≫ v := by
  have hle : 𝔟.comap f ≤ residualIdeal := by
    rw [← hmul]
    exact mul_le_right3 e residualIdeal
  obtain ⟨t, ht⟩ : ∃ t : residualIdeal.subscheme ⟶ (𝔟.comap f).subscheme,
      t ≫ (𝔟.comap f).subschemeι = residualIdeal.subschemeι :=
    ⟨Scheme.IdealSheafData.inclusion hle, Scheme.IdealSheafData.inclusion_subschemeι hle⟩
  have h3 := subscheme_agreement_comap f u v 𝔟 hAgree
  calc residualIdeal.subschemeι ≫ f ≫ u
      = (t ≫ (𝔟.comap f).subschemeι) ≫ f ≫ u := by rw [ht]
    _ = t ≫ ((𝔟.comap f).subschemeι ≫ f ≫ u) := by rw [Category.assoc]
    _ = t ≫ ((𝔟.comap f).subschemeι ≫ f ≫ v) := by rw [h3]
    _ = (t ≫ (𝔟.comap f).subschemeι) ≫ f ≫ v := by rw [Category.assoc]
    _ = residualIdeal.subschemeι ≫ f ≫ v := by rw [ht]

theorem blowup_lift_agreement_spec {R : Type u} [CommRing R] {B W : Scheme.{u}}
    (p : B ⟶ Spec (CommRingCat.of R)) (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hp : isBlowup p J) (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 residualIdeal : W.IdealSheafData)
    (hAgree : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hComapEq10 : J.comap ρ = J.comap ρ')
    (hCartier2 : isEffectiveCartierIdeal (J.comap ρ))
    (hfac : J.comap ρ * residualIdeal = 𝔞)
    (h h' : W ⟶ B) (hh : h ≫ p = ρ) (hh' : h' ≫ p = ρ') :
    residualIdeal.subschemeι ≫ h = residualIdeal.subschemeι ≫ h' := by
  obtain ⟨I, rfl⟩ := exists_spec_ideal_sheaf R J
  have hq : isBlowup (ReesBlowup.structureMap3 I) (specIdealSheaf I) := rees_blowup_is_blowup I
  obtain ⟨β, hβ⟩ := hq.nonempty_lift_int p hp.1
  obtain ⟨α, hα⟩ := hp.nonempty_lift_int (ReesBlowup.structureMap3 I) hq.1
  have hβα : β ≫ α = 𝟙 B := by
    refine hp.lift_injective3 hp.1 ?_ ?_
    · rw [Category.assoc, hα, hβ]
    · rw [Category.id_comp]
  have key := blowup_lifts_agree_on_subscheme I ρ ρ' 𝔞 residualIdeal (h ≫ β) (h' ≫ β) hAgree hComapEq10 hCartier2 hfac
    (by rw [Category.assoc, hβ, hh]) (by rw [Category.assoc, hβ, hh'])
  have hfin := congrArg (fun m => m ≫ α) key
  simp only [Category.assoc, hβα, Category.comp_id] at hfin
  exact hfin

theorem blowup_lift_agreement_on_affine_open {P P₁ V V₁ : Scheme.{u}} (π : P₁ ⟶ P)
    (Z : P.IdealSheafData) (hπ : isBlowup π Z) (ψ ψ' : V ⟶ P)
    (hDataZ : Z.comap ψ = Z.comap ψ') (ρ : V₁ ⟶ V)
    (hCartier2 : isEffectiveCartierIdeal ((Z.comap ψ).comap ρ))
    (ψ₁ psiTwo2 : V₁ ⟶ P₁) (hψ₁ : ψ₁ ≫ π = ρ ≫ ψ) (hPsiTwo : psiTwo2 ≫ π = ρ ≫ ψ')
    (𝔟 : V.IdealSheafData) (hAgree : 𝔟.subschemeι ≫ ψ = 𝔟.subschemeι ≫ ψ')
    (residualIdeal : V₁.IdealSheafData) (hfac : (Z.comap ψ).comap ρ * residualIdeal = 𝔟.comap ρ)
    (U : P.Opens) (hU : IsAffineOpen U) (O : V₁.Opens)
    (hO : O ≤ (Opens.map (ρ ≫ ψ).base).obj U)
    (hOrderBound11 : O ≤ (Opens.map (ρ ≫ ψ').base).obj U) :
    (residualIdeal.comap O.ι).subschemeι ≫ O.ι ≫ ψ₁ = (residualIdeal.comap O.ι).subschemeι ≫ O.ι ≫ psiTwo2 := by
  obtain ⟨R, hR, ⟨e⟩⟩ := exists_spec_iso_of_affine_open hU
  let _ : CommRing R := hR
  have hres : (ρ ≫ ψ).resLE U O hO ≫ U.ι = O.ι ≫ (ρ ≫ ψ) := by
    rw [Scheme.Hom.resLE_comp_ι]
  have hResidue8 : (ρ ≫ ψ').resLE U O hOrderBound11 ≫ U.ι = O.ι ≫ (ρ ≫ ψ') := by
    rw [Scheme.Hom.resLE_comp_ι]
  have hPiMem13 : isBlowup (Limits.pullback.snd π U.ι ≫ e.hom) ((Z.comap U.ι).comap e.inv) :=
    (hπ.pullback_openImmersion U.ι).comp_iso2 e
  have hRelation : ∀ (χ : V ⟶ P) (hχ : O ≤ (Opens.map (ρ ≫ χ).base).obj U),
      ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ χ).resLE U O hχ ≫ e.hom)
        = ((Z.comap χ).comap ρ).comap O.ι := by
    intro χ hχ
    simp only [← Scheme.IdealSheafData.comap_comp]
    congr 1
    simp [Scheme.Hom.resLE_comp_ι]
  have hPropPull : isEffectiveCartierIdeal (((Z.comap U.ι).comap e.inv).comap
      ((ρ ≫ ψ).resLE U O hO ≫ e.hom)) := by
    rw [hRelation ψ hO]
    exact hCartier2.comap_of_open_immersion O.ι
  have hComapA : ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      = ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ').resLE U O hOrderBound11 ≫ e.hom) := by
    rw [hRelation ψ hO, hRelation ψ' hOrderBound11, hDataZ]
  have hComapB : ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      * residualIdeal.comap O.ι = (𝔟.comap ρ).comap O.ι := by
    rw [hRelation ψ hO, ← comap_mul_of_open_immersion O.ι, hfac]
  have hSubComp : ((𝔟.comap ρ).comap O.ι).subschemeι ≫ ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      = ((𝔟.comap ρ).comap O.ι).subschemeι ≫ ((ρ ≫ ψ').resLE U O hOrderBound11 ≫ e.hom) := by
    have pathRayCut := subscheme_agreement_comap ρ ψ ψ' 𝔟 hAgree
    have hEstimate21 := subscheme_agreement_comap O.ι (ρ ≫ ψ) (ρ ≫ ψ') (𝔟.comap ρ) pathRayCut
    have step3 : (((𝔟.comap ρ).comap O.ι).subschemeι ≫ (ρ ≫ ψ).resLE U O hO) ≫ U.ι
        = (((𝔟.comap ρ).comap O.ι).subschemeι ≫ (ρ ≫ ψ').resLE U O hOrderBound11) ≫ U.ι := by
      rw [Category.assoc, Category.assoc, hres, hResidue8]
      exact hEstimate21
    have step4 := cancel_open_inclusion U step3
    rw [← Category.assoc, ← Category.assoc, step4]
  have hCompare : (O.ι ≫ ψ₁) ≫ π = (ρ ≫ ψ).resLE U O hO ≫ U.ι := by
    rw [hres, Category.assoc, hψ₁]
  have hCoeffAux17 : (O.ι ≫ psiTwo2) ≫ π = (ρ ≫ ψ').resLE U O hOrderBound11 ≫ U.ι := by
    rw [hResidue8, Category.assoc, hPsiTwo]
  have hh : Limits.pullback.lift (O.ι ≫ ψ₁) ((ρ ≫ ψ).resLE U O hO) hCompare
      ≫ (Limits.pullback.snd π U.ι ≫ e.hom) = (ρ ≫ ψ).resLE U O hO ≫ e.hom := by
    rw [← Category.assoc, Limits.pullback.lift_snd]
  have hh' : Limits.pullback.lift (O.ι ≫ psiTwo2) ((ρ ≫ ψ').resLE U O hOrderBound11) hCoeffAux17
      ≫ (Limits.pullback.snd π U.ι ≫ e.hom) = (ρ ≫ ψ').resLE U O hOrderBound11 ≫ e.hom := by
    rw [← Category.assoc, Limits.pullback.lift_snd]
  have key := blowup_lift_agreement_spec (R := R)
    (Limits.pullback.snd π U.ι ≫ e.hom) ((Z.comap U.ι).comap e.inv) hPiMem13
    ((ρ ≫ ψ).resLE U O hO ≫ e.hom) ((ρ ≫ ψ').resLE U O hOrderBound11 ≫ e.hom)
    ((𝔟.comap ρ).comap O.ι) (residualIdeal.comap O.ι) hSubComp hComapA hPropPull hComapB
    (Limits.pullback.lift (O.ι ≫ ψ₁) ((ρ ≫ ψ).resLE U O hO) hCompare)
    (Limits.pullback.lift (O.ι ≫ psiTwo2) ((ρ ≫ ψ').resLE U O hOrderBound11) hCoeffAux17) hh hh'
  have hfin := congrArg (fun m => m ≫ Limits.pullback.fst π U.ι) key
  simpa only [Category.assoc, Limits.pullback.lift_fst] using hfin

private theorem exists_restricted_subscheme_map {T : Scheme.{u}} (c : T.IdealSheafData)
    (O : T.Opens) :
    ∃ k : (c.subschemeι ⁻¹ᵁ O).toScheme ⟶ (c.comap O.ι).subscheme,
      k ≫ (c.comap O.ι).subschemeι ≫ O.ι = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := by
  obtain ⟨s, hs⟩ : ∃ s : Limits.pullback O.ι c.subschemeι ⟶ (c.comap O.ι).subscheme,
      s ≫ (c.comap O.ι).subschemeι = Limits.pullback.fst O.ι c.subschemeι :=
    ⟨(c.comapIso O.ι).inv, Scheme.IdealSheafData.comapIso_inv_subschemeι c O.ι⟩
  have hres : c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl ≫ O.ι
      = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := Scheme.Hom.resLE_comp_ι _ _
  obtain ⟨k, hk⟩ : ∃ k : (c.subschemeι ⁻¹ᵁ O).toScheme ⟶ Limits.pullback O.ι c.subschemeι,
      k ≫ Limits.pullback.fst O.ι c.subschemeι
        = c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl :=
    ⟨Limits.pullback.lift _ _ hres, Limits.pullback.lift_fst _ _ _⟩
  refine ⟨k ≫ s, ?_⟩
  calc (k ≫ s) ≫ (c.comap O.ι).subschemeι ≫ O.ι
      = k ≫ (s ≫ (c.comap O.ι).subschemeι) ≫ O.ι := by simp only [Category.assoc]
    _ = k ≫ Limits.pullback.fst O.ι c.subschemeι ≫ O.ι := by rw [hs]
    _ = (k ≫ Limits.pullback.fst O.ι c.subschemeι) ≫ O.ι := by rw [Category.assoc]
    _ = c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl ≫ O.ι := by rw [hk]
    _ = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := hres

private theorem subscheme_agreement_on_preimage {T Y : Scheme.{u}} (c : T.IdealSheafData) (O : T.Opens)
    (f' g' : T ⟶ Y)
    (hAgree14 : (c.comap O.ι).subschemeι ≫ O.ι ≫ f' = (c.comap O.ι).subschemeι ≫ O.ι ≫ g') :
    (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
      = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by
  obtain ⟨k, hk⟩ := exists_restricted_subscheme_map c O
  calc (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
      = ((c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι) ≫ f' := by rw [Category.assoc]
    _ = (k ≫ (c.comap O.ι).subschemeι ≫ O.ι) ≫ f' := by rw [hk]
    _ = k ≫ ((c.comap O.ι).subschemeι ≫ O.ι ≫ f') := by
        rw [Category.assoc, Category.assoc]
    _ = k ≫ ((c.comap O.ι).subschemeι ≫ O.ι ≫ g') := by rw [hAgree14]
    _ = (k ≫ (c.comap O.ι).subschemeι ≫ O.ι) ≫ g' := by
        rw [Category.assoc, Category.assoc]
    _ = ((c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι) ≫ g' := by rw [hk]
    _ = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by rw [Category.assoc]

theorem blowup_lift_agreement : BlowupLiftAgreement.{u} := by
  intro X Y S T π Z hπ f g hfg ρ hρ f' g' hf' hg' a hAgree c hc
  have hCompare5 : c.subschemeι ≫ ρ ≫ f = c.subschemeι ≫ ρ ≫ g :=
    subscheme_agreement_of_product ρ f g a hAgree ((Z.comap f).comap ρ) c hc
  have main : ∀ x : ↥(c.subscheme), ∃ O : T.Opens, c.subschemeι.base x ∈ O ∧
      (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
        = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by
    intro x
    have hPoint4 : (ρ ≫ f).base (c.subschemeι.base x)
        = (ρ ≫ g).base (c.subschemeι.base x) := by
      have h := congrArg (fun m : c.subscheme ⟶ X => m.base x) hCompare5
      simpa using h
    obtain ⟨U, hxU, hU⟩ := X.exists_affine_open_mem2 ((ρ ≫ f).base (c.subschemeι.base x))
    refine ⟨(Opens.map (ρ ≫ f).base).obj U ⊓ (Opens.map (ρ ≫ g).base).obj U, ⟨hxU, ?_⟩, ?_⟩
    · show (ρ ≫ g).base (c.subschemeι.base x) ∈ U
      rw [← hPoint4]
      exact hxU
    · refine subscheme_agreement_on_preimage c _ f' g' ?_
      exact blowup_lift_agreement_on_affine_open π Z hπ f g hfg ρ hρ.1 f' g' hf' hg' a hAgree
        c hc U hU ((Opens.map (ρ ≫ f).base).obj U ⊓ (Opens.map (ρ ≫ g).base).obj U)
        inf_le_left inf_le_right
  choose nbhd2 hMemO hValSubring using main
  refine hom_ext_of_open_cover (fun x : ↥(c.subscheme) => c.subschemeι ⁻¹ᵁ (nbhd2 x)) ?_ _ _ hValSubring
  intro y
  exact ⟨y, hMemO y⟩

end SchemeGeometry

end
