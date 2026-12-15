/- Reading edition
Constructs the map from a strict transform to the original closed subscheme and proves
that it realizes the blowup along the pulled back center under local Noetherian
hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.B.BlowupProperOverNoetherian
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem strict_transform_cancel_generator {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1))
    (hf : t * f ∈ (strictTransformIdeal π Z D).ideal V) :
    f ∈ (strictTransformIdeal π Z D).ideal V := by
  obtain ⟨n, hn⟩ := (mem_strict_transform_iff π Z D V t ht (t * f)).mp hf
  refine (mem_strict_transform_iff π Z D V t ht f).mpr ⟨n + 1, ?_⟩
  rw [pow_succ, mul_assoc]
  exact hn

private theorem principal_on_smaller_affine2 {X : Scheme.{u}} (I : X.IdealSheafData)
    (U V : X.affineOpens) (e : (V : X.Opens) ≤ (U : X.Opens)) (t : Γ(X, (U : X.Opens)))
    (ht : I.ideal U = Ideal.span {t}) :
    ∃ t' : Γ(X, (V : X.Opens)), I.ideal V = Ideal.span {t'} := by
  have e' : (V : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) := e
  have h := Scheme.IdealSheafData.comap_ideal_eq_map I (𝟙 X) U V e'
  rw [Scheme.IdealSheafData.comap_id] at h
  refine ⟨(Scheme.Hom.appLE (𝟙 X) (U : X.Opens) (V : X.Opens) e').hom t, ?_⟩
  rw [h, ht, Ideal.map_span, Set.image_singleton]

private theorem non_zero_divisor_restrict_basic_open {W : Scheme.{u}} (P : W.affineOpens)
    (d : Γ(W, (P : W.Opens))) {u : Γ(W, (P : W.Opens))}
    (hu : u ∈ nonZeroDivisors Γ(W, (P : W.Opens))) :
    (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
      ∈ nonZeroDivisors Γ(W, W.basicOpen d) := by
  have := P.2.isLocalization_basicOpen d
  have halg : (algebraMap Γ(W, (P : W.Opens)) Γ(W, W.basicOpen d))
      = (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom := rfl
  have h : algebraMap Γ(W, (P : W.Opens)) Γ(W, W.basicOpen d) u
      ∈ nonZeroDivisors Γ(W, W.basicOpen d) :=
    IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers d)
      (S := Γ(W, W.basicOpen d)) hu
  rwa [halg] at h

private theorem non_zero_divisor_of_dvd {R : Type u} [CommRing R] {a b : R}
    (hb : b ∈ nonZeroDivisors R) (hab : a ∣ b) : a ∈ nonZeroDivisors R := by
  obtain ⟨c, hc⟩ := hab
  have key : ∀ z : R, a * z = 0 → z = 0 := by
    intro z hz
    refine (mem_nonZeroDivisors_iff.mp hb).1 z ?_
    rw [hc, mul_assoc, mul_comm c z, ← mul_assoc, hz, zero_mul]
  exact mem_nonZeroDivisors_iff.mpr ⟨key, fun z hz => key z (by rw [mul_comm]; exact hz)⟩

private theorem section_eq_zero_of_locally_zero {W : Scheme.{u}} (U : W.Opens) (x : Γ(W, U))
    (h : ∀ w ∈ U, ∃ (P : W.Opens) (hP : P ≤ U), w ∈ P ∧
      (W.presheaf.map (homOfLE hP).op).hom x = 0) : x = 0 := by
  classical
  choose P hP hmem hResidualZero using h
  refine TopCat.Sheaf.eq_of_locally_eq' W.sheaf
    (fun w : { w : ↥W // w ∈ U } => P w.1 w.2) U
    (fun w => homOfLE (hP w.1 w.2)) ?_ x 0 ?_
  · exact fun w hw => Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hmem w hw⟩
  · intro w
    rw [map_zero]
    exact hResidualZero w.1 w.2

theorem ker_le_strict_transform_comp_ker {X X₁ S : Scheme.{u}}
    (j : S ⟶ X) (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    j.ker ≤ ((strictTransformIdeal π Z j.ker).subschemeι ≫ π).ker := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.le_map_iff_comap_le]
  exact comap_le_strict_transform_ideal π Z j.ker

theorem exists_strict_transform_lift {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ∃ q : (strictTransformIdeal π Z j.ker).subscheme ⟶ S,
      q ≫ j = (strictTransformIdeal π Z j.ker).subschemeι ≫ π :=
  ⟨AlgebraicGeometry.IsClosedImmersion.lift j ((strictTransformIdeal π Z j.ker).subschemeι ≫ π)
      (ker_le_strict_transform_comp_ker j π Z),
    AlgebraicGeometry.IsClosedImmersion.lift_fac j _ _⟩

def strictTransformMap {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    (strictTransformIdeal π Z j.ker).subscheme ⟶ S :=
  (exists_strict_transform_lift j π Z).choose

theorem strict_transform_map_comp {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    strictTransformMap j π Z ≫ j = (strictTransformIdeal π Z j.ker).subschemeι ≫ π :=
  (exists_strict_transform_lift j π Z).choose_spec

theorem is_blowup_strict_transform_map {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (h : isBlowup π Z) :
    isBlowup (strictTransformMap j π Z) (Z.comap j) := by
  have : QuasiCompact (offCenterInclusion π Z j.ker) :=
    SchemeGeometry.quasi_compact_off_center_inclusion π Z j.ker
  have hcomap : (Z.comap j).comap (strictTransformMap j π Z)
      = (Z.comap π).comap (strictTransformIdeal π Z j.ker).subschemeι := by
    rw [← Scheme.IdealSheafData.comap_comp, strict_transform_map_comp,
      Scheme.IdealSheafData.comap_comp]
  refine ⟨?_, ?_⟩
  · rw [hcomap]
    intro x
    obtain ⟨V, t, hxV, -, hSpanIff⟩ := h.1 ((strictTransformIdeal π Z j.ker).subschemeι.base x)
    refine ⟨⟨(strictTransformIdeal π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
      V.2.preimage (strictTransformIdeal π Z j.ker).subschemeι⟩,
      ((strictTransformIdeal π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t, hxV, ?_, ?_⟩
    · have key : ∀ z : Γ((strictTransformIdeal π Z j.ker).subscheme,
          (strictTransformIdeal π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens)),
          z * ((strictTransformIdeal π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t = 0 → z = 0 := by
        intro z hz
        have hinj : Function.Injective
            ⇑(((strictTransformIdeal π Z j.ker).subschemeObjIso V).hom.hom) := by
          intro A B hAB
          have h1 : ((((strictTransformIdeal π Z j.ker).subschemeObjIso V).hom ≫
              ((strictTransformIdeal π Z j.ker).subschemeObjIso V).inv).hom) A
              = ((((strictTransformIdeal π Z j.ker).subschemeObjIso V).hom ≫
              ((strictTransformIdeal π Z j.ker).subschemeObjIso V).inv).hom) B := by
            simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hAB]
          simpa using h1
        have hSubschemeApp : ((strictTransformIdeal π Z j.ker).subschemeι.app (V : X₁.Opens))
            ≫ ((strictTransformIdeal π Z j.ker).subschemeObjIso V).hom
            = CommRingCat.ofHom (Ideal.Quotient.mk ((strictTransformIdeal π Z j.ker).ideal V)) := by
          rw [Scheme.IdealSheafData.subschemeι_app, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]
        have hft : (((strictTransformIdeal π Z j.ker).subschemeObjIso V).hom.hom)
            (((strictTransformIdeal π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t)
            = Ideal.Quotient.mk ((strictTransformIdeal π Z j.ker).ideal V) t := by
          have h2 : ((((strictTransformIdeal π Z j.ker).subschemeι.app (V : X₁.Opens))
              ≫ ((strictTransformIdeal π Z j.ker).subschemeObjIso V).hom).hom) t
              = (((strictTransformIdeal π Z j.ker).subschemeObjIso V).hom.hom)
                (((strictTransformIdeal π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) := by
            rw [CommRingCat.hom_comp]; rfl
          rw [← h2, hSubschemeApp]
          rfl
        obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective
          ((((strictTransformIdeal π Z j.ker).subschemeObjIso V).hom.hom) z)
        have h1 : (((strictTransformIdeal π Z j.ker).subschemeObjIso V).hom.hom) z *
            (((strictTransformIdeal π Z j.ker).subschemeObjIso V).hom.hom)
              (((strictTransformIdeal π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) = 0 := by
          rw [← map_mul, hz, map_zero]
        rw [hft, ← hz₀] at h1
        have h2 : Ideal.Quotient.mk ((strictTransformIdeal π Z j.ker).ideal V) (z₀ * t) = 0 := by
          rw [map_mul]; exact h1
        have h3 : z₀ * t ∈ (strictTransformIdeal π Z j.ker).ideal V :=
          (Ideal.Quotient.eq_zero_iff_mem).mp h2
        have h4 : z₀ ∈ (strictTransformIdeal π Z j.ker).ideal V :=
          strict_transform_cancel_generator π Z j.ker V t hSpanIff z₀ (by rwa [mul_comm] at h3)
        have h5 : (((strictTransformIdeal π Z j.ker).subschemeObjIso V).hom.hom) z = 0 := by
          rw [← hz₀]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr h4
        refine hinj ?_
        rw [h5, map_zero]
      rw [mem_nonZeroDivisors_iff]
      exact ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩
    · rw [Scheme.IdealSheafData.comap_ideal_eq_map (Z.comap π)
          (strictTransformIdeal π Z j.ker).subschemeι V
          ⟨(strictTransformIdeal π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
            V.2.preimage (strictTransformIdeal π Z j.ker).subschemeι⟩ le_rfl,
        hSpanIff, Ideal.map_span, Scheme.Hom.appLE_eq_app, Set.image_singleton]
  · intro W g hg
    have hComapCondition : isEffectiveCartierIdeal (Z.comap (g ≫ j)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨a, haComp⟩ : ∃ a : W ⟶ X₁, a ≫ π = g ≫ j :=
      ⟨h.lift (g ≫ j) hComapCondition, h.closed_immersion_lift_comp (g ≫ j) hComapCondition⟩
    have hComapEq6 : (Z.comap j).comap g = (Z.comap π).comap a := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, haComp]
    have hKerBound : (j.ker).comap π ≤ Scheme.Hom.ker a := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, haComp]
      apply Scheme.Hom.le_ker_comp
    have hTransformKer : strictTransformIdeal π Z j.ker ≤ Scheme.Hom.ker a := by
      have hKer : Scheme.Hom.ker a = Scheme.IdealSheafData.ofIdeals
          (fun U : X₁.affineOpens => RingHom.ker ((a.app (U : X₁.Opens)).hom)) := rfl
      rw [hKer, Scheme.IdealSheafData.le_ofIdeals_iff]
      intro V s hs
      rw [RingHom.mem_ker]
      refine section_eq_zero_of_locally_zero (a ⁻¹ᵁ (V : X₁.Opens)) ((a.app (V : X₁.Opens)).hom s) ?_
      intro w hw
      obtain ⟨V₀, t₀, hMemVZero, -, hVZeroAux⟩ := h.1 (a.base w)
      obtain ⟨c, hcle, hMem37⟩ :=
        V.2.exists_basicOpen_le (⟨a.base w, hMemVZero⟩ : ↥(V₀ : X₁.Opens)) hw
      obtain ⟨P₀, u, hMemPZero, huAux9, huSpec7⟩ := hg w
      have hwc : w ∈ a ⁻¹ᵁ (X₁.basicOpen c) := hMem37
      obtain ⟨d, hdBound2, hdmem⟩ :=
        P₀.2.exists_basicOpen_le (⟨w, hwc⟩ : ↥(a ⁻¹ᵁ (X₁.basicOpen c))) hMemPZero
      have hBasicOpenC : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
          ≤ ((V₀ : X₁.affineOpens) : X₁.Opens) := hcle
      have hBasicOpenD : ((W.affineBasicOpen d : W.affineOpens) : W.Opens)
          ≤ a ⁻¹ᵁ ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) := hdBound2
      have hRestrict5 : ((W.affineBasicOpen d : W.affineOpens) : W.Opens) ≤ a ⁻¹ᵁ (V : X₁.Opens) :=
        fun z hz => X₁.basicOpen_le c (hdBound2 hz)
      have hRestrict : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) ≤ (V : X₁.Opens) :=
        X₁.basicOpen_le c
      obtain ⟨t', ht'⟩ :=
        principal_on_smaller_affine2 (Z.comap π) V₀ (X₁.affineBasicOpen c) hBasicOpenC t₀ hVZeroAux
      have hs₁ : (X₁.presheaf.map (homOfLE hRestrict).op).hom s
          ∈ (strictTransformIdeal π Z j.ker).ideal (X₁.affineBasicOpen c) := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen]
        exact Ideal.mem_map_of_mem _ hs
      obtain ⟨n, hn⟩ := (mem_strict_transform_iff π Z j.ker (X₁.affineBasicOpen c) t' ht'
        ((X₁.presheaf.map (homOfLE hRestrict).op).hom s)).mp hs₁
      have hAppBasic : (a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE hRestrict).op).hom s) = 0 := by
        have h1 := (Scheme.IdealSheafData.le_def.mp hKerBound) (X₁.affineBasicOpen c) hn
        exact RingHom.mem_ker.mp (Scheme.Hom.ideal_ker_le a _ h1)
      have hφ : Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) hBasicOpenD
          = a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ≫ W.presheaf.map (homOfLE hBasicOpenD).op := rfl
      have hAppLEBasic : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) hBasicOpenD).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE hRestrict).op).hom s) = 0 := by
        rw [hφ, CommRingCat.hom_comp, RingHom.comp_apply, hAppBasic, map_zero]
      have hAppLEEq : ((Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) hBasicOpenD).hom t') ^ n *
          (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) hBasicOpenD).hom
            ((X₁.presheaf.map (homOfLE hRestrict).op).hom s) = 0 := by
        rw [← map_pow, ← map_mul]
        exact hAppLEBasic
      have hCoeffMemSpan : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u} := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen, ← hComapEq6, huSpec7, Ideal.map_span,
          Set.image_singleton]
      have hComapIdeal2 : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) hBasicOpenD).hom t'} := by
        rw [Scheme.IdealSheafData.comap_ideal_eq_map (Z.comap π) a
            (X₁.affineBasicOpen c) (W.affineBasicOpen d) hBasicOpenD, ht', Ideal.map_span,
          Set.image_singleton]
      have huRestrict : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
          ∈ nonZeroDivisors _ := non_zero_divisor_restrict_basic_open P₀ d huAux9
      have hdvd : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) hBasicOpenD).hom t' ∣
          (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u := by
        have hmem : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
            ∈ Ideal.span {(Scheme.Hom.appLE a
                ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) hBasicOpenD).hom t'} := by
          rw [← hComapIdeal2, hCoeffMemSpan]
          exact Ideal.mem_span_singleton_self _
        exact Ideal.mem_span_singleton.mp hmem
      have hNonZeroDivisor := non_zero_divisor_of_dvd huRestrict hdvd
      have hPowNonZeroDivisor := Submonoid.pow_mem (nonZeroDivisors _) hNonZeroDivisor n
      have hIneq : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) hBasicOpenD).hom
          ((X₁.presheaf.map (homOfLE hRestrict).op).hom s) = 0 :=
        (mem_nonZeroDivisors_iff.mp hPowNonZeroDivisor).1 _ hAppLEEq
      refine ⟨((W.affineBasicOpen d : W.affineOpens) : W.Opens), hRestrict5, hdmem, ?_⟩
      have hsplit := Scheme.Hom.map_appLE a hBasicOpenD (homOfLE hRestrict).op
      have h0 : ((X₁.presheaf.map (homOfLE hRestrict).op
            ≫ Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) hBasicOpenD).hom) s = 0 := by
        rw [CommRingCat.hom_comp, RingHom.comp_apply]
        exact hIneq
      rw [hsplit] at h0
      have hExpandEq : (W.presheaf.map (homOfLE hRestrict5).op).hom ((a.app (V : X₁.Opens)).hom s)
          = (Scheme.Hom.appLE a (V : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) hRestrict5).hom s := rfl
      rw [hExpandEq]
      exact h0
    have hSubschemeKerEq : Scheme.Hom.ker (strictTransformIdeal π Z j.ker).subschemeι
        ≤ Scheme.Hom.ker a := by
      rwa [Scheme.IdealSheafData.ker_subschemeι]
    have hLiftComp : AlgebraicGeometry.IsClosedImmersion.lift
        (strictTransformIdeal π Z j.ker).subschemeι a hSubschemeKerEq
        ≫ (strictTransformIdeal π Z j.ker).subschemeι = a :=
      AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift
      (strictTransformIdeal π Z j.ker).subschemeι a hSubschemeKerEq, ?_, ?_⟩
    · have hfac : (AlgebraicGeometry.IsClosedImmersion.lift
          (strictTransformIdeal π Z j.ker).subschemeι a hSubschemeKerEq
          ≫ strictTransformMap j π Z) ≫ j = g ≫ j := by
        rw [Category.assoc, strict_transform_map_comp, ← Category.assoc, hLiftComp, haComp]
      exact (cancel_mono j).mp hfac
    · intro y hy
      have h1 : (y ≫ (strictTransformIdeal π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [Category.assoc, ← strict_transform_map_comp, ← Category.assoc, hy]
      have h2 : ((AlgebraicGeometry.IsClosedImmersion.lift
          (strictTransformIdeal π Z j.ker).subschemeι a hSubschemeKerEq)
          ≫ (strictTransformIdeal π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [hLiftComp, haComp]
      have h3 := h.generic_point_ext hComapCondition h1 h2
      exact (cancel_mono (strictTransformIdeal π Z j.ker).subschemeι).mp h3

theorem locally_noetherian_of_blowup {X X₁ : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (h : isBlowup π Z) : AlgebraicGeometry.IsLocallyNoetherian X₁ := by
  have : AlgebraicGeometry.IsProper π := blowup_properness_holds X X₁ π Z h
  exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian π

theorem blowup_restriction_property : BlowupRestrictionProperty.{u} := by
  intro X X₁ S hX j hj π Z hπ _
  have := hX
  have := hj
  have := locally_noetherian_of_blowup π Z hπ
  exact ⟨strictTransformMap j π Z, strict_transform_map_comp j π Z,
    is_blowup_strict_transform_map j π Z hπ⟩

theorem is_blowup_of_strict_transform_kernel {X X₁ S T : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (hπ : isBlowup π Z)
    (ι : T ⟶ X₁) [AlgebraicGeometry.IsClosedImmersion ι]
    (hι : ι.ker = strictTransformIdeal π Z j.ker) (ψ : T ⟶ S)
    (hψ : ψ ≫ j = ι ≫ π) :
    isBlowup ψ (Z.comap j) := by
  have hSubschemeKerEq : Scheme.Hom.ker (strictTransformIdeal π Z j.ker).subschemeι = Scheme.Hom.ker ι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hι]
  have hu : AlgebraicGeometry.IsClosedImmersion.lift
      (strictTransformIdeal π Z j.ker).subschemeι ι (le_of_eq hSubschemeKerEq)
      ≫ (strictTransformIdeal π Z j.ker).subschemeι = ι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hWitness : AlgebraicGeometry.IsClosedImmersion.lift ι
      (strictTransformIdeal π Z j.ker).subschemeι (le_of_eq hSubschemeKerEq.symm) ≫ ι
      = (strictTransformIdeal π Z j.ker).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift
      (strictTransformIdeal π Z j.ker).subschemeι ι (le_of_eq hSubschemeKerEq)) := by
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift ι
      (strictTransformIdeal π Z j.ker).subschemeι (le_of_eq hSubschemeKerEq.symm), ?_, ?_⟩
    · refine (cancel_mono ι).mp ?_
      rw [Category.assoc, hWitness, hu, Category.id_comp]
    · refine (cancel_mono (strictTransformIdeal π Z j.ker).subschemeι).mp ?_
      rw [Category.assoc, hu, hWitness, Category.id_comp]
  refine is_blowup_of_iso_factorization ψ (strictTransformMap j π Z)
    (AlgebraicGeometry.IsClosedImmersion.lift
      (strictTransformIdeal π Z j.ker).subschemeι ι (le_of_eq hSubschemeKerEq)) ?_ (Z.comap j)
    (is_blowup_strict_transform_map j π Z hπ)
  refine (cancel_mono j).mp ?_
  rw [Category.assoc, strict_transform_map_comp, ← Category.assoc, hu, hψ]

theorem is_blowup_id_of_eq_top {W : Scheme.{u}} (J : W.IdealSheafData) (hIndexJ : J = ⊤) :
    isBlowup (𝟙 W) J := by
  subst hIndexJ
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_id]
    exact isCartier_top W
  · intro V g hg
    refine ⟨g, Category.comp_id g, ?_⟩
    intro y hy
    rw [Category.comp_id] at hy
    exact hy

end SchemeGeometry

end
