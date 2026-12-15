/- Reading edition
Constructs colon ideal sheaves on locally Noetherian schemes and uses cancellation by
locally principal regular ideals to establish unique division by exceptional ideal powers.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemeGeometry

variable {Y : Scheme.{u}}

private theorem ideal_mul_on_affine {Y' : Scheme.{u}} (F G : Y'.IdealSheafData)
    (U : Y'.affineOpens) : (F * G).ideal U = F.ideal U * G.ideal U := rfl

private theorem ideal_pow_on_affine {Y' : Scheme.{u}} (F : Y'.IdealSheafData) (n : ℕ)
    (U : Y'.affineOpens) : (F ^ n).ideal U = F.ideal U ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, ideal_mul_on_affine, ih]

theorem isEffectiveCartierIdeal.pow {F : Y.IdealSheafData} (hF : isEffectiveCartierIdeal F) (n : ℕ) :
    isEffectiveCartierIdeal (F ^ n) := by
  unfold isEffectiveCartierIdeal at hF ⊢
  intro x
  obtain ⟨U, f, hxU, hf, hfSpec⟩ := hF x
  refine ⟨U, f ^ n, hxU, pow_mem hf n, ?_⟩
  rw [ideal_pow_on_affine, hfSpec, Ideal.span_singleton_pow]

private theorem le_of_affine_ideal_le {Y : Scheme.{u}} {I J : Y.IdealSheafData}
    (H : ∀ U : Y.affineOpens, I.ideal U ≤ J.ideal U) : I ≤ J := H

private theorem affine_mul_le_of_mul_le {Y : Scheme.{u}} {F J J' : Y.IdealSheafData}
    (h : F * J ≤ F * J') (W : Y.affineOpens) :
    F.ideal W * J.ideal W ≤ F.ideal W * J'.ideal W := h W

private theorem exists_affine_regular_generator {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : isEffectiveCartierIdeal F) (x : Y) :
    ∃ (W : Y.affineOpens) (t : Γ(Y, (W : Y.Opens))), x ∈ (W : Y.Opens) ∧
      t ∈ nonZeroDivisors Γ(Y, (W : Y.Opens)) ∧ F.ideal W = Ideal.span {t} := by
  unfold isEffectiveCartierIdeal at hF
  exact hF x

private theorem exists_pow_mul_mem_of_mem_map_away {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (r : R) [IsLocalization.Away r S] (I : Ideal R) (x : R)
    (hx : algebraMap R S x ∈ Ideal.map (algebraMap R S) I) : ∃ n : ℕ, r ^ n * x ∈ I := by
  rw [IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers r) (S := S)] at hx
  obtain ⟨w, hy⟩ := hx
  rw [← map_mul] at hy
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := Submonoid.powers r) (S := S)).mp hy
  obtain ⟨p, hp⟩ : ∃ p : ℕ, r ^ p = (c : R) := c.2
  obtain ⟨q, hq⟩ : ∃ q : ℕ, r ^ q = (w.2 : R) := w.2.2
  refine ⟨p + q, ?_⟩
  have h2 : r ^ (p + q) * x = (c : R) * (w.1 : R) := by
    rw [pow_add, hp, hq, ← hc]; ring
  rw [h2]
  exact I.mul_mem_left _ w.1.2

private theorem cancel_regular_factor_on_affine {Y : Scheme.{u}} {F J J' : Y.IdealSheafData}
    (h : F * J ≤ F * J') (W : Y.affineOpens) (t : Γ(Y, (W : Y.Opens)))
    (hSpanEq41 : F.ideal W = Ideal.span {t}) (ht : t ∈ nonZeroDivisors Γ(Y, (W : Y.Opens))) :
    J.ideal W ≤ J'.ideal W := by
  intro b hb
  have h1 : t * b ∈ F.ideal W * J.ideal W := by
    rw [hSpanEq41]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hb
  have h2 : t * b ∈ F.ideal W * J'.ideal W := affine_mul_le_of_mul_le h W h1
  rw [hSpanEq41, Ideal.mem_span_singleton_mul] at h2
  obtain ⟨j, hj, hjSpec⟩ := h2
  have h3 : (b - j) * t = 0 := by
    rw [sub_mul, mul_comm b t, mul_comm j t, hjSpec, sub_self]
  have h4 : b = j := eq_of_sub_eq_zero ((mem_nonZeroDivisors_iff.mp ht).2 (b - j) h3)
  rw [h4]
  exact hj

private theorem span_eq_top_of_basic_open_cover2 {Y : Scheme.{u}} {U : Y.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(Y, U))
    (h : ∀ x : Y, x ∈ U → ∃ f : s, x ∈ Y.basicOpen (f : Γ(Y, U))) :
    Ideal.span s = ⊤ := by
  rw [← IsAffineOpen.self_le_iSup_basicOpen_iff hU]
  intro x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr (h x hx)

theorem isEffectiveCartierIdeal.le_of_mul_le_mul_left4 {F J J' : Y.IdealSheafData}
    (hF : isEffectiveCartierIdeal F) (h : F * J ≤ F * J') : J ≤ J' := by
  refine le_of_affine_ideal_le fun U => ?_
  intro b hb
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have hcover :
      Ideal.span {g : Γ(Y, (U : Y.Opens)) | ∃ n : ℕ, g ^ n * b ∈ J'.ideal U} = ⊤ := by
    refine span_eq_top_of_basic_open_cover2 hU _ ?_
    intro x hx
    obtain ⟨V, t, hxV, hVAffine2, hVGen⟩ := exists_affine_regular_generator hF x
    have hxInter : x ∈ (U : Y.Opens) ⊓ (V : Y.Opens) := ⟨hx, hxV⟩
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter hU V.2 x hxInter
    have hBasicOpenEq : Y.affineBasicOpen f = Y.affineBasicOpen g := Subtype.ext hfg
    have hcan : J.ideal (Y.affineBasicOpen f) ≤ J'.ideal (Y.affineBasicOpen f) := by
      rw [hBasicOpenEq]
      refine cancel_regular_factor_on_affine h (Y.affineBasicOpen g)
        ((Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op).hom t) ?_ ?_
      · rw [← F.map_ideal_basicOpen V g, hVGen, Ideal.map_span, Set.image_singleton]
        rfl
      · have := V.2.isLocalization_basicOpen g
        exact IsLocalization.nonZeroDivisors_le_comap (.powers g) Γ(Y, Y.basicOpen g) hVAffine2
    have hRestrictEq2 : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom b
        ∈ J.ideal (Y.affineBasicOpen f) := by
      rw [← J.map_ideal_basicOpen U f]
      exact Ideal.mem_map_of_mem _ hb
    have hRestrictEq : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom b
        ∈ Ideal.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom (J'.ideal U) := by
      have hCan := hcan hRestrictEq2
      rwa [← J'.map_ideal_basicOpen U f] at hCan
    have := hU.isLocalization_basicOpen f
    obtain ⟨n, hn⟩ :=
      exists_pow_mul_mem_of_mem_map_away (S := Γ(Y, Y.basicOpen f)) f (J'.ideal U) b hRestrictEq
    exact ⟨⟨f, n, hn⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (J'.ideal U) _ hcover b ?_
  intro r
  have hr : ∃ n : ℕ, (r : Γ(Y, (U : Y.Opens))) ^ n * b ∈ J'.ideal U := r.2
  obtain ⟨n, hn⟩ := hr
  exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

theorem isEffectiveCartierIdeal.mul_left_cancel2 {F J J' : Y.IdealSheafData}
    (hF : isEffectiveCartierIdeal F) (h : F * J = F * J') : J = J' :=
  le_antisymm (hF.le_of_mul_le_mul_left4 (le_of_eq h)) (hF.le_of_mul_le_mul_left4 (le_of_eq h.symm))

private theorem exists_affine_open_le_of_mem (Z : Scheme.{u}) (x : Z) (W : Z.Opens)
    (hx : x ∈ W) : ∃ V : Z.affineOpens, x ∈ (V : Z.Opens) ∧ (V : Z.Opens) ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens hx
  exact ⟨⟨V, hV⟩, hxV, hVW⟩

private theorem coe_image_open_eq_image {X' Y' : Scheme.{u}} (f : X' ⟶ Y')
    [IsOpenImmersion f] (V : X'.Opens) :
    ((f ''ᵁ V : Y'.Opens) : Set Y') = f.base '' (V : Set X') := rfl

private theorem coe_preimage_open_eq_preimage {X' Y' : Scheme.{u}} (f : X' ⟶ Y') (V : Y'.Opens) :
    ((f ⁻¹ᵁ V : X'.Opens) : Set X') = f.base ⁻¹' (V : Set Y') := rfl

private theorem range_open_inclusion {Y' : Scheme.{u}} (U : Y'.Opens) :
    Set.range U.ι.base = (U : Set Y') := U.range_ι

private theorem image_open_inclusion_le {Y' : Scheme.{u}} (U : Y'.Opens) (V : U.toScheme.Opens) :
    (U.ι ''ᵁ V : Y'.Opens) ≤ U := by
  intro z hz
  have hz' : z ∈ U.ι.base '' (V : Set U.toScheme) := hz
  obtain ⟨w, -, rfl⟩ := hz'
  have hr : U.ι.base w ∈ Set.range U.ι.base := Set.mem_range_self w
  rw [range_open_inclusion] at hr
  exact hr

private theorem image_preimage_open_of_le2 {Y' : Scheme.{u}} (U : Y'.Opens) (D : Y'.Opens)
    (hD : D ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ D) = D := by
  apply TopologicalSpace.Opens.ext
  rw [coe_image_open_eq_image, coe_preimage_open_eq_preimage, Set.image_preimage_eq_inter_range,
    range_open_inclusion]
  exact Set.inter_eq_self_of_subset_left hD

private theorem basic_open_app_le {X' Y' : Scheme.{u}} (f : X' ⟶ Y') {U : Y'.Opens}
    {V : X'.Opens} (h : V ≤ f ⁻¹ᵁ U) (r : Γ(Y', U)) :
    X'.basicOpen ((f.appLE U V h).hom r) = V ⊓ f ⁻¹ᵁ (Y'.basicOpen r) := by
  have h1 : (f.appLE U V h).hom r
      = (X'.presheaf.map (homOfLE h).op).hom ((f.app U).hom r) := rfl
  rw [h1, Scheme.basicOpen_res, Scheme.preimage_basicOpen]

private noncomputable def openInclusionSectionsIso {Y' : Scheme.{u}} (U : Y'.Opens)
    (V : U.toScheme.Opens) : Γ(Y', U.ι ''ᵁ V) ≅ Γ(U.toScheme, V) := U.ι.appIso V

private theorem open_inclusion_sections_iso_hom {Y' : Scheme.{u}} (U : Y'.Opens) (V : U.toScheme.Opens) :
    (openInclusionSectionsIso U V).hom
      = U.ι.appLE (U.ι ''ᵁ V) V (U.ι.preimage_image_eq V).ge :=
  Scheme.Hom.appIso_hom' U.ι V

private theorem restriction_comp_app_le {X' Y' : Scheme.{u}} (f : X' ⟶ Y') {U₁ U₂ : Y'.Opens}
    (e : U₁ ≤ U₂) {V : X'.Opens} (h : V ≤ f ⁻¹ᵁ U₁) (h' : V ≤ f ⁻¹ᵁ U₂) :
    Y'.presheaf.map (homOfLE e).op ≫ f.appLE U₁ V h = f.appLE U₂ V h' :=
  Scheme.Hom.map_appLE f h (homOfLE e).op

theorem isEffectiveCartierIdeal.comap_open_inclusion {F : Y.IdealSheafData} (hF : isEffectiveCartierIdeal F)
    (U : Y.Opens) : isEffectiveCartierIdeal (F.comap U.ι) := by
  intro x
  obtain ⟨W, t, hxW, ht, hSpanEq41⟩ := hF (U.ι.base x)
  obtain ⟨V₀, hxV0, hV0LeW⟩ :=
    exists_affine_open_le_of_mem U.toScheme x (U.ι ⁻¹ᵁ (W : Y.Opens)) hxW
  have hImageAffine2 : IsAffineOpen (U.ι ''ᵁ (V₀ : U.toScheme.Opens)) :=
    V₀.2.image_of_isOpenImmersion U.ι
  have hxMemImage : U.ι.base x ∈ U.ι ''ᵁ (V₀ : U.toScheme.Opens) := ⟨x, hxV0, rfl⟩
  obtain ⟨a, b, hab, hya⟩ :=
    exists_basicOpen_le_affine_inter W.2 hImageAffine2 (U.ι.base x) ⟨hxW, hxMemImage⟩
  have hBasicOpenLeImage : Y.basicOpen a ≤ U.ι ''ᵁ (V₀ : U.toScheme.Opens) := by
    rw [hab]
    exact Y.basicOpen_le b
  have hBasicLeU : Y.basicOpen a ≤ U := hBasicOpenLeImage.trans (image_open_inclusion_le U (V₀ : U.toScheme.Opens))
  have hBasicLeW : Y.basicOpen a ≤ (W : Y.Opens) := Y.basicOpen_le a
  have hPreimageLe2 : U.ι ⁻¹ᵁ (Y.basicOpen a) ≤ (V₀ : U.toScheme.Opens) := by
    intro z hz
    have h2 : z ∈ U.ι ⁻¹ᵁ (U.ι ''ᵁ (V₀ : U.toScheme.Opens)) := hBasicOpenLeImage hz
    rwa [U.ι.preimage_image_eq] at h2
  have hBasicOpenPre : U.toScheme.basicOpen
      ((U.ι.appLE (W : Y.Opens) (V₀ : U.toScheme.Opens) hV0LeW).hom a)
      = U.ι ⁻¹ᵁ (Y.basicOpen a) := by
    rw [basic_open_app_le]
    exact inf_eq_right.mpr hPreimageLe2
  have hPreimageAffine : IsAffineOpen (U.ι ⁻¹ᵁ (Y.basicOpen a)) := by
    rw [← hBasicOpenPre]
    exact V₀.2.basicOpen _
  have hImagePreimage : U.ι ''ᵁ (U.ι ⁻¹ᵁ (Y.basicOpen a)) = Y.basicOpen a :=
    image_preimage_open_of_le2 U (Y.basicOpen a) hBasicLeU
  have hImageLeW : (U.ι ''ᵁ (U.ι ⁻¹ᵁ (Y.basicOpen a))) ≤ (W : Y.Opens) := by
    rw [hImagePreimage]
    exact hBasicLeW
  have hPreimageLeW : (U.ι ⁻¹ᵁ (Y.basicOpen a)) ≤ U.ι ⁻¹ᵁ (W : Y.Opens) := fun z hz => hBasicLeW hz
  refine ⟨⟨U.ι ⁻¹ᵁ (Y.basicOpen a), hPreimageAffine⟩,
    (U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) hPreimageLeW).hom t, hya, ?_, ?_⟩
  · have := W.2.isLocalization_basicOpen a
    have ht' : (Y.presheaf.map (homOfLE hBasicLeW).op).hom t
        ∈ nonZeroDivisors Γ(Y, Y.basicOpen a) :=
      IsLocalization.nonZeroDivisors_le_comap (.powers a) Γ(Y, Y.basicOpen a) ht
    have hMapComp : Y.presheaf.map (homOfLE hBasicLeW).op ≫ Y.presheaf.map (eqToHom hImagePreimage).op ≫
        (openInclusionSectionsIso U (U.ι ⁻¹ᵁ (Y.basicOpen a))).hom
        = U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) hPreimageLeW := by
      rw [open_inclusion_sections_iso_hom, ← Category.assoc, ← Functor.map_comp]
      have h3 : eqToHom hImagePreimage ≫ homOfLE hBasicLeW = homOfLE hImageLeW := Subsingleton.elim _ _
      have hHomComp : (homOfLE hBasicLeW).op ≫ (eqToHom hImagePreimage).op = (homOfLE hImageLeW).op := by
        rw [← op_comp, h3]
      rw [hHomComp]
      exact restriction_comp_app_le U.ι hImageLeW _ hPreimageLeW
    have hfin : (U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) hPreimageLeW).hom t
        = (openInclusionSectionsIso U (U.ι ⁻¹ᵁ (Y.basicOpen a))).hom.hom
            ((Y.presheaf.map (eqToHom hImagePreimage).op).hom
              ((Y.presheaf.map (homOfLE hBasicLeW).op).hom t)) := by
      rw [← hMapComp]
      rfl
    rw [hfin]
    exact mem_nonZeroDivisors_of_iso
      (Y.presheaf.mapIso (eqToIso hImagePreimage).op ≪≫ openInclusionSectionsIso U (U.ι ⁻¹ᵁ (Y.basicOpen a))) ht'
  · rw [Scheme.IdealSheafData.comap_ideal_eq_map F U.ι W
      ⟨U.ι ⁻¹ᵁ (Y.basicOpen a), hPreimageAffine⟩ hPreimageLeW, hSpanEq41, Ideal.map_span, Set.image_singleton]

theorem isEffectiveCartierIdeal.restrict_mul_left_cancel_le {F : Y.IdealSheafData}
    (hF : isEffectiveCartierIdeal F) (U : Y.Opens) {J J' : U.toScheme.IdealSheafData}
    (h : F.comap U.ι * J ≤ F.comap U.ι * J') : J ≤ J' :=
  (hF.comap_open_inclusion U).le_of_mul_le_mul_left4 h

theorem isEffectiveCartierIdeal.restrict_mul_left_cancel {F : Y.IdealSheafData}
    (hF : isEffectiveCartierIdeal F) (U : Y.Opens) {J J' : U.toScheme.IdealSheafData}
    (h : F.comap U.ι * J = F.comap U.ι * J') : J = J' :=
  (hF.comap_open_inclusion U).mul_left_cancel2 h

private theorem mem_colon_span_of_mul_mem {R : Type*} [CommRing R] (I : Ideal R) (s : Set R)
    (x : R) (h : ∀ g ∈ s, x * g ∈ I) : x ∈ I.colon (Submodule.span R s) := by
  refine Submodule.mem_colon.2 ?_
  intro p hp
  rw [smul_eq_mul]
  induction hp using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => rw [mul_zero]; exact zero_mem I
  | add y z _ _ ihy ihz => rw [mul_add]; exact add_mem ihy ihz
  | smul c y _ ih =>
    rw [smul_eq_mul, ← mul_assoc, mul_comm x c, mul_assoc]
    exact I.mul_mem_left c ih

private theorem map_colon_away_of_fg {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (I J : Ideal R) (hIndexJ : J.FG) :
    Ideal.map (algebraMap R S) (I.colon J) =
      (Ideal.map (algebraMap R S) I).colon (Ideal.map (algebraMap R S) J) := by
  refine le_antisymm ?_ ?_
  · have hsub : Ideal.map (algebraMap R S) (I.colon J) * Ideal.map (algebraMap R S) J ≤
        Ideal.map (algebraMap R S) I := by
      rw [← Ideal.map_mul]
      refine Ideal.map_mono (Ideal.mul_le.2 ?_)
      intro a ha b hb
      have ha' := Submodule.mem_colon.mp ha b hb
      rwa [smul_eq_mul] at ha'
    intro z hz
    refine Submodule.mem_colon.2 ?_
    intro p hp
    rw [smul_eq_mul]
    exact hsub (Ideal.mul_mem_mul hz hp)
  · intro b hb
    obtain ⟨s, hs⟩ := hIndexJ
    obtain ⟨w, hab⟩ := IsLocalization.surj (M := Submonoid.powers r) b
    have key : ∀ g ∈ (s : Set R), ∃ n : ℕ, r ^ n * (w.1 * g) ∈ I := by
      intro g hg
      have hgMemJ : g ∈ J := by
        rw [← hs]; exact Submodule.subset_span hg
      have h1 := Submodule.mem_colon.mp hb (algebraMap R S g) (Ideal.mem_map_of_mem _ hgMemJ)
      rw [smul_eq_mul] at h1
      have h2 : algebraMap R S (w.1 * g) ∈ Ideal.map (algebraMap R S) I := by
        have heq : algebraMap R S (w.1 * g) =
            b * algebraMap R S g * algebraMap R S (w.2 : R) := by
          rw [map_mul, ← hab]; ring
        rw [heq]
        exact Ideal.mul_mem_right _ _ h1
      exact exists_pow_mul_mem_of_mem_map_away r I (w.1 * g) h2
    choose! n hn using key
    have hPowMemColon : r ^ (s.sup n) * w.1 ∈ I.colon J := by
      rw [← hs]
      refine mem_colon_span_of_mul_mem I (↑s) (r ^ (s.sup n) * w.1) ?_
      intro g hg
      have hle : n g ≤ s.sup n := Finset.le_sup (Finset.mem_coe.mp hg)
      have hg' := hn g hg
      have hPowSplit : r ^ (s.sup n - n g) * r ^ (n g) = r ^ (s.sup n) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hPowEq31 : r ^ (s.sup n) * w.1 * g = r ^ (s.sup n - n g) * (r ^ (n g) * (w.1 * g)) := by
        rw [← hPowSplit]; ring
      rw [hPowEq31]
      exact I.mul_mem_left _ hg'
    have hmem : r ^ (s.sup n) * (w.2 : R) ∈ Submonoid.powers r :=
      mul_mem (pow_mem (Submonoid.mem_powers r) _) w.2.2
    have hunit : IsUnit (algebraMap R S (r ^ (s.sup n) * (w.2 : R))) :=
      IsLocalization.map_units (M := Submonoid.powers r) S
        ⟨r ^ (s.sup n) * (w.2 : R), hmem⟩
    obtain ⟨v, hvInv⟩ := hunit.exists_right_inv
    have hb2 : b * algebraMap R S (r ^ (s.sup n) * (w.2 : R)) ∈
        Ideal.map (algebraMap R S) (I.colon J) := by
      have heq : b * algebraMap R S (r ^ (s.sup n) * (w.2 : R)) =
          algebraMap R S (r ^ (s.sup n) * w.1) := by
        rw [map_mul, map_mul, ← hab]; ring
      rw [heq]
      exact Ideal.mem_map_of_mem _ hPowMemColon
    have hbv := Ideal.mul_mem_right v (Ideal.map (algebraMap R S) (I.colon J)) hb2
    rw [mul_assoc, hvInv, mul_one] at hbv
    exact hbv

theorem map_colon_basic_open [IsLocallyNoetherian Y]
    (I' F : Y.IdealSheafData) (U : Y.affineOpens) (f : Γ(Y, U)) :
    Ideal.map (CommRingCat.Hom.hom (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op))
        ((I'.ideal U).colon (F.ideal U)) =
      (I'.ideal (Y.affineBasicOpen f)).colon (F.ideal (Y.affineBasicOpen f)) := by
  have := IsLocallyNoetherian.component_noetherian U
  have : IsLocalization.Away f Γ(Y, Y.basicOpen f) := U.2.isLocalization_basicOpen f
  have key := map_colon_away_of_fg (S := Γ(Y, Y.basicOpen f)) f (I'.ideal U) (F.ideal U)
    (IsNoetherian.noetherian (F.ideal U))
  rw [← I'.map_ideal_basicOpen U f, ← F.map_ideal_basicOpen U f]
  exact key

def colonIdealSheaf [IsLocallyNoetherian Y] (I' F : Y.IdealSheafData) :
    Y.IdealSheafData where
  ideal U := (I'.ideal U).colon (F.ideal U)
  map_ideal_basicOpen := map_colon_basic_open I' F

@[simp]
theorem colon_ideal_sheaf_apply [IsLocallyNoetherian Y] (I' F : Y.IdealSheafData)
    (U : Y.affineOpens) :
    (colonIdealSheaf I' F).ideal U = (I'.ideal U).colon (F.ideal U) :=
  rfl

private theorem principal_mul_colon_of_le {R : Type*} [CommRing R] {P J : Ideal R}
    (hP : ∃ f : R, P = Ideal.span {f}) (hIndexJ : J ≤ P) : P * J.colon P = J := by
  obtain ⟨f, rfl⟩ := hP
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro a ha b hb
    have hb' := Submodule.mem_colon.mp hb a ha
    rw [smul_eq_mul] at hb'
    rw [mul_comm a b]
    exact hb'
  · intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (hIndexJ hy)
    have hc : c ∈ J.colon (Ideal.span {f}) := by
      refine Submodule.mem_colon.2 ?_
      intro p hp
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      rw [smul_eq_mul]
      have hPowEq31 : c * (d * f) = d * (c * f) := by ring
      rw [hPowEq31]
      exact J.mul_mem_left d hy
    have hmem := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) hc
    rwa [mul_comm f c] at hmem

private theorem principal_of_affine_open_eq {Y' : Scheme.{u}} (F : Y'.IdealSheafData)
    {W W' : Y'.affineOpens} (hW : W = W')
    (h : ∃ f : Γ(Y', W'), F.ideal W' = Ideal.span {f}) :
    ∃ f : Γ(Y', W), F.ideal W = Ideal.span {f} := by
  subst hW
  exact h

private theorem exists_basic_open_principal {Y' : Scheme.{u}} (F : Y'.IdealSheafData)
    (hF : isEffectiveCartierIdeal F) (U : Y'.affineOpens) (y : Y')
    (hy : y ∈ (U : Y'.Opens)) :
    ∃ g : Γ(Y', U), y ∈ Y'.basicOpen g ∧
      ∃ f : Γ(Y', Y'.affineBasicOpen g), F.ideal (Y'.affineBasicOpen g) = Ideal.span {f} := by
  obtain ⟨V, hVAffine, hyV, hVMapProp, hIdealSpan⟩ := hF y
  obtain ⟨g, h, heq, hyg⟩ := exists_basicOpen_le_affine_inter U.2 V.2 y ⟨hy, hyV⟩
  refine ⟨g, hyg, ?_⟩
  have hBasicOpenEqPrime : Y'.affineBasicOpen g = Y'.affineBasicOpen h := Subtype.ext heq
  refine principal_of_affine_open_eq F hBasicOpenEqPrime ?_
  have hMapBasicOpen := F.map_ideal_basicOpen V h
  rw [hIdealSpan, Ideal.map_span, Set.image_singleton] at hMapBasicOpen
  exact ⟨_, hMapBasicOpen.symm⟩

private theorem span_eq_top_of_affine_basic_cover {Y' : Scheme.{u}} (U : Y'.affineOpens)
    (T : Set Γ(Y', U))
    (hcov : ∀ y : Y', y ∈ (U : Y'.Opens) → ∃ g ∈ T, y ∈ Y'.basicOpen g) :
    Ideal.span T = ⊤ := by
  refine span_eq_top_of_basic_open_cover2 U.2 T ?_
  intro y hy
  obtain ⟨g, hgMem, hyg⟩ := hcov y hy
  exact ⟨⟨g, hgMem⟩, hyg⟩

private theorem exists_pow_mul_mem_mul_colon {Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (F I' : Y'.IdealSheafData) (hIdealLe2 : ∀ U : Y'.affineOpens, I'.ideal U ≤ F.ideal U)
    (U : Y'.affineOpens) (x : Γ(Y', U)) (hx : x ∈ I'.ideal U) (g : Γ(Y', U))
    (f : Γ(Y', Y'.affineBasicOpen g))
    (hf : F.ideal (Y'.affineBasicOpen g) = Ideal.span {f}) :
    ∃ n : ℕ, g ^ n * x ∈ F.ideal U * (I'.ideal U).colon (F.ideal U) := by
  have : IsLocalization.Away g Γ(Y', Y'.basicOpen g) := U.2.isLocalization_basicOpen g
  have h1 : Ideal.map (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op))
      (F.ideal U * (I'.ideal U).colon (F.ideal U)) = I'.ideal (Y'.affineBasicOpen g) := by
    rw [Ideal.map_mul, F.map_ideal_basicOpen U g,
      map_colon_basic_open I' F U g]
    exact principal_mul_colon_of_le ⟨f, hf⟩ (hIdealLe2 (Y'.affineBasicOpen g))
  have h2 : (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op)) x ∈
      Ideal.map (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op))
        (F.ideal U * (I'.ideal U).colon (F.ideal U)) := by
    rw [h1, ← I'.map_ideal_basicOpen U g]
    exact Ideal.mem_map_of_mem _ hx
  have h3 : algebraMap Γ(Y', U) Γ(Y', Y'.basicOpen g) x ∈
      Ideal.map (algebraMap Γ(Y', U) Γ(Y', Y'.basicOpen g))
        (F.ideal U * (I'.ideal U).colon (F.ideal U)) := h2
  exact exists_pow_mul_mem_of_mem_map_away g _ x h3

theorem isEffectiveCartierIdeal.mul_colon_ideal_sheaf_of_le [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : isEffectiveCartierIdeal F) (hI : I' ≤ F) :
    F * colonIdealSheaf I' F = I' := by
  have hIdealLe2 : ∀ U : Y.affineOpens, I'.ideal U ≤ F.ideal U := fun U => hI U
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [ideal_mul_on_affine, colon_ideal_sheaf_apply]
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro a ha b hb
    have hb' := Submodule.mem_colon.mp hb a ha
    rw [smul_eq_mul] at hb'
    rw [mul_comm a b]
    exact hb'
  · intro x hx
    have hSpanTop : Ideal.span {g : Γ(Y, U) | ∃ f : Γ(Y, Y.affineBasicOpen g),
        F.ideal (Y.affineBasicOpen g) = Ideal.span {f}} = ⊤ := by
      refine span_eq_top_of_affine_basic_cover U _ ?_
      intro y hy
      obtain ⟨g, hyg, hfg⟩ := exists_basic_open_principal F hF U y hy
      exact ⟨g, hfg, hyg⟩
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hSpanTop x ?_
    intro r
    have hr : ∃ f : Γ(Y, Y.affineBasicOpen (r : Γ(Y, U))),
        F.ideal (Y.affineBasicOpen (r : Γ(Y, U))) = Ideal.span {f} := r.2
    obtain ⟨f, hf⟩ := hr
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_mul_colon F I' hIdealLe2 U x hx (r : Γ(Y, U)) f hf
    exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

theorem isEffectiveCartierIdeal.exists_mul_mem_adjoin [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : isEffectiveCartierIdeal F) (hI : I' ≤ F) :
    ∃ J : Y.IdealSheafData, F * J = I' :=
  ⟨colonIdealSheaf I' F, hF.mul_colon_ideal_sheaf_of_le hI⟩

theorem isEffectiveCartierIdeal.exists_unique_factor_of_le [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : isEffectiveCartierIdeal F) (hI : I' ≤ F) :
    ∃! J : Y.IdealSheafData, F * J = I' := by
  refine ⟨colonIdealSheaf I' F, hF.mul_colon_ideal_sheaf_of_le hI, ?_⟩
  intro J hIndexJ
  exact hF.mul_left_cancel2 (hIndexJ.trans (hF.mul_colon_ideal_sheaf_of_le hI).symm)

variable {X X₁ : Scheme.{u}}

theorem comap_le_exceptional_pow (π : X₁ ⟶ X) {Z I : X.IdealSheafData} {n : ℕ}
    (hI : I ≤ Z ^ n) : I.comap π ≤ exceptionalIdeal π Z ^ n := by
  rw [exceptional_ideal_eq_comap, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
  apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
  exact hI

theorem exists_unique_factor_exceptional_pow [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hDataZ : isEffectiveCartierIdeal (exceptionalIdeal π Z))
    (hI : I ≤ Z ^ n) :
    ∃! J : X₁.IdealSheafData, exceptionalIdeal π Z ^ n * J = I.comap π :=
  (hDataZ.pow n).exists_unique_factor_of_le (comap_le_exceptional_pow π hI)

theorem blowup_exists_unique_pow_quotient [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : isBlowup π Z) (hI : I ≤ Z ^ n) :
    ∃! J : X₁.IdealSheafData, exceptionalIdeal π Z ^ n * J = I.comap π := by
  have hDataZ : isEffectiveCartierIdeal (exceptionalIdeal π Z) := by
    rw [exceptional_ideal_eq_comap]
    exact hπ.1
  exact exists_unique_factor_exceptional_pow π Z I n hDataZ hI

def exceptionalPowerQuotient [IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z I : X.IdealSheafData)
    (n : ℕ) (hBlowup : isBlowup π Z) (_hI : I ≤ Z ^ n) : X₁.IdealSheafData :=
  colonIdealSheaf (I.comap π) (exceptionalIdeal π Z ^ n)

theorem exceptional_pow_mul_quotient [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : isBlowup π Z) (hI : I ≤ Z ^ n) :
    exceptionalIdeal π Z ^ n * exceptionalPowerQuotient π Z I n hπ hI = I.comap π := by
  have hDataZ : isEffectiveCartierIdeal (exceptionalIdeal π Z) := by
    rw [exceptional_ideal_eq_comap]
    exact hπ.1
  have hle : I.comap π ≤ exceptionalIdeal π Z ^ n := comap_le_exceptional_pow π hI
  exact (hDataZ.pow n).mul_colon_ideal_sheaf_of_le hle

theorem eq_exceptional_power_quotient [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : isBlowup π Z) (hI : I ≤ Z ^ n)
    (J : X₁.IdealSheafData) (hIndexJ : exceptionalIdeal π Z ^ n * J = I.comap π) :
    J = exceptionalPowerQuotient π Z I n hπ hI :=
  (blowup_exists_unique_pow_quotient π Z I n hπ hI).unique hIndexJ
    (exceptional_pow_mul_quotient π Z I n hπ hI)

theorem pow_one_quotient_is_exceptional [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (hπ : isBlowup π Z) (hI : I ≤ Z) :
    IsExceptionalQuotient π Z I (exceptionalPowerQuotient π Z I 1 hπ (by simpa using hI)) := by
  have h := exceptional_pow_mul_quotient π Z I 1 hπ (by simpa using hI)
  rw [pow_one] at h
  exact h

theorem exists_unique_exceptional_quotient [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (hπ : isBlowup π Z) (hI : I ≤ Z) :
    ∃! J : X₁.IdealSheafData, IsExceptionalQuotient π Z I J := by
  have hI1 : I ≤ Z ^ 1 := by
    rw [pow_one]
    exact hI
  have h := blowup_exists_unique_pow_quotient π Z I 1 hπ hI1
  rw [pow_one] at h
  exact h

end SchemeGeometry

end
