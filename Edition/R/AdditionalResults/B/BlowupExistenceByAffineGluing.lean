/- Reading edition
Constructs blowups of arbitrary schemes by gluing blowups over affine opens and verifies
the universal property through compatible local lifts.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.R.ReesBlowupUniversalProperty
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.R.ReesBlowupIdealOnAffineCharts
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry

private theorem ideal_map_inv_map_hom {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal A) :
    Ideal.map e.inv.hom (Ideal.map e.hom.hom K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem isBlowup.nonempty_lift_int {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : isBlowup π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : isEffectiveCartierIdeal (I.comap g)) :
    ∃ a : W ⟶ X', a ≫ π = g :=
  (h.2 W g hg).exists

noncomputable section

noncomputable def isBlowup.lift {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : isBlowup π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : isEffectiveCartierIdeal (I.comap g)) : W ⟶ X' :=
  (h.nonempty_lift_int g hg).choose

theorem isBlowup.closed_immersion_lift_comp {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : isBlowup π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : isEffectiveCartierIdeal (I.comap g)) :
    h.lift g hg ≫ π = g :=
  (h.nonempty_lift_int g hg).choose_spec

end

theorem isBlowup.lift_injective3 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : isBlowup π I) {W : Scheme.{u}} {g : W ⟶ X}
    (hg : isEffectiveCartierIdeal (I.comap g)) {a b : W ⟶ X'}
    (ha : a ≫ π = g) (hb : b ≫ π = g) : a = b :=
  h.generic_point_ext hg ha hb

theorem isBlowup.comp_iso2 {X X' Y : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : isBlowup π I) (e : X ≅ Y) :
    isBlowup (π ≫ e.hom) (I.comap e.inv) := by
  constructor
  · rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact h.1
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ e.inv) hg
    refine ⟨a, ?_, ?_⟩
    · show a ≫ π ≫ e.hom = g
      rw [← Category.assoc, ha, Category.assoc, e.inv_hom_id, Category.comp_id]
    · intro b hb
      have hb' : b ≫ π ≫ e.hom = g := hb
      refine hu b ?_
      show b ≫ π = g ≫ e.inv
      rw [← hb']
      simp

theorem isBlowup.pullback_openImmersion {X X' U : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : isBlowup π I) (f : U ⟶ X) [IsOpenImmersion f] :
    isBlowup (pullback.snd π f) (I.comap f) := by
  constructor
  · have h1 : (I.comap f).comap (pullback.snd π f)
        = (I.comap π).comap (pullback.fst π f) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        pullback.condition]
    rw [h1]
    exact h.1.comap_of_open_immersion (pullback.fst π f)
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ f) hg
    refine ⟨pullback.lift a g ha, pullback.lift_snd _ _ _, ?_⟩
    intro b hb
    have hb' : b ≫ pullback.snd π f = g := hb
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst]
      refine hu _ ?_
      show (b ≫ pullback.fst π f) ≫ π = g ≫ f
      rw [Category.assoc, pullback.condition, ← Category.assoc, hb']
    · rw [pullback.lift_snd, hb']

private theorem exists_blowup_spec_of_ring (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of R)), isBlowup π I := by
  obtain ⟨J, hIndexJ⟩ : ∃ J : Ideal R, specIdealSheaf J = I := by
    refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      (I.ideal ⟨⊤, isAffineOpen_top _⟩), ?_⟩
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [spec_ideal_sheaf_ideal_top, ideal_map_inv_map_hom]
  refine ⟨blowup J, ReesBlowup.structureMap3 J, ?_⟩
  rw [← hIndexJ]
  exact rees_blowup_is_blowup J

theorem exists_blowup_spec (R : CommRingCat.{u}) (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), isBlowup π I :=
  exists_blowup_spec_of_ring (R : Type u) I

theorem exists_blowup_of_affine (X : Scheme.{u}) [IsAffine X] (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), isBlowup π I := by
  obtain ⟨Y, π, hπ⟩ := exists_blowup_spec Γ(X, ⊤) (I.comap X.isoSpec.inv)
  refine ⟨Y, π ≫ X.isoSpec.inv, ?_⟩
  have h2 := hπ.comp_iso2 X.isoSpec.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rwa [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id,
    Scheme.IdealSheafData.comap_id] at h2

private theorem comp_base_apply {A B C : Scheme.{u}} (u : A ⟶ B) (z : B ⟶ C) (p : A) :
    (u ≫ z).base p = z.base (u.base p) := by simp

private theorem opens_iota_mem {X : Scheme.{u}} (U : X.Opens) (v : U.toScheme) :
    U.ι.base v ∈ U := by
  have h : U.ι.base v ∈ Set.range ⇑U.ι.base := Set.mem_range_self v
  rwa [Scheme.Opens.range_ι] at h

private theorem cartier_comap_open_comp {X P Z : Scheme.{u}} (I : X.IdealSheafData)
    (u : P ⟶ Z) [IsOpenImmersion u] (z : Z ⟶ X) (hz : isEffectiveCartierIdeal (I.comap z)) :
    isEffectiveCartierIdeal (I.comap (u ≫ z)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact hz.comap_of_open_immersion u

private theorem range_id_base (Z : Scheme.{u}) :
    Set.range ⇑(𝟙 Z : Z ⟶ Z).base = Set.univ := by
  refine Set.eq_univ_of_forall (fun v => ⟨v, ?_⟩)
  simp

private theorem pullback_ext_of_monos {Z A B : Scheme.{u}} (a : A ⟶ Z) (b : B ⟶ Z)
    [Mono a] [Mono b] {P : Scheme.{u}} {u v : P ⟶ pullback a b}
    (h : u ≫ pullback.fst a b ≫ a = v ≫ pullback.fst a b ≫ a) : u = v := by
  have h1 : u ≫ pullback.fst a b = v ≫ pullback.fst a b := by
    rw [← cancel_mono a, Category.assoc, Category.assoc]
    exact h
  have h2 : u ≫ pullback.snd a b = v ≫ pullback.snd a b := by
    rw [← cancel_mono b, Category.assoc, Category.assoc, ← pullback.condition]
    exact h
  exact pullback.hom_ext h1 h2

private def IsBlowupOverOpen {X : Scheme.{u}} (I : X.IdealSheafData) (S : X.Opens) {Z : Scheme.{u}}
    (z : Z ⟶ X) : Prop :=
  Set.range ⇑z.base ⊆ (S : Set X) ∧ isEffectiveCartierIdeal (I.comap z) ∧
    ∀ {Y : Scheme.{u}} (y : Y ⟶ X), isEffectiveCartierIdeal (I.comap y) →
      Set.range ⇑y.base ⊆ (S : Set X) → ∃! a : Y ⟶ Z, a ≫ z = y

private theorem open_lift_unique {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : IsBlowupOverOpen I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : isEffectiveCartierIdeal (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X))
    {a b : Y ⟶ Z} (ha : a ≫ z = y) (hb : b ≫ z = y) : a = b := by
  obtain ⟨c, -, hu⟩ := hz.2.2 y hy hr
  rw [hu a ha, hu b hb]

private noncomputable def openLift {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : IsBlowupOverOpen I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : isEffectiveCartierIdeal (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) : Y ⟶ Z :=
  (hz.2.2 y hy hr).choose

private theorem openLift_comp {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : IsBlowupOverOpen I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : isEffectiveCartierIdeal (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) :
    openLift hz y hy hr ≫ z = y :=
  (hz.2.2 y hy hr).choose_spec.1

private theorem isBlowupOverOpen_of_blowup {X Z : Scheme.{u}} {I : X.IdealSheafData} {W : X.Opens}
    {p : Z ⟶ W.toScheme} (h : isBlowup p (I.comap W.ι)) : IsBlowupOverOpen I W (p ≫ W.ι) := by
  have hrange : Set.range ⇑(W.ι).base = (W : Set X) := W.range_ι
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrange]
    rintro _ ⟨v, rfl⟩
    exact ⟨p.base v, by simp⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact h.1
  · intro Y y hy hRangeSubset8
    have hr : Set.range ⇑y.base ⊆ Set.range ⇑W.ι.base := by
      rw [hrange]; exact hRangeSubset8
    have hfac : IsOpenImmersion.lift W.ι y hr ≫ W.ι = y := IsOpenImmersion.lift_fac W.ι y hr
    have hy2 : isEffectiveCartierIdeal ((I.comap W.ι).comap (IsOpenImmersion.lift W.ι y hr)) := by
      rw [← Scheme.IdealSheafData.comap_comp, hfac]; exact hy
    obtain ⟨a, ha, hu⟩ := h.2 Y (IsOpenImmersion.lift W.ι y hr) hy2
    refine ⟨a, ?_, ?_⟩
    · show a ≫ p ≫ W.ι = y
      rw [← Category.assoc, ha, hfac]
    · intro b hb
      have hbComp2 : b ≫ (p ≫ W.ι) = y := hb
      refine hu b ?_
      have hMixedPrime : (b ≫ p) ≫ W.ι = IsOpenImmersion.lift W.ι y hr ≫ W.ι := by
        rw [Category.assoc, hbComp2, hfac]
      exact (cancel_mono W.ι).mp hMixedPrime

private theorem isBlowupOverOpen_inf {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : IsBlowupOverOpen I S z) (T : X.Opens) :
    IsBlowupOverOpen I (S ⊓ T) ((z ⁻¹ᵁ T).ι ≫ z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [comp_base_apply]
    refine TopologicalSpace.Opens.mem_inf.mpr ⟨hz.1 (Set.mem_range_self _), ?_⟩
    exact opens_iota_mem (z ⁻¹ᵁ T) p
  · exact cartier_comap_open_comp I _ z hz.2.1
  · intro Y y hy hr
    have hrS : Set.range ⇑y.base ⊆ (S : Set X) := fun p hp =>
      (TopologicalSpace.Opens.mem_inf.mp (hr hp)).1
    obtain ⟨a, ha, hu⟩ := hz.2.2 y hy hrS
    have hra : Set.range ⇑a.base ⊆ Set.range ⇑(z ⁻¹ᵁ T).ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      show z.base (a.base p) ∈ T
      rw [← comp_base_apply, ha]
      exact (TopologicalSpace.Opens.mem_inf.mp (hr (Set.mem_range_self p))).2
    refine ⟨IsOpenImmersion.lift _ a hra, ?_, ?_⟩
    · show IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y
      rw [← Category.assoc, IsOpenImmersion.lift_fac, ha]
    · intro b hb
      have hbComp2 : b ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y := hb
      have hb' : (b ≫ (z ⁻¹ᵁ T).ι) ≫ z = y := by rw [Category.assoc]; exact hbComp2
      have h1 : b ≫ (z ⁻¹ᵁ T).ι = a := hu _ hb'
      have h2 : IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ (z ⁻¹ᵁ T).ι = a :=
        IsOpenImmersion.lift_fac _ _ _
      exact (cancel_mono (z ⁻¹ᵁ T).ι).mp (by rw [h1, h2])

private theorem exists_blowup_affineOpen {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ (U : X.Opens).toScheme),
      isBlowup p (I.comap (U : X.Opens).ι) := by
  have : IsAffine (U : X.Opens).toScheme := U.2
  exact exists_blowup_of_affine _ _

private noncomputable def affineOpenBlowup {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    Scheme.{u} :=
  (exists_blowup_affineOpen I U).choose

private noncomputable def affineOpenBlowupProj {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    affineOpenBlowup I U ⟶ (U : X.Opens).toScheme :=
  (exists_blowup_affineOpen I U).choose_spec.choose

private theorem affineOpenBlowupProj_isBlowup {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    isBlowup (affineOpenBlowupProj I U) (I.comap (U : X.Opens).ι) :=
  (exists_blowup_affineOpen I U).choose_spec.choose_spec

private noncomputable def chartToBase {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    affineOpenBlowup I U ⟶ X :=
  affineOpenBlowupProj I U ≫ (U : X.Opens).ι

private theorem chartToBase_isBlowupOverOpen {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    IsBlowupOverOpen I (U : X.Opens) (chartToBase I U) :=
  isBlowupOverOpen_of_blowup (affineOpenBlowupProj_isBlowup I U)

private noncomputable def overlapOpen {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (affineOpenBlowup I i).Opens :=
  (chartToBase I i) ⁻¹ᵁ (j : X.Opens)

private noncomputable def overlapInclusion {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (overlapOpen I i j).toScheme ⟶ affineOpenBlowup I i :=
  (overlapOpen I i j).ι

private theorem overlapInclusion_eq {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlapInclusion I i j = (overlapOpen I i j).ι := rfl

private theorem isOpenImmersion_overlapInclusion {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : IsOpenImmersion (overlapInclusion I i j) := by
  rw [overlapInclusion_eq]
  infer_instance

private noncomputable def overlapToBase {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (overlapOpen I i j).toScheme ⟶ X :=
  overlapInclusion I i j ≫ chartToBase I i

private theorem overlapToBase_eq {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlapToBase I i j = overlapInclusion I i j ≫ chartToBase I i := rfl

private theorem overlapToBase_isBlowupOverOpen {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    IsBlowupOverOpen I ((i : X.Opens) ⊓ (j : X.Opens)) (overlapToBase I i j) :=
  isBlowupOverOpen_inf (chartToBase_isBlowupOverOpen I i) (j : X.Opens)

private theorem overlapToBase_mem_inf {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) (p : (overlapOpen I i j).toScheme) :
    (overlapToBase I i j).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) :=
  (overlapToBase_isBlowupOverOpen I i j).1 (Set.mem_range_self p)

private theorem range_overlapToBase_subset_inf_comm {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    Set.range ⇑(overlapToBase I i j).base ⊆ (((j : X.Opens) ⊓ (i : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (overlapToBase_mem_inf I i j p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (overlapToBase_mem_inf I i j p)).1⟩

private noncomputable def overlapTransition {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (overlapOpen I i j).toScheme ⟶ (overlapOpen I j i).toScheme :=
  openLift (overlapToBase_isBlowupOverOpen I j i) (overlapToBase I i j)
    (overlapToBase_isBlowupOverOpen I i j).2.1 (range_overlapToBase_subset_inf_comm I i j)

private theorem overlapTransition_comp_toBase {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlapTransition I i j ≫ overlapToBase I j i = overlapToBase I i j :=
  openLift_comp _ _ _ _

private theorem isIso_self_overlapInclusion {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsIso (overlapInclusion I i i) := by
  have := isOpenImmersion_overlapInclusion I i i
  have e2 : ((overlapOpen I i i : (affineOpenBlowup I i).Opens) : Set (affineOpenBlowup I i)) = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    show (chartToBase I i).base v ∈ (i : X.Opens)
    exact (chartToBase_isBlowupOverOpen I i).1 (Set.mem_range_self v)
  have h1 : Set.range ⇑(overlapInclusion I i i).base
      = Set.range ⇑(𝟙 (affineOpenBlowup I i) : affineOpenBlowup I i ⟶ affineOpenBlowup I i).base := by
    rw [overlapInclusion_eq, Scheme.Opens.range_ι, e2, range_id_base]
  have h2 := IsOpenImmersion.isoOfRangeEq_hom_fac (overlapInclusion I i i) (𝟙 (affineOpenBlowup I i)) h1
  rw [Category.comp_id] at h2
  rw [← h2]
  infer_instance

private theorem overlapTransition_self {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens) :
    overlapTransition I i i = 𝟙 ((overlapOpen I i i).toScheme) := by
  have := isOpenImmersion_overlapInclusion I i i
  rw [← cancel_mono (overlapInclusion I i i)]
  refine open_lift_unique (chartToBase_isBlowupOverOpen I i) (overlapToBase I i i)
    (overlapToBase_isBlowupOverOpen I i i).2.1 ?_ ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact (TopologicalSpace.Opens.mem_inf.mp (overlapToBase_mem_inf I i i p)).1
  · rw [Category.assoc, ← overlapToBase_eq, overlapTransition_comp_toBase]
  · rw [Category.id_comp, ← overlapToBase_eq]

private noncomputable def tripleOverlapToBase {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) : pullback (overlapInclusion I i j) (overlapInclusion I i k) ⟶ X :=
  pullback.fst (overlapInclusion I i j) (overlapInclusion I i k) ≫ overlapToBase I i j

private theorem tripleOverlapToBase_eq {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    tripleOverlapToBase I i j k
      = pullback.fst (overlapInclusion I i j) (overlapInclusion I i k) ≫ overlapToBase I i j := rfl

private theorem cartier_comap_tripleOverlapToBase {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    isEffectiveCartierIdeal (I.comap (tripleOverlapToBase I i j k)) := by
  have := isOpenImmersion_overlapInclusion I i j
  have := isOpenImmersion_overlapInclusion I i k
  have h : tripleOverlapToBase I i j k
      = (pullback.fst (overlapInclusion I i j) (overlapInclusion I i k) ≫ overlapInclusion I i j)
        ≫ chartToBase I i := by
    rw [tripleOverlapToBase_eq, overlapToBase_eq, Category.assoc]
  rw [h]
  exact cartier_comap_open_comp I _ (chartToBase I i) (chartToBase_isBlowupOverOpen I i).2.1

private theorem tripleOverlap_mem_first_second {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (overlapInclusion I i j) (overlapInclusion I i k))) :
    (tripleOverlapToBase I i j k).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) := by
  rw [tripleOverlapToBase_eq, comp_base_apply]
  exact (overlapToBase_isBlowupOverOpen I i j).1 (Set.mem_range_self _)

private theorem tripleOverlap_mem_first_third {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (overlapInclusion I i j) (overlapInclusion I i k))) :
    (tripleOverlapToBase I i j k).base p ∈ ((i : X.Opens) ⊓ (k : X.Opens)) := by
  have h : tripleOverlapToBase I i j k
      = pullback.snd (overlapInclusion I i j) (overlapInclusion I i k) ≫ overlapToBase I i k := by
    rw [tripleOverlapToBase_eq, overlapToBase_eq, overlapToBase_eq, ← Category.assoc,
      ← Category.assoc, pullback.condition]
  rw [h, comp_base_apply]
  exact (overlapToBase_isBlowupOverOpen I i k).1 (Set.mem_range_self _)

private theorem tripleOverlap_range_subset_first {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(tripleOverlapToBase I i j k).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (tripleOverlap_mem_first_second I i j k p)).1

private theorem tripleOverlap_range_subset_second {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(tripleOverlapToBase I i j k).base ⊆ ((j : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (tripleOverlap_mem_first_second I i j k p)).2

private theorem tripleOverlap_range_subset_last_two {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(tripleOverlapToBase I i j k).base
      ⊆ (((j : X.Opens) ⊓ (k : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (tripleOverlap_mem_first_second I i j k p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (tripleOverlap_mem_first_third I i j k p)).2⟩

private noncomputable def tripleToOppositeOverlap {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (overlapInclusion I i j) (overlapInclusion I i k) ⟶ (overlapOpen I j k).toScheme :=
  openLift (overlapToBase_isBlowupOverOpen I j k) (tripleOverlapToBase I i j k)
    (cartier_comap_tripleOverlapToBase I i j k) (tripleOverlap_range_subset_last_two I i j k)

private theorem tripleToOppositeOverlap_comp_toBase {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    tripleToOppositeOverlap I i j k ≫ overlapToBase I j k = tripleOverlapToBase I i j k :=
  openLift_comp _ _ _ _

private theorem tripleToOppositeOverlap_compat {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    tripleToOppositeOverlap I i j k ≫ overlapInclusion I j k
      = (pullback.fst (overlapInclusion I i j) (overlapInclusion I i k) ≫ overlapTransition I i j)
        ≫ overlapInclusion I j i := by
  refine open_lift_unique (chartToBase_isBlowupOverOpen I j) (tripleOverlapToBase I i j k)
    (cartier_comap_tripleOverlapToBase I i j k) (tripleOverlap_range_subset_second I i j k) ?_ ?_
  · rw [Category.assoc, ← overlapToBase_eq, tripleToOppositeOverlap_comp_toBase]
  · rw [Category.assoc, ← overlapToBase_eq, Category.assoc, overlapTransition_comp_toBase,
      tripleOverlapToBase_eq]

private noncomputable def tripleTransition {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (overlapInclusion I i j) (overlapInclusion I i k)
      ⟶ pullback (overlapInclusion I j k) (overlapInclusion I j i) :=
  pullback.lift (tripleToOppositeOverlap I i j k)
    (pullback.fst (overlapInclusion I i j) (overlapInclusion I i k) ≫ overlapTransition I i j)
    (tripleToOppositeOverlap_compat I i j k)

private theorem tripleTransition_eq {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    tripleTransition I i j k
      = pullback.lift (tripleToOppositeOverlap I i j k)
          (pullback.fst (overlapInclusion I i j) (overlapInclusion I i k) ≫ overlapTransition I i j)
          (tripleToOppositeOverlap_compat I i j k) := rfl

private theorem tripleTransition_comp_snd {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    tripleTransition I i j k ≫ pullback.snd (overlapInclusion I j k) (overlapInclusion I j i)
      = pullback.fst (overlapInclusion I i j) (overlapInclusion I i k) ≫ overlapTransition I i j := by
  rw [tripleTransition_eq]
  exact pullback.lift_snd _ _ _

private theorem tripleTransition_comp_toBase {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    tripleTransition I i j k ≫ tripleOverlapToBase I j k i
      = tripleOverlapToBase I i j k := by
  rw [tripleOverlapToBase_eq, tripleTransition_eq, ← Category.assoc, pullback.lift_fst,
    tripleToOppositeOverlap_comp_toBase]

private theorem tripleTransition_cocycle {X : Scheme.{u}} (I : X.IdealSheafData) (i j k : X.affineOpens) :
    tripleTransition I i j k ≫ tripleTransition I j k i ≫ tripleTransition I k i j
      = 𝟙 (pullback (overlapInclusion I i j) (overlapInclusion I i k)) := by
  have := isOpenImmersion_overlapInclusion I i j
  have := isOpenImmersion_overlapInclusion I i k
  refine pullback_ext_of_monos (overlapInclusion I i j) (overlapInclusion I i k) ?_
  refine open_lift_unique (chartToBase_isBlowupOverOpen I i) (tripleOverlapToBase I i j k)
    (cartier_comap_tripleOverlapToBase I i j k) (tripleOverlap_range_subset_first I i j k) ?_ ?_
  · simp only [Category.assoc]
    rw [← overlapToBase_eq, ← tripleOverlapToBase_eq, tripleTransition_comp_toBase,
      tripleTransition_comp_toBase, tripleTransition_comp_toBase]
  · simp only [Category.id_comp, Category.assoc]
    rw [← overlapToBase_eq, ← tripleOverlapToBase_eq]

private noncomputable def blowupGlueData {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.GlueData where
  toGlueData :=
    { J := X.affineOpens
      U := fun i => affineOpenBlowup I i
      V := fun p => (overlapOpen I p.1 p.2).toScheme
      f := fun i j => overlapInclusion I i j
      f_mono := fun i j => by
        have := isOpenImmersion_overlapInclusion I i j
        infer_instance
      f_hasPullback := fun i j k => by
        have := isOpenImmersion_overlapInclusion I i j
        have := isOpenImmersion_overlapInclusion I i k
        infer_instance
      f_id := fun i => isIso_self_overlapInclusion I i
      t := fun i j => overlapTransition I i j
      t_id := fun i => overlapTransition_self I i
      t' := fun i j k => tripleTransition I i j k
      t_fac := fun i j k => tripleTransition_comp_snd I i j k
      cocycle := fun i j k => tripleTransition_cocycle I i j k }
  f_open := fun i j => isOpenImmersion_overlapInclusion I i j

private noncomputable def gluedBlowup {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (blowupGlueData I).glued

private noncomputable def chartInclusion2 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : affineOpenBlowup I i ⟶ gluedBlowup I :=
  (blowupGlueData I).ι i

private theorem isOpenImmersion_chartInclusion {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsOpenImmersion (chartInclusion2 I i) :=
  (blowupGlueData I).ι_isOpenImmersion i

private theorem overlapTransition_chart_compat {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlapTransition I i j ≫ overlapInclusion I j i ≫ chartInclusion2 I j
      = overlapInclusion I i j ≫ chartInclusion2 I i :=
  (blowupGlueData I).glue_condition i j

private theorem exists_chart_preimage2 {X : Scheme.{u}} (I : X.IdealSheafData)
    (p : gluedBlowup I) :
    ∃ (j : X.affineOpens) (y : affineOpenBlowup I j), (chartInclusion2 I j).base y = p := by
  obtain ⟨j, y, hy⟩ := (blowupGlueData I).ι_jointly_surjective p
  exact ⟨j, y, hy⟩

private theorem chartToBase_pullback_compat {X : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) :
    pullback.fst (chartInclusion2 I x) (chartInclusion2 I y) ≫ chartToBase I x
      = pullback.snd (chartInclusion2 I x) (chartInclusion2 I y) ≫ chartToBase I y := by
  obtain ⟨m, hm1, hHalfBound⟩ := PullbackCone.IsLimit.lift' ((blowupGlueData I).vPullbackConeIsLimit x y)
    (pullback.fst (chartInclusion2 I x) (chartInclusion2 I y))
    (pullback.snd (chartInclusion2 I x) (chartInclusion2 I y)) pullback.condition
  have e1 : m ≫ overlapInclusion I x y = pullback.fst (chartInclusion2 I x) (chartInclusion2 I y) := hm1
  have e2 : m ≫ (overlapTransition I x y ≫ overlapInclusion I y x)
      = pullback.snd (chartInclusion2 I x) (chartInclusion2 I y) := hHalfBound
  have key : overlapInclusion I x y ≫ chartToBase I x
      = (overlapTransition I x y ≫ overlapInclusion I y x) ≫ chartToBase I y := by
    rw [Category.assoc]
    exact (overlapTransition_comp_toBase I x y).symm
  have A : pullback.fst (chartInclusion2 I x) (chartInclusion2 I y) ≫ chartToBase I x
      = m ≫ (overlapInclusion I x y ≫ chartToBase I x) :=
    (congrArg (fun t => t ≫ chartToBase I x) e1).symm.trans
      (Category.assoc m (overlapInclusion I x y) (chartToBase I x))
  have B : pullback.snd (chartInclusion2 I x) (chartInclusion2 I y) ≫ chartToBase I y
      = m ≫ ((overlapTransition I x y ≫ overlapInclusion I y x) ≫ chartToBase I y) :=
    (congrArg (fun t => t ≫ chartToBase I y) e2).symm.trans
      (Category.assoc m (overlapTransition I x y ≫ overlapInclusion I y x) (chartToBase I y))
  exact A.trans ((congrArg (fun t => m ≫ t) key).trans B.symm)

private noncomputable def gluedProjection {X : Scheme.{u}} (I : X.IdealSheafData) :
    gluedBlowup I ⟶ X :=
  (blowupGlueData I).openCover.glueMorphisms (fun i => chartToBase I i)
    (fun x y => chartToBase_pullback_compat I x y)

private theorem chartInclusion_comp_gluedProjection {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : chartInclusion2 I i ≫ gluedProjection I = chartToBase I i :=
  (blowupGlueData I).openCover.ι_glueMorphisms _ _ i

private theorem gluedProjection_chart_base_apply {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) (v : affineOpenBlowup I i) :
    (gluedProjection I).base ((chartInclusion2 I i).base v) = (chartToBase I i).base v := by
  rw [← comp_base_apply, chartInclusion_comp_gluedProjection]

private theorem mem_chart_range_of_projection_mem {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens)
    (p : gluedBlowup I) (hp : (gluedProjection I).base p ∈ (i : X.Opens)) :
    p ∈ Set.range ⇑(chartInclusion2 I i).base := by
  obtain ⟨j, y, hy⟩ := exists_chart_preimage2 I p
  have h1 : (chartToBase I j).base y ∈ (i : X.Opens) := by
    rw [← gluedProjection_chart_base_apply I j y, hy]
    exact hp
  have h2 : y ∈ Set.range ⇑(overlapInclusion I j i).base := by
    rw [overlapInclusion_eq, Scheme.Opens.range_ι]
    exact h1
  obtain ⟨v, hWitness⟩ := h2
  have hcb : (overlapTransition I j i ≫ overlapInclusion I i j ≫ chartInclusion2 I i).base v
      = (overlapInclusion I j i ≫ chartInclusion2 I j).base v := by
    rw [overlapTransition_chart_compat I j i]
  rw [comp_base_apply, comp_base_apply, comp_base_apply] at hcb
  refine ⟨(overlapInclusion I i j).base ((overlapTransition I j i).base v), ?_⟩
  rw [hcb, hWitness]
  exact hy

private theorem chart_lifts_agree_in_gluedBlowup {X P : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) (q : P ⟶ X) (hq : isEffectiveCartierIdeal (I.comap q))
    (hx : Set.range ⇑q.base ⊆ ((x : X.Opens) : Set X))
    (hy : Set.range ⇑q.base ⊆ ((y : X.Opens) : Set X))
    {ax : P ⟶ affineOpenBlowup I x} {ay : P ⟶ affineOpenBlowup I y}
    (hax : ax ≫ chartToBase I x = q) (hay : ay ≫ chartToBase I y = q) :
    ax ≫ chartInclusion2 I x = ay ≫ chartInclusion2 I y := by
  have hxy : Set.range ⇑q.base ⊆ (((x : X.Opens) ⊓ (y : X.Opens)) : Set X) :=
    fun w hw => TopologicalSpace.Opens.mem_inf.mpr ⟨hx hw, hy hw⟩
  have hb1 : openLift (overlapToBase_isBlowupOverOpen I x y) q hq hxy ≫ overlapToBase I x y = q :=
    openLift_comp _ _ _ _
  have e1 : ax = openLift (overlapToBase_isBlowupOverOpen I x y) q hq hxy ≫ overlapInclusion I x y := by
    refine open_lift_unique (chartToBase_isBlowupOverOpen I x) q hq hx hax ?_
    rw [Category.assoc, ← overlapToBase_eq, hb1]
  have e2 : ay = (openLift (overlapToBase_isBlowupOverOpen I x y) q hq hxy ≫ overlapTransition I x y)
      ≫ overlapInclusion I y x := by
    refine open_lift_unique (chartToBase_isBlowupOverOpen I y) q hq hy hay ?_
    rw [Category.assoc, ← overlapToBase_eq, Category.assoc, overlapTransition_comp_toBase, hb1]
  rw [e1, e2]
  simp only [Category.assoc, ← overlapTransition_chart_compat I x y]

private noncomputable def affineOpenPreimage {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    W.Opens :=
  g ⁻¹ᵁ (i : X.Opens)

private noncomputable def restrictedBaseMap {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    (affineOpenPreimage g i).toScheme ⟶ X :=
  (affineOpenPreimage g i).ι ≫ g

private theorem restrictedBaseMap_eq {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    restrictedBaseMap g i = (affineOpenPreimage g i).ι ≫ g := rfl

private theorem cartier_comap_restrictedBaseMap {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : isEffectiveCartierIdeal (I.comap g)) (i : X.affineOpens) :
    isEffectiveCartierIdeal (I.comap (restrictedBaseMap g i)) :=
  cartier_comap_open_comp I _ g hg

private theorem range_restrictedBaseMap_subset {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    Set.range ⇑(restrictedBaseMap g i).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  rw [restrictedBaseMap_eq, comp_base_apply]
  exact opens_iota_mem (affineOpenPreimage g i) p

private noncomputable def chartLift2 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : isEffectiveCartierIdeal (I.comap g)) (i : X.affineOpens) :
    (affineOpenPreimage g i).toScheme ⟶ affineOpenBlowup I i :=
  openLift (chartToBase_isBlowupOverOpen I i) (restrictedBaseMap g i) (cartier_comap_restrictedBaseMap I g hg i)
    (range_restrictedBaseMap_subset g i)

private theorem chartLift_comp_chartToBase {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : isEffectiveCartierIdeal (I.comap g)) (i : X.affineOpens) :
    chartLift2 I g hg i ≫ chartToBase I i = restrictedBaseMap g i :=
  openLift_comp _ _ _ _

private noncomputable def affinePreimageCover {X W : Scheme.{u}} (g : W ⟶ X) : W.OpenCover :=
  Scheme.Cover.mkOfCovers X.affineOpens (fun i => (affineOpenPreimage g i).toScheme)
    (fun i => (affineOpenPreimage g i).ι)
    (fun w => by
      obtain ⟨i, hi⟩ := X.exists_affineOpen_mem (g.base w)
      have hw : w ∈ Set.range ⇑(affineOpenPreimage g i).ι.base := by
        rw [Scheme.Opens.range_ι]
        exact hi
      obtain ⟨v, hWitness⟩ := hw
      exact ⟨i, v, hWitness⟩)

private theorem hom_ext_affinePreimageCover {X W : Scheme.{u}} (g : W ⟶ X) {Z : Scheme.{u}} (a b : W ⟶ Z)
    (h : ∀ i : X.affineOpens, (affineOpenPreimage g i).ι ≫ a = (affineOpenPreimage g i).ι ≫ b) : a = b := by
  refine (affinePreimageCover g).hom_ext a b (fun i => ?_)
  exact h i

private theorem chartLift_overlap_compat {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : isEffectiveCartierIdeal (I.comap g)) (x y : X.affineOpens) :
    pullback.fst (affineOpenPreimage g x).ι (affineOpenPreimage g y).ι ≫ (chartLift2 I g hg x ≫ chartInclusion2 I x)
      = pullback.snd (affineOpenPreimage g x).ι (affineOpenPreimage g y).ι
        ≫ (chartLift2 I g hg y ≫ chartInclusion2 I y) := by
  have hxy : pullback.fst (affineOpenPreimage g x).ι (affineOpenPreimage g y).ι ≫ restrictedBaseMap g x
      = pullback.snd (affineOpenPreimage g x).ι (affineOpenPreimage g y).ι ≫ restrictedBaseMap g y := by
    rw [restrictedBaseMap_eq, restrictedBaseMap_eq, ← Category.assoc, ← Category.assoc, pullback.condition]
  have hCenterAux : isEffectiveCartierIdeal (I.comap
      (pullback.fst (affineOpenPreimage g x).ι (affineOpenPreimage g y).ι ≫ restrictedBaseMap g x)) := by
    have h : pullback.fst (affineOpenPreimage g x).ι (affineOpenPreimage g y).ι ≫ restrictedBaseMap g x
        = (pullback.fst (affineOpenPreimage g x).ι (affineOpenPreimage g y).ι ≫ (affineOpenPreimage g x).ι) ≫ g := by
      rw [restrictedBaseMap_eq, Category.assoc]
    rw [h]
    exact cartier_comap_open_comp I _ g hg
  have hrx : Set.range ⇑(pullback.fst (affineOpenPreimage g x).ι (affineOpenPreimage g y).ι ≫ restrictedBaseMap g x).base
      ⊆ ((x : X.Opens) : Set X) := by
    rintro _ ⟨p, rfl⟩
    rw [comp_base_apply]
    exact range_restrictedBaseMap_subset g x (Set.mem_range_self _)
  have hRangeSubset8 : Set.range ⇑(pullback.fst (affineOpenPreimage g x).ι (affineOpenPreimage g y).ι ≫ restrictedBaseMap g x).base
      ⊆ ((y : X.Opens) : Set X) := by
    rw [hxy]
    rintro _ ⟨p, rfl⟩
    rw [comp_base_apply]
    exact range_restrictedBaseMap_subset g y (Set.mem_range_self _)
  rw [← Category.assoc, ← Category.assoc]
  refine chart_lifts_agree_in_gluedBlowup I x y
    (pullback.fst (affineOpenPreimage g x).ι (affineOpenPreimage g y).ι ≫ restrictedBaseMap g x) hCenterAux hrx hRangeSubset8 ?_ ?_
  · rw [Category.assoc, chartLift_comp_chartToBase]
  · rw [Category.assoc, chartLift_comp_chartToBase, hxy]

private noncomputable def gluedLift {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : isEffectiveCartierIdeal (I.comap g)) : W ⟶ gluedBlowup I :=
  (affinePreimageCover g).glueMorphisms (fun i => chartLift2 I g hg i ≫ chartInclusion2 I i)
    (fun x y => chartLift_overlap_compat I g hg x y)

private theorem restrict_gluedLift {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : isEffectiveCartierIdeal (I.comap g)) (i : X.affineOpens) :
    (affineOpenPreimage g i).ι ≫ gluedLift I g hg = chartLift2 I g hg i ≫ chartInclusion2 I i :=
  (affinePreimageCover g).ι_glueMorphisms _ _ i

private theorem gluedLift_comp_gluedProjection {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : isEffectiveCartierIdeal (I.comap g)) : gluedLift I g hg ≫ gluedProjection I = g := by
  refine hom_ext_affinePreimageCover g (gluedLift I g hg ≫ gluedProjection I) g (fun i => ?_)
  rw [← Category.assoc, restrict_gluedLift, Category.assoc, chartInclusion_comp_gluedProjection, chartLift_comp_chartToBase,
    restrictedBaseMap_eq]

private theorem gluedLift_unique {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : isEffectiveCartierIdeal (I.comap g)) (b : W ⟶ gluedBlowup I)
    (hb : b ≫ gluedProjection I = g) : b = gluedLift I g hg := by
  refine hom_ext_affinePreimageCover g b (gluedLift I g hg) (fun i => ?_)
  rw [restrict_gluedLift]
  have hr : Set.range ⇑((affineOpenPreimage g i).ι ≫ b).base ⊆ Set.range ⇑(chartInclusion2 I i).base := by
    rintro _ ⟨p, rfl⟩
    refine mem_chart_range_of_projection_mem I i _ ?_
    rw [← comp_base_apply, Category.assoc, hb]
    exact range_restrictedBaseMap_subset g i (Set.mem_range_self p)
  have := isOpenImmersion_chartInclusion I i
  have hc : IsOpenImmersion.lift (chartInclusion2 I i) ((affineOpenPreimage g i).ι ≫ b) hr ≫ chartInclusion2 I i
      = (affineOpenPreimage g i).ι ≫ b := IsOpenImmersion.lift_fac _ _ _
  have hcBound3 : IsOpenImmersion.lift (chartInclusion2 I i) ((affineOpenPreimage g i).ι ≫ b) hr ≫ chartToBase I i
      = restrictedBaseMap g i := by
    rw [← chartInclusion_comp_gluedProjection I i, ← Category.assoc, hc, Category.assoc, hb, restrictedBaseMap_eq]
  have hc3 : IsOpenImmersion.lift (chartInclusion2 I i) ((affineOpenPreimage g i).ι ≫ b) hr
      = chartLift2 I g hg i :=
    open_lift_unique (chartToBase_isBlowupOverOpen I i) (restrictedBaseMap g i) (cartier_comap_restrictedBaseMap I g hg i)
      (range_restrictedBaseMap_subset g i) hcBound3 (chartLift_comp_chartToBase I g hg i)
  rw [← hc, hc3]

private theorem gluedProjection_isBlowup {X : Scheme.{u}} (I : X.IdealSheafData) :
    isBlowup (gluedProjection I) I := by
  constructor
  · have : ∀ i : X.affineOpens, IsOpenImmersion (chartInclusion2 I i) := fun i =>
      isOpenImmersion_chartInclusion I i
    refine isEffectiveCartierIdeal.of_open_cover (I.comap (gluedProjection I))
      (fun i => affineOpenBlowup I i) (fun i => chartInclusion2 I i) ?_ ?_
    · intro p
      obtain ⟨j, y, hy⟩ := exists_chart_preimage2 I p
      exact ⟨j, y, hy⟩
    · intro i
      rw [← Scheme.IdealSheafData.comap_comp, chartInclusion_comp_gluedProjection]
      exact (chartToBase_isBlowupOverOpen I i).2.1
  · intro W g hg
    exact ⟨gluedLift I g hg, gluedLift_comp_gluedProjection I g hg,
      fun b hb => gluedLift_unique I g hg b hb⟩

theorem exists_blowup (X : Scheme.{u}) (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), isBlowup π I :=
  ⟨gluedBlowup I, gluedProjection I, gluedProjection_isBlowup I⟩

noncomputable section

noncomputable def exists_tangent_cone {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (exists_blowup X I).choose

noncomputable def exists_tangent_cone.proj {X : Scheme.{u}} (I : X.IdealSheafData) : exists_tangent_cone I ⟶ X :=
  (exists_blowup X I).choose_spec.choose

end

theorem exists_tangent_cone.proj_isBlowup {X : Scheme.{u}} (I : X.IdealSheafData) :
    isBlowup (exists_tangent_cone.proj I) I :=
  (exists_blowup X I).choose_spec.choose_spec

end SchemeGeometry
