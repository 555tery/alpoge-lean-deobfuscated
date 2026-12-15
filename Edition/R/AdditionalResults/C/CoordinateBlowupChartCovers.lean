/- Reading edition
Constructs a covering family of coordinate blowup charts by pullback and proves that
affine base charts yield affine domains and pushouts of global section rings.
-/

import Mathlib
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.F.FlatBaseChangeOfBlowups
import R.AdditionalResults.C.CoordinateSubspaceBlowupCharts
import R.AdditionalResults.C.CoordinateBlowupChartIdealTransforms
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry

universe u

structure CoordinateBlowupChart {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : JacobianChart p U m) (S : Finset (Fin m)) (s : Fin m) where
  domain : X₁.Opens
  domainLePreimage : domain ≤ π ⁻¹ᵁ U
  chart2 : JacobianChart (π ≫ p) domain m
  comm : chart2.map ≫ coordinateBlowupChartMap k m S s = π.resLE U domain domainLePreimage ≫ c.map

private theorem exists_open_pullback_domain {X₁ M : Scheme.{u}} (V : X₁.Opens)
    (q : V.toScheme ⟶ M) (W : M.Opens) :
    ∃ (dom : X₁.Opens) (hDomLe : dom ≤ V) (g : dom.toScheme ⟶ W.toScheme)
      (r : dom.toScheme ⟶ V.toScheme),
      IsPullback g r W.ι q ∧ r ≫ V.ι = dom.ι ∧
        ∀ y, q.base y ∈ W → V.ι.base y ∈ dom := by
  classical
  have hdBound2 : Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι) ≤ V := by
    rintro x ⟨y, rfl⟩
    have h1 : V.ι.base ((q ⁻¹ᵁ W).ι.base y) ∈ Set.range V.ι.base := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι] at h1
    exact h1
  obtain ⟨e, he⟩ : ∃ e : (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).toScheme ≅
      (q ⁻¹ᵁ W).toScheme,
      e.hom ≫ ((q ⁻¹ᵁ W).ι ≫ V.ι) = (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).ι :=
    ⟨IsOpenImmersion.isoOfRangeEq (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).ι
        ((q ⁻¹ᵁ W).ι ≫ V.ι) (Scheme.Opens.range_ι _),
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  refine ⟨Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι), hdBound2, e.hom ≫ (q ∣_ W),
    e.hom ≫ (q ⁻¹ᵁ W).ι, ?_, ?_, ?_⟩
  · have h1 : IsPullback e.hom (e.hom ≫ (q ⁻¹ᵁ W).ι) ((q ⁻¹ᵁ W).ι) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have h2 := h1.paste_horiz (isPullback_morphismRestrict q W)
    rwa [Category.id_comp] at h2
  · rw [Category.assoc]
    exact he
  · intro y hy
    exact ⟨⟨y, hy⟩, rfl⟩

private theorem exists_coordinate_blowup_chart_cover {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : JacobianChart p U m) (S : Finset (Fin m)) (Z : X.IdealSheafData)
    (hπ : isBlowup π Z) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) :
    ∃ F : ∀ s : Fin m, s ∈ S → CoordinateBlowupChart π c S s,
      (∀ (s : Fin m) (hs : s ∈ S),
          IsPullback (F s hs).chart2.map
            (π.resLE U (F s hs).domain (F s hs).domainLePreimage)
            (coordinateBlowupChartMap k m S s) c.map) ∧
      (∀ x : ↥X₁, x ∈ π ⁻¹ᵁ U → ∃ (s : Fin m) (hs : s ∈ S), x ∈ (F s hs).domain) := by
  classical
  have : AlgebraicGeometry.Etale c.map := c.etale2
  have : AlgebraicGeometry.Flat c.map := inferInstance
  have hcomap : Z.comap U.ι = (coordinateSubspaceIdeal k m S).comap c.map := by
    rw [← restrict_ideal_eq_comap, hDataZ, JacobianChart.coordinate_ideal_eq_comap]
  have hres : isBlowup (π ∣_ U) ((coordinateSubspaceIdeal k m S).comap c.map) := by
    have h1 := hπ.restrict2 U
    rwa [hcomap] at h1
  obtain ⟨q, -, hq⟩ := (coordinateBlowup_isBlowup k m S).exists_isPullback_of_flat c.map hres
  have key : ∀ (s : Fin m) (hs : s ∈ S), ∃ B : CoordinateBlowupChart π c S s,
      IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map ∧
        ∀ y, q.base y ∈ Scheme.Hom.opensRange (chartInclusionMap k m S s hs) →
          (π ⁻¹ᵁ U).ι.base y ∈ B.domain := by
    intro s hs
    obtain ⟨dom, hle, g, r, hpb, hMapRelation, hmem⟩ :=
      exists_open_pullback_domain (π ⁻¹ᵁ U) q (Scheme.Hom.opensRange (chartInclusionMap k m S s hs))
    have hrange : Set.range (Scheme.Hom.opensRange (chartInclusionMap k m S s hs)).ι.base
        = Set.range (chartInclusionMap k m S s hs).base :=
      Scheme.Opens.range_ι (Scheme.Hom.opensRange (chartInclusionMap k m S s hs))
    obtain ⟨hWEq4, heAux5⟩ : ∃ e : (Scheme.Hom.opensRange (chartInclusionMap k m S s hs)).toScheme ≅
        affineCoordinateSpace k m,
        e.hom ≫ coordinateBlowupChartMap k m S s =
          (Scheme.Hom.opensRange (chartInclusionMap k m S s hs)).ι ≫ coordinateBlowupMap k m S := by
      refine ⟨IsOpenImmersion.isoOfRangeEq
          (Scheme.Hom.opensRange (chartInclusionMap k m S s hs)).ι
          (chartInclusionMap k m S s hs) hrange ≪≫ stageIso2 k m S s hs, ?_⟩
      have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
        (Scheme.Hom.opensRange (chartInclusionMap k m S s hs)).ι
        (chartInclusionMap k m S s hs) hrange
      rw [Iso.trans_hom, Category.assoc, ← chart_comp_blowupMap,
        ← Category.assoc, hfac]
    have hWAux7 : hWEq4.inv ≫ (Scheme.Hom.opensRange (chartInclusionMap k m S s hs)).ι ≫
        coordinateBlowupMap k m S = coordinateBlowupChartMap k m S s := by
      rw [← heAux5, Iso.inv_hom_id_assoc]
    have hleft : r ≫ (π ∣_ U) = π.resLE U dom hle := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι,
        ← Category.assoc, hMapRelation]
    have hsq : IsPullback (g ≫ hWEq4.hom) (π.resLE U dom hle) (coordinateBlowupChartMap k m S s) c.map := by
      have h1 : IsPullback (g ≫ hWEq4.hom) (𝟙 _) hWEq4.inv g :=
        IsPullback.of_vert_isIso ⟨by simp⟩
      have h2 := h1.paste_vert (hpb.paste_vert hq)
      rwa [Category.id_comp, hleft, hWAux7] at h2
    have hRegular5 : AlgebraicGeometry.Etale (g ≫ hWEq4.hom) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip c.etale2
    refine ⟨⟨dom, hle, ⟨g ≫ hWEq4.hom, ?_, hRegular5⟩, hsq.w⟩, hsq, hmem⟩
    calc (g ≫ hWEq4.hom) ≫ affineSpaceProjection2 k m
        = (g ≫ hWEq4.hom) ≫ coordinateBlowupChartMap k m S s ≫ affineSpaceProjection2 k m := by
          rw [blowup_chart_map_comp_projection]
      _ = ((g ≫ hWEq4.hom) ≫ coordinateBlowupChartMap k m S s) ≫ affineSpaceProjection2 k m := by
          simp only [Category.assoc]
      _ = (π.resLE U dom hle ≫ c.map) ≫ affineSpaceProjection2 k m := by rw [hsq.w]
      _ = π.resLE U dom hle ≫ c.map ≫ affineSpaceProjection2 k m := by simp only [Category.assoc]
      _ = π.resLE U dom hle ≫ U.ι ≫ p := by rw [c.map_comp2]
      _ = (π.resLE U dom hle ≫ U.ι) ≫ p := by simp only [Category.assoc]
      _ = (dom.ι ≫ π) ≫ p := by rw [Scheme.Hom.resLE_comp_ι]
      _ = dom.ι ≫ π ≫ p := by simp only [Category.assoc]
  choose F hOneLeF hNormSq using key
  refine ⟨F, hOneLeF, ?_⟩
  intro x hx
  have hx' : x ∈ Set.range (π ⁻¹ᵁ U).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  have hy : q.base y ∈
      (⨆ i : ↥S, Scheme.Hom.opensRange (chartInclusionMap k m S i.1 i.2)) := by
    rw [iSup_chart_ranges_eq_top k m S]
    simp
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨i.1, i.2, hNormSq i.1 i.2 y hi⟩

def coordinateBlowupChart {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : JacobianChart p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : isBlowup π Z) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (s : Fin m) (hs : s ∈ S) : CoordinateBlowupChart π c S s :=
  (exists_coordinate_blowup_chart_cover π c S Z hπ hDataZ).choose s hs

theorem coordinate_blowup_chart_is_pullback {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : JacobianChart p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : isBlowup π Z) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (s : Fin m) (hs : s ∈ S) :
    IsPullback (coordinateBlowupChart π c S hπ hDataZ s hs).chart2.map
      (π.resLE U (coordinateBlowupChart π c S hπ hDataZ s hs).domain
        (coordinateBlowupChart π c S hπ hDataZ s hs).domainLePreimage)
      (coordinateBlowupChartMap k m S s) c.map :=
  (exists_coordinate_blowup_chart_cover π c S Z hπ hDataZ).choose_spec.1 s hs

theorem exists_mem_coordinate_blowup_chart {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : JacobianChart p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : isBlowup π Z) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ U) :
    ∃ (s : Fin m) (hs : s ∈ S), x ∈ (coordinateBlowupChart π c S hπ hDataZ s hs).domain :=
  (exists_coordinate_blowup_chart_cover π c S Z hπ hDataZ).choose_spec.2 x hx

theorem CoordinateBlowupChart.is_affine_domain_of_pullback {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : JacobianChart p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : CoordinateBlowupChart π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    IsAffine B.domain.toScheme := by
  have : IsAffine (affineCoordinateSpace k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (affineSpaceSpecIso k m).hom
  exact AlgebraicGeometry.IsAffine.of_isPullback hB

theorem CoordinateBlowupChart.is_pushout_app_top_of_pullback {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : JacobianChart p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : CoordinateBlowupChart π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    IsPushout (Scheme.Hom.appTop (coordinateBlowupChartMap k m S s)) (Scheme.Hom.appTop c.map)
      (Scheme.Hom.appTop B.chart2.map)
      (Scheme.Hom.appTop (π.resLE U B.domain B.domainLePreimage)) := by
  have : IsAffine (affineCoordinateSpace k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (affineSpaceSpecIso k m).hom
  exact AlgebraicGeometry.isPushout_appTop_of_isPullback hB

end SchemeGeometry

end
