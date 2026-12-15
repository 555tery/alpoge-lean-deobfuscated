/- Reading edition
Proves that two morphisms into the Rees blowup of an ideal agreeing after the structure
map are equal when the pulled back ideal is locally principal by nonzerodivisors, using
affine chart computations.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.R.ReesBlowupIdealOnAffineCharts
import R.AdditionalResults.R.ReesAlgebraGradingAndGenerators
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemeGeometry

universe u

def specSectionsHom {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) : A →+* ↥Γ(W, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom

theorem spec_sections_hom_apply {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (r : A) :
    specSectionsHom g V r =
      (g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r) := rfl

theorem spec_sections_hom_restrict {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) {V V' : W.Opens} (hV : V' ≤ V) (r : A) :
    specSectionsHom g V' r =
      (W.presheaf.map (homOfLE hV).op).hom (specSectionsHom g V r) := by
  have hMapEq12 : W.presheaf.map
        (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V' ≤ g ⁻¹ᵁ ⊤)).op
      = W.presheaf.map
          (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op ≫
        W.presheaf.map (homOfLE hV).op :=
    W.presheaf.map_comp
      (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op
      (homOfLE hV).op
  have key : g.appLE ⊤ V' (le_top.trans (Scheme.Hom.preimage_top g).ge) =
      g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge) ≫
        W.presheaf.map (homOfLE hV).op := by
    show g.app ⊤ ≫ W.presheaf.map
          (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V' ≤ g ⁻¹ᵁ ⊤)).op
        = (g.app ⊤ ≫ W.presheaf.map
            (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op) ≫
          W.presheaf.map (homOfLE hV).op
    rw [Category.assoc, ← hMapEq12]
  exact congrArg
    (fun φ : Γ(Spec (CommRingCat.of A), (⊤ : (Spec (CommRingCat.of A)).Opens)) ⟶ Γ(W, V') =>
      φ.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r)) key

theorem spec_ideal_comap_ideal {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of R)) (V : W.affineOpens) :
    ((specIdealSheaf I).comap g).ideal V = Ideal.map (specSectionsHom g (V : W.Opens)) I := by
  have h1 := Scheme.IdealSheafData.comap_ideal_eq_map (specIdealSheaf I) g
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ V
      (le_top.trans (Scheme.Hom.preimage_top g).ge)
  rw [spec_ideal_sheaf_ideal_top, Ideal.map_map] at h1
  exact h1

private theorem localization_mk_pow {A : Type u} [CommRing A] (S : Submonoid A) (x : A)
    (n : ℕ) :
    Localization.mk x (1 : S) ^ n = Localization.mk (x ^ n) (1 : S) := by
  rw [Localization.mk_one_eq_algebraMap, Localization.mk_one_eq_algebraMap, map_pow]

private theorem chart_ring_map_val {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I) (r : R) :
    (polynomialMap I a r).val =
      Localization.mk ((reesDegreeZeroEquiv I r : ↥(reesComponent I 0)) : ↥(reesAlgebra I))
        (1 : ↥(Submonoid.powers (reesGenerator I a))) := by
  rw [chart_ring_map_apply]
  rfl

theorem exists_pow_mul_eq_rees_chart {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I)
    (z : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) :
    ∃ (n : ℕ) (r : R), z * polynomialMap I a (a : R) ^ n = polynomialMap I a r := by
  obtain ⟨k, hk⟩ := z.den_mem
  obtain ⟨s, hs, hnum⟩ := (mem_rees_component_iff_monomial I z.deg z.num).mp z.num_mem_deg
  have hDenPolynomial : ((z.den : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial k ((a : R) ^ k) := by
    rw [← hk]
    simp [coe_rees_generator, Polynomial.monomial_pow]
  by_cases hik : z.deg = k
  · refine ⟨k, s, ?_⟩
    apply HomogeneousLocalization.val_injective
    have key : z.num * ((reesDegreeZeroEquiv I (a : R) : ↥(reesComponent I 0)) : ↥(reesAlgebra I)) ^ k
        = z.den * ((reesDegreeZeroEquiv I s : ↥(reesComponent I 0)) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      push_cast
      rw [hnum, hDenPolynomial, hik, coe_rees_degree_zero_equiv, coe_rees_degree_zero_equiv,
        ← Polynomial.C_pow, ← Polynomial.monomial_zero_left, ← Polynomial.monomial_zero_left,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, mul_comm]
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, chart_ring_map_val, localization_mk_pow, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simpa using key⟩
  · refine ⟨0, 0, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hak : (a : R) ^ k = 0 := by
      have h0 := (mem_rees_component_iff_coeff_zero I z.deg z.den).mp z.den_mem_deg k (Ne.symm hik)
      rw [hDenPolynomial] at h0
      simpa using h0
    have hDenAux : (z.den : ↥(reesAlgebra I)) = 0 := by
      apply Subtype.ext
      rw [hDenPolynomial, hak]
      simp
    have hZeroMem : (0 : ↥(reesAlgebra I)) ∈ Submonoid.powers (reesGenerator I a) := ⟨k, hk.trans hDenAux⟩
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, chart_ring_map_val, localization_mk_pow, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨0, hZeroMem⟩, by simp [hDenAux]⟩

def chartSectionsHom {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ blowup I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (chartInclusion I b ''ᵁ ⊤)) :
    HomogeneousLocalization.Away (reesComponent I) (reesGenerator I b) →+* ↥Γ(W, V) :=
  ((reesChartSectionsIso I b).hom ≫ h.appLE (chartInclusion I b ''ᵁ ⊤) V hV).hom

theorem chart_sections_hom_apply {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ blowup I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (chartInclusion I b ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I b)) :
    chartSectionsHom I h b V hV z =
      (h.appLE (chartInclusion I b ''ᵁ ⊤) V hV).hom ((reesChartSectionsIso I b).hom.hom z) :=
  rfl

theorem chart_sections_hom_ring_elem {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ blowup I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (chartInclusion I b ''ᵁ ⊤)) (r : R) :
    chartSectionsHom I h b V hV (polynomialMap I b r) =
      specSectionsHom (h ≫ ReesBlowup.structureMap3 I) V r := by
  have key : CommRingCat.ofHom (polynomialMap I b) ≫ ((reesChartSectionsIso I b).hom ≫
        h.appLE (chartInclusion I b ''ᵁ ⊤) V hV)
      = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (h ≫ ReesBlowup.structureMap3 I).appLE ⊤ V
          (le_top.trans (Scheme.Hom.preimage_top (h ≫ ReesBlowup.structureMap3 I)).ge) := by
    rw [← Category.assoc, rees_chart_map_comp_sections_iso, Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ : CommRingCat.of R ⟶ Γ(W, V) => φ.hom r) key

theorem comap_ideal_eq_span_generator {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ blowup I) (a : ↥I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ h ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤)) :
    ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)).ideal V =
      Ideal.span
        {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)} := by
  have hfac : specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens)
      = RingHom.comp (chartSectionsHom I h a (V : W.Opens) hV) (polynomialMap I a) := by
    ext r
    exact (chart_sections_hom_ring_elem I h a (V : W.Opens) hV r).symm
  have h2 : Ideal.map (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens)) I
      = Ideal.span
          {chartSectionsHom I h a (V : W.Opens) hV (polynomialMap I a (a : R))} := by
    rw [hfac, ← Ideal.map_map, map_chart_ring_map_eq_span I a, Ideal.map_span, Set.image_singleton]
  rw [spec_ideal_comap_ideal I (h ≫ ReesBlowup.structureMap3 I) V, h2,
    chart_sections_hom_ring_elem I h a (V : W.Opens) hV (a : R)]

private theorem mem_nonZeroDivisors_of_span_eq {B : Type u} [CommRing B] {s t : B}
    (hs : s ∈ nonZeroDivisors B)
    (hst : Ideal.span ({s} : Set B) = Ideal.span ({t} : Set B)) :
    t ∈ nonZeroDivisors B := by
  obtain ⟨hs1, hSqrtLe4⟩ := mem_nonZeroDivisors_iff.mp hs
  have h1 : t ∈ Ideal.span ({s} : Set B) := by
    rw [hst]; exact Ideal.mem_span_singleton_self t
  have h2 : s ∈ Ideal.span ({t} : Set B) := by
    rw [← hst]; exact Ideal.mem_span_singleton_self s
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨v, hWitness⟩ := Ideal.mem_span_singleton'.mp h2
  have h3 : v * (u * s) = s := by rw [hu, hWitness]
  have hss : s * (1 - v * u) = 0 := by linear_combination -h3
  have h4 : (1 : B) - v * u = 0 := hs1 _ hss
  have hvu : v * u = 1 := by linear_combination -h4
  have key : ∀ y : B, t * y = 0 → y = 0 := by
    intro y hy
    have h5 : s * (u * y) = 0 := by linear_combination hy + y * hu
    have h6 : u * y = 0 := hs1 _ h5
    linear_combination v * h6 - y * hvu
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun y hy => key y (by rw [mul_comm]; exact hy)⟩

private theorem map_spec_sections_restrict {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) {V V' : W.Opens} (hV : V' ≤ V) :
    Ideal.map (specSectionsHom g V') I
      = Ideal.map (W.presheaf.map (homOfLE hV).op).hom (Ideal.map (specSectionsHom g V) I) := by
  have e : (W.presheaf.map (homOfLE hV).op).hom.comp (specSectionsHom g V) = specSectionsHom g V' :=
    RingHom.ext fun x => (spec_sections_hom_restrict g hV x).symm
  rw [Ideal.map_map, e]

private theorem exists_chart_containing2 {R : Type u} [CommRing R] (I : Ideal R)
    (p : ↥(blowup I)) :
    ∃ c : ↥I, p ∈ (chartInclusion I c).opensRange := by
  have hcov : (⨆ c : ↥I, (chartInclusion I c).opensRange) = ⊤ := by
    simp only [chart_inclusion_opens_range]
    exact iSup_generator_basic_opens_eq_top I
  have hp : p ∈ (⨆ c : ↥I, (chartInclusion I c).opensRange) := by
    rw [hcov]; trivial
  simpa using hp

private theorem restrict_basicOpen_nonZeroDivisor {W : Scheme.{u}} {U : W.Opens}
    (hU : IsAffineOpen U) (r : ↥Γ(W, U)) {s : ↥Γ(W, U)} (hs : s ∈ nonZeroDivisors ↥Γ(W, U))
    (hle : W.basicOpen r ≤ U) :
    (W.presheaf.map (homOfLE hle).op).hom s ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) := by
  have := hU.isLocalization_basicOpen r
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r)
    ↥Γ(W, W.basicOpen r) hs

private theorem localization_elem_eq_chart_ratio {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    HomogeneousLocalization.Away.isLocalizationElem
        (rees_generator_mem_component_one I c) (rees_generator_mem_component_one I a)
      = chartRatio2 I c a := by
  apply HomogeneousLocalization.val_injective
  rw [chart_ratio_def]
  simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.val_mk, pow_one]

private theorem chart_preimage_basicOpen {R : Type u} [CommRing R] (I : Ideal R)
    (c : ↥I) (z : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I c)) :
    chartInclusion I c ⁻¹ᵁ
        ((blowup I).basicOpen ((reesChartSectionsIso I c).hom.hom z))
      = PrimeSpectrum.basicOpen z := by
  have e : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I c)))).Opens)
      ≤ chartInclusion I c ⁻¹ᵁ (chartInclusion I c ''ᵁ ⊤) := by
    intro x _
    exact ⟨x, trivial, rfl⟩
  have happ : (chartInclusion I c).appLE (chartInclusion I c ''ᵁ ⊤) ⊤ e
      = ((chartInclusion I c).appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom]
    rfl
  have hiso : (((chartInclusion I c).appIso ⊤).hom).hom ((reesChartSectionsIso I c).hom.hom z)
      = (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I c)))).inv.hom z := by
    rw [rees_chart_sections_iso_hom_apply]
    exact congrArg
      (fun φ : Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I c))), ⊤) ⟶
          Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I c))), ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I c)))).inv.hom z))
      ((chartInclusion I c).appIso ⊤).inv_hom_id
  have h2 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I c)))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I c)))).inv.hom z)
      = PrimeSpectrum.basicOpen z :=
    basicOpen_eq_of_affine
      (R := CommRingCat.of (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I c))) z
  have h1 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I c)))).basicOpen
        (((chartInclusion I c).appLE (chartInclusion I c ''ᵁ ⊤) ⊤ e).hom
          ((reesChartSectionsIso I c).hom.hom z))
      = ⊤ ⊓ chartInclusion I c ⁻¹ᵁ
          ((blowup I).basicOpen ((reesChartSectionsIso I c).hom.hom z)) :=
    Scheme.basicOpen_appLE (chartInclusion I c) ⊤ (chartInclusion I c ''ᵁ ⊤) e
      ((reesChartSectionsIso I c).hom.hom z)
  rw [happ, hiso, h2, top_inf_eq] at h1
  exact h1.symm

private theorem basicOpen_chart_ratio_le_range {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    (blowup I).basicOpen ((reesChartSectionsIso I c).hom.hom (chartRatio2 I c a))
      ≤ (chartInclusion I a).opensRange := by
  have hpre : chartInclusion I c ⁻¹ᵁ (chartInclusion I a).opensRange
      = PrimeSpectrum.basicOpen (chartRatio2 I c a) := by
    rw [chart_inclusion_opens_range, chart_inclusion_def, ← localization_elem_eq_chart_ratio I c a]
    exact Proj.awayι_preimage_basicOpen (reesComponent I) (rees_generator_mem_component_one I c) Nat.one_pos
      (rees_generator_mem_component_one I a) Nat.one_pos
  intro p hp
  have hsub : (blowup I).basicOpen ((reesChartSectionsIso I c).hom.hom (chartRatio2 I c a))
      ≤ chartInclusion I c ''ᵁ ⊤ := Scheme.basicOpen_le _ _
  obtain ⟨q, -, hq⟩ := hsub hp
  rw [← hq] at hp
  have hTwoLe7 : q ∈ chartInclusion I c ⁻¹ᵁ
      ((blowup I).basicOpen ((reesChartSectionsIso I c).hom.hom (chartRatio2 I c a))) := hp
  rw [chart_preimage_basicOpen, ← hpre] at hTwoLe7
  rw [← hq]
  exact hTwoLe7

private theorem basicOpen_chart_sections_hom {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ blowup I) (c : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (chartInclusion I c ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I c)) :
    W.basicOpen (chartSectionsHom I h c V hV z)
      = V ⊓ h ⁻¹ᵁ ((blowup I).basicOpen ((reesChartSectionsIso I c).hom.hom z)) := by
  rw [chart_sections_hom_apply]
  exact Scheme.basicOpen_appLE h V (chartInclusion I c ''ᵁ ⊤) hV
    ((reesChartSectionsIso I c).hom.hom z)

private theorem base_mem_range_of_ratio_basicOpen {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ blowup I) (c a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (chartInclusion I c ''ᵁ ⊤)) {w : ↥W}
    (hw : w ∈ W.basicOpen (chartSectionsHom I h c V hV (chartRatio2 I c a))) :
    h.base w ∈ (chartInclusion I a).opensRange := by
  rw [basicOpen_chart_sections_hom I h c V hV (chartRatio2 I c a)] at hw
  have hWeightAux4 : h.base w ∈
      (blowup I).basicOpen ((reesChartSectionsIso I c).hom.hom (chartRatio2 I c a)) := hw.2
  exact basicOpen_chart_ratio_le_range I c a hWeightAux4

theorem base_mem_chart_range_of_principal {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ blowup I)
    (hCartier2 : isEffectiveCartierIdeal ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)))
    (w : ↥W) (a : ↥I)
    (hex : ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
      ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)).ideal V =
        Ideal.span
          {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)}) :
    h.base w ∈ (chartInclusion I a).opensRange := by
  obtain ⟨V, hwV, hSpanIff⟩ := hex
  obtain ⟨c, hc⟩ := exists_chart_containing2 I (h.base w)
  obtain ⟨affineOpen, g, hMemOpen4, hNonZeroDiv, hRepresentation9⟩ := hCartier2 w
  have hwMemOpen : w ∈ ((V : W.Opens) ⊓ h ⁻¹ᵁ (chartInclusion I c ''ᵁ ⊤) : W.Opens) := by
    refine ⟨hwV, ?_⟩
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hc
  obtain ⟨r, hRLe10, hwr⟩ := affineOpen.2.exists_basicOpen_le
    (⟨w, hwMemOpen⟩ : ↥((V : W.Opens) ⊓ h ⁻¹ᵁ (chartInclusion I c ''ᵁ ⊤) : W.Opens)) hMemOpen4
  have hBasicRAffine : IsAffineOpen (W.basicOpen r) := affineOpen.2.basicOpen r
  have hVAux5 : W.basicOpen r ≤ (V : W.Opens) := le_trans hRLe10 inf_le_left
  have hVc : W.basicOpen r ≤ h ⁻¹ᵁ (chartInclusion I c ''ᵁ ⊤) := le_trans hRLe10 inf_le_right
  have hVU : W.basicOpen r ≤ (affineOpen : W.Opens) := W.basicOpen_le r
  have hB9 : Ideal.map (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen r)) I
      = Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen r) (c : R)} := by
    have e1 := spec_ideal_comap_ideal I (h ≫ ReesBlowup.structureMap3 I)
      (⟨W.basicOpen r, hBasicRAffine⟩ : W.affineOpens)
    have e2 := comap_ideal_eq_span_generator I h c
      (⟨W.basicOpen r, hBasicRAffine⟩ : W.affineOpens) hVc
    exact e1.symm.trans e2
  have hMulBound4 : Ideal.map (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen r)) I
      = Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen r) (a : R)} := by
    have e1 : Ideal.map (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens)) I
        = Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)} :=
      (spec_ideal_comap_ideal I (h ≫ ReesBlowup.structureMap3 I) V).symm.trans hSpanIff
    rw [map_spec_sections_restrict I (h ≫ ReesBlowup.structureMap3 I) hVAux5, e1, Ideal.map_span,
      Set.image_singleton, ← spec_sections_hom_restrict (h ≫ ReesBlowup.structureMap3 I) hVAux5 (a : R)]
  have hPartition3 : Ideal.map (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen r)) I
      = Ideal.span {(W.presheaf.map (homOfLE hVU).op).hom g} := by
    have e1 : Ideal.map (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (affineOpen : W.Opens)) I
        = Ideal.span {g} :=
      (spec_ideal_comap_ideal I (h ≫ ReesBlowup.structureMap3 I) affineOpen).symm.trans hRepresentation9
    rw [map_spec_sections_restrict I (h ≫ ReesBlowup.structureMap3 I) hVU, e1, Ideal.map_span,
      Set.image_singleton]
  have hSectionC : specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen r) (c : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) :=
    mem_nonZeroDivisors_of_span_eq (restrict_basicOpen_nonZeroDivisor affineOpen.2 r hNonZeroDiv hVU)
      (hPartition3.symm.trans hB9)
  have hAux : specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen r) (a : R)
      = chartSectionsHom I h c (W.basicOpen r) hVc (chartRatio2 I c a) *
        specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen r) (c : R) := by
    rw [← chart_sections_hom_ring_elem I h c (W.basicOpen r) hVc (a : R),
      ← chart_sections_hom_ring_elem I h c (W.basicOpen r) hVc (c : R), ← map_mul,
      chart_ring_map_eq_ratio_mul I c a]
  have hMem37 : specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen r) (c : R)
      ∈ Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen r) (a : R)} := by
    rw [← hMulBound4]
    exact Ideal.mem_map_of_mem _ c.2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hMem37
  have hnz := mem_nonZeroDivisors_iff.mp hSectionC
  have h1 : specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen r) (c : R) *
      (1 - d * chartSectionsHom I h c (W.basicOpen r) hVc (chartRatio2 I c a)) = 0 := by
    linear_combination -hd + d * hAux
  have h2 : (1 : ↥Γ(W, W.basicOpen r)) -
      d * chartSectionsHom I h c (W.basicOpen r) hVc (chartRatio2 I c a) = 0 := hnz.1 _ h1
  have hunit : IsUnit (chartSectionsHom I h c (W.basicOpen r) hVc (chartRatio2 I c a)) :=
    ⟨⟨chartSectionsHom I h c (W.basicOpen r) hVc (chartRatio2 I c a), d,
      by linear_combination -h2, by linear_combination -h2⟩, rfl⟩
  have hmem : w ∈ W.basicOpen (chartSectionsHom I h c (W.basicOpen r) hVc (chartRatio2 I c a)) := by
    rw [W.basicOpen_of_isUnit hunit]
    exact hwr
  exact base_mem_range_of_ratio_basicOpen I h c a (W.basicOpen r) hVc hmem

private theorem mem_chart_preimage_iff_principal {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ blowup I)
    (hCartier2 : isEffectiveCartierIdeal ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)))
    (a : ↥I) (w : ↥W) :
    w ∈ h ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤) ↔
      ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
        ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)).ideal V =
          Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)} := by
  constructor
  · intro hw
    have hw' : w ∈ ((h ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤) : W.Opens) : Set ↥W) := hw
    obtain ⟨v, hWitness, hwV, hVLeRange⟩ :=
      (W.isBasis_affineOpens).exists_subset_of_mem_open hw'
        (TopologicalSpace.Opens.isOpen (h ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤)))
    obtain ⟨V, hNotSupp, rfl⟩ := hWitness
    have hle : ((⟨V, hNotSupp⟩ : W.affineOpens) : W.Opens)
        ≤ h ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤) := SetLike.coe_subset_coe.mp hVLeRange
    exact ⟨⟨V, hNotSupp⟩, hwV, comap_ideal_eq_span_generator I h a ⟨V, hNotSupp⟩ hle⟩
  · intro hex
    have hmem := base_mem_chart_range_of_principal I h hCartier2 w a hex
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hmem

theorem chart_preimage_eq_of_comp_eq {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ blowup I)
    (he : h₁ ≫ ReesBlowup.structureMap3 I = h₂ ≫ ReesBlowup.structureMap3 I)
    (hCartier2 : isEffectiveCartierIdeal ((specIdealSheaf I).comap (h₁ ≫ ReesBlowup.structureMap3 I)))
    (a : ↥I) :
    h₁ ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤) = h₂ ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤) := by
  have hIdealProperty : isEffectiveCartierIdeal ((specIdealSheaf I).comap (h₂ ≫ ReesBlowup.structureMap3 I)) := by
    rw [← he]
    exact hCartier2
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro w
  have e1 := mem_chart_preimage_iff_principal I h₁ hCartier2 a w
  have e2 := mem_chart_preimage_iff_principal I h₂ hIdealProperty a w
  rw [he] at e1
  exact e1.trans e2.symm

theorem exists_chart_affine_nonZeroDivisor {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ blowup I)
    (hCartier2 : isEffectiveCartierIdeal ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)))
    (w : ↥W) :
    ∃ (a : ↥I) (V : W.affineOpens), w ∈ (V : W.Opens) ∧
      (V : W.Opens) ≤ h ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤) ∧
      specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R) ∈
        nonZeroDivisors ↥Γ(W, (V : W.Opens)) := by
  obtain ⟨a, ha⟩ := exists_chart_containing2 I (h.base w)
  have hwMemPreimage : w ∈ h ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤) := by
    have h1 := ha
    rw [← Scheme.Hom.image_top_eq_opensRange (chartInclusion I a)] at h1
    exact h1
  obtain ⟨U, c, hMemOpen4, hSectionC, hIdealEq⟩ := hCartier2 w
  have hAffine2 : IsAffineOpen (U : W.Opens) := U.2
  obtain ⟨t, hLe2, hwt⟩ :=
    hAffine2.exists_basicOpen_le (V := h ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤)) ⟨w, hwMemPreimage⟩ hMemOpen4
  have hLocalBound11 : w ∈ W.basicOpen t := hwt
  have : IsLocalization.Away t ↥Γ(W, W.basicOpen t) := hAffine2.isLocalization_basicOpen t
  have hres : specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen t)
      = RingHom.comp (algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)))
          (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (U : W.Opens)) := by
    ext r
    exact spec_sections_hom_restrict (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen_le t) r
  have hMapEq45 : Ideal.map (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (U : W.Opens)) I
      = Ideal.span {c} := by
    rw [← spec_ideal_comap_ideal I (h ≫ ReesBlowup.structureMap3 I) U]
    exact hIdealEq
  have hIdealMap : Ideal.map (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen t)) I
      = Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c} := by
    rw [hres, ← Ideal.map_map, hMapEq45, Ideal.map_span, Set.image_singleton]
  have e1 : ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)).ideal
        ⟨W.basicOpen t, hAffine2.basicOpen t⟩
      = Ideal.map (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen t)) I :=
    spec_ideal_comap_ideal I (h ≫ ReesBlowup.structureMap3 I) ⟨W.basicOpen t, hAffine2.basicOpen t⟩
  have e2 : ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)).ideal
        ⟨W.basicOpen t, hAffine2.basicOpen t⟩
      = Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen t) (a : R)} :=
    comap_ideal_eq_span_generator I h a ⟨W.basicOpen t, hAffine2.basicOpen t⟩ hLe2
  have hSpan : Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c}
      = Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen t) (a : R)} :=
    hIdealMap.symm.trans (e1.symm.trans e2)
  have hMembership2 : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen t) (a : R)} := by
    rw [← hSpan]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hMembership2
  have hRestrictC : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers t)
      ↥Γ(W, W.basicOpen t) hSectionC
  have hMulSectionA : d * specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen t) (a : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) := by
    rw [hd]
    exact hRestrictC
  exact ⟨a, ⟨W.basicOpen t, hAffine2.basicOpen t⟩, hLocalBound11, hLe2,
    (mul_mem_nonZeroDivisors.mp hMulSectionA).2⟩

private theorem chart_sections_mul_pow_eq {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ blowup I) (a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) (n : ℕ) (r : R)
    (hnr : z * polynomialMap I a (a : R) ^ n = polynomialMap I a r) :
    chartSectionsHom I h a V hV z * specSectionsHom (h ≫ ReesBlowup.structureMap3 I) V (a : R) ^ n
      = specSectionsHom (h ≫ ReesBlowup.structureMap3 I) V r := by
  have hPowBound8 : chartSectionsHom I h a V hV (polynomialMap I a (a : R) ^ n)
      = chartSectionsHom I h a V hV (polynomialMap I a (a : R)) ^ n :=
    map_pow (chartSectionsHom I h a V hV) (polynomialMap I a (a : R)) n
  have h0 : chartSectionsHom I h a V hV (z * polynomialMap I a (a : R) ^ n)
      = chartSectionsHom I h a V hV (polynomialMap I a r) := by rw [hnr]
  rw [map_mul, hPowBound8, chart_sections_hom_ring_elem, chart_sections_hom_ring_elem] at h0
  exact h0

private def affineOpenCoverOf {W : Scheme.{u}} (affineNbhd : ↥W → W.Opens)
    (hAffineBasic2 : ∀ w : ↥W, IsAffineOpen (affineNbhd w)) (hmem : ∀ w : ↥W, w ∈ affineNbhd w) : W.OpenCover :=
  Scheme.Cover.mkOfCovers ↥W (fun w => Spec Γ(W, affineNbhd w)) (fun w => (hAffineBasic2 w).fromSpec)
    (fun x => by
      have hx : x ∈ Set.range ((hAffineBasic2 x).fromSpec).base := by
        rw [(hAffineBasic2 x).range_fromSpec]
        exact hmem x
      obtain ⟨y, hy⟩ := hx
      exact ⟨x, y, hy⟩)
    (fun w => inferInstance)

private theorem fromSpec_comp_eq_of_nonZeroDivisor {R : Type u} [CommRing R] {I : Ideal R}
    {W : Scheme.{u}} (h₁ h₂ : W ⟶ blowup I)
    (he : h₁ ≫ ReesBlowup.structureMap3 I = h₂ ≫ ReesBlowup.structureMap3 I)
    (hCartier2 : isEffectiveCartierIdeal ((specIdealSheaf I).comap (h₁ ≫ ReesBlowup.structureMap3 I)))
    (a : ↥I) (V : W.Opens) (hAffineBasic2 : IsAffineOpen V)
    (hle : V ≤ h₁ ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤))
    (hnzd : specSectionsHom (h₁ ≫ ReesBlowup.structureMap3 I) V (a : R) ∈
      nonZeroDivisors ↥Γ(W, V)) :
    hAffineBasic2.fromSpec ≫ h₁ = hAffineBasic2.fromSpec ≫ h₂ := by
  have hle₂ : V ≤ h₂ ⁻¹ᵁ (chartInclusion I a ''ᵁ ⊤) := by
    rw [← chart_preimage_eq_of_comp_eq h₁ h₂ he hCartier2 a]
    exact hle
  have hChartImageAffine : IsAffineOpen (chartInclusion I a ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion (chartInclusion I a)
  have hcp : chartSectionsHom I h₁ a V hle = chartSectionsHom I h₂ a V hle₂ := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, r, hnr⟩ := exists_pow_mul_eq_rees_chart I a z
    have k1_2 := chart_sections_mul_pow_eq I h₁ a V hle z n r hnr
    have k2 := chart_sections_mul_pow_eq I h₂ a V hle₂ z n r hnr
    rw [← he] at k2
    exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem hnzd n)).mp (k1_2.trans k2.symm)
  have hCompatEq : (reesChartSectionsIso I a).hom ≫ h₁.appLE (chartInclusion I a ''ᵁ ⊤) V hle
      = (reesChartSectionsIso I a).hom ≫ h₂.appLE (chartInclusion I a ''ᵁ ⊤) V hle₂ :=
    CommRingCat.hom_ext hcp
  have happ : h₁.appLE (chartInclusion I a ''ᵁ ⊤) V hle
      = h₂.appLE (chartInclusion I a ''ᵁ ⊤) V hle₂ := by
    calc h₁.appLE (chartInclusion I a ''ᵁ ⊤) V hle
        = (reesChartSectionsIso I a).inv ≫ (reesChartSectionsIso I a).hom ≫
            h₁.appLE (chartInclusion I a ''ᵁ ⊤) V hle := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (reesChartSectionsIso I a).inv ≫ (reesChartSectionsIso I a).hom ≫
            h₂.appLE (chartInclusion I a ''ᵁ ⊤) V hle₂ := by rw [hCompatEq]
      _ = h₂.appLE (chartInclusion I a ''ᵁ ⊤) V hle₂ := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have E₁ := IsAffineOpen.SpecMap_appLE_fromSpec h₁ hChartImageAffine hAffineBasic2 hle
  have E₂ := IsAffineOpen.SpecMap_appLE_fromSpec h₂ hChartImageAffine hAffineBasic2 hle₂
  rw [← E₁, ← E₂, happ]

theorem blowup_hom_ext_of_invertible {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ blowup I)
    (he : h₁ ≫ ReesBlowup.structureMap3 I = h₂ ≫ ReesBlowup.structureMap3 I)
    (hCartier2 : isEffectiveCartierIdeal ((specIdealSheaf I).comap (h₁ ≫ ReesBlowup.structureMap3 I))) :
    h₁ = h₂ := by
  classical
  choose localCenter affineNbhd hmem hle hnzd using exists_chart_affine_nonZeroDivisor I h₁ hCartier2
  refine (affineOpenCoverOf (fun w => (affineNbhd w : W.Opens)) (fun w => (affineNbhd w).2) hmem).hom_ext
    h₁ h₂ fun w => ?_
  exact fromSpec_comp_eq_of_nonZeroDivisor h₁ h₂ he hCartier2 (localCenter w) ((affineNbhd w : W.Opens)) (affineNbhd w).2
    (hle w) (hnzd w)

end SchemeGeometry
