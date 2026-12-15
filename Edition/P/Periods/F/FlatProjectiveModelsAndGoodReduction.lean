/- Reading edition
Constructs a proper flat model from affine charts and uses homogenization and local
radicality to prove reducedness of the special fibre and deduce good reduction under the
stated law.
-/

import P.ExplicitBounds.A.AdditionRelationsAndLocalConeFractions
import P.Periods.G.GroupLawsAndSmoothnessOfProperModels
import P.Periods.P.ProjectiveChartsFromHomogeneousIdeals

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaAlgebraization
namespace Reduction24

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {ι : Type} {c : importedCharts A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

section
variable {S R : Type} [CommRing S] [CommRing R]

noncomputable def homogenize15 (k : ι) (n : ℕ) (p : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X k ^ (n - d) * homogeneousComponent d p

private theorem homogenize_isHomogeneous6 (k : ι) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.totalDegree < n) :
    (homogenize15 k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h₁ := (isHomogeneous_X_pow (R := S) k (n - d)).mul (homogeneousComponent_isHomogeneous d p)
  rwa [Nat.sub_add_cancel (by omega)] at h₁

private theorem eval2_homogenize_on_eq_of_one (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 1) (n : ℕ)
    (p : MvPolynomial ι S) :
    eval₂ e x (homogenize15 k n p) = eval₂ e x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [homogenize15, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, hx, one_pow, one_mul]

private theorem eval2_homogenize_on_eq_zero_of_zero (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 0) {n : ℕ}
    {p : MvPolynomial ι S}
    (h : p.totalDegree < n) : eval₂ e x (homogenize15 k n p) = 0 := by
  rw [homogenize15, eval₂_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_pow (by omega), zero_mul]

private theorem eval2_smul_of_isHomogeneous (e : S →+* R) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.IsHomogeneous n) (a : R)
    (x : ι → R) : eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of S)) {U : Y.Opens}

private theorem fraction_value_eq_section_value {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    evalSection P U s = sectionValueHom h s :=
  sectionValue_eq_hom h s

noncomputable def globalSectionsMap (U : Y.Opens) : S →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ U le_top).hom

private theorem from_spec_comp_eq_spec_constants (hU : IsAffineOpen U) :
    hU.fromSpec ≫ g = specMap4 (globalSectionsMap g U) := by
  rw [← (isAffineOpen_top _).SpecMap_appLE_fromSpec g hU le_top, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

private theorem fraction_value_constants {P : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U) {e : S →+* R}
    (he : P ≫ g = specMap4 e) (a : S) :
    evalSection P U (globalSectionsMap g U a) = e a :=
  (section_value_pullback2 hP g (U := ⊤) le_top _).trans (he ▸ section_value_spec_map3 e a)

private theorem is_unit_germ_of_constant {y : Y} (hy : y ∈ U) {a : S} (ha : a ∉ (g y).asIdeal) :
    IsUnit (Y.presheaf.germ U y hy (globalSectionsMap g U a)) := by
  rw [← Scheme.mem_basicOpen]
  refine (Scheme.basicOpen_appLE g U ⊤ le_top ((Scheme.ΓSpecIso (.of S)).inv a)).ge ?_
  rw [basicOpen_eq_of_affine]
  exact ⟨hy, ha⟩

private theorem is_reduced_affine_quotient_pullback (σ : S →+* R) (I : Ideal S) (h : (I.map σ).IsRadical) :
    IsReduced (pullback (specMap4 σ) (specMap4 (Ideal.Quotient.mk I))) := by
  let := σ.toAlgebra
  have : _root_.IsReduced (R ⧸ I.map (algebraMap S R)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 h
  have : _root_.IsReduced (R ⊗[S] (S ⧸ I)) :=
    isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.injective
  exact isReduced_of_isOpenImmersion (pullbackSpecIso S R (S ⧸ I)).hom

private theorem is_reduced_pullback_of_local_radical (I : Ideal S)
    (h : ∀ y : Y, ∃ U, y ∈ U ∧ IsAffineOpen U ∧ (I.map (globalSectionsMap g U)).IsRadical) :
    IsReduced (pullback g (specMap4 (Ideal.Quotient.mk I))) := by
  choose U hy hU h using h
  let 𝒰 : Y.OpenCover :=
    Scheme.Cover.mkOfCovers Y (fun y => Spec Γ(Y, U y)) (fun y => (hU y).fromSpec) fun y =>
    ⟨y, show y ∈ Set.range (hU y).fromSpec from (hU y).range_fromSpec ▸ hy y⟩
  refine (IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeft 𝒰 g _)).2 fun y => ?_
  change IsReduced (pullback ((hU y).fromSpec ≫ g) _)
  rw [from_spec_comp_eq_spec_constants]
  exact is_reduced_affine_quotient_pullback _ I (h y)

end

theorem IsProperFlatModel.toSchemeHom_comp_hom (h : IsProperFlatModel c G j) {F : Type} [Field F] {i : K →+* F}
    (P : Points4 A i) :
    (P.toSchemeHom ≫ j) ≫ G.hom = specMap4 (i.comp O.subtype) := by
  rw [Category.assoc, h.generic2.w, ← Category.assoc,
    show P.toSchemeHom ≫ A.X.hom = specMap4 i from Over.w P.toOverHom,
    ← Spec.map_comp]
  rfl

theorem IsProperFlatModel.aeval_homogenize_relation_eq_zero (h : IsProperFlatModel c G j) {U : G.left.Opens} {k : ι}
    {φ : MvPolynomial ι O →+* Γ(G.left, U)} (hφ : ∀ (F : Type) [Field F] (i : K →+* F)
      (P : Points4 A i) x,
      c.HasChartCoordinates P.toSchemeHom x → x k = 1 → ∀ p,
        evalSection (P.toSchemeHom ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p)
    {p q : MvPolynomial ι O} {π : O} {m n : ℕ} (hm : m ≠ 0) (hp : p.totalDegree < n)
      (hq : q.totalDegree < n * m)
    (e : φ p ^ m = globalSectionsMap G.hom U π * φ q) (P : GeometricPoints2 A) (y : ι →
      AlgebraicClosureRat) (hy : c.HasChartCoordinates P.toSchemeHom y) :
    aeval y (map O.subtype (homogenize15 k n p ^ m - C π * homogenize15 k (n * m) q)) = 0 := by
  rw [aeval_def, eval₂_map]
  by_cases hk : y k = 0
  · rw [eval₂_sub, eval₂_pow, eval₂_mul, eval2_homogenize_on_eq_zero_of_zero _ hk hp,
      eval2_homogenize_on_eq_zero_of_zero _ hk hq,
      zero_pow hm, mul_zero, sub_zero]
  obtain ⟨l, hl, hu, hy⟩ := hy
  have hx : c.HasChartCoordinates P.toSchemeHom fun i => (y k)⁻¹ * y i :=
    ⟨l, hl, (inv_ne_zero hk).isUnit.mul hu, fun i => by rw [mul_assoc, ← hy]⟩
  have h₁ := hφ _ _ P _ hx (inv_mul_cancel₀ hk)
  have hP : ⊤ ≤ (P.toSchemeHom ≫ j) ⁻¹ᵁ U := by
    by_contra hP
    have := h₁ 1
    rw [evalSection, dite_eq_right hP, eval₂_one] at this
    exact zero_ne_one this
  have h₂ := congrArg (sectionValueHom hP) e
  rw [map_pow, map_mul, ← fraction_value_eq_section_value, ← fraction_value_eq_section_value, ← fraction_value_eq_section_value, h₁, h₁,
    fraction_value_constants _ hP (h.toSchemeHom_comp_hom P)] at h₂
  have h₃ := eval2_smul_of_isHomogeneous ((algebraMap K AlgebraicClosureRat).comp O.subtype)
    (((homogenize_isHomogeneous6 k hp).pow m).sub ((homogenize_isHomogeneous6 k hq).C_mul π))
      (y k)⁻¹ y
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval2_homogenize_on_eq_of_one _ (by
    exact inv_mul_cancel₀ hk),
    eval2_homogenize_on_eq_of_one _ (by exact inv_mul_cancel₀ hk), h₂, sub_self] at h₃
  exact (mul_eq_zero.1 h₃.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

theorem IsProperFlatModel.is_reduced_special_fiber [IsDiscreteValuationRing O] (h : IsProperFlatModel c G j)
    {π : O.toSubring}
    (hπ : Irreducible π) (law : ChartIntegralAtPrime c O.toSubring π) :
    IsReduced (pullback G.hom (specMap4 (IsLocalRing.residue O))) := by
  refine is_reduced_pullback_of_local_radical G.hom (IsLocalRing.maximalIdeal O) fun y₀ => ?_
  obtain ⟨U, k, φ, hy₀, hU, hφ, hk, hChart⟩ := h.toImportedCharts y₀
  refine ⟨U, hy₀, hU, ?_⟩
  have hπ' : Irreducible (M := O) π := hπ
  rw [hπ'.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  rintro s ⟨m, hm⟩
  obtain rfl | hm₀ := eq_or_ne m 0
  · rw [pow_zero, ← Ideal.eq_top_iff_one] at hm
    exact hm ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hm
  obtain ⟨p, rfl⟩ := hφ s
  obtain ⟨q, rfl⟩ := hφ t
  refine hU.mem_ideal_iff.2 fun y hy => ?_
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  by_cases hj : y ∈ Set.range j
  · obtain ⟨x, rfl⟩ := hj
    refine (is_unit_germ_of_constant G.hom hy ?_).dvd
    rw [← Scheme.Hom.comp_apply, h.generic2.w, Scheme.Hom.comp_apply]
    exact fun hx => (A.X.hom x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (IsUnit.mk0 (π : K) fun h₀ => hπ.ne_zero (Subtype.ext h₀)))
  have := h.flat
  have := h.proper
  obtain ⟨F, _, _, _, _, R, _, e, η, hR, -, hη⟩ := exists_dominant_point_outside h.generic2 hj
  let P : Points4 A (algebraMap K F) := Additive.ofMul η
  let ψ : Γ(G.left, U) →+* R := (G.left.presheaf.germ U y hy ≫ e.hom).hom
  have hP : P.toSchemeHom ≫ j = specMap4 (R.subtype.comp ψ) ≫ hU.fromSpec := by
    refine hη.symm.trans ?_
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  obtain ⟨h₁, h₂⟩ :
    ⊤ ≤ (P.toSchemeHom ≫ j) ⁻¹ᵁ U ∧ ∀ s, evalSection (P.toSchemeHom ≫ j) U s = R.subtype.comp ψ s :=
    hP ▸ eval_section_from_spec hU (R.subtype.comp ψ)
  have h₃ : ⊤ ≤ P.toSchemeHom ⁻¹ᵁ c.domain k := hk ▸ h₁
  obtain ⟨x, h₄, hx⟩ : ∃ x, x k = 1 ∧ c.HasChartCoordinates P.toSchemeHom x := by
    have h₄ : evalSection P.toSchemeHom (c.domain k) (c.ratio k k) = 1 := by
      rw [c.ratio_self2, fraction_value_eq_section_value h₃, map_one]
    exact ⟨fun i => evalSection P.toSchemeHom (c.domain k) (c.ratio k i), h₄, k, h₃, by
      simp only [h₄, isUnit_one],
      fun i => by simp only [h₄, one_mul]⟩
  have h₅ := hChart F _ P _ hx h₄
  have hg : IsProjectiveNormalizer R x 1 := by
    refine ⟨one_ne_zero, fun i => ?_, k, h₄ ▸ one_ne_zero, by simp only [h₄, div_one, one_mem]⟩
    have h₆ := h₅ (X i)
    rw [eval₂_X, h₂] at h₆
    rw [div_one, ← h₆]
    exact (ψ _).2
  have hp : p.totalDegree < p.totalDegree + q.totalDegree + 1 := by omega
  have hq : q.totalDegree < (p.totalDegree + q.totalDegree + 1) * m :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm₀))
  have hr := (law F R hR).reduced _ _ _ m (homogenize_isHomogeneous6 k hp)
    (homogenize_isHomogeneous6 k hq)
    (h.aeval_homogenize_relation_eq_zero hChart hm₀ hp hq ht) P _ hx hg
  have h₇ := (h₂ _).symm.trans (fraction_value_constants G.hom h₁ (h.toSchemeHom_comp_hom P) π)
  have h₈ := (eval2_homogenize_on_eq_of_one _ h₄ (p.totalDegree + q.totalDegree + 1) p).trans
    ((h₅ p).symm.trans (h₂ _))
  have h₉ : algebraMap K F π ≠ 0 := (map_ne_zero _).2 fun h₀ => hπ.ne_zero (Subtype.ext h₀)
  have hd : ψ (globalSectionsMap G.hom U π) ∣ ψ (φ p) :=
    ⟨⟨_, hr⟩, Subtype.ext (h₈.symm.trans ((mul_div_cancel₀ _ h₉).symm.trans
      (congrArg₂ (· * ·) h₇.symm rfl)))⟩
  exact (map_dvd_iff e.commRingCatIsoToRingEquiv).1 hd

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaAlgebraization
namespace Reduction24

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

private theorem exists_glue_of_spec_compatible {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k,
    U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l →
      a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans
      (Category.assoc _ _ _))

private theorem isPullback_of_open_cover {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι →
    Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y,
      f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans
      (Category.id_comp _).symm)

section importedCharts
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : importedCharts Y ι)
  (O : ValuationSubring K)

noncomputable def importedCharts.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem importedCharts.specMap_const (k : ι) :
    specMap4 (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

noncomputable def importedCharts.value2 (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem specMap_comp {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    specMap4 (a.comp b) = specMap4 a ≫ specMap4 b := by
  rw [specMap4, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem specMap_injective {S : Type} [CommRing S] {a b : R →+* S}
    (h : specMap4 a = specMap4 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem importedCharts.ringHom_comp_const_eq {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (specMap4 a ≫ (c.affine k).fromSpec) ≫ Y.hom = specMap4 e) :
      a.comp (c.const k) = e :=
  specMap_injective (by rw [specMap_comp, c.specMap_const, ← h, Category.assoc])

private theorem importedCharts.chart_ratios_of_spec_eq {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left,
    c.domain l) →+* R}
    (H : specMap4 a ≫ (c.affine k).fromSpec = specMap4 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, hFactorEq2⟩ := eval_section_from_spec (c.affine k) a
  obtain ⟨hl, hIdentity5⟩ := eval_section_from_spec (c.affine l) b
  refine ⟨?_, c.ringHom_comp_const_eq ?_, fun i => ?_⟩
  · rw [← hFactorEq2, ← maps_into_basicOpen_iff_isUnit hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, specMap_comp, c.specMap_const, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← hFactorEq2, ← hFactorEq2, ← hIdentity5]
    exact this.trans (congrArg (fun P => _ * evalSection P _ _) H)

private theorem importedCharts.chartEvalHom_comp_apply {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.value2 O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem importedCharts.exists_pow_mul_eval_eq_zero {k : ι} {p : MvPolynomial ι O} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (h : c.value2 O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.value2 O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, hIdentity5⟩ := eval_section_from_spec (c.affine l) b
  have hk : ⊤ ≤ (specMap4 b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (maps_into_basicOpen_iff_isUnit hl (c.ratio l k)).2
      ((hIdentity5 _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.chart_ratios_of_spec_eq (spec_sectionValueHom_fromSpec (c.affine k) hk).symm
  have : b (c.value2 O l p) = 0 := by
    rw [c.chartEvalHom_comp_apply, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i =>
      _ from funext h2,
      eval2_smul_of_is_homogeneous hp, ← c.chartEvalHom_comp_apply, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

noncomputable def importedCharts.homogeneousRelationIdeal : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.value2 O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem importedCharts.homogeneous_component_mem_ideal :
    ∀ p ∈ c.homogeneousRelationIdeal O, ∀ n, homogeneousComponent n p ∈ c.homogeneousRelationIdeal O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem importedCharts.value_eq_zero_of_mem_ideal (k : ι) : ∀ p ∈ c.homogeneousRelationIdeal O, c.value2 O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.value2 O k))).2 (fun _ hx => hx.2 k) hp

private theorem importedCharts.exists_scaled_value_eq (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.value2 O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := eval_section_from_spec (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (specMap4 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [specMap4, ← c.specMap_const])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, nonZeroDivisors.coe_ne_zero o, ?_⟩
    rw [eval₂_C, ← map_mul, importedCharts.value2, eval₂Hom_C]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_ne_zero ho ho', ?_⟩
    rw [map_add, map_mul, map_mul, ← hp, ← hq, eval₂_add]
    simp only [importedCharts.value2, eval₂Hom_C, RingHom.comp_apply, MulMemClass.coe_mul, map_mul,
      ValuationSubring.coe_subtype]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, importedCharts.value2, eval₂Hom_X']
    ring

variable {c O} (M : ProjectiveChartModel (c.homogeneousRelationIdeal O)) {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)}
  (hα : ∀ k, (α k).comp (M.chartEval8 k) = c.value2 O k)
include hα

private theorem modelEval_eq_chartEval (k : ι) (p : MvPolynomial ι O) : α k (M.chartEval8 k p) = c.value2 O k p :=
  RingHom.congr_fun (hα k) p

private theorem chart_eval_X2 (k i : ι) : α k (M.chartEval8 k (X i)) = c.ratio k i :=
  (modelEval_eq_chartEval M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem chart_eval_C2 (k : ι) (o : O) : α k (M.chartEval8 k (C o)) = c.const k o :=
  (modelEval_eq_chartEval M hα k _).trans (eval₂Hom_C _ _ _)

private theorem chart_ring_hom_injective [Fintype ι] (k : ι) : Function.Injective (α k) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  obtain ⟨n, p, hp, rfl⟩ := M.hSurj28 k s
  choose N hN using c.exists_pow_mul_eval_eq_zero O hp ((modelEval_eq_chartEval M hα k p).symm.trans hs)
  have := M.pull_zero_eq_one k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_,
    ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ :=
      Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ =>
      Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.value2 O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _,
      mul_assoc, hN,
      mul_zero]⟩)
  rwa [map_mul, map_pow, M.evalSelf, one_pow, one_mul] at this

private theorem chart_flat_over_base [Fintype ι] (k : ι) : Flat (M.chart_iff_is_unit_and_coords_eq k ≫ M.space.hom) := by
  rw [M.chartComp, Flat.SpecMap_iff]
  let := ((M.chartEval8 k).comp C).toAlgebra
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun s ⟨o, ho⟩ => ?_)
  have h1 : c.const k (o : O) * α k s = 0 := by
    rw [← chart_eval_C2 M hα, ← map_mul]
    exact (congrArg (α k) ho).trans (map_zero _)
  have u : IsUnit (c.const k (o : O)) :=
    (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.coe_ne_zero o))).map _
  exact chart_ring_hom_injective M hα k ((u.mul_right_eq_zero.1 h1).trans (map_zero _).symm)

private theorem isPullback_chart [Fintype ι] (k : ι) :
    IsPullback (specMap4 (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.chart_iff_is_unit_and_coords_eq k ≫ M.space.hom) (specMap4 O.subtype) := by
  rw [M.chartComp, ← c.specMap_const]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.chartEval8 k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (chart_eval_C2 M hα k o).symm ▸
          (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.ne_zero ho))).map (c.const k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := c.exists_scaled_value_eq O k s
        exact ⟨(M.chartEval8 k q, ⟨_, o, mem_nonZeroDivisors_of_ne_zero ho, rfl⟩),
          (congrArg _ (chart_eval_C2 M hα k o)).trans (h.trans (modelEval_eq_chartEval M hα k q).symm)⟩
      exists_of_eq := fun h => ⟨1, congrArg _ (chart_ring_hom_injective M hα k h)⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization
    ((M.chartEval8 k).comp C)
    (c.const k) (RingHom.ext fun o => (chart_eval_C2 M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem importedCharts.exists_chart_cover_point (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem exists_chart_lift : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = specMap4 (α k) ≫ M.chart_iff_is_unit_and_coords_eq k := by
  refine exists_glue_of_spec_compatible _ c.exists_chart_cover_point _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.chart_ratios_of_spec_eq (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [chart_eval_C2 M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [chart_eval_X2 M hα] using h2 i
  rwa [specMap_comp, specMap_comp, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k,
    (c.affine k).fromSpec ≫ j = specMap4 (α k) ≫ M.chart_iff_is_unit_and_coords_eq k)
include hj

private theorem preimage_chart_range_eq (k : ι) : j ⁻¹ᵁ (M.chart_iff_is_unit_and_coords_eq k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.exists_chart_cover_point x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.chart_iff_is_unit_and_coords_eq k).opensRange) = PrimeSpectrum.basicOpen
    (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← chart_eval_X2 M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem isPullback_normalization [Fintype ι] :
    IsPullback j Y.hom M.space.hom (specMap4 O.subtype) :=
  isPullback_of_open_cover M.chart_iff_is_unit_and_coords_eq M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((preimage_chart_range_eq M hα hj k).trans (c.affine k).opensRange_fromSpec.symm))
      (isPullback_chart M hα)

end importedCharts

variable {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {ι : Type} {c : importedCharts A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem exists_integral_model_over_valuation [Fintype ι] (c : importedCharts A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), IsProperFlatModel c G j := by
  obtain ⟨M⟩ := ProjectiveChartModel.nonempty_chartModel_of_homogeneous _ (c.homogeneous_component_mem_ideal O)
  choose α hα using fun k => M.lift k _ (c.value2 O k) ((eval₂Hom_X' _ _ _).trans (c.ratio_self2 k))
    (c.value_eq_zero_of_mem_ideal O k)
  obtain ⟨j, hj⟩ := exists_chart_lift M hα
  have hDomainTop : ∀ {F : Type} [Field F] {i : K →+* F} (P : Points4 A i) {k},
    ⊤ ≤ P.toSchemeHom ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, evalSection P.toSchemeHom _ s = a s) ∧
        specMap4 (a.comp (α k)) ≫ M.chart_iff_is_unit_and_coords_eq k = P.toSchemeHom ≫ j ∧
        ∀ p, a (α k (M.chartEval8 k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := spec_sectionValueHom_fromSpec (c.affine k) hk
    refine ⟨sectionValueHom hk, sectionValue_eq_hom hk, ?_, fun p => ?_⟩
    · rw [specMap_comp, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [modelEval_eq_chartEval M hα, c.chartEvalHom_comp_apply,
        c.ringHom_comp_const_eq ((congrArg (· ≫ _) r).trans (Over.w P.toOverHom))]
  have chart_iff_is_unit_and_coords_eq : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.HasChartCoordinates P x → ∀ k,
    x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * evalSection P _ (c.ratio k l) := fun h k hk =>
    have := ProjectiveCoordinateCover.HasProjectiveCoords.chart_iff_is_unit_and_coords_eq ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self2,
      c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, isPullback_normalization M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩,
    fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.chart_iff_is_unit_and_coords_eq M.cover)
      (chart_flat_over_base M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.chart_iff_is_unit_and_coords_eq k ''ᵁ ⊤) :=
      (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.chart_iff_is_unit_and_coords_eq k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := exists_spec_map_factorization _ hU
    have hk : ⊤ ≤ P.toSchemeHom ⁻¹ᵁ c.domain k := by
      rw [← preimage_chart_range_eq M hα hj, ← Scheme.Hom.comp_preimage, ← hQ,
        ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (specMap4 R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := hDomainTop P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← specMap_comp] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.ratio_self2, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩,
      one_ne_zero,
      fun l => ?_, k, by simp [one], by simp [one]⟩
    simp only [div_one, ← chart_eval_X2 M hα]
    exact (RingHom.congr_fun (specMap_injective h1) _).symm ▸ (φ (M.chartEval8 k (X l))).2
  · rintro ⟨x, hx, -, h1, k, hk, h2⟩
    obtain ⟨hk', hx'⟩ := chart_iff_is_unit_and_coords_eq hx k hk
    obtain ⟨a, ha, h3, h4⟩ := hDomainTop P hk'
    have mem : ∀ s, a.comp (α k) s ∈ R := fun s => by
      obtain ⟨n, p, -, rfl⟩ := M.hSurj28 k s
      rw [RingHom.comp_apply, h4]
      refine eval₂_mem (p := p) (f := i.comp O.subtype) (fun m _ => hR _ (p.coeff m).2) fun l => ?_
      rw [← ha, show evalSection P.toSchemeHom _ (c.ratio k l) = x l / 1 * (1 / x k) by
        rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨specMap4 ((a.comp (α k)).codRestrict R mem) ≫ M.chart_iff_is_unit_and_coords_eq k, by
      rw [← Category.assoc, ← specMap_comp]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.chart_iff_is_unit_and_coords_eq k ''ᵁ ⊤, k, (affineChartSection _).comp (M.chartEval8 k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (affine_chart_section_surjective _).comp fun s =>
        ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.hSurj28 k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, preimage_chart_range_eq M hα hj]
    · obtain ⟨hk', hx'⟩ := chart_iff_is_unit_and_coords_eq hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := hDomainTop P hk'
      rw [← h3]
      refine ((section_value_affine_chart _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end Reduction24

end

namespace Reduction24

open NumberField CategoryTheory

theorem good_reduction_of_local_group_law : IntegralChartsGiveGoodReduction := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (valuationSubringAt w)) := by
    rw [valuationSubringAt, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal
      (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := exists_integral_model_over_valuation c (valuationSubringAt w)
  obtain ⟨d, hd⟩ := h.exists_generic_division_of_chart_law law
  obtain ⟨_, k⟩ := h.exists_grpObj_of_genericDivision hd
  exact ⟨Grp.mk G, h.proper, h.smooth_of_reduced_special_fiber (h.is_reduced_special_fiber hπ law), k⟩

end Reduction24
