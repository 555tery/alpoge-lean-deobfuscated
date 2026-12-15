/- Reading edition
Uses generators of affine blowup charts and cancellation of a nonzero divisor to deduce
agreement of lifts on a subscheme from agreement downstairs modulo a product ideal.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.R.ReesBlowupIdealOnAffineCharts
import R.AdditionalResults.R.ReesBlowupMorphismUniqueness
import R.AdditionalResults.R.ReesAlgebraGradingAndGenerators
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

universe u

section ResLEAux

variable {B A : Type u} [CommRing B] [CommRing A]

def agreementModIdeal (f g : B →+* A) (J : Ideal A) : Set B := {b | f b - g b ∈ J}

theorem mem_agreement_mod_ideal_iff (f g : B →+* A) (J : Ideal A) (b : B) :
    b ∈ agreementModIdeal f g J ↔ f b - g b ∈ J := Iff.rfl

private theorem one_mem_agreement_mod_ideal (f g : B →+* A) (J : Ideal A) :
    (1 : B) ∈ agreementModIdeal f g J := by
  show f 1 - g 1 ∈ J
  rw [map_one, map_one, sub_self]
  exact J.zero_mem

private theorem zero_mem_agreement_mod_ideal (f g : B →+* A) (J : Ideal A) :
    (0 : B) ∈ agreementModIdeal f g J := by
  show f 0 - g 0 ∈ J
  rw [map_zero, map_zero, sub_self]
  exact J.zero_mem

private theorem add_mem_agreement_mod_ideal (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ agreementModIdeal f g J) (hy : y ∈ agreementModIdeal f g J) : x + y ∈ agreementModIdeal f g J := by
  show f (x + y) - g (x + y) ∈ J
  rw [map_add, map_add]
  have hrw : f x + f y - (g x + g y) = (f x - g x) + (f y - g y) := by ring
  rw [hrw]
  exact J.add_mem hx hy

private theorem neg_mem_agreement_mod_ideal (f g : B →+* A) (J : Ideal A) {x : B}
    (hx : x ∈ agreementModIdeal f g J) : -x ∈ agreementModIdeal f g J := by
  show f (-x) - g (-x) ∈ J
  rw [map_neg, map_neg]
  have hrw : -f x - -g x = -(f x - g x) := by ring
  rw [hrw]
  exact J.neg_mem hx

private theorem mul_mem_agreement_mod_ideal (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ agreementModIdeal f g J) (hy : y ∈ agreementModIdeal f g J) : x * y ∈ agreementModIdeal f g J := by
  show f (x * y) - g (x * y) ∈ J
  rw [map_mul, map_mul]
  have hrw : f x * f y - g x * g y = f x * (f y - g y) + (f x - g x) * g y := by ring
  rw [hrw]
  exact J.add_mem (J.mul_mem_left _ hy) (J.mul_mem_right _ hx)

def agreementModIdealSubring (f g : B →+* A) (J : Ideal A) : Subring B where
  carrier := agreementModIdeal f g J
  one_mem' := one_mem_agreement_mod_ideal f g J
  zero_mem' := zero_mem_agreement_mod_ideal f g J
  add_mem' := add_mem_agreement_mod_ideal f g J
  neg_mem' := neg_mem_agreement_mod_ideal f g J
  mul_mem' := mul_mem_agreement_mod_ideal f g J

theorem sub_mem_ideal_of_generators (f g : B →+* A) (J : Ideal A) (S : Set B)
    (hS : Subring.closure S = ⊤) (hmem : ∀ b ∈ S, f b - g b ∈ J) (b : B) :
    f b - g b ∈ J := by
  have hsub : Subring.closure S ≤ agreementModIdealSubring f g J :=
    Subring.closure_le.mpr (fun x hx => hmem x hx)
  rw [hS] at hsub
  exact hsub (Subring.mem_top b)

end ResLEAux

private theorem eq_mul_pow_zero {M : Type u} [CommRing M] (x c : M) : x = x * c ^ 0 := by ring

private theorem add_mul_common_factor {M : Type u} [CommRing M] (x y c : M) :
    x * c + y * c = (x + y) * c := by ring

private theorem sub_self_eq_zero {M : Type u} [CommRing M] (x : M) : x - x = 0 := by ring

private theorem localization_mk_eq_of_eq_mul {M : Type u} [CommMonoid M] {S : Submonoid M}
    (x y d : M) (hd : d ∈ S) (h : x = d * y) :
    Localization.mk x ⟨d, hd⟩ = Localization.mk y (1 : ↥S) := by
  rw [Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp [h]

section StalkLemmas

variable {R : Type u} [CommRing R]

private theorem chart_ring_map_val (I : Ideal R) (a : I) (t : R) :
    HomogeneousLocalization.val (polynomialMap I a t)
      = Localization.mk (↑(reesDegreeZeroEquiv I t) : ↥(reesAlgebra I))
          (1 : ↥(Submonoid.powers (reesGenerator I a))) := by
  rw [chart_ring_map_apply]
  rfl

private theorem exceptional_pow_mul_transform_eq_comap (I : Ideal R) (a : I)
    (z : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧
      z * polynomialMap I a (a : R) ^ n = polynomialMap I a r := by
  obtain ⟨m, hm⟩ := HomogeneousLocalization.den_mem z
  have hden : HomogeneousLocalization.den z = reesGenerator I a ^ m := hm.symm
  have hDenPolynomial : ((HomogeneousLocalization.den z : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial m ((a : R) ^ m) := by
    rw [hden, SubmonoidClass.coe_pow, coe_rees_generator, Polynomial.monomial_pow, one_mul]
  have hPowBound8 : (polynomialMap I a) ((a : R) ^ m) = (polynomialMap I a) (a : R) ^ m :=
    map_pow (polynomialMap I a) (a : R) m
  by_cases hdeg : HomogeneousLocalization.deg z = m
  · have hnum : HomogeneousLocalization.num z ∈ reesComponent I m := by
      rw [← hdeg]
      exact HomogeneousLocalization.num_mem_deg z
    obtain ⟨s, hs, hseq⟩ :=
      (mem_rees_component_iff_monomial I m (HomogeneousLocalization.num z)).mp hnum
    refine ⟨m, s, hs, ?_⟩
    have key : (HomogeneousLocalization.num z)
          * (↑(reesDegreeZeroEquiv I ((a : R) ^ m)) : ↥(reesAlgebra I))
        = (HomogeneousLocalization.den z) * (↑(reesDegreeZeroEquiv I s) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, hseq, hDenPolynomial, coe_rees_degree_zero_equiv]
      rw [mul_comm (Polynomial.monomial m s) (Polynomial.C ((a : R) ^ m)),
        Polynomial.C_mul_monomial,
        mul_comm (Polynomial.monomial m ((a : R) ^ m)) (Polynomial.C s),
        Polynomial.C_mul_monomial, mul_comm ((a : R) ^ m) s]
    rw [← hPowBound8]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (reesGenerator I a))
    rw [HomogeneousLocalization.val_mul, chart_ring_map_val, chart_ring_map_val,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul, mul_one]
    exact localization_mk_eq_of_eq_mul _ _ _ _ key
  · have hZeroTerm : (a : R) ^ m = 0 := by
      have h1 := (mem_rees_component_iff_coeff_zero I (HomogeneousLocalization.deg z)
        (HomogeneousLocalization.den z)).mp (HomogeneousLocalization.den_mem_deg z) m
        (fun h => hdeg h.symm)
      rw [hDenPolynomial] at h1
      simpa using h1
    refine ⟨m, 0, Ideal.zero_mem _, ?_⟩
    rw [← hPowBound8, hZeroTerm, map_zero]
    exact mul_zero z

private theorem chart_factor_of_mem_ideal_pow (I : Ideal R) (a : I) (n : ℕ) :
    ∀ r ∈ I ^ n, ∃ w ∈ Subring.closure
        (Set.range ⇑(polynomialMap I a) ∪ Set.range (chartRatio2 I a)),
      polynomialMap I a r = w * polynomialMap I a (a : R) ^ n := by
  induction n with
  | zero =>
    intro r _
    refine ⟨polynomialMap I a r, Subring.subset_closure (Or.inl ⟨r, rfl⟩), ?_⟩
    exact eq_mul_pow_zero (M := HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) _ _
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro s hs b hb
      obtain ⟨w, hw, hwAux3⟩ := ih s hs
      have hbSq : polynomialMap I a b
          = chartRatio2 I a ⟨b, hb⟩ * polynomialMap I a (a : R) :=
        chart_ring_map_eq_ratio_mul I a ⟨b, hb⟩
      refine ⟨w * chartRatio2 I a ⟨b, hb⟩,
        Subring.mul_mem _ hw (Subring.subset_closure (Or.inr ⟨⟨b, hb⟩, rfl⟩)), ?_⟩
      rw [map_mul, hwAux3, hbSq]
      ring
    · rintro x y ⟨hIncl, hwx, hx⟩ ⟨copyTailWeight, hwy, hy⟩
      refine ⟨hIncl + copyTailWeight, Subring.add_mem _ hwx hwy, ?_⟩
      rw [map_add, hx, hy]
      exact add_mul_common_factor hIncl copyTailWeight _

theorem chart_map_and_ratios_generate (I : Ideal R) (a : I) :
    Subring.closure
        (Set.range ⇑(polynomialMap I a) ∪ Set.range (chartRatio2 I a)) = ⊤ := by
  rw [Subring.eq_top_iff']
  intro z
  obtain ⟨n, r, hr, hz⟩ := exceptional_pow_mul_transform_eq_comap I a z
  obtain ⟨w, hw, hwAux3⟩ := chart_factor_of_mem_ideal_pow I a n r hr
  have e1 : (z - w) * polynomialMap I a (a : R) ^ n
      = z * polynomialMap I a (a : R) ^ n - w * polynomialMap I a (a : R) ^ n :=
    sub_mul z w _
  have h0 : (z - w) * polynomialMap I a (a : R) ^ n = 0 := by
    rw [e1, hz, ← hwAux3]
    exact sub_self_eq_zero
      (M := HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) _
  have hnzd : polynomialMap I a (a : R) ^ n
      ∈ nonZeroDivisors (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) :=
    pow_mem (chart_generator_mem_nonZeroDivisors I a) n
  have hzw : z - w = 0 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hzeq : z = w := sub_eq_zero.mp hzw
  rw [hzeq]
  exact hw

theorem chart_ratio_sub_mem_ideal {A : Type u} [CommRing A] (I : Ideal R) (a : I)
    (φ φ' : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a) →+* A)
    (σ σ' : R →+* A) (𝔟 : Ideal A)
    (hφ : ∀ r : R, φ (polynomialMap I a r) = σ r)
    (hφ' : ∀ r : R, φ' (polynomialMap I a r) = σ' r)
    (hMemSpan13 : ∀ r : R, σ r - σ' r ∈ Ideal.span {σ (a : R)} * 𝔟)
    (hnzd : σ (a : R) ∈ nonZeroDivisors A)
    (u : A) (hu : σ' (a : R) = u * σ (a : R)) (b : I) :
    φ (chartRatio2 I a b) - φ' (chartRatio2 I a b) ∈ 𝔟 := by
  obtain ⟨c, hc, hcEq3⟩ := Ideal.mem_span_singleton_mul.mp (hMemSpan13 (a : R))
  obtain ⟨d, hd, hdEq⟩ := Ideal.mem_span_singleton_mul.mp (hMemSpan13 (b : R))
  have hBase4 : (1 : A) - u ∈ 𝔟 := by
    have h1 : σ (a : R) - σ' (a : R) = σ (a : R) * c := hcEq3.symm
    rw [hu] at h1
    have h0 : ((1 : A) - u - c) * σ (a : R) = 0 := by linear_combination h1
    have h2 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
    have h3 : (1 : A) - u = c := by linear_combination h2
    rw [h3]
    exact hc
  have hb1 : σ (b : R) = φ (chartRatio2 I a b) * σ (a : R) := by
    rw [← hφ (b : R), ← hφ (a : R), ← map_mul, chart_ring_map_eq_ratio_mul I a b]
  have hb2 : σ' (b : R) = φ' (chartRatio2 I a b) * σ' (a : R) := by
    rw [← hφ' (b : R), ← hφ' (a : R), ← map_mul, chart_ring_map_eq_ratio_mul I a b]
  have h2 : σ (b : R) - σ' (b : R) = σ (a : R) * d := hdEq.symm
  rw [hb1, hb2, hu] at h2
  have h0 : (φ (chartRatio2 I a b) - u * φ' (chartRatio2 I a b) - d) * σ (a : R) = 0 := by
    linear_combination h2
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hfin : φ (chartRatio2 I a b) - φ' (chartRatio2 I a b)
      = d - (1 - u) * φ' (chartRatio2 I a b) := by linear_combination h3
  rw [hfin]
  exact 𝔟.sub_mem hd (𝔟.mul_mem_right _ hBase4)

end StalkLemmas

section Geometry

variable {R : Type u} [CommRing R]

private theorem spec_sections_hom_comp_apply {A : Type u} [CommRing A] {Z W : Scheme.{u}} (p : Z ⟶ W)
    (ρ : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (V' : Z.Opens)
    (hle : V' ≤ (Opens.map p.base).obj V) (r : A) :
    specSectionsHom (p ≫ ρ) V' r
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V V' hle)) (specSectionsHom ρ V r) := by
  rw [spec_sections_hom_apply, spec_sections_hom_apply]
  conv_rhs => rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

private theorem mem_ideal_of_subscheme_app_eq_zero {W : Scheme.{u}} (𝔞 : W.IdealSheafData) (V : W.affineOpens)
    (x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hx : (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0) :
    x ∈ 𝔞.ideal V := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply] at hx
  have h2 := congrArg (CommRingCat.Hom.hom (𝔞.subschemeObjIso V).hom) hx
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id] at h2
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h2

private theorem subscheme_app_eq_zero_of_mem_ideal {W : Scheme.{u}} (𝔞 : W.IdealSheafData)
    (V : W.affineOpens) {x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))}
    (hx : x ∈ 𝔞.ideal V) :
    (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0 := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]

private theorem app_le_top_eq_app_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens) ≤ (Opens.map f.base).obj ⊤) :
    Scheme.Hom.appLE f ⊤ ⊤ e = Scheme.Hom.appTop f :=
  Scheme.Hom.appLE_eq_app (f := f)

private theorem app_le_congr_of_hom_eq2 {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ (Opens.map f.base).obj U)
    (e' : V ≤ (Opens.map g.base).obj U) :
    Scheme.Hom.appLE f U V e = Scheme.Hom.appLE g U V e' := by
  subst hfg
  rfl

theorem spec_sections_sub_mem_of_agree {A : Type u} [CommRing A] {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of A)) (𝔞 : W.IdealSheafData)
    (hAgree : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (V : W.affineOpens) (r : A) :
    specSectionsHom ρ (V : W.Opens) r - specSectionsHom ρ' (V : W.Opens) r ∈ 𝔞.ideal V := by
  apply mem_ideal_of_subscheme_app_eq_zero
  have h1 : specSectionsHom (𝔞.subschemeι ≫ ρ)
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r
      = specSectionsHom (𝔞.subschemeι ≫ ρ')
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r := by
    rw [hAgree]
  rw [spec_sections_hom_comp_apply 𝔞.subschemeι ρ (V : W.Opens) _ le_rfl r,
    spec_sections_hom_comp_apply 𝔞.subschemeι ρ' (V : W.Opens) _ le_rfl r] at h1
  rw [Scheme.Hom.app_eq_appLE, map_sub, h1]
  exact sub_self _

private theorem chart_lift_app_top_eq_pullback (I : Ideal R) {W : Scheme.{u}} (k : W ⟶ blowup I) (a : I)
    {T : Scheme.{u}} (p : T ⟶ W) (V : W.Opens)
    (hk : V ≤ (Opens.map k.base).obj
      ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤))
    (hψ : (⊤ : T.Opens) ≤ (Opens.map p.base).obj V)
    (hrange : Set.range ⇑(p ≫ k).base ⊆ Set.range ⇑(chartInclusion I a).base)
    (z : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) :
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (IsOpenImmersion.lift (chartInclusion I a) (p ≫ k) hrange)))
      ((CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)))).inv) z)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V ⊤ hψ))
          (chartSectionsHom I k a V hk z) := by
  have hTopEq4 : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)))).Opens)
      ≤ (Opens.map (chartInclusion I a).base).obj
        ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤) :=
    fun x _ => ⟨x, trivial, rfl⟩
  have hSection : (CommRingCat.Hom.hom (Scheme.Hom.appLE (chartInclusion I a)
        ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤) ⊤ hTopEq4))
        ((CommRingCat.Hom.hom (reesChartSectionsIso I a).hom) z)
      = (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)))).inv) z := by
    rw [rees_chart_sections_iso_hom_apply, ← CommRingCat.comp_apply,
      show Scheme.Hom.appLE (chartInclusion I a)
          ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤) ⊤ hTopEq4
        = (Scheme.Hom.appIso (chartInclusion I a) ⊤).hom from
          (Scheme.Hom.appIso_hom' (chartInclusion I a) ⊤).symm,
      Iso.inv_hom_id, CommRingCat.id_apply]
  have hlift := IsOpenImmersion.lift_fac (chartInclusion I a) (p ≫ k) hrange
  have hTopEq : (⊤ : T.Opens)
      ≤ (Opens.map (IsOpenImmersion.lift (chartInclusion I a) (p ≫ k) hrange).base).obj ⊤ := by
    simp
  have hMainBound : Scheme.Hom.appLE (chartInclusion I a)
        ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤) ⊤ hTopEq4
        ≫ Scheme.Hom.appLE (IsOpenImmersion.lift (chartInclusion I a) (p ≫ k) hrange) ⊤ ⊤ hTopEq
      = Scheme.Hom.appLE k ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤) V hk
        ≫ Scheme.Hom.appLE p V ⊤ hψ := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact app_le_congr_of_hom_eq2 hlift _ _ _ _
  rw [app_le_top_eq_app_top _ hTopEq] at hMainBound
  have happ := congrArg (fun m : _ ⟶ _ =>
      (CommRingCat.Hom.hom m) ((CommRingCat.Hom.hom (reesChartSectionsIso I a).hom) z)) hMainBound
  simp only [CommRingCat.comp_apply] at happ
  rw [hSection, ← chart_sections_hom_apply] at happ
  exact happ

theorem agree_on_subscheme_of_chart_congr (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ blowup I) (a : I) (𝔟 : W.IdealSheafData) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤))
    (hMemSpan13 : ∀ z : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a),
      chartSectionsHom I h a (V : W.Opens) hV z - chartSectionsHom I h' a (V : W.Opens) hV' z
        ∈ 𝔟.ideal V) :
    Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h' := by
  rw [← Category.assoc, ← Category.assoc]
  have hψ : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
            ≫ 𝔟.subschemeι).base).obj (V : W.Opens) := by
    intro x _
    simp
  have hι : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).base).obj
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) := by
    intro x _
    simp
  have hrange : ∀ (k : W ⟶ blowup I),
      (V : W.Opens) ≤ (Opens.map k.base).obj
        ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤) →
      Set.range ⇑((Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
          ≫ 𝔟.subschemeι) ≫ k).base ⊆ Set.range ⇑(chartInclusion I a).base := by
    intro k hk
    rintro y ⟨x, rfl⟩
    have h3 : k.base (𝔟.subschemeι.base x.1)
        ∈ Scheme.Hom.opensRange (chartInclusion I a) := by
      rw [← Scheme.Hom.image_top_eq_opensRange]
      exact hk x.2
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, hq⟩
  have hVanish2 : ∀ x ∈ 𝔟.ideal V,
      (CommRingCat.Hom.hom (Scheme.Hom.appLE
        (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
        (V : W.Opens) ⊤ hψ)) x = 0 := by
    intro x hx
    have hcomp : Scheme.Hom.appLE 𝔟.subschemeι (V : W.Opens)
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) le_rfl
        ≫ Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)))
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ⊤ hι
        = Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
            (V : W.Opens) ⊤ hψ := by
      rw [Scheme.Hom.appLE_comp_appLE]
    have h2 := congrArg (fun m : _ ⟶ _ => (CommRingCat.Hom.hom m) x) hcomp
    simp only [CommRingCat.comp_apply] at h2
    rw [Scheme.Hom.appLE_eq_app, subscheme_app_eq_zero_of_mem_ideal 𝔟 V hx, map_zero] at h2
    exact h2.symm
  have happ : Scheme.Hom.appTop (IsOpenImmersion.lift (chartInclusion I a) _ (hrange h hV))
      = Scheme.Hom.appTop (IsOpenImmersion.lift (chartInclusion I a) _ (hrange h' hV')) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    have hy : (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)))).inv)
        ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)))).hom) y) = y := by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    obtain ⟨z, rfl⟩ : ∃ z, (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)))).inv) z = y :=
      ⟨_, hy⟩
    rw [chart_lift_app_top_eq_pullback I h a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV hψ (hrange h hV) z,
      chart_lift_app_top_eq_pullback I h' a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV' hψ (hrange h' hV') z]
    have hz := hVanish2 _ (hMemSpan13 z)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hfin : IsOpenImmersion.lift (chartInclusion I a) _ (hrange h hV)
      = IsOpenImmersion.lift (chartInclusion I a) _ (hrange h' hV') := by
    have hcomp : IsOpenImmersion.lift (chartInclusion I a) _ (hrange h hV)
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)))).toSpecΓ
        = IsOpenImmersion.lift (chartInclusion I a) _ (hrange h' hV')
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)))).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, happ]
    exact (cancel_mono _).mp hcomp
  rw [← IsOpenImmersion.lift_fac (chartInclusion I a) _ (hrange h hV),
    ← IsOpenImmersion.lift_fac (chartInclusion I a) _ (hrange h' hV'), hfin]

private theorem spec_sections_sub_mem_product (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 residualIdeal : W.IdealSheafData) (V : W.affineOpens)
    (hAgree : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hfac : (specIdealSheaf I).comap ρ * residualIdeal = 𝔞)
    (s : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hSpan : ((specIdealSheaf I).comap ρ).ideal V = Ideal.span {s})
    (r : R) :
    specSectionsHom ρ (V : W.Opens) r - specSectionsHom ρ' (V : W.Opens) r
      ∈ Ideal.span {s} * residualIdeal.ideal V := by
  have h1 := spec_sections_sub_mem_of_agree ρ ρ' 𝔞 hAgree V r
  rw [← hfac] at h1
  rw [← hSpan]
  exact h1

private theorem chart_sections_sub_mem_ideal (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ blowup I) (residualIdeal : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤))
    (hnzd : specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (u : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hu : specSectionsHom (h' ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)
      = u * specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R))
    (hMemSpan13 : ∀ r : R, specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) r
        - specSectionsHom (h' ≫ ReesBlowup.structureMap3 I) (V : W.Opens) r
      ∈ Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)}
          * residualIdeal.ideal V)
    (z : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) :
    chartSectionsHom I h a (V : W.Opens) hV z - chartSectionsHom I h' a (V : W.Opens) hV' z
      ∈ residualIdeal.ideal V := by
  refine sub_mem_ideal_of_generators (chartSectionsHom I h a (V : W.Opens) hV)
    (chartSectionsHom I h' a (V : W.Opens) hV') (residualIdeal.ideal V)
    (Set.range ⇑(polynomialMap I a) ∪ Set.range (chartRatio2 I a))
    (chart_map_and_ratios_generate I a) ?_ z
  rintro b (⟨r, rfl⟩ | ⟨hMem148, rfl⟩)
  · rw [chart_sections_hom_ring_elem, chart_sections_hom_ring_elem]
    exact (Ideal.mem_inf.mp (Ideal.mul_le_inf (hMemSpan13 r))).2
  · exact chart_ratio_sub_mem_ideal I a (chartSectionsHom I h a (V : W.Opens) hV)
      (chartSectionsHom I h' a (V : W.Opens) hV')
      (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens))
      (specSectionsHom (h' ≫ ReesBlowup.structureMap3 I) (V : W.Opens)) (residualIdeal.ideal V)
      (chart_sections_hom_ring_elem I h a (V : W.Opens) hV)
      (chart_sections_hom_ring_elem I h' a (V : W.Opens) hV')
      hMemSpan13 hnzd u hu hMem148

theorem blowup_lifts_agree_on_common_chart (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ blowup I) (𝔞 residualIdeal : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (hAgree : 𝔞.subschemeι ≫ (h ≫ ReesBlowup.structureMap3 I)
      = 𝔞.subschemeι ≫ (h' ≫ ReesBlowup.structureMap3 I))
    (hComapEq10 : (specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)
      = (specIdealSheaf I).comap (h' ≫ ReesBlowup.structureMap3 I))
    (hfac : (specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I) * residualIdeal = 𝔞)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤))
    (hnzd : specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hSpan : ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)).ideal V
      = Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)}) :
    Scheme.Opens.ι ((Opens.map residualIdeal.subschemeι.base).obj (V : W.Opens)) ≫ residualIdeal.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map residualIdeal.subschemeι.base).obj (V : W.Opens)) ≫ residualIdeal.subschemeι ≫ h' := by
  have hmem : specSectionsHom (h' ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)
      ∈ Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)} := by
    rw [← hSpan, hComapEq10, comap_ideal_eq_span_generator I h' a V hV']
    exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  refine agree_on_subscheme_of_chart_congr I h h' a residualIdeal V hV hV' (fun z => ?_)
  refine chart_sections_sub_mem_ideal I h h' residualIdeal a V hV hV' hnzd u hu.symm (fun r => ?_) z
  exact spec_sections_sub_mem_product I (h ≫ ReesBlowup.structureMap3 I) (h' ≫ ReesBlowup.structureMap3 I) 𝔞 residualIdeal V
    hAgree hfac (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)) hSpan r

theorem exists_common_chart_near_subscheme (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ blowup I) (𝔞 residualIdeal : W.IdealSheafData)
    (hAgree : 𝔞.subschemeι ≫ (h ≫ ReesBlowup.structureMap3 I)
      = 𝔞.subschemeι ≫ (h' ≫ ReesBlowup.structureMap3 I))
    (hComapEq10 : (specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)
      = (specIdealSheaf I).comap (h' ≫ ReesBlowup.structureMap3 I))
    (hCartier2 : isEffectiveCartierIdeal ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)))
    (hfac : (specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I) * residualIdeal = 𝔞)
    (w : ↥W) :
    ∃ (a : I) (V V' : W.affineOpens),
      w ∈ (V : W.Opens) ∧
      (Opens.map residualIdeal.subschemeι.base).obj (V' : W.Opens)
        = (Opens.map residualIdeal.subschemeι.base).obj (V : W.Opens) ∧
      (V' : W.Opens) ≤ (Opens.map h.base).obj
        ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤) ∧
      (V' : W.Opens) ≤ (Opens.map h'.base).obj
        ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤) ∧
      specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V' : W.Opens) (a : R)
        ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V' : W.Opens))) ∧
      ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)).ideal V'
        = Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V' : W.Opens) (a : R)} := by
  obtain ⟨a, V, hwV, hVAffine, hVProp4⟩ := exists_chart_affine_nonZeroDivisor I h hCartier2 w
  have hSpanEq21 : ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)).ideal V
      = Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)} :=
    comap_ideal_eq_span_generator I h a V hVAffine
  have hsub := spec_sections_sub_mem_of_agree (h ≫ ReesBlowup.structureMap3 I)
    (h' ≫ ReesBlowup.structureMap3 I) 𝔞 hAgree V (a : R)
  have hmul : ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I) * residualIdeal).ideal V
      = ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)).ideal V * residualIdeal.ideal V := rfl
  rw [← hfac, hmul, hSpanEq21] at hsub
  obtain ⟨c, hc, hcEq5⟩ := Ideal.mem_span_singleton_mul.mp hsub
  set f : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))) := 1 - c with hF4
  have hf'' : specSectionsHom (h' ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)
      = specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R) * f := by
    rw [hF4]
    linear_combination hcEq5
  have hle : W.basicOpen f ≤ (V : W.Opens) := W.basicOpen_le f
  have hCongr : IsAffineOpen (W.basicOpen f) := V.2.basicOpen f
  have hBasicMap : W.basicOpen f ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (chartInclusion I a)).obj ⊤) := le_trans hle hVAffine
  have homogeneous_eq_span_variable_pow : ((specIdealSheaf I).comap (h ≫ ReesBlowup.structureMap3 I)).ideal
        ⟨W.basicOpen f, hCongr⟩
      = Ideal.span {specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen f) (a : R)} :=
    comap_ideal_eq_span_generator I h a ⟨W.basicOpen f, hCongr⟩ hBasicMap
  have hLocA : specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)) :=
    spec_sections_hom_restrict (h ≫ ReesBlowup.structureMap3 I) hle (a : R)
  have hLocB2 : specSectionsHom (h' ≫ ReesBlowup.structureMap3 I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (specSectionsHom (h' ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R)) :=
    spec_sections_hom_restrict (h' ≫ ReesBlowup.structureMap3 I) hle (a : R)
  have hloc : IsLocalization.Away f ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) :=
    V.2.isLocalization_basicOpen f
  have hunit : IsUnit ((CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op)) f) :=
    IsLocalization.map_units
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
      (M := Submonoid.powers f) ⟨f, Submonoid.mem_powers f⟩
  have hAlgMap2 : algebraMap ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))
        ↥(W.presheaf.obj (Opposite.op (W.basicOpen f)))
        (specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (V : W.Opens) (a : R))
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    have hcomap := IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers f)
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
    exact hcomap hVProp4
  have hLocC2 : specSectionsHom (h ≫ ReesBlowup.structureMap3 I) (W.basicOpen f) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    rw [hLocA]
    exact hAlgMap2
  have hPropComap : isEffectiveCartierIdeal
      ((specIdealSheaf I).comap (h' ≫ ReesBlowup.structureMap3 I)) := by
    rw [← hComapEq10]
    exact hCartier2
  have hIdealComap2 : ((specIdealSheaf I).comap (h' ≫ ReesBlowup.structureMap3 I)).ideal
        ⟨W.basicOpen f, hCongr⟩
      = Ideal.span {specSectionsHom (h' ≫ ReesBlowup.structureMap3 I) (W.basicOpen f) (a : R)} := by
    rw [← hComapEq10, homogeneous_eq_span_variable_pow, hLocA, hLocB2, hf'', map_mul]
    exact (Ideal.span_singleton_mul_right_unit hunit _).symm
  have hpre : (Opens.map residualIdeal.subschemeι.base).obj (W.basicOpen f)
      = (Opens.map residualIdeal.subschemeι.base).obj (V : W.Opens) := by
    rw [Scheme.preimage_basicOpen]
    have happ : (CategoryTheory.ConcreteCategory.hom
        (Scheme.Hom.app residualIdeal.subschemeι (V : W.Opens))) f = 1 := by
      show (CommRingCat.Hom.hom (Scheme.Hom.app residualIdeal.subschemeι (V : W.Opens))) f = 1
      rw [hF4, map_sub, map_one, subscheme_app_eq_zero_of_mem_ideal residualIdeal V hc, sub_zero]
    rw [happ, Scheme.basicOpen_one]
  refine ⟨a, V, ⟨W.basicOpen f, hCongr⟩, hwV, hpre, hBasicMap, ?_, hLocC2, homogeneous_eq_span_variable_pow⟩
  intro x hx
  have hMemApply := base_mem_chart_range_of_principal I h' hPropComap x a
    ⟨⟨W.basicOpen f, hCongr⟩, hx, hIdealComap2⟩
  rw [← Scheme.Hom.image_top_eq_opensRange] at hMemApply
  exact hMemApply

theorem blowup_lifts_agree_on_subscheme (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 residualIdeal : W.IdealSheafData)
    (h h' : W ⟶ blowup I)
    (hAgree : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hComapEq10 : (specIdealSheaf I).comap ρ = (specIdealSheaf I).comap ρ')
    (hCartier2 : isEffectiveCartierIdeal ((specIdealSheaf I).comap ρ))
    (hfac : (specIdealSheaf I).comap ρ * residualIdeal = 𝔞)
    (hh : h ≫ ReesBlowup.structureMap3 I = ρ)
    (hh' : h' ≫ ReesBlowup.structureMap3 I = ρ') :
    residualIdeal.subschemeι ≫ h = residualIdeal.subschemeι ≫ h' := by
  subst hh
  subst hh'
  choose a V V' hw hpre hDomain hSmoothW hn hs using
    exists_common_chart_near_subscheme I h h' 𝔞 residualIdeal hAgree hComapEq10 hCartier2 hfac
  have hcov : ∀ z : ↥(residualIdeal.subscheme), ∃ (w : ↥W)
      (y : ↥((Opens.map residualIdeal.subschemeι.base).obj ((V w : W.Opens)))),
      (Scheme.Opens.ι ((Opens.map residualIdeal.subschemeι.base).obj ((V w : W.Opens)))).base y = z := by
    intro z
    exact ⟨residualIdeal.subschemeι.base z, ⟨z, hw (residualIdeal.subschemeι.base z)⟩, rfl⟩
  refine Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers (↥W)
      (fun w => Scheme.Opens.toScheme
        ((Opens.map residualIdeal.subschemeι.base).obj ((V w : W.Opens))))
      (fun w => Scheme.Opens.ι
        ((Opens.map residualIdeal.subschemeι.base).obj ((V w : W.Opens)))) hcov) _ _ ?_
  intro w
  show Scheme.Opens.ι ((Opens.map residualIdeal.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (residualIdeal.subschemeι ≫ h)
      = Scheme.Opens.ι ((Opens.map residualIdeal.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (residualIdeal.subschemeι ≫ h')
  rw [← hpre w]
  exact blowup_lifts_agree_on_common_chart I h h' 𝔞 residualIdeal (a w) (V' w) hAgree hComapEq10 hfac
    (hDomain w) (hSmoothW w) (hn w) (hs w)

end Geometry

end SchemeGeometry
