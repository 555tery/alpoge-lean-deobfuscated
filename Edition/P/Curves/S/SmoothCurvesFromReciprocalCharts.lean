/- Reading edition
Combines the covering and smoothness of reciprocal integral closure charts with properness
and a function field identification to construct a smooth curve model.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace SmoothCurveOfIntegralClosureModel

open CategoryTheory AlgebraicGeometry

attribute [local instance] Auxiliary3.openImmersionLeft Auxiliary3.openImmersionRight

theorem chart_opens_range_sup_eq_top {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : Auxiliary3 R φ) :
    G.a.opensRange ⊔ G.b.opensRange = ⊤ := by
  ext x
  have hx : x ∈ Set.range G.a ∪ Set.range G.b := G.cover ▸ Set.mem_univ x
  simpa using hx

theorem contDiff_mollify {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : Auxiliary3 R φ)
    (ha : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (integralClosureAdjoin R φ)))
    (hb : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (integralClosureAdjoin R φ⁻¹))) :
    SmoothOfRelativeDimension 1 G.t := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1)
    (fun i : Bool => cond i G.a.opensRange G.b.opensRange) ?_ ?_
  · rw [iSup_bool_eq]
    exact chart_opens_range_sup_eq_top G
  · intro i
    cases i
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.b (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.rightComp]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr hb
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.a (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.leftComp]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr ha

theorem field {F K : Type} [Field F] [Field K] [Algebra F K] {φ : K} (G : Auxiliary3 F φ)
    [IsIntegral G.X] (hA : IsAffineDedekindModel (integralClosureAdjoin F φ)) :
    ∃ e : G.X.functionField ≃+* K, ∀ c, e (constants2 G.t c) = algebraMap F K c := by
  have := hA.fraction
  let gp := genericPoint (Spec (.of (integralClosureAdjoin F φ)))
  have hgp : G.a gp = genericPoint G.X := genericPoint_eq_of_isOpenImmersion G.a
  have homogeneous_eq_span_variable_pow : G.a gp ⤳ genericPoint G.X := hgp ▸ specializes_rfl
  have : IsIso (G.X.presheaf.stalkSpecializes homogeneous_eq_span_variable_pow) :=
    (G.X.presheaf.stalkCongr (.of_eq hgp.symm)).isIso_hom
  let ψ : G.X.functionField ⟶ (Spec (.of (integralClosureAdjoin F φ))).functionField :=
    G.X.presheaf.stalkSpecializes homogeneous_eq_span_variable_pow ≫ G.a.stalkMap gp
  let e1 : G.X.functionField ≃+* (Spec (.of (integralClosureAdjoin F φ))).functionField :=
    (asIso ψ).commRingCatIsoToRingEquiv
  have : IsDomain (CommRingCat.of (integralClosureAdjoin F φ)) := inferInstanceAs (IsDomain (integralClosureAdjoin F φ))
  let _ : Algebra (CommRingCat.of (integralClosureAdjoin F φ)) (Spec (.of (integralClosureAdjoin F φ))).functionField :=
    instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (integralClosureAdjoin F φ))
  have := functionField_isFractionRing_of_affine (CommRingCat.of (integralClosureAdjoin F φ))
  let _ : Algebra (CommRingCat.of (integralClosureAdjoin F φ)) K := inferInstanceAs (Algebra (integralClosureAdjoin F φ) K)
  have : IsFractionRing (CommRingCat.of (integralClosureAdjoin F φ)) K := hA.fraction
  let e2 := IsLocalization.algEquiv (nonZeroDivisors (CommRingCat.of (integralClosureAdjoin F φ)))
    (Spec (.of (integralClosureAdjoin F φ))).functionField K
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ G.t.appTop ≫
      G.X.presheaf.germ ⊤ (genericPoint G.X) (by simp) ≫ ψ =
      CommRingCat.ofHom (algebraMap F (integralClosureAdjoin F φ)) ≫
        StructureSheaf.toStalk (integralClosureAdjoin F φ) gp := by
    simp only [ψ]
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
    change _ ≫ (G.a ≫ G.t).appTop ≫ _ = _
    rw [G.leftComp]
    change (Scheme.ΓSpecIso (.of F)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap F (integralClosureAdjoin F φ)))).appTop ≫
      (Spec (.of (integralClosureAdjoin F φ))).presheaf.germ ⊤ gp (by simp) = _
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  refine ⟨e1.trans e2.toRingEquiv, fun c => ?_⟩
  have h1 : e1 (constants2 G.t c) = algebraMap (CommRingCat.of (integralClosureAdjoin F φ))
      (Spec (.of (integralClosureAdjoin F φ))).functionField (algebraMap F (integralClosureAdjoin F φ) c) :=
    congrArg (fun f => f.hom c) key
  rw [RingEquiv.trans_apply, h1]
  exact e2.commutes _

end SmoothCurveOfIntegralClosureModel

theorem smooth_curve_of_integral_closure : ModelAssemblyOfSmoothCharts := by
  intro hE hPairs hReductionInput4 hSR hG3 hIdealMem F K _ _ _ _ φ G hK hφ
  have hV : IsOneVariableFunctionField F K := hK.1
  have hPhiNonneg : φ ≠ 0 := hφ.ne_zero
  have hVanish4 : Transcendental F φ⁻¹ := fun h => hφ (by simpa using h.inv)
  have hcov := (hReductionInput4 F K hV φ hφ).1
  have hfin : ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin F {ψ})
      (integralClosure (Algebra.adjoin F {ψ}) K) := by
    rintro ψ (rfl | rfl)
    · exact (hE.closure F K _ hφ ((hPairs F K hV).1 _ hφ)).1
    · exact (hE.closure F K _ hVanish4 ((hPairs F K hV).1 _ hVanish4)).1
  have : AlgebraicGeometry.IsProper G.t := (hG3 F K φ G hPhiNonneg).1 hfin
  have : AlgebraicGeometry.SmoothOfRelativeDimension 1 G.t :=
    SmoothCurveOfIntegralClosureModel.contDiff_mollify G (hSR F K hV _ hcov.1).2 (hSR F K hV _ hcov.2.1).2
  have : AlgebraicGeometry.GeometricallyIntegral G.t := hIdealMem F K φ G hK hφ
  let C : SmoothCurveData F := ⟨G.X, G.t⟩
  have : AlgebraicGeometry.IsIntegral G.X := SmoothCurveData.instIsIntegralX C
  obtain ⟨e, he⟩ := SmoothCurveOfIntegralClosureModel.field (G := G) hcov.1
  have := G.openImmersionLeft; have := G.openImmersionRight
  exact ⟨C, CategoryTheory.Iso.refl _, by simp [C],
    (letI : Algebra F C.field := (constants2 C.hom).toAlgebra; ⟨{ e with commutes' := he }⟩),
    G.a.opensRange, G.b.opensRange, AlgebraicGeometry.isAffineOpen_opensRange _,
    AlgebraicGeometry.isAffineOpen_opensRange _, SmoothCurveOfIntegralClosureModel.chart_opens_range_sup_eq_top G⟩

end ArithmeticCore.SmoothCurveData
