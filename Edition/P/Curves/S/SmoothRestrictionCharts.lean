/- Reading edition
Uses Zariski locality of smooth relative dimension one morphisms and standard smooth
affine charts around smooth points to show the family map is smooth over open subsets.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



section LocalAnalysis
open AlgebraicGeometry CategoryTheory RingHom

local instance smoothRelDimOneLocalAtSource :
    IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
  HasRingHomProperty.instIsZariskiLocalAtSource

local instance smoothRelDimOneLocalAtTarget :
    IsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{0} 1) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _

theorem smooth_resLE_of_standard_smooth {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) (O : X.Opens)
    (hU : IsAffineOpen U) (hO : IsAffineOpen O) (e : O ≤ f ⁻¹ᵁ U)
    (hf : IsStandardSmoothOfRelativeDimension 1 (f.appLE U O e).hom) :
    SmoothOfRelativeDimension 1 (f.resLE U O e) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine O.toScheme := hO
  rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 1)]
  have : (toMorphismProperty (Locally (IsStandardSmoothOfRelativeDimension 1))).RespectsIso :=
    toMorphismProperty_respectsIso_iff.mp <|
      (HasRingHomProperty.isLocal_ringHomProperty (@SmoothOfRelativeDimension 1)).respectsIso
  exact (MorphismProperty.arrow_mk_iso_iff
    (toMorphismProperty (Locally (IsStandardSmoothOfRelativeDimension 1)))
    (arrowResLEAppIso f U O e)).mpr
      (locally_of isStandardSmoothOfRelativeDimension_respectsIso _ hf)

theorem standardSmooth_comp_localization_away {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] (r : B) [IsLocalization.Away r C]
    (h : Algebra.IsStandardSmoothOfRelativeDimension 1 A (Localization.Away r)) :
    IsStandardSmoothOfRelativeDimension 1 ((algebraMap B C).comp (algebraMap A B)) := by
  rw [← isStandardSmoothOfRelativeDimension_algebraMap] at h
  convert isStandardSmoothOfRelativeDimension_respectsIso.1 _
    (IsLocalization.algEquiv (.powers r) (Localization.Away r) C).toRingEquiv h
  ext a
  simp [IsScalarTower.algebraMap_apply A B (Localization.Away r)]

theorem smooth_restrict_of_local_charts {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    (H : ∀ x ∈ f ⁻¹ᵁ V, ∃ (U : Y.Opens) (_ : IsAffineOpen U) (O : X.Opens) (_ : IsAffineOpen O)
      (e : O ≤ f ⁻¹ᵁ U), x ∈ O ∧ IsStandardSmoothOfRelativeDimension 1 (f.appLE U O e).hom) :
    SmoothOfRelativeDimension 1 (f ∣_ V) := by
  choose U hU O hO e hXIntegral hQ using fun x : (f ⁻¹ᵁ V).toScheme => H x.1 x.2
  have hP : ∀ x, SmoothOfRelativeDimension 1 ((O x).ι ≫ f) := fun x => by
    have := smooth_resLE_of_standard_smooth f (U x) (O x) (hU x) (hO x) (e x) (hQ x)
    rw [← Scheme.Hom.resLE_comp_ι f (e x)]
    exact (inferInstance : SmoothOfRelativeDimension (1 + 0) (f.resLE (U x) (O x) (e x) ≫ (U x).ι))
  let g := fun x => (O x).ι ∣_ (f ⁻¹ᵁ V)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1)
    (fun x => (g x).opensRange) ?_ fun x => ?_
  · rw [eq_top_iff]
    rintro x -
    simp only [TopologicalSpace.Opens.mem_iSup]
    refine ⟨x, ⟨⟨x.1, hXIntegral x⟩, x.2⟩, ?_⟩
    apply Subtype.ext
    exact (morphismRestrict_base_coe (O x).ι (f ⁻¹ᵁ V) ⟨⟨x.1, hXIntegral x⟩, x.2⟩).trans rfl
  · rw [← IsOpenImmersion.isoOfRangeEq_inv_fac (g x) (g x).opensRange.ι (by simp),
      Category.assoc]
    refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
    have := IsZariskiLocalAtTarget.restrict (P := @SmoothOfRelativeDimension 1) (hP x) V
    rwa [morphismRestrict_comp] at this


theorem exists_standard_smooth_chart (hS : SmoothLocusOfJacobianDerivation) (hC : SmoothLocusProperties) (Φ : NodalFamily2)
    (z : Φ.X) (hz : Φ.IsSmoothAt2 z) :
    ∃ (U : Φ.T.Opens) (_ : IsAffineOpen U) (O : Φ.X.Opens) (_ : IsAffineOpen O)
      (e : O ≤ Φ.π ⁻¹ᵁ U), z ∈ O ∧
        IsStandardSmoothOfRelativeDimension 1 (Φ.π.appLE U O e).hom := by
  obtain ⟨χ, hChi2⟩ := Φ.exists_chart_containing z
  obtain ⟨a, ha⟩ := ((hC Φ).2.2 χ z hChi2).mp hz
  have hmem : ∀ b : Γ(Φ.X, χ.U), z ∈ Φ.X.basicOpen b ↔
      b ∉ (χ.affine.primeIdealOf ⟨z, hChi2⟩).asIdeal := fun b => by
    have e1 := SetLike.ext_iff.mp (χ.affine.fromSpec_preimage_basicOpen b)
      (χ.affine.primeIdealOf ⟨z, hChi2⟩)
    have e2 : χ.affine.fromSpec (χ.affine.primeIdealOf ⟨z, hChi2⟩) ∈ Φ.X.basicOpen b ↔
        χ.affine.primeIdealOf ⟨z, hChi2⟩ ∈ PrimeSpectrum.basicOpen b := e1
    rw [χ.affine.fromSpec_primeIdealOf] at e2
    exact e2.trans (PrimeSpectrum.mem_basicOpen _ _)
  obtain ⟨r, hr, hOff2⟩ := hS χ.A χ.B χ.δ χ.dualising _
    (χ.affine.primeIdealOf ⟨z, hChi2⟩).isPrime ⟨a, (hmem _).mp ha⟩
  refine ⟨χ.V, χ.affineV, _, χ.affine.basicOpen r, (Φ.X.basicOpen_le r).trans χ.le,
    (hmem r).mpr hr, ?_⟩
  let _ : Algebra χ.B Γ(Φ.X, Φ.X.basicOpen r) :=
    (Φ.X.presheaf.map (homOfLE (Φ.X.basicOpen_le r)).op).hom.toAlgebra
  have : IsLocalization.Away r Γ(Φ.X, Φ.X.basicOpen r) := χ.affine.isLocalization_basicOpen r
  have key := standardSmooth_comp_localization_away (A := χ.A) (C := Γ(Φ.X, Φ.X.basicOpen r)) r hOff2
  have heq : (Φ.π.appLE χ.V (Φ.X.basicOpen r) ((Φ.X.basicOpen_le r).trans χ.le)).hom =
      (algebraMap χ.B Γ(Φ.X, Φ.X.basicOpen r)).comp (algebraMap χ.A χ.B) := by
    rw [← Scheme.Hom.appLE_map _ χ.le (homOfLE (Φ.X.basicOpen_le r)).op]
    rfl
  rw [heq]
  exact key

end LocalAnalysis

theorem smooth_restriction_step : SmoothRestrictionStep := by
  intro _ hS hC Φ V hV
  refine smooth_restrict_of_local_charts Φ.π V fun x hx => ?_
  exact exists_standard_smooth_chart hS hC Φ x (hV _ hx x rfl)

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
