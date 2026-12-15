/- Reading edition
Constructs the polynomial algebra of sections on a Jacobian chart, verifies its coordinate
and scalar maps, and proves étaleness and coordinate ideal formulas on affine opens.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem comp_presheaf_map_map {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, Scheme.presheaf_map_eq_of_parallel X₁ (g₁ ≫ g₂) g₃]

private theorem app_top_comp_top_iso_hom {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (V : X₁.Opens)
    (hV : V ≤ f ⁻¹ᵁ (⊤ : Y₁.Opens)) :
    (V.ι ≫ f).appTop ≫ V.topIso.hom = f.appLE ⊤ V hV := by
  have hR : f.appLE ⊤ V hV = f.app ⊤ ≫ X₁.presheaf.map (homOfLE hV).op := rfl
  simp
  rw [hR]
  exact comp_presheaf_map_map _ _ _ _

theorem app_le_comp_top_iso_inv {X Y : Scheme.{u}} (f : X ⟶ Y) (V : X.Opens)
    (hV : V ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) :
    f.appLE ⊤ V hV ≫ V.topIso.inv = (V.ι ≫ f).appTop := by
  rw [← app_top_comp_top_iso_hom f V hV, Category.assoc, Iso.hom_inv_id, Category.comp_id]

def affineSpacePolynomialMap (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(affineCoordinateSpace k m, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

def JacobianChart.coord2 (c : JacobianChart p U m) (j : Fin m) : Γ(X, U) :=
  U.topIso.hom.hom
    (c.map.appTop.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))

theorem JacobianChart.coord_def (c : JacobianChart p U m) (j : Fin m) :
    c.coord2 j =
      U.topIso.hom.hom
        (c.map.appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :=
  rfl

def JacobianChart.polynomialMap (c : JacobianChart p U m) :
    MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, U) :=
  (U.topIso.hom.hom.comp c.map.appTop.hom).comp (affineSpacePolynomialMap k m)

theorem JacobianChart.polynomial_map_def (c : JacobianChart p U m) :
    c.polynomialMap = (U.topIso.hom.hom.comp c.map.appTop.hom).comp (affineSpacePolynomialMap k m) :=
  rfl

private theorem app_top_hom_inv_apply {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (Scheme.Hom.appTop e.hom).hom ((Scheme.Hom.appTop e.inv).hom x) = x := by
  have h : Scheme.Hom.appTop e.inv ≫ Scheme.Hom.appTop e.hom = 𝟙 Γ(A, ⊤) := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]
    simp
  have h2 := congrArg (fun f : Γ(A, ⊤) ⟶ Γ(A, ⊤) => CommRingCat.Hom.hom f x) h
  simpa using h2

private theorem spec_iso_inv_app_top_coord (K : Type u) [Field K] (n : ℕ) (j : Fin n) :
    ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin n)))
      = ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom
          (MvPolynomial.X (ULift.up j : ULift.{u} (Fin n))) := by
  exact AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) (ULift.up j)

private theorem affine_space_polynomial_map_X (K : Type u) [Field K] (n : ℕ) (j : Fin n) :
    affineSpacePolynomialMap K n (MvPolynomial.X (ULift.up j : ULift.{u} (Fin n)))
      = AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin n)) := by
  simp only [affineSpacePolynomialMap, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← spec_iso_inv_app_top_coord K n j]
  exact app_top_hom_inv_apply _ _

@[simp] theorem JacobianChart.polynomial_map_X (c : JacobianChart p U m) (j : Fin m) :
    c.polynomialMap (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.coord2 j := by
  rw [JacobianChart.polynomial_map_def, JacobianChart.coord_def]
  simp only [RingHom.comp_apply, affine_space_polynomial_map_X]

private theorem spec_iso_hom_comp_spec_map_C (K : Type u) [Field K] (n : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) =
      affineSpaceProjection2 K n := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      affineSpaceProjection2 K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]

theorem JacobianChart.polynomial_map_comp_C (c : JacobianChart p U m) :
    c.polynomialMap.comp (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) =
      baseRingHom2 k p U := by
  have hC : CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have key : CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop ≫
            c.map.appTop ≫ U.topIso.hom =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (le_preimage_top k p U) := by
    rw [← Category.assoc, hC, Category.assoc,
      ← Category.assoc _ _ (c.map.appTop ≫ U.topIso.hom), ← Scheme.Hom.comp_appTop,
      spec_iso_hom_comp_spec_map_C k m, ← Category.assoc _ _ U.topIso.hom,
      ← Scheme.Hom.comp_appTop, c.map_comp2, app_top_comp_top_iso_hom p U (le_preimage_top k p U)]
  have h := congrArg CommRingCat.Hom.hom key
  exact RingHom.ext fun x => DFunLike.congr_fun h x

theorem JacobianChart.polynomial_map_C (c : JacobianChart p U m) (a : k) :
    c.polynomialMap (MvPolynomial.C a) = baseRingHom2 k p U a :=
  DFunLike.congr_fun (JacobianChart.polynomial_map_comp_C c) a

theorem JacobianChart.polynomial_map_etale (c : JacobianChart p U m) (hU : IsAffineOpen U) :
    c.polynomialMap.Etale := by
  have hAffine2 : IsAffine U.toScheme := hU
  have hLimit : AlgebraicGeometry.Etale c.map := c.etale2
  have hAffineSpace : IsAffine (affineCoordinateSpace k m) := inferInstance
  have hMapAux : IsIso (Scheme.Hom.appTop
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom) :=
    inferInstanceAs (IsIso
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.app ⊤))
  have hEtaleRespectsIso : RingHom.RespectsIso @RingHom.Etale := RingHom.Etale.respectsIso
  have hMapEq12 : RingHom.Etale (Scheme.Hom.appTop c.map).hom :=
    AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine.mp c.etale2
  exact (hEtaleRespectsIso.cancel_left_isIso
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv)
      (Scheme.Hom.appTop (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Scheme.Hom.appTop c.map ≫ U.topIso.hom)).mpr
    ((hEtaleRespectsIso.cancel_left_isIso
        (Scheme.Hom.appTop (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom)
        (Scheme.Hom.appTop c.map ≫ U.topIso.hom)).mpr
      ((hEtaleRespectsIso.cancel_right_isIso (Scheme.Hom.appTop c.map) U.topIso.hom).mpr hMapEq12))

@[reducible] def JacobianChart.algebra (c : JacobianChart p U m) :
    Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
  c.polynomialMap.toAlgebra

theorem JacobianChart.algebra_map_eq_polynomial_map (c : JacobianChart p U m) :
    @algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra = c.polynomialMap :=
  rfl

theorem JacobianChart.algebra_etale (c : JacobianChart p U m) (hU : IsAffineOpen U) :
    @Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra := by
  have h : c.polynomialMap.Etale := JacobianChart.polynomial_map_etale c hU
  exact h

theorem JacobianChart.algebra_formally_etale (c : JacobianChart p U m) (hU : IsAffineOpen U) :
    @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra := by
  have h := JacobianChart.algebra_etale c hU
  exact h.1

theorem JacobianChart.isScalarTower_fractionRing (c : JacobianChart p U m) :
    @IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
      (@Algebra.toSMul k (MvPolynomial (ULift.{u} (Fin m)) k) _ _ _)
      (@Algebra.toSMul (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra)
      (@Algebra.toSMul k Γ(X, U) _ _ (sectionAlgebra k p U)) := by
  let chartAlgebra : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let sectionsAlgebra : Algebra k Γ(X, U) := sectionAlgebra k p U
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  exact (JacobianChart.polynomial_map_C c x).symm

private theorem ideal_eq_of_map_top_iso_inv_eq {X₁ : Scheme.{u}} (V : X₁.Opens)
    {J₁ J₂ : Ideal Γ(X₁, V)}
    (hIndexJ : Ideal.map V.topIso.inv.hom J₁ = Ideal.map V.topIso.inv.hom J₂) : J₁ = J₂ := by
  have auxiliaryBlockCompatibility : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    ext x
    exact Iso.inv_hom_id_apply V.topIso x
  have key : ∀ J : Ideal Γ(X₁, V),
      Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom J) = J := by
    intro J
    rw [Ideal.map_map, auxiliaryBlockCompatibility, Ideal.map_id]
  rw [← key J₁, hIndexJ, key J₂]

private theorem inclusion_app_le_eq_top_iso_inv {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact Scheme.presheaf_map_eq_of_parallel X₁ _ _

theorem JacobianChart.ideal_eq_span_coords (c : JacobianChart p U m) (hU : IsAffineOpen U)
    (I : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal2 I U = c.coordinateIdeal S) :
    I.ideal ⟨U, hU⟩ = Ideal.span (c.coord2 '' (S : Set (Fin m))) := by
  have hAffine2 : IsAffine U.toScheme := hU
  have e : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := by
    intro x _
    exact x.2
  have hL : (restrictIdeal2 I U).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩
      = Ideal.map U.topIso.inv.hom (I.ideal ⟨U, hU⟩) := by
    rw [restrict_ideal_eq_comap, ← inclusion_app_le_eq_top_iso_inv U e]
    exact Scheme.IdealSheafData.comap_ideal_eq_map I U.ι ⟨U, hU⟩
      ⟨⊤, isAffineOpen_top U.toScheme⟩ e
  have hR : (c.coordinateIdeal S).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩
      = Ideal.map U.topIso.inv.hom (Ideal.span (c.coord2 '' (S : Set (Fin m)))) := by
    rw [JacobianChart.coordinate_ideal_eq_comap, Scheme.IdealSheafData.comap_ideal_top_eq_map,
      coordinate_subspace_ideal_eq, AlgebraicGeometry.Scheme.IdealSheafData.of_ideal_top_ideal_top,
      Ideal.map_span, Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
    refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
    exact (Iso.hom_inv_id_apply U.topIso _).symm
  have hfin : Ideal.map U.topIso.inv.hom (I.ideal ⟨U, hU⟩)
      = Ideal.map U.topIso.inv.hom (Ideal.span (c.coord2 '' (S : Set (Fin m)))) := by
    rw [← hL, ← hR, h]
  exact ideal_eq_of_map_top_iso_inv_eq U hfin

theorem JacobianChart.algebra_coord_eq_chart_coord (c : JacobianChart p U m) (j : Fin m) :
    @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c.algebra
      (ULift.up j : ULift.{u} (Fin m)) = c.coord2 j := by
  have h : c.polynomialMap (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.coord2 j :=
    JacobianChart.polynomial_map_X c j
  exact h

end SchemeGeometry
