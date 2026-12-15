/- Reading edition
Describes coordinate blowup charts algebraically: computes pulled-back coordinates and
coordinate ideals, and shows that over an affine pullback square the chart ring is a
polynomial quotient by explicit linear relations.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartIdealTransforms
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace CoordinateBlowupChart

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : JacobianChart p U m} {S : Finset (Fin m)} {s : Fin m}

private theorem commRingCat_comp_apply {R₁ R₂ R₃ : CommRingCat.{u}} (a : R₁ ⟶ R₂)
    (b : R₂ ⟶ R₃) (x : R₁) : (a ≫ b).hom x = b.hom (a.hom x) := rfl

private theorem appTop_comp_apply {A B C : Scheme.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)
    (t : Γ(C, ⊤)) :
    ((φ ≫ ψ).appTop).hom t = (φ.appTop).hom ((ψ.appTop).hom t) := rfl

private theorem presheaf_map_eq_of_parallel3 {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B : (TopologicalSpace.Opens T)ᵒᵖ} (α β : A ⟶ B) : F.map α = F.map β := by
  rw [Quiver.Hom.unop_inj (Subsingleton.elim α.unop β.unop)]

private theorem presheaf_map_comp_eq {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B C : (TopologicalSpace.Opens T)ᵒᵖ} (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) :
    F.map a ≫ F.map b = F.map c := by
  rw [← F.map_comp]
  exact presheaf_map_eq_of_parallel3 F _ c

private theorem top_le_preimage_self {Y : Scheme.{u}} (W : Y.Opens) :
    (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := by
  intro x _
  exact x.2

private theorem top_le_preimage_top {Y Y₁ : Scheme.{u}} (g : Y₁ ⟶ Y) :
    (⊤ : Y₁.Opens) ≤ g ⁻¹ᵁ (⊤ : Y.Opens) := by
  simp

private theorem topIso_inv_eq_appLE {Y : Scheme.{u}} (W : Y.Opens) :
    W.topIso.inv = W.ι.appLE W ⊤ (top_le_preimage_self W) := by
  simp [Scheme.Hom.appLE]
  exact (presheaf_map_comp_eq Y.presheaf _ _ _).symm

private theorem appLE_congr_hom {Y Y₁ : Scheme.{u}} (g₁ g₂ : Y₁ ⟶ Y) (h : g₁ = g₂)
    (W : Y.Opens) (V : Y₁.Opens) (e₁ : V ≤ g₁ ⁻¹ᵁ W) (e₂ : V ≤ g₂ ⁻¹ᵁ W) :
    g₁.appLE W V e₁ = g₂.appLE W V e₂ := by
  subst h
  rfl

private theorem appLE_comp_topIso_inv {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    f.appLE W V hV ≫ V.topIso.inv = W.topIso.inv ≫ (f.resLE W V hV).appTop := by
  have happ : (f.resLE W V hV).appTop
      = (f.resLE W V hV).appLE ⊤ ⊤ (top_le_preimage_top (f.resLE W V hV)) :=
    (Scheme.Hom.appLE_eq_app (f.resLE W V hV)).symm
  rw [topIso_inv_eq_appLE, topIso_inv_eq_appLE, happ,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr_hom (V.ι ≫ f) (f.resLE W V hV ≫ W.ι) (by simp) W ⊤ _ _

private theorem topIso_hom_comp_appLE {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    W.topIso.hom ≫ f.appLE W V hV = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
  have h := appLE_comp_topIso_inv f W V hV
  calc W.topIso.hom ≫ f.appLE W V hV
      = W.topIso.hom ≫ (f.appLE W V hV ≫ V.topIso.inv) ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = W.topIso.hom ≫ (W.topIso.inv ≫ (f.resLE W V hV).appTop) ≫ V.topIso.hom := by rw [h]
    _ = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem appLE_topIso_hom_apply {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (y : Γ(W.toScheme, ⊤)) :
    (f.appLE W V hV).hom (W.topIso.hom.hom y)
      = V.topIso.hom.hom ((f.resLE W V hV).appTop.hom y) := by
  have h2 : (W.topIso.hom ≫ f.appLE W V hV).hom y
      = ((f.resLE W V hV).appTop ≫ V.topIso.hom).hom y := by
    rw [topIso_hom_comp_appLE f W V hV]
  rw [commRingCat_comp_apply, commRingCat_comp_apply] at h2
  exact h2

private theorem topIso_inv_appLE_apply {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y) (W : Y.Opens)
    (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (a : Γ(Y, W)) :
    V.topIso.inv.hom ((f.appLE W V hV).hom a)
      = ((f.resLE W V hV).appTop).hom (W.topIso.inv.hom a) := by
  have h := appLE_comp_topIso_inv f W V hV
  have h2 := congrArg (fun φ : Γ(Y, W) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom φ a) h
  rw [commRingCat_comp_apply, commRingCat_comp_apply] at h2
  exact h2

theorem restrictIdeal_comap (B : CoordinateBlowupChart π c S s) (D : X.IdealSheafData) :
    restrictIdeal2 (D.comap π) B.domain =
      (restrictIdeal2 D U).comap (π.resLE U B.domain B.domainLePreimage) := by
  rw [restrict_ideal_eq_comap, restrict_ideal_eq_comap,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    AlgebraicGeometry.Scheme.Hom.resLE_comp_ι]

theorem restrict_exceptional_eq_coord_ideal (B : CoordinateBlowupChart π c S s)
    (Z : X.IdealSheafData) (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) :
    restrictIdeal2 (exceptionalIdeal π Z) B.domain = B.chart2.coordinateIdeal {s} := by
  have h1 := restrictIdeal_comap B Z
  rw [exceptional_ideal_eq_comap, h1, hDataZ]
  exact chart_comap_coordinate_center_ideal c B.chart2 (π.resLE U B.domain B.domainLePreimage) B.comm hs

theorem restrict_comap_coord_ideal_mem_center (B : CoordinateBlowupChart π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : restrictIdeal2 D U = c.coordinateIdeal {j}) :
    restrictIdeal2 (D.comap π) B.domain =
      B.chart2.coordinateIdeal {j} * B.chart2.coordinateIdeal {s} := by
  rw [restrictIdeal_comap B D, hD]
  exact chart_comap_coordinate_ideal_mem_ne c B.chart2
    (π.resLE U B.domain B.domainLePreimage) B.comm j hj hjs

theorem restrict_comap_coord_ideal_self (B : CoordinateBlowupChart π c S s)
    (D : X.IdealSheafData) (hD : restrictIdeal2 D U = c.coordinateIdeal {s}) :
    restrictIdeal2 (D.comap π) B.domain = B.chart2.coordinateIdeal {s} := by
  rw [restrictIdeal_comap B D, hD]
  exact chart_comap_coordinate_ideal_pivot c B.chart2
    (π.resLE U B.domain B.domainLePreimage) B.comm

theorem restrict_comap_coord_ideal_not_mem (B : CoordinateBlowupChart π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∉ S)
    (hD : restrictIdeal2 D U = c.coordinateIdeal {j}) :
    restrictIdeal2 (D.comap π) B.domain = B.chart2.coordinateIdeal {j} := by
  rw [restrictIdeal_comap B D, hD]
  exact chart_comap_coordinate_ideal_not_mem c B.chart2
    (π.resLE U B.domain B.domainLePreimage) B.comm j hj

theorem restrict_comap_top (B : CoordinateBlowupChart π c S s)
    (D : X.IdealSheafData) (hD : restrictIdeal2 D U = ⊤) :
    restrictIdeal2 (D.comap π) B.domain = ⊤ := by
  rw [restrictIdeal_comap B D, hD, Scheme.IdealSheafData.comap_top]

theorem appLE_coord_mem_center (B : CoordinateBlowupChart π c S s) (i : Fin m)
    (hi : i ∈ S) (his : i ≠ s) :
    (π.appLE U B.domain B.domainLePreimage).hom (c.coord2 i) =
      B.chart2.coord2 i * B.chart2.coord2 s := by
  have h0 : ((B.chart2.map ≫ coordinateBlowupChartMap k m S s).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
      = ((π.resLE U B.domain B.domainLePreimage ≫ c.map).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) :=
    congrArg (fun φ : B.domain.toScheme ⟶ affineCoordinateSpace k m =>
      (φ.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) B.comm
  rw [appTop_comp_apply, appTop_comp_apply,
    blowup_chart_map_coord_mem_ne k m S s i hi his, map_mul] at h0
  have hAux := h0.symm
  rw [JacobianChart.coord_def c i, JacobianChart.coord_def B.chart2 i, JacobianChart.coord_def B.chart2 s,
    appLE_topIso_hom_apply π U B.domain B.domainLePreimage, hAux, map_mul]

theorem appLE_coord_self (B : CoordinateBlowupChart π c S s) :
    (π.appLE U B.domain B.domainLePreimage).hom (c.coord2 s) = B.chart2.coord2 s := by
  have h1 : (coordinateBlowupChartMap k m S s).appTop ≫ B.chart2.map.appTop
      = c.map.appTop ≫ (π.resLE U B.domain B.domainLePreimage).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ affineCoordinateSpace k m => (φ.appTop).hom z) B.comm
  have h2 : B.chart2.map.appTop.hom
        ((coordinateBlowupChartMap k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.domainLePreimage).appTop.hom
          (c.map.appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))) := by
    have h3 : ((coordinateBlowupChartMap k m S s).appTop ≫ B.chart2.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))
        = (c.map.appTop ≫ (π.resLE U B.domain B.domainLePreimage).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))) := by
      rw [h1]
    exact h3
  rw [blowup_chart_map_coord_pivot] at h2
  rw [JacobianChart.coord_def c s, JacobianChart.coord_def B.chart2 s, h2]
  exact appLE_topIso_hom_apply π U B.domain B.domainLePreimage _

theorem appLE_coord_not_mem (B : CoordinateBlowupChart π c S s) (i : Fin m) (hi : i ∉ S) :
    (π.appLE U B.domain B.domainLePreimage).hom (c.coord2 i) = B.chart2.coord2 i := by
  have hcomm : (coordinateBlowupChartMap k m S s).appTop ≫ (B.chart2.map).appTop
      = (c.map).appTop ≫ (π.resLE U B.domain B.domainLePreimage).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ affineCoordinateSpace k m => (φ.appTop).hom z) B.comm
  have hx : (B.chart2.map).appTop.hom
        ((coordinateBlowupChartMap k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.domainLePreimage).appTop.hom
        ((c.map).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) := by
    have h2 : ((coordinateBlowupChartMap k m S s).appTop ≫ (B.chart2.map).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
        = ((c.map).appTop ≫ (π.resLE U B.domain B.domainLePreimage).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) := by
      rw [hcomm]
    rw [commRingCat_comp_apply, commRingCat_comp_apply] at h2
    exact h2
  rw [blowup_chart_map_coord_not_mem k m S s i hi] at hx
  simp only [JacobianChart.coord_def]
  rw [hx]
  exact appLE_topIso_hom_apply π U B.domain B.domainLePreimage _

theorem appLE_coord_eq_ite (B : CoordinateBlowupChart π c S s) (i : Fin m) :
    (π.appLE U B.domain B.domainLePreimage).hom (c.coord2 i) =
      if i ∈ S ∧ i ≠ s then B.chart2.coord2 i * B.chart2.coord2 s else B.chart2.coord2 i := by
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h]
    exact B.appLE_coord_mem_center i h.1 h.2
  · rw [if_neg h]
    by_cases hi : i ∈ S
    · have his2 : i = s := by
        by_contra hNonzero
        exact h ⟨hi, hNonzero⟩
      rw [his2]
      exact B.appLE_coord_self
    · exact B.appLE_coord_not_mem i hi

theorem appLE_polyCoord_eq_ite (B : CoordinateBlowupChart π c S s) (i : Fin m) :
    (π.appLE U B.domain B.domainLePreimage).hom
        (c.polynomialMap (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)))) =
      if i ∈ S ∧ i ≠ s then B.chart2.coord2 i * B.chart2.coord2 s else B.chart2.coord2 i := by
  rw [JacobianChart.polynomial_map_X]
  exact B.appLE_coord_eq_ite i

def evalHom13 (B : CoordinateBlowupChart π c S s) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+* Γ(X₁, B.domain) :=
  MvPolynomial.eval₂Hom (π.appLE U B.domain B.domainLePreimage).hom
    (fun i : ULift.{u} (Fin m) => B.chart2.coord2 i.down)

theorem evalHom_def (B : CoordinateBlowupChart π c S s) :
    B.evalHom13 = MvPolynomial.eval₂Hom (π.appLE U B.domain B.domainLePreimage).hom
      (fun i : ULift.{u} (Fin m) => B.chart2.coord2 i.down) := rfl

theorem evalHom_C (B : CoordinateBlowupChart π c S s) (a : Γ(X, U)) :
    B.evalHom13 (MvPolynomial.C a) = (π.appLE U B.domain B.domainLePreimage).hom a := by
  simp [evalHom13]

theorem evalHom_X (B : CoordinateBlowupChart π c S s) (i : Fin m) :
    B.evalHom13 (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) = B.chart2.coord2 i := by
  simp [evalHom13]

def chartRelation (_B : CoordinateBlowupChart π c S s) (i : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) :=
  (if i ∈ S ∧ i ≠ s then
      MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
        MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
    else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) - MvPolynomial.C (c.coord2 i)

theorem chartRelation_def (B : CoordinateBlowupChart π c S s) (i : Fin m) :
    B.chartRelation i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
            MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
        else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) -
        MvPolynomial.C (c.coord2 i) := rfl

theorem evalHom_chartRelation (B : CoordinateBlowupChart π c S s) (i : Fin m) :
    B.evalHom13 (B.chartRelation i) = 0 := by
  rw [chartRelation_def]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, evalHom_X, evalHom_X, evalHom_C, B.appLE_coord_eq_ite i,
      if_pos h, sub_self]
  · rw [if_neg h, map_sub, evalHom_X, evalHom_C, B.appLE_coord_eq_ite i, if_neg h, sub_self]

theorem evalHom_eq_zero_of_mem_span (B : CoordinateBlowupChart π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
    (ha : a ∈ Ideal.span (Set.range B.chartRelation)) : B.evalHom13 a = 0 := by
  have h : Ideal.span (Set.range B.chartRelation) ≤ RingHom.ker B.evalHom13 := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (B.evalHom_chartRelation i)
  exact RingHom.mem_ker.mp (h ha)

def quotientHom2 (B : CoordinateBlowupChart π c S s) :
    (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.chartRelation)) →+*
      Γ(X₁, B.domain) :=
  Ideal.Quotient.lift (Ideal.span (Set.range B.chartRelation)) B.evalHom13
    B.evalHom_eq_zero_of_mem_span

theorem quotientHom_mk (B : CoordinateBlowupChart π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    B.quotientHom2 (Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation)) a) = B.evalHom13 a := rfl

private theorem iso_inv_hom_apply {R T : CommRingCat.{u}} (e : R ≅ T) (x : R) :
    e.inv.hom (e.hom.hom x) = x := by
  have h := congrArg (fun φ : R ⟶ R => CommRingCat.Hom.hom φ x) e.hom_inv_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private theorem iso_hom_inv_apply {R T : CommRingCat.{u}} (e : R ≅ T) (x : T) :
    e.hom.hom (e.inv.hom x) = x := by
  have h := congrArg (fun φ : T ⟶ T => CommRingCat.Hom.hom φ x) e.inv_hom_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private def polyGammaIso (k : Type u) [Field k] (m : ℕ) :
    CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) ≅ Γ(affineCoordinateSpace k m, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).symm ≪≫
    Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op

private theorem polyGammaIso_hom_apply (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    (polyGammaIso k m).hom.hom x = affineSpacePolynomialMap k m x := rfl

private theorem polyGammaIso_hom_X (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u} (Fin m)) :
    (polyGammaIso k m).hom.hom (MvPolynomial.X i)
      = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have hBoxEq : ∀ x : Γ(affineCoordinateSpace k m, ⊤),
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop).hom x) = x := by
    intro x
    exact iso_hom_inv_apply
      (Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op) x
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of k) i
  have h2 : (polyGammaIso k m).hom.hom (MvPolynomial.X i)
      = ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv).hom
          (MvPolynomial.X i)) := rfl
  rw [h2, ← h, hBoxEq]

private theorem specIso_comp_C_eq_projection (k : Type u) [Field k] (m : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) =
      affineSpaceProjection2 k m := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv ≫
      affineSpaceProjection2 k m =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]

private theorem polyGammaIso_hom_C (k : Type u) [Field k] (m : ℕ) (a : k) :
    (polyGammaIso k m).hom.hom (MvPolynomial.C a)
      = ((affineSpaceProjection2 k m).appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom a) := by
  have h0 : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k))).appTop ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (affineSpaceProjection2 k m).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : affineCoordinateSpace k m ⟶ Spec (CommRingCat.of k) =>
      (φ.appTop).hom z) (specIso_comp_C_eq_projection k m)
  have key : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (affineSpaceProjection2 k m).appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, h0]
  have e1 : (polyGammaIso k m).hom.hom (MvPolynomial.C a)
      = ((CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
            (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom a := rfl
  rw [e1, key]
  rfl

private theorem gamma_hom_ext (k : Type u) [Field k] (m : ℕ) {T : CommRingCat.{u}}
    (u v : Γ(affineCoordinateSpace k m, ⊤) ⟶ T)
    (hτ : ∀ t : Γ(Spec (CommRingCat.of k), ⊤),
      u.hom (((affineSpaceProjection2 k m).appTop).hom t)
        = v.hom (((affineSpaceProjection2 k m).appTop).hom t))
    (hc : ∀ j : Fin m,
      u.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
        = v.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :
    u = v := by
  have key : ∀ w : MvPolynomial (ULift.{u} (Fin m)) k,
      u.hom ((polyGammaIso k m).hom.hom w) = v.hom ((polyGammaIso k m).hom.hom w) := by
    intro w
    refine MvPolynomial.induction_on
      (motive := fun z : MvPolynomial (ULift.{u} (Fin m)) k =>
        u.hom ((polyGammaIso k m).hom.hom z) = v.hom ((polyGammaIso k m).hom.hom z))
      w (fun a => ?_) (fun q r hq hr => ?_) (fun q i hq => ?_)
    · rw [polyGammaIso_hom_C]
      exact hτ _
    · simp only [map_add]
      rw [hq, hr]
    · obtain ⟨j⟩ := i
      simp only [map_mul]
      rw [hq, polyGammaIso_hom_X, hc j]
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  have h := key ((polyGammaIso k m).inv.hom z)
  rwa [iso_hom_inv_apply] at h

private theorem chartMap_appTop_projection (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    ((coordinateBlowupChartMap k m S s).appTop).hom (((affineSpaceProjection2 k m).appTop).hom t)
      = ((affineSpaceProjection2 k m).appTop).hom t := by
  have h : ((coordinateBlowupChartMap k m S s ≫ affineSpaceProjection2 k m).appTop).hom t
      = ((affineSpaceProjection2 k m).appTop).hom t :=
    congrArg (fun φ : affineCoordinateSpace k m ⟶ Spec (CommRingCat.of k) => (φ.appTop).hom t)
      (blowup_chart_map_comp_projection k m S s)
  rw [appTop_comp_apply] at h
  exact h

private theorem chart_comp_chartMap_appTop (B : CoordinateBlowupChart π c S s) (z : Γ(affineCoordinateSpace k m, ⊤)) :
    (B.chart2.map.appTop).hom (((coordinateBlowupChartMap k m S s).appTop).hom z)
      = ((π.resLE U B.domain B.domainLePreimage).appTop).hom ((c.map.appTop).hom z) := by
  have h : ((B.chart2.map ≫ coordinateBlowupChartMap k m S s).appTop).hom z
      = ((π.resLE U B.domain B.domainLePreimage ≫ c.map).appTop).hom z :=
    congrArg (fun φ : B.domain.toScheme ⟶ affineCoordinateSpace k m => (φ.appTop).hom z) B.comm
  rw [appTop_comp_apply, appTop_comp_apply] at h
  exact h

private theorem topIso_chart_projection_eq_baseRingHom {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)}
    {W : Y.Opens} (d : JacobianChart q W m) (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    W.topIso.hom.hom ((d.map.appTop).hom (((affineSpaceProjection2 k m).appTop).hom t))
      = baseRingHom2 k q W (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
  have ha : affineSpacePolynomialMap k m
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((affineSpaceProjection2 k m).appTop).hom t := by
    rw [← polyGammaIso_hom_apply k m, polyGammaIso_hom_C, iso_inv_hom_apply]
  rw [← ha]
  exact JacobianChart.polynomial_map_C d _

private def constToQuotient (B : CoordinateBlowupChart π c S s) :
    Γ(X, U) →+*
      (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.chartRelation)) :=
  (Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation))).comp MvPolynomial.C

private theorem constToQuotient_apply (B : CoordinateBlowupChart π c S s) (y : Γ(X, U)) :
    constToQuotient B y = Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation)) (MvPolynomial.C y) := rfl

private theorem quotientHom_constToQuotient (B : CoordinateBlowupChart π c S s) (y : Γ(X, U)) :
    B.quotientHom2 (constToQuotient B y) = (π.appLE U B.domain B.domainLePreimage).hom y := by
  rw [constToQuotient_apply, quotientHom_mk, evalHom_C]

private def affineToQuotient (B : CoordinateBlowupChart π c S s) :
    Γ(affineCoordinateSpace k m, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.chartRelation)) :=
  CommRingCat.ofHom
    ((MvPolynomial.eval₂Hom ((constToQuotient B).comp (baseRingHom2 k p U))
        (fun i : ULift.{u} (Fin m) =>
          Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation)) (MvPolynomial.X i))).comp
      (polyGammaIso k m).inv.hom)

private def openToQuotient (B : CoordinateBlowupChart π c S s) :
    Γ(U.toScheme, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.chartRelation)) :=
  CommRingCat.ofHom ((constToQuotient B).comp (U.topIso.hom.hom))

private theorem openToQuotient_apply (B : CoordinateBlowupChart π c S s) (y : Γ(U.toScheme, ⊤)) :
    (openToQuotient B).hom y
      = Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation))
        (MvPolynomial.C (U.topIso.hom.hom y)) := rfl

private theorem affineToQuotient_coord (B : CoordinateBlowupChart π c S s) (j : Fin m) :
    (affineToQuotient B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation))
        (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) := by
  have h : (polyGammaIso k m).inv.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) := by
    rw [← polyGammaIso_hom_X k m (ULift.up j : ULift.{u} (Fin m)), iso_inv_hom_apply]
  have h2 : (affineToQuotient B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = (MvPolynomial.eval₂Hom ((constToQuotient B).comp (baseRingHom2 k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation)) (MvPolynomial.X i)))
        ((polyGammaIso k m).inv.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_X']

private theorem affineToQuotient_projection (B : CoordinateBlowupChart π c S s)
    (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    (affineToQuotient B).hom (((affineSpaceProjection2 k m).appTop).hom t)
      = constToQuotient B (baseRingHom2 k p U
          (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t)) := by
  have ha : (polyGammaIso k m).hom.hom
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((affineSpaceProjection2 k m).appTop).hom t := by
    rw [polyGammaIso_hom_C, iso_inv_hom_apply]
  have h : (polyGammaIso k m).inv.hom (((affineSpaceProjection2 k m).appTop).hom t)
      = MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
    rw [← ha, iso_inv_hom_apply]
  have h2 : (affineToQuotient B).hom (((affineSpaceProjection2 k m).appTop).hom t)
      = (MvPolynomial.eval₂Hom ((constToQuotient B).comp (baseRingHom2 k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation)) (MvPolynomial.X i)))
        ((polyGammaIso k m).inv.hom (((affineSpaceProjection2 k m).appTop).hom t)) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_C]
  rfl

private theorem openToQuotient_chart_coord (B : CoordinateBlowupChart π c S s) (j : Fin m) :
    (openToQuotient B).hom
        ((c.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation))
        (MvPolynomial.C (c.coord2 j)) := by
  rw [openToQuotient_apply, ← JacobianChart.coord_def c j]

private theorem quotient_mk_monomial_eq_C (B : CoordinateBlowupChart π c S s) (j : Fin m) :
    Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation))
        ((if j ∈ S ∧ j ≠ s then
            MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) *
              MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
          else MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) :
            MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation))
        (MvPolynomial.C (c.coord2 j)) := by
  have h : Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation)) (B.chartRelation j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  rw [chartRelation_def, map_sub, sub_eq_zero] at h
  exact h

private theorem chartMap_square_commutes (B : CoordinateBlowupChart π c S s) :
    (coordinateBlowupChartMap k m S s).appTop ≫ affineToQuotient B = c.map.appTop ≫ openToQuotient B := by
  refine gamma_hom_ext k m _ _ (fun t => ?_) (fun j => ?_)
  · rw [commRingCat_comp_apply, commRingCat_comp_apply, chartMap_appTop_projection,
      affineToQuotient_projection, openToQuotient_apply, topIso_chart_projection_eq_baseRingHom c t]
    rfl
  · rw [commRingCat_comp_apply, commRingCat_comp_apply, openToQuotient_chart_coord]
    by_cases hjMem12 : j ∈ S
    · by_cases hjs : j = s
      · subst hjs
        rw [blowup_chart_map_coord_pivot, affineToQuotient_coord]
        have hrel := quotient_mk_monomial_eq_C B j
        rw [if_neg (by simp)] at hrel
        exact hrel
      · rw [blowup_chart_map_coord_mem_ne k m S s j hjMem12 hjs, map_mul, affineToQuotient_coord,
          affineToQuotient_coord, ← map_mul]
        have hrel := quotient_mk_monomial_eq_C B j
        rw [if_pos ⟨hjMem12, hjs⟩] at hrel
        exact hrel
    · rw [blowup_chart_map_coord_not_mem k m S s j hjMem12, affineToQuotient_coord]
      have hrel := quotient_mk_monomial_eq_C B j
      rw [if_neg (by tauto)] at hrel
      exact hrel

private theorem quotientHom_bijective_aux (B : CoordinateBlowupChart π c S s)
    (hU : IsAffineOpen U)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    Function.Bijective B.quotientHom2 := by
  have hAffine2 : IsAffine U.toScheme := hU
  have hAffinePre : IsAffine (CategoryTheory.Limits.pullback (coordinateBlowupChartMap k m S s) c.map) :=
    inferInstance
  have hDomainAffine : IsAffine B.domain.toScheme := IsAffine.of_isIso hB.isoPullback.hom
  have HP : IsPushout (coordinateBlowupChartMap k m S s).appTop c.map.appTop B.chart2.map.appTop
      (π.resLE U B.domain B.domainLePreimage).appTop :=
    AlgebraicGeometry.isPushout_appTop_of_isPullback hB
  obtain ⟨Δ, hinl, hinr⟩ :
      ∃ Δ : Γ(B.domain.toScheme, ⊤) ⟶
          CommRingCat.of
            (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.chartRelation)),
        B.chart2.map.appTop ≫ Δ = affineToQuotient B ∧
          (π.resLE U B.domain B.domainLePreimage).appTop ≫ Δ = openToQuotient B :=
    ⟨HP.desc (affineToQuotient B) (openToQuotient B) (chartMap_square_commutes B),
      HP.inl_desc _ _ _, HP.inr_desc _ _ _⟩
  have hDeltaChart : ∀ z, Δ.hom ((B.chart2.map.appTop).hom z) = (affineToQuotient B).hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) hinl
    rw [commRingCat_comp_apply] at h
    exact h
  have hDeltaRes : ∀ y, Δ.hom (((π.resLE U B.domain B.domainLePreimage).appTop).hom y)
      = (openToQuotient B).hom y := by
    intro y
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ y) hinr
    rw [commRingCat_comp_apply] at h
    exact h
  have hMapAux : Δ ≫ CommRingCat.ofHom B.quotientHom2 = B.domain.topIso.hom := by
    refine HP.hom_ext ?_ ?_
    · rw [← Category.assoc, hinl]
      refine gamma_hom_ext k m _ _ (fun t => ?_) (fun j => ?_)
      · rw [commRingCat_comp_apply, commRingCat_comp_apply, affineToQuotient_projection,
          ← topIso_chart_projection_eq_baseRingHom c t, CommRingCat.hom_ofHom, quotientHom_constToQuotient,
          appLE_topIso_hom_apply π U B.domain B.domainLePreimage,
          ← chart_comp_chartMap_appTop B (((affineSpaceProjection2 k m).appTop).hom t),
          chartMap_appTop_projection]
      · rw [commRingCat_comp_apply, commRingCat_comp_apply, affineToQuotient_coord,
          CommRingCat.hom_ofHom, quotientHom_mk, evalHom_X, JacobianChart.coord_def B.chart2 j]
    · rw [← Category.assoc, hinr]
      refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
      rw [commRingCat_comp_apply, commRingCat_comp_apply, CommRingCat.hom_ofHom,
        openToQuotient_apply, quotientHom_mk, evalHom_C,
        appLE_topIso_hom_apply π U B.domain B.domainLePreimage]
  have hDeltaTop : ∀ z, B.quotientHom2 (Δ.hom z) = B.domain.topIso.hom.hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) hMapAux
    rw [commRingCat_comp_apply] at h
    exact h
  have hMulEq : (Δ.hom).comp ((B.domain.topIso.inv.hom).comp B.quotientHom2)
      = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext ?_
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [quotientHom_mk, evalHom_C, topIso_inv_appLE_apply, hDeltaRes, openToQuotient_apply,
        iso_hom_inv_apply]
    · obtain ⟨j⟩ := i
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [quotientHom_mk, evalHom_X, JacobianChart.coord_def B.chart2 j, iso_inv_hom_apply,
        hDeltaChart, affineToQuotient_coord]
  have hDeltaInv2 : ∀ q, Δ.hom (B.domain.topIso.inv.hom (B.quotientHom2 q)) = q := by
    intro q
    have h := RingHom.congr_fun hMulEq q
    simpa only [RingHom.comp_apply, RingHom.id_apply] using h
  refine ⟨fun x y hxy => ?_, fun y => ⟨Δ.hom (B.domain.topIso.inv.hom y), ?_⟩⟩
  · rw [← hDeltaInv2 x, ← hDeltaInv2 y, hxy]
  · rw [hDeltaTop, iso_hom_inv_apply]

theorem evalHom_surjective (B : CoordinateBlowupChart π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    Function.Surjective B.evalHom13 := by
  intro y
  obtain ⟨q, hq⟩ := (quotientHom_bijective_aux B hU hB).2 y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨a, hq⟩

theorem ker_evalHom_eq_span_relations (B : CoordinateBlowupChart π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    RingHom.ker B.evalHom13 = Ideal.span (Set.range B.chartRelation) := by
  refine le_antisymm ?_ ?_
  · intro a ha
    have h0 : B.quotientHom2 (Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation)) a) = 0 := by
      rw [quotientHom_mk]
      exact RingHom.mem_ker.mp ha
    have h1 : Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation)) a = 0 :=
      (quotientHom_bijective_aux B hU hB).1 (by rw [h0, map_zero])
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h1
  · intro a ha
    exact RingHom.mem_ker.mpr (B.evalHom_eq_zero_of_mem_span a ha)

theorem quotientHom_bijective (B : CoordinateBlowupChart π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    Function.Bijective B.quotientHom2 :=
  quotientHom_bijective_aux B hU hB

end CoordinateBlowupChart

end SchemeGeometry

end
