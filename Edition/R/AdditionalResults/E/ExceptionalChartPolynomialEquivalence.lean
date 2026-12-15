/- Reading edition
Identifies the exceptional divisor ring on an affine coordinate blowup chart with a
polynomial ring over the center and computes the images of chart coordinates.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.C.CoordinateBlowupChartIdealTransforms
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : JacobianChart p U m} {S : Finset (Fin m)} {s : Fin m}

theorem coord_mem_center_ideal (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (i : Fin m) (hi : i ∈ S) :
    c.coord2 i ∈ Z.ideal ⟨U, hU⟩ := by
  rw [JacobianChart.ideal_eq_span_coords c hU Z S hDataZ]
  exact Ideal.subset_span (Set.mem_image_of_mem c.coord2 (Finset.mem_coe.mpr hi))

theorem coord_eq_zero_mod_center (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (i : Fin m) (hi : i ∈ S) :
    (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.coord2 i) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact coord_mem_center_ideal hU Z hDataZ i hi

theorem is_affine_open_of_chart_pullback (hU : IsAffineOpen U) (B : CoordinateBlowupChart π c S s)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    IsAffineOpen B.domain := by
  have hAffine2 : IsAffine U.toScheme := hU
  have hA : IsAffine (affineCoordinateSpace k m) := inferInstance
  have hP : IsAffine (Limits.pullback (coordinateBlowupChartMap k m S s) c.map) := inferInstance
  exact IsAffine.of_isIso hB.isoPullback.hom

private theorem center_maps_to_zero_mod_exceptional (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) :
    ∀ a ∈ Z.ideal ⟨U, hU⟩,
      ((Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s})).comp
          (π.appLE U B.domain B.domainLePreimage).hom) a = 0 := by
  have key : Ideal.span (c.coord2 '' (S : Set (Fin m))) ≤
      Ideal.comap (π.appLE U B.domain B.domainLePreimage).hom
        (Ideal.span {B.chart2.coord2 s}) := by
    rw [Ideal.span_le]
    rintro x ⟨i, hi, rfl⟩
    have hmem : (π.appLE U B.domain B.domainLePreimage).hom (c.coord2 i) ∈
        Ideal.span {B.chart2.coord2 s} := by
      by_cases his : i = s
      · subst his
        rw [CoordinateBlowupChart.appLE_coord_self B]
        exact Ideal.mem_span_singleton_self _
      · rw [CoordinateBlowupChart.appLE_coord_mem_center B i (Finset.mem_coe.mp hi) his]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact hmem
  intro a ha
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  rw [JacobianChart.ideal_eq_span_coords c hU Z S hDataZ] at ha
  exact Ideal.mem_comap.mp (key ha)

def centerToExceptionalHom (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (_hs : s ∈ S) :
    (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+* (Γ(X₁, B.domain) ⧸ Ideal.span {B.chart2.coord2 s}) :=
  Ideal.Quotient.lift (Z.ideal ⟨U, hU⟩)
    ((Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s})).comp
      (π.appLE U B.domain B.domainLePreimage).hom)
    (center_maps_to_zero_mod_exceptional hU Z hDataZ B)

theorem center_to_exceptional_hom_mk (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (a : Γ(X, U)) :
    centerToExceptionalHom hU Z hDataZ B hs ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) =
      (Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s}))
        ((π.appLE U B.domain B.domainLePreimage).hom a) :=
  rfl

def exceptionalEvalHom (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S) :
    MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
      (Γ(X₁, B.domain) ⧸ Ideal.span {B.chart2.coord2 s}) :=
  MvPolynomial.eval₂Hom (centerToExceptionalHom hU Z hDataZ B hs)
    (fun t => (Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s})) (B.chart2.coord2 t.1))

theorem exceptional_eval_hom_C (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (r : Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :
    exceptionalEvalHom hU Z hDataZ B hs (MvPolynomial.C r) = centerToExceptionalHom hU Z hDataZ B hs r :=
  MvPolynomial.eval₂Hom_C _ _ r

theorem exceptional_eval_hom_X (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (t : ↥(S.erase s)) :
    exceptionalEvalHom hU Z hDataZ B hs (MvPolynomial.X t) =
      (Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s})) (B.chart2.coord2 t.1) :=
  MvPolynomial.eval₂Hom_X' _ _ t

private def exceptionalCoordPolynomial (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : JacobianChart p U m) (coordSubset : Finset (Fin m)) (pivot6 : Fin m) (j : Fin m) :
    MvPolynomial ↥(coordSubset.erase pivot6) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  if h : j ∈ coordSubset.erase pivot6 then MvPolynomial.X ⟨j, h⟩
  else MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.coord2 j))

private theorem exceptional_coord_polynomial_of_mem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : JacobianChart p U m) (coordSubset : Finset (Fin m)) (pivot6 : Fin m) (j : Fin m)
    (h : j ∈ coordSubset.erase pivot6) :
    exceptionalCoordPolynomial hU Z cc coordSubset pivot6 j = MvPolynomial.X ⟨j, h⟩ :=
  dif_pos h

private theorem exceptional_coord_polynomial_of_notMem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : JacobianChart p U m) (coordSubset : Finset (Fin m)) (pivot6 : Fin m) (j : Fin m)
    (h : j ∉ coordSubset.erase pivot6) :
    exceptionalCoordPolynomial hU Z cc coordSubset pivot6 j =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.coord2 j)) :=
  dif_neg h

private def exceptionalSubstitution (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : JacobianChart p U m) (coordSubset : Finset (Fin m)) (pivot6 : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+*
      MvPolynomial ↥(coordSubset.erase pivot6) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
        MvPolynomial ↥(coordSubset.erase pivot6) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)).comp
      (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)))
    (fun i => exceptionalCoordPolynomial hU Z cc coordSubset pivot6 i.down)

private theorem exceptional_substitution_C (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : JacobianChart p U m) (coordSubset : Finset (Fin m)) (pivot6 : Fin m) (a : Γ(X, U)) :
    exceptionalSubstitution hU Z cc coordSubset pivot6 (MvPolynomial.C a) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem exceptional_substitution_X (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : JacobianChart p U m) (coordSubset : Finset (Fin m)) (pivot6 : Fin m) (j : Fin m) :
    exceptionalSubstitution hU Z cc coordSubset pivot6 (MvPolynomial.X (ULift.up j)) = exceptionalCoordPolynomial hU Z cc coordSubset pivot6 j :=
  MvPolynomial.eval₂Hom_X' _ _ (ULift.up j)

private theorem exceptional_substitution_relation (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (i : Fin m) :
    exceptionalSubstitution hU Z c S s (B.chartRelation i) = 0 := by
  have hpr : B.chartRelation i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i) * MvPolynomial.X (ULift.up s)
        else MvPolynomial.X (ULift.up i)) - MvPolynomial.C (c.coord2 i) := rfl
  have hNotMemErase : s ∉ S.erase s := fun hc => (Finset.mem_erase.mp hc).1 rfl
  rw [hpr]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, exceptional_substitution_X, exceptional_substitution_X, exceptional_substitution_C,
      exceptional_coord_polynomial_of_notMem hU Z c S s s hNotMemErase,
      coord_eq_zero_mod_center hU Z hDataZ s hs, coord_eq_zero_mod_center hU Z hDataZ i h.1, map_zero,
      mul_zero, sub_zero]
  · have hnot : i ∉ S.erase s := fun hc =>
      h ⟨(Finset.mem_erase.mp hc).2, (Finset.mem_erase.mp hc).1⟩
    rw [if_neg h, map_sub, exceptional_substitution_X, exceptional_substitution_C,
      exceptional_coord_polynomial_of_notMem hU Z c S s i hnot, sub_self]

private theorem exceptional_substitution_span_eq_zero (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S) :
    ∀ a ∈ Ideal.span (Set.range B.chartRelation), exceptionalSubstitution hU Z c S s a = 0 := by
  have hsub : Ideal.span (Set.range B.chartRelation) ≤ RingHom.ker (exceptionalSubstitution hU Z c S s) := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    exact exceptional_substitution_relation hU Z hDataZ B hs i
  intro a ha
  exact RingHom.mem_ker.mp (hsub ha)

private def chartToPolynomialHom (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    Γ(X₁, B.domain) →+* MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (Ideal.Quotient.lift (Ideal.span (Set.range B.chartRelation)) (exceptionalSubstitution hU Z c S s)
      (exceptional_substitution_span_eq_zero hU Z hDataZ B hs)).comp
    (RingEquiv.ofBijective B.quotientHom2 (B.quotientHom_bijective hU hB)).symm.toRingHom

private theorem chart_to_polynomial_hom_eval (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map)
    (f : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    chartToPolynomialHom hU Z hDataZ B hs hB (B.evalHom13 f) = exceptionalSubstitution hU Z c S s f := by
  have h1 : (RingEquiv.ofBijective B.quotientHom2 (B.quotientHom_bijective hU hB)).symm
      (B.evalHom13 f) = (Ideal.Quotient.mk (Ideal.span (Set.range B.chartRelation))) f := by
    apply (RingEquiv.ofBijective B.quotientHom2 (B.quotientHom_bijective hU hB)).injective
    rw [RingEquiv.apply_symm_apply]
    exact (CoordinateBlowupChart.quotientHom_mk B f).symm
  have h2 : chartToPolynomialHom hU Z hDataZ B hs hB (B.evalHom13 f)
      = (Ideal.Quotient.lift (Ideal.span (Set.range B.chartRelation)) (exceptionalSubstitution hU Z c S s)
          (exceptional_substitution_span_eq_zero hU Z hDataZ B hs))
          ((RingEquiv.ofBijective B.quotientHom2 (B.quotientHom_bijective hU hB)).symm
            (B.evalHom13 f)) := rfl
  simp only [h2, h1, Ideal.Quotient.lift_mk]

private theorem chart_to_polynomial_hom_coord (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map)
    (i : Fin m) :
    chartToPolynomialHom hU Z hDataZ B hs hB (B.chart2.coord2 i) = exceptionalCoordPolynomial hU Z c S s i := by
  rw [← CoordinateBlowupChart.evalHom_X B i, chart_to_polynomial_hom_eval, exceptional_substitution_X]

private theorem chart_to_polynomial_hom_pivot (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    chartToPolynomialHom hU Z hDataZ B hs hB (B.chart2.coord2 s) = 0 := by
  rw [chart_to_polynomial_hom_coord hU Z hDataZ B hs hB s,
    exceptional_coord_polynomial_of_notMem hU Z c S s s (fun hc => (Finset.mem_erase.mp hc).1 rfl),
    coord_eq_zero_mod_center hU Z hDataZ s hs, map_zero]

private def exceptionalToPolynomialHom (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.chart2.coord2 s}) →+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  Ideal.Quotient.lift (Ideal.span {B.chart2.coord2 s}) (chartToPolynomialHom hU Z hDataZ B hs hB)
    (by
      intro a ha
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, chart_to_polynomial_hom_pivot hU Z hDataZ B hs hB, mul_zero])

private theorem exceptional_to_polynomial_hom_mk (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map)
    (a : Γ(X₁, B.domain)) :
    exceptionalToPolynomialHom hU Z hDataZ B hs hB ((Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s})) a)
      = chartToPolynomialHom hU Z hDataZ B hs hB a :=
  rfl

theorem exceptional_eval_hom_bijective (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    Function.Bijective (exceptionalEvalHom hU Z hDataZ B hs) := by
  have hcomp : (exceptionalEvalHom hU Z hDataZ B hs).comp (exceptionalSubstitution hU Z c S s)
      = (Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s})).comp B.evalHom13 := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro a
      simp only [RingHom.comp_apply]
      rw [exceptional_substitution_C, CoordinateBlowupChart.evalHom_C B a, exceptional_eval_hom_C, center_to_exceptional_hom_mk]
    · rintro ⟨i⟩
      simp only [RingHom.comp_apply]
      rw [exceptional_substitution_X, CoordinateBlowupChart.evalHom_X B i]
      by_cases h : i ∈ S.erase s
      · rw [exceptional_coord_polynomial_of_mem hU Z c S s i h, exceptional_eval_hom_X]
      · have hExpandEq : (π.appLE U B.domain B.domainLePreimage).hom (c.coord2 i) = B.chart2.coord2 i := by
          by_cases his : i = s
          · subst his
            exact CoordinateBlowupChart.appLE_coord_self B
          · exact CoordinateBlowupChart.appLE_coord_not_mem B i
              (fun hi => h (Finset.mem_erase.mpr ⟨his, hi⟩))
        rw [exceptional_coord_polynomial_of_notMem hU Z c S s i h, exceptional_eval_hom_C, center_to_exceptional_hom_mk, hExpandEq]
  constructor
  · have hleft : (exceptionalToPolynomialHom hU Z hDataZ B hs hB).comp (exceptionalEvalHom hU Z hDataZ B hs)
        = RingHom.id (MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [exceptional_eval_hom_C, center_to_exceptional_hom_mk, exceptional_to_polynomial_hom_mk, ← CoordinateBlowupChart.evalHom_C B a,
          chart_to_polynomial_hom_eval, exceptional_substitution_C]
      · intro t
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [exceptional_eval_hom_X, exceptional_to_polynomial_hom_mk, chart_to_polynomial_hom_coord]
        exact exceptional_coord_polynomial_of_mem hU Z c S s t.1 t.2
    intro x y hxy
    have hx : exceptionalToPolynomialHom hU Z hDataZ B hs hB ((exceptionalEvalHom hU Z hDataZ B hs) x) = x :=
      DFunLike.congr_fun hleft x
    have hy : exceptionalToPolynomialHom hU Z hDataZ B hs hB ((exceptionalEvalHom hU Z hDataZ B hs) y) = y :=
      DFunLike.congr_fun hleft y
    rw [← hx, ← hy, hxy]
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := B.evalHom_surjective hU hB b
    exact ⟨exceptionalSubstitution hU Z c S s f, DFunLike.congr_fun hcomp f⟩

def exceptionalPolynomialEquiv (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.chart2.coord2 s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (RingEquiv.ofBijective (exceptionalEvalHom hU Z hDataZ B hs) (exceptional_eval_hom_bijective hU Z hDataZ B hs hB)).symm

theorem exceptional_polynomial_equiv_symm (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map)
    (f : MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) :
    (exceptionalPolynomialEquiv hU Z hDataZ B hs hB).symm f = exceptionalEvalHom hU Z hDataZ B hs f :=
  rfl

theorem exceptional_equiv_pullback (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map)
    (a : Γ(X, U)) :
    exceptionalPolynomialEquiv hU Z hDataZ B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s}))
          ((π.appLE U B.domain B.domainLePreimage).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) := by
  apply (exceptionalPolynomialEquiv hU Z hDataZ B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, exceptional_polynomial_equiv_symm, exceptional_eval_hom_C, center_to_exceptional_hom_mk]

theorem exceptional_equiv_ratio_coord (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    exceptionalPolynomialEquiv hU Z hDataZ B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s})) (B.chart2.coord2 i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ := by
  apply (exceptionalPolynomialEquiv hU Z hDataZ B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, exceptional_polynomial_equiv_symm]
  exact (exceptional_eval_hom_X hU Z hDataZ B hs ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩).symm

theorem exceptional_equiv_pivot (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map) :
    exceptionalPolynomialEquiv hU Z hDataZ B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s})) (B.chart2.coord2 s)) = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s})) (B.chart2.coord2 s) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [h, map_zero]

theorem exceptional_equiv_outside_coord (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (B : CoordinateBlowupChart π c S s) (hs : s ∈ S)
    (hB : IsPullback B.chart2.map (π.resLE U B.domain B.domainLePreimage) (coordinateBlowupChartMap k m S s) c.map)
    (i : Fin m) (hi : i ∉ S) :
    exceptionalPolynomialEquiv hU Z hDataZ B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.chart2.coord2 s})) (B.chart2.coord2 i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.coord2 i)) := by
  have h : B.chart2.coord2 i = (π.appLE U B.domain B.domainLePreimage).hom (c.coord2 i) :=
    (CoordinateBlowupChart.appLE_coord_not_mem B i hi).symm
  rw [h]
  exact exceptional_equiv_pullback hU Z hDataZ B hs hB (c.coord2 i)

theorem coordinate_blowup_chart_affine (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : isBlowup π Z) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (hs : s ∈ S) :
    IsAffineOpen (coordinateBlowupChart π c S hπ hDataZ s hs).domain :=
  is_affine_open_of_chart_pullback hU (coordinateBlowupChart π c S hπ hDataZ s hs)
    (coordinate_blowup_chart_is_pullback π c S hπ hDataZ s hs)

def coordinateExceptionalEquiv (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : isBlowup π Z) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (hs : s ∈ S) :
    (Γ(X₁, (coordinateBlowupChart π c S hπ hDataZ s hs).domain) ⧸
        Ideal.span {(coordinateBlowupChart π c S hπ hDataZ s hs).chart2.coord2 s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  exceptionalPolynomialEquiv hU Z hDataZ (coordinateBlowupChart π c S hπ hDataZ s hs) hs
    (coordinate_blowup_chart_is_pullback π c S hπ hDataZ s hs)

theorem coordinate_exceptional_equiv_pullback (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : isBlowup π Z) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (hs : s ∈ S)
    (a : Γ(X, U)) :
    coordinateExceptionalEquiv hU hπ hDataZ hs
        ((Ideal.Quotient.mk
            (Ideal.span {(coordinateBlowupChart π c S hπ hDataZ s hs).chart2.coord2 s}))
          ((π.appLE U (coordinateBlowupChart π c S hπ hDataZ s hs).domain
            (coordinateBlowupChart π c S hπ hDataZ s hs).domainLePreimage).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  exceptional_equiv_pullback hU Z hDataZ (coordinateBlowupChart π c S hπ hDataZ s hs) hs
    (coordinate_blowup_chart_is_pullback π c S hπ hDataZ s hs) a

theorem coordinate_exceptional_equiv_ratio (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : isBlowup π Z) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    coordinateExceptionalEquiv hU hπ hDataZ hs
        ((Ideal.Quotient.mk
            (Ideal.span {(coordinateBlowupChart π c S hπ hDataZ s hs).chart2.coord2 s}))
          ((coordinateBlowupChart π c S hπ hDataZ s hs).chart2.coord2 i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ :=
  exceptional_equiv_ratio_coord hU Z hDataZ (coordinateBlowupChart π c S hπ hDataZ s hs) hs
    (coordinate_blowup_chart_is_pullback π c S hπ hDataZ s hs) i hi his

theorem coordinate_exceptional_equiv_pivot (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : isBlowup π Z) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (hs : s ∈ S) :
    coordinateExceptionalEquiv hU hπ hDataZ hs
        ((Ideal.Quotient.mk
            (Ideal.span {(coordinateBlowupChart π c S hπ hDataZ s hs).chart2.coord2 s}))
          ((coordinateBlowupChart π c S hπ hDataZ s hs).chart2.coord2 s)) = 0 :=
  exceptional_equiv_pivot hU Z hDataZ (coordinateBlowupChart π c S hπ hDataZ s hs) hs
    (coordinate_blowup_chart_is_pullback π c S hπ hDataZ s hs)

theorem coordinate_exceptional_equiv_outside (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : isBlowup π Z) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∉ S) :
    coordinateExceptionalEquiv hU hπ hDataZ hs
        ((Ideal.Quotient.mk
            (Ideal.span {(coordinateBlowupChart π c S hπ hDataZ s hs).chart2.coord2 s}))
          ((coordinateBlowupChart π c S hπ hDataZ s hs).chart2.coord2 i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.coord2 i)) :=
  exceptional_equiv_outside_coord hU Z hDataZ (coordinateBlowupChart π c S hπ hDataZ s hs) hs
    (coordinate_blowup_chart_is_pullback π c S hπ hDataZ s hs) i hi

theorem exceptional_ideal_eq_span_pivot (hU : IsAffineOpen U)
    {Z : X.IdealSheafData} (hπ : isBlowup π Z)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (hs : s ∈ S) :
    (exceptionalIdeal π Z).ideal
        ⟨(coordinateBlowupChart π c S hπ hDataZ s hs).domain,
          coordinate_blowup_chart_affine hU hπ hDataZ hs⟩ =
      Ideal.span {(coordinateBlowupChart π c S hπ hDataZ s hs).chart2.coord2 s} := by
  rw [JacobianChart.ideal_eq_span_coords (coordinateBlowupChart π c S hπ hDataZ s hs).chart2
      (coordinate_blowup_chart_affine hU hπ hDataZ hs) (exceptionalIdeal π Z) {s}
      (CoordinateBlowupChart.restrict_exceptional_eq_coord_ideal (coordinateBlowupChart π c S hπ hDataZ s hs) Z hs hDataZ),
    Finset.coe_singleton, Set.image_singleton]

end SchemeGeometry

end
