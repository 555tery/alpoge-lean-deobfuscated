/- Reading edition
Shows basic opens of nonzero positive degree elements are nonempty and proves a point lies
in each chart exactly when the affine coordinate or its inverse is regular there.
-/

module
public import P.Vojta.P.ProjectiveLineStandardChartCover

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma from_spec_mem_open {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma nontrivial_away {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away gradedPieces f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma nonempty_basicOpen_of_homogeneous {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ gradedPieces m)
    (hm : 0 < m) (hfNe11 : f ≠ 0) : Nonempty (Proj.basicOpen gradedPieces f) := by
  have := nontrivial_away hfNe11
  have hU := Proj.isAffineOpen_basicOpen gradedPieces f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away gradedPieces f)) := inferInstance
  exact ⟨⟨_, from_spec_mem_open hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway gradedPieces f hf hm).inv.hom q)⟩⟩

private lemma nonempty_chartOpen (i : Fin 2) : Nonempty (chartOpen i) :=
  nonempty_basicOpen_of_homogeneous (X_mem_degree_one i) one_pos (X_ne_zero i)

private noncomputable def chartToFunctionField [IsIntegral projectiveLine] (i : Fin 2) :
    Away gradedPieces (X i) →+* projectiveLine.functionField :=
  haveI := nonempty_chartOpen i
  (projectiveLine.germToFunctionField (chartOpen i)).hom.comp
    (Proj.awayToSection gradedPieces (X i)).hom

private noncomputable def chartRatio3 (i j : Fin 2) : Away gradedPieces (X i) :=
  Away.mk gradedPieces (X_mem_degree_one i) 1 (X j) (by simpa using X_mem_degree_one j)

private lemma affine_coordinate_eq_chart_ratio [IsIntegral projectiveLine] [Nonempty (chartOpen 0)] :
    affineCoordinate = chartToFunctionField 0 (chartRatio3 0 1) := rfl

private lemma nonempty_basicOpen_X0X1 : Nonempty (Proj.basicOpen gradedPieces (X 0 * X 1)) :=
  nonempty_basicOpen_of_homogeneous (SetLike.mul_mem_graded (X_mem_degree_one 0) (X_mem_degree_one 1))
    (by norm_num) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))

private lemma chart_to_function_field_eq_on_overlap [IsIntegral projectiveLine] (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ gradedPieces 1) (hx : X 0 * X 1 = X i * g)
    (a : Away gradedPieces (X i)) :
    haveI := nonempty_basicOpen_X0X1
    chartToFunctionField i a = projectiveLine.germToFunctionField (Proj.basicOpen gradedPieces (X 0 * X 1))
      (Proj.awayToSection gradedPieces (X 0 * X 1) (awayMap gradedPieces hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection gradedPieces hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [chartToFunctionField, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma overlapMap_coord_mul_eq_one :
    awayMap gradedPieces (X_mem_degree_one 1) (x := X 0 * X 1) rfl (chartRatio3 0 1) *
      awayMap gradedPieces (X_mem_degree_one 0) (x := X 0 * X 1) (mul_comm _ _)
        (chartRatio3 1 0) = 1 := by
  apply val_injective
  rw [val_mul, chartRatio3, chartRatio3, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private instance isPrime_asIdeal (x : projectiveLine) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma stalkIso_germ_chartCoord (i j : Fin 2) (x : projectiveLine) (hx : x ∈ chartOpen i) :
    Proj.stalkIso' gradedPieces x (projectiveLine.presheaf.germ (chartOpen i) x hx
      (Proj.awayToSection gradedPieces (X i) (chartRatio3 i j))) =
      mapId gradedPieces (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (chartRatio3 i j) :=
  Proj.stalkIso'_germ gradedPieces _ x hx _

private lemma X_not_mem_of_isUnit_germ (i j : Fin 2) (x : projectiveLine) (hx : x ∈ chartOpen i)
    (h : IsUnit (projectiveLine.presheaf.germ (chartOpen i) x hx
      (Proj.awayToSection gradedPieces (X i) (chartRatio3 i j)))) :
    X j ∉ x.asHomogeneousIdeal := by
  have h1 : IsUnit (mapId gradedPieces (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (chartRatio3 i j)) := by
    convert h.map (Proj.stalkIso' gradedPieces x) using 1
    exact (stalkIso_germ_chartCoord i j x hx).symm
  replace h1 :=
    (isUnit_iff_isUnit_val (𝒜 := gradedPieces) (𝔭 := x.asHomogeneousIdeal.toIdeal) _).2 h1
  have h2 : (mapId gradedPieces (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (chartRatio3 i j)).val =
      IsLocalization.mk' (Localization.AtPrime x.asHomogeneousIdeal.toIdeal) (X j)
        (⟨X i ^ 1, by simpa using hx⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  rw [h2, IsLocalization.AtPrime.isUnit_mk'_iff] at h1
  exact h1

private lemma chartCoord_mul_eq_one [IsIntegral projectiveLine] :
    chartToFunctionField 0 (chartRatio3 0 1) * chartToFunctionField 1 (chartRatio3 1 0) = 1 := by
  have := nonempty_basicOpen_X0X1
  rw [chart_to_function_field_eq_on_overlap 0 (X_mem_degree_one 1) rfl,
    chart_to_function_field_eq_on_overlap 1 (X_mem_degree_one 0) (mul_comm _ _), ← map_mul, ← map_mul,
    overlapMap_coord_mul_eq_one, map_one, map_one]

private lemma inv_affine_coordinate_eq_chart_ratio [IsIntegral projectiveLine] [Nonempty (chartOpen 0)] :
    affineCoordinate⁻¹ = chartToFunctionField 1 (chartRatio3 1 0) := by
  rw [affine_coordinate_eq_chart_ratio]
  exact (eq_inv_of_mul_eq_one_right chartCoord_mul_eq_one).symm

theorem affine_coord_regular_iff : affineCoordRegularIff := by
  intro _ _ x
  have hreg : ∀ (i j : Fin 2) (hx : x ∈ chartOpen i),
      algebraMap (projectiveLine.presheaf.stalk x) projectiveLine.functionField
        (projectiveLine.presheaf.germ (chartOpen i) x hx
          (Proj.awayToSection gradedPieces (X i) (chartRatio3 i j))) =
        chartToFunctionField i (chartRatio3 i j) := by
    intro i j hx
    have := nonempty_chartOpen i
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := projectiveLine) hx _
  have key : ∀ (i j : Fin 2) (hx : x ∈ chartOpen i) (a : projectiveLine.presheaf.stalk x),
      algebraMap (projectiveLine.presheaf.stalk x) projectiveLine.functionField a *
        chartToFunctionField i (chartRatio3 i j) = 1 → X j ∉ x.asHomogeneousIdeal := by
    intro i j hx a ha
    apply X_not_mem_of_isUnit_germ i j x hx
    refine isUnit_iff_exists_inv.2 ⟨a, ?_⟩
    apply IsFractionRing.injective (projectiveLine.presheaf.stalk x) projectiveLine.functionField
    rw [map_mul, hreg, map_one, mul_comm, ha]
  rw [inv_affine_coordinate_eq_chart_ratio, affine_coordinate_eq_chart_ratio]
  refine ⟨⟨fun hx => ⟨_, hreg 0 1 hx⟩, ?_⟩, ⟨fun hx => ⟨_, hreg 1 0 hx⟩, ?_⟩⟩
  · rintro ⟨a, ha⟩
    by_contra hx0
    have hx1 := (projective_line_charts_cover x).resolve_left hx0
    exact hx0 (key 1 0 hx1 a (by rw [ha]; exact chartCoord_mul_eq_one))
  · rintro ⟨a, ha⟩
    by_contra hx1
    have hx0 := (projective_line_charts_cover x).resolve_right hx1
    exact hx1 (key 0 1 hx0 a (by rw [ha, mul_comm]; exact chartCoord_mul_eq_one))

end ArithmeticCore.V.SchemeSetting2
