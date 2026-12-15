/- Reading edition
Studies the cubic form vanishing at zero, one and infinity on the projective line,
computing its chart restrictions and showing the boundary is cut out by a radical
principal ideal in each chart.
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

attribute [-instance] SmoothProjModel.instCharZeroFunctionField
attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable abbrev threePointForm : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)

private lemma threePointForm_mem_degree_three : threePointForm ∈ gradedPieces (3 • 1) := by
  have h0 := X_mem_degree_one 0
  have h1 := X_mem_degree_one 1
  have := SetLike.mul_mem_graded (SetLike.mul_mem_graded h0 h1) (Submodule.sub_mem _ h1 h0)
  simpa using this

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

private noncomputable def chartToFunctionField3 (i : Fin 2) :
    Away gradedPieces (MvPolynomial.X i) →+* projectiveLine.functionField :=
  haveI : Nonempty (chartOpen i) := projective_line_charts_nonempty i
  (projectiveLine.germToFunctionField (chartOpen i)).hom.comp
    (Proj.awayToSection gradedPieces (MvPolynomial.X i)).hom

private noncomputable def chartRatio5 (i j : Fin 2) : Away gradedPieces (MvPolynomial.X i) :=
  Away.mk gradedPieces (X_mem_degree_one i) 1 (MvPolynomial.X j)
    (by simpa using X_mem_degree_one j)

private noncomputable def chartThreePointForm (i : Fin 2) : Away gradedPieces (MvPolynomial.X i) :=
  Away.mk gradedPieces (X_mem_degree_one i) 3 threePointForm threePointForm_mem_degree_three

private lemma affineCoord_eq_chart : affineCoordinate = chartToFunctionField3 0 (chartRatio5 0 1) := rfl

private lemma chartCoord_self (i : Fin 2) : chartRatio5 i i = 1 := by
  apply val_injective
  rw [chartRatio5, Away.val_mk, val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp⟩

private lemma chartThreePointForm_eq (i : Fin 2) :
    chartThreePointForm i + chartRatio5 i 0 * chartRatio5 i 1 * chartRatio5 i 0 =
      chartRatio5 i 0 * chartRatio5 i 1 * chartRatio5 i 1 := by
  apply val_injective
  simp only [val_add, val_mul, chartThreePointForm, chartRatio5, Away.val_mk, Localization.mk_mul,
    Localization.add_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma nonempty_basic_open_mul_variables :
    Nonempty (Proj.basicOpen gradedPieces (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
  nonempty_basicOpen_of_homogeneous (SetLike.mul_mem_graded (X_mem_degree_one 0) (X_mem_degree_one 1))
    (by norm_num) (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))

private lemma chart_to_function_field_eq_on_overlap2 (i : Fin 2) {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ gradedPieces 1)
    (hx : MvPolynomial.X 0 * MvPolynomial.X 1 = MvPolynomial.X i * g)
    (a : Away gradedPieces (MvPolynomial.X i)) :
    haveI := nonempty_basic_open_mul_variables
    chartToFunctionField3 i a = projectiveLine.germToFunctionField
      (Proj.basicOpen gradedPieces (MvPolynomial.X 0 * MvPolynomial.X 1))
      (Proj.awayToSection gradedPieces (MvPolynomial.X 0 * MvPolynomial.X 1)
        (awayMap gradedPieces hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection gradedPieces hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [chartToFunctionField3, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma overlapMap_coord_mul_eq_one :
    awayMap gradedPieces (X_mem_degree_one 1) (x := MvPolynomial.X 0 * MvPolynomial.X 1) rfl
        (chartRatio5 0 1) *
      awayMap gradedPieces (X_mem_degree_one 0) (x := MvPolynomial.X 0 * MvPolynomial.X 1)
        (mul_comm _ _) (chartRatio5 1 0) = 1 := by
  apply val_injective
  rw [val_mul, chartRatio5, chartRatio5, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma chart_ratios_mul_eq_one :
    chartToFunctionField3 0 (chartRatio5 0 1) * chartToFunctionField3 1 (chartRatio5 1 0) = 1 := by
  have := nonempty_basic_open_mul_variables
  rw [chart_to_function_field_eq_on_overlap2 0 (X_mem_degree_one 1) rfl,
    chart_to_function_field_eq_on_overlap2 1 (X_mem_degree_one 0) (mul_comm _ _), ← map_mul, ← map_mul,
    overlapMap_coord_mul_eq_one, map_one, map_one]

private lemma affineCoord_inv_eq_chart : affineCoordinate⁻¹ = chartToFunctionField3 1 (chartRatio5 1 0) := by
  rw [affineCoord_eq_chart]
  exact (eq_inv_of_mul_eq_one_right chart_ratios_mul_eq_one).symm

private lemma aeval_boundaryPoly (f : Fin 2 → projectiveLine.functionField) :
    @MvPolynomial.aeval ℚ projectiveLine.functionField (Fin 2) _ _ functionFieldAlgebra2 f
        (boundaryPoly.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  let _ : Algebra ℚ projectiveLine.functionField := functionFieldAlgebra2
  simp [boundaryPoly]

private lemma boundaryFn_zero_eq :
    @Eq projectiveLine.functionField (boundaryFn 0) (affineCoordinate * (affineCoordinate - 1)) := by
  refine (aeval_boundaryPoly
    (fun i ↦ lineCoordinates i / lineCoordinates 0)).trans ?_
  simp [lineCoordinates]

private lemma boundaryFn_one_eq :
    @Eq projectiveLine.functionField (boundaryFn 1) (affineCoordinate⁻¹ * (1 - affineCoordinate⁻¹)) := by
  have ht : (affineCoordinate : projectiveLine.functionField) ≠ 0 := affine_coord_ne_zero
  refine (aeval_boundaryPoly
    (fun i ↦ lineCoordinates i / lineCoordinates 1)).trans ?_
  simp [lineCoordinates, div_self ht]

private lemma chart_zero_boundaryFn :
    chartToFunctionField3 0 (chartThreePointForm 0) = boundaryFn 0 := by
  refine Eq.trans ?_ boundaryFn_zero_eq.symm
  have h := congrArg (chartToFunctionField3 0) (chartThreePointForm_eq 0)
  simp only [map_add, map_mul, chartCoord_self, map_one, ← affineCoord_eq_chart] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma chart_one_boundaryFn :
    chartToFunctionField3 1 (chartThreePointForm 1) = boundaryFn 1 := by
  refine Eq.trans ?_ boundaryFn_one_eq.symm
  have h := congrArg (chartToFunctionField3 1) (chartThreePointForm_eq 1)
  simp only [map_add, map_mul, chartCoord_self, map_one, ← affineCoord_inv_eq_chart] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma chart_boundaryFn_eq (b : Fin 2) :
    chartToFunctionField3 b (chartThreePointForm b) = boundaryFn b := by
  fin_cases b
  exacts [chart_zero_boundaryFn, chart_one_boundaryFn]

private lemma germ_awayToSection_eq (i : Fin 2) (x : projectiveLine)
    (hx : x ∈ chartOpen i) (a : Away gradedPieces (MvPolynomial.X i)) :
    algebraMap (projectiveLine.presheaf.stalk x) projectiveLine.functionField
      (projectiveLine.presheaf.germ (chartOpen i) x hx
        (Proj.awayToSection gradedPieces (MvPolynomial.X i) a)) = chartToFunctionField3 i a := by
  have : Nonempty (chartOpen i) := projective_line_charts_nonempty i
  exact Scheme.algebraMap_germ_eq_germToFunctionField (X := projectiveLine) hx _

private def asProjectiveSpectrum (x : projectiveLine) : ProjectiveSpectrum gradedPieces := x

private instance instIsPrimeProjectivePointIdeal (x : ProjectiveSpectrum gradedPieces) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma isUnit_germ_iff_not_mem (i : Fin 2) (x : projectiveLine) (hx : x ∈ chartOpen i) {n : ℕ}
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ gradedPieces (n • 1)) :
    IsUnit (projectiveLine.presheaf.germ (chartOpen i) x hx
      (Proj.awayToSection gradedPieces (MvPolynomial.X i)
        (Away.mk gradedPieces (X_mem_degree_one i) n g hg))) ↔
      g ∉ (asProjectiveSpectrum x).asHomogeneousIdeal := by
  have hxi : MvPolynomial.X i ∈ (asProjectiveSpectrum x).asHomogeneousIdeal.toIdeal.primeCompl := hx
  have hs : Proj.stalkIso' gradedPieces (asProjectiveSpectrum x)
      (projectiveLine.presheaf.germ (chartOpen i) x hx
        (Proj.awayToSection gradedPieces (MvPolynomial.X i)
          (Away.mk gradedPieces (X_mem_degree_one i) n g hg))) =
      mapId gradedPieces (Submonoid.powers_le.mpr hxi)
        (Away.mk gradedPieces (X_mem_degree_one i) n g hg) :=
    Proj.stalkIso'_germ gradedPieces _ (asProjectiveSpectrum x) hx _
  have h2 : (mapId gradedPieces (Submonoid.powers_le.mpr hxi)
        (Away.mk gradedPieces (X_mem_degree_one i) n g hg)).val =
      IsLocalization.mk' (Localization.AtPrime (asProjectiveSpectrum x).asHomogeneousIdeal.toIdeal) g
        (⟨MvPolynomial.X i ^ n, Submonoid.pow_mem _ hxi n⟩ :
          (asProjectiveSpectrum x).asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  have hWitness : IsUnit (mapId gradedPieces (Submonoid.powers_le.mpr hxi)
        (Away.mk gradedPieces (X_mem_degree_one i) n g hg)) ↔
      g ∉ (asProjectiveSpectrum x).asHomogeneousIdeal := by
    rw [← isUnit_iff_isUnit_val, h2, IsLocalization.AtPrime.isUnit_mk'_iff]
    exact Iff.rfl
  refine (MulEquiv.isUnit_map (Proj.stalkIso' gradedPieces (asProjectiveSpectrum x))).symm.trans ?_
  convert hWitness using 2

private lemma mem_boundary_iff (x : projectiveLine) :
    x ∈ (exists_canonical_ncd_ample_weil : Set projectiveLine) ↔ threePointForm ∈ (asProjectiveSpectrum x).asHomogeneousIdeal :=
  (ProjectiveSpectrum.mem_zeroLocus gradedPieces (asProjectiveSpectrum x) {threePointForm}).trans
    Set.singleton_subset_iff

private lemma boundary_zeroLocus_radical (b : Fin 2) (h : Γ(projectiveLine, chartOpen b))
    (hMemRadical : (Ideal.span {h}).IsRadical)
    (hVal2 : ∀ (x : projectiveLine) (hx : x ∈ chartOpen b),
      algebraMap _ projectiveLine.functionField
          (projectiveLine.presheaf.germ (chartOpen b) x hx h) =
        boundaryFn b) :
    (lineAffineChart b).2.fromSpec ⁻¹' (exists_canonical_ncd_ample_weil : Set projectiveLine) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : projectiveLine) (hx : x ∈ chartOpen b),
        algebraMap _ projectiveLine.functionField
            (projectiveLine.presheaf.germ (chartOpen b) x hx h) =
          boundaryFn b := by
  refine ⟨?_, hMemRadical, hVal2⟩
  ext q
  have hU : IsAffineOpen (chartOpen b) := (lineAffineChart b).2
  have hx : hU.fromSpec q ∈ chartOpen b := from_spec_mem_open hU q
  have hGerm3 : projectiveLine.presheaf.germ (chartOpen b) _ hx h =
      projectiveLine.presheaf.germ (chartOpen b) _ hx
        (Proj.awayToSection gradedPieces (MvPolynomial.X b) (chartThreePointForm b)) := by
    apply IsFractionRing.injective (projectiveLine.presheaf.stalk _) projectiveLine.functionField
    rw [hVal2, germ_awayToSection_eq]
    exact (chart_boundaryFn_eq b).symm
  have hb : hU.fromSpec q ∈ projectiveLine.basicOpen h ↔ h ∉ q.asIdeal := by
    have e := congrArg (fun V : (Spec Γ(projectiveLine, chartOpen b)).Opens ↦ q ∈ V)
      (hU.fromSpec_preimage_basicOpen h)
    exact (iff_of_eq e).trans (PrimeSpectrum.mem_basicOpen _ _)
  have hA := (isUnit_germ_iff_not_mem b _ hx threePointForm_mem_degree_three).not_left.symm
  have hG := (iff_of_eq (congrArg (fun z ↦ ¬ IsUnit z) hGerm3)).symm
  have hT : hU.fromSpec q ∈ (exists_canonical_ncd_ample_weil : Set projectiveLine) ↔ h ∈ q.asIdeal :=
    (mem_boundary_iff _).trans (hA.trans (hG.trans
      ((Scheme.mem_basicOpen _ _ _ hx).not.symm.trans (hb.not.trans not_not))))
  exact hT.trans ((PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff).symm

private lemma isRadical_X_mul_X_sub_one :
    (Ideal.span {(Polynomial.X * (Polynomial.X - 1) : Polynomial ℚ)}).IsRadical := by
  refine isRadical_iff_span_singleton.mp (Polynomial.Separable.squarefree ?_).isRadical
  refine Polynomial.separable_X.mul (by simpa using Polynomial.separable_X_sub_C (x := (1 : ℚ)))
    ?_
  simpa using Polynomial.isCoprime_X_sub_C_of_isUnit_sub (R := ℚ) (a := 0) (b := 1)
    (isUnit_iff_ne_zero.mpr (by norm_num))

private lemma isRadical_span_symm {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {p : S}
    (hp : (Ideal.span {p}).IsRadical) : (Ideal.span {e.symm p}).IsRadical := by
  have h1 := Ideal.IsRadical.comap (f := e) hp
  rwa [← Ideal.map_symm, Ideal.map_span, Set.image_singleton] at h1

theorem boundary_radical_in_charts : BoundaryRadicalOfChartSections := by
  intro hPolyBound4
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := hPolyBound4 0
    refine ⟨e.symm (Polynomial.X * (Polynomial.X - 1)), boundary_zeroLocus_radical 0 _
      (isRadical_span_symm e isRadical_X_mul_X_sub_one) fun x hx ↦ ?_⟩
    refine Eq.trans ?_ boundaryFn_zero_eq.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [lineCoordinates]
  · obtain ⟨e, he⟩ := hPolyBound4 1
    refine ⟨e.symm (Polynomial.X * (1 - Polynomial.X)), boundary_zeroLocus_radical 1 _
      (isRadical_span_symm e ?_) fun x hx ↦ ?_⟩
    · rw [show (Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ) =
          -(Polynomial.X * (Polynomial.X - 1)) by ring, Ideal.span_singleton_neg]
      exact isRadical_X_mul_X_sub_one
    refine Eq.trans ?_ boundaryFn_one_eq.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [lineCoordinates]

end ArithmeticCore.V.SchemeSetting2
