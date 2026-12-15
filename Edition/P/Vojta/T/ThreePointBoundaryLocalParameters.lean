/- Reading edition
Factors radical principal ideals locally in polynomial charts to express the three-point
boundary ideal as a product of members of a local parameter system.
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

private lemma radical_pid_local_parameter_factor {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (p : Ideal R) [hprime : p.IsPrime] {h : R} (h0 : h ≠ 0)
    (hRadical9 : (Ideal.span {h}).IsRadical) :
    ∃ (n : ℕ) (π : Fin n → R) (J : Finset (Fin n)) (g : R), g ∉ p ∧
      h = (∏ i ∈ J, π i) * g ∧ p = Ideal.span (Set.range π) ∧ p.height = n := by
  by_cases hp : p = ⊥
  · subst hp
    exact ⟨0, Fin.elim0, ∅, h, by simpa using h0, by simp, by simp,
      by simp [Ideal.height_bot]⟩
  obtain ⟨π, hπ'⟩ := Submodule.IsPrincipal.principal p
  have hπ : p = Ideal.span {π} := hπ'
  have hmax : p.IsMaximal := IsPrime.to_maximal_ideal hp
  have hParamBound2 : ¬ IsField R := fun hf ↦ by
    let := hf.toField
    exact hp ((Ideal.eq_bot_or_top p).resolve_right hprime.ne_top)
  have hHeightBound4 : p.height = 1 := IsPrincipalIdealRing.height_eq_one_of_isMaximal p hParamBound2
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    exact hp (by rw [hπ]; simp)
  have hPowEq11 : ¬ IsUnit π := fun hu ↦
    hprime.ne_top (by rw [hπ]; exact Ideal.span_singleton_eq_top.2 hu)
  have hSpanEq42 : p = Ideal.span (Set.range fun _ : Fin 1 ↦ π) := by
    rw [Set.range_const, hπ]
  by_cases hh : h ∈ p
  · rw [hπ, Ideal.mem_span_singleton] at hh
    obtain ⟨g, rfl⟩ := hh
    refine ⟨1, fun _ ↦ π, Finset.univ, g, ?_, by simp, hSpanEq42, by simp [hHeightBound4]⟩
    intro hg
    rw [hπ, Ideal.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    have hc : c ≠ 0 := by
      rintro rfl
      simp at h0
    have hmem : π * c ∈ Ideal.span {π * (π * c)} :=
      hRadical9 ⟨2, Ideal.mem_span_singleton.2 ⟨c, by ring⟩⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hmem
    have hBoxEq : π * c * (π * d) = π * c * 1 := by linear_combination hd.symm
    exact hPowEq11 (isUnit_of_dvd_one ⟨d, (mul_left_cancel₀ (mul_ne_zero hPiNeZero hc) hBoxEq).symm⟩)
  · exact ⟨1, fun _ ↦ π, ∅, h, hh, by simp, hSpanEq42, by simp [hHeightBound4]⟩

private lemma mem_basic_open_iff_not_mem_prime_ideal {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) (g : Γ(X, U)) :
    x ∈ X.basicOpen g ↔ g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  rw [Scheme.mem_basicOpen X g x hx]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) _ g

private lemma affine_coord_ne_one_of_chart_sections (chartSections2 : ChartSectionsPolynomial) :
    (affineCoordinate : projectiveLine.functionField) ≠ 1 := by
  obtain ⟨e, he⟩ := chartSections2 0
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (chartOpen 0))
  intro h1
  have hX := he x hx
  have key : projectiveLine.germToFunctionField (chartOpen 0) (e.symm (Polynomial.X - 1)) =
      projectiveLine.germToFunctionField (chartOpen 0) 0 := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := projectiveLine) hx, map_sub,
      map_one, map_sub, map_one, map_sub, map_one, hX, map_zero]
    simp [lineCoordinates, h1]
  have h2 := Scheme.germToFunctionField_injective projectiveLine (chartOpen 0) key
  rw [map_eq_zero_iff _ e.symm.injective] at h2
  exact Polynomial.X_sub_C_ne_zero (1 : ℚ) (by simpa using h2)

private lemma aeval_boundary_cubic {A : Type*} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
          MvPolynomial (Fin 2) ℚ) = f 0 * f 1 * (f 1 - f 0) := by
  simp

private lemma boundaryFn_ne_zero (chartSections2 : ChartSectionsPolynomial) (b : Fin 2) :
    boundaryFn b ≠ 0 := by
  have hPos12 : (affineCoordinate : projectiveLine.functionField) ≠ 0 := affine_coord_ne_zero
  have hNeOne5 := affine_coord_ne_one_of_chart_sections chartSections2
  have hExp : boundaryFn b = lineCoordinates 0 / lineCoordinates b *
      (lineCoordinates 1 / lineCoordinates b) *
        (lineCoordinates 1 / lineCoordinates b - lineCoordinates 0 / lineCoordinates b) := by
    unfold boundaryFn boundaryPoly
    simp only [map_mul, map_sub, MvPolynomial.map_X]
    exact aeval_boundary_cubic _
  have h1 : (affineCoordinate : projectiveLine.functionField) * (affineCoordinate - 1) ≠ 0 :=
    mul_ne_zero hPos12 (sub_ne_zero.2 hNeOne5)
  have h2 : (affineCoordinate : projectiveLine.functionField)⁻¹ * (1 - affineCoordinate⁻¹) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hPos12) (sub_ne_zero.2 fun h ↦ hNeOne5 (inv_eq_one.1 h.symm))
  intro hz
  rw [hz] at hExp
  fin_cases b
  · simp only [lineCoordinates, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_one, one_mul] at hExp
    exact h1 hExp.symm
  · simp only [lineCoordinates, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_self hPos12, one_div, mul_one] at hExp
    exact h2 hExp.symm

theorem boundary_parameters_of_chart_equations : BoundaryParametersOfChartEquations := by
  intro chartSections2 heq y
  obtain ⟨b, hb⟩ : ∃ b, y ∈ (lineAffineChart b).1 :=
    (projective_line_charts_cover y).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩
  obtain ⟨e, -⟩ := chartSections2 b
  obtain ⟨h, hIdealEq, hGerm3⟩ := heq b
  have h0 : h ≠ 0 := by
    rintro rfl
    have := hGerm3 y hb
    rw [map_zero, map_zero] at this
    exact boundaryFn_ne_zero chartSections2 b this.symm
  have hU3 : IsAffineOpen (lineAffineChart b).1 := (lineAffineChart b).2
  have e' : Γ(projectiveLine, (lineAffineChart b).1) ≃+* Polynomial ℚ := e
  have : IsDomain Γ(projectiveLine, (lineAffineChart b).1) :=
    e'.toMulEquiv.isDomain (Polynomial ℚ)
  have : IsPrincipalIdealRing Γ(projectiveLine, (lineAffineChart b).1) :=
    IsPrincipalIdealRing.of_surjective e'.symm e'.symm.surjective
  let h' : Γ(projectiveLine, (lineAffineChart b).1) := h
  have hIdealSpan2 : boundaryIdeal.ideal (lineAffineChart b) = Ideal.span {h'} := hIdealEq
  have hAtZero : h' ≠ 0 := h0
  have hRadical9 : (Ideal.span {h'}).IsRadical := by
    rw [← hIdealSpan2, boundaryIdeal, Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  obtain ⟨n, π, J, g, hg, hh, hp, hn⟩ :=
    radical_pid_local_parameter_factor (hU3.primeIdealOf ⟨y, hb⟩).asIdeal hAtZero hRadical9
  have hy : y ∈ projectiveLine.basicOpen g := (mem_basic_open_iff_not_mem_prime_ideal hU3 hb g).2 hg
  let res := projectiveLine.presheaf.map (homOfLE (projectiveLine.basicOpen_le g)).op
  let _ : Algebra Γ(projectiveLine, (lineAffineChart b).1) (projectiveLine.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk projectiveLine.presheaf ⟨y, hb⟩
  have hloc := hU3.isLocalization_stalk ⟨y, hb⟩
  have hy' : y ∈ (projectiveLine.affineBasicOpen g).1 := hy
  refine ⟨projectiveLine.affineBasicOpen g, hy', n, fun i ↦ res (π i), J, ⟨?_, ?_⟩, ?_⟩
  · have hGermEq2 : (fun i ↦ projectiveLine.presheaf.germ _ y hy' (res (π i))) =
        algebraMap Γ(projectiveLine, (lineAffineChart b).1) (projectiveLine.presheaf.stalk y) ∘
          π := by
      funext i
      exact projectiveLine.presheaf.germ_res_apply _ _ _ _
    rw [hGermEq2, Set.range_comp, ← Ideal.map_span, ← hp,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height (hU3.primeIdealOf ⟨y, hb⟩).asIdeal
      (projectiveLine.presheaf.stalk y), hn]
    rfl
  · rw [← boundaryIdeal.map_ideal_basicOpen (lineAffineChart b) g, hIdealSpan2, Ideal.map_span,
      Set.image_singleton, hh, map_mul, map_prod]
    exact Ideal.span_singleton_mul_right_unit
      (projectiveLine.toRingedSpace.isUnit_res_basicOpen g) _

end ArithmeticCore.V.SchemeSetting2
