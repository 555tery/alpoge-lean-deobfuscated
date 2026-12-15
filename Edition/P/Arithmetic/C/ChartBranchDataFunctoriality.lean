/- Reading edition
Establishes degree and monicity properties for chart and branch polynomials, proves
compatibility with ring maps, and descends validity through families detecting zero.
-/

module
public import P.Arithmetic.W.WeightedBasisAndChartTableData
public import P.Arithmetic.E.EquationTraceTableBaseChange
public import P.Arithmetic.C.ChartAndBranchPolynomialNaturality

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {R S : Type} [CommRing R] [CommRing S]

theorem WeightedBasisSetup.line_degree_pos (s : WeightedBasisSetup) (η : s.LineIndex) : 0 < s.lineDegree η := by
  rcases η with c | v
  · simp [WeightedBasisSetup.lineDegree]
  · simpa [WeightedBasisSetup.lineDegree] using s.β.d_pos

theorem WeightedBasisSetup.lineDegree_le_iterate (s : WeightedBasisSetup) (η : s.LineIndex) : s.σ.chartDegree2 * s.lineDegree η < s.traceExponentCount := by
  have hd := s.β.d_pos
  rcases η with c | v
  · simp only [WeightedBasisSetup.lineDegree, WeightedBasisSetup.traceExponentCount, Sum.elim_inl, mul_one]
    have := Nat.mul_le_mul_left s.σ.chartDegree2 hd
    omega
  · simp [WeightedBasisSetup.lineDegree, WeightedBasisSetup.traceExponentCount]

namespace ChartBranchData

variable (b : ChartBranchData s R) (f : R →+* S)

theorem equation_map (c : s.σ.Γ) : (b.filtrationRingMap f).equation2 c = (b.equation2 c).map (mapRingHom f) :=
  RectangleRepresentation.equation_map2 f b.core c

theorem coordinate_numerator_map (c : s.σ.Γ) (t : s.σ.coefficientSpace) : (b.filtrationRingMap f).chartNumerator c t = (b.chartNumerator c t).map (mapRingHom f) :=
  RectangleRepresentation.coordinateNumerator_map f b.core c t

theorem value_map (i : Fin s.β.r) : (b.filtrationRingMap f).value2 i = f (b.value2 i) := rfl

theorem quadruple_expression_map (q : IndexQuadruple (Fin s.β.r)) : (b.filtrationRingMap f).ratio_const_of_sq_eq q = f (b.ratio_const_of_sq_eq q) := by
  simp only [ratio_const_of_sq_eq, value_map, map_mul, map_sub]
  rfl

theorem restrict_to_line_map (η : s.LineIndex) : (b.filtrationRingMap f).linePolynomial2 η = (b.linePolynomial2 η).map f := by
  rcases η with c | v
  · simp [linePolynomial2]
  · simp only [linePolynomial2, Sum.elim_inr]
    exact BranchSetup.branchPolynomial_map f b.branch

theorem centre_map (η : s.LineIndex) : (b.filtrationRingMap f).lineOffset η = f (b.lineOffset η) := by
  rcases η with c | v
  · simp [lineOffset]
  · rfl

theorem offset_map (η : s.LineIndex) : (b.filtrationRingMap f).lineScale η = f (b.lineScale η) := by
  rcases η with c | v
  · simp [lineScale]
  · simp only [lineScale, Sum.elim_inr, value_map, map_sub]

theorem inverse_offset_map (η : s.LineIndex) : (b.filtrationRingMap f).inverseOffset η = f (b.inverseOffset η) := by
  rcases η with c | v
  · simp [inverseOffset]
  · rfl

theorem coordinate_substitution_map (η : s.LineIndex) : (b.filtrationRingMap f).coordPoly3 η = (b.coordPoly3 η).map f := by
  simp only [coordPoly3, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, inverse_offset_map,
    restrict_to_line_map, centre_map]

theorem auxiliary_numerator_map (η : s.LineIndex) :
    (b.filtrationRingMap f).auxiliaryNumerator2 η = (b.auxiliaryNumerator2 η).map (mapRingHom f) := by
  rcases η with c | v
  · simp only [auxiliaryNumerator2, equation_map, derivative_map, Polynomial.map_pow]
  · have hr : (b.filtrationRingMap f).ratio_const_of_sq_eq = fun q => f (b.ratio_const_of_sq_eq q) := funext (quadruple_expression_map b f)
    simp only [auxiliaryNumerator2, hr, map_markedSetPolynomial, coordinate_substitution_map, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_comp]

theorem line_data_map (sc : ExtendedBasisIndex s.σ.g → R) (η : s.LineIndex) :
    (b.filtrationRingMap f).eventual_base_mem (fun i => f (sc i)) η = (b.eventual_base_mem sc η).filtrationRingMap f := by
  simp only [eventual_base_mem, PlaneCoordinateData.filtrationRingMap, equation_map, restrict_to_line_map, centre_map, offset_map,
    inverse_offset_map, PlaneCoordinateData.mk.injEq, true_and]
  refine ⟨rfl, funext fun c => ?_, trivial⟩
  rcases c with i | _ | _
  · simp [coordinate_numerator_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    rfl
  · simp [Polynomial.map_mul, Polynomial.map_C]
  · simp [auxiliary_numerator_map, Polynomial.map_mul, Polynomial.map_C]

theorem line_data_coordinate_substitution (sc : ExtendedBasisIndex s.σ.g → R) (η : s.LineIndex) : (b.eventual_base_mem sc η).coordPoly3 = b.coordPoly3 η := rfl

theorem map_map3 {T : Type} [CommRing T] (g : S →+* T) : (b.filtrationRingMap f).filtrationRingMap g = b.filtrationRingMap (g.comp f) := by
  simp only [filtrationRingMap, RingHom.comp_apply, Polynomial.map_map, mapRingHom_comp]

theorem equation_monic_of_degree (c : s.σ.Γ) : MonicOfDegree s.σ.chartDegree2 (b.equation2 c) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.equation2 c) 0]⟩
  · exact monic_of_degree_of_natDegree_eq (RectangleRepresentation.equation_monic _ _) (RectangleRepresentation.natDegree_equation _ _)

theorem restrict_to_line_monic_of_degree (η : s.LineIndex) : MonicOfDegree (s.lineDegree η) (b.linePolynomial2 η) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.linePolynomial2 η) 0]⟩
  rcases η with c | v
  · exact monic_of_degree_of_natDegree_eq monic_X (by simp [linePolynomial2, WeightedBasisSetup.lineDegree])
  · exact monic_of_degree_of_natDegree_eq (BranchSetup.branchPolynomial_monic _) (BranchSetup.natDegree_branchPolynomial _)

theorem exists_finite_subring_data : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ b' : ChartBranchData s A, b'.filtrationRingMap A.subtype = b := by
  refine ⟨Set.range b.core ∪ Set.range b.branch ∪
      Set.range (fun p : Σ k : PluricanonicalIndex s.σ.g, Fin (weightSpaceDimension s.σ.g k.1) × BivariateCoeffIndex (k.1 * s.σ.chartDegree2 ^ 2) =>
        b.left p.1 p.2.1 p.2.2) ∪ {b.U, b.invU, b.q, b.scale33} ∪
      ⋃ η, bivariateCoeffSet (b.numer3 η) ∪ coeffRange (b.denom η) ∪ coeffRange (b.numerator4 η), ?_, fun A hA => ?_⟩
  · exact ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.toFinite _)).union (Set.finite_iUnion fun η =>
        ((bivariate_coeff_set_finite _).union (coeff_set_finite _)).union (coeff_set_finite _))
  choose cof hKappaBound using fun η => exists_bivariate_lift_of_coeff_subset (A := A) (q := b.numer3 η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩))
  choose den hden using fun η => exists_lift_of_coeffs_subset2 (A := A) (q := b.denom η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩))
  choose output hwit using fun η => exists_lift_of_coeffs_subset2 (A := A) (q := b.numerator4 η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩))
  refine ⟨⟨fun l => ⟨b.core l, hA (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))⟩,
    fun l => ⟨b.branch l, hA (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))⟩,
    fun k a c => ⟨b.left k a c, hA (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))⟩,
    ⟨b.U, hA (Or.inl (Or.inr (Or.inl rfl)))⟩, ⟨b.invU, hA (Or.inl (Or.inr (Or.inr (Or.inl rfl))))⟩,
    ⟨b.q, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
    ⟨b.scale33, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩, cof, den, output, b.degree12⟩, ?_⟩
  simp only [filtrationRingMap, hKappaBound, hden, hwit]
  rfl

variable {b}

theorem line_data_generator_change_conditions (h : BranchSetup.BranchParameterConditions b.branch b.core) (sc : ExtendedBasisIndex s.σ.g → R) (η : s.LineIndex) :
    (b.eventual_base_mem sc η).GeneratorChangeConditions s.σ.chartDegree2 (s.lineDegree η) := by
  refine ⟨b.equation_monic_of_degree _, b.restrict_to_line_monic_of_degree η, ?_⟩
  rcases η with c | v
  · simp [eventual_base_mem, lineScale, inverseOffset]
  · exact h.inverse _ _ (Ne.symm v.2.1)

private theorem map_deflated_fiber_relation (η : s.LineIndex) :
    (b.numer3 η * (derivative (b.equation2 (s.lineChart η)) ^ s.σ.chartDegree2 * C (derivative (b.linePolynomial2 η))) -
      C (C (b.lineScale η)) * b.auxiliaryNumerator2 η * C ((b.denom η).comp (b.coordPoly3 η))).map (mapRingHom f) =
    (b.filtrationRingMap f).numer3 η * (derivative ((b.filtrationRingMap f).equation2 (s.lineChart η)) ^ s.σ.chartDegree2 *
      C (derivative ((b.filtrationRingMap f).linePolynomial2 η))) - C (C ((b.filtrationRingMap f).lineScale η)) * (b.filtrationRingMap f).auxiliaryNumerator2 η *
      C (((b.filtrationRingMap f).denom η).comp ((b.filtrationRingMap f).coordPoly3 η)) := by
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, coe_mapRingHom,
    derivative_map, equation_map, restrict_to_line_map, offset_map, auxiliary_numerator_map, coordinate_substitution_map,
    Polynomial.map_comp]
  rfl

theorem Valid2.map (h : b.Valid2) : (b.filtrationRingMap f).Valid2 := by
  refine ⟨h.core.map f, h.branch.map f, fun k => (h.independent k).map f, ?_, ?_, fun η => (h.nonzero η).map f,
    fun η => ?_⟩
  · change f b.U * f b.invU = 1
    rw [← map_mul, h.mulInvU, map_one]
  · change f b.q * f b.scale33 = 1
    rw [← map_mul, h.mulInvQ, map_one]
  · have := Polynomial.map_dvd (mapRingHom f) (h.numer3 η)
    rw [map_deflated_fiber_relation, ← equation_map] at this
    exact this

private theorem exists_detecting_subfamily {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)]
    {f : ∀ o, R →+* T o} (hf : JointlyDetectsZero f) :
    ∃ o : {r : R // r ≠ 0} → Ω, JointlyDetectsZero fun r => f (o r) := by
  have hex : ∀ r : {r : R // r ≠ 0}, ∃ o, f o r.1 ≠ 0 := fun r =>
    not_forall.1 fun hr => r.2 (hf _ hr)
  choose o ho using hex
  refine ⟨o, fun r hr => ?_⟩
  by_contra h0
  exact ho ⟨r, h0⟩ (hr ⟨r, h0⟩)

theorem Valid2.of_jointly_injective_maps {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : JointlyDetectsZero f) (h : ∀ o, (b.filtrationRingMap (f o)).Valid2) : b.Valid2 := by
  obtain ⟨o, ho⟩ := exists_detecting_subfamily hf
  refine ⟨?_, ?_, fun k => ?_, ?_, ?_, fun η => ?_, fun η => ?_⟩
  · exact (RectangleRepresentation.core_closed (ι := s.σ.ChartParameterIndex) id).of_jointly_injective_maps _ ho (x := b.core) fun r => (h (o r)).core
  · exact (BranchSetup.branch_conditions_closed (ι := s.σ.ChartParameterIndex ⊕ s.β.BranchParameterIndex) Sum.inl Sum.inr).of_jointly_injective_maps _ ho
      (x := Sum.elim b.core b.branch) fun r => (h (o r)).branch
  · exact (RectangleRepresentation.independence_closed (ι := s.σ.ChartParameterIndex ⊕ Fin (weightSpaceDimension s.σ.g k.1) × BivariateCoeffIndex (k.1 * s.σ.chartDegree2 ^ 2))
      (fun a => s.basis ⟨k, a⟩) Sum.inl fun a q => Sum.inr (a, q)).of_jointly_injective_maps _ ho
      (x := Sum.elim b.core fun p => b.left k p.1 p.2) fun r => (h (o r)).independent k
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).mulInvU
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).mulInvQ
  · exact hf.coeffProduct_eq_one_map fun o => (h o).nonzero η
  · refine hf.polynomial.dvd_of_monic (RectangleRepresentation.equation_monic _ _) fun o => ?_
    rw [map_deflated_fiber_relation, ← equation_map]
    exact (h o).numer3 η

end ChartBranchData

end ArithmeticCore.FrobeniusProjectiveFiltration
