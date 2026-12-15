/- Reading edition
Shows that arithmetic data descend to subrings containing finitely many coefficients and
that validity is preserved by ring maps and detected by jointly injective families.
-/

module
public import P.Arithmetic.C.ChartBranchDataFunctoriality
public import P.Arithmetic.C.ChartPairArithmeticTables

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {R S : Type} [CommRing R] [CommRing S]

namespace RationalEquationData

variable (P : RationalEquationData R) (b : ChartBranchData s R) (A B : s.σ.Γ) (e : ℕ)

theorem map_map3 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (P.filtrationRingMap f).filtrationRingMap g = P.filtrationRingMap (g.comp f) := by
  simp only [RationalEquationData.filtrationRingMap, Polynomial.map_map, mapRingHom_comp, RingHom.comp_apply]

theorem normalized_constant_coeff_map (f : R →+* S) : (P.filtrationRingMap f).normalizedConstantCoeff = P.normalizedConstantCoeff.map f := by
  simp only [normalizedConstantCoeff, RationalEquationData.filtrationRingMap, coeff_map, coe_mapRingHom, Polynomial.map_mul, map_C]

theorem constraint_coeffs_finite : (P.selectiveStack b A e).Finite := by
  exact (((((((((bivariate_coeff_set_finite _).union (bivariate_coeff_set_finite _)).union (bivariate_coeff_set_finite _)).union
    (bivariate_coeff_set_finite _)).union (bivariate_coeff_set_finite _)).union (coeff_set_finite _)).union (coeff_set_finite _)).union
      (coeff_set_finite _)).union (Set.finite_iUnion fun _ => bivariate_coeff_set_finite _)).insert _

theorem constraint_coeffs_map (f : R →+* S) : (P.filtrationRingMap f).selectiveStack (b.filtrationRingMap f) A e = f '' P.selectiveStack b A e := by
  have hG : (b.equation2 A).Monic := RectangleRepresentation.equation_monic b.core A
  simp only [selectiveStack, Set.image_insert_eq, Set.image_union, Set.image_iUnion, ← bivariate_coeff_set_map, ← coeff_set_map,
    ChartBranchData.equation_map, ChartBranchData.coordinate_numerator_map, normalized_constant_coeff_map, ← Polynomial.map_pow,
    ← map_modByMonic _ hG]
  rfl

theorem exists_finite_subring_data : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ P' : RationalEquationData A, P'.filtrationRingMap A.subtype = P := by
  refine ⟨bivariateCoeffSet P.num ∪ bivariateCoeffSet P.den ∪ bivariateCoeffSet P.leftPoly3 ∪ bivariateCoeffSet P.rightPoly3 ∪
    coeffRange P.n ∪ coeffRange P.poly8 ∪ coeffRange P.a ∪ bivariateCoeffSet P.χ ∪ {P.lcInv}, ?_, fun A hA => ?_⟩
  · exact ((((((((bivariate_coeff_set_finite _).union (bivariate_coeff_set_finite _)).union (bivariate_coeff_set_finite _)).union
      (bivariate_coeff_set_finite _)).union (coeff_set_finite _)).union (coeff_set_finite _)).union (coeff_set_finite _)).union
        (bivariate_coeff_set_finite _)).union (Set.finite_singleton _)
  simp only [Set.union_subset_iff, Set.singleton_subset_iff] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hAuxBound⟩, hGrowth⟩ := hA
  obtain ⟨num, hnum⟩ := exists_bivariate_lift_of_coeff_subset h1
  obtain ⟨den, hden⟩ := exists_bivariate_lift_of_coeff_subset h2
  obtain ⟨pc, hpc⟩ := exists_bivariate_lift_of_coeff_subset h3
  obtain ⟨weight_const_eq_mul_sum, hwc⟩ := exists_bivariate_lift_of_coeff_subset h4
  obtain ⟨n, hn⟩ := exists_lift_of_coeffs_subset2 h5
  obtain ⟨w, hw⟩ := exists_lift_of_coeffs_subset2 h6
  obtain ⟨a, ha⟩ := exists_lift_of_coeffs_subset2 h7
  obtain ⟨χ, hχ⟩ := exists_bivariate_lift_of_coeff_subset hAuxBound
  refine ⟨⟨num, den, pc, weight_const_eq_mul_sum, n, w, P.degree12, a, χ, ⟨P.lcInv, hGrowth⟩⟩, ?_⟩
  simp only [RationalEquationData.filtrationRingMap, hnum, hden, hpc, hwc, hn, hw, ha, hχ, Subring.coe_subtype]

variable {P b A B e}

theorem Valid2.map (h : P.Valid2 b A B e) (f : R →+* S) :
    (P.filtrationRingMap f).Valid2 (b.filtrationRingMap f) A B e := by
  have hE : (b.filtrationRingMap f).equation2 = fun c => (b.equation2 c).map (mapRingHom f) :=
    funext (ChartBranchData.equation_map b f)
  have hN : (b.filtrationRingMap f).chartNumerator A = fun t => (b.chartNumerator A t).map (mapRingHom f) :=
    funext (ChartBranchData.coordinate_numerator_map b f A)
  have hD {x y : R[X][Y]} (hxy : x ∣ y) : x.map (mapRingHom f) ∣ y.map (mapRingHom f) :=
    Polynomial.map_dvd _ hxy
  refine ⟨?_, h.nonzero.map f, ?_, ?_, h.equation3.map _, fun j => ?_, ?_, ?_, ?_⟩
  · rw [hE, hN]
    simpa [RationalEquationData.filtrationRingMap] using hD h.fraction
  · rw [hE]
    simpa [RationalEquationData.filtrationRingMap, derivative_map] using hD h.polar
  · rw [hE, normalized_constant_coeff_map]
    simpa [RationalEquationData.filtrationRingMap, weightedCurveOperator_map] using hD h.wronskian
  · simp only [RationalEquationData.filtrationRingMap, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (h.coeffDegreeBound j)
  · rw [hE, hN]
    simpa [RationalEquationData.filtrationRingMap, Polynomial.map_sum, RectangleRepresentation.homogenizedDerivative_map] using hD h.eqn
  · rw [normalized_constant_coeff_map]
    exact h.chartCoeff2.map f
  · rw [normalized_constant_coeff_map]
    simpa [RationalEquationData.filtrationRingMap] using Polynomial.map_dvd f h.hCoeffDvd2

theorem Valid2.of_jointly_injective_maps {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : JointlyDetectsZero f)
    (h : ∀ o, (P.filtrationRingMap (f o)).Valid2 (b.filtrationRingMap (f o)) A B e) : P.Valid2 b A B e := by
  have hF := hf.polynomial
  have hG : (b.equation2 A).Monic := RectangleRepresentation.equation_monic b.core A
  have hE (o : Ω) : (b.filtrationRingMap (f o)).equation2 = fun c => (b.equation2 c).map (mapRingHom (f o)) :=
    funext (ChartBranchData.equation_map b (f o))
  have hN (o : Ω) : (b.filtrationRingMap (f o)).chartNumerator A = fun t => (b.chartNumerator A t).map (mapRingHom (f o)) :=
    funext (ChartBranchData.coordinate_numerator_map b (f o) A)
  have hnorm : MonicOfDegree (s.σ.chartDegree2 * s.σ.chartDegree2) P.normalizedConstantCoeff :=
    hf.monicOfDegree_map fun o => normalized_constant_coeff_map P (f o) ▸ (h o).chartCoeff2
  refine ⟨hF.dvd_of_monic hG fun o => ?_, hf.coeffProduct_eq_one_map fun o => (h o).nonzero, hF.dvd_of_monic hG fun o => ?_,
    hF.dvd_of_monic hG fun o => ?_, hF.monicOfDegree_map fun o => (h o).equation3, fun j => hf.natDegree_le2 fun o => ?_,
    hF.dvd_of_monic hG fun o => ?_, hnorm, hf.dvd_of_monic (hnorm.monic3.pow e) fun o => ?_⟩
  · have h1 := (h o).fraction
    rw [hE, hN] at h1
    simpa [RationalEquationData.filtrationRingMap] using h1
  · have h1 := (h o).polar
    rw [hE] at h1
    simpa [RationalEquationData.filtrationRingMap, derivative_map] using h1
  · have h1 := (h o).wronskian
    rw [hE, normalized_constant_coeff_map] at h1
    simpa [RationalEquationData.filtrationRingMap, weightedCurveOperator_map] using h1
  · simpa [RationalEquationData.filtrationRingMap, coeff_map] using (h o).coeffDegreeBound j
  · have h1 := (h o).eqn
    rw [hE, hN] at h1
    simpa [RationalEquationData.filtrationRingMap, Polynomial.map_sum, RectangleRepresentation.homogenizedDerivative_map] using h1
  · have h1 := (h o).hCoeffDvd2
    rw [normalized_constant_coeff_map] at h1
    simpa [RationalEquationData.filtrationRingMap] using h1

end RationalEquationData

end ArithmeticCore.FrobeniusProjectiveFiltration
