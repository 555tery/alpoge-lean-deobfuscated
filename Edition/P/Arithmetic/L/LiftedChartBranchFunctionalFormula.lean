/- Reading edition
Relates reduced chart numerators to divisor bounds, establishes local Witt bounds at
branch fibres and infinity, and expresses a functional as a sum over branch values.
-/

module
public import P.Arithmetic.W.WittLiftedSeparatingPlaneCharts
public import P.Arithmetic.B.BranchConditionsFromFrameIdentities
public import P.Arithmetic.W.WittLiftBranchSumFormula

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K]
  [CharP K p] [CommRing A] [Algebra (WittTwo p k) A] {σ : RectangleRepresentation} {x : σ.ChartParameterIndex → WittTwo p k}
  {M : WittCurveModel p k K A} {z : A}
  {β : BranchSetup σ} {y : β.BranchParameterIndex → WittTwo p k}

open RectangleRepresentation BranchSetup

namespace RectangleRepresentation.LiftedChartData

omit [IsAlgClosed k] [hasGraphSizeBound k K] [CharP K p] in
theorem red_aeval_branch_polynomial (M : WittCurveModel p k K A) (y : β.BranchParameterIndex → WittTwo p k) :
    M.red (aeval M.coord (branchPolynomial y)) = aeval M.base_proof (branchPolynomial (firstCoeffs y)) := by
  rw [M.red_aeval_eq_aeval_map_first_coeff, ← branchPolynomial_map]

omit [Fact p.Prime] [IsAlgClosed k] [hasGraphSizeBound k K] [CharP K p] in
private theorem valuation_aeval_le_one2 {P : Place2 k K} {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (valuation_constant_le_one P a) (pow_le_one' ht n)

variable (h : LiftedChartData x M z) (hy : BranchParameterConditions y x)
include h

omit [CharP K p] in
private theorem section_valuation_eq_chart_numerator {c : σ.Γ} {P : Place2 k K} (hc : (h.chart2 c).Good P) (s : σ.coefficientSpace) :
    P.1 (σ.sectionValue3 M.base_proof (M.red z) (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)) s) =
      P.1 (M.red (aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c s))) *
        WithZero.exp (((σ.wt s : ℤ) • differentialDivisor k M.base_proof) P) := by
  rw [h.realizes_atlas_of_plane_model.value c s, h.realizes_atlas_of_plane_model.toIsPlaneAtlas.to_chart_system.valuation_transition ((h.good_iff_chart_good_at c P).1 hc),
    M.red_aevalAeval, h.red_chart_x, h.red_chart_y, reduce_coordinate_numerator]

omit [CharP K p] in
private theorem valuation_eq_one_iff_attains_divisor_bound {c : σ.Γ} {P : Place2 k K} (hc : (h.chart2 c).Good P) (s : σ.coefficientSpace) :
    P.1 (M.red (aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c s))) = 1 ↔
      AttainsDivisorBound ((σ.wt s : ℤ) • differentialDivisor k M.base_proof)
        (σ.sectionValue3 M.base_proof (M.red z) (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)) s) P := by
  rw [AttainsDivisorBound, h.section_valuation_eq_chart_numerator hc s]
  constructor
  · intro e
    rw [e, one_mul]
  · intro e
    exact (mul_eq_right₀ WithZero.exp_ne_zero).1 e

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] h in
private theorem section_at_chart_label_eq (c : σ.Γ) (j : Fin 3) :
    σ.sectionValue3 M.base_proof (M.red z) (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)) (σ.s c j) =
      σ.chartTriple M.base_proof (M.red z) (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)) c j := by
  change σ.baseSectionEval _ _ _ (σ.wt (σ.s c j)) _ = σ.baseSectionEval _ _ _ 4 _
  rw [σ.sectionWeight]

omit [CharP K p] in
private theorem base_numerator_unit_iff_attains {c : σ.Γ} {P : Place2 k K} (hc : (h.chart2 c).Good P) (j : Fin 3) :
    P.1 (M.red (aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (σ.s σ.baseChart j)))) = 1 ↔
      AttainsDivisorBound (((4 : ℕ) : ℤ) • differentialDivisor k M.base_proof)
        (σ.chartTriple M.base_proof (M.red z) (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)) σ.baseChart j)
        P := by
  rw [h.valuation_eq_one_iff_attains_divisor_bound hc, σ.sectionWeight, section_at_chart_label_eq]

theorem coord_mem_regular_subalgebra {P : Place2 k K} (hP : P.1 M.base_proof ≤ 1) : M.coord ∈ M.regularSubalgebra2 (evaluatedSection x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.exists_good_chart P
  have hA := h.realizes_atlas_of_plane_model.toIsPlaneAtlas
  have hex := ((hA.chart2 σ.baseChart).toBasePointFreeGeneratingTriple.valuation_le_one_iff_nonvanishing P).1
    (by rw [← chartX3, hA.xEq]; exact hP)
  have hmul := h.chart_x_transition c σ.baseChart
  rw [h.base_chart_coordinates.1] at hmul
  exact WittCurveModel.mem_regularSubalgebra_of_mul_unit (hc.aeval_aeval_mem_regular_subalgebra _) ((h.base_numerator_unit_iff_attains hc 0).2 hex)
    (hc.aeval_aeval_mem_regular_subalgebra _) hmul

include hy

omit [CharP K p] in
theorem branch_conditions : β.BranchConditions M.base_proof
    (σ.sectionValue3 M.base_proof (M.red z) (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)))
    (branchPolynomial (firstCoeffs y)) (branchValue (firstCoeffs y)) :=
  (hy.map firstCoeff).branch_conditions h.realizes_atlas_of_plane_model

theorem normalized_bound_branch_difference (i : Fin β.r) {P : Place2 k K}
    (hP : P.1 (M.red (aeval M.coord (branchPolynomial y)) - algebraMap k K (firstCoeff (branchValue y i))) < 1) :
    M.HasBoundedNormalizedSecondCoordinate (evaluatedSection x M.coord z) P
      (aeval M.coord (branchPolynomial y) - algebraMap (WittTwo p k) A (branchValue y i)) := by
  rw [red_aeval_branch_polynomial] at hP
  obtain ⟨e, -, -, hFactor3, hEtaLeOne, htop, hbot⟩ := (h.branch_conditions hy).two_le_genus_of_power_relation P i hP
  obtain ⟨c, hc⟩ := h.exists_good_chart P
  obtain ⟨κ, hκ, hWitness⟩ := h.exists_triangular_factorization c
  have hfac : (aeval M.coord (branchPolynomial y) - algebraMap (WittTwo p k) A (branchValue y i)) *
      aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (β.bot i e)) =
      aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (β.top i e)) *
        aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c β.eta) ^ (e.val + 1) := by
    obtain ⟨q, hq⟩ := hy.identities.factor i e
    have e0 := congrArg (aevalAeval M.coord z) hq
    rw [map_sub, map_mul (aevalAeval M.coord z) (baseEquation x), h.aeval_eq_zero, zero_mul, sub_eq_zero] at e0
    simp only [map_mul, map_pow, hWitness, aevalAeval_C, map_sub, aeval_C, β.eq_zero_of_large_weight] at e0
    refine (hκ.pow (σ.wt (β.bot i e))).mul_right_cancel ?_
    rw [β.eq_zero_of_large_weight]
    linear_combination e0
  have hw := h.section_valuation_eq_chart_numerator hc β.eta
  have hZPos : M.red (aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c β.eta)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hw
    exact hFactor3 ((Valuation.zero_iff _).1 hw)
  have hOneLeZ : P.ord2 (M.red (aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c β.eta))) ≤ 1 := by
    rw [P.v_eq_sum_V hFactor3, P.v_eq_sum_V hZPos, ← WithZero.exp_add] at hw
    have := WithZero.exp_injective hw
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  exact WittCurveModel.normalized_bound_of_factorization hfac (hc.aeval_aeval_mem_regular_subalgebra _) ((h.valuation_eq_one_iff_attains_divisor_bound hc _).2 hbot)
    (hc.aeval_aeval_mem_regular_subalgebra _) ((h.valuation_eq_one_iff_attains_divisor_bound hc _).2 htop) (hc.aeval_aeval_mem_regular_subalgebra _) hZPos hOneLeZ

omit hy in
theorem normalized_bound_branch_at_infinity (y : β.BranchParameterIndex → WittTwo p k) {P : Place2 k K} (hP : 1 < P.1 M.base_proof) :
    M.HasBoundedNormalizedSecondCoordinate (evaluatedSection x M.coord z) P (aeval M.coord (branchPolynomial y)) := by
  have hA := h.realizes_atlas_of_plane_model.toIsPlaneAtlas
  obtain ⟨c, hc⟩ := h.exists_good_chart P
  have hmul : M.coord * aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (σ.s σ.baseChart 0)) =
      aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (σ.s σ.baseChart 1)) := by
    have hm := h.chart_x_transition c σ.baseChart
    rwa [h.base_chart_coordinates.1] at hm
  have hex := ((hA.chart2 σ.baseChart).toBasePointFreeGeneratingTriple.free P).resolve_left fun e => (not_le.2 hP) (by
    rw [← hA.xEq]
    exact ((hA.chart2 σ.baseChart).toBasePointFreeGeneratingTriple.valuation_le_one_iff_nonvanishing P).2 e)
  have h1 := (h.base_numerator_unit_iff_attains hc 1).2 hex
  have hN1 : IsUnit (aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (σ.s σ.baseChart 1))) :=
    M.isUnitOfRedNeZero _ fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  have huw : M.coord * (aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (σ.s σ.baseChart 0)) *
      Ring.inverse (aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (σ.s σ.baseChart 1)))) = 1 := by
    rw [← mul_assoc, hmul, Ring.mul_inverse_cancel _ hN1]
  have hw := WittCurveModel.mem_regularSubalgebra_of_mul_unit (hc.aeval_aeval_mem_regular_subalgebra _) h1 (hc.aeval_aeval_mem_regular_subalgebra _)
    (u := aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (σ.s σ.baseChart 0)) *
      Ring.inverse (aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (σ.s σ.baseChart 1))))
    (by rw [mul_assoc, Ring.inverse_mul_cancel _ hN1, mul_one])
  have hrw := eq_inv_of_mul_eq_one_right (by rw [← map_mul, huw, map_one] : M.red M.coord * M.red _ = 1)
  have hXiNeZero : M.base_proof ≠ 0 := fun e => by simp [e] at hP
  refine WittCurveModel.normalized_bound_monic_aeval_of_inv huw hw ?_ (WittCurveModel.normalized_bound_of_integral hw ?_ ?_) (branchPolynomial_monic y)
  · rw [hrw, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hP
  · rw [hrw]
    exact inv_ne_zero hXiNeZero
  · rw [hrw, ← zpow_neg_one, P.order_zpow2]
    have := hA.degreeEq2 P
    linarith

theorem functional_eq_sum_branch_values (hk : NonzeroNatCastsThrough k (σ.chartDegree2 * β.d)) (F : RegularLiftFamily M (evaluatedSection x M.coord z))
    {f : K} (hf : f ∈ pluricanonicalSpace k M.base_proof (p + 1)) :
    F.liftFunctional f = ∑ i, residueSum k (aeval M.base_proof (branchPolynomial (firstCoeffs y)))
      (fiberSupportedValue (aeval M.base_proof (branchPolynomial (firstCoeffs y))) (firstCoeff (branchValue y i))
        (f / derivativeWrt k M.base_proof (aeval M.base_proof (branchPolynomial (firstCoeffs y))) ^ (p + 1) *
          wittShiftCorrection (branchValue y i) (aeval M.base_proof (branchPolynomial (firstCoeffs y))))) := by
  have hB := h.branch_conditions hy
  have hdNonneg := β.d_pos
  have hn := σ.eight_le_chartDegree
  have hξ : ∀ P : Place2 k K, P.1 (M.red (aeval M.coord (branchPolynomial y))) ≤ 1 → P.1 M.base_proof ≤ 1 := by
    intro P ht
    by_contra hP
    have h1 := (hB.infinity P hP).2
    rw [red_aeval_branch_polynomial] at ht
    have := (P.order_nonneg_iff_valuation_le_one2 _).2 ht
    omega
  rw [← red_aeval_branch_polynomial M y]
  refine F.functional_eq_sum_over_branch_fibers h.is_separating_parameter2 h.point_condition_of_chart_cover (by rw [red_aeval_branch_polynomial]; exact hB.is_separating_parameter2)
    hB.injective (fun i P hP => ⟨h.normalized_bound_branch_difference hy i hP, ?_⟩)
    (fun P hP => ⟨h.normalized_bound_branch_at_infinity y (lt_of_not_ge fun c => (not_le.2 hP) ?_), ?_⟩)
    (fun P h1 hP => ⟨?_, ?_⟩) hf
  · rw [red_aeval_branch_polynomial] at hP ⊢
    obtain ⟨e, he, -⟩ := hB.two_le_genus_of_power_relation P i hP
    have := hk (e.val + 1) (Nat.succ_pos _) (by have := e.isLt; omega)
    have heBound2 : P.ord2 (aeval M.base_proof (branchPolynomial (firstCoeffs y)) - algebraMap k K (firstCoeff (y (.value i)))) =
        e.val + 1 := he
    rw [heBound2]
    exact_mod_cast this
  · rw [red_aeval_branch_polynomial]
    exact valuation_aeval_le_one2 c _
  · have hP' : ¬P.1 M.base_proof ≤ 1 := fun c => (not_le.2 hP) (by rw [red_aeval_branch_polynomial]; exact valuation_aeval_le_one2 c _)
    rw [red_aeval_branch_polynomial, (hB.infinity P hP').2]
    have := hk β.d hdNonneg (Nat.le_mul_of_pos_left _ (by omega))
    push_cast
    exact neg_ne_zero.2 this
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (h.coord_mem_regular_subalgebra (hξ P hP))) (aeval_mem_adjoin_singleton _ _)
  · have hs : IsSeparatingElement k (M.red (aeval M.coord (branchPolynomial y))) := by rw [red_aeval_branch_polynomial]; exact hB.is_separating_parameter2
    rw [differentialDivisor_apply hs P, red_aeval_branch_polynomial]
    refine hB.degreeEq2 P (hξ P hP) fun i => ?_
    have := (h1 i).ge
    rw [red_aeval_branch_polynomial] at this
    exact not_lt.2 this

end RectangleRepresentation.LiftedChartData

end ArithmeticCore.FrobeniusProjectiveFiltration
