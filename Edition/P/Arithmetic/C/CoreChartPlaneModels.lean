/- Reading edition
Computes chart coordinates of core data as ratios of evaluated numerators. It shows each
chart gives a separating plane model when the base plane model is separable, yielding a
chart system.
-/

module
public import P.Arithmetic.C.ChartSystemWeightedQuotients
public import P.Arithmetic.I.IrreducibleCurvesHavePlaneModels

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K] {σ : RectangleRepresentation} {ξ υ : K}
  {x : σ.ChartParameterIndex → k}

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem aevalAeval_mem_adjoin (u v : K) (q : k[X][Y]) : aevalAeval u v q ∈ adjoin k {u, v} := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine mul_mem ?_ (pow_mem (subset_adjoin _ _ (by simp)) n)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial m a =>
      rw [aeval_monomial]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (subset_adjoin _ _ (by simp)) m)

namespace RectangleRepresentation

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem chart_coord_eq (c : σ.Γ) (j : Fin 3) :
    σ.chartTriple ξ υ (equation2 x) (baseNumerator x) c j =
      aevalAeval ξ υ (baseNumerator x (σ.s c j)) /
        aevalAeval ξ υ (derivative (baseEquation x)) ^ (4 * σ.chartDegree2) :=
  rfl

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem chartX_eq_ratio (hy : aevalAeval ξ υ (derivative (baseEquation x)) ≠ 0) (c : σ.Γ) :
    σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c =
      aevalAeval ξ υ (baseNumerator x (σ.s c 1)) / aevalAeval ξ υ (baseNumerator x (σ.s c 0)) := by
  rw [chartX3, chartX, chart_coord_eq, chart_coord_eq, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem chartY_eq_ratio (hy : aevalAeval ξ υ (derivative (baseEquation x)) ≠ 0) (c : σ.Γ) :
    σ.chartY3 ξ υ (equation2 x) (baseNumerator x) c =
      aevalAeval ξ υ (baseNumerator x (σ.s c 2)) / aevalAeval ξ υ (baseNumerator x (σ.s c 0)) := by
  rw [chartY3, chartY, chart_coord_eq, chart_coord_eq, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem Core.numerator_and_homogenized_derivative_ne_zero (h : Core x) (hc : IsPlaneModel ξ υ (baseEquation x)) (c : σ.Γ) :
    aevalAeval ξ υ (baseNumerator x (σ.s c 0)) ≠ 0 ∧
      aevalAeval ξ υ (σ.homogenizedDerivative (equation2 x) (baseNumerator x) c) ≠ 0 := by
  rw [← mul_ne_zero_iff, ← map_mul, Ne, hc.aeval_aeval_eq_zero_iff_dvd]
  intro hdvd
  have h1 := IsCoefficientDual.coeff_eq_zero_of_dvd_sum_smul (equation_monic x σ.baseChart) (h.nonzero c) (c := fun _ => 1)
    (by simpa using hdvd)
  exact one_ne_zero (congrFun h1 ())

private theorem Core.chart_plane_model_separating (h : Core x) (hk : NonzeroNatCastsThrough k σ.chartDegree2)
    (hc : IsPlaneModel ξ υ (baseEquation x)) (hsep : IsSeparatingElement k ξ)
    (hy : aevalAeval ξ υ (derivative (baseEquation x)) ≠ 0) (c : σ.Γ) :
    IsPlaneModel (σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c) (σ.chartY3 ξ υ (equation2 x) (baseNumerator x) c)
        (equation2 x c) ∧ IsSeparatingElement k (σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c) := by
  set u := σ.chartX3 ξ υ (equation2 x) (baseNumerator x) c with huDef
  set v := σ.chartY3 ξ υ (equation2 x) (baseNumerator x) c with hvDef2
  obtain ⟨hd, hp⟩ := h.numerator_and_homogenized_derivative_ne_zero hc c
  have hu : u * aevalAeval ξ υ (baseNumerator x (σ.s c 0)) = aevalAeval ξ υ (baseNumerator x (σ.s c 1)) := by
    rw [huDef, chartX_eq_ratio hy, div_mul_cancel₀ _ hd]
  have hWitness : v * aevalAeval ξ υ (baseNumerator x (σ.s c 0)) = aevalAeval ξ υ (baseNumerator x (σ.s c 2)) := by
    rw [hvDef2, chartY_eq_ratio hy, div_mul_cancel₀ _ hd]
  obtain ⟨h0, -, -, κ, hκ, hN⟩ := h.chart_transition_evaluation hc.aeval_eq_zero hu hWitness hd.isUnit hp.isUnit
  obtain ⟨κ', hκ', hT⟩ := exists_transition_scale (G := equation2 x) (N := baseNumerator x) hc.aeval_eq_zero hu hWitness
    hd.isUnit hp.isUnit
  have hW : aevalAeval ξ υ (σ.chartTransitionOperator (equation2 x) (baseNumerator x) c) ≠ 0 := by
    intro hw
    have hKappaPos : κ' = 0 := by
      rw [hw, zero_mul, mul_zero] at hκ'
      exact (mul_eq_zero.1 hκ').resolve_right (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hp))
    refine hd ?_
    rw [hT _ _ _ (totalDegreeLE_coordinateNumerator x c _) (h.transition c (σ.s c 0)), hKappaPos,
      zero_pow (σ.weight_pos3 _).ne', mul_zero]
  set δ := derivativeWrt k ξ
  have h1 := eval_curveDerivation_mul_dx δ hc.aeval_eq_zero (baseNumerator x (σ.s c 1))
  have hAtZero := eval_curveDerivation_mul_dx δ hc.aeval_eq_zero (baseNumerator x (σ.s c 0))
  rw [derivative_self hsep, mul_one] at h1 hAtZero
  have hl := congrArg δ hu
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hl
  have hWNondeg : aevalAeval ξ υ (σ.chartTransitionOperator (equation2 x) (baseNumerator x) c) =
      aevalAeval ξ υ (derivative (baseEquation x)) * (aevalAeval ξ υ (baseNumerator x (σ.s c 0)) ^ 2 * δ u) := by
    simp only [chartTransitionOperator, weightedCurveOperator, map_sub, map_mul]
    rw [h1, hAtZero]
    linear_combination (aevalAeval ξ υ (baseNumerator x (σ.s c 0)) * aevalAeval ξ υ (derivative (baseEquation x))) *
      hl.symm + (aevalAeval ξ υ (derivative (baseEquation x)) * δ (aevalAeval ξ υ (baseNumerator x (σ.s c 0)))) * hu
  have hδ : δ u ≠ 0 := fun h' => hW (by rw [hWNondeg, h', mul_zero, mul_zero])
  have hsu : IsSeparatingElement k u := (isSeparating_iff_derivative_ne_zero hsep).2 hδ
  have hDivBound : ∀ j : Fin 3, aevalAeval ξ υ (baseNumerator x (σ.s σ.baseChart j)) /
      aevalAeval ξ υ (baseNumerator x (σ.s σ.baseChart 0)) ∈ adjoin k {u, v} := by
    intro j
    rw [hN, hN, σ.sectionWeight, σ.sectionWeight, mul_div_mul_right _ _ (pow_ne_zero _ hκ.ne_zero)]
    exact div_mem (aevalAeval_mem_adjoin u v _) (aevalAeval_mem_adjoin u v _)
  have hdNonneg := (h.numerator_and_homogenized_derivative_ne_zero hc σ.baseChart).1
  have hξ : ξ = aevalAeval ξ υ (baseNumerator x (σ.s σ.baseChart 1)) /
      aevalAeval ξ υ (baseNumerator x (σ.s σ.baseChart 0)) := by
    have := hc.aeval_aeval_eq_zero_iff_dvd.2 h.hDividesDiff
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ hdNonneg]
  have hUpsLe2 : υ = aevalAeval ξ υ (baseNumerator x (σ.s σ.baseChart 2)) /
      aevalAeval ξ υ (baseNumerator x (σ.s σ.baseChart 0)) := by
    have := hc.aeval_aeval_eq_zero_iff_dvd.2 h.scaledFamily
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ hdNonneg]
  have htop : adjoin k {u, v} = ⊤ := by
    refine top_le_iff.1 (hc.heightBound22 ▸ adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩))
    · exact (congrArg (· ∈ adjoin k {u, v}) hξ).mpr (hDivBound 1)
    · exact (congrArg (· ∈ adjoin k {u, v}) hUpsLe2).mpr (hDivBound 2)
  exact ⟨plane_model_of_irreducible hsu.1 (equation_monic x c) h0 htop
    (irreducible_map_ratFunc (equation_monic x c) (h.irreducible hk c)), hsu⟩

theorem Core.to_chart_system (h : Core x) (hk : NonzeroNatCastsThrough k σ.chartDegree2) (hc : IsPlaneModel ξ υ (baseEquation x)) :
    σ.PlaneChartConditions ξ υ (equation2 x) (baseNumerator x) := by
  have hn : (finrank k⟮ξ⟯ K : k) ≠ 0 := by
    rw [← hc.natDegree_eq, natDegree_equation]
    exact hk _ (by have := eight_le_chartDegree σ; omega) le_rfl
  have hsep : IsSeparatingElement k ξ := separating_of_finrank_ne_zero hc.transcendental hc.heightBound22 hn
  have hy := hc.derivative_ne_zero_iff_separating.2 hsep
  have hdNonneg := (h.numerator_and_homogenized_derivative_ne_zero hc σ.baseChart).1
  refine ⟨equation_monic x, natDegree_equation x, totalDegreeLE_equation x, fun c => ?_,
    fun c => (h.chart_plane_model_separating hk hc hsep hy c).1, fun c => (h.chart_plane_model_separating hk hc hsep hy c).2, ?_, ?_⟩
  · rw [chart_coord_eq]
    exact div_ne_zero (h.numerator_and_homogenized_derivative_ne_zero hc c).1 (pow_ne_zero _ hy)
  · have := hc.aeval_aeval_eq_zero_iff_dvd.2 h.hDividesDiff
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [chartX_eq_ratio hy, this, mul_div_cancel_right₀ _ hdNonneg]
  · have := hc.aeval_aeval_eq_zero_iff_dvd.2 h.scaledFamily
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [chartY_eq_ratio hy, this, mul_div_cancel_right₀ _ hdNonneg]

end RectangleRepresentation

end ArithmeticCore.FrobeniusProjectiveFiltration
