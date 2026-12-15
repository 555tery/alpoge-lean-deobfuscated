/- Reading edition
Shows that a separating plane chart covering a place yields a lift with zero x-coordinate,
regular lifts, vanishing differential divisor, and that a unit resultant certificate
implies coverage.
-/

module
public import P.Arithmetic.G.GoodReductionChartRegularity
public import P.Arithmetic.U.UniformizersAtSmoothPlanePoints
public import P.Arithmetic.L.LocalDerivativeValuationBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open coordinateData.V FunctionFields Polynomial WittTwo
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittTwo p k) A] [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K]

namespace SeparatingPlaneChart
variable {M : WittCurveModel p k K A} {E : α → A} {c : SeparatingPlaneChart M E} {P : Place2 k K}

theorem exists_lift_x_coord_zero (c : SeparatingPlaneChart M E) : ∃ φ : M.Lift, φ.secondCoordinate c.x = 0 :=
  M.exists_lift_second_coord_zero (d := derivativeWrt k (M.red c.x)) (by rw [derivative_self c.is_separating_parameter2]; exact one_ne_zero)

theorem Good.exists_regular_lift (h : c.Good P) : ∃ φ : M.Lift, M.IsLocallyBoundedLift E P φ := by
  obtain ⟨φ, hφ⟩ := c.exists_lift_x_coord_zero
  exact ⟨φ, h.regular_of_lift_x_le_one (by rw [hφ, map_zero]; exact zero_le)⟩

omit [CharP K p] in
theorem Good.differentialDivisor_eq_zero (h : c.Good P) : differentialDivisor k (M.red c.x) P = 0 := by
  rw [differentialDivisor_apply c.is_separating_parameter2]
  exact IsRegularChartAt.differentialOrder_eq_zero h (c.monic.map _) c.aeval_aeval_reduce_coeffs_eq_zero c.heightBound22

omit [CharP K p] in
theorem Good.valuation_differential_eq_exp_divisor (hx : IsSeparatingElement k M.base_proof) (h : c.Good P) :
    P.1 (derivativeWrt k M.base_proof (M.red c.x)) = WithZero.exp (differentialDivisor k M.base_proof P) := by
  have hf : derivativeWrt k M.base_proof (M.red c.x) ≠ 0 := (isSeparating_iff_derivative_ne_zero hx).1 c.is_separating_parameter2
  have h1 := DFunLike.congr_fun (differentialDivisor_change hx c.is_separating_parameter2) P
  rw [Finsupp.add_apply, principal_divisor_apply, h.differentialDivisor_eq_zero] at h1
  rw [Place2.v_eq_sum_V P hf]
  congr 1
  omega

theorem Good.point_condition_of_chart_cover (hx : IsSeparatingElement k M.base_proof) (h : c.Good P) : M.HasLocalDifferentialWitness E P :=
  ⟨c.x, h.x_mem_regular_subalgebra, h.valuation_differential_eq_exp_divisor hx⟩

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem covers_of_resultant_unit (hx : P.1 (M.red c.x) ≤ 1) {U : k[X][Y]} {n : K}
    (h : aevalAeval (M.red c.x) (M.red c.y) (derivative (reduceCoeffs2 c.G) * U) = n) (hn : P.1 n = 1) :
    c.Good P := by
  have hy := valuation_root_le_one_of_monic P (c.monic.map _) c.aeval_aeval_reduce_coeffs_eq_zero hx
  have hD := valuation_aevalAeval_le_one P hx hy (derivative (reduceCoeffs2 c.G))
  have hU := valuation_aevalAeval_le_one P hx hy U
  have hle : P.1 n ≤ P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (reduceCoeffs2 c.G))) := by
    rw [← h, map_mul, map_mul]
    exact mul_le_of_le_one_right' hU
  unfold Good IsRegularChartAt
  rw [hn] at hle
  exact ⟨hx, le_antisymm hD hle⟩

end SeparatingPlaneChart
end ArithmeticCore.FrobeniusProjectiveFiltration
