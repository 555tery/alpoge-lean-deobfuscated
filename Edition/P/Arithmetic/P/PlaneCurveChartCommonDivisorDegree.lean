/- Reading edition
Shows that for a smooth plane curve chart some small shift j makes every common divisor
with its derivative and a directional derivative of degree below N(N−1)−2N.
-/

import P.Arithmetic.P.PlaneCurveShearChart
import P.Arithmetic.P.PlaneCurveChartHomogeneity
import P.Arithmetic.C.ChartDerivativeChainRule
import P.Arithmetic.P.PlaneCurveChartIrreducibility
import P.Arithmetic.R.ResultantBaseChange
import P.Arithmetic.R.ResultantVanishesIffCommonRoot
import P.Arithmetic.C.CoprimeResultantCriterion
import P.Arithmetic.R.ResultantWithDerivativeNonzero
import P.Arithmetic.S.ShearCoefficientAvoidsSingularities

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

theorem exists_direction_common_divisor_degree_lt [CharZero F] {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) F} (hS : ProjectiveSmoothnessCondition N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ h : BinaryPolynomial F, h ∣ normInAdjoinRoot (normalizedSpecialization G u v) (derivative (normalizedSpecialization G u v)) →
      h ∣ normInAdjoinRoot (normalizedSpecialization G u v) (weightedDirectionalDerivative (normalizedSpecialization G u v) 1 j (MvPolynomial.C ((j : F) ^ 2))) →
        h.totalDegree + 2 * N < 1 * N * (N - 1) := by
  set G' := normalizedSpecialization G u v
  have hF : WeightedMonicForm 1 N G' := coord_dual_masked_pushforward hS.1 hc
  have hΔ : normInAdjoinRoot G' (derivative G') ≠ 0 := resultant_derivative_ne_zero hF.monic (irreducible_lift_masked_pushforward hS hc)
  obtain ⟨j, hj, hJProp⟩ := exists_direction_nonzero_over_discriminant hF hΔ (fun x y z hp => masked_pushforward_gradient_ne_zero hS hc hp)
  refine ⟨j, hj, fun h h1 h2 => ?_⟩
  have hdeg : (normInAdjoinRoot G' (derivative G')).IsHomogeneous (N * (1 * (N - 1))) := resultant_isHomogeneous hF
  have h0 : h.totalDegree = 0 := by
    refine common_divisor_degree_zero_of_no_common_zero hdeg hΔ (fun x z hxz hx => ?_) h1 h2
    intro hΦ
    rw [map_upper_companion _ hF.monic] at hΦ
    obtain ⟨y, hy1, hy2⟩ :=
      (eval_upper_companion_eq_zero_iff (hF.monic.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) _ x z).1 hΦ
    exact hJProp x y z hxz hx hy1 hy2
  rw [h0]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  rw [one_mul, show k + 4 - 1 = k + 3 by omega]
  nlinarith

end ArithmeticCore.ControlledApproximation.heights
