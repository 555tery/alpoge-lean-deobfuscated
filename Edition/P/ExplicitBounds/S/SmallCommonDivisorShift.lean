/- Reading edition
Shows for a smooth form of degree N ≥ 4 there is a shift j ≤ 2N³ for which common divisors
of two companion polynomials attached to the pushforward have small total degree.
-/

import P.ExplicitBounds.P.PlaneCurveChartDefinitions
import P.ExplicitBounds.C.ChartHomogeneityBookkeeping
import P.ExplicitBounds.C.ChartDerivativeCompatibility
import P.ExplicitBounds.C.ChartAbsoluteIrreducibility
import P.ExplicitBounds.R.ResultantScalarExtension
import P.ExplicitBounds.R.ResultantAsNormOfAdjoinRoot
import P.ExplicitBounds.C.CommonDivisorDegreeZero
import P.ExplicitBounds.R.ResultantNonvanishingIrreducible
import P.ExplicitBounds.T.TwistedDerivativeNonvanishing

noncomputable section
namespace ArithBounds.EffectiveMordell2.PlaneCurveChart
open ArithmeticCore
open D Polynomial

variable {F : Type} [Field F]

theorem exists_shift_common_divisor_small [CharZero F] {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) F} (hS :
    ProjectiveSmoothnessCondition N G)
    {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ h : BinaryPolynomial F, h ∣ normInAdjoinRoot (normalizedShear G u v) (derivative (normalizedShear G u v)) →
      h ∣ normInAdjoinRoot (normalizedShear G u v) (weightedDirectionalDerivative (normalizedShear G u v) 1 j
          (MvPolynomial.C ((j : F) ^ 2))) →
        h.totalDegree + 2 * N < 1 * N * (N - 1) := by
  set G' := normalizedShear G u v
  have hF : WeightedMonicForm 1 N G' := masked_pushforward_coord_dual hS.1 hc
  have hΔ : normInAdjoinRoot G' (derivative G') ≠ 0 := discriminant_ne_zero3 hF.monic (masked_pushforward_abs_irreducible hS hc)
  obtain ⟨j, hj, hJProp⟩ := exists_nonvanishing_direction_at_branch_points hF hΔ (fun x y z hp =>
      partials_not_all_zero_of_smooth hS hc hp)
  refine ⟨j, hj, fun h h1 h2 => ?_⟩
  have hHomog : (normInAdjoinRoot G' (derivative G')).IsHomogeneous (N * (1 * (N - 1))) :=
      Curves2.discriminant_isHomogeneous hF
  have h0 : h.totalDegree = 0 := by
    refine total_degree_eq_zero_of_no_common_zero hHomog hΔ (fun x z hxz hx => ?_) h1 h2
    intro hΦ
    rw [map_upper_companion _ hF.monic] at hΦ
    obtain ⟨y, hy1, hy2⟩ :=
      (eval_resultant_eq_zero_iff (hF.monic.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) _
          x z).1 hΦ
    exact hJProp x y z hxz hx hy1 hy2
  rw [h0]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  rw [one_mul, show k + 4 - 1 = k + 3 by omega]
  nlinarith

end ArithBounds.EffectiveMordell2.PlaneCurveChart
