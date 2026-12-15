/- Reading edition
Computes the evaluation of the normalized sheared chart polynomial at (x, y, z) as the
inverse leading value times the original form evaluated at the sheared point.
-/

import P.Arithmetic.P.PlaneCurveShearChart

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

private theorem eval_map_chart (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    ((chart2 u v P).map (MvPolynomial.map (algebraMap F L))).eval₂ (MvPolynomial.eval ![x, z]) y =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [chart2, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [chart2]
theorem value_lift_masked_pushforward (L : Type) [Field L] [Algebra F L] (G : MvPolynomial (Fin 3) F) (u v : F) (x y z : L) :
    value2 (lift L (normalizedSpecialization G u v)) x y z = (algebraMap F L (MvPolynomial.eval ![u, 1, v] G))⁻¹ *
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] G := by
  unfold value2 lift normalizedSpecialization
  rw [Polynomial.map_mul, Polynomial.eval₂_mul, eval_map_chart, Polynomial.map_C, Polynomial.eval₂_C,
    MvPolynomial.map_C, MvPolynomial.eval_C, map_inv₀]

end ArithmeticCore.ControlledApproximation.heights
