/- Reading edition
Proves the product rule for Laurent series by first establishing it for the operator X
d/dX, which preserves support containment.
-/

import Mathlib

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.ComplexBranchDifferentialBound.LaurentDerivativeProduct

variable {R : Type} [CommRing R]

private lemma coeff_derivative6 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private noncomputable def eulerDerivative2 (f : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R f

private lemma coeff_eulerDerivative (f : R⸨X⸩) (n : ℤ) : (eulerDerivative2 f).coeff n = (n : R) * f.coeff n := by
  rw [eulerDerivative2, HahnSeries.coeff_single_mul, one_mul, coeff_derivative6]
  simp

private lemma support_eulerDerivative_subset (f : R⸨X⸩) : (eulerDerivative2 f).support ⊆ f.support := by
  intro n hn
  rw [HahnSeries.mem_support] at hn ⊢
  intro h
  apply hn
  rw [coeff_eulerDerivative, h, mul_zero]

private lemma eulerDerivative_mul2 (f g : R⸨X⸩) : eulerDerivative2 (f * g) = eulerDerivative2 f * g + f * eulerDerivative2 g := by
  ext n
  rw [HahnSeries.coeff_add, coeff_eulerDerivative,
    HahnSeries.coeff_mul_left' f.isPWO_support (support_eulerDerivative_subset f),
    HahnSeries.coeff_mul_right' g.isPWO_support (support_eulerDerivative_subset g), HahnSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [coeff_eulerDerivative, coeff_eulerDerivative, ← hij.2.2]
  push_cast
  ring

private lemma derivative_eq_single_mul_euler_derivative (f : R⸨X⸩) :
    LaurentSeries.derivative R f = HahnSeries.single (-1 : ℤ) (1 : R) * eulerDerivative2 f := by
  rw [eulerDerivative2, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem derivative_mul4 (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) =
      LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  rw [derivative_eq_single_mul_euler_derivative (f * g), eulerDerivative_mul2, derivative_eq_single_mul_euler_derivative f, derivative_eq_single_mul_euler_derivative g]
  ring

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.ComplexBranchDifferentialBound.LaurentDerivativeProduct
