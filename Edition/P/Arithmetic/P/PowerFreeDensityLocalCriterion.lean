/- Reading edition
Establishes that the Möbius density for a separable integer polynomial and k ≥ 2 is
positive exactly when every prime admits a value indivisible by its kth power.
-/

module
public import P.Arithmetic.P.PowerFreeDensityPositivityCriterion
public import P.Arithmetic.P.PolynomialValueHeightAndSieveCorollaries
public import P.Consequences.P.PowerFreeValuesAssembly

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

theorem power_free_density_pos_iff : PowerFreeDensityPositivity := by
  intro f hsep k hk
  rw [ArithmeticCore.PolynomialValues2.power_free_density_eq_euler_product ArithmeticCore.PolynomialValues2.root_count_multiplicative
    (ArithmeticCore.PolynomialValues2.squarefree_power_root_count_bound ArithmeticCore.PolynomialValues2.root_count_multiplicative ArithmeticCore.PolynomialValues2.integral_bezout_with_derivative
      ArithmeticCore.PolynomialValues2.prime_root_count_degree_bound
          ArithmeticCore.PolynomialValues2.prime_power_root_count_bound2)
          ArithmeticCore.PolynomialValues2.prime_factor_exponential_bound f hsep k hk]
  exact ArithmeticResults.powerFree_density_pos_iff f hsep k hk

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
