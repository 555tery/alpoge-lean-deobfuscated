/- Reading edition
Derives an explicit counting bound for consecutive qualifying integers and a bound for
qualifying pairs two apart, and proves the counting coefficient computable.
-/

module
public import P.Arithmetic.P.PairBoundsFromReciprocalParameters
public import P.Arithmetic.P.PowerfulSquareCubeFactorization
public import P.Arithmetic.D.DoublingForCubicCoefficientPellSolutions
public import P.Arithmetic.L.LogarithmicCountOfDoublingSolutions
public import P.Arithmetic.A.AbcBoundForPowerfulPairCubeBases
public import P.Arithmetic.C.ConsecutivePowerfulPairCount
public import P.Arithmetic.C.CubeFullTwinBoundFromAbc
public import P.Arithmetic.P.PowerfulPairConstantComputability

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances

theorem consecutive_pair_count_bound {K : ℕ → ℕ} (hK : naturalInequalityFamily K) :
    powerfulPairCountBound (powerfulPairCountConstant K) :=
  consecutive_count_of_aux_bounds hK powerful_eq_square_mul_cube (pell_count_bound_of_doubling cubic_coeff_pell_doubling)
      cube_base_product_bound_of_abc
    powerful_pair_count_of_estimates

theorem shift_two_pair_bound {K : ℕ → ℕ} (hK : naturalInequalityFamily K) :
    cubefullGapTwoBound (cubefullGapTwoConstant K) :=
  shift_two_bound_of_tenth_estimate hK cube_full_pair_bound_proof

theorem consecutive_pair_coeff_computable {K : ℕ → ℕ} (hK : Computable K) :
    Computable (powerfulPairCountConstant K) :=
  computable_powerful_pair_constant K hK

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
