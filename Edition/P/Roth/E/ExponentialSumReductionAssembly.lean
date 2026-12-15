/- Reading edition
Assembles conditional reductions using common finite support for unit products,
exponential sum closure and auxiliary results with unary or binary bound functions.
-/

module
public import P.Roth.S.SubspaceAndExponentialAssembly
public import P.Roth.B.BoundedFormHeightFiniteness
public import P.Roth.C.CommonFiniteSupportForUnitProducts
public import P.Roth.U.UnitEquationFiniteness
public import P.Roth.U.UnitEquationSubspaceReduction
public import P.Roth.Z.ZeroSumMinimalSubsumPartition
public import P.Roth.F.FiniteUnionsOfCosetsClosure
public import P.Roth.E.ExponentialSumZeroSetCosets
public import P.Roth.I.IntegralLinearSystemScaledSolution
public import P.Roth.B.BoundedEquationsForRationalColumnSpan
public import P.Roth.B.BoundedIntegerLatticeSolutions
public import P.Roth.P.PowerPeriodicityModuloSmallInteger
public import P.Roth.M.MinimalPrimePowerSumBounds
public import P.Roth.G.GraphBasedExponentReduction
public import P.Roth.E.ExponentialPolynomialPartitionBound
public import P.Roth.E.ExponentialSumResidualBound
public import P.Roth.B.BoundedPrimePowerEquationSearch
public import P.Roth.F.FourParameterBoundComputability
public import P.Roth.E.ExponentialSumRingClosure
public import P.Roth.E.ExponentialSumMatrixClosure
public import P.Roth.L.LogarithmicHeightComparisons
public import P.Roth.E.ExponentialSumUnitReduction

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

theorem reduction_of_common_unit_support : ExponentialZerosOfSubspaceBound :=
  unit_equation_assembly finite_of_formHeight_le exists_common_unit_support unit_equation_finite
    unit_equation_finite_of_subspace zero_sum_minimal_partition finite_union_cosets_closure
    exp_sum_zero_set_coset_union

theorem binary_exponential_sum_reduction (A : ℕ → ℕ → ℕ) : PartitionBoundOfUnitHeightBound A :=
  vanishing_partition_bound A zero_sum_minimal_partition (minimal_subsum_height_bound A)
    (exponential_sum_unit_reduction A)

theorem unary_bound_reduction (A : ℕ → ℕ) : ExplicitPrimePowerBoundReduction A :=
  exponential_polynomial_bound_assembly A scaled_integral_solution_bound bounded_equations_for_rat_column_span
      bounded_integer_lattice_solution
    pow_periodic_mod_bound zero_sum_minimal_partition (minimal_sum_exponent_bound A) bounded_blockwise_exponent_reduction
    (exponential_polynomial_partition_bound A) (exponential_sum_solution_bound A)

theorem uniform_unary_bound_reduction : PrimePowerBoundOfHeightEstimates :=
  exponential_polynomial_bound_all scaled_integral_solution_bound bounded_equations_for_rat_column_span bounded_integer_lattice_solution
    pow_periodic_mod_bound zero_sum_minimal_partition minimal_sum_exponent_bound bounded_blockwise_exponent_reduction
    exponential_polynomial_partition_bound exponential_sum_solution_bound

theorem extended_unary_bound_reduction : PrimePowerSolvabilityReduction :=
  exponential_polynomial_extended scaled_integral_solution_bound bounded_equations_for_rat_column_span bounded_integer_lattice_solution
    pow_periodic_mod_bound zero_sum_minimal_partition minimal_sum_exponent_bound bounded_blockwise_exponent_reduction
    exponential_polynomial_partition_bound exponential_sum_solution_bound decidability_of_computable_bound computable_four_parameter_bound

theorem reduction_of_exponential_sum_closure : MatrixProductZerosOfSubspaceBound :=
  subspace_full_assembly finite_of_formHeight_le exists_common_unit_support unit_equation_finite
    unit_equation_finite_of_subspace zero_sum_minimal_partition finite_union_cosets_closure
    exp_sum_zero_set_coset_union exponential_sum_ring_closure interleaved_matrix_product_exp_sum

end ArithmeticCore.Roth2.Subspace2
