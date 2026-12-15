/- Reading edition
Combines the two families of reductions for binary values and sectors to show that a real
polynomial packing the lattice points of an angular sector onto ℕ has total degree two.
-/

import P.Arithmetic.P.PackingDeductionAssembly
import P.Arithmetic.R.RationalSectorDecomposition
import P.Arithmetic.P.PolynomialSectionPeriodicity
import P.Arithmetic.S.SectorPolynomialDescent

namespace ArithmeticCore.Deduction2.SectorPacking2
open ArithmeticCore.Deduction2.BinaryValues2

theorem degreeTwoProof : sourceDegreeTwo := by
  have n := sourceSectorPacking.packingReductions
  have h := BinaryValues2.packingReductions
  have c := h.jacobian_implies_deriv_bounds binary_jacobian_determinant_bound
  have d := h.root_deriv_lower_bound h.uniform_weighted_edge_approx
  have a := h.away_root_bound_of_edge_approx h.uniform_weighted_edge_approx
  have g := h.assemble_power_region_count c h.power_saving_of_dyadic_bounds h.poly_deriv_lower_count d
  have outSlot := h.assemble_irrational_line_count c h.power_saving_of_dyadic_bounds d h.algebraic_slope_strip_count
  have isFormula_set_eq := h.assemble_scaled_affine_line_estimate c h.power_saving_of_dyadic_bounds h.algebraic_slope_strip_count (h.derive_affine_offset_estimates c) h.horizontal_gap_of_partial_bounds
  have t := h.assemble_edge_root_alternatives h.powerSaving_closure h.transport h.swap_preserves_edge_multiplicity h.swap_power_region_containment h.weighted_root_multiplicity_cases g
    (h.edge_count_of_three_point_exclusion c h.power_saving_of_dyadic_bounds h.poly_deriv_lower_count d h.second_partial_of_two_thirds_double_root h.three_point_cusp_value_bound) outSlot h.quadratic_edge_root_dichotomy isFormula_set_eq h.trailing_zero_quadratic_form
  have s := h.assemble_edge_root_induction h.powerSaving_closure h.transport (h.even_edge_mult_of_edge_approx h.uniform_weighted_edge_approx) t
    (h.power_region_reduction h.powerSaving_closure h.transport h.exists_shear_with_trailing_degree) h.swap_preserves_edge_multiplicity h.swap_power_region_containment h.reciprocal_edge_multiplicity_bound
  have m := h.assemble_first_quadrant_alternative h.powerSaving_closure a h.weighted_lattice_count h.transport s
    (h.all_sectors_conclusion h.powerSaving_closure (h.domination_of_away_root_bound a) h.weighted_lattice_count h.quadratic_case_trichotomy s)
  have o := (h.assemble_lattice_obstructions h.transport).1
  exact sector_descent_of_inputs cut2 (sector_union_packing_degree h.exists_nat_pair_avoiding_curves (packing_sparsity_on_sector_union h.powerSaving_closure h.transport
    (n.rational_sector_dichotomy_of_shear h.transport m) (n.irrational_direction_dichotomy (n.nonroot_sparsity_from_edge_estimate h.uniform_weighted_edge_approx) h.weighted_root_multiplicity_cases g outSlot h.quadratic_edge_root_dichotomy isFormula_set_eq) o
    (h.few_values_of_special_form h.poly_deriv_lower_count h.quadratic_norm_character_exists (h.count_bound_from_prime_power_sieve h.admissible_reciprocal_sum_bound)) h.exists_missing_nat_of_landau_bound)
    (section_coverage_of_counting_bounds (h.curve_value_sqrt_count auxiliary_arithmetic_input h.poly_deriv_lower_count h.parameter h.curve_height_bound)))

end ArithmeticCore.Deduction2.SectorPacking2
