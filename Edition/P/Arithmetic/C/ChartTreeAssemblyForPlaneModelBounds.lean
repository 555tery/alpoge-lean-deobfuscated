/- Reading edition
Assembles seven filtered chart tree results and combines them with a local estimate to
obtain plane model bounds for each genus and field degree.
-/

module
public import P.Arithmetic.C.ControlledLatticePairsFromReducedBases
public import P.Arithmetic.U.UniformPlaneHeightFromBasisControl
public import P.Arithmetic.F.FilteredChartTreeResults

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

theorem filtered_chart_tree_properties : ChartTreeHypotheses :=
  ⟨Difference.chart_tree_residue_sum_bound, Difference.witt_log_deriv_factorization, Difference.nonarchimedean_chart_tree, Difference.chart_tree_card_add_one, Difference.bounded_integer_rescaling, Difference.exists_place_scaling_multiple,
    Difference.integer_power_approximation_bounds⟩

theorem plane_model_bound_of_local_estimate (h : LocalLogSumBound) : UniformPlaneHeightBound :=
  uniform_plane_height_of_basis_control (controlled_lattice_pairs_of_inputs h filtered_chart_tree_properties)

end ArithmeticCore.FrobeniusProjectiveFiltration
