/- Reading edition
States that degree estimates hold with constant C whenever C dominates both (3 + 4√m4)π
and 16·90 + 416, where m4 is the Gaussian fourth moment.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates
public import P.Auxiliary.D.DisjointBlockBoundsFromBoxDefects
public import P.Auxiliary.N.NodeValuationAndFourPointEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.E.DegreeConstants
open AuxiliaryTheory

theorem degree_estimates_of_constant_bounds {A : ArithmeticModel} (d : DegreeTheory A) {C : ℝ} (hP : (3 + 4 *
    √gaussianFourthMoment) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.DegreeEstimates C :=
  ⟨by linarith, bound_of_pi_mul_le d hP, box_defect_lower_bound d (by linarith), disjoint_block_degree_bound d (by linarith),
    evaluation_degree_bound d (by linarith), local_evaluation_bounds d (by linarith), support_reduction_bound d (by linarith),
    node_evaluation_bound d hC, valuation_pairing_lower_bound d (by linarith), four_point_abc_bound d (by linarith)⟩

end ArithmeticCore.E.DegreeConstants
