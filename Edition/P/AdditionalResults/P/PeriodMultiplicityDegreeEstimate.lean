/- Reading edition
Combines algebraic and analytic multiplicity estimates to bound the lattice index by
(144D)⁶ under high derivative vanishing and the integer multiplier hypothesis.
-/

import Mathlib
import P.AdditionalResults.M.MultiplicityEstimateGeometricAssembly
import P.AdditionalResults.P.PrimeChainDimensionObstruction
import P.AdditionalResults.S.ShiftedCubicsAndStabilizerCoordinates
import P.AdditionalResults.A.AnalyticStabilizerTranslation
import P.AdditionalResults.W.WeightedDegreeOfTranslatedDerivatives
import P.AdditionalResults.T.TaylorIdealsUnderEllipticAddition
import P.AdditionalResults.G.GeneralPositionByPeriodAvoidance
import P.AdditionalResults.W.WeightedVanishingFromTranslation
import P.AdditionalResults.T.TaylorIdealPowersAndAdmissibleLifts
import P.AdditionalResults.W.WeightedMultiplicityCountingBound
import P.AdditionalResults.P.ProjectedLatticeCountingBound
import P.AdditionalResults.W.WeierstrassUniformizationGroupLaw

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod

theorem multiplicity_degree_bound : CyclicIsogenyBounds.PeriodMethod.MultiplicityDegreeBound :=
  CyclicIsogenyBounds.PeriodMethod.assemble_multiplicity_degree_bound
      CyclicIsogenyBounds.PeriodMethod.exists_intermediate_prime_power
      CyclicIsogenyBounds.PeriodMethod.curve_ideal_vanishes_on_uniformization
      CyclicIsogenyBounds.PeriodMethod.stabilizer_ne_top_of_nonzero_poly
      CyclicIsogenyBounds.PeriodMethod.translated_deriv_support_and_degree
    CyclicIsogenyBounds.PeriodMethod.translated_taylor_ideal_eq CyclicIsogenyBounds.PeriodMethod.exists_general_position_point2
        CyclicIsogenyBounds.PeriodMethod.weighted_order_bound_at_translates
        CyclicIsogenyBounds.PeriodMethod.maximal_pow_le_taylor_ideal_sup_pow
        CyclicIsogenyBounds.PeriodMethod.Z.weighted_multiplicity_count_bound
    CyclicIsogenyBounds.PeriodMethod.Z.index_bound_of_projection_counts
        (CyclicIsogenyBounds.PeriodMethod.injectivity_for_multiplicity
        CyclicIsogenyBounds.PeriodMethod.weierstrass_pair_injective_mod_lattice)
        (CyclicIsogenyBounds.PeriodMethod.addition_of_uniformization_properties
        CyclicIsogenyBounds.PeriodMethod.uniformization_group_properties)
    (CyclicIsogenyBounds.PeriodMethod.curve_lift_of_weierstrass_surjective CyclicIsogenyBounds.PeriodMethod.weierstrass_p_surjective_off_lattice)

end CyclicIsogenyBounds.PeriodMethod
