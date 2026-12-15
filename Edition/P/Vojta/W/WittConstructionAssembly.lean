/- Reading edition
Combines the regularity hypothesis with auxiliary construction and lifting results to
establish the stated Witt construction conclusion.
-/

module
public import P.Vojta.W.WittFixedPointContraction
public import P.Vojta.W.WittVectorHenselLifting
public import P.Vojta.C.ClearingFromQuantitativeInputs
public import P.Vojta.W.WittConstructionFromLifting
public import P.Vojta.T.TruncatedTaylorQuotient
public import P.Vojta.A.AffineDehomogenizationElimination
public import P.Vojta.F.FamilyBoundFromTaylorAndElimination

@[expose] public section

namespace ArithmeticCore.V.WittConstruction

theorem witt_construction_of_iter_regular (jump_iterate_property : ArithmeticCore.UniformSelection.SplitGadget.QuantitativeInputs) : FamilyEliminationBounds :=
  family_elimination_of_inputs jump_iterate_property approx_fixed_point_exists PolynomialRootLifting.polynomial_root_lifting clearing_of_quantitative_inputs witt_construction_of_fix_and_lift taylor_quotient_of_lift_and_clearing elimination_of_clearing
    family_bound_of_taylor_and_elim

end ArithmeticCore.V.WittConstruction
