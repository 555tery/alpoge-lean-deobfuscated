/- Reading edition
Combines two auxiliary hypotheses with results on Witt coordinate polynomials to establish
vanishing of the constant coefficient of a determinant product.
-/

module
public import P.Arithmetic.C.ConstantCoefficientInRelationSpace
public import P.Arithmetic.B.BasicWittRelationMemberships
public import P.Arithmetic.I.InitialStageMembershipProof
public import P.Arithmetic.D.DescentStageMembershipProof
public import P.Arithmetic.N.NonvanishingProductSelectionProof

@[expose] public section

namespace ArithmeticCore.V.QuotientClosure

theorem witt_det_product_vanishing : wittDeterminantVanishingReduction :=
  ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion.witt_determinant_vanishing_reduction_of_steps
      ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion.const_coeff_pow_in_relation_space_holds
      ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion.basic_relation_memberships_holds
      ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion.initial_stage_from_basic_relations_holds
      ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion.descent_from_product_chain_holds
    ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion.nonvanishing_product_selection_holds

end ArithmeticCore.V.QuotientClosure
