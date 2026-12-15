/- Reading edition
Packages line, extension, value and formula results and combines them with an auxiliary
estimate and slope-one criterion to derive the explicit source statement.
-/

import P.Arithmetic.E.ExplicitSlopeOneGrowthTransfer
import P.Arithmetic.B.BalancedLinearCombinationReduction
import P.Arithmetic.W.WittExtensionByRenaming
import P.Arithmetic.W.WittLiftRenamingAndMainStep
import P.Arithmetic.S.ShearEliminationIdentities
import P.Arithmetic.B.BinaryScaledValueConstruction
import P.Arithmetic.B.BinaryPeriodBoundAssembly
import P.Arithmetic.P.PerturbationWeightEvaluation
import P.Arithmetic.B.BasePairFromIdealApproximation
import P.Arithmetic.F.FinitePlaceTripleConstruction
import P.Arithmetic.I.InfinitePlaceTripleConstruction
import P.Arithmetic.T.ThreeLinearFormHeightEstimates
import P.Arithmetic.S.SlopeOnePeriodCoverConstruction
import P.Arithmetic.B.BinaryPeriodBoundsToSlopeOne
import P.Arithmetic.A.AuxiliaryOrderExponentialBound
import P.Arithmetic.C.ComputableRootAuxiliaryFamilies
import P.NumberFields.T.TwoSidedFractionalIdealPlaceBounds
import P.NumberFields.W.WeightedFractionalIdealApproximation
import P.NumberFields.P.PrincipalIdealRemainderBound

namespace ArithmeticCore.Flat.One
open ArithmeticCore.NumberFields

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  line := linear_combination_reduction
  extend := witt_extension_compatibility
  first := main_step_of_input
  second := elimination_step
  values := binary_values_reduction
  formula := binary_formula_reduction
  laurent_embedding := evaluation_of_perturbation_weights
  base := base_pair_reduction
  finite := finite_place_triple_reduction
  infinite := infinite_place_triple_reduction
  sums2 := number_field_order_height_formulas
  cover := period_cover_reduction
  slope := slope_one_reduction

theorem source_slope_one_of_criterion (prime_selection_bound_holds : UniformProjectiveBound) (h : ExplicitAbcInputs) (hIndependent2 : ExplicitAbc.CongruencesFromIdealApproximation) :
    sourceSlopeOneExplicit :=
  explicit_slope_one_of_growth_bounds auxiliary_growth_le_two_pow (slope_one_abc_of_inputs h slope_one_ingredients hIndependent2 fractional_ideal_approximation small_ideal_element_of_approximation principal_ideal_approximation
    (Gadget.LocalCertificateExistence.auxiliary_polynomial_family_exists 3) (fun n hn => le_trans (by omega) (Nat.le_mul_of_pos_right (12000 * n)
      (pow_pos (by unfold E.PrimeLifting.levelParameter2; omega) 2))) prime_selection_bound_holds)

end ArithmeticCore.Flat.One
