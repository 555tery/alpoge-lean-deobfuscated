/- Reading edition
Combines the Witt nonvanishing criterion, explicit threshold builders, and computability
preservation to assemble existential real and computable natural main bounds from a
parameterized lift bound.
-/

import P.Arithmetic.W.WittNonvanishingCriterionAssembly
import P.Arithmetic.C.CombinedHeightThresholdAssembly
import P.Arithmetic.W.WeightedHomogeneityOfAdjoinRootNorm
import P.Arithmetic.P.PrimeScaledDegreeIdentitiesAndCriterion
import P.Arithmetic.V.VectorFieldDerivativeHeights
import P.Arithmetic.F.FactorReductionComplexityBound
import P.Arithmetic.B.BivariatePolynomialMatrixRankCriteria
import P.Arithmetic.P.PolynomialMatrixEntryHouseBounds
import P.Arithmetic.I.InfinitePlaceShiftAndRootHeightBound
import P.Arithmetic.E.EmbeddingProductNonvanishing
import P.Arithmetic.B.BoundConstantComputability
import P.Arithmetic.C.ComputableMainBoundAssembly
import P.Arithmetic.B.BinaryFormRootHeightBounds
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds
import P.Arithmetic.C.ComputableIterationAndPowerTowers
import P.Arithmetic.C.ComputableDegreeAndHeightBounds

namespace ArithmeticCore.D
open E

theorem single_witt_witness : AuxPolynomialModPStatement := witt_nonvanishing_of_aux_criterion (aux_witt_criterion_of_res_hom weighted_degree_arithmetic_bounds adjoin_root_norm_is_homogeneous)

def combinedHeightThreshold2 (countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  combinedFactorBound (combinedConst (combinedBound2 quadBound) countable_algebraicClosure_rat) (combinedHeightConstant (resultantHeightConstant quadBound) quarticBound)
    (eliminationHeightConstant quadBound)

theorem combinedHeightThreshold_holds {countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ} (hq : IntegralPointConstructionStatement countable_algebraicClosure_rat) : HeightBoundStatement (combinedHeightThreshold2 countable_algebraicClosure_rat) :=
  combined_threshold_of_components (root_height_bound_of_resultant_bound norm_coeff_bound_holds) hq (fun h2 hr hs => divisor_degree_mod_p_of_auxiliary h2 hr hs)
    (factorReduction_bound_holds polynomial_matrix_rank_criteria matrix_entry_log_house_bounds exists_integer_preserving_rank constant_mod_of_curve_derivation homogeneous_factor_bounds)

def mainBoundFromLift (countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := HasBoundedAlgebraicRelation4 importedConstantZero importedBlockSize (combinedHeightThreshold2 countable_algebraicClosure_rat)

theorem mainBoundFromLift_holds {countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ} (hq : IntegralPointConstructionStatement countable_algebraicClosure_rat) : WeightedCurveHeightBoundFamily (mainBoundFromLift countable_algebraicClosure_rat) :=
  bounds_of_block_size uniform_integer_vanishing number_field_vanishing_reduction (combinedHeightThreshold_holds hq) single_witt_witness embedding_product_nonvanishing_holds

theorem exists_real_bound_of_lift {countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ} (hq : IntegralPointConstructionStatement countable_algebraicClosure_rat) : weightedCurveHeightBoundExists :=
  fun a N d => ⟨_, mainBoundFromLift_holds hq a N d⟩

theorem computable_importedConstantZero : Computable importedConstantZero :=
  AdmissibleBounds.vanishing_threshold_computability.2 _ _ UniformDimensionBounds.computable_of_id_and_square AdmissibleBounds.vanishing_threshold_computability.1

def ThresholdComputabilityPreserved : Prop := ∀ countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => countable_algebraicClosure_rat q.1 q.2.1 q.2.2) →
  Computable (fun q : ℕ × ℕ × ℕ => combinedHeightThreshold2 countable_algebraicClosure_rat q.1 q.2.1 q.2.2)

theorem exists_computable_bound_of_lift {countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ} (hq : IntegralPointConstructionStatement countable_algebraicClosure_rat) (hc : ThresholdComputabilityPreserved)
    (hComputable11 : Computable (fun q : ℕ × ℕ × ℕ => countable_algebraicClosure_rat q.1 q.2.1 q.2.2)) : computableWeightedCurveHeightBound :=
  computable_main_bound_of_inputs gramBoundConstant_computable_holds computable_importedConstantZero (AdmissibleBounds.computable_transfer_bound AdmissibleBounds.primrec_two_nat_pow AdmissibleBounds.computable_nat_arithmetic) (hc countable_algebraicClosure_rat hComputable11) uniform_integer_vanishing
    number_field_vanishing_reduction (combinedHeightThreshold_holds hq) single_witt_witness embedding_product_nonvanishing_holds

theorem public_exists_real_bound_of_lift {countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ} (hq : IntegralPointConstructionStatement countable_algebraicClosure_rat) : BinaryFormRootHeights.EffectiveRootHeightBound :=
  BinaryFormRootHeights.effectiveBound_of_imported (exists_real_bound_of_lift hq)

theorem public_computable_bound_of_lift {countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ} (hq : IntegralPointConstructionStatement countable_algebraicClosure_rat) (hc : ThresholdComputabilityPreserved)
    (hComputable11 : Computable (fun q : ℕ × ℕ × ℕ => countable_algebraicClosure_rat q.1 q.2.1 q.2.2)) : BinaryFormRootHeights.ComputableRootHeightBound :=
  BinaryFormRootHeights.computableBound_of_imported (exists_computable_bound_of_lift hq hc hComputable11)

end ArithmeticCore.D
