/- Reading edition
Assembles the commutative algebra inputs, including finite normal integral closures,
height-one associated primes, regular elements, generic flatness and regular base change,
and weighted normalization, into the statements used for heights.
-/

module
public import P.AbelianHeights.C.CommutativeAlgebraStatementAssembly
public import P.AbelianHeights.G.GradedAlgebraIntegralityStatements
public import P.AdditionalResults.G.GenericRegularityBaseChange
public import P.AbelianHeights.F.FrameModelExistenceReductions
public import P.AbelianHeights.M.MonicRelationsRealizabilityStatement
public import P.AbelianHeights.N.NoetherNormalizationDimensionStep
public import P.AbelianHeights.A.AssociatedPrimesHeightOne
public import P.AbelianHeights.H.HeightTwoFromDimensionGap
public import P.AbelianHeights.A.AvoidanceOfFiniteSubspaces
public import P.AbelianHeights.H.HomogeneousMonicFrameRelations
public import P.AbelianHeights.W.WeightedNormalizationPresentation
public import P.AbelianHeights.G.GradedUnitLaurentIntegralClosure
public import P.AbelianHeights.I.IntegralClosureFinitenessCharZero
public import P.AbelianHeights.F.FiniteIntegralClosureIsNormal
public import P.AbelianHeights.G.GradedComponentsOfIntegralElements
public import P.AbelianHeights.I.IntegralElementsHomogeneousDecomposition
public import P.AbelianHeights.K.KrullDimensionIntegralExtension
public import P.AbelianHeights.P.PrincipalMaximalIdealFromAssociatedPrime
public import P.AbelianHeights.L.LocalizationAwayProductIntegrality
public import P.AbelianHeights.H.HypersurfaceKrullDimension
public import P.AbelianHeights.I.IntegralOverIdealInRadical
public import P.AbelianHeights.P.PrimeAvoidanceForRegularElements
public import P.AbelianHeights.R.RegularPairDivisibility
public import P.AbelianHeights.G.GenericRegularPairBaseChange
public import P.AbelianHeights.I.IntegralModelFromRationalModel
public import P.AbelianHeights.V.VanishingIdealNormalizationTransfer
public import P.AbelianHeights.R.RadicalSpanLocalizationTop
public import P.AbelianHeights.I.InfiniteFieldScalingSeparation

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

theorem integral_closure_finite_and_normal : integralClosureFiniteNormalStatement :=
  integral_closure_statement_of_parts integral_closure_finite_char_zero
    integral_closure_normal_of_finite

theorem span_localization_eq_top_of_integral : localizationSpanTopOfIntegralStatement :=
  localization_span_statement_of_parts mem_radical_of_integral_over_ideal
    localization_span_top_of_radical

theorem associated_prime_principal_height_one : AssociatedPrimeHeightOne :=
  height_one_statement_of_parts maximal_ideal_principal_of_associated
    height_one_of_principal_maximal

theorem exists_regular_in_span_of_height_two : RegularElementInSpan :=
  regular_element_statement_of_parts associated_prime_principal_height_one exists_finite_subspaces_avoiding_associated
    exists_vector_avoiding_subspaces

theorem localization_away_mul_integral2 : RegularPairLocalizationIntersection :=
  localization_integrality_of_parts regular_pair_cancellation localization_away_mul_integral

theorem height_two_of_integral_extension : IntegralExtensionHeightTwo :=
  height_two_statement_of_parts hypersurface_krull_dim krull_dim_eq_of_integral_injective
    dimension_statement_of_noether_normalization height_two_of_dim_gap

theorem graded_units_integrally_closed : gradedIntegralityStatement :=
  graded_integrality_of_parts integral_graded_components
    integrallyClosed_of_graded_units

theorem exists_generic_flatness : GenericFlatness :=
  fun D R _ _ _ _ _ => CotangentLifting.exists_generic_flatness_away D R

theorem exists_nonzero_divisor_base_change2 : GenericNonZeroDivisor :=
  fun D _ _ _ _ _ _ _ hg => CotangentLifting.exists_nonzero_divisor_base_change (A := D) hg

theorem exists_weakly_regular_base_change2 : GenericRegularSequence :=
  fun D _ _ _ _ _ _ _ h => CotangentLifting.exists_weakly_regular_base_change (A := D) h

theorem generic_regular_pair_base_change : GenericRegularPair :=
  generic_regular_pair_of_parts exists_generic_flatness exists_nonzero_divisor_base_change2 exists_weakly_regular_base_change2
    generic_regular_pair_of_flatness

theorem generic_localization_integrality : GenericLocalizationIntersection :=
  generic_localization_of_parts generic_regular_pair_base_change localization_away_mul_integral2

theorem exists_weighted_normalization : WeightedNormalizationPresentation :=
  weighted_normalization_presentation integral_closure_finite_and_normal
    (integral_homogeneous_decomposition integral_closure_finite_and_normal mem_submodule_of_forall_scaled_sum)

theorem frame_property_of_eval_data (g M : ℕ) (ε : Type) [Finite ε] (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (extraWeight2 : ε → ℕ) (hA : IsGradedIntegralThetaExtension g M E extraWeight2) : IntegralFrameModel g M :=
  integralFrameModel_of_analytic frame_property_of_normalization integralModel_of_rational exists_weighted_normalization g M ε
    E extraWeight2 hA

theorem eventual_frame_realizability (h : WeightedThetaFrameIntegrality) : ArithmeticCore.AbelianHeights2.eventualFrameRealizability :=
  eventual_realizability_of_monic_relations h

end ArithmeticCore.AbelianHeights2.Growth4
