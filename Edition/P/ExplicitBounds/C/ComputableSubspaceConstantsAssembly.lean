/- Reading edition
Assembles all ingredient results into explicit subspace theorem bounds with concrete
constants, then proves each constant is computable, yielding existence of computable bound
functions for every variant including the final threshold statement.
-/

import P.ExplicitBounds.E.ExplicitKappaFortyFromZeroSumBounds
import P.ExplicitBounds.C.CombinedAuxiliaryConstantConstruction
import P.Arithmetic.I.IntegralTransferBoundComputability
import P.Arithmetic.C.ComputabilityOfNaturalArithmetic
import P.ExplicitBounds.O.OrthogonalVectorHeightBookkeeping
import P.ExplicitBounds.F.FinitePlaceLogNormEstimates
import P.ExplicitBounds.R.RigidSubspacesForceVanishingSubsums
import P.ExplicitBounds.A.AuxiliaryDegreeAndCardinalityBounds
import P.ExplicitBounds.W.WeightedRescalingLossEstimate
import P.ExplicitBounds.A.AuxiliaryPointLogHouseEstimates
import P.ExplicitBounds.K.Kappa26AuxiliaryDataConstruction
import P.ExplicitBounds.I.InitialStageVolumeEstimate
import P.ExplicitBounds.P.PositiveStageRecursiveEstimates
import P.ExplicitBounds.P.PrimeSelectionBoundEnlargement
import P.ExplicitBounds.Q.QuadraticPrimeSelectionReduction
import P.ExplicitBounds.F.FinalWittNullMembershipAssembly
import P.ExplicitBounds.B.BinaryFormProductInterpolation
import P.ExplicitBounds.H.HalfEighthPowerParameterBounds
import P.ExplicitBounds.I.IdealMembershipFromLocalBounds
import P.ExplicitBounds.S.SimultaneousIntegralApproximation
import P.ExplicitBounds.C.CofactorVectorSpansOrthogonalLine
import P.ExplicitBounds.V.VectorHeightControlledByCoordinatePair
import P.ExplicitBounds.H.HouseBoundsAndGcdReduction
import P.ExplicitBounds.K.KappaThirtyFourCoefficientBounds
import P.ExplicitBounds.P.PermutedMatrixCoordinateBounds
import P.ExplicitBounds.S.SuccessiveMinimaReducedBasis
import P.ExplicitBounds.K.KappaThirtyFiveFromCThreeEstimate
import P.ExplicitBounds.D.DenominatorClearingViaLocalNorms
import P.ExplicitBounds.G.GaloisClosureDiscriminantBound
import P.ExplicitBounds.C.ComplementaryWedgeDeterminantDuality
import P.ExplicitBounds.S.SubspaceHeightFromCramerMinors
import P.ExplicitBounds.S.SmallHeightSubspaceAnnihilator
import P.ExplicitBounds.G.GaloisClosureIntegerRelationDescent
import P.ExplicitBounds.H.HeightInvarianceUnderFieldEmbeddings
import P.ExplicitBounds.I.IntegerRelationFromFieldRelation
import P.ExplicitBounds.S.ScaledFormSubspaceBoundAssembly
import P.ExplicitBounds.Z.ZeroSumLocalFormSelection
import P.ExplicitBounds.C.CoordinateSumFormsHeightZero
import P.ExplicitBounds.Z.ZeroSumTailHeightComparison
import P.ExplicitBounds.G.GeneralPositionPlaceSelection
import P.ExplicitBounds.F.FinitePlaceProximityNonnegativity
import P.ExplicitBounds.F.FormNonvanishingByIndexSwap
import P.ExplicitBounds.C.ComputabilityOfExplicitParameterBounds
import P.ExplicitBounds.N.NondegenerateZeroSumFormReduction
import P.ExplicitBounds.A.AuxiliaryBoundFromExponentEstimates
import P.ExplicitBounds.F.FrobeniusLiftAuxiliaryWeightAssembly
import P.ExplicitBounds.A.AuxiliaryPolynomialVanishingOrder
import P.ExplicitBounds.T.TeichmullerScalingAndSlotWeightLoss
import P.ExplicitBounds.B.BinaryCertificatesFromWittMinors
import P.ExplicitBounds.W.WittRelationVanishingDescent
import P.ExplicitBounds.W.WittEvaluationRelationWeightBounds
import P.ExplicitBounds.W.WedgeHeightBoundProof
import P.Arithmetic.C.ComputabilityOfNaturalArithmetic
import P.ExplicitBounds.E.ExplicitSelectionBound

namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open ArithmeticCore.E

def orthogonalHeightConstant : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := importedKappa30
    (productBound (importedKappa31 selectionBound IntegralCoordinateTransfer.transferBound)
    importedKappa28)

def transferredHeightConstant : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := normalHeightTransferConstant orthogonalHeightConstant

def finalSubspaceConstant (n R d t : ℕ) : ℕ :=
  max (assembledSubspaceThreshold orthogonalHeightConstant secondMinkowskiConstant (reducedBasisConstant
      integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ d =>
      d) integralPointScalingConstant n R d t) (rigidExponentConstant n)

theorem witt_vanishing_assembly : BinaryFormCertificateExistence :=
  auxiliary_conclusion_of_weight_bounds auxiliary_polynomial_exists power_substitution_derivative_bound
      matrix_derivative_slot_weight_bound
      bounded_binary_minor_certificate
  frobenius_lift_substitution_property relation_weight_bound relation_weight_assembly

theorem height_relation_bound : ArithmeticSolutionExistence importedKappa28 :=
  auxiliary_point_construction _ _ _ holds_importedKappa25
    (auxiliary_data_of_height_and_sum (local_to_global_membership_bound exists_integer_close_at_all_places norm_and_place_log_bounds)
      sum_weighted_rescaling_loss_bound)
    (auxiliary_bound_imported_kappa27 cofactor_eq_nonzero_smul_orthogonal exists_pair_controlling_affine_height
        two_term_gcd_reduction) initial_stage_estimate_bounds
        positive_stage_estimate_bounds norm_and_place_log_bounds

theorem reduced_basis_bound : AlmostOrthogonalBasisExists (reducedBasisConstant integralApproximationDegreeFactor) :=
  reduced_basis_bound_of_covering exists_perm_mulVec_norm_bound integral_approximation_bound

theorem minkowski_second_bound : SecondMinkowskiBound secondMinkowskiConstant :=
    kappa34_bound_of_preliminary_bound exists_perm_mulVec_norm_bound

theorem large_gap_forces_rigid_wedge : LargeGapForcesRigidWedge (wedgeRigidityConstant secondMinkowskiConstant) :=
    kappa35_estimate_of_c3_bound minkowski_second_bound

section

theorem witt_relation_assembly : FinalNullMembership :=
  assemble_final_null_membership witt_vanishing_assembly product_null_space_closure
      recursive_parameter_half_kappa22_bounds frobenius_lift_substitution_property

theorem orthogonal_height_bound : IntegralNormalHeightBound orthogonalHeightConstant :=
  holds_productBound_of_vanishing uniformIntegerVanishing_selectionBound IntegralCoordinateTransfer.code_size_satisfies_reduction
      prime_selection_of_block_size_bound bound_of_prime_selection_five_mul_sq
      card_and_degree_le_kappa
    log_discr_bounds height_relation_bound (witt_relation_assembly)
        subspace_height_step

theorem transferred_height_bound : OrthogonalHeightBoundWith transferredHeightConstant :=
    finite_place_bound_of_initial_bound _ (orthogonal_height_bound)

theorem subspace_theorem_explicit : SubspaceGapWith (assembledSubspaceThreshold transferredHeightConstant
    secondMinkowskiConstant (reducedBasisConstant
    integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ d => d) integralPointScalingConstant) :=
  kappaBound_holds (transferred_height_bound) wedge_height_bound_assembly bounded_normal_of_scaled_forms
      exists_successive_minima_family minkowski_second_bound
      reduced_basis_bound compound_matrix_action_laws det_le_factorial_weighted_bound det_le_prod_row_bounds_ultrametric
          exists_complementary_wedge_system large_gap_forces_rigid_wedge
          rigid_subspace_height_le exists_annihilator_height_le denominator_bound_by_field_degree
    integral_scaling_bound_kappa36

theorem subspace_theorem_exists_bound : SubspaceGapExists := fun n R d t hn => ⟨_, subspace_theorem_explicit n R d t hn⟩

theorem rational_subspace_explicit : IntegerSubspaceGapWith (totalBound2 transferredHeightConstant secondMinkowskiConstant
    (reducedBasisConstant
    integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ d =>
        d) integralPointScalingConstant galoisClosureConstant) :=
  totalBound_holds (transferred_height_bound) wedge_height_bound_assembly bounded_normal_of_scaled_forms
      exists_successive_minima_family minkowski_second_bound
      reduced_basis_bound compound_matrix_action_laws det_le_factorial_weighted_bound det_le_prod_row_bounds_ultrametric
          exists_complementary_wedge_system large_gap_forces_rigid_wedge
          rigid_subspace_height_le exists_annihilator_height_le denominator_bound_by_field_degree
    integral_scaling_bound_kappa36 integer_relation_descent_bound galois_closure_discr_bound
    affine_height_field_embedding affine_height_field_automorphism integer_relation_height_bound

theorem rational_subspace_exists_bound : IntegerSubspaceGapExists := fun n R d t hn => ⟨_, rational_subspace_explicit n R d t hn⟩

theorem subspace_two_bound_explicit : UniformSubspaceTwoConstantBound (assembledSubspaceThreshold
    transferredHeightConstant secondMinkowskiConstant (reducedBasisConstant
    integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ d =>
        d) integralPointScalingConstant) normalHeightFactor :=
  subspace_theorem_of_inputs (transferred_height_bound) wedge_height_bound_assembly exceptional_subspace_of_minima_gap
      exists_successive_minima_family minkowski_second_bound
      reduced_basis_bound compound_matrix_action_laws det_le_factorial_weighted_bound det_le_prod_row_bounds_ultrametric
          exists_complementary_wedge_system large_gap_forces_rigid_wedge
          subspace_height_le_list_height_bound exists_annihilator_height_le
    denominator_bound_by_field_degree integral_scaling_bound_kappa36 height_and_frame_norm_properties

theorem subspace_two_bound_exists : SubspaceGapSplitExists :=
  ⟨normalHeightFactor, fun n R d t hn => ⟨_, subspace_two_bound_explicit n R d t hn⟩⟩

theorem subspace_variant_bound_explicit : UniformSplitSubspaceBound (assembledSubspaceThreshold orthogonalHeightConstant
    secondMinkowskiConstant
    (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ d =>
        d) integralPointScalingConstant) rigidExponentConstant :=
  bound_pair_holds (orthogonal_height_bound) auxiliary_bound_of_exponent_estimates height_alternative_of_balance_and_size
      exists_successive_minima_family
      minkowski_second_bound reduced_basis_bound compound_matrix_action_laws det_le_factorial_weighted_bound
          det_le_prod_row_bounds_ultrametric exists_complementary_wedge_system
          large_gap_forces_rigid_wedge subspace_height_le_list_height_bound
    exists_annihilator_height_le denominator_bound_by_field_degree integral_scaling_bound_kappa36

theorem subspace_variant_bound_exists : SplitSubspaceBoundExists :=
  ⟨rigidExponentConstant, fun n R d t hn => ⟨_, subspace_variant_bound_explicit n R d t hn⟩⟩

theorem final_constant_bound : UniformSubspaceBound (finalSubspaceConstant) :=
  max_holds (orthogonal_height_bound) auxiliary_bound_of_exponent_estimates height_alternative_of_balance_and_size
      exists_successive_minima_family
      minkowski_second_bound reduced_basis_bound compound_matrix_action_laws det_le_factorial_weighted_bound
          det_le_prod_row_bounds_ultrametric exists_complementary_wedge_system
          large_gap_forces_rigid_wedge subspace_height_le_list_height_bound
    exists_annihilator_height_le denominator_bound_by_field_degree integral_scaling_bound_kappa36 height_and_frame_norm_properties

theorem final_bound_exists : SubspaceBoundExists := fun n R d t hn => ⟨_, final_constant_bound n R d t hn⟩

theorem projective_case_bound : UniformZeroSumProximityBound (reducedBound orthogonalHeightConstant secondMinkowskiConstant
    (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant)
        integralPointScalingConstant) :=
  reducedBound_holds (orthogonal_height_bound) auxiliary_bound_of_exponent_estimates zero_sum_bound_of_rigid_exclusion
      exists_successive_minima_family
      minkowski_second_bound reduced_basis_bound compound_matrix_action_laws det_le_factorial_weighted_bound
          det_le_prod_row_bounds_ultrametric exists_complementary_wedge_system
          large_gap_forces_rigid_wedge integral_scaling_bound_kappa36
    rigid_tail_forces_vanishing_subsum

theorem projective_case_exists : ZeroSumProximityBoundExists := fun n d t hn => ⟨_, projective_case_bound n d t hn⟩

theorem explicit_constant_case : UniformZeroSumRadicalBound (importedKappa40 (reducedBound orthogonalHeightConstant
    secondMinkowskiConstant (reducedBasisConstant
    integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant)) :=
  explicit_kappa40_of_zero_sum_bound (projective_case_bound) exists_zero_sum_local_form_selection
      zero_sum_tail_height_bounds coordinate_sum_forms_discr_formula
    list_height_and_log_bounds

theorem explicit_constant_exists : ZeroSumRadicalBoundExists := fun n d t hn => ⟨_, explicit_constant_case n d t hn⟩

theorem quadruple_case_bound : CubicBoundsWithThresholds (truncatedCountingBoundConstant
    (finalSubspaceConstant) generalPositionConstant) :=
  combined_bound_of_aux_and_divisibility (final_constant_bound) general_position_place_selection finite_place_proximity_nonneg
      forms_ne_zero_of_selection_hypothesis list_height_and_log_bounds

theorem quadruple_case_exists : TruncatedCountingBoundExists := fun n q d t hn => ⟨_, quadruple_case_bound n q d t hn⟩

end

theorem transferBound_computable : Computable IntegralCoordinateTransfer.transferBound :=
    AdmissibleBounds.computable_transfer_bound AdmissibleBounds.primrec_two_nat_pow
    AdmissibleBounds.computable_nat_arithmetic

theorem composedTransfer_computable : Computable (importedKappa31 selectionBound
    IntegralCoordinateTransfer.transferBound) :=
  show Computable
      fun k => (selectionBound (IntegralCoordinateTransfer.transferBound k) + 1) *
        (IntegralCoordinateTransfer.transferBound k + 1) from
    computable_nat_mul (computable_nat_add (selectionBound_primrec.to_comp.comp transferBound_computable)
        (computable_nat_const 1)) (computable_nat_add transferBound_computable
        (computable_nat_const 1))

theorem choose_two_computable : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computable_nat_div (computable_nat_mul Computable.fst (computable_nat_sub2 Computable.fst (computable_nat_const 1)))
      (computable_nat_const 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem minkowskiSecondConstant_computable : Computable fun p : ℕ × ℕ × ℕ => secondMinkowskiConstant p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2
      + 2)) from
    computable_nat_mul (computable_nat_const 6) (computable_nat_mul (computable_nat_mul (computable_nat_pow
        (computable_nat_add Computable.fst (computable_nat_const 1)) (computable_nat_const 2))
      (computable_nat_pow (computable_nat_add (Computable.snd.comp Computable.snd) (computable_nat_const 1)) (computable_nat_const 2)))
      (computable_nat_add (computable_nat_add (computable_nat_pow (Computable.fst.comp Computable.snd) Computable.fst)
          (Computable.snd.comp
          Computable.snd))
        (computable_nat_const 2)))

theorem reducedBasisConstant_computable :
    Computable fun p : ℕ × ℕ × ℕ => reducedBasisConstant integralApproximationDegreeFactor p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 +
      1)) from
    computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_pow (computable_nat_const 2)
        Computable.fst) Computable.fst) (computable_nat_pow Computable.fst (computable_nat_const 2)))
      (computable_nat_mul Computable.fst (computable_nat_mul (computable_nat_mul (computable_nat_const 2)
          (Computable.snd.comp Computable.snd))
        (computable_nat_add (Computable.snd.comp Computable.snd) (computable_nat_const 1))))

theorem largeGapConstant_computable : Computable fun p : ℕ × ℕ × ℕ => wedgeRigidityConstant secondMinkowskiConstant p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * secondMinkowskiConstant p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    computable_nat_add (computable_nat_mul Computable.fst minkowskiSecondConstant_computable)
      (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 16) (computable_nat_add
          (computable_nat_pow (Computable.fst.comp Computable.snd) Computable.fst)
          (computable_nat_const 1)))
        (computable_nat_pow (computable_nat_const 2) Computable.fst)) (computable_nat_pow
            (computable_nat_add Computable.fst (computable_nat_const 1)) (computable_nat_const 3)))

theorem thresholdConstant_computable : Computable fun p : ℕ × ℕ => generalPositionConstant p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    computable_nat_mul (computable_nat_mul (computable_nat_const 2) (computable_nat_factorial
        (computable_nat_add Computable.fst (computable_nat_const 1)))) (computable_nat_pow Computable.snd
        (computable_nat_add Computable.fst (computable_nat_const 2)))

theorem integralRescaleConstant_computable : Computable integralPointScalingConstant :=
  show Computable fun d : ℕ => 2 * d + 2 from computable_nat_add (computable_nat_mul (computable_nat_const 2)
      Computable.id) (computable_nat_const 2)

theorem galoisClosureConstant_computable : Computable galoisClosureConstant :=
  show Computable fun d : ℕ => 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2) from
    computable_nat_add (computable_nat_mul (computable_nat_const 2) (computable_nat_pow
        (computable_nat_factorial Computable.id) (computable_nat_const 2)))
      (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 2)
          (computable_nat_factorial Computable.id)) (computable_nat_pow Computable.id (computable_nat_const 2)))
        (computable_nat_add Computable.id (computable_nat_const 2)))

theorem degreeProjection_computable : Computable fun p : ℕ × ℕ × ℕ => (fun _ _ d => d) p.1 p.2.1 p.2.2 :=
  Computable.snd.comp Computable.snd

section

theorem orthogonalHeightConst_computable :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => orthogonalHeightConstant p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  computable_assembled_constant _ importedKappa28 composedTransfer_computable computable_five_parameter_bound

theorem transferredHeightConst_computable :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => transferredHeightConstant p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  computable_nat_add (computable_nat_comp_five (C := orthogonalHeightConstant) orthogonalHeightConst_computable
      Computable.fst (Computable.fst.comp
      Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (computable_nat_add (computable_nat_mul (computable_nat_const 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          Computable.snd))))
        (computable_nat_const 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (computable_nat_mul (computable_nat_const 2) (computable_nat_add (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
      (computable_nat_const 1)))

theorem projectiveConstant_computable :
    Computable fun p : ℕ × ℕ × ℕ => reducedBound orthogonalHeightConstant secondMinkowskiConstant (reducedBasisConstant
        integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant p.1 p.2.1 p.2.2 :=
  computable_bound_with_degree_bound (Cₛ := fun _ _ _ =>
      0) orthogonalHeightConst_computable minkowskiSecondConstant_computable reducedBasisConstant_computable
      largeGapConstant_computable (Computable.const 0) integralRescaleConstant_computable Computable.fst
    (computable_nat_add Computable.fst (computable_nat_const 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
        Computable.snd)

theorem finalSubspaceConstant_computable :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => finalSubspaceConstant p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (computable_bound_with_degree_bound orthogonalHeightConst_computable minkowskiSecondConstant_computable
        reducedBasisConstant_computable largeGapConstant_computable degreeProjection_computable
        integralRescaleConstant_computable Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (computable_four_pow_mul_self_mul_succ.comp Computable.fst)

theorem computable_subspace_bound : SubspaceGapEffective :=
  explicit_bound_of_balance transferredHeightConst_computable minkowskiSecondConstant_computable
      reducedBasisConstant_computable largeGapConstant_computable
      degreeProjection_computable integralRescaleConstant_computable (transferred_height_bound)
          wedge_height_bound_assembly bounded_normal_of_scaled_forms
    exists_successive_minima_family minkowski_second_bound reduced_basis_bound compound_matrix_action_laws
        det_le_factorial_weighted_bound det_le_prod_row_bounds_ultrametric
        exists_complementary_wedge_system large_gap_forces_rigid_wedge rigid_subspace_height_le
            exists_annihilator_height_le denominator_bound_by_field_degree
            integral_scaling_bound_kappa36

theorem computable_rational_bound : IntegerSubspaceGapEffective :=
  explicit_bound_of_range_estimates transferredHeightConst_computable minkowskiSecondConstant_computable
      reducedBasisConstant_computable largeGapConstant_computable
      degreeProjection_computable
      integralRescaleConstant_computable galoisClosureConstant_computable (transferred_height_bound) wedge_height_bound_assembly
          bounded_normal_of_scaled_forms
    exists_successive_minima_family minkowski_second_bound reduced_basis_bound compound_matrix_action_laws
        det_le_factorial_weighted_bound det_le_prod_row_bounds_ultrametric
        exists_complementary_wedge_system large_gap_forces_rigid_wedge rigid_subspace_height_le
            exists_annihilator_height_le denominator_bound_by_field_degree
            integral_scaling_bound_kappa36
    integer_relation_descent_bound galois_closure_discr_bound affine_height_field_embedding
        affine_height_field_automorphism
    integer_relation_height_bound

theorem computable_two_bound : SubspaceGapSplitEffective :=
  computable_subspace_theorem transferredHeightConst_computable minkowskiSecondConstant_computable
      reducedBasisConstant_computable largeGapConstant_computable
      degreeProjection_computable integralRescaleConstant_computable (transferred_height_bound)
          wedge_height_bound_assembly exceptional_subspace_of_minima_gap
    exists_successive_minima_family minkowski_second_bound reduced_basis_bound compound_matrix_action_laws
        det_le_factorial_weighted_bound det_le_prod_row_bounds_ultrametric
        exists_complementary_wedge_system large_gap_forces_rigid_wedge subspace_height_le_list_height_bound exists_annihilator_height_le
            denominator_bound_by_field_degree integral_scaling_bound_kappa36
    height_and_frame_norm_properties

theorem computable_variant_bound : ComputableSplitSubspaceBound :=
  explicit_bound_of_ring_aux orthogonalHeightConst_computable minkowskiSecondConstant_computable
      reducedBasisConstant_computable largeGapConstant_computable
      degreeProjection_computable integralRescaleConstant_computable (orthogonal_height_bound) auxiliary_bound_of_exponent_estimates
    height_alternative_of_balance_and_size exists_successive_minima_family minkowski_second_bound reduced_basis_bound
        compound_matrix_action_laws det_le_factorial_weighted_bound
        det_le_prod_row_bounds_ultrametric exists_complementary_wedge_system large_gap_forces_rigid_wedge
            subspace_height_le_list_height_bound
            exists_annihilator_height_le denominator_bound_by_field_degree
    integral_scaling_bound_kappa36

theorem computable_final_bound : ComputableSubspaceBound :=
  ⟨fun p => finalSubspaceConstant p.1 p.2.1 p.2.2.1 p.2.2.2, finalSubspaceConstant_computable, final_constant_bound⟩

theorem computable_projective_bound : ComputableZeroSumProximityBound :=
  ⟨fun p => reducedBound orthogonalHeightConstant secondMinkowskiConstant (reducedBasisConstant
      integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant)
      integralPointScalingConstant p.1 p.2.1 p.2.2, projectiveConstant_computable, projective_case_bound⟩

theorem computable_explicit_constant : ComputableZeroSumRadicalBound :=
  ⟨fun p => importedKappa40 (reducedBound orthogonalHeightConstant secondMinkowskiConstant
      (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant
      secondMinkowskiConstant)
      integralPointScalingConstant) p.1 p.2.1 p.2.2,
    computable_nat_add (computable_nat_comp_three (C := reducedBound orthogonalHeightConstant secondMinkowskiConstant
        (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant
        secondMinkowskiConstant) integralPointScalingConstant) (projectiveConstant_computable) Computable.fst
        (Computable.fst.comp Computable.snd)
        (computable_nat_mul (computable_nat_add (Computable.snd.comp Computable.snd) (computable_nat_const 1))
            (computable_nat_add choose_two_computable (computable_nat_const 1))))
      (computable_nat_mul (computable_nat_mul (computable_nat_const 2) Computable.fst) Computable.fst),
    explicit_constant_case⟩

set_option maxHeartbeats 2000000 in
theorem computable_threshold_of_bound {C_c : ℕ → ℕ → ℕ} (hP : GeneralPositionFrameInequality C_c) (hc :
    Computable fun p : ℕ × ℕ => C_c p.1
    p.2) :
    ComputableTruncatedCountingBound := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => finalSubspaceConstant p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computable_nat_comp_four (C := finalSubspaceConstant) finalSubspaceConstant_computable Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (computable_nat_add (computable_nat_mul (computable_nat_const 2) (Computable.snd.comp
          (Computable.snd.comp Computable.snd))) (computable_nat_const 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 2) (computable_nat_add
        (Computable.snd.comp (Computable.snd.comp Computable.snd))
        (computable_nat_const 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (computable_nat_const 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (finalSubspaceConstant p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1)
          :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => truncatedCountingBoundConstant finalSubspaceConstant C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold truncatedCountingBoundConstant; rfl
  exact ⟨_, hM', combined_bound_of_aux_and_divisibility final_constant_bound hP finite_place_proximity_nonneg
      forms_ne_zero_of_selection_hypothesis
      list_height_and_log_bounds⟩

theorem computable_threshold_bound : ComputableTruncatedCountingBound :=
    computable_threshold_of_bound general_position_place_selection thresholdConstant_computable

end

end ArithBounds.SubspaceTheorem2
