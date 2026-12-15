/- Reading edition
Combines explicit descent, factorization and small relation estimates to deduce the sharp
inequality at tolerance 1/(n + 1) from uniform model translation.
-/

module
public import P.Arithmetic.E.ExplicitSharpInequalityAssembly
public import P.Arithmetic.S.ScaledMinimalPolynomialFactorizationLift
public import P.Arithmetic.C.CoordinateHeightsFromCharacteristicPolynomials
public import P.Arithmetic.Q.QuantitativeBoundedRelationDescent
public import P.Arithmetic.S.SmallAlgebraicRelationExistence
public import P.Arithmetic.M.MinpolyDivTraceRepresentation
public import P.Arithmetic.B.BoundedPrimitiveElementConstruction
public import P.Arithmetic.C.CharacteristicPolynomialViaEmbeddings
public import P.Arithmetic.I.IntegralSizeOfMonicPolynomialRoots
public import P.Arithmetic.L.LiftingOrderedLinearFactorizations
public import P.Arithmetic.I.InertiaGeneratorsViaResidueCharacters
public import P.Arithmetic.I.InertiaGeneratorPowerFixesSubfield
public import P.Arithmetic.V.ValuationPreservationByInertia
public import P.Arithmetic.F.FourierRecoveryOfOrbitCoordinates
public import P.Arithmetic.F.FrobeniusEigenFrameValues
public import P.Arithmetic.D.DeterminantSelectionFromRowSums
public import P.Arithmetic.L.LocalCoordinatesFromNormalizedOrders
public import P.Arithmetic.L.LocalDeterminantValuationBound
public import P.Arithmetic.A.ArchimedeanOrbitDeterminantEstimate
public import P.Arithmetic.G.GaloisProductFormulaViaNorms
public import P.Arithmetic.G.GaloisPrimeRestrictionCounting
public import P.Arithmetic.H.HeightBoundByGaloisAverages
public import P.Arithmetic.R.RamificationWeightsAndDiscriminant
public import P.Arithmetic.L.LocalDeterminantInputsAssembly
public import P.Arithmetic.I.IntegralNormalizedOrdersUnderInertia

@[expose] public section

namespace ArithmeticCore.UniformSelection.Height4
open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms

def uniformSizeBound : ℕ → ℕ :=
  iteratedModelBound (relationOrModelInputSize (FactorizationLift.liftedSizeBound primitiveElementSizeBound) JacobianRelations.partialsBound
    PrimitiveRep.primitiveRepBound)

def sharpHeightThreshold (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  heightThreshold5 (cumulativeBound3 QuantitativeMatrixDescent.relationHeightExponent HeightBounds8.coordinateHeightFactor2 uniformSizeBound fun b => ackermannBound2 (modelTranslationInputSize b))
    (fun b m => 2 * rescaledThreshold modelTranslationInputSize dyadicThreshold b m) d n

theorem local_height_summation : GlobalOrbitDeterminantBound :=
  bound_of_auxiliary_estimates frobenius_generator_exists Approximation3.normalized_order_int_of_inertia_fixed frobenius_power_fixes_subfield (local_determinant_bound_holds inertia_preserves_valuation2 basic_orbit_sum_recovery base_frobenius_eigen determinant_row_selection local_coordinate_choice)
    archimedean_determinant_bound product_formula2 orbit_count_formula height_le_averaged_positive_part2 ramified_prime_sum_bound

theorem bounded_relation_descent_above : RationalPairAbove QuantitativeMatrixDescent.relationHeightExponent BoundedRelationDescent := fun _ hG _ _ _ _ _ _ S hd hX hdb hrel =>
  QuantitativeMatrixDescent.height_bound_of_relation small_poly_closure log_house_properties2 specialization_exists root_size_bound polynomial_root_lifting minpoly_trace_norm_bounds hG S hd hX
    hdb hrel

theorem factorization_above : RationalPairAbove (FactorizationLift.liftedSizeBound primitiveElementSizeBound) IntegralTupleConstruction := fun _ hG =>
  FactorizationLift.factorization_statement_of_bounds charpoly_splits_over_embeddings specialization_exists log_house_properties2 root_size_bound character_bound
    (fun G _ h => bounded_primitive_element_of_bound G h) hG

theorem small_relation_nonzero_partials_above : RationalPairAbove JacobianRelations.partialsBound BoundedRelationWithNonzeroPartials := by
  intro G hG X b s Θ 𝒟 v j hX hsb hΘ hdeg hWitness h₁ h₂
  obtain ⟨P₀, hP₀, hs, hPApply⟩ :=
    JacobianRelations.exists_small_relation log_house_properties2 small_poly_of_size minpoly_trace_norm_bounds v hX hsb hΘ hdeg hWitness
  obtain ⟨P, hPs, hProductAux6, hn, hj⟩ := JacobianRelations.exists_small_relation_two_pderivs derivation_chain_rule 𝒟.D v j h₁ h₂ hX P₀ hP₀ hs hPApply
  exact ⟨P, JacobianRelations.small_mono24 hX hPs (hG b), hProductAux6, hn, hj⟩

theorem sharp_inequality_of_model_translation {ackermannBound2 : ℕ → ℕ} {dyadicThreshold : ℕ → ℕ → ℕ} (hV : uniformModelTranslationBound ackermannBound2 dyadicThreshold) (d n : ℕ) :
    StatementData.SharpInequalityAt2 d (1 / (n + 1)) (sharpHeightThreshold ackermannBound2 dyadicThreshold d n) :=
  sharp_inequality_of_uniform_bounds hV bounded_relation_descent_above (fun _ hG => HeightBounds8.restricted_coordinate_height_bound charpoly_splits_over_embeddings hG)
    (small_relation_or_model_above factorization_above small_relation_nonzero_partials_above
      (PrimitiveRep.primitive_rep_of_bound log_house_properties2 small_poly_of_size minpoly_trace_norm_bounds fun _ => le_rfl))
    local_height_summation d n

end ArithmeticCore.UniformSelection.Height4
