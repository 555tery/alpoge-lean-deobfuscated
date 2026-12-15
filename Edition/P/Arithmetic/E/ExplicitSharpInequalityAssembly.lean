/- Reading edition
Combines field operation bounds, relation descent, model translation and local height
summation to derive a sharp inequality with an explicit height threshold.
-/

module
public import P.Arithmetic.I.ImportedModelTranslationRescaling
public import P.Arithmetic.Z.ZeroCoordinateHeightEstimate
public import P.Arithmetic.S.SmallQuotientsUnderCoordinateDerivations
public import P.Arithmetic.E.EliminationTreeConstruction
public import P.Arithmetic.B.BoundedFieldPresentationConstruction
public import P.Arithmetic.F.FrameSumPolynomialBounds
public import P.Arithmetic.O.OrbitValueQuotientBounds
public import P.Arithmetic.S.StageSlotQuotientBounds
public import P.Arithmetic.S.SmallPolynomialClosure
public import P.Arithmetic.I.IntegralSizeClosureProperties
public import P.Arithmetic.C.ComplexSpecializationOfIntegralClosure
public import P.Arithmetic.L.LiftingSpecializedMonicRoots
public import P.Arithmetic.C.CauchyCoefficientExtraction
public import P.Arithmetic.M.MinimalPolynomialBoundsFromConjugates
public import P.Arithmetic.C.CoordinateDerivationsOnFiniteExtensions
public import P.Arithmetic.M.MultivariateDerivationChainRule
public import P.Arithmetic.B.BoundedModelFromExchangeTree
public import P.Arithmetic.M.MinimalPolynomialModelImplication
public import P.Arithmetic.O.OrbitJacobianTransferAssembly
public import P.Arithmetic.G.GaloisClosureWithFactorialBound
public import P.Arithmetic.O.OrbitJacobianSubringTransfer
public import P.Arithmetic.O.OrbitDerivativesAndLogJacobian
public import P.Arithmetic.N.NonsingularRowsFromSpanningVectors
public import P.Arithmetic.D.DescentStateBoundMonotonicity
public import P.Arithmetic.O.OrbitValueGaloisInvariance
public import P.Arithmetic.H.HeightDescentViaPolynomialRelations

@[expose] public section

namespace ArithmeticCore.UniformSelection.Height4
open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms

def RationalPairAbove (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → P G

def orbitQuotientSize : ℕ → ℕ := orbitQuotientBound DerivationBounds.combinedDerivationBound fourMulFactorialCube

def relationOrModelInputSize (field exchange coords : ℕ → ℕ) (b : ℕ) : ℕ :=
  field b + exchange b + presentationBound coords b + orbitQuotientSize b + SlotSmallness.slotSizeBound DerivationBounds.combinedDerivationBound orbitQuotientSize b

def cumulativeBound3 (construction height data extra : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (construction i + heightExponent i + height i + data i + extra i + 100 * (i + 1) ^ 5)

theorem small_poly_of_size : PolynomialBoundsOfComplexGrowth := polynomial_bounds_of_complex_specialization specialization_exists

theorem minpoly_trace_norm_bounds : MinpolyAndComplementaryFactorBounds := height_bound_of_comparison_and_height_laws log_house_properties2 small_poly_of_size

theorem field_operation_size_bounds : BoundedFractionOperations DerivationBounds.combinedDerivationBound := by
  intro X b s K _ 𝒟 hX hs hK
  refine ⟨fun f hf => ⟨DerivationBounds.has_small_quotient_inv hX hf, fun i => ?_⟩, fun v hWitness => ?_, fun ι _ v P hι hWitness hP => ?_⟩
  · exact RelationOrModelAssembly.has_small_quotient_mono2 log_house_properties2 hX
      (DerivationBounds.small_quotient_derivation log_house_properties2 small_poly_closure minpoly_trace_norm_bounds derivation_chain_rule hX 𝒟 i hs hK hf)
      (by unfold DerivationBounds.combinedDerivationBound; omega)
  · exact RelationOrModelAssembly.has_small_quotient_mono2 log_house_properties2 hX
      (DerivationBounds.small_quotient_derivation_det log_house_properties2 small_poly_closure minpoly_trace_norm_bounds derivation_chain_rule hX 𝒟 hs hK v hWitness)
      (by unfold DerivationBounds.combinedDerivationBound; omega)
  · exact RelationOrModelAssembly.has_small_quotient_mono2 log_house_properties2 hX (DerivationBounds.small_quotient_aeval log_house_properties2 hX v P hι hWitness hP)
      (by unfold DerivationBounds.combinedDerivationBound; omega)

theorem bounded_block_polynomials : BoundedBlockPolynomials fourMulFactorialCube := fun d b =>
  ⟨frameValuePoly b, frameValuePoly b ^ d.factorial, small_frameValuePoly b, small_frameValuePoly_pow b, fun K _ ζ x =>
    ⟨aeval_frameValuePoly ζ x b, by rw [map_pow, aeval_frameValuePoly]; rfl⟩⟩

theorem orbit_quotient_bounds_above : RationalPairAbove orbitQuotientSize FrameValuesSmall := by
  intro G hG X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  have mono : Monotone fourMulFactorialCube := fun _ _ h =>
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.factorial_le h) 3)
  obtain ⟨h₁, h₂⟩ := orbit_base_and_val_small_quotient log_house_properties2 coordinate_derivations_exist field_operation_size_bounds bounded_block_polynomials mono
    𝔽 hX hb₀ hs hd a
  exact ⟨RelationOrModelAssembly.has_small_quotient_mono2 log_house_properties2 hX (hasSmallQuotient_nonzeroOrOne hX h₂) (hG b),
    RelationOrModelAssembly.has_small_quotient_mono2 log_house_properties2 hX (hasSmallQuotient_nonzeroOrOne hX h₁) (hG b)⟩

theorem height_estimate_bounds_above : RationalPairAbove (SlotSmallness.slotSizeBound DerivationBounds.combinedDerivationBound orbitQuotientSize) StageSlotsSmall := by
  intro G hG X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h₀, h₁⟩ := SlotSmallness.stage_slot_small_of_bounds small_poly_closure log_house_properties2 field_operation_size_bounds
    (orbit_quotient_bounds_above _ fun _ => le_rfl) X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h₀, RelationOrModelAssembly.has_small_quotient_mono2 log_house_properties2 hX h₁ (hG b)⟩

theorem small_relation_or_model_above {field exchange coords : ℕ → ℕ} (hF : RationalPairAbove field IntegralTupleConstruction)
    (hE : RationalPairAbove exchange BoundedRelationWithNonzeroPartials) (hC : BoundedCommonDenominatorRepresentation coords) :
    RationalPairAbove (iteratedModelBound (relationOrModelInputSize field exchange coords)) SmallRelationOrModel := fun _ hG =>
  small_relation_or_model_of_bound log_house_properties2 small_poly_closure (hF _ fun b => by unfold relationOrModelInputSize; omega) coordinate_derivations_exist
    (elimination_tree_of_small_relations _ derivation_chain_rule (hE _ fun b => by unfold relationOrModelInputSize; omega))
    (bounded_presentation_of_bound log_house_properties2 polynomial_root_lifting small_poly_of_size minpoly_trace_norm_bounds hC fun b => by unfold relationOrModelInputSize; omega)
    (orbit_quotient_bounds_above _ fun b => by unfold relationOrModelInputSize; omega)
    (height_estimate_bounds_above _ fun b => by unfold relationOrModelInputSize; omega) bounded_model_of_tree_presentation (model_lift_of_bounded_galois_field exists_galois_field_factorial_card_bound)
    (exchange_tree_transfer_of_inputs derivation_chain_rule orbit_jacobian_subring_transfer orbit_derivatives_and_log_jacobian exists_nonsingular_rows_of_spanning) hG

theorem zero_coordinate_height_bound_above : RationalPairAbove heightExponent HeightGrowthStatement := by
  intro G hG X b d F _ _ x₀ hd hX hb S
  refine (height_specialization_le X b d F x₀ hd hX hb S).trans_le ?_
  have hLogXNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) hLogXNonneg

theorem sharp_inequality_of_uniform_bounds {ackermannBound2 construction height data : ℕ → ℕ} {dyadicThreshold : ℕ → ℕ → ℕ} (hV : uniformModelTranslationBound ackermannBound2 dyadicThreshold)
    (hD : RationalPairAbove construction BoundedRelationDescent) (hH : RationalPairAbove height RestrictedCoordinateHeightBound) (hA : RationalPairAbove data SmallRelationOrModel) (hP : GlobalOrbitDeterminantBound)
    (d n : ℕ) :
    StatementData.SharpInequalityAt2 d (1 / (n + 1)) (heightThreshold5 (cumulativeBound3 construction height data fun b => ackermannBound2 (modelTranslationInputSize b))
      (fun b m => 2 * rescaledThreshold modelTranslationInputSize dyadicThreshold b m) d n) := by
  have hle : ∀ b, construction b + heightExponent b + height b + data b + ackermannBound2 (modelTranslationInputSize b) + 100 * (b + 1) ^ 5 ≤
      cumulativeBound3 construction height data (fun b => ackermannBound2 (modelTranslationInputSize b)) b := fun b =>
    Finset.single_le_sum (f := fun i => construction i + heightExponent i + height i + data i + ackermannBound2 (modelTranslationInputSize i) +
      100 * (i + 1) ^ 5) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)
  have hmono : Monotone (cumulativeBound3 construction height data fun b => ackermannBound2 (modelTranslationInputSize b)) := fun _ _ h =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))
  have hsum : ∀ b, construction b + heightExponent b + height b + data b + ackermannBound2 (modelTranslationInputSize b) ≤
      cumulativeBound3 construction height data (fun b => ackermannBound2 (modelTranslationInputSize b)) b := fun b => (Nat.le_add_right _ _).trans (hle b)
  exact sharp_inequality_of_uniform_model hV tangent_minor_bound_of_size sharp_inequality_of_descent_bounds hmono (fun b => (Nat.le_add_left _ _).trans (hle b))
    (fun b => (Nat.le_add_left _ _).trans (hsum b)) (hD _ fun b => le_trans (by omega) (hsum b))
    (zero_coordinate_height_bound_above _ fun b => le_trans (by omega) (hsum b)) (hH _ fun b => le_trans (by omega) (hsum b))
    (hA _ fun b => le_trans (by omega) (hsum b)) hP orbit_value_invariance sumProductMonotone d n

end ArithmeticCore.UniformSelection.Height4
