/- Reading edition
Assembles quantitative integral point and Thue bounds under iterated growth hypotheses and
establishes a computable output bound for computable input growth.
-/

module
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Consequences.E.ExplicitWeightedMassHeightEstimates
public import P.Consequences.E.ExplicitSmallWeightedMassPoint
public import P.Consequences.L.LiftedRationalPointAndScalingBounds
public import P.Consequences.I.IntegralPointCountAssembly
public import P.Consequences.L.LiftedBinaryFormGradientBounds
public import P.Consequences.G.GrowthLiftTransfer
public import P.Consequences.L.LiftedPrimitiveThueCounts
public import P.Consequences.H.HomogeneousFormLevelSetCount
public import P.Consequences.F.FibreEstimateMonotonicity
public import P.Consequences.D.DiscriminantBoundedIntegralPointCount
public import P.Consequences.L.LocalAbsoluteValueIntegralityCriterion
public import P.Consequences.W.WeightedMassHeightProperties
public import P.Consequences.S.SuperellipticFunctionFieldConstruction
public import P.Consequences.S.SuperellipticGenusLowerBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds
    ArithmeticResults.Curves2

theorem quantitative_bounds_of_iterate_le (facts : DiscriminantNorthcottStatement) (smooth : RegularDualBasisExistence)
    (forms2 : DifferentialBasisProperties)
    (trace : TraceDualCriterion) (G G' : ℕ → ℕ) (hG : Good G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    (UnrestrictedDenseHeightBound G → rationalIntegralPointBoundWith (G' 0) ∧ scalingHeightBoundWith G' ∧
        UniformPrimitiveThueSolutionBound G') ∧
      (BoundedDegreeDenseHeightBound G → integralPointBoundWith G') ∧ (UniformAffineZeroCountBound G → numberFieldThueBoundWith G') := by
  obtain ⟨-, -, -, hIterate, -, -, -, hlift, -, -, -⟩ := growth_closure_properties_hold G hG
  have hGG' : ∀ i ≤ 3, ∀ b, G^[99 ^ i] b ≤ G' b := fun i hi b =>
    (hIterate _ _ b b (Nat.pow_le_pow_right (by norm_num) hi) le_rfl).trans (hG' b)
  have lift : ∀ i, i + 1 ≤ 3 → Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(hlift i (i + 1) (by omega)).1, fun b => ((hlift i (i + 1) (by omega)).2 b).trans (hGG' (i + 1) hi b)⟩
  have lift₀ : Lift G G' := by have h := lift 0 (by norm_num); rwa [pow_zero, Function.iterate_one] at h
  have hTransport2 : Lift G^[99] G' := by have h := lift 1 (by norm_num); rwa [pow_one] at h
  have hLiftSquare : Lift G^[99] G^[99 ^ 2] := by have h := hlift 1 2 (by norm_num); rwa [pow_one] at h
  have le₁ : ∀ b, G b ≤ G^[99] b := fun b => by
    have h := hIterate 1 99 b b (by norm_num) le_rfl; rwa [Function.iterate_one] at h
  have hFacts99 : DiscriminantAndHeightCountBound G^[99] := facts G G^[99] ⟨hG, fun b => le_rfl⟩
  have sum := explicit_small_mass_of_local_bounds local_integrality_absolute_value weighted_mass_height_properties
      explicit_weighted_mass_height_bounds
  refine ⟨fun hF => ?_, fun hS => integral_points_count_bound weighted_mass_height_properties
      explicit_weighted_mass_height_bounds sum G^[99] G' hTransport2 hFacts99
    (scaled_discr_fibre_estimate_mono hS le₁), fun hP => thue_equation_count superelliptic_model_exists
        (superelliptic_genus_of_form_bounds smooth forms2 trace) G G'
    lift₀ hP⟩
  have weak := lifted_rational_and_scaling_bounds weighted_mass_height_properties explicit_weighted_mass_height_bounds
      sum G^[99] G' hTransport2 hFacts99 (linear_discr_fibre_estimate_mono hF le₁)
  exact ⟨weak.1, weak.2, lifted_thue_bounds_of_small_solution _ G' (lift 2 (by norm_num)) (lift_bound_transfer G^[99] _ hLiftSquare
    (gradient_bounds_of_lift G G^[99] ⟨hG, fun b => le_rfl⟩) (linear_discr_fibre_estimate_mono hF le₁))⟩

private theorem lift_iterate_and_growth_le {G G' : ℕ → ℕ} (hG : Good G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    Lift G^[99] G' ∧ ∀ b, G b ≤ G^[99] b := by
  obtain ⟨-, -, -, hIterate, -, -, -, hlift, -, -, -⟩ := growth_closure_properties_hold G hG
  have h := hlift 1 2 (by norm_num)
  rw [pow_one] at h
  refine ⟨⟨h.1, fun b => (h.2 b).trans ((hIterate _ _ b b (by norm_num) le_rfl).trans (hG' b))⟩, fun b => ?_⟩
  have h' := hIterate 1 99 b b (by norm_num) le_rfl
  rwa [Function.iterate_one] at h'

theorem discr_point_bound_of_iterate_le (facts : DiscriminantNorthcottStatement) (G G' : ℕ → ℕ) (hG : Good G)
    (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) (hF : UnrestrictedDenseHeightBound G) : discrBoundedIntegralPointCount G' :=
  discr_bounded_point_count_of_lift weighted_mass_height_properties explicit_weighted_mass_height_bounds
    (explicit_small_mass_of_local_bounds local_integrality_absolute_value weighted_mass_height_properties
        explicit_weighted_mass_height_bounds) G^[99] G' (lift_iterate_and_growth_le hG hG').1
    (facts G G^[99] ⟨hG, fun b => le_rfl⟩) (linear_discr_fibre_estimate_mono hF (lift_iterate_and_growth_le hG hG').2)

theorem quantitative_integral_thue_bounds (facts : DiscriminantNorthcottStatement) (smooth : RegularDualBasisExistence)
    (forms2 : DifferentialBasisProperties)
    (trace : TraceDualCriterion) : QuantitativeIntegralAndThueBounds := by
  intro G G' hIndexJ
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, -⟩ := growth_closure_properties_hold G hIndexJ.1
  exact quantitative_bounds_of_iterate_le facts smooth forms2 trace G G' hIndexJ.1 fun b =>
    (hle 3 (by norm_num) b).trans (by have h := hIndexJ.2 b; rwa [Function.iterate_one] at h)

theorem exists_computable_integral_thue_bound (facts : DiscriminantNorthcottStatement) (smooth :
    RegularDualBasisExistence) (forms2 : DifferentialBasisProperties)
    (trace : TraceDualCriterion) (G : ℕ → ℕ) (hG : Good G) (hc : Computable G) :
    ∃ G' : ℕ → ℕ, Computable G' ∧
      (UnrestrictedDenseHeightBound G → rationalIntegralPointBoundWith (G' 0) ∧ scalingHeightBoundWith G' ∧
          UniformPrimitiveThueSolutionBound G' ∧ discrBoundedIntegralPointCount G') ∧
        (BoundedDegreeDenseHeightBound G → integralPointBoundWith G') ∧ (UniformAffineZeroCountBound G →
            numberFieldThueBoundWith G') := by
  obtain ⟨h₁, h₂, h₃⟩ := quantitative_bounds_of_iterate_le facts smooth forms2 trace G G^[99 ^ 3] hG fun b => le_rfl
  refine ⟨G^[99 ^ 3], ?_, fun hF => ⟨(h₁ hF).1, (h₁ hF).2.1, (h₁ hF).2.2,
    discr_point_bound_of_iterate_le facts G _ hG (fun _ => le_rfl) hF⟩, h₂, h₃⟩
  induction 99 ^ 3 with
  | zero => exact Computable.id
  | succ n ih => exact (hc.comp ih).of_eq fun b => (Function.iterate_succ_apply' G n b).symm

end ArithmeticResults.Integral
