/- Reading edition
Instantiates the curve reduction results to derive computable model height and counting
bounds together with conditional arithmetic and rational distance corollaries.
-/

module
public import P.Consequences.Q.QuantitativeBoundsAssemblyPart2
public import P.Consequences.I.IteratedGrowthForCountingBounds
public import P.Consequences.S.SmallCurveModelsFromManyPoints
public import P.Consequences.C.CurveModelHeightAndDiscriminantEstimates

@[expose] public section

namespace ArithmeticResults.CountingAndHeightBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticResults.RelativeHeightBounds

theorem curve_quantitative_reduction : Curves2.QuantitativeIntegralAndThueBounds := Curves2.quantitative_bounds_of_pipeline

theorem curve_single_lift_reduction : Curves2.ModelHeightBounds2 := Curves2.assemble_model_height_bounds2

theorem computable_curve_model_height_bound (c : GrowthAmplificationComputable) (e : WeakExplicitBoundStatement) (fibre : FibreBoundsUnderOneLift) :
    Computable sixJumpHeightBound ∧ Curves2.BoundedModelOfManyPoints sixJumpHeightBound := by
  have f : UnrestrictedDenseHeightBound (jump2^[1] weakAckermannBound) :=
    (fibre _ _ (iterated_lift_between_jumps e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computable_iterate_jump2 c e.2.1 6, (Curves2.quantitative_bounds_of_pipeline _ _ (iterated_lift_between_jumps e.1 1 5 0)).1 f⟩

theorem curve_counts_of_seven_jumps {G : ℕ → ℕ} (h : Good G) (frames : DegreeBoundStatement G G) (fibre : FibreBoundsUnderOneLift) :
    Curves2.UniformPointCountBound (jump2^[7] G) ∧ Curves2.UniformAffineZeroCountBound (jump2^[7] G) := by
  have j₁ : IteratedLift 1 G (jump2^[1] G) := iterated_lift_between_jumps h 0 1 0
  have hLiftFive : IteratedLift 5 (jump2^[1] G) (jump2^[7] G) := iterated_lift_between_jumps h 1 5 1
  exact (Curves2.quantitative_bounds_of_pipeline _ _ hLiftFive).2 ((fibre _ _ j₁).2 frames)

theorem computable_uniform_curve_counts (c : GrowthAmplificationComputable) (e : StrongExplicitBoundStatement) (fibre : FibreBoundsUnderOneLift) :
    Computable sevenJumpCountBound ∧ Curves2.UniformPointCountBound sevenJumpCountBound ∧ Curves2.UniformAffineZeroCountBound sevenJumpCountBound := by
  unfold sevenJumpCountBound
  exact ⟨computable_iterate_jump2 c e.2.1 7, curve_counts_of_seven_jumps e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre⟩

theorem computable_height_and_integral_bounds (c : GrowthAmplificationComputable) (e : WeakExplicitBoundStatement) (fibre : FibreBoundsUnderOneLift)
    (integral : Integral.QuantitativeIntegralAndThueBounds) : Computable sixJumpHeightBound ∧ Curves2.BoundedModelOfManyPoints sixJumpHeightBound ∧
      Integral.rationalIntegralPointBoundWith (sixJumpHeightBound 0) ∧ Integral.scalingHeightBoundWith sixJumpHeightBound ∧
        Integral.UniformPrimitiveThueSolutionBound sixJumpHeightBound :=
  computable_six_jump_bounds c e fibre Curves2.quantitative_bounds_of_pipeline integral

theorem computable_counting_corollaries (c : GrowthAmplificationComputable) (e : StrongExplicitBoundStatement) (fibre : FibreBoundsUnderOneLift)
    (integral : Integral.QuantitativeIntegralAndThueBounds) (partialFixed : ConjugateSquareBounds.QuantitativeIntegralAndThueBounds) : Computable sevenJumpCountBound ∧
      Curves2.UniformPointCountBound sevenJumpCountBound ∧ Curves2.UniformAffineZeroCountBound sevenJumpCountBound ∧
      Integral.integralPointBoundWith sevenJumpCountBound ∧ Integral.numberFieldThueBoundWith sevenJumpCountBound ∧
      ConjugateSquareBounds.RationalDistanceStructureAt (sevenJumpCountBound 0) ∧ ConjugateSquareBounds.GeneralPositionBoundAt (sevenJumpCountBound 0) :=
  computable_seven_jump_bounds c e fibre Curves2.quantitative_bounds_of_pipeline integral partialFixed

end ArithmeticResults.CountingAndHeightBounds
