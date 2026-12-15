/- Reading edition
Establishes growth and lift properties of iterated jumps and combines six or seven jumps
with curve, integral point, Thue and rational distance bounds.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements
public import P.Consequences.Q.QuantitativeRationalDistanceReductions
public import P.Vojta.E.ExplicitAckermannArithmeticBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticResults.CountingAndHeightBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticResults.RelativeHeightBounds

def sixJumpHeightBound : ℕ → ℕ := jump2^[6] weakAckermannBound

def sevenJumpCountBound : ℕ → ℕ := jump2^[7] strongAckermannBound

def FibreBoundsUnderOneLift : Prop := ∀ G G' : ℕ → ℕ, IteratedLift 1 G G' →
  ((TangentMinorHeightBound G fun g d => G (g + d)) → UnrestrictedDenseHeightBound G') ∧ (DegreeBoundStatement G G → BoundedDegreeDenseHeightBound G')

theorem growth_function_iterate_jump {G : ℕ → ℕ} (h : Good G) : ∀ i, Good (jump2^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact (growth_closure_properties_hold _ (growth_function_iterate_jump h i)).2.2.1

theorem iterated_lift_between_jumps {G : ℕ → ℕ} (h : Good G) (i k j : ℕ) : IteratedLift k (jump2^[i] G) (jump2^[k + j + i] G) := by
  rw [Function.iterate_add_apply]
  exact (growth_closure_properties_hold _ (growth_function_iterate_jump h i)).2.2.2.2.2.2.2.2.2.1 k j

theorem computable_iterate_jump2 (c : GrowthAmplificationComputable) {G : ℕ → ℕ} (h : Computable G) : ∀ i, Computable (jump2^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact c _ (computable_iterate_jump2 c h i)

theorem computable_six_jump_bounds (c : GrowthAmplificationComputable) (e : WeakExplicitBoundStatement) (fibre : FibreBoundsUnderOneLift) (assembled_and_closing_hold : Curves2.QuantitativeIntegralAndThueBounds)
    (integral : Integral.QuantitativeIntegralAndThueBounds) : Computable sixJumpHeightBound ∧ Curves2.BoundedModelOfManyPoints sixJumpHeightBound ∧
      Integral.rationalIntegralPointBoundWith (sixJumpHeightBound 0) ∧ Integral.scalingHeightBoundWith sixJumpHeightBound ∧ Integral.UniformPrimitiveThueSolutionBound sixJumpHeightBound := by
  have f : UnrestrictedDenseHeightBound (jump2^[1] weakAckermannBound) :=
    (fibre _ _ (iterated_lift_between_jumps e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computable_iterate_jump2 c e.2.1 6, (assembled_and_closing_hold _ _ (iterated_lift_between_jumps e.1 1 5 0)).1 f,
    (integral _ _ (iterated_lift_between_jumps e.1 1 1 4)).1 f⟩

theorem seven_jump_bounds_of_frames {G : ℕ → ℕ} (h : Good G) (frames : DegreeBoundStatement G G) (fibre : FibreBoundsUnderOneLift)
    (assembled_and_closing_hold : Curves2.QuantitativeIntegralAndThueBounds) (integral : Integral.QuantitativeIntegralAndThueBounds) (partialFixed : ConjugateSquareBounds.QuantitativeIntegralAndThueBounds) :
    Curves2.UniformPointCountBound (jump2^[7] G) ∧ Curves2.UniformAffineZeroCountBound (jump2^[7] G) ∧
      Integral.integralPointBoundWith (jump2^[7] G) ∧ Integral.numberFieldThueBoundWith (jump2^[7] G) ∧
      ConjugateSquareBounds.RationalDistanceStructureAt (jump2^[7] G 0) ∧ ConjugateSquareBounds.GeneralPositionBoundAt (jump2^[7] G 0) := by
  have j₁ : IteratedLift 1 G (jump2^[1] G) := iterated_lift_between_jumps h 0 1 0
  have hLiftBase3 : IteratedLift 1 G (jump2^[6] G) := iterated_lift_between_jumps h 0 1 5
  have hLiftAux : IteratedLift 5 (jump2^[1] G) (jump2^[6] G) := iterated_lift_between_jumps h 1 5 0
  have hLiftFive : IteratedLift 5 (jump2^[1] G) (jump2^[7] G) := iterated_lift_between_jumps h 1 5 1
  have hLiftLast : IteratedLift 1 (jump2^[6] G) (jump2^[7] G) := iterated_lift_between_jumps h 6 1 0
  have f₁ := (fibre _ _ j₁).2 frames
  have f₆ := (fibre _ _ hLiftBase3).2 frames
  have c₆ := (assembled_and_closing_hold _ _ hLiftAux).2 f₁
  have hC7 := (assembled_and_closing_hold _ _ hLiftFive).2 f₁
  have i₇ := integral _ _ hLiftLast
  exact ⟨hC7.1, hC7.2, i₇.2.1 f₆, i₇.2.2 c₆.2, partialFixed _ _ hLiftLast f₆ c₆.1 c₆.2⟩

theorem computable_seven_jump_bounds (c : GrowthAmplificationComputable) (e : StrongExplicitBoundStatement) (fibre : FibreBoundsUnderOneLift) (assembled_and_closing_hold : Curves2.QuantitativeIntegralAndThueBounds)
    (integral : Integral.QuantitativeIntegralAndThueBounds) (partialFixed : ConjugateSquareBounds.QuantitativeIntegralAndThueBounds) : Computable sevenJumpCountBound ∧
      Curves2.UniformPointCountBound sevenJumpCountBound ∧ Curves2.UniformAffineZeroCountBound sevenJumpCountBound ∧
      Integral.integralPointBoundWith sevenJumpCountBound ∧ Integral.numberFieldThueBoundWith sevenJumpCountBound ∧
      ConjugateSquareBounds.RationalDistanceStructureAt (sevenJumpCountBound 0) ∧ ConjugateSquareBounds.GeneralPositionBoundAt (sevenJumpCountBound 0) := by
  unfold sevenJumpCountBound
  exact ⟨computable_iterate_jump2 c e.2.1 7, seven_jump_bounds_of_frames e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre assembled_and_closing_hold integral partialFixed⟩

end ArithmeticResults.CountingAndHeightBounds
