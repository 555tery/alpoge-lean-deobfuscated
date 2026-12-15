/- Reading edition
The comparison includes both the coefficient norm and the explicit choice of bound in the
Ridout estimate.
-/

import Statements.EffectiveRidout
import P.Roth.E.ExplicitRidoutConstantBound

theorem EffectiveRidout2.definitions_eq :
    @EffectiveRidout.Arithmetic.Roth.coefficientNorm = @_root_.ArithmeticCore.Roth2.integerPolynomialCoeffL1 ∧
    @EffectiveRidout.Arithmetic.Roth.logSum = @_root_.ArithmeticCore.Roth2.sumOfPrimeLogs ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutBound = @_root_.ArithmeticCore.Roth2.RidoutLocalProductBound ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutWith = @_root_.ArithmeticCore.Roth2.RidoutBoundWithConstant ∧
    @EffectiveRidout.Arithmetic.Roth.ridoutExplicit = @_root_.ArithmeticCore.Roth2.explicitRidoutConstant :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem EffectiveRidout2.target_matches :
    EffectiveRidout.Statement = (type_of% @ArithmeticCore.Roth2.ridout_with_explicit_constant) :=
  rfl

theorem EffectiveRidout2.published_result : EffectiveRidout.Statement :=
  @ArithmeticCore.Roth2.ridout_with_explicit_constant
