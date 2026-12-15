/- Reading edition
Shows that every lifted auxiliary variable is nonzero and deduces cancellation of
arbitrary powers of the product of the two lifted unit variables.
-/

import P.Arithmetic.F.FactoredQuotientMembershipCriteria
import P.CoordinateModels.W.WittAdditionPullbackVariables

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

theorem frobenius_aux_var_ne_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : AuxVar2 r) :
    frobeniusLiftVar p K r m y ≠ 0 := by
  have hCoeffZero : (wittVariables p (auxVarDepth r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m)) :=
    AdditionPullback.witt_variable_coeff_of_lt (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : CoordIndex (auxVarDepth r m))
  have hx : frobeniusLiftVar p K r m y = (wittVariables p (auxVarDepth r m) K y).coeff 0 ^ p ^ (auxVarDepth r m y - 1) := by
    simp only [frobeniusLiftVar, wittFrobeniusSubstitution, aeval_X]
  rw [hx, hCoeffZero]
  exact pow_ne_zero _ (X_ne_zero _)

theorem unit_factor_cancellation : unitFactorCancellation := by
  intro p _ r m g hg hRelation h
  have h0 : (frobeniusLiftVar p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m AuxVar2.unitA * frobeniusLiftVar p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m AuxVar2.unitB) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (frobenius_aux_var_ne_zero p _ r m _) (frobenius_aux_var_ne_zero p _ r m _))
  exact mul_left_cancel₀ h0 h

end ArithmeticCore.A
