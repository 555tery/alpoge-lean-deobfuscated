/- Reading edition
Proves that evaluating a scaled substitution equals evaluating the original polynomial at
coordinates multiplied by powers of the inverse homogenizing value.
-/

import P.NumberFields.H.HomogenizedWittEvaluationLaws
import P.Arithmetic.W.WittHomogenizedVanishingDescent

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist ackermannBound2 truncatedInversePow scaledSubstitution ev_ev_eq_ev_map ev_eq_of_truncate_eq2 exists_truncate_scaled_variable_eval)

theorem ev_scaled_substitution : ScaledSubstitutionEvaluation := by
  intro ι s n k τ p _ P x v _ hx hV
  rw [show scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (fun l => wittVariables p (fun _ : ExtendedIndex2 ι Unit s => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inl l) *
        truncatedInversePow (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n (ackermannBound2 n k τ l)) P from rfl, ev_ev_eq_ev_map]
  refine ev_eq_of_truncate_eq2 (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := exists_truncate_scaled_variable_eval (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ ackermannBound2 n k τ l * WittVector.truncate n (x pairGradingTwist) ^ ackermannBound2 n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, hV, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ ackermannBound2 n k τ l := by
    calc b = (WittVector.truncate n v ^ ackermannBound2 n k τ l * WittVector.truncate n (x pairGradingTwist) ^ ackermannBound2 n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ ackermannBound2 n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end ArithmeticCore.NumberFields.PositivelyHomogeneous
