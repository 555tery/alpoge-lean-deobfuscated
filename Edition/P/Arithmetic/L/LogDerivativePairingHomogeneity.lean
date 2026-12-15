/- Reading edition
Uses weighted homogeneity of logarithmic tangent forms to show that each logarithmic
derivative pairing is homogeneous of degree m.
-/

import P.Arithmetic.L.LogDerivativePairingStatements
import P.Arithmetic.R.RestrictedTangentFormHomogeneity

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial

theorem log_deriv_pairing_is_homogeneous : LogDerivPairingHomogeneous := by
  intro F τ _ Λ s z q y b a
  classical
  unfold tangentFormPolynomial
  convert AmpleCotangent2.TangentHeightLowerBound.is_homogeneous_aeval_of_weighted_snd (s.homogeneous (a, b)) _ ?_
  rintro (l | l)
  · exact isHomogeneous_C _ _
  · simp only [Sum.elim_inr]
    rw [← zero_add 1]
    refine IsHomogeneous.mul ?_ (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _)
    split_ifs
    · exact isHomogeneous_C _ _
    · simpa using isHomogeneous_one (Fin q) F

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
