/- Reading edition
Derives an explicit squarefree form height bound and specializes it to obtain polynomial
abc and radical bounds, conditional infinitude at primes and a squarefree value
asymptotic.
-/

import P.Arithmetic.C.ComputableAuxiliaryPolynomialFamilies
import P.Arithmetic.S.SquarefreeFormHeightBoundAssembly
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly
import P.Arithmetic.P.PolynomialValueHeightAndSieveCorollaries

namespace ArithmeticCore.Gadget.LocalCertificateExistence

theorem squarefree_form_height_bound {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    squarefreeFormHeightBound d q (1 / (t + 1))
      (squarefreeHeightConstant factorizationConstant E.importedConstantZero importedBlockSize (rootAuxiliaryOffset q) (certificateDepth q) (certificateSizeBound q) d q t) :=
  squarefree_height_bound_of_vanishing uniform_integer_vanishing number_field_vanishing_reduction (auxiliary_polynomial_family_exists q) hq d t

theorem rational_squarefree_height_bounds : PolynomialValues2.RationalFormHeightBoundFamily := fun _ t hq =>
  ⟨_, Nat.cast_nonneg _, squarefree_form_height_bound hq 1 t⟩

theorem polynomial_abc_bound : ArithmeticResults.SquarefreeValues.polynomialAbcBound := PolynomialValues2.explicit_bound_holds rational_squarefree_height_bounds

theorem radical_height_bound : ArithmeticResults.RadicalHeightBound := PolynomialValues2.explicit_polynomial_value_bound rational_squarefree_height_bounds

theorem infinitely_many_squarefree_prime_values : ArithmeticResults.SquarefreeValues.infinitelyManySquarefreePrimeValues :=
  PolynomialValues2.infinite_squarefree_prime_values rational_squarefree_height_bounds

theorem squarefree_values_asymptotic2 : ArithmeticResults.SquarefreeValues.squarefreeValuesAsymptotic :=
  PolynomialValues2.squarefree_values_asymptotic rational_squarefree_height_bounds

end ArithmeticCore.Gadget.LocalCertificateExistence
