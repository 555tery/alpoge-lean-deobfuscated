/- Reading edition
Combines uniform integer vanishing and transfer estimates to construct counting thresholds
and derive sharp number field abc inequalities with explicit constants.
-/

import P.Arithmetic.I.IteratedQuadraticFrobeniusLiftBounds
import P.Arithmetic.S.SchemeToImportedModelTransfer
import P.Arithmetic.S.SharpInequalityFromModelTranslation
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds

namespace ArithmeticCore.UniformSelection.Height4
open ArithmeticCore.E.LocalCertificateExistence

def transferredIterationBound (transferCost : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ := ((frobeniusLiftExponent iteratedQuadraticStep ∘ rationalTransferSize) ∘ size) ∘ schemeToModelInputSize transferCost

def transferredDyadicThreshold (B : ℕ → ℕ) (transferCost : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  rescaledThreshold (schemeToModelInputSize transferCost) (rescaledThreshold size (rescaledThreshold rationalTransferSize
    fun g m => (B (integerTransferSize iteratedQuadraticStep g m) + 1) * integerTransferSize iteratedQuadraticStep g m))

def transferredAbcBound (B : ℕ → ℕ) (transferCost : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  sharpHeightThreshold (transferredIterationBound transferCost size) (transferredDyadicThreshold B transferCost size)

variable {B : ℕ → ℕ} {transferCost : ℕ → ℕ → ℕ} {size : ℕ → ℕ}

theorem uniform_bounds_of_integer_vanishing (hB : uniformIntegerVanishing B) (hA : rationalToSchemeTransfer transferCost size) :
    uniformModelTranslationBound (transferredIterationBound transferCost size) (transferredDyadicThreshold B transferCost size) :=
  uniform_model_bound_of_transfers hB vanishing_implies_uniform_bound integer_to_rational_transfer_explicit hA (scheme_to_model_transfer ArithmeticCore.UniformSelection.auxiliary_polynomials transferCost)

theorem sharp_inequality_of_integer_vanishing (hB : uniformIntegerVanishing B) (hA : rationalToSchemeTransfer transferCost size) (d n : ℕ) :
    StatementData.SharpInequalityAt2 d (1 / (n + 1)) (transferredAbcBound B transferCost size d n) :=
  sharp_inequality_of_model_translation (uniform_bounds_of_integer_vanishing hB hA) d n

theorem sharp_inequality_of_transfer_bounds (hA : rationalToSchemeTransfer transferCost size) (d n : ℕ) :
    StatementData.SharpInequalityAt2 d (1 / (n + 1)) (transferredAbcBound ArithmeticCore.E.importedConstantZero transferCost size d n) :=
  sharp_inequality_of_integer_vanishing ArithmeticCore.uniform_integer_vanishing hA d n

end ArithmeticCore.UniformSelection.Height4
