/- Reading edition
Defines logarithmic derivatives of four coordinates for two derivations, their cross term
differences, weighted cross term vectors, and a weighted sum of eighth powers against
logarithmic derivatives.
-/

import P.Arithmetic.L.LocalRealizabilityConditions

noncomputable section
namespace ArithmeticCore.GaussNorm.StdModularFamily
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

section defs
variable (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
def f670928 (i : Fin 4) : F := δ (a i) / a i
def logDeriv5 (i : Fin 4) : F := D (a i) / a i
def logDerivDifferenceDet (i j k l : Fin 4) : F :=
  (f670928 δ a i - f670928 δ a j) * (logDeriv5 D a k - logDeriv5 D a l) - (f670928 δ a k - f670928 δ a l) *
      (logDeriv5 D a i - logDeriv5 D a j)
def m768693 (i : Fin 4) : F := a 0 * a 1 * a 2 * a 3 *
  (4 * ![logDerivDifferenceDet D δ a 2 3 1 3, logDerivDifferenceDet D δ a 2 3 0 3, logDerivDifferenceDet D δ a 0 1 1 3,
      logDerivDifferenceDet D δ a 0 2 1 2] i)
def auxiliaryExpression : F := 4 * (a 0 ^ 8 * f670928 δ a 0 + a 3 ^ 8 * f670928 δ a 3 - a 1 ^ 8 * f670928 δ a 1 - a 2 ^ 8 * f670928 δ a 2)
end defs

end ArithmeticCore.GaussNorm.StdModularFamily
