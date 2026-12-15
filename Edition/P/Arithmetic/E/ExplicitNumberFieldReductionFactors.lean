/- Reading edition
Defines polynomial bounds for generator heights, norm form coefficients and coordinate
substitutions, together with their combined number field reduction bound.
-/

import P.Arithmetic.D.DegreeDependentCoefficientScaling

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

def importedPrimitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def importedNormFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def importedCRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def importedBlockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (importedCRel k k + importedNormFormConstant k +
    importedPrimitiveElementConstant k)
end ArithmeticCore
