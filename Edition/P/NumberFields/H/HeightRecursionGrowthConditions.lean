/- Reading edition
Defines the required monotonicity, lower bounds, and scaling inequalities for a number
field height recursion, together with nonnegativity of the field constant.
-/

import P.NumberFields.D.DiscriminantAndBinaryFormHeightData

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField IsDedekindDomain Module

def heightRecursionProperties : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDiscriminant F ∧
  (∀ B B' : ℕ, B ≤ B' → degreeDiscriminantBound2 B F ≤ degreeDiscriminantBound2 B' F) ∧ (∀ B : ℕ,
      (B : ℝ) ≤ degreeDiscriminantBound2 B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDiscriminant F) ≤ degreeDiscriminantBound2 B F) ∧
  ∀ B c : ℕ, c * degreeDiscriminantBound2 B F ≤ degreeDiscriminantBound2 (c * B) F

end ArithmeticCore.NumberFields
