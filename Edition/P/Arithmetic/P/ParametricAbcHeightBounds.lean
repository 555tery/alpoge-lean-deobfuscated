/- Reading edition
Defines number field height inequalities involving the logarithmic radical, root
discriminant and degree, with radical coefficients approaching two or one.
-/

import P.NumberFields.D.DoubleTowerAbcInequality

namespace ArithmeticCore.Flat
open NumberField Module

def sourceAllFieldsAt (A B : ℝ) (C E : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  StatementData.ht x ≤ A * StatementData.logarithmicRadical2 x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (1 + Real.log (finrank ℚ F)) ^ E

def sourceSlopeTwoWith (C : ℕ → ℕ) (E : ℕ) : Prop := ∀ t : ℕ, sourceAllFieldsAt (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E

def sourceSlopeOneWith (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, sourceAllFieldsAt (1 + 1 / (t + 1)) (B t) (C t) (E t)

end ArithmeticCore.Flat
