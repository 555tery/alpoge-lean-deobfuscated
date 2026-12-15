/- Reading edition
Defines the projective bound function and derives its uniform estimate from constant
Taylor jet closure and almost superadditive growth.
-/

import P.Arithmetic.F.FlatBoundFromEnlargedParameters
import P.NumberFields.L.LengthBoundFromSuperadditivityPart3

namespace ArithmeticCore.Flat
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.ExplicitAbc

def projectiveBound (n a : ℕ) : ℕ → ℕ := amplifiedCoefficient n (comparisonCoefficient n) a

def UniformProjectiveBound : Prop := ∀ n a : ℕ, 0 < n → n ≤ a → uniformGoodPrimeStatement (projectiveExponent n) n a (projectiveBound n a)

theorem projective_bound_of_closure_and_slope (flat : ConstantTaylorJetClosure) (slope :
    LatticeRealizationOfStageHypotheses) : UniformProjectiveBound := fun _ _ hn hna =>
  ConstantTuple2.CoordinateVanishing.Over.flat_bound_of_enlarged_bound flat hn hna (length_bound_holds_of_le slope
    (hna.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by norm_num)))))

end ArithmeticCore.Flat
