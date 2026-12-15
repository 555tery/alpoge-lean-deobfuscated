/- Reading edition
Defines three propositions about the final bound function, namely that it is a growth
function, that it is computable, and that it dominates eight jumps of the imported base
bound.
-/

import P.Vojta.E.ExplicitAckermannArithmeticBounds
import P.Vojta.A.AckermannBoundsForEffectiveGrowth

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.E ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

def FinalBoundGrowth : Prop := Good weakAckermannBound

def FinalBoundComputable : Prop := Computable weakAckermannBound

def FinalBoundDominatesBase : Prop := ∀ b, jump2^[8] (importedBaseBound importedConstantZero importedBlockSize) b ≤ weakAckermannBound b

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
