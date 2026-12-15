/- Reading edition
States how uniform prime selection yields the binary form inequality and specifies
fourth-power and tower bounds for the resulting parameters.
-/

import P.Arithmetic.P.PrimeSelectionHeightMultiplier
import P.Arithmetic.C.CoordinateDualTowerPrerequisites

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget ArithmeticCore.E.TowerArith ArithmeticCore.TowerConstants2

def BinaryFormOfPrimeSelection : Prop := ∀ B : ℕ → ℕ → ℕ, IsUniformBound PrimeSelectionBound B → ∀ d q t : ℕ, 3 ≤ q →
  squarefreeFormHeightBound d q (1 / (t + 1)) (primeSelectionMultiplier B d q t)

def SelectionSizeFourthPowerBound : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * specializedCertificateDepth q t ≤ 2 ^ (towerInput2 d q t + 6) →
  dualDegreeBound d q t ^ 4 ≤ 2 ^ (4 * towerInput2 d q t + 40)

def PrimeSelectionMultiplierBelow : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * specializedCertificateDepth q t ≤ 2 ^ (towerInput2 d q t + 6) →
  dualDegreeBound d q t ^ 4 ≤ 2 ^ (4 * towerInput2 d q t + 40) → ImportedBelow 1 (towerInput2 d q t) 100 (dimensionBound2 d q t) →
  ImportedBelow 1 (4 * towerInput2 d q t + 130) 160 (primeSelectionMultiplier enlargeGrowth d q t)

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
