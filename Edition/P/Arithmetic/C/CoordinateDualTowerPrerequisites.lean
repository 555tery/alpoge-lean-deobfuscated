/- Reading edition
States successive bounds on certificate depth, elimination degree, instance size and
height multiplier, together with input simplification and threshold monotonicity.
-/

import P.Arithmetic.C.CoordinateDualGrowthParameters

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget ArithmeticCore.E.TowerArith

def CertificateDepthBound : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * specializedCertificateDepth q t ≤ 2 ^ (towerInput2 d q t + 6)

def EliminationBoundImport : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * specializedCertificateDepth q t ≤ 2 ^ (towerInput2 d q t + 6) →
  ImportedBelow 1 (towerInput2 d q t) 40 (specializedEliminationBound q t + 1)

def InstanceSizeBelow : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * specializedCertificateDepth q t ≤ 2 ^ (towerInput2 d q t + 6) →
  ImportedBelow 1 (towerInput2 d q t) 40 (specializedEliminationBound q t + 1) → ImportedBelow 1 (towerInput2 d q t) 100 (dimensionBound2 d q t)

def HeightMultiplierBelow : Prop := ∀ d q t : ℕ, 3 ≤ q → ImportedBelow 1 (towerInput2 d q t) 100 (dimensionBound2 d q t) →
  ImportedBelow 7 (towerInput2 d q t) 300 (importedHeightMultiplier d q t)

def TowerInputBound : Prop := ∀ d q t : ℕ, towerInput2 d q t + 300 ≤ d + 50 * (q + 6) ^ 2 * (t + 2)

def HeightMultiplierMonotonicity : Prop := ∀ (d q : ℕ) (δ A A' : ℝ), A ≤ A' → squarefreeFormHeightBound d q δ A → squarefreeFormHeightBound d q δ A'

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
