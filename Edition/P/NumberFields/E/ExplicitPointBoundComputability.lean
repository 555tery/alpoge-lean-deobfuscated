/- Reading edition
Defines transformed input bounds and explicit radical and point bounds, then formulates
computability of nine times the point bound times its factorial.
-/

import P.NumberFields.B.BinaryFormRadicalReductionStatements
import P.Arithmetic.W.WittAuxiliaryGrowthParameters

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.Gadget ArithmeticCore.Gadget.LocalCertificateExistence

def pointBoundInput (B : ℕ → ℕ) : ℕ → ℕ := rescaledRuleBound (E.constantH2 (E.importedConstantC B))

def certificateBound2 (B : ℕ → ℕ) (q n : ℕ) : ℕ := radicalBoundParameter B (rootAuxiliaryOffset q) (certificateDepth q) (certificateSizeBound q) q n

def explicitBound2 (B : ℕ → ℕ) (n : ℕ) : ℕ := certificateBound2 (pointBoundInput B) 3 (n + 1)

def FactorialPointBoundComputable : Prop :=
  ∀ B : ℕ → ℕ, Computable B → Computable fun n => 9 * explicitBound2 B n * (explicitBound2 B n).factorial

end ArithmeticCore.NumberFields.CoordDual
