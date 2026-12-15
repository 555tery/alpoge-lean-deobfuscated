/- Reading edition
Defines a logarithmic period bound and specifies how derivation estimates and auxiliary
forms yield divisorial witnesses and two consequences of period bounds.
-/

import P.GeometricBounds.H.HeightInequalityForms
import P.Arithmetic.P.ProofPipelineAssembly

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

def LogarithmicPeriodBounds (G : ℕ → ℕ) : Prop :=
  ProofSteps.DivisorialFormHeightBound (fun g _ => G g) fun g _ d L => G g * (L / d + (1 + Real.log d) ^ G g)

def DivisorialWitnessFromDerivations : Prop := LogJacobianBounds.DualDerivationsExist2 → LogJacobianBounds.DerivationBasisExtensionality → Complete2.IdealSheafHeightBounds.DivisorialPoleValuationExists → ∀ G G',
  Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G → HeightTransfer2.AlgebraicDerivativeGrowthBound G → EffectiveDerivationBounds.TranscendenceBasisModel G → BoundedWitnessForDivisorialBound G'

def AuxiliaryFormPeriodReduction : Prop := importedCharts.TruncatedCountProperties → ArithmeticModel.FinitePlaceFacts → ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) →
  Lift G G' → Size2.BoxEstimates G → BoundedAuxiliaryFormExists G →
    (ProofSteps.chartBoundsStatement G₀ → DegreeDependentHeightBound G') ∧ (LogarithmicPeriodBounds G₀ → PolylogDegreeHeightBound G')

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
