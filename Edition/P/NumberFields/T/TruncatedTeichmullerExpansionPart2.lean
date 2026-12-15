/- Reading edition
Defines the assertion that every Witt vector agrees modulo pⁿ with a sum of its first n
weighted Teichmüller digits.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def teichmullerExpansionModPow : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : ResidueClosureWittVectors p),
    ∃ t : ℕ → PrimeFieldClosure p,
  (p : ResidueClosureWittVectors p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p (t c)

end ArithmeticCore.NumberFields.AuxiliaryEstimates
