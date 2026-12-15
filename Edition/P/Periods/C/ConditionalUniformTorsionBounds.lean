/- Reading edition
Defines uniform bounds for rational and Galois-fixed torsion and formulates ordinary and
computable versions conditional on height hypotheses.
-/

import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints
import P.AdditionalResults.Z.ZilberPinkMathlibWrapper

namespace PeriodLatticeRealization

open AbelianVarietyGalois

def TorsionCardinalityBound (g d t : ℕ) : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K), Module.finrank ℚ K ≤ d →
  dim A ≤ g → {P : CoordinateFamily A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : GeometricPoint2 A | IsOfFinAddOrder P ∧ ∀ s : absoluteGaloisGroup K, s • P = P}.encard ≤ t

def ConditionalUniformTorsionBounds : Prop := (HeightFunctions.CenteredGaussianCombinations → ∀ g d, ∃ t, TorsionCardinalityBound g d t) ∧
  (HeightFunctions.IsEffective → ∃ t : ℕ → ℕ → ℕ, Computable₂ t ∧ ∀ g d, TorsionCardinalityBound g d (t g d))

end PeriodLatticeRealization
