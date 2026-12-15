/- Reading edition
States that every imported theta model satisfies uniform counting, equation, and height
bounds with explicit iterated growth constants, assembled over all admissible Lie data.
-/

import P.SpecialPoints.O.OptimalSetHeightBoundStatements

set_option autoImplicit false
namespace PureShimuraBounds2
open PureShimura2

def uniformBoundsForModels : Prop := everyAtom fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ) ζ, ImportedModel L J₀ θ M s ζ →
  UniformCoordinateBounds L J₀ θ M ζ (SampleDomain n (ackermannBound2 s)) (ackermannBound2 s) ∧ Eqns2 L J₀ θ M (fun ω =>
      ackermannBound2 (ω + s)) ∧ EffectiveOptimalSubvarietyBounds L J₀ θ M fun b => ackermannBound2^[12] (b + s)

end PureShimuraBounds2
