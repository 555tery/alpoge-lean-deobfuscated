/- Reading edition
Formulates simultaneous quantitative bounds for arithmetic subgroups and their
intersections with principal congruence subgroups, using iterated Ackermann and
exponential tower bounds.
-/

import P.SpecialPoints.O.OptimalSubsetFinitenessBounds

set_option autoImplicit false
namespace PureShimuraBounds2
open PureShimura2

def ArithmeticIntersectionBounds : Prop := everyAtom fun {n} L J₀ M s => ∀ Γ, Index2 L J₀ Γ s → ∀ (r : ℕ) (θ : Fin r → Frame2 L J₀ → ℂ) ζ,
  ProjectiveModel2 L J₀ θ (Γ ⊓ level2 L J₀ M) s ζ → ∃ ξ, ProjectiveModel2 L J₀ θ (Γ ⊓ level2 L J₀ M) (ackermannBound2 s) ξ ∧
    ModelBound2 L J₀ θ Γ ξ (SampleDomain n (ackermannBound2 (ackermannBound2 s))) (ackermannBound2 (ackermannBound2 s)) ∧
        orbitClosureBounds L J₀ θ M (fun ω => ackermannBound2 (ω + ackermannBound2 s)) ∧
      optimalSubsetBounds L J₀ θ Γ fun b => ackermannBound2^[12] (b + s)

end PureShimuraBounds2
