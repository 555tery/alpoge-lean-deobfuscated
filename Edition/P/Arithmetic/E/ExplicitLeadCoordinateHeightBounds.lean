/- Reading edition
Defines a coordinate height alternative for a fixed lead, its uniform growth estimate and
an explicit bound obtained by iterating the growth function 99³ times.
-/

module
public import P.Vojta.M.MatrixHeightUniformCoordinateBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
open HeightFunctions NumberField Height MvPolynomial Module ArithmeticCore.V.CenteredGaussianCombinations
open Fintype (card)

def LeadCoordinateHeightBound (S : System) (lead : S.B → S.σ) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.satisfiesStageHypotheses x v → S.isNormalized lead x → S.Exceptional2 e x ∨ logHeight (S.restrictedTuple v) ≤ ArithmeticCore.V.MatrixHeightBoundExists.rhs S ε C x

def UniformLeadGrowthBound (G : ℕ → ℕ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (n d : ℕ), S.IsCompatibleLead lead → card (S.σ ⊕ S.ν) ≤ n → (∀ i, Small2 S.β n (S.ρ i)) →
    LeadCoordinateHeightBound S lead d (1 / (n + 1)) (G (n + d)) (G (n + d))

def iteratedLeadGrowth (G : ℕ → ℕ) : ℕ → ℕ := G^[99 ^ 3]

def leadHeightBoundParameter (G : ℕ → ℕ) (d n : ℕ) : ℕ := iteratedLeadGrowth G (n + d)

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
