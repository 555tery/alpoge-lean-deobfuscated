/- Reading edition
Defines Ackermann-based growth functions and an explicit height bound statement for points
on varieties, then combines named inputs and a weighted elimination bound to prove the
bound with computable functions.
-/

import P.Arithmetic.L.LogTangentFormHeightReductions
import P.Arithmetic.F.FrameReductionForTangentHeights
import P.Arithmetic.P.ProjectiveTangentFinitenessCriterion

namespace ArithmeticCore.EffectiveHeights
def ackermannGrowth (g : ℕ) : ℕ := ack 12 (g + 5)
def heightSlope (n : ℕ) : ℕ := n * WeightedCopyFamily.liftedBound ackermannGrowth n
def heightOffset (n d : ℕ) : ℕ := n * WeightedCopyFamily.lift ackermannGrowth (fun g d => ackermannGrowth (g + d)) n d
end ArithmeticCore.EffectiveHeights

noncomputable section
namespace ArithmeticCore.EffectiveHeights
open NumberField Height MvPolynomial Module AmpleCotangent2

def explicitHeightBound (c : ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) (𝒟 : Set ℕ) : Prop :=
  ∀ (n r : ℕ) (k ι : Type) [Field k] [NumberField k] [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (g : MvPolynomial (Fin (r + 1)) k) (s : LogTangentForms ρ), s.SeparatesTangentDirections g → Fintype.card ι ≤ n → r + 1 ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → 2 * s.m + s.M ≤ n →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), finrank ℚ F ∈ 𝒟 →
      (∀ i, aeval z (ρ i) = 0) → aeval z g ≠ 0 →
        logHeight z ≤ A n * (finrank k F * (WeightedCopyFamily.coeffHeight2 ρ + c * WeightedCopyFamily.coeffHeight2 fun p : Fin s.N × Fin (r + 1) =>
          s.σ p.1 p.2) + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def reductionToHeightBound : Prop := ∀ baseProp 𝒟 A B C,
  (WeightedCopyFamily.tangentFormHeightBound baseProp 𝒟 A B C → explicitHeightBound 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟) ∧
  (LogTangentHeightBounds.UniformCoordinateBounds baseProp 𝒟 A B C → explicitHeightBound 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟)
def heightBoundImpliesFiniteness : Prop := ∀ c A B C, explicitHeightBound c A B C Set.univ → ProjectivePointFiniteness

def computableHeightBound : Prop := Computable heightSlope ∧ Computable₂ heightOffset ∧
  explicitHeightBound 1 heightSlope heightOffset heightOffset Set.univ

theorem explicit_height_bound_holds (of : reductionToHeightBound) (named : WeightedCopyFamily.ExplicitInequalities2) (bound : WeightedCopyFamily.EmptySetBoundReduction)
    (h : HeightFunctions.EliminationBound ackermannGrowth fun g d => ackermannGrowth (g + d)) :
    explicitHeightBound 1 heightSlope heightOffset heightOffset Set.univ :=
  (of _ _ _ _ _).1 (named _ _ _ _ _ (bound _ _ h)).1

end ArithmeticCore.EffectiveHeights
