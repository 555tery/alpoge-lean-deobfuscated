/- Reading edition
States that for large primes a nonzero exact-weight Witt coordinate polynomial admits a
nonzero homogeneous polynomial of bounded degree whose Frobenius lift lies in its
derivative ideal.
-/

module
public import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
public import P.Arithmetic.C.CoefficientHeightFunctions

@[expose] public section

namespace ArithmeticCore.UniformSelection.ExplicitInequalities2
open AuxiliaryTheory.CoordinateModels.WittPolynomials

def DerivativeIdealLowDegree : Prop :=
  ∀ (S N₁ p : ℕ) [Fact p.Prime], iteratedSquareBound S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : CoordPolynomial K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ exactWeight p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ iteratedSquareBound S N₁ ∧
          wittFrobeniusSubstitution p dep K h ∈ derivativeIdeal p (2 * S) Q

end ArithmeticCore.UniformSelection.ExplicitInequalities2
