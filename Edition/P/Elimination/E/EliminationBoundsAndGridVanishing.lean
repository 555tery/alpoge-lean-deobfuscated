/- Reading edition
Defines explicit factorial bounds for elimination and grid size, grid vanishing and
extension properties in characteristic p, homogeneous elimination statements, and
auxiliary polynomial existence feeding a height elimination conclusion.
-/

import P.Arithmetic.E.ExplicitQuadraticGrowthParameters
import P.Arithmetic.C.ComputableBoundsFromUniformExposure

namespace ArithmeticCore.PolynomialElimination

def certificateDegreeBound (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

def gridBound (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

def auxiliaryEliminationBound (s m l : ℕ) : ℕ := certificateDegreeBound 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))

def certificateSizeBound (l : ℕ) : ℕ := auxiliaryEliminationBound (E.LocalCertificateExistence.growthBound5 +
    2) (E.LocalCertificateExistence.basePowerFourBound l) l

end ArithmeticCore.PolynomialElimination

open MvPolynomial
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

def GridVanishing (d : ℕ) : Prop :=
  ∀ (n M p : ℕ) [Fact p.Prime], gridBound d n M < p → ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (θ : ℝ)
    (Q : CoordPolynomial K (constantDepth d n)), 0 < θ → Q ∈ weightAtMost p _ K 1 (M * θ) →
    (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound d n M) → Q ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) → Q = 0

def GridExtension (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoordPolynomial K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weightAtMost p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) (indicatorWeight2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) (indicatorWeight2 T) θ'

def WittEliminationOver (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ (r m N : ℕ) (Q : CoordPolynomial K (constantDepth r (m + 1))) (γ : ℝ), 1 ≤ N → certificateDegreeBound r m N < p →
      Q ≠ 0 → Q ∈ exactWeight p _ K 1 γ → γ ≤ N →
    ∃ (h : MvPolynomial (Fin r) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ certificateDegreeBound r m N ∧
      wittFrobeniusSubstitution p _ K h ∈ derivativeIdeal p (2 * (r * m) + 1 + r) Q

def Elimination : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], WittEliminationOver p K

def AuxiliaryPolynomialExistence2 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ hasSizeBound p K m r l (8 * (m + 1) ^ 2 : ℕ) s

def AuxiliaryToBoundedConclusion : Prop := ∀ s m l : ℕ, 0 < s → AuxiliaryPolynomialExistence2 s m l →
    HeightElimination.LocalCertificate (s + 1) l m (auxiliaryEliminationBound s m l)

end ArithmeticCore.PolynomialElimination
