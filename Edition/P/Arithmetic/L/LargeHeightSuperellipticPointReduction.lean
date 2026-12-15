/- Reading edition
Defines a reduction combining coefficient and argument height bounds with local
logarithmic derivative estimates and a Jacobian height hypothesis to bound large-height
power arguments.
-/

module
public import P.Arithmetic.S.SuperellipticFrameCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame
open Polynomial NumberField Height Module

def FrameCoefficientAndArgumentBounds : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Monic → f.natDegree = M → f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, centeredPolynomialHeight f ≤ η →
    mordell_two_step_corollary f 0 ≤ η → mordell_two_step_corollary f 1 ≤ η →
      (∀ i, logHeight₁ (f.coeff i) ≤ A * (finrank ℚ F + η)) ∧
        ∀ t : F, f.eval t ≠ 0 → logHeight₁ t ≤ A * (finrank ℚ F + η + mordell_two_step_corollary f t)

def FrameLogDerivativeEstimate : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (f : F[X]), f.Monic → f.natDegree = a * N → f.Separable → ∀ t y : F, y ^ N = f.eval t → y ≠ 0 →
    (∀ i : Fin (a * N + 4), frameFunction f t y i ≠ 0) → (∀ i : Fin (a * N + 4), frameLogDerivative N f t y i ≠ 0) →
      ∃ (p : InfinitePlace F → Fin (a * N + 4)) (q : FinitePlace F → Fin (a * N + 4)),
        (∀ w, IsGoodFinitePlace N f w → w (frameFunction f t y (q w)) = 1) ∧
        normalizedFactor2 N (a * N) * mordell_two_step_corollary f t ≤
          ∑ v : InfinitePlace F, v.mult * Real.log (v (frameLogDerivative N f t y (p v))) +
            ∑ᶠ w : FinitePlace F, Real.log (w (frameLogDerivative N f t y (q w))) + C * finrank ℚ F

def LargeHeightPowerArgumentBound (𝒟 : Set ℕ) : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ k : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], f.Monic → f.natDegree = a * N →
    f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, centeredPolynomialHeight f ≤ η → mordell_two_step_corollary f 0 ≤ η →
      mordell_two_step_corollary f 1 ≤ η → ∀ W : Finset F, (∀ t ∈ W, t ∈ nonzeroPowerArguments N f ∧ η ≤ mordell_two_step_corollary f t ∧
        C * (1 + Real.log |(discr F : ℝ)|) < mordell_two_step_corollary f t) → W.card ≤ k

def LargeHeightBoundFromFrameEstimates : Prop := FrameCoefficientAndArgumentBounds → FrameLogDerivativeEstimate →
    ∀ 𝒟 : Set ℕ, ComputableHeightAndCountBounds 𝒟 → LargeHeightPowerArgumentBound 𝒟

end ArithmeticCore.ReciprocalDifferenceHeights.Frame
