/- Reading edition
Defines effective height transfer for enlarged and fixed period matrices and combines
enlarged transfer with level height bounds to obtain uniform enlarged period bounds.
-/

import P.Periods.T.ThetaJetAnalyticityAndDerivativesPart2

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open NumberField Height Matrix Module Real

def PeriodHeightBound (g M d D A : ℕ) : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (X : AbelianVariety5 K) (S : Finset (Place4 K))
    (σ : K →+* ℂ) (U : _) (t : Fin (dimension6 X) → _)
    (u : _ →+ Points4 X σ), finrank ℚ K ≤ d → dimension6 X = g →
      (∀ w ∉ S, InertiaFixesTorsion2 X w) → IsNormalizedUniformization2 (U := U) t u →
    ∃ (L : AlgebraicIntermediateField2) (_ : NumberField L) (z : AlgebraicThetaPoint (8 * g) M L)
      (N : Matrix _ (Fin (dimension6 X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def EffectiveEnlargedHeightTransfer : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  ThetaHeightBound2 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) →
    PeriodHeightBound g M d (D (g + M + d)) (D (g + M + d) * A)

def GivenPeriodHeightBound (g M d k D A : ℕ) : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (X : AbelianVariety5 K) (S : Finset (Place4 K))
    (σ : K →+* ℂ) (U : _) (t : Fin (dimension6 X) → _)
    (u : _ →+ Points4 X σ) (Ω N : Matrix (Fin (dimension6 X)) (Fin (dimension6 X)) ℂ),
      finrank ℚ K ≤ d → dimension6 X = g →
    (∀ w ∉ S, InertiaFixesTorsion2 X w) → IsNormalizedUniformization2 (U := U) t u → IsPeriodMatrix Ω →
      N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dimension6 X) → ℤ, v = fromCols Ω 1 *ᵥ fun j =>
      (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dimension6 X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : AlgebraicIntermediateField2) (_ : NumberField L) (z : AlgebraicThetaPoint (dimension6 X) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def EffectiveFixedPeriodTransfer : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  ThetaHeightBound2 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    GivenPeriodHeightBound g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def EnlargedPeriodBoundsExist : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, PeriodHeightBound g M d D A

end Reduction24

end

namespace Reduction24

variable {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem uniform_bound_of_height_bound (p : EffectiveEnlargedHeightTransfer) (h : UniformThetaHeightBound M C) : EnlargedPeriodBoundsExist := fun g =>
  have ⟨_, _, p⟩ := p
  have ⟨a, b, c⟩ := h (8 * g)
  ⟨_, a, b, fun d => ⟨_, _, p g _ d _ _ a b c fun _ l =>
    Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩

end Reduction24
