/- Reading edition
Defines bounded field generation and conjugate tuple counting hypotheses, explicit
constants and their proposed implication for counting fields with restricted
discriminants.
-/

import P.Arithmetic.D.DiscriminantAndTorsionCountingBounds
import P.ExplicitBounds.M.MinimalVectorDefinitions
import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.FieldCountReductions
open ArithmeticCore ArithmeticCore.Variants2 ArithmeticCore.Variants2.ExplicitConstants2
    ArithmeticCore.Variants2.ExplicitConstants2.Torsion2 NumberField Module

def BoundedFieldGeneration (c : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ)
  (m : ℕ), finrank ℚ K = n + 1 → (∀ x, FieldCounting.radicalIntegral m (σ x)) → ∃ α : (Fin (n + 1) →
      Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, FieldCounting.MinimalConjugateVector m π z ∧ ‖z‖ ≤ Real.exp (c n * (1 + Real.log |(discr K : ℝ)|)) ∧ z
          0 = σ (α π)

def BoundedGeneratorCount (J₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n c g : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ),
  (J₀ n c g : ℝ) ≤ J → ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, FieldCounting.MinimalConjugateVector m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ)
        ≤
        Real.exp (J / (g + 1))

def generatorHeightExponent (n : ℕ) : ℕ := 2 * (n + 1) + IntegralCoordinateTransfer.coordinateHeightFactor (n + 1)

def recursiveCountingConstant (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  2 ^ d ^ d * 3 ^ (J₀ (d - 1) (c (d - 1)) (d ^ d * (g + 1) - 1) + 1)

def CoreCountFromGenerators : Prop := ∀ (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ), FieldCounting.radicalIntegralOfDiscr →
  BoundedFieldGeneration c → BoundedGeneratorCount J₀ → BoundedDiscriminantSupportCount (recursiveCountingConstant c J₀)

end ArithBounds.CountingFieldsBounds2.FieldCountReductions
