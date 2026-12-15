/- Reading edition
Defines a factorial bound on splitting field degree and two transformations of distinct
roots used to reduce the target statement to split cases.
-/

module
public import P.Arithmetic.S.SuperellipticPointCountingFramework

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights

open NumberField Module Polynomial

def splittingFieldFactorialBound : Prop :=
  ∀ (F : Type) [Field F] (f : F[X]), finrank F f.SplittingField ≤ f.natDegree.factorial

def affineRootNormalization : Prop :=
  ∀ (L : Type) [Field L] (k : ℕ) (a : Fin (k + 2) → L), Function.Injective a →
    ∃ ρ : Fin (k + 1) → L, IsNormalizedRootConfiguration ρ ∧ ∃ c : L, c ≠ 0 ∧
      ∀ x : L, ∏ i, (x - a i) = c * rootDifferenceProduct4 ρ ((x - a 0) / (a 1 - a 0))

def reciprocalRootNormalization : Prop :=
  ∀ (L : Type) [Field L] (m : ℕ) (a : Fin (m + 1) → L), Function.Injective a →
    ∃ b : Fin m → L, Function.Injective b ∧ ∃ c : L, c ≠ 0 ∧ ∀ x : L, x ≠ a 0 →
      (∏ i, (x - a i)) * (x - a 0)⁻¹ ^ (m + 1) = c * ∏ j, ((x - a 0)⁻¹ - b j)

def reductionToSplitCase : Prop :=
  splittingFieldFactorialBound → affineRootNormalization → reciprocalRootNormalization → (∀ N k e : ℕ,
      Hyperbolic2 N (k + 2) → Split2 N k e) →
    UniformSuperellipticPointBound2

end ArithmeticCore.ReciprocalDifferenceHeights
