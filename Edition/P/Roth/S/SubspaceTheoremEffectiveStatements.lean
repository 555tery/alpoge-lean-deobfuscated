/- Reading edition
Defines projective heights over number fields and formulates effective subspace-theorem
gap statements, both general and over integers, asserting small solutions lie in
bounded-height hyperplanes.
-/

import Mathlib

section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm2 (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm2 (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeMultiplicativeHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm2 v x

def absoluteLogProjectiveHeight (x : Fin n → K) : ℝ := Real.log (relativeMultiplicativeHeight x) / (Module.finrank ℚ K : ℝ)

def formHeight2 (l : Fin n → K) : ℝ := absoluteLogProjectiveHeight (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight2 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight2 (L r)

def placesNormProduct (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def subspaceHeightParameter {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight2 L + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T)

def lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infiniteRowIndex : InfinitePlace K → Fin n → Fin R) (finiteRowIndex : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (infiniteRowIndex w i) ⬝ᵥ x) / infiniteNorm2 w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (finiteRowIndex v i) ⬝ᵥ x) / finiteNorm2 v x

def PlacewiseLinearIndependent {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infiniteRowIndex : InfinitePlace K → Fin n → Fin R) (finiteRowIndex : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (infiniteRowIndex w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (finiteRowIndex v i)

def SubspaceGapBound (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (infiniteRowIndex : InfinitePlace K → Fin n → Fin R) (finiteRowIndex : FinitePlace K → Fin n → Fin R),
          PlacewiseLinearIndependent L T infiniteRowIndex finiteRowIndex →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T infiniteRowIndex finiteRowIndex x ≤ relativeMultiplicativeHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) →
          (A : ℝ) * subspaceHeightParameter L T < absoluteLogProjectiveHeight x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ absoluteLogProjectiveHeight y ≤ A * subspaceHeightParameter L T

def SubspaceGapExists : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SubspaceGapBound n R d t A

def SubspaceGapWith (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → SubspaceGapBound n R d t (A n R d t)

def SubspaceGapEffective : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ SubspaceGapWith fun n R d t => A (n, R, d, t)

def SubspaceBoundWithTwoConstants (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (infiniteRowIndex : InfinitePlace K → Fin n → Fin R) (finiteRowIndex : FinitePlace K → Fin n → Fin R),
          PlacewiseLinearIndependent L T infiniteRowIndex finiteRowIndex →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T infiniteRowIndex finiteRowIndex x ≤ relativeMultiplicativeHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) →
          (A : ℝ) * subspaceHeightParameter L T < absoluteLogProjectiveHeight x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ absoluteLogProjectiveHeight y ≤ B * (1 + listHeight2 L)

def SubspaceGapSplitExists : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SubspaceBoundWithTwoConstants n R d t A (B n)

def UniformSubspaceTwoConstantBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → SubspaceBoundWithTwoConstants n R d t (A n R d t) (B n)

def SubspaceGapSplitEffective : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    UniformSubspaceTwoConstantBound (fun n R d t => A (n, R, d, t)) B

def intSupNorm (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|

def formsComplexity {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + listHeight2 L + Real.log |(discr F : ℝ)|

def SmallProductHyperplaneBound (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ intSupNorm x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * formsComplexity L < Real.log (intSupNorm x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (intSupNorm y) ≤ A * formsComplexity L

def IntegerSubspaceGapExists : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SmallProductHyperplaneBound n R d t A

def IntegerSubspaceGapWith (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → SmallProductHyperplaneBound n R d t (A n R d t)

def IntegerSubspaceGapEffective : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ IntegerSubspaceGapWith fun n R d t => A (n, R, d, t)

end ArithmeticCore.Roth2.Subspace2
