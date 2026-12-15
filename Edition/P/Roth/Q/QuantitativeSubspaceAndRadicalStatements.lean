/- Reading edition
Formulates number field inequalities for linear forms, nondegenerate zero sums, truncated
local contributions and radicals, including explicit and computable constant variants.
-/

import P.Roth.S.SubspaceTheoremEffectiveStatements

section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def hhNonneg2 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := 1 + listHeight2 L + Real.log |(discr K : ℝ)|

def frameProximitySum {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  ((∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (matrixIndex2 w i) ⬝ᵥ x))) +
    ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm2 v x / v (L (hSmulFixed5 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ)

def SubspaceBound (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → absoluteLogProjectiveHeight y ≤ A * hhNonneg2 L → y ⬝ᵥ x ≠ 0) →
          (A : ℝ) * hhNonneg2 L < absoluteLogProjectiveHeight x →
      ∀ (T : Finset (FinitePlace K)) (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R),
        PlacewiseLinearIndependent L T matrixIndex2 hSmulFixed5 →
        frameProximitySum L T matrixIndex2 hSmulFixed5 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * absoluteLogProjectiveHeight x +
          (n.choose 2 : ℝ) * (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ))

def SubspaceBoundExists : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SubspaceBound n R d t A
def UniformSubspaceBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → SubspaceBound n R d t (A n R d t)
def ComputableSubspaceBound : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ UniformSubspaceBound fun n R d t => A (n, R, d, t)

def SplitSubspaceBound (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → absoluteLogProjectiveHeight y ≤ B * (1 + listHeight2 L) → y ⬝ᵥ x ≠ 0) →
          (A : ℝ) * hhNonneg2 L < absoluteLogProjectiveHeight x →
      ∀ (T : Finset (FinitePlace K)) (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R),
        PlacewiseLinearIndependent L T matrixIndex2 hSmulFixed5 →
        frameProximitySum L T matrixIndex2 hSmulFixed5 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * absoluteLogProjectiveHeight x +
          (n.choose 2 : ℝ) * (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ))

def SplitSubspaceBoundExists : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SplitSubspaceBound n R d t A (B n)
def UniformSplitSubspaceBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → SplitSubspaceBound n R d t (A n R d t) (B n)
def ComputableSplitSubspaceBound : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    UniformSplitSubspaceBound (fun n R d t => A (n, R, d, t)) B

def logRadical2 (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)

def NoVanishingSubsum (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0

def sumAndCoordinateForms (n : ℕ) : Fin (n + 1) → Fin n → K :=
  fun r j => if r = 0 ∨ r = j.succ then 1 else 0

def ZeroSumProximityBound (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → NoVanishingSubsum x →
      (A : ℝ) * hhNonneg2 (sumAndCoordinateForms (K := K) n) < absoluteLogProjectiveHeight (fun j : Fin n => x j.succ) →
      ∀ (T : Finset (FinitePlace K)) (matrixIndex2 : InfinitePlace K → Fin n → Fin (n + 1))
        (hSmulFixed5 : FinitePlace K → Fin n → Fin (n + 1)), PlacewiseLinearIndependent
            (sumAndCoordinateForms n) T matrixIndex2 hSmulFixed5 →
        frameProximitySum (sumAndCoordinateForms n) T matrixIndex2 hSmulFixed5 (fun j : Fin n => x j.succ) ≤
          ((n : ℝ) + 1 / ((t : ℝ) + 1)) * absoluteLogProjectiveHeight (fun j : Fin n => x j.succ) +
            (n.choose 2 : ℝ) * (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ))

def ZeroSumProximityBoundExists : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, ZeroSumProximityBound n d t A
def UniformZeroSumProximityBound (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → ZeroSumProximityBound n d t (A n d t)
def ComputableZeroSumProximityBound : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ UniformZeroSumProximityBound fun n d t => A (n, d, t)

def FormsInGeneralPosition {q : ℕ} (L : Fin q → Fin n → K) : Prop :=
  ∀ s : Fin n → Fin q, Function.Injective s → LinearIndependent K fun i => L (s i)

def truncatedCountingSum {q : ℕ} (L : Fin q → Fin n → K) (x : Fin n → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      (∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))) / (Module.finrank ℚ K : ℝ)

def TruncatedCountingBound (n q d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin q → Fin n → K, FormsInGeneralPosition L → ∀ x : Fin n → K, x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → absoluteLogProjectiveHeight y ≤ A * hhNonneg2 L → y ⬝ᵥ x ≠ 0) →
          (A : ℝ) * hhNonneg2 L < absoluteLogProjectiveHeight x →
      ((q : ℝ) - n - 1 / ((t : ℝ) + 1)) * absoluteLogProjectiveHeight x ≤ truncatedCountingSum L x

def TruncatedCountingBoundExists : Prop := ∀ n q d t : ℕ, 2 ≤ n → ∃ A : ℕ, TruncatedCountingBound n q d t A
def CubicBoundsWithThresholds (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n q d t : ℕ, 2 ≤ n → TruncatedCountingBound n q d t (A n q d t)
def ComputableTruncatedCountingBound : Prop := ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧
    CubicBoundsWithThresholds fun n q d t => A (n, q, d, t)

def ZeroSumRadicalBound (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → NoVanishingSubsum x →
      absoluteLogProjectiveHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * logRadical2 x + A * (1 + Real.log |(discr K : ℝ)|)

def ZeroSumRadicalBoundExists : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, ZeroSumRadicalBound n d t A
def UniformZeroSumRadicalBound (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → ZeroSumRadicalBound n d t (A n d t)
def ComputableZeroSumRadicalBound : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ UniformZeroSumRadicalBound fun n d t => A (n, d, t)

end ArithmeticCore.Roth2.Subspace2
