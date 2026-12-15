/- Reading edition
Defines selected polynomial exponential terms and specifies frame, height and nonvanishing
estimates, together with numerical thresholds for controlling their combined error.
-/

module
public import P.Roth.U.UniformDiophantineBoundStatements
public import P.Roth.E.ExponentialZeroHeightBoundParameters

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def selectedExponentialTerms {K : Type} [Field K] {n m : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (ι : Fin m → Fin n) (k : ℕ) : Fin m → K :=
  fun l => (P (ι l)).eval (k : K) * α (ι l) ^ k

def polynomialEvalHeightBound {K : Type} [Field K] [NumberField K] {n : ℕ} (e : ℕ) (α : Fin n → K)
    (P : Fin n → Polynomial K) (k : ℕ) : ℝ :=
  exponentialPolynomialHeight e α P + e * Real.log ((k : ℝ) + 1) + Real.log ((e : ℝ) + 1)

def infinitePlaceSumFrameBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ w : InfinitePlace K,
        ∃ (archIndex : InfinitePlace K → Fin m → Fin (m + 1)) (finiteIndex3 : FinitePlace K → Fin m → Fin (m + 1)),
          PlacewiseLinearIndependent (sumAndCoordinateForms m) T archIndex finiteIndex3 ∧
            (m : ℝ) * absoluteLogProjectiveHeight y + (w.mult : ℝ) / (Module.finrank ℚ K : ℝ) * Real.log (infiniteNorm2 w y / w (∑ l, y l)) ≤
              frameProximitySum (sumAndCoordinateForms m) T archIndex finiteIndex3 y

open Classical in
def finitePlaceSumFrameBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ v : FinitePlace K,
        ∃ (archIndex : InfinitePlace K → Fin m → Fin (m + 1)) (finiteIndex3 : FinitePlace K → Fin m → Fin (m + 1)),
          PlacewiseLinearIndependent (sumAndCoordinateForms m) (insert v T) archIndex finiteIndex3 ∧
            (m : ℝ) * absoluteLogProjectiveHeight y + Real.log (finiteNorm2 v y / v (∑ l, y l)) / (Module.finrank ℚ K : ℝ) ≤
              frameProximitySum (sumAndCoordinateForms m) (insert v T) archIndex finiteIndex3 y ∧
            Real.log (placesNormProduct (insert v T)) ≤
              Real.log (placesNormProduct T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def maxSubsumBound (R : ℕ → ℕ → ℕ → ℕ) (n e d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun n' => R n' e d

def nonvanishingTermSelection : Prop :=
  ∀ R : ℕ → ℕ → ℕ → ℕ, ExponentialPolynomialZeroBounds R →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), hasNondegenerateBases α →
        (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
          ((maxSubsumBound R n e d : ℝ) + 1) * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|) ≤ k →
          (∃ i, (P i).eval (k : K) ≠ 0) →
          ∃ (m : ℕ) (ι : Fin m → Fin n), Function.Injective ι ∧ (∀ l, (P (ι l)).eval (k : K) ≠ 0) ∧
            (∀ i, (P i).eval (k : K) ≠ 0 → ∃ l, ι l = i) ∧
            ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, selectedExponentialTerms α P ι k l ∧
            (∀ l, selectedExponentialTerms α P ι k l ≠ 0) ∧ ∑ l, selectedExponentialTerms α P ι k l ≠ 0 ∧
            NoVanishingSubsum (Fin.cons (-(∑ l, selectedExponentialTerms α P ι k l)) (selectedExponentialTerms α P ι k) : Fin (m + 1) → K)

def selectedTermHeightBounds : Prop :=
  ∀ c1_2 : ℕ → ℕ, NonTorsionHeightLowerBound c1_2 →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d → 2 ≤ n →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), hasNondegenerateBases α →
        (∀ i, (P i).natDegree ≤ e) → ∀ (k m : ℕ) (ι : Fin m → Fin n), Function.Injective ι →
          (∀ l, (P (ι l)).eval (k : K) ≠ 0) →
          1 ≤ (c1_2 d : ℝ) * absoluteLogProjectiveHeight α ∧
          absoluteLogProjectiveHeight (selectedExponentialTerms α P ι k) ≤ k * absoluteLogProjectiveHeight α + m * polynomialEvalHeightBound e α P k ∧
          (2 ≤ m → (k : ℝ) ≤ c1_2 d * (absoluteLogProjectiveHeight (selectedExponentialTerms α P ι k) + 2 * polynomialEvalHeightBound e α P k)) ∧
          (∃ T : Finset (FinitePlace K),
            (∀ v : FinitePlace K, (∃ l l', v (selectedExponentialTerms α P ι k l) ≠ v (selectedExponentialTerms α P ι k l')) → v ∈ T) ∧
              Real.log (placesNormProduct T) ≤ 4 * d * m * polynomialEvalHeightBound e α P k) ∧
          (∀ (w : InfinitePlace K) (l : Fin m),
            Real.exp (-(d * polynomialEvalHeightBound e α P k)) ≤ w ((P (ι l)).eval (k : K))) ∧
          (∀ (v : FinitePlace K) (l : Fin m),
            Real.exp (-(d * polynomialEvalHeightBound e α P k)) ≤ v ((P (ι l)).eval (k : K))) ∧
          0 ≤ polynomialEvalHeightBound e α P k ∧
          polynomialEvalHeightBound e α P k ≤
            (1 + e) * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1)

def exponentialSumErrorThreshold (s c n e d t : ℕ) : ℕ :=
  (2 * (6 * c * (t + 1) * d * n ^ 3 * (1 + e)) + (6 * c * (t + 1) * d * n ^ 3 * e) ^ 2 + 1) +
    (2 * (c * s + 2 * c * (1 + e)) + (2 * c * e) ^ 2 + 1)

def exponentialSumErrorEstimate : Prop :=
  ∀ (a s c n e d t m : ℕ) (k X E Y ha hy N : ℝ), exponentialSumErrorThreshold s c n e d t ≤ a → (a : ℝ) * X ≤ k →
    1 ≤ d → 1 ≤ m → m ≤ n → 1 ≤ X → 0 ≤ E → 0 ≤ Y → E + Y ≤ (1 + e) * X + e * Real.log (k + 1) →
    1 ≤ (c : ℝ) * ha → hy ≤ k * ha + m * E → (2 ≤ m → k ≤ c * (hy + 2 * E)) → N ≤ 4 * d * m * (E + Y) →
      (2 ≤ m → (s : ℝ) * X < hy) ∧
        d * E + d * hy / (((4 * d * (t + 1) : ℕ) : ℝ) + 1) + (m.choose 2 : ℝ) * N ≤ 1 / ((t : ℝ) + 1) * k * ha

def maxAdjustedSubspaceBound (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun m => A m d (4 * d * (t + 1))

def exponentialSumThreshold (A R : ℕ → ℕ → ℕ → ℕ) (c1_2 : ℕ → ℕ) (n e d t : ℕ) : ℕ :=
  exponentialSumErrorThreshold (maxAdjustedSubspaceBound A n d t) (c1_2 d) n e d t + maxSubsumBound R n e d + 1

end ArithmeticCore.Roth2.Subspace2
