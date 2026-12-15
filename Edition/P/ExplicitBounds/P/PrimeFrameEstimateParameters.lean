/- Reading edition
Packages degree estimates, prime ranges, frame comparison bounds, and error functions,
then specifies quantitative hypotheses relating these data to scale parameters.
-/

import P.ExplicitBounds.I.IntegerRandomFamilyApproximations
import P.ExplicitBounds.E.ExplicitScaleAndFrameErrorData
import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
import P.Auxiliary.D.DisjointPrimeBlocksWithBoundedLog
import P.Auxiliary.Z.ZetaSingletonAndTruncationLemmas
import P.Auxiliary.F.FiniteFieldSchemeShearEstimates
import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

structure PrimeFrameData {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) where
  degreeEstimateConstant : ℝ
  hScaleBound29 : d.DegreeEstimates degreeEstimateConstant
  primeDivisors : Finset Nat.Primes
  bound2 : ℕ
  width2 : ℝ
  hSecond : ∀ P ∈ primeDivisors, bound2 ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ width2
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  hKNonneg7 : 0 ≤ κ
  frameApproximationError : ℝ
  spanningFamily : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  frame2 : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  hDependent : ∀ P ∈ primeDivisors, PrimePowerCombinationLaws (spanningFamily P) κ κ₁ lam
  hFourth3 : ∀ P ∈ primeDivisors, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    Uniform2 (fun ω α => E α ω) → spanningFamily P (fun α ω => β α * E α ω) a = spanningFamily P E a
  isExact : ∀ P ∈ primeDivisors, CoordinateModels.IsAdmissibleZeta (frame2 P) κ'
  hThird2 : ∀ P ∈ primeDivisors, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    Uniform2 (fun ω α => E α ω) → dist (frame2 P E a) (spanningFamily P E a) ≤ frameApproximationError * ∑ q, (a q : ℝ)
  frameErrorBound : ℕ → ℝ → ℝ
  auxiliary_arithmetic_input : ∀ P ∈ primeDivisors, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ bound2 → CoordinateUpdateGramBound (spanningFamily P) κ α γ a k (frameErrorBound k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  hSqLe15 : ∀ z ∈ sizes, 0 ≤ z
  logPowerCutoff : ℕ
  inverseSqrtLogError : ℝ
  degreeBudget : ℝ
  logPowerBudget : ℝ
  scale3 : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.isFiniteBasic (lift z j) ∧ LocalModels.IsIntegerStep (lift z j) logPowerCutoff ∧
    d.D (lift z j) ≤ (1 + inverseSqrtLogError) * ((j : ℕ) + 1) * κ * z + degreeBudget ∧
    ∀ P ∈ primeDivisors, ∃ E, NondegenerateModApprox ((P : ℕ) ^ n) (fun _ : Unit => PrimeCoordinates.centeredCoord z 0) E scale3 ∧
      dist (A.restrictValue P (lift z j)) (spanningFamily P E (Pi.single ((), j) 1)) ≤ logPowerBudget
  quarterRootScale : ℕ
  cutoffAt : ℝ
  η : ℝ
  hOneLeFloor : 1 ≤ quarterRootScale
  hWeightPos6 : 0 < η

namespace PrimeFrameData
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n)

def IsBoundedFiniteIntegerStep (y : A.M.F) : Prop := A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y S.quarterRootScale ∧
    d.D y ≤ S.cutoffAt

def degreeErrorBudget : ℝ := 4 * (S.cutoffAt + S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2) / S.η

def stepApproximationError : ℝ := √(8 * S.quarterRootScale * S.η)

def entropyErrorBound (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.width2))

def PrimeBlockPartition (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.primeDivisors, P ∉ B → q P

end PrimeFrameData

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ}

structure PrimeFrameScaleBounds (S : PrimeFrameData d n) (b : ℕ) (J t : ℝ) : Prop where
  cardLower : J ^ 9 / 2 ≤ S.primeDivisors.card
  hFirst6 : ∀ P ∈ S.primeDivisors, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  bound2 : J ^ 10 ≤ S.bound2
  width2 : S.width2 = 11 * t
  degreeEstimateConstant : S.degreeEstimateConstant ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  hKBound6 : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  frameApproximationError : 0 ≤ S.frameApproximationError ∧ S.frameApproximationError ≤ √(2 * n) * S.lam / t ^ 2
  frameErrorBound : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.frameErrorBound k s ∧ S.frameErrorBound k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  logPowerCutoff : (S.logPowerCutoff : ℝ) ≤ t ^ (b + 5)
  inverseSqrtLogError : S.inverseSqrtLogError = 3 / √(t)
  degreeBudget : 0 ≤ S.degreeBudget ∧ S.degreeBudget ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  logPowerBudget : S.logPowerBudget ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  scale3 : 0 ≤ S.scale3 ∧ S.scale3 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  quarterRootScale : S.quarterRootScale = ⌊J ^ (1 / 4 : ℝ)⌋₊
  cutoffAt : S.cutoffAt = J ^ 3
  η : S.η = J⁻¹ ^ 2

end ArithBounds
