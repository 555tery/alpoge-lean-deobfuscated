/- Reading edition
Packages limit data of scales, heights and prime families into a structure and states
interface propositions for centered certificates, coordinate approximations, moment
bounds, update reductions, prime frame properties and good system assembly.
-/

import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirements
import P.Arithmetic.S.ScaleApproximationSetup

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.scaleParams
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

structure Setup2 {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.DegreeEstimates c₀
  special_linear : ContainsSpecialLinear2 n b C c₀ J t
  ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  hScheme2 : ScaleHypotheses d b C J t (geometricGrid (1 / 2) (etaOfScale t) (t ^ b)) ζ
  frameApproximation : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    CoordinateModels.FrameApproximation.FrameApproximationData (etaOfScale t) (geometricGrid (1 / 2) (etaOfScale t) (t ^ b)) (ceilLogPow b t) (ζ' P) (ζ P)

def Setup2.Λ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n) : Finset ℝ := geometricGrid (1 / 2) (etaOfScale W.t) (W.t ^ W.b)

def CenteredCoordApproxCertificateExistence : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (badLocus : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y ⌊W.t ^ (W.b + 5)⌋₊) ∧ ApproxCertificate d W.c₀ W.b W.C W.J W.t (ackermannBound2 W.t W.Λ) W.ζ j z (PrimeCoordinates.centeredCoord z 0) y badLocus err

def AckermannAndIntervalFirstMomentBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n),
  ((ceilLogPow W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ ackermannBound2 W.t W.Λ ∧ ackermannBound2 W.t W.Λ ≤ CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ ∧
  CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * ackermannBound2 W.t W.Λ ∧
  CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ ≤ 2 / 5 * ((ceilLogPow W.b W.t : ℕ) : ℝ) ^ 2

namespace Setup2
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n)
def integerStepBound : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def sqrtSlack : ℝ := 3 / √W.t
def certificateErrorBound : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def approxErrorBound : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def gramScale : ℝ := √(2 * n) * etaOfScale W.t * (ceilLogPow W.b W.t : ℝ)
def updateWeightBound (k : ℕ) (s : ℝ) : ℝ := etaOfScale W.t * (n * ackermannBound2 W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (ceilLogPow W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end Setup2

def SingleCoordReductionApproximation : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y W.integerStepBound ∧ d.D y ≤ (1 + W.sqrtSlack) * ((j : ℕ) + 1) * ackermannBound2 W.t W.Λ * z + W.certificateErrorBound ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * primeDivisors W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ primeInterval W.J, P ∉ B → ∃ E, ModApprox ((P : ℕ) ^ n) (fun _ : Unit => PrimeCoordinates.centeredCoord z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.restrictValue P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.approxErrorBound
def CoordApproximationOfCertificate : Prop := CenteredCoordApproxCertificateExistence → SingleCoordReductionApproximation

def InterlacingAndCoordinateGramBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n),
  (∀ P ∈ primeInterval W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    CoordinateUpdateGramBound (W.ζ P) (ackermannBound2 W.t W.Λ) α γ a k (W.updateWeightBound k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.updateWeightBound k s ∧ W.updateWeightBound k s ≤ n * ((ceilLogPow W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def GramBoundsOfFiberIdentityEstimate : Prop := fiberIdentityGramEstimate → InterlacingAndCoordinateGramBounds

def PrimeIntervalZetaLaws : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n), ∀ P ∈ primeInterval W.J,
  PrimePowerCombinationLaws (W.ζ P) (ackermannBound2 W.t W.Λ) (linearBudget W.t W.Λ) (ceilLogPow W.b W.t) ∧
  CoordinateModels.IsAdmissibleZeta (W.ζ' P) (CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    Uniform2 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.gramScale * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    Uniform2 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def FrobeniusDataOfPrescribedSizes : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : FrobeniusData d n, ParameterSet S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

def FrobeniusDataOfScaleEstimates : Prop := primeIntervalSelection → SingleCoordReductionApproximation → InterlacingAndCoordinateGramBounds → PrimeIntervalZetaLaws → AckermannAndIntervalFirstMomentBounds → FrobeniusDataOfPrescribedSizes

end ArithmeticCore.E.scaleParams
