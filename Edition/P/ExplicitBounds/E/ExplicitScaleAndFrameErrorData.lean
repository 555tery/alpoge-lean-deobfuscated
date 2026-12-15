/- Reading edition
Defines large scale hypotheses, prime intervals, and explicit error bounds from
logarithmic parameters and approximation data for two families of frames.
-/

import P.CoordinateModels.S.ScaleMomentFrameApproximation
import P.CoordinateModels.S.SeparatedIntervalFrameApproximation
import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
import P.Auxiliary.F.FiniteFieldSchemeShearEstimates

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly

structure LargeScaleConditions (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  hLogJLe2 : Real.log J ≤ t
  hJLarge : 20 ≤ J
  hbLarge : 20 ≤ b
  htLarge : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  hPowC : t ^ C ≤ J
  hPowB : t ^ (10 * (b + 30)) ≤ J

structure ScaleFrameData {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) where
  exponent3 : ℕ
  logExponent : ℕ
  degreeEstimateConstant : ℝ
  scale : ℝ
  hScaleBound29 : d.DegreeEstimates degreeEstimateConstant
  hLogLarge : LargeScaleConditions n exponent3 logExponent degreeEstimateConstant scale (Real.log scale)
  spanningFamily : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  frame2 : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  scaleHyp : ScaleHypotheses d exponent3 logExponent scale
    (geometricGrid (1 / 2) (etaOfScale scale) (Real.log scale ^ exponent3)) spanningFamily
  frameApproximation : ∀ P : Nat.Primes, scale ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * scale ^ 10 →
    CoordinateModels.FrameApproximation.FrameApproximationData (etaOfScale scale)
      (geometricGrid (1 / 2) (etaOfScale scale) (Real.log scale ^ exponent3))
      (ceilLogPow exponent3 scale) (frame2 P) (spanningFamily P)

namespace ScaleFrameData
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ}

def logScale (W : ScaleFrameData d n) : ℝ := Real.log W.scale

def sizeSet (W : ScaleFrameData d n) : Finset ℝ :=
  geometricGrid (1 / 2) (etaOfScale W.scale) (Real.log W.scale ^ W.exponent3)

end ScaleFrameData

def minLogScale : ℝ := 10 ^ 30

def largeLogScaleFilter {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) : Filter (ScaleFrameData d n) :=
  Filter.principal {W | minLogScale ≤ W.logScale}

class AbsPowBound (Q x : ℝ) (w : outParam ℤ) : Prop where
  abs_le : |x| ≤ Q ^ w

def scalePrimes (J : ℝ) : Finset Nat.Primes :=
  ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

namespace ScaleFrameData
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : ScaleFrameData d n)

def logPowerCutoff : ℕ := ⌊W.logScale ^ (W.exponent3 + 5)⌋₊

def inverseSqrtLogError : ℝ := 3 / √W.logScale

def degreeBudget : ℝ :=
  2 * W.logScale ^ 2 * (W.logScale ^ (W.exponent3 + W.logExponent) +
    2 * W.degreeEstimateConstant * W.logScale ^ (2 * W.exponent3 + 10))

def logPowerBudget : ℝ := 2 * W.logScale ^ 2 * (3 + 2 * W.logScale ^ (W.exponent3 - 5))

def frameApproximationError : ℝ := √(2 * n) * etaOfScale W.scale * (ceilLogPow W.exponent3 W.scale : ℝ)

def frameErrorBound (k : ℕ) (s : ℝ) : ℝ := etaOfScale W.scale * (n * ackermannBound2 W.scale W.sizeSet) +
  2 * n * k * (2 + 2 * n + n * s) * (W.sizeSet.card + 1) ^ 2 *
    (ceilLogPow W.exponent3 W.scale : ℝ) ^ 2 / ⌈W.scale ^ 10⌉₊

end ScaleFrameData

end ArithBounds
