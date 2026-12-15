/- Reading edition
Defines recursive height factors and scale exponents and formulates the estimates
connecting tangent system descent to an explicit relative height inequality.
-/

import P.Arithmetic.E.ExplicitRelativeHeightSpecialization

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
  ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht logarithmicRadical2)

def descentLevelIncrement (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def descentProjectiveBound (d L : ℕ) : ℕ := importedProjectiveLevelBound d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def descentBound2 (d n L : ℕ) : ℕ := mainScaleExponent (ArithmeticCore.One.factorialBound d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def recursiveHeightFactor (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => importedProjectiveLevelBound d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ descentBound2 d n L * (descentProjectiveBound d L + 1) ^ (d + 1) *
      recursiveHeightFactor d n s (L + descentLevelIncrement d)

def recursiveScaleExponent (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ descentBound2 d n L) (recursiveScaleExponent d n s (L + descentLevelIncrement d))

def TangentSystemSizeMonotone : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : RationalPolynomialData σ r) (g g' : ℕ), g ≤ g' → 𝓛.Size2 g →
  𝓛.Size2 g'

def TrivialSystemExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : RationalPolynomialData (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.Size2 0 ∧ height2 c = 1 ∧ ∀ a, isRegularAtPoint 𝓛 c a

def ProjectiveBoundDominatesInput : Prop := ∀ d b : ℕ, b ≤ importedProjectiveLevelBound d 3 b

def ProjectiveBoundMonotone : Prop := ∀ d b b' : ℕ, b ≤ b' → importedProjectiveLevelBound d 3 b ≤ importedProjectiveLevelBound d 3 b'

def DescentLevelGrowthBound : Prop := ∀ d L : ℕ, (descentProjectiveBound d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + descentLevelIncrement d)

def ExtensionReductionStatement : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.Size2 (2 ^ 2 ^ L) → isRegularAtPoint 𝓛 c (lmulCharpolyCoeffs k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ symmetricTowerExcess x₀ →
  (2 ^ 2 ^ descentBound2 d n L : ℕ) * (height2 c + logDegreeDiscScale (2 ^ descentBound2 d n L) k) ≤
    ht x₀ →
  ∃ (system2 : RationalPolynomialData (Fin d) 0) (c' : system2.γ → k), system2.s = s ∧ system2.Size2 (2 ^ 2 ^ (L + descentLevelIncrement d)) ∧
    isRegularAtPoint system2 c' (lmulCharpolyCoeffs k d x₀) ∧ height2 c' ≤ ((descentProjectiveBound d L + 1) ^ (d + 1) : ℕ) *
      height2 c

def TangentSystemDescentContradiction : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.Size2 (2 ^ 2 ^ L) → isRegularAtPoint 𝓛 c (lmulCharpolyCoeffs k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ symmetricTowerExcess x₀ →
  (recursiveHeightFactor d n s L : ℝ) * (height2 c + logDegreeDiscScale (recursiveScaleExponent d n s L) k) ≤ ht x₀ → False

def ExcessOfHeightInequalityFailure : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ symmetricTowerExcess x₀ ∧ Y < ht x₀

def RecursiveRelativeHeightInequality : Prop := ∀ r n : ℕ,
  RelativeHeightInequality r n (2 * recursiveHeightFactor r n r (r + n + 2)) (recursiveScaleExponent r n r (r + n + 2))

def RecursiveHeightFactorBound : Prop := ∀ d n s L : ℕ,
  recursiveHeightFactor d n s L ≤ 2 ^ 2 ^ (descentBound2 d n (L + (s + 1) * descentLevelIncrement d) + s + 2)

def RecursiveScaleExponentBound : Prop := ∀ d n s L : ℕ, recursiveScaleExponent d n s L ≤ 2 ^ descentBound2 d n (L + s *
  descentLevelIncrement d)

def DescentExponentFactorialBound : Prop := ∀ d n : ℕ, 1 ≤ d →
  descentBound2 d n (d + n + 2 + (d + 1) * descentLevelIncrement d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def ProjectiveDominationFromGrowth : Prop := GrowthIterationProperties → ProjectiveBoundDominatesInput
def ProjectiveMonotonicityFromGrowth : Prop := GrowthIterationProperties → ProjectiveBoundMonotone
def DescentLevelBoundFromGrowth : Prop := GrowthIterationProperties → DescentLevelGrowthBound
def HeightIterationEstimate : Prop := heightScaleProperties → RegularStateReduction → HeightComparison → ProjectiveBoundDominatesInput → DescentLevelGrowthBound →
  TangentSystemSizeMonotone → ExtensionReductionStatement
def DescentContradictionFromIteration : Prop := heightScaleProperties → ProjectiveBoundDominatesInput → ExtensionReductionStatement → (∀ d, zeroDimHeightBound d (importedProjectiveLevelBound d 3)) →
  charpolyCoeffHeightComparison → TangentSystemDescentContradiction
def RelativeInequalityFromDescent : Prop := heightScaleProperties → TrivialSystemExists → TangentSystemSizeMonotone → ExcessOfHeightInequalityFailure →
  TangentSystemDescentContradiction →
  RecursiveRelativeHeightInequality
def HeightFactorBoundFromGrowth : Prop := ProjectiveBoundMonotone → DescentLevelGrowthBound → RecursiveHeightFactorBound
def ExplicitInequalityFromRecursive : Prop := heightScaleProperties → RecursiveRelativeHeightInequality → RecursiveHeightFactorBound → RecursiveScaleExponentBound →
  DescentExponentFactorialBound →
  ExplicitRelativeHeightInequality2

end ArithmeticCore.FixedDegree2
