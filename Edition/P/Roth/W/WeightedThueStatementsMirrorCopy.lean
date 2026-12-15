/- Reading edition
A second copy of the weighted binary form lower-bound statements, giving |Φ(x,y)| ≫
H^(δ−√(δ(a+b))−β) and the derived homogeneous, root-approximation and cubic covariant
bound packages.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

def wt (a b : ℕ) : Fin 2 → ℕ := ![a, b]

def evalBinary (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ

def binaryCoeffNorm (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m : ℝ)|

def weightedPairHeight (a b : ℕ) (x y : ℤ) : ℝ := max (|(x : ℝ)| ^ ((1 : ℝ) / a)) (|(y : ℝ)| ^ ((1 : ℝ) / b))

def sqrtDegreeSum (a b δ : ℕ) : ℝ := Real.sqrt (δ * (a + b))

structure Data2 (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  wittAdditionPullback : Nat.Coprime a b
  hundred_le_lam : a + b < δ
  iso : IsWeightedHomogeneous (wt a b) Φ δ
  hSquarefree2 : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  paired_common_condition_proof : (a = 1 ∧ b = 1) ∨ (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)

def UniformCoordinateBounds (a b δ : ℕ) (β C0 C1 : ℝ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, evalBinary Φ x y ≠ 0 → C0 + C1 * Real.log (binaryCoeffNorm Φ) ≤ Real.log (weightedPairHeight a b x y) →
    weightedPairHeight a b x y ^ ((δ : ℝ) - sqrtDegreeSum a b δ - β) < |(evalBinary Φ x y : ℝ)|

def EffectiveWeightedValueBound : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - sqrtDegreeSum a b δ →
    ∃ C0 C1 : ℝ, ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → UniformCoordinateBounds a b δ β C0 C1 Φ

def PerFormWeightedValueBound : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - sqrtDegreeSum a b δ →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → ∃ C0 : ℝ, UniformCoordinateBounds a b δ β C0 0 Φ

def ComputableWeightedValueBound : Prop :=
  ∃ C0 C1 : ℕ × ℕ × ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - sqrtDegreeSum a b δ →
      ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ →
        UniformCoordinateBounds a b δ (1 / ((n : ℝ) + 1)) (C0 (a, b, δ, n)) (C1 (a, b, δ, n)) Φ

def WeightedValueBoundWithConstants (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - sqrtDegreeSum a b δ → ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ →
    UniformCoordinateBounds a b δ (1 / ((n : ℝ) + 1)) (C0 a b δ n) (C1 a b δ n) Φ

def HomogeneousFormValueBound (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, F.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ x y : ℤ, evalBinary F x y ≠ 0 → C0 + C1 * Real.log (binaryCoeffNorm F) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) →
      max |(x : ℝ)| |(y : ℝ)| ^ ((d : ℝ) - Real.sqrt (2 * d) - β) < |(evalBinary F x y : ℝ)|

def EffectiveHomogeneousFormValueBound : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, HomogeneousFormValueBound d β C0 C1

def integerPolynomialCoeffL1 (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

def DysonApproximationBound (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C0 + C1 * Real.log (integerPolynomialCoeffL1 f) ≤ Real.log y →
      (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < |α - x / y|

def EffectiveDysonApproximation : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, DysonApproximationBound d β C0 C1

def ComputableFormAndDysonBounds : Prop :=
  ∃ C0 C1 : ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
      HomogeneousFormValueBound d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n)) ∧
      DysonApproximationBound d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n))

def FormAndDysonBoundsWithConstants (C0 C1 : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
    HomogeneousFormValueBound d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n) ∧ DysonApproximationBound d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n)

def MordellDifferenceBound (β hNonneg7 : ℝ) : Prop :=
  ∀ x y : ℤ,
    (x ^ 3 ≠ y ^ 2 → hNonneg7 ≤ weightedPairHeight 2 3 x y → weightedPairHeight 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|) ∧
    (4 * x ^ 3 ≠ y ^ 2 → hNonneg7 ≤ weightedPairHeight 2 3 x y →
      weightedPairHeight 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((4 * x ^ 3 - y ^ 2 : ℤ) : ℝ)|)

def EffectiveMordellDifferenceBound : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ hNonneg7 : ℝ, MordellDifferenceBound β hNonneg7

def MordellDifferenceBoundWithThresholds (hNonneg7 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → MordellDifferenceBound (1 / ((n : ℝ) + 1)) (hNonneg7 n)

def binaryCubic (c : Fin 4 → ℤ) (x y : ℤ) : ℤ := c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3

def binaryCubicDiscriminant (c : Fin 4 → ℤ) : ℤ :=
  c 1 ^ 2 * c 2 ^ 2 - 4 * c 0 * c 2 ^ 3 - 4 * c 1 ^ 3 * c 3 - 27 * c 0 ^ 2 * c 3 ^ 2 + 18 * c 0 * c 1 * c 2 * c 3

def binaryCubicHessian (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (c 1 ^ 2 - 3 * c 0 * c 2) * x ^ 2 + (c 1 * c 2 - 9 * c 0 * c 3) * x * y + (c 2 ^ 2 - 3 * c 1 * c 3) * y ^ 2

def binaryCubicCovariant (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (27 * c 0 ^ 2 * c 3 - 9 * c 0 * c 1 * c 2 + 2 * c 1 ^ 3) * x ^ 3
  + (27 * c 0 * c 1 * c 3 - 18 * c 0 * c 2 ^ 2 + 3 * c 1 ^ 2 * c 2) * x ^ 2 * y
  + (-27 * c 0 * c 2 * c 3 + 18 * c 1 ^ 2 * c 3 - 3 * c 1 * c 2 ^ 2) * x * y ^ 2
  + (-27 * c 0 * c 3 ^ 2 + 9 * c 1 * c 2 * c 3 - 2 * c 2 ^ 3) * y ^ 3

theorem binaryCubic_covariant_syzygy (c : Fin 4 → ℤ) (x y : ℤ) :
    4 * binaryCubicHessian c x y ^ 3 - binaryCubicCovariant c x y ^ 2 = 27 * binaryCubicDiscriminant c * binaryCubic c x y ^ 2 := by
  unfold binaryCubicHessian binaryCubicCovariant binaryCubicDiscriminant binaryCubic; ring

def cubicApproximationExponent (β : ℝ) : ℝ := Real.sqrt (15 / 2) + β / 2

def CubicSyzygyValueBound (β hNonneg7 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x y : ℤ), binaryCubicDiscriminant c ≠ 0 → binaryCubic c x y ≠ 0 → hNonneg7 ≤ weightedPairHeight 2 3 (binaryCubicHessian c x y) (binaryCubicCovariant c x y) →
    weightedPairHeight 2 3 (binaryCubicHessian c x y) (binaryCubicCovariant c x y) ^ (6 - 2 * cubicApproximationExponent β) < 27 * |(binaryCubicDiscriminant c : ℝ)| * (binaryCubic c x y : ℝ) ^ 2

def EffectiveCubicSyzygyValueBound : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ hNonneg7 : ℝ, CubicSyzygyValueBound β hNonneg7

def hCube2 (c : Fin 4 → ℤ) : ℝ := max (max |(c 0 : ℝ)| |(c 1 : ℝ)|) (max |(c 2 : ℝ)| |(c 3 : ℝ)|)

def CubicRootApproximationBound (β hNonneg7 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → binaryCubic c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y → 30 * hCube2 c * max 1 hNonneg7 ≤ y →
      (2 * hCube2 c * y) ^ (-cubicApproximationExponent β) / 150 < |α - x / y|

def EffectiveCubicRootApproximation : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ hNonneg7 : ℝ, CubicRootApproximationBound β hNonneg7

def CubicBoundsWithThresholds (hNonneg7 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 →
    CubicSyzygyValueBound (1 / ((n : ℝ) + 1)) (hNonneg7 n) ∧ CubicRootApproximationBound (1 / ((n : ℝ) + 1)) (hNonneg7 n)

def AllEffectiveValueStatements : Prop := EffectiveWeightedValueBound ∧ PerFormWeightedValueBound ∧ EffectiveHomogeneousFormValueBound ∧ EffectiveDysonApproximation ∧ EffectiveMordellDifferenceBound ∧ EffectiveCubicSyzygyValueBound ∧ EffectiveCubicRootApproximation
def AllComputableValueStatements : Prop := ComputableWeightedValueBound ∧ ComputableFormAndDysonBounds

end ArithmeticCore.Roth2
