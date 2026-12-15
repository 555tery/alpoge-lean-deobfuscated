/- Reading edition
Mirror of the parameter formulas and auxiliary-construction statements showing how
admissible choices of K, e and μ yield weighted lower bounds and the derived homogeneous
and cubic consequences.
-/

module
public import P.Arithmetic.U.UniformHeightBoundsFromRuleExposure
public import P.Roth.W.WeightedThueStatementsMirrorCopy
public import P.Roth.C.CubicMahlerApproximationBounds

@[expose] public section

namespace ArithmeticCore.Roth2

def auxiliaryDegreeParameter (δ n : ℕ) : ℕ := (3 * δ + 4) * (n + 1)
def auxiliaryOrderParameter (δ n : ℕ) : ℕ := (δ + auxiliaryDegreeParameter δ n + 2) ^ 8
def weightedConstantC0FromBound (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (auxiliaryOrderParameter δ n) + 1
def weightedConstantC1FromBound (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (auxiliaryOrderParameter δ n) + 1
def homogeneousConstantC0FromWeighted (C0 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C0 1 1 d n + 4 * d * (n + 1) + 4
def homogeneousConstantC1FromWeighted (C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C1 1 1 d n + 4 * (d + 1) * (n + 1)
def mordellThresholdFromWeighted (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (C0 2 3 6 n + 2 * C1 2 3 6 n)

end ArithmeticCore.Roth2

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def graphRelationPoly (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

def hJoint4 (i : Fin 2) (σ : ℤ) : ℕ → Unit → MvPolynomial (Fin 3) ℤ := fun _ _ => C σ * X (Fin.castSucc i)

def binaryEvalTriple (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, evalBinary Φ x y]

def AuxiliaryNonvanishingAtGraphPoint (p : ℕ) [Fact p.Prime] (k K : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (i : Fin 2) (σ x y : ℤ)
    (τ : Fin 3 → ℝ) (γ : ℝ) : Prop :=
  ∃ F ∈ null p (PrimeCoordinates.PrimeFieldClosure p) 2 k (fun j => aeval (wittVariables p (fun _ : Fin 3 =>
      2) (PrimeCoordinates.PrimeFieldClosure p)) (graphRelationPoly Φ j)) τ
      (fun _ => γ) (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (hJoint4 i σ j f)) ^ K) 1,
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 3 =>
        2) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (binaryEvalTriple Φ x y)) F ≠ 0

def AuxiliaryConstructionExists (a b δ k K : ℕ) (e μ : ℝ) : Prop :=
  ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ k * (1 + Real.log (binaryCoeffNorm Φ)) ∧
    ∀ (i : Fin 2) (σ x y : ℤ), (σ = 1 ∨ σ = -1) → x ≠ 0 → y ≠ 0 → evalBinary Φ x y ≠ 0 →
    ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * evalBinary Φ x y * D →
    ∀ (s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ a * s → 0 ≤ τ 1 → τ 1 ≤ b * s → 0 ≤ τ 2 →
      τ 2 ≤ δ * s → AuxiliaryNonvanishingAtGraphPoint p k K Φ i σ x y τ (s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ)

def AuxiliaryParameterConstraints (a b δ n k K : ℕ) (e μ : ℝ) : Prop :=
  3 ≤ k ∧ δ ≤ k ∧ K ≤ k ∧ 0 < μ ∧ (δ : ℝ) * μ ≤ a * K + e ∧
    e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (sqrtDegreeSum a b δ + 1 / ((n : ℝ) + 1))

def AuxiliaryParametersAchievable : Prop :=
  ∀ a b δ n : ℕ, 0 < a → a ≤ b → a + b < δ → 1 / ((n : ℝ) + 1) ≤ δ - sqrtDegreeSum a b δ →
    ∃ (K : ℕ) (e μ : ℝ), AuxiliaryParameterConstraints a b δ n (auxiliaryOrderParameter δ n) K e μ ∧
        AuxiliaryConstructionExists a b δ (auxiliaryOrderParameter δ n) K e μ

def AuxiliaryConstructionImpliesWeightedBound : Prop :=
  ∀ (a b δ n k K J₀ Q : ℕ) (e μ : ℝ), 0 < a → a ≤ b → a + b < δ → AuxiliaryParameterConstraints a b δ n k K e μ →
    AuxiliaryConstructionExists a b δ k K e μ → PrimeSelectionBound (Fin 3) Unit Unit 2 1 k J₀ Q →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → UniformCoordinateBounds a b δ (1 / ((n : ℝ) + 1)) (J₀ + 1) (Q + 1) Φ

def WeightedBoundImpliesHomogeneousBound : Prop := EffectiveWeightedValueBound → EffectiveHomogeneousFormValueBound
def HomogeneousBoundImpliesDyson : Prop := EffectiveHomogeneousFormValueBound → EffectiveDysonApproximation
def WeightedBoundImpliesMordellBound : Prop := EffectiveWeightedValueBound → EffectiveMordellDifferenceBound
def CubicSyzygyImpliesRootApproximation : Prop :=
  ∀ β hNonneg7 : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → CubicSyzygyValueBound β hNonneg7 →
      CubicRootApproximationBound β hNonneg7 ∧ CubicRootApproximationMahlerBound β hNonneg7
def WeightedConstantsGiveHomogeneousConstants : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ →
    ℕ, WeightedValueBoundWithConstants C0 C1 → FormAndDysonBoundsWithConstants (homogeneousConstantC0FromWeighted C0)
    (homogeneousConstantC1FromWeighted C1)
def WeightedConstantsGiveMordellThresholds : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, WeightedValueBoundWithConstants C0 C1 →
    MordellDifferenceBoundWithThresholds (mordellThresholdFromWeighted C0 C1)

end ArithmeticCore.Roth2
