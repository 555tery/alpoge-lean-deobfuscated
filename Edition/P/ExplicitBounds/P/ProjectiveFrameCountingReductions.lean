/- Reading edition
Defines alternatives between small polynomial relations, independent directions with
bounded local determinants and equally colored vector pairs, together with reductions
connecting these alternatives.
-/

import P.Vojta.M.MinimalPolynomialCoefficientRigidity
import P.ExplicitBounds.L.LevelBoundStatements

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity MvPolynomial Height _root_.StatementData ArithmeticCore.V.Vojta
open Fintype (card)

def LogDerivativeMinorBound {ι Φ : Type} [Fintype ι] {s : ℕ} (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ)
    (v : Fin s → ι → ℚ) (V : ℝ) :
    Prop := PlacewiseDeterminantBound (fun i : {i // aeval y (ξ i) ≠ 0} => aeval y (ξ i))
  (fun i a => segmentPoint y (v a) (ξ i) / aeval y (ξ i)) V

def HasSmallRelation (m E : ℕ) (J : ℝ) {k : ℕ} (t : Fin k → ℚ) : Prop :=
  ∃ X : ℕ, 2 ≤ X ∧ m * Real.log X ≤ J ∧ Construction6.HasSmallRelation2 X E t

def HasControlledColorPair {ι Φ κ : Type} [Fintype ι] (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ) (M ρ : ℕ)
    (classifyCoords : (ι → ℚ) → κ) :
    Prop := ∃ v v', v ≠ v' ∧ classifyCoords v = classifyCoords v' ∧ ∀ i, PadicDirectionalDerivativeBound M y (v - v') (ξ i) ∧
        (aeval y (ξ i) ≠ 0 →
  |segmentPoint y v (ξ i)| ≤ ρ * |aeval y (ξ i)| ∧ |segmentPoint y v' (ξ i)| ≤ ρ * |aeval y (ξ i)|)

def RegularSystemCut : Prop := ∀ (X b k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ)
  (y : ι → ℚ) (t : Fin k ↪ ι) (H : MvPolynomial ι ℤ), 2 ≤ X → IsRegularSystemAt T ρ y → H ≠ 0 → H.vars ⊆ T →
      Construction6.Small2 X b H →
  aeval y H = 0 → Construction6.HasSmallRelation2 X b (y ∘ t) ∨ ∃ j ∈ T, j ∉ Set.range t ∧
    ∃ R, Construction6.Small2 X ((b + 1) ^ 2) R ∧ IsRegularSystemAt (T.erase j) (Function.update ρ j R) y

def RegularSystemFrameConstruction : Prop := ∀ (X b c s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ), 2 ≤ X →
      (∀ i, Construction6.Small2 X b (ρ i)) →
  IsRegularSystemAt (Finset.univ.map e) ρ y → (∀ i, Bounded2 c (ξ i)) → (∀ a, y (e a) ≠ 0) →
    ∃ (v : Fin s → ι → ℚ) (r : ℕ) (ρ' : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
        (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (f : {i // aeval y (ξ i) ≠ 0} → Fin s ⊕ Fin r),
          LinearIndependent ℚ v ∧
      0 < r ∧ s + r ≤ card ι + card Φ + 1 ∧
          (∀ i, Construction6.Small2 X (2 * (b + c) + 2) (ρ' i) ∧ aeval x (ρ' i) = 0) ∧
      aeval x (ProjectiveEstimates.OrderedLevels.dependentJacobianDet ρ') ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
          ProjectiveEstimates.LevelBounds.TangentKernelBasis ρ' x V ∧
          (∀ a, x (.inl a) = y (e a)) ∧
      (∀ i, x (f i) = aeval y (ξ i) ∧ ∀ a, V a (f i) = segmentPoint y (v a) (ξ i)) ∧
      ∀ l, ∃ P : MvPolynomial ι ℤ, Bounded2 (c + 2) P ∧ x l = aeval y P

def ProjectiveLevelOfMinorBoundFailure : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
  (W : ℝ), (∀ i, f i ≠ 0) → (¬ PlacewiseDeterminantBound f (fun i a => V a i / f i) W) →
      ProjectiveEstimates.LevelBounds.DeterminantValuationBound f V (W - s ^ 2)

def PolynomialEvaluationHeightBound2 : Prop := ∀ (c : ℕ) (ι : Type) [Fintype ι] (y : ι → ℚ) (P : MvPolynomial ι ℤ)
  (h : ℝ), Bounded2 c P → (∀ l, logHeight₁ (y l) ≤ h) → logHeight₁ (aeval y P) ≤ c * (card ι * h + 1)

def frameStepExponent (A L : ℕ) : ℕ := ProjectiveEstimates.LevelBounds.levelExponent3 (2 ^ (4 * A + 4)) 1 (L + 2)

def RegularSystemFrameStep : Prop := ∀ (A L m X s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (J : ℝ), card ι + card Φ ≤ A →
      A ≤ L → 0 < s →
  2 ≤ X → (∀ i, Construction6.Small2 X (2 ^ 2 ^ L) (ρ i)) → IsRegularSystemAt (Finset.univ.map e) ρ y →
      (∀ i, Bounded2 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ 2 ^ 2 ^ frameStepExponent A L : ℕ) * Real.log X ≤ J →
    (∃ v : Fin s → ι → ℚ, LinearIndependent ℚ v ∧ LogDerivativeMinorBound ξ y v (2 * J)) ∨
        Construction6.hasSmallHeightRelation (2 ^ 2 ^ frameStepExponent A L) m J (y ∘ e)

def relationExponent (A : ℕ) : ℕ := expTower 3 (100 * (A + 1) ^ 2)

def RelationOrIndependentFrame : Prop := ∀ (A m k : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
    (ξ : Φ → MvPolynomial ι ℤ)
  (t : Fin k ↪ ι) (J : ℝ), card ι + card Φ ≤ A → 0 < k → (∀ i, Bounded2 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ relationExponent A : ℕ) ≤ J →
    HasSmallRelation m (relationExponent A) J (y ∘ t) ∨ ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧
        LinearIndependent ℚ v ∧ LogDerivativeMinorBound ξ y v (2 * J)

def RelationOrControlledColorPair : Prop := ∀ (A m k M ρ C : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
  (ξ : Φ → MvPolynomial ι ℤ) (t : Fin k ↪ ι) (J : ℝ) (classifyCoords : (ι → ℚ) → Fin C), card ι + card Φ ≤
      A → 0 < k → 0 < M →
  (∀ i, Bounded2 (2 ^ A) (ξ i)) → (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) →
      ((m + 2) ^ relationExponent (3 * A + 2) : ℕ) ≤ J →
  4 * ((A + 1) * ρ) ≤ Real.exp (J / 2) →
    C * (4 * ((A + 1) * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ k →
        HasSmallRelation m (relationExponent (3 * A + 2)) J (y ∘ t) ∨ HasControlledColorPair ξ y M ((A + 1) * ρ) classifyCoords

def SmallRelationAvoidance : Prop := ∀ (a k E : ℕ) (J : ℝ) (T : Finset ℚ), 0 < a →
  (4 * a * (E + 2) ^ (k + 1) : ℕ) ≤ J → Real.exp (J / a) ≤ T.card → ∃ t : Fin k → ℚ,
      (∀ j, t j ∈ T) ∧ ¬ HasSmallRelation (4 * a * (E + 2) ^ (k + 1)) E J t

def ProjectiveLevelReduction : Prop := RationalHeights.ArithmeticFoundations.RationalFinitePlaceEquivalence →
    ProjectiveLevelOfMinorBoundFailure
def FrameStepReduction : Prop := RegularSystemFrameConstruction → ProjectiveLevelOfMinorBoundFailure →
    ProjectiveEstimates.LevelBounds.restrictionInheritsBound → PolynomialEvaluationHeightBound2
    → ProjectiveEstimates.LevelBounds.LevelBoundsAllLevels → RegularSystemFrameStep
def IndependentFrameReduction : Prop := RegularSystemCut → RegularSystemFrameStep → RelationOrIndependentFrame
def ControlledColorPairReduction : Prop := PolynomialBoundProperties → BoundedMonochromaticPair →
    RelationOrIndependentFrame → RelationOrControlledColorPair

end ArithBounds.CountingFieldsBounds2.TowerConstants2
