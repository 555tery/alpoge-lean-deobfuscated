/- Reading edition
Defines rigidity, relative closeness and derivative control for polynomial families, then
assembles the reductions leading to five counting bounds with a height-six tower.
-/

import P.ExplicitBounds.P.ProjectiveFrameCountingReductions
import P.Vojta.R.RootVariationAndRigidityEstimates
import P.ExplicitBounds.C.CombinedFieldCountingBounds

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity MvPolynomial _root_.NumberField
    _root_.StatementData ArithmeticCore.V.Vojta
  ArithmeticCore.V.ArithmeticRigidity.Interpolation
open Fintype (card)

def IsRigidAt {σ Φ : Type} [Fintype σ] (ξ : Φ → MvPolynomial σ ℤ) (c M : ℕ) (e : σ → ℚ) : Prop :=
  ∀ v : σ → ℚ,
  (∀ i, c * |segmentPoint e v (ξ i)| ≤ |aeval e (ξ i)| ∧ PadicDirectionalDerivativeBound M e v (ξ i)) → v = 0

def EvaluationsRelativelyClose {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ) (e e' : σ → ℚ) : Prop :=
  ∀ i, |((aeval e (ξ i) - aeval e' (ξ i) : ℚ) : ℝ)| ≤ η * |((aeval e (ξ i) : ℚ) : ℝ)|

def clusterPolynomials (k : ℕ) {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) :
    Option (Fin k) × Φ ⊕ Fin k × Φ → MvPolynomial (Option (Fin k) × σ) ℤ :=
  Sum.elim (fun p => rename (Prod.mk p.1) (ξ p.2))
    fun p => rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2)

def RigidClusterColoring : Prop := ∀ (c M k ρ : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ)
  (e : Option (Fin k) → σ → ℚ), 0 < c → 0 < ρ → 4 * c * ρ * η ≤ 1 → (∀ j, IsRigidAt ξ c M (e j)) →
  (∀ j, EvaluationsRelativelyClose ξ η (e (some j)) (e none)) → ∃ classifyCoords : _ → Fin ((8 * c * ρ + 1) ^ card Φ),
    ¬ HasControlledColorPair (clusterPolynomials k ξ) (fun l => e l.1 l.2) M ρ classifyCoords

def RelativeEvaluationCells : Prop := ∀ (c : ℕ) (σ Φ : Type) [Fintype Φ] (ξ : Φ → MvPolynomial σ ℤ) (L Λ : ℝ),
  (∀ i, Bounded2 c (ξ i)) → 0 ≤ L → 0 ≤ Λ → ∃ (C : ℕ) (cell : (σ → ℤ) → Fin C),
    (C : ℝ) ≤ ((4 * c * (L + 1) + 3) * Real.exp Λ) ^ card Φ ∧ ∀ e e' : σ → ℤ,
      (∀ l, |(e l : ℝ)| ≤ Real.exp L ∧ |(e' l : ℝ)| ≤ Real.exp L) → cell e = cell e' →
        EvaluationsRelativelyClose ξ (Real.exp (-Λ)) (fun l => e l) fun l => e' l

def RigidClusterRelation : Prop := ∀ (a c M m : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (i : σ)
  (J : ℝ) (e : Option (Fin (40 * a ^ 2)) → σ → ℤ), card σ + card Φ ≤ a →
      (∀ i, Bounded2 (2 ^ a) (ξ i)) →
  c ≤ expTower 2 a → 0 < M → (M : ℝ) ≤ Real.exp J → ((m + 2) ^ relationExponent (243 * a ^ 3 + 2) : ℕ) ≤ J →
  (∀ j l, |(e j l : ℝ)| ≤ Real.exp (a * J)) → (∀ j, IsRigidAt ξ c M fun l => e j l) →
  (∀ j, EvaluationsRelativelyClose ξ (Real.exp (-(J / (4 * a ^ 2)))) (fun l => e (some j) l) fun l => e none l) →
    HasSmallRelation m (relationExponent (243 * a ^ 3 + 2)) J fun j => (e (some j) i : ℚ)

def RigidIntegerPointCount : Prop := ∀ (a c M : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (J : ℝ)
  (T : Finset (σ → ℤ)), card σ + card Φ ≤ a → (∀ i, Bounded2 (2 ^ a) (ξ i)) → c ≤ expTower 2 a → 0 < M →
  (M : ℝ) ≤ Real.exp J → (expTower 4 (10 ^ 7 * a ^ 6) : ℕ) ≤ J →
  (∀ e ∈ T, (∀ l, |(e l : ℝ)| ≤ Real.exp (a * J)) ∧ IsRigidAt ξ c M fun l => e l) → (T.card : ℝ) ≤
      Real.exp (J / a)

def rootProductBound (g : ℕ) : ℕ := (8 * (g + 1)) ^ 2 ^ g

def ControlsRootDerivative {d : ℕ} {Φ : Type} (B : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ)
    (x : MvPolynomial (Fin d) ℤ) : Prop :=
  ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F) (r : F), ShiftChainCondition w B θ →
    Function.Injective z → 0 ≤ Λ → (∀ i, w (segmentPoint (constraintCoeffs z) (coefficientVariation z β) (ξ i)) ≤
      Λ * w (aeval (constraintCoeffs z) (ξ i))) → w (r * aeval z x) ≤ 1 → θ ^ B * w (r * segmentPoint z β x) ≤ Λ

def ControlsLinearForms {d : ℕ} {Φ : Type} (B g : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ) : Prop :=
  (∀ a, ∃ i, ξ i = X a) ∧
  ∀ lam : Fin d → ℤ, (∀ a, (lam a).natAbs ≤ g) → ControlsRootDerivative B ξ (∑ a, C (lam a) * X a)

def PolynomialDerivativeControl : Prop := ∀ (g d : ℕ) (x : MvPolynomial (Fin d) ℤ), d ≤ g →
  Bounded2 ((g + 2) ^ 2) x → ∃ ξ : (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1)) →
    MvPolynomial (Fin d) ℤ, (∀ i, Bounded2 (expTower 2 ((g + 2) ^ 4)) (ξ i)) ∧
        ControlsRootDerivative (expTower 2 ((g + 2) ^ 2)) ξ x

def LinearFormDerivativeControl : Prop := ∀ g d : ℕ, d ≤ g →
  ∃ (Φ : Type) (_ : Fintype Φ) (ξ : Φ → MvPolynomial (Fin d) ℤ), d + card Φ ≤ 2 ^ (g + 3) ^ 4 ∧
    (∀ i, Bounded2 (expTower 2 ((g + 3) ^ 4)) (ξ i)) ∧ ControlsLinearForms (expTower 2 ((g + 3) ^ 2)) g ξ

def FactorialScaledIntegrality : Prop := ∀ (B d m : ℕ) (F Φ : Type) [Field F] [NumberField F] (τ : F →+* ℂ)
    (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d) (ξ : Φ → MvPolynomial (Fin d) ℤ), d ≤ B →
      ControlsLinearForms B 1 ξ →
  Function.Injective z → (∀ b, IsIntegral ℤ (z b)) → FieldCounting.radicalIntegral m (τ (z a)) →
      (constraintCoeffs z = fun i => (e i : F)) →
  ((coefficientVariation z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ i, PadicDirectionalDerivativeBound (m * (B * B).factorial) e v (ξ i)) →
    IsIntegral ℤ (((B * B).factorial : F) * Polynomial.aeval (z a) R)

def MinimalPolynomialRigidity : Prop := ∀ (B c d n m : ℕ) (Φ : Type) (π : Fin (n + 1) → Fin (n + 1))
    (z : Fin (n + 1) → ℂ)
  (ξ : Φ → MvPolynomial (Fin d) ℤ), n < B → (B * B).factorial * B ^ B < c →
      ControlsLinearForms B (n + 1) ξ → FieldCounting.MinimalConjugateVector m π z →
  (minpoly ℚ (z 0)).natDegree = d → IsRigidAt ξ c (m * (B * B).factorial) fun i : Fin d =>
      (minpoly ℚ (z 0)).coeff i

def MinimalElementCount : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ)
  (T : Finset ℂ), n ≤ g → (expTower 5 (6 * (g + 4) ^ 4 + 24) : ℕ) ≤ J → 0 < m → (m : ℝ) ≤ Real.exp J →
  (∀ t ∈ T, ∃ z, FieldCounting.MinimalConjugateVector m π z ∧ ‖z‖ ≤ Real.exp (2 ^ (g + 4) ^ 2 * J) ∧ z 0 = t) →
    (T.card : ℝ) ≤ Real.exp (J / 2 ^ (g + 4) ^ 2)

def CoreTowerCount : Prop := CountingFields2.DiscriminantSupportCountBound fun g => expTower 6 (7 * (g + 4) ^ 4)

def AllTowerCounts : Prop := CountingFieldsBounds2.UniformFieldAndTorsionBounds fun g => expTower 6 ((g + 2) ^ 27)

def ClusterRelationReduction : Prop := PolynomialBoundProperties → RelationOrControlledColorPair →
    RigidClusterColoring → RigidClusterRelation
def RigidPointCountReduction : Prop := SmallRelationAvoidance → RelativeEvaluationCells → RigidClusterRelation → RigidIntegerPointCount
def RootProductCoefficientReduction : Prop := PolynomialBoundProperties → SingleRootProductElimination →
    LinearFormProductCoefficientBound fun g => rootProductBound (2 * g + 1)
def DerivativeControlReduction : Prop := PolynomialBoundProperties → DualNumberEvaluationIdentities →
    DualNumberProductEstimate → ShiftChainSeparation → SimultaneousLinearFormLowerBound →
  (LinearFormProductCoefficientBound fun g => rootProductBound (2 * g + 1)) → PolynomialDerivativeControl
def LinearFormControlReduction : Prop := PolynomialBoundProperties → PolynomialDerivativeControl → LinearFormDerivativeControl
def ScaledIntegralityReduction : Prop := RationalHeights.Elimination3.FinitePlaceDiscriminantBounds → FieldCounting.integralityTransfer →
    ShiftChainConditions → weightLowerBound →
    FactorialScaledIntegrality
def MinimalPolynomialRigidityReduction : Prop := ShiftChainConditions → RootVariationInterpolation →
    MinimalPolynomialSplitting → FactorialScaledIntegrality →
    MinimalPolynomialRigidity
def MinimalElementCountReduction : Prop :=
  MinimalPolynomialCoefficientBound → LinearFormDerivativeControl → MinimalPolynomialRigidity → RigidIntegerPointCount →
      MinimalElementCount
def CoreTowerCountReduction : Prop := FieldCounting.radicalIntegralOfDiscr → SmallConjugateFieldGenerators →
    MinimalElementCount →
    CoreTowerCount
def AllTowerCountsReduction : Prop := CoreTowerCount → AllTowerCounts

structure CountingPrerequisites : Prop where
  polynomialBoundLaws : PolynomialBoundProperties
  rationalPlaceEquivalence : RationalHeights.ArithmeticFoundations.RationalFinitePlaceEquivalence
  finitePlaceDiscriminantBounds : RationalHeights.Elimination3.FinitePlaceDiscriminantBounds
  radical : FieldCounting.integralityTransfer
  discriminant : FieldCounting.radicalIntegralOfDiscr
  generated : SmallConjugateFieldGenerators
  minimalPolynomialCoeffBound : MinimalPolynomialCoefficientBound
  short : BoundedMonochromaticPair
  roots : Interpolation.AuxiliaryEstimates3
  mono : ProjectiveEstimates.LevelBounds.restrictionInheritsBound

structure AuxiliaryEstimates3 : Prop where
  cut : RegularSystemCut
  regularFrameConstruction : RegularSystemFrameConstruction
  auxiliary_structure_of_components : ProjectiveLevelReduction
  height : PolynomialEvaluationHeightBound2
  step : FrameStepReduction
  frames : IndependentFrameReduction
  deriveControlledColorPairs : ControlledColorPairReduction
  avoid : SmallRelationAvoidance
  rigid_cluster_coloring : RigidClusterColoring
  cells : RelativeEvaluationCells
  cluster : ClusterRelationReduction
  count : RigidPointCountReduction
  deriveRootProductBound : RootProductCoefficientReduction
  speed : DerivativeControlReduction
  linear : LinearFormControlReduction
  integral : ScaledIntegralityReduction
  deriveMinimalPolynomialRigidity : MinimalPolynomialRigidityReduction
  minimal : MinimalElementCountReduction
  core : CoreTowerCountReduction
  all : AllTowerCountsReduction

theorem all_tower_counts_of_ingredients (k : CountingPrerequisites) (s : AuxiliaryEstimates3) (hProjectiveInput2 :
    ProjectiveEstimates.LevelBounds.LevelBoundsAllLevels) :
    AllTowerCounts :=
  have deriveControlledColorPairs := s.deriveControlledColorPairs k.polynomialBoundLaws k.short
      (s.frames s.cut (s.step s.regularFrameConstruction (s.auxiliary_structure_of_components k.rationalPlaceEquivalence)
          k.mono s.height hProjectiveInput2))
  have linear := s.linear k.polynomialBoundLaws (s.speed k.polynomialBoundLaws k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.deriveRootProductBound k.polynomialBoundLaws (k.roots.roots k.polynomialBoundLaws)))
  s.all (s.core k.discriminant k.generated (s.minimal k.minimalPolynomialCoeffBound linear
    (s.deriveMinimalPolynomialRigidity k.roots.pairModel_property k.roots.coefficientVariation k.roots.split
    (s.integral k.finitePlaceDiscriminantBounds k.radical k.roots.pairModel_property k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.polynomialBoundLaws deriveControlledColorPairs s.rigid_cluster_coloring))))

end ArithBounds.CountingFieldsBounds2.TowerConstants2
