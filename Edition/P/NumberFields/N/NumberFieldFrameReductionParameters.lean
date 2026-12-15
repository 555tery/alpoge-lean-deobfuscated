/- Reading edition
Defines a number field height threshold, auxiliary parameter choices, finite sets of
sizes, and the numerical and representation conditions required for frame reduction.
-/

import P.NumberFields.I.IntervalModelsOverFrobeniusData
import P.NumberFields.M.MonomialAndBoundedRowOrderLifts
import P.NumberFields.W.WeightedFiltrationRealizationCriteriaPart2
import P.Arithmetic.L.LevelInductionApproximationFrameworkPart2

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
def projectiveExponent (n : ℕ) : ℕ := 12000 * n * (E.PrimeLifting.levelParameter2 n * 530) ^ 2
def parameterHeight2 (n m : ℕ) : ℕ := (200 * m ^ 3) ^ projectiveExponent n
end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField Module
open ArithmeticCore.E (FrobeniusData ParameterSet ContainsSpecialLinear2 hWMeasurable)

def numberFieldHeightThreshold (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * (logRootDiscriminant F + (1 + Real.log (finrank ℚ F)) ^ E)
abbrev AuxiliaryPresentation (F : Type) [Field F] [NumberField F] (n U : ℕ) : Type :=
  WeightedIntegralPresentation F n (U ^ 13) (presentationHeightBound F n (U ^ 13)) (presentationLiftBound F n)
structure ParameterRegime2 (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) : Prop where
  Q_lower_bound : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ 8 ≤ V ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, r ≤ 40 * n * dual_core_variant F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U
  degree : dual_core_variant F ≤ U ∧ degreeLogConstant F ≤ t
  size : 4 * presentationHeightBound F n (U ^ 13) ≤ V * J ∧ 0 ≤ logApproximationScale F ∧ logRootDiscriminant F ≤ degreeErrorConstant F ∧
    (Q : ℝ) ^ 100 * (logApproximationScale F + degreeErrorConstant F + presentationLiftBound F n) ≤ J
  level : 10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ (E.PrimeLifting.levelParameter2 n * 530) ≤ J ∧
    5 * (2 * Real.log J + 4) ^ n ≤ √t
open Classical in
def auxiliarySizes (p r : ℕ) (J ℓ t : ℝ) : Finset ℝ :=
  insert (t ^ 2) (insert (3 * t ^ 2)
    ((Finset.range (r + 1)).biUnion fun i : ℕ =>
        LiftParameters.preliminary_hypotheses (t ^ 2) p (J - (ℓ + 4 * t ^ 2) * i)))
variable {A : LocalExpansionData} {n : ℕ}
def liftContext (S : IntervalDimensionModel A n) (V U : ℕ) (J t : ℝ) : LiftParameters A n :=
  ⟨S, V * J, U, Real.exp (-10 * t), t ^ 2, t, J ^ (11 / 2 : ℝ), 2 ^ (U + 2)⟩
def frameValueContext (S : IntervalDimensionModel A n) (Q V U j₀ : ℕ) (J t : ℝ) (Ω : BoundedIntegralSpanningFamily A.F) : ValueContext A n where
  S := S
  r := Ω.r
  mon := Ω.mon
  monEmptyEq := Ω.one
  x := 0
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  hXAux := t ^ 2
  zInW := J / (Q : ℝ) ^ 12 + 3 * t ^ 2
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (liftContext S V U J t).ρ
  ρ₁ := (liftContext S V U J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure FrameReduction (S₀ : FrobeniusData A.d₀ n) (S : IntervalDimensionModel A n) (b C Q V U p j₀ : ℕ) (J t : ℝ)
    (G : AuxiliaryPresentation A.F n U) (Ω : BoundedIntegralSpanningFamily A.F) :
    Prop where
  par : ParameterRegime2 A.F n Q V U p j₀ J t
  num : ParameterSet S₀ b J t
  hundred_le_lam : ContainsSpecialLinear2 n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = auxiliarySizes p G.r (V * J) G.ℓ t
  sharp_inequalities_and_all_degrees : JetReductionProperties A 2000

def AuxiliaryParameterExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ) (J : ℝ), 0 < n → n ≤ m →
  numberFieldHeightThreshold (projectiveExponent n) (parameterHeight2 n m) F ≤ J →
  (100 * m ^ 3) ^ 13 ≤ parameterHeight2 n m ∧ ∃ V U p j₀ t, ParameterRegime2 F n (100 * m ^ 3) V U p j₀ J t
def AuxiliarySizeBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ)
    (G : AuxiliaryPresentation F n U),
  ParameterRegime2 F n Q V U p j₀ J t → (∀ z ∈ auxiliarySizes p G.r (V * J) G.ℓ t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤
      V * J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (auxiliarySizes p G.r (V * J) G.ℓ t).card ≤ t ^ 3
def FrameReductionEstimates : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {S₀ : FrobeniusData A.d₀ n} {S : IntervalDimensionModel A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : AuxiliaryPresentation A.F n U} {Ω : BoundedIntegralSpanningFamily A.F}, FrameReduction S₀ S b C Q V U p j₀ J t G Ω →
  t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    (Q ^ 100 * V ≤ U ∧ G.r + 1 ≤ U ∧ Ω.r ≤ U) ∧ S.sizeLogCost ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.levelBounds3 ∧ S.levelBounds3 ≤
        24 * J ^ 5 ∧ S.translateWitt ≤ 1 / t ∧
    J ^ 8 ≤ S.card ∧ J ^ (1 / 5 : ℝ) ≤ S.depth5 ∧ (S.depth5 : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def LiftContextBounds : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {S₀ : FrobeniusData A.d₀ n} {S : IntervalDimensionModel A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : AuxiliaryPresentation A.F n U} {Ω : BoundedIntegralSpanningFamily A.F}, FrameReduction S₀ S b C Q V U p j₀ J t G Ω →
      (liftContext S V U J t).ParameterConditions
def BaseAtAuxiliarySizes : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {S₀ : FrobeniusData A.d₀ n} {S : IntervalDimensionModel A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : AuxiliaryPresentation A.F n U} {Ω : BoundedIntegralSpanningFamily A.F}, FrameReduction S₀ S b C Q V U p j₀ J t G Ω →
  ∀ z ∈ auxiliarySizes p G.r (V * J) G.ℓ t, (liftContext S V U J t).Base z
def PresentationLiftCondition : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {S₀ : FrobeniusData A.d₀ n} {S : IntervalDimensionModel A n}
    {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : AuxiliaryPresentation A.F n U} {Ω : BoundedIntegralSpanningFamily A.F}, FrameReduction S₀ S b C Q V U p j₀ J t G Ω →
  AdmissibleScale (liftContext S V U J t) G (6 * n * (p + 1) ^ n)
def FrameValueContextBounds : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {S₀ : FrobeniusData A.d₀ n} {S : IntervalDimensionModel A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : AuxiliaryPresentation A.F n U} {Ω : BoundedIntegralSpanningFamily A.F}, FrameReduction S₀ S b C Q V U p j₀ J t G Ω →
      (frameValueContext S Q V U j₀ J t Ω).Admissible6
def FrameRepresentationConditions : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {S₀ : FrobeniusData A.d₀ n} {S : IntervalDimensionModel A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : AuxiliaryPresentation A.F n U} {Ω : BoundedIntegralSpanningFamily A.F}, FrameReduction S₀ S b C Q V U p j₀ J t G Ω →
  (frameValueContext S Q V U j₀ J t Ω).HasSingleCoordinateRepresentation ∧ (frameValueContext S Q V U j₀ J t Ω).HasCommonMultiplierExpansion
def LatticeRealizationOfStageHypotheses : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : RuleSystem) (s : CoordinateModels.InfiniteDepthScaling)
    (m : ℕ) (J : ℝ),
  E.LiftedConstraints.satisfiesStageHypotheses T s m → hasAtMostOnePlacement T → numberFieldHeightThreshold (projectiveExponent T.n) (parameterHeight2 T.n m) F ≤ J →
    PrimeApproximationForRuleSystem F T s m (parameterHeight2 T.n m) J

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
